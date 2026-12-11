package qsv

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"testing"

	"github.com/bsv-blockchain/go-sdk/chainhash"
	ec "github.com/bsv-blockchain/go-sdk/primitives/ec"
	"github.com/bsv-blockchain/go-sdk/script"
	"github.com/bsv-blockchain/go-sdk/script/interpreter"
	"github.com/bsv-blockchain/go-sdk/script/interpreter/scriptflag"
	"github.com/bsv-blockchain/go-sdk/transaction"
	sighash "github.com/bsv-blockchain/go-sdk/transaction/sighash"
	"github.com/cloudflare/circl/sign/slhdsa"
	"github.com/stretchr/testify/require"
)

var testSeed = bytes.Repeat([]byte{0x42}, 32)

type spendCase struct {
	p       Params
	keys    *Keys
	lock    []byte
	prevOut *transaction.TransactionOutput
	prevTx  *transaction.Transaction
}

func newSpendCase(t testing.TB, p Params, seed []byte, index uint32) *spendCase {
	keys, err := DeriveKeys(p, seed, index)
	require.NoError(t, err)

	lock := HybridLock(p, keys.EcdsaHash160, keys.PkSeed, keys.PkRoot)
	ls := script.Script(lock)

	out := &transaction.TransactionOutput{Satoshis: 10000, LockingScript: &ls}
	prev := transaction.NewTransaction()
	prev.Version = 1
	prev.AddOutput(out)

	return &spendCase{p: p, keys: keys, lock: lock, prevOut: out, prevTx: prev}
}

func (c *spendCase) newSpend(destHash []byte, sats uint64) *transaction.Transaction {
	tx := transaction.NewTransaction()
	tx.Version = 1

	txid := c.prevTx.TxID()

	in := &transaction.TransactionInput{
		SourceTXID:       txid,
		SourceTxOutIndex: 0,
		SequenceNumber:   0xffffffff,
	}
	in.SetSourceTxOutput(c.prevOut)
	tx.AddInput(in)

	dest := script.Script(P2PKHLock(destHash))
	tx.AddOutput(&transaction.TransactionOutput{Satoshis: sats, LockingScript: &dest})

	return tx
}

func ecdsaSign(t testing.TB, privBytes []byte, tx *transaction.Transaction) []byte {
	h, err := tx.CalcInputSignatureHash(0, sighash.AllForkID)
	require.NoError(t, err)

	priv, _ := ec.PrivateKeyFromBytes(privBytes)
	sig, err := priv.Sign(h)
	require.NoError(t, err)

	return append(sig.Serialize(), byte(sighash.AllForkID))
}

func (c *spendCase) slhSignOver(t testing.TB, ecdsaSigWithType []byte) []byte {
	m := sha256.Sum256(ecdsaSigWithType)

	sig, err := slhdsa.SignDeterministic(&c.keys.Slh, slhdsa.NewMessage(m[:]), nil)
	require.NoError(t, err)

	return sig
}

func (c *spendCase) signHybrid(t testing.TB, tx *transaction.Transaction) {
	ecSig := ecdsaSign(t, c.keys.EcdsaPriv, tx)
	slhSig := c.slhSignOver(t, ecSig)
	us := script.Script(HybridUnlock(c.p, slhSig, ecSig, c.keys.EcdsaPub))
	tx.Inputs[0].UnlockingScript = &us
}

func verifyTx(tx *transaction.Transaction, prev *transaction.TransactionOutput) error {
	return interpreter.NewEngine().Execute(
		interpreter.WithTx(tx, 0, prev),
		interpreter.WithAfterChronicle(),
		interpreter.WithFlags(strictFlags|scriptflag.UTXOAfterGenesis|scriptflag.EnableSighashForkID),
	)
}

var destHash = bytes.Repeat([]byte{0x77}, 20)

func TestHybridHonestSpend(t *testing.T) {
	c := newSpendCase(t, SHA2_128s, testSeed, 0)
	tx := c.newSpend(destHash, 9000)
	c.signHybrid(t, tx)

	require.NoError(t, verifyTx(tx, c.prevOut))
	t.Logf("hybrid lock=%d bytes, spend unlocking script=%d bytes, whole spending tx=%d bytes",
		len(c.lock), len(*tx.Inputs[0].UnlockingScript), len(tx.Bytes()))
}

func TestHybridRejectsTamperedOutput(t *testing.T) {
	c := newSpendCase(t, SHA2_128s, testSeed, 0)
	tx := c.newSpend(destHash, 9000)
	c.signHybrid(t, tx)
	require.NoError(t, verifyTx(tx, c.prevOut))

	tx.Outputs[0].Satoshis = 9500
	require.Error(t, verifyTx(tx, c.prevOut))
}

func TestHybridStopsAttackerWhoHoldsEcdsaKey(t *testing.T) {
	c := newSpendCase(t, SHA2_128s, testSeed, 0)

	honest := c.newSpend(destHash, 9000)
	c.signHybrid(t, honest)
	require.NoError(t, verifyTx(honest, c.prevOut))

	honestUnlock := *honest.Inputs[0].UnlockingScript

	attackerHash := bytes.Repeat([]byte{0xee}, 20)
	steal := c.newSpend(attackerHash, 9000)
	forgedEc := ecdsaSign(t, c.keys.EcdsaPriv, steal)

	reusedSlh := script.Script(HybridUnlock(c.p, extractSlhSig(t, c.p, honestUnlock), forgedEc, c.keys.EcdsaPub))
	steal.Inputs[0].UnlockingScript = &reusedSlh
	require.Error(t, verifyTx(steal, c.prevOut), "attacker with a valid ECDSA signature but a reused SLH-DSA signature")

	other, err := DeriveKeys(c.p, bytes.Repeat([]byte{0x99}, 32), 0)
	require.NoError(t, err)

	otherSlh, err := slhdsa.SignDeterministic(&other.Slh, slhdsa.NewMessage(sha256Of(forgedEc)), nil)
	require.NoError(t, err)

	ownSlh := script.Script(HybridUnlock(c.p, otherSlh, forgedEc, c.keys.EcdsaPub))
	steal.Inputs[0].UnlockingScript = &ownSlh
	require.Error(t, verifyTx(steal, c.prevOut), "attacker with a valid ECDSA signature and their own SLH-DSA key")

	plain := &spendCase{p: c.p, keys: c.keys}
	plainLock := script.Script(P2PKHLock(c.keys.EcdsaHash160))
	plainOut := &transaction.TransactionOutput{Satoshis: 10000, LockingScript: &plainLock}
	plainPrev := transaction.NewTransaction()
	plainPrev.Version = 1
	plainPrev.AddOutput(plainOut)
	plain.prevOut, plain.prevTx = plainOut, plainPrev

	plainSteal := plain.newSpend(attackerHash, 9000)
	pub := script.Script(append(append([]byte{}, pushed(ecdsaSign(t, c.keys.EcdsaPriv, plainSteal))...), pushed(c.keys.EcdsaPub)...))
	plainSteal.Inputs[0].UnlockingScript = &pub
	require.NoError(t, verifyTx(plainSteal, plainOut), "control: the same attacker steals from a plain P2PKH lock")
}

func TestHybridRejectsWrongEcdsaKey(t *testing.T) {
	c := newSpendCase(t, SHA2_128s, testSeed, 0)
	tx := c.newSpend(destHash, 9000)

	wrong, err := DeriveKeys(c.p, bytes.Repeat([]byte{0x11}, 32), 0)
	require.NoError(t, err)

	ecSig := ecdsaSign(t, wrong.EcdsaPriv, tx)
	slhSig := c.slhSignOver(t, ecSig)
	us := script.Script(HybridUnlock(c.p, slhSig, ecSig, wrong.EcdsaPub))
	tx.Inputs[0].UnlockingScript = &us

	require.Error(t, verifyTx(tx, c.prevOut))
}

func TestSlhSignatureIsStateless(t *testing.T) {
	c := newSpendCase(t, SHA2_128s, testSeed, 0)
	tx := c.newSpend(destHash, 9000)
	ecSig := ecdsaSign(t, c.keys.EcdsaPriv, tx)

	first := c.slhSignOver(t, ecSig)
	second := c.slhSignOver(t, ecSig)
	require.Equal(t, first, second, "same message must give the same signature with no stored state")

	other := c.newSpend(destHash, 8000)
	otherEc := ecdsaSign(t, c.keys.EcdsaPriv, other)
	otherSlh := c.slhSignOver(t, otherEc)
	require.NotEqual(t, first, otherSlh)

	other.Inputs[0].UnlockingScript = scriptPtr(HybridUnlock(c.p, otherSlh, otherEc, c.keys.EcdsaPub))
	require.NoError(t, verifyTx(other, c.prevOut), "a second, different spend with the same keys is also valid")
}

func TestDerivationBranches(t *testing.T) {
	a, err := DeriveKeys(SHA2_128s, testSeed, 0)
	require.NoError(t, err)

	again, err := DeriveKeys(SHA2_128s, testSeed, 0)
	require.NoError(t, err)
	require.Equal(t, a.EcdsaPriv, again.EcdsaPriv)
	require.Equal(t, a.PkRoot, again.PkRoot)

	next, err := DeriveKeys(SHA2_128s, testSeed, 1)
	require.NoError(t, err)
	require.NotEqual(t, a.EcdsaPriv, next.EcdsaPriv)
	require.NotEqual(t, a.PkRoot, next.PkRoot)
	require.NotEqual(t, a.SkSeed, next.SkSeed)

	require.NotEqual(t, a.EcdsaPriv[:16], a.SkSeed)
	require.NotEqual(t, a.SkSeed, a.SkPrf)
	require.NotEqual(t, a.SkSeed, a.PkSeed)
}

func sha256Of(b []byte) []byte {
	h := sha256.Sum256(b)

	return h[:]
}

func scriptPtr(b []byte) *script.Script {
	s := script.Script(b)

	return &s
}

func pushed(data []byte) []byte {
	var e emitter
	e.rawPush(data)

	return e.code
}

func extractSlhSig(t testing.TB, p Params, unlock []byte) []byte {
	s := script.Script(unlock)
	parsed, err := s.Chunks()
	require.NoError(t, err)

	n := p.WotsLen()*p.D + p.HP*p.D + p.K*(1+p.A) + 1
	require.Equal(t, n+2, len(parsed))

	order := consumptionOrder(p)[1:]
	items := map[string][]byte{}

	for i, name := range order {
		items[name] = parsed[len(order)-1-i].Data
	}

	var sig []byte

	sig = append(sig, items["R"]...)

	for i := 0; i < p.K; i++ {
		sig = append(sig, items[fmt.Sprintf("fsk%d", i)]...)

		for j := 0; j < p.A; j++ {
			sig = append(sig, items[fmt.Sprintf("fau%d_%d", i, j)]...)
		}
	}

	for l := 0; l < p.D; l++ {
		for c := 0; c < p.WotsLen(); c++ {
			sig = append(sig, items[fmt.Sprintf("w%d_%d", l, c)]...)
		}

		for k := 0; k < p.HP; k++ {
			sig = append(sig, items[fmt.Sprintf("hau%d_%d", l, k)]...)
		}
	}

	require.Equal(t, p.SigSize(), len(sig))

	return sig
}

var _ = chainhash.Hash{}
