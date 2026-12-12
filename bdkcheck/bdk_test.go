package bdkcheck

import (
	"bytes"
	"crypto/sha256"
	"testing"

	goscript "github.com/bitcoin-sv/bdk/module/gobdk/script"
	ec "github.com/bsv-blockchain/go-sdk/primitives/ec"
	"github.com/bsv-blockchain/go-sdk/script"
	"github.com/bsv-blockchain/go-sdk/transaction"
	sighash "github.com/bsv-blockchain/go-sdk/transaction/sighash"
	"github.com/stretchr/testify/require"
	"qsv"
)

const (
	netName     = "main"
	blockHeight = int32(1000000)
	utxoHeight  = int32(900000)
)

var seed = bytes.Repeat([]byte{0x42}, 32)

type spend struct {
	p    qsv.Params
	keys *qsv.Keys
	slh  *qsv.SlhKey
	prev *transaction.TransactionOutput
	tx   *transaction.Transaction
}

func newSpend(t testing.TB, p qsv.Params, destHash []byte) *spend {
	keys, slh := derive(t, p, seed)

	lock := script.Script(qsv.HybridLock(p, keys.EcdsaHash160, slh.PkSeed, slh.PkRoot))
	prev := &transaction.TransactionOutput{Satoshis: 10000, LockingScript: &lock}

	prevTx := transaction.NewTransaction()
	prevTx.Version = 1
	prevTx.AddOutput(prev)

	tx := transaction.NewTransaction()
	tx.Version = 1

	in := &transaction.TransactionInput{SourceTXID: prevTx.TxID(), SourceTxOutIndex: 0, SequenceNumber: 0xffffffff}
	in.SetSourceTxOutput(prev)
	tx.AddInput(in)

	dest := script.Script(qsv.P2PKHLock(destHash))
	tx.AddOutput(&transaction.TransactionOutput{Satoshis: 9000, LockingScript: &dest})

	return &spend{p: p, keys: keys, slh: slh, prev: prev, tx: tx}
}

func (s *spend) ecdsa(t testing.TB, priv []byte) []byte {
	h, err := s.tx.CalcInputSignatureHash(0, sighash.AllForkID)
	require.NoError(t, err)

	k, _ := ec.PrivateKeyFromBytes(priv)
	sig, err := k.Sign(h)
	require.NoError(t, err)

	return append(sig.Serialize(), byte(sighash.AllForkID))
}

func derive(t testing.TB, p qsv.Params, sd []byte) (*qsv.Keys, *qsv.SlhKey) {
	keys, err := qsv.DeriveKeys(qsv.SHA2_128s, sd, 0)
	require.NoError(t, err)

	return keys, qsv.NewSlhKey(p, keys.SkSeed, keys.SkPrf, keys.PkSeed)
}

func slhOver(k *qsv.SlhKey, ecSig []byte) []byte {
	m := sha256.Sum256(ecSig)

	return k.Sign(m[:])
}

func (s *spend) setUnlock(slhSig, ecSig, pub []byte) {
	us := script.Script(qsv.HybridUnlock(s.p, slhSig, ecSig, pub))
	s.tx.Inputs[0].UnlockingScript = &us
}

func (s *spend) honest(t testing.TB) {
	ec := s.ecdsa(t, s.keys.EcdsaPriv)
	s.setUnlock(slhOver(s.slh, ec), ec, s.keys.EcdsaPub)
}

func verify(t testing.TB, s *spend, consensus bool) error {
	ef, err := s.tx.EF()
	require.NoError(t, err)

	return goscript.NewTxValidator(netName).VerifyScript(ef, []int32{utxoHeight}, blockHeight, consensus)
}

var presets = []struct {
	name string
	p    qsv.Params
}{
	{"standard-128s", qsv.SHA2_128s},
	{"2x8", qsv.NewParams("d2", 8, 2, 12, 14)},
	{"1x12", qsv.NewParams("d1", 12, 1, 11, 14)},
}

func TestBDKHonestSpend(t *testing.T) {
	for _, pr := range presets {
		for _, consensus := range []bool{true, false} {
			s := newSpend(t, pr.p, bytes.Repeat([]byte{0x77}, 20))
			s.honest(t)

			err := verify(t, s, consensus)
			t.Logf("%s consensus=%v lock=%d bytes tx=%d bytes -> err=%v", pr.name, consensus, len(*s.prev.LockingScript), len(s.tx.Bytes()), err)
			require.NoError(t, err, "%s consensus=%v", pr.name, consensus)
		}
	}
}

func rejected(t testing.TB, err error, what, set string) {
	require.Error(t, err, "%s: %s", set, what)
	t.Logf("%-14s %-52s -> %v", set, what, err)
}

func TestBDKRejectsAttacks(t *testing.T) {
	for _, pr := range presets {
		attacker := bytes.Repeat([]byte{0xee}, 20)

		base := newSpend(t, pr.p, bytes.Repeat([]byte{0x77}, 20))
		base.honest(t)
		require.NoError(t, verify(t, base, true))

		honestSlh := slhOver(base.slh, base.ecdsa(t, base.keys.EcdsaPriv))

		tampered := newSpend(t, pr.p, bytes.Repeat([]byte{0x77}, 20))
		tampered.honest(t)
		tampered.tx.Outputs[0].Satoshis = 9500
		rejected(t, verify(t, tampered, true), "changed output amount", pr.name)

		reuse := newSpend(t, pr.p, attacker)
		reuse.setUnlock(honestSlh, reuse.ecdsa(t, reuse.keys.EcdsaPriv), reuse.keys.EcdsaPub)
		rejected(t, verify(t, reuse, true), "valid ECDSA, reused SLH-DSA signature", pr.name)

		other, otherSlh := derive(t, pr.p, bytes.Repeat([]byte{0x99}, 32))

		own := newSpend(t, pr.p, attacker)
		forged := own.ecdsa(t, own.keys.EcdsaPriv)
		own.setUnlock(slhOver(otherSlh, forged), forged, own.keys.EcdsaPub)
		rejected(t, verify(t, own, true), "valid ECDSA, attacker's own SLH-DSA key", pr.name)

		wrong := newSpend(t, pr.p, attacker)
		wrongEc := wrong.ecdsa(t, other.EcdsaPriv)
		wrong.setUnlock(slhOver(wrong.slh, wrongEc), wrongEc, other.EcdsaPub)
		rejected(t, verify(t, wrong, true), "wrong ECDSA key", pr.name)

		flip := newSpend(t, pr.p, bytes.Repeat([]byte{0x77}, 20))
		ecSig := flip.ecdsa(t, flip.keys.EcdsaPriv)
		bad := append([]byte{}, slhOver(flip.slh, ecSig)...)
		bad[len(bad)/2] ^= 0x01
		flip.setUnlock(bad, ecSig, flip.keys.EcdsaPub)
		rejected(t, verify(t, flip, true), "one flipped bit in the SLH-DSA signature", pr.name)
	}
}
