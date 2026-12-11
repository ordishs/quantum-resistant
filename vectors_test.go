package qsv

import (
	"bytes"
	"encoding/hex"
	"encoding/json"
	"os"
	"testing"

	"github.com/bsv-blockchain/go-sdk/script"
	"github.com/bsv-blockchain/go-sdk/transaction"
	sighash "github.com/bsv-blockchain/go-sdk/transaction/sighash"
	"github.com/stretchr/testify/require"
)

type vectorFile struct {
	Params        string `json:"params"`
	Seed          string `json:"seed"`
	Index         uint32 `json:"index"`
	EcdsaPriv     string `json:"ecdsaPriv"`
	EcdsaPub      string `json:"ecdsaPub"`
	EcdsaHash160  string `json:"ecdsaHash160"`
	SkSeed        string `json:"skSeed"`
	SkPrf         string `json:"skPrf"`
	PkSeed        string `json:"pkSeed"`
	PkRoot        string `json:"pkRoot"`
	Lock          string `json:"lock"`
	PrevTx        string `json:"prevTx"`
	PrevSatoshis  uint64 `json:"prevSatoshis"`
	SpendTx       string `json:"spendTx"`
	Sighash       string `json:"sighash"`
	EcdsaSig      string `json:"ecdsaSig"`
	Message       string `json:"message"`
	SlhSig        string `json:"slhSig"`
	Unlock        string `json:"unlock"`
	AttackTx      string `json:"attackTx"`
	PlainLock     string `json:"plainLock"`
	PlainPrevTx   string `json:"plainPrevTx"`
	PlainAttackTx string `json:"plainAttackTx"`
}

func hx(b []byte) string { return hex.EncodeToString(b) }

func TestWriteVectors(t *testing.T) {
	path := os.Getenv("QSV_WRITE_VECTORS")
	if path == "" {
		t.Skip("set QSV_WRITE_VECTORS to a file path to write vectors")
	}

	p := SHA2_128s
	c := newSpendCase(t, p, testSeed, 0)

	tx := c.newSpend(destHash, 9000)
	c.signHybrid(t, tx)
	require.NoError(t, verifyTx(tx, c.prevOut))

	h, err := tx.CalcInputSignatureHash(0, sighash.AllForkID)
	require.NoError(t, err)

	unlock := *tx.Inputs[0].UnlockingScript
	chunks, err := unlock.Chunks()
	require.NoError(t, err)

	ecSig := chunks[len(chunks)-2].Data
	m := sha256Of(ecSig)
	slhSig := extractSlhSig(t, p, unlock)

	attackerHash := bytes.Repeat([]byte{0xee}, 20)
	steal := c.newSpend(attackerHash, 9000)
	forged := ecdsaSign(t, c.keys.EcdsaPriv, steal)
	reused := script.Script(HybridUnlock(p, slhSig, forged, c.keys.EcdsaPub))
	steal.Inputs[0].UnlockingScript = &reused
	require.Error(t, verifyTx(steal, c.prevOut))

	plainLock := script.Script(P2PKHLock(c.keys.EcdsaHash160))
	plainOut := &transaction.TransactionOutput{Satoshis: 10000, LockingScript: &plainLock}
	plainPrev := transaction.NewTransaction()
	plainPrev.Version = 1
	plainPrev.AddOutput(plainOut)

	plain := &spendCase{p: p, keys: c.keys, prevOut: plainOut, prevTx: plainPrev}
	plainSteal := plain.newSpend(attackerHash, 9000)
	pu := script.Script(append(append([]byte{}, pushed(ecdsaSign(t, c.keys.EcdsaPriv, plainSteal))...), pushed(c.keys.EcdsaPub)...))
	plainSteal.Inputs[0].UnlockingScript = &pu
	require.NoError(t, verifyTx(plainSteal, plainOut))

	v := vectorFile{
		Params:        p.Name,
		Seed:          hx(testSeed),
		Index:         0,
		EcdsaPriv:     hx(c.keys.EcdsaPriv),
		EcdsaPub:      hx(c.keys.EcdsaPub),
		EcdsaHash160:  hx(c.keys.EcdsaHash160),
		SkSeed:        hx(c.keys.SkSeed),
		SkPrf:         hx(c.keys.SkPrf),
		PkSeed:        hx(c.keys.PkSeed),
		PkRoot:        hx(c.keys.PkRoot),
		Lock:          hx(c.lock),
		PrevTx:        c.prevTx.Hex(),
		PrevSatoshis:  c.prevOut.Satoshis,
		SpendTx:       tx.Hex(),
		Sighash:       hx(h),
		EcdsaSig:      hx(ecSig),
		Message:       hx(m),
		SlhSig:        hx(slhSig),
		Unlock:        hx(unlock),
		AttackTx:      steal.Hex(),
		PlainLock:     hx(plainLock),
		PlainPrevTx:   plainPrev.Hex(),
		PlainAttackTx: plainSteal.Hex(),
	}

	data, err := json.MarshalIndent(v, "", " ")
	require.NoError(t, err)
	require.NoError(t, os.WriteFile(path, data, 0o644))
}

type variantVector struct {
	HP           int    `json:"hp"`
	D            int    `json:"d"`
	A            int    `json:"a"`
	K            int    `json:"k"`
	SkSeed       string `json:"skSeed"`
	SkPrf        string `json:"skPrf"`
	PkSeed       string `json:"pkSeed"`
	PkRoot       string `json:"pkRoot"`
	EcdsaHash160 string `json:"ecdsaHash160"`
	HybridLock   string `json:"hybridLock"`
	Message      string `json:"message"`
	SlhSig       string `json:"slhSig"`
}

func TestWriteVariantVectors(t *testing.T) {
	path := os.Getenv("QSV_WRITE_VARIANT_VECTORS")
	if path == "" {
		t.Skip("QSV_WRITE_VARIANT_VECTORS not set")
	}

	seed := bytes.Repeat([]byte{0x42}, 32)
	base, err := DeriveKeys(SHA2_128s, seed, 0)
	require.NoError(t, err)

	msg := bytes.Repeat([]byte{0x5a}, 32)
	out := map[string]variantVector{}

	for id, p := range map[string]Params{
		"d2": NewParams("v-d2", 8, 2, 12, 14),
		"d1": NewParams("v-d1", 12, 1, 11, 14),
	} {
		skSeed := labelMAC(seed, "slh/skseed", 0, 0)[:p.N]
		skPrf := labelMAC(seed, "slh/skprf", 0, 0)[:p.N]
		pkSeed := labelMAC(seed, "slh/pkseed", 0, 0)[:p.N]
		key := NewSlhKey(p, skSeed, skPrf, pkSeed)

		out[id] = variantVector{
			HP: p.HP, D: p.D, A: p.A, K: p.K,
			SkSeed: hex.EncodeToString(skSeed), SkPrf: hex.EncodeToString(skPrf),
			PkSeed: hex.EncodeToString(pkSeed), PkRoot: hex.EncodeToString(key.PkRoot),
			EcdsaHash160: hex.EncodeToString(base.EcdsaHash160),
			HybridLock:   hex.EncodeToString(HybridLock(p, base.EcdsaHash160, pkSeed, key.PkRoot)),
			Message:      hex.EncodeToString(msg),
			SlhSig:       hex.EncodeToString(key.Sign(msg)),
		}
	}

	raw, err := json.Marshal(out)
	require.NoError(t, err)
	require.NoError(t, os.WriteFile(path, raw, 0o644))
}
