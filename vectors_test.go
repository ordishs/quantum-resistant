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
