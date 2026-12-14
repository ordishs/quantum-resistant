package main

import (
	"bytes"
	"encoding/hex"
	"testing"

	ec "github.com/bsv-blockchain/go-sdk/primitives/ec"
	"github.com/bsv-blockchain/go-sdk/script"
	"github.com/bsv-blockchain/go-sdk/transaction"
	"github.com/bsv-blockchain/go-sdk/transaction/template/p2pkh"
	"github.com/stretchr/testify/require"
)

const destAddr = "15g7sX78hq3kVRmQspc2dVykNb8uYCaYUr"

func fundingOutput(t *testing.T) (*ec.PrivateKey, *transaction.Transaction) {
	wallet, err := ec.NewPrivateKey()
	require.NoError(t, err)

	addr, err := script.NewAddressFromPublicKey(wallet.PubKey(), true)
	require.NoError(t, err)

	lock, err := p2pkh.Lock(addr)
	require.NoError(t, err)

	fund := transaction.NewTransaction()
	fund.Version = 1
	fund.AddOutput(&transaction.TransactionOutput{Satoshis: 5000})
	fund.AddOutput(&transaction.TransactionOutput{Satoshis: 96400, LockingScript: lock})
	fund.Outputs[0].LockingScript = lock

	return wallet, fund
}

func signTx1(t *testing.T, wallet *ec.PrivateKey, fund *transaction.Transaction, unsignedHex string) *transaction.Transaction {
	tx, err := transaction.NewTransactionFromHex(unsignedHex)
	require.NoError(t, err)

	tx.Inputs[0].SetSourceTxOutput(fund.Outputs[1])

	unlocker, err := p2pkh.Unlock(wallet, nil)
	require.NoError(t, err)

	us, err := unlocker.Sign(tx, 0)
	require.NoError(t, err)

	tx.Inputs[0].UnlockingScript = us

	return tx
}

func TestFullRoundTrip(t *testing.T) {
	wallet, fund := fundingOutput(t)

	seed := bytes.Repeat([]byte{0x24}, 32)

	st, unsigned, err := newState(seed, fund.TxID().String(), 1, 96400, 100)
	require.NoError(t, err)
	require.Equal(t, uint32(1), unsigned.Inputs[0].SourceTxOutIndex)
	require.Len(t, unsigned.Outputs, 1)
	require.Equal(t, st.LockSats, unsigned.Outputs[0].Satoshis)
	require.Less(t, st.LockSats, uint64(96400))
	require.Greater(t, st.LockSats, uint64(94000))

	signed := signTx1(t, wallet, fund, unsigned.Hex())
	require.NoError(t, verify(signed, true), "tx1 must itself be valid")

	tx2, err := buildTx2(st, signed.Hex(), destAddr, 100)
	require.NoError(t, err)
	require.NoError(t, verify(tx2, true))
	require.NoError(t, verify(tx2, false))

	addr, _ := script.NewAddressFromString(destAddr)
	require.Len(t, tx2.Outputs, 1)
	require.Equal(t, hex.EncodeToString(append(append([]byte{0x76, 0xa9, 0x14}, addr.PublicKeyHash...), 0x88, 0xac)), hex.EncodeToString(*tx2.Outputs[0].LockingScript))
	require.Equal(t, signed.TxID().String(), tx2.Inputs[0].SourceTXID.String())
	require.Greater(t, tx2.Outputs[0].Satoshis, uint64(93000))
	require.GreaterOrEqual(t, (96400-st.LockSats)*1000, uint64(len(signed.Bytes()))*100, "tx1 fee below 100 sat/kB")
	require.GreaterOrEqual(t, (st.LockSats-tx2.Outputs[0].Satoshis)*1000, uint64(len(tx2.Bytes()))*100, "tx2 fee below 100 sat/kB")
	t.Logf("tx1 %d bytes fee %d, tx2 %d bytes fee %d, to-address output %d sats",
		len(signed.Bytes()), 96400-st.LockSats, len(tx2.Bytes()), st.LockSats-tx2.Outputs[0].Satoshis, tx2.Outputs[0].Satoshis)
}

func TestSpendRefusals(t *testing.T) {
	wallet, fund := fundingOutput(t)
	st, unsigned, err := newState(bytes.Repeat([]byte{0x24}, 32), fund.TxID().String(), 1, 96400, 100)
	require.NoError(t, err)

	_, err = buildTx2(st, unsigned.Hex(), destAddr, 100)
	require.ErrorContains(t, err, "not signed")

	signed := signTx1(t, wallet, fund, unsigned.Hex())

	_, err = buildTx2(st, signed.Hex(), "15g7sX78hq3kVRmQspc2dVykNb8uYCaYUq", 100)
	require.Error(t, err, "bad address checksum")

	other := *st
	other.FundTxid = "00" + st.FundTxid[2:]
	_, err = buildTx2(&other, signed.Hex(), destAddr, 100)
	require.ErrorContains(t, err, "expected funding output")

	wrongKey := *st
	wrongKey.LockHex = "00" + st.LockHex[2:]
	_, err = buildTx2(&wrongKey, signed.Hex(), destAddr, 100)
	require.ErrorContains(t, err, "no output with the quantum-safe lock")
}

func TestKeysFileNeverOverwritten(t *testing.T) {
	path := t.TempDir() + "/sub/xfer.json"
	require.NoError(t, writeNew(path, []byte("first")))
	require.Error(t, writeNew(path, []byte("second")))
}

func TestSignFundingWithWifAndHex(t *testing.T) {
	wallet, fund := fundingOutput(t)

	st, unsigned, err := newState(bytes.Repeat([]byte{0x24}, 32), fund.TxID().String(), 1, 96400, 100)
	require.NoError(t, err)

	for name, text := range map[string]string{
		"wif":        wallet.Wif() + "\n",
		"wif prefix": "p2pkh:" + wallet.Wif(),
		"hex":        hex.EncodeToString(wallet.Serialize()),
	} {
		key, err := parseKey(text)
		require.NoError(t, err, name)

		signed, addr, err := signFunding(st, unsigned.Hex(), key)
		require.NoError(t, err, name)

		want, _ := script.NewAddressFromPublicKey(wallet.PubKey(), true)
		require.Equal(t, want.AddressString, addr)

		signed.Inputs[0].SetSourceTxOutput(fund.Outputs[1])
		require.NoError(t, verify(signed, true), name)

		_, err = buildTx2(st, signed.Hex(), destAddr, 100)
		require.NoError(t, err, name)
	}

	_, err = parseKey("not a key")
	require.Error(t, err)

	other, _ := ec.NewPrivateKey()
	wrong, _, err := signFunding(st, unsigned.Hex(), other)
	require.NoError(t, err)
	wrong.Inputs[0].SetSourceTxOutput(fund.Outputs[1])
	require.Error(t, verify(wrong, true), "a key for another address must not satisfy the funding script")
}

func TestRefundKeepsLockAndSeed(t *testing.T) {
	seed := bytes.Repeat([]byte{0x31}, 32)

	txid := "c8e53b4db3eb29c0306176e3cbf1400847f1ca1642ce4ecb24a0c68480086a1d"
	old, _, err := newState(seed, "971c871fdad725f1237b3d5182fe31b45409d52da23594ddb9b52c3384ad9240", 0, 1000000, 100)
	require.NoError(t, err)

	st, tx, err := refund(old, txid, 0, 5000000, 100)
	require.NoError(t, err)
	require.Equal(t, old.Seed, st.Seed)
	require.Equal(t, old.LockHex, st.LockHex)
	require.Equal(t, old.EcdsaHash, st.EcdsaHash)
	require.Equal(t, txid, st.FundTxid)
	require.Equal(t, txid, tx.Inputs[0].SourceTXID.String())
	require.Equal(t, uint64(5000000), st.FundSats)

	tampered := *old
	tampered.LockHex = "00" + old.LockHex[2:]
	_, _, err = refund(&tampered, txid, 0, 5000000, 100)
	require.ErrorContains(t, err, "differs")
}
