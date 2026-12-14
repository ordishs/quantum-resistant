package main

import (
	"bytes"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"

	goscript "github.com/bitcoin-sv/bdk/module/gobdk/script"
	"github.com/bsv-blockchain/go-sdk/chainhash"
	base58 "github.com/bsv-blockchain/go-sdk/compat/base58"
	ec "github.com/bsv-blockchain/go-sdk/primitives/ec"
	"github.com/bsv-blockchain/go-sdk/script"
	"github.com/bsv-blockchain/go-sdk/transaction"
	sighash "github.com/bsv-blockchain/go-sdk/transaction/sighash"
	"github.com/bsv-blockchain/go-sdk/transaction/template/p2pkh"
	"qsv"
)

const (
	netName     = "main"
	blockHeight = int32(1000000)
	utxoHeight  = int32(900000)
	p2pkhInput  = 148
)

var lockParams = qsv.NewParams("d1", 12, 1, 11, 14)

type state struct {
	Seed        string `json:"seed"`
	EcdsaPriv   string `json:"ecdsa_priv"`
	EcdsaPub    string `json:"ecdsa_pub"`
	EcdsaHash   string `json:"ecdsa_hash160"`
	SlhPkSeed   string `json:"slh_pk_seed"`
	SlhPkRoot   string `json:"slh_pk_root"`
	LockHex     string `json:"lock_script"`
	FundTxid    string `json:"fund_txid"`
	FundVout    uint32 `json:"fund_vout"`
	FundSats    uint64 `json:"fund_sats"`
	LockSats    uint64 `json:"lock_sats"`
	Tx1Unsigned string `json:"tx1_unsigned_txid"`
}

func fee(size int, satPerKB uint64) uint64 {
	return (uint64(size)*satPerKB + 999) / 1000
}

func derive(seed []byte) (*qsv.Keys, *qsv.SlhKey, error) {
	keys, err := qsv.DeriveKeys(qsv.SHA2_128s, seed, 0)
	if err != nil {
		return nil, nil, err
	}

	return keys, qsv.NewSlhKey(lockParams, keys.SkSeed, keys.SkPrf, keys.PkSeed), nil
}

func newState(seed []byte, fundTxid string, vout uint32, sats, satPerKB uint64) (*state, *transaction.Transaction, error) {
	keys, slh, err := derive(seed)
	if err != nil {
		return nil, nil, err
	}

	lock := script.Script(qsv.HybridLock(lockParams, keys.EcdsaHash160, slh.PkSeed, slh.PkRoot))

	h, err := chainhash.NewHashFromHex(fundTxid)
	if err != nil {
		return nil, nil, err
	}

	tx := transaction.NewTransaction()
	tx.Version = 1
	tx.AddInput(&transaction.TransactionInput{SourceTXID: h, SourceTxOutIndex: vout, SequenceNumber: 0xffffffff})

	size := len(tx.Bytes()) + 8 + 3 + len(lock) + p2pkhInput + 10
	f := fee(size, satPerKB)

	if sats <= f {
		return nil, nil, errors.New("fee exceeds the input amount")
	}

	tx.AddOutput(&transaction.TransactionOutput{Satoshis: sats - f, LockingScript: &lock})

	st := &state{
		Seed: hex.EncodeToString(seed), EcdsaPriv: hex.EncodeToString(keys.EcdsaPriv),
		EcdsaPub: hex.EncodeToString(keys.EcdsaPub), EcdsaHash: hex.EncodeToString(keys.EcdsaHash160),
		SlhPkSeed: hex.EncodeToString(slh.PkSeed), SlhPkRoot: hex.EncodeToString(slh.PkRoot),
		LockHex: hex.EncodeToString(lock), FundTxid: fundTxid, FundVout: vout, FundSats: sats,
		LockSats: sats - f, Tx1Unsigned: tx.TxID().String(),
	}

	return st, tx, nil
}

func buildTx2(st *state, signedTx1Hex, toAddr string, satPerKB uint64) (*transaction.Transaction, error) {
	tx1, err := transaction.NewTransactionFromHex(signedTx1Hex)
	if err != nil {
		return nil, err
	}

	if len(tx1.Inputs) != 1 || tx1.Inputs[0].SourceTXID.String() != st.FundTxid || tx1.Inputs[0].SourceTxOutIndex != st.FundVout {
		return nil, errors.New("tx1 does not spend the expected funding output")
	}

	if tx1.Inputs[0].UnlockingScript == nil || len(*tx1.Inputs[0].UnlockingScript) == 0 {
		return nil, errors.New("tx1 is not signed")
	}

	vout := -1

	for i, o := range tx1.Outputs {
		if hex.EncodeToString(*o.LockingScript) == st.LockHex {
			vout = i
		}
	}

	if vout < 0 {
		return nil, errors.New("tx1 has no output with the quantum-safe lock")
	}

	if tx1.Outputs[vout].Satoshis != st.LockSats {
		return nil, fmt.Errorf("lock output has %d sats, expected %d", tx1.Outputs[vout].Satoshis, st.LockSats)
	}

	pkh, err := mainnetAddressHash(toAddr)
	if err != nil {
		return nil, err
	}

	dest := script.Script(qsv.P2PKHLock(pkh))

	seed, err := hex.DecodeString(st.Seed)
	if err != nil {
		return nil, err
	}

	keys, slh, err := derive(seed)
	if err != nil {
		return nil, err
	}

	pk, _ := ec.PrivateKeyFromBytes(keys.EcdsaPriv)

	build := func(f uint64) (*transaction.Transaction, error) {
		if st.LockSats <= f {
			return nil, errors.New("fee exceeds the locked amount")
		}

		tx := transaction.NewTransaction()
		tx.Version = 1

		in := &transaction.TransactionInput{SourceTXID: tx1.TxID(), SourceTxOutIndex: uint32(vout), SequenceNumber: 0xffffffff}
		in.SetSourceTxOutput(tx1.Outputs[vout])
		tx.AddInput(in)
		tx.AddOutput(&transaction.TransactionOutput{Satoshis: st.LockSats - f, LockingScript: &dest})

		h, err := tx.CalcInputSignatureHash(0, sighash.AllForkID)
		if err != nil {
			return nil, err
		}

		sig, err := pk.Sign(h)
		if err != nil {
			return nil, err
		}

		ecSig := append(sig.Serialize(), byte(sighash.AllForkID))
		m := sha256.Sum256(ecSig)

		us := script.Script(qsv.HybridUnlock(lockParams, slh.Sign(m[:]), ecSig, keys.EcdsaPub))
		tx.Inputs[0].UnlockingScript = &us

		return tx, nil
	}

	first, err := build(0)
	if err != nil {
		return nil, err
	}

	return build(fee(len(first.Bytes())+4, satPerKB))
}

func mainnetAddressHash(addr string) ([]byte, error) {
	raw, err := base58.Decode(addr)
	if err != nil || len(raw) != 25 {
		return nil, errors.New("address is not valid base58 of 25 bytes")
	}

	if raw[0] != 0x00 {
		return nil, errors.New("address is not a mainnet P2PKH address")
	}

	first := sha256.Sum256(raw[:21])
	second := sha256.Sum256(first[:])

	if !bytes.Equal(second[:4], raw[21:]) {
		return nil, errors.New("address checksum is wrong")
	}

	return raw[1:21], nil
}

func verify(tx *transaction.Transaction, consensus bool) error {
	ef, err := tx.EF()
	if err != nil {
		return err
	}

	return goscript.NewTxValidator(netName).VerifyScript(ef, []int32{utxoHeight}, blockHeight, consensus)
}

func statePath() string {
	home, _ := os.UserHomeDir()

	return filepath.Join(home, ".qsv", "xfer.json")
}

func writeNew(path string, data []byte) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
		return err
	}

	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o600)
	if err != nil {
		return err
	}

	defer f.Close()

	_, err = f.Write(data)

	return err
}

func main() {
	if len(os.Args) < 2 {
		fmt.Println("usage: xfer init|spend [flags]")
		os.Exit(2)
	}

	var err error

	switch os.Args[1] {
	case "init":
		err = cmdInit(os.Args[2:])
	case "spend":
		err = cmdSpend(os.Args[2:])
	case "sign":
		err = cmdSign(os.Args[2:])
	case "fund":
		err = cmdFund(os.Args[2:])
	default:
		err = errors.New("unknown command " + os.Args[1])
	}

	if err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
}

func cmdInit(args []string) error {
	fs := flag.NewFlagSet("init", flag.ExitOnError)
	txid := fs.String("txid", "", "funding txid")
	vout := fs.Uint("vout", 0, "funding output index")
	sats := fs.Uint64("sats", 0, "funding amount in satoshis")
	rate := fs.Uint64("fee", 100, "fee in satoshis per kilobyte")
	_ = fs.Parse(args)

	seed := make([]byte, 32)
	if _, err := rand.Read(seed); err != nil {
		return err
	}

	st, tx, err := newState(seed, *txid, uint32(*vout), *sats, *rate)
	if err != nil {
		return err
	}

	data, _ := json.MarshalIndent(st, "", "  ")
	if err := writeNew(statePath(), data); err != nil {
		return fmt.Errorf("keys not written, refusing to overwrite: %w", err)
	}

	out := filepath.Join(filepath.Dir(statePath()), "tx1_unsigned.hex")
	if err := os.WriteFile(out, []byte(tx.Hex()), 0o600); err != nil {
		return err
	}

	fmt.Printf("keys saved: %s\nlock script: %d bytes\nlock output: %d sats (fee %d)\nunsigned tx1: %s (%d bytes)\n",
		statePath(), len(st.LockHex)/2, st.LockSats, st.FundSats-st.LockSats, out, len(tx.Bytes()))

	return nil
}

func parseKey(s string) (*ec.PrivateKey, error) {
	s = strings.TrimPrefix(strings.TrimSpace(s), "p2pkh:")

	if len(s) == 64 {
		if _, err := hex.DecodeString(s); err == nil {
			return ec.PrivateKeyFromHex(s)
		}
	}

	return ec.PrivateKeyFromWif(s)
}

func signFunding(st *state, unsignedHex string, key *ec.PrivateKey) (*transaction.Transaction, string, error) {
	tx, err := transaction.NewTransactionFromHex(unsignedHex)
	if err != nil {
		return nil, "", err
	}

	if len(tx.Inputs) != 1 || tx.Inputs[0].SourceTXID.String() != st.FundTxid || tx.Inputs[0].SourceTxOutIndex != st.FundVout {
		return nil, "", errors.New("unsigned tx does not spend the expected funding output")
	}

	addr, err := script.NewAddressFromPublicKey(key.PubKey(), true)
	if err != nil {
		return nil, "", err
	}

	lock, err := p2pkh.Lock(addr)
	if err != nil {
		return nil, "", err
	}

	tx.Inputs[0].SetSourceTxOutput(&transaction.TransactionOutput{Satoshis: st.FundSats, LockingScript: lock})

	unlocker, err := p2pkh.Unlock(key, nil)
	if err != nil {
		return nil, "", err
	}

	us, err := unlocker.Sign(tx, 0)
	if err != nil {
		return nil, "", err
	}

	tx.Inputs[0].UnlockingScript = us

	return tx, addr.AddressString, nil
}

func refund(old *state, txid string, vout uint32, sats, satPerKB uint64) (*state, *transaction.Transaction, error) {
	seed, err := hex.DecodeString(old.Seed)
	if err != nil {
		return nil, nil, err
	}

	st, tx, err := newState(seed, txid, vout, sats, satPerKB)
	if err != nil {
		return nil, nil, err
	}

	if st.LockHex != old.LockHex || st.EcdsaPriv != old.EcdsaPriv {
		return nil, nil, errors.New("re-derived lock differs from the saved lock, refusing")
	}

	return st, tx, nil
}

func cmdFund(args []string) error {
	fs := flag.NewFlagSet("fund", flag.ExitOnError)
	txid := fs.String("txid", "", "funding txid")
	vout := fs.Uint("vout", 0, "funding output index")
	sats := fs.Uint64("sats", 0, "funding amount in satoshis")
	rate := fs.Uint64("fee", 100, "fee in satoshis per kilobyte")
	_ = fs.Parse(args)

	raw, err := os.ReadFile(statePath())
	if err != nil {
		return err
	}

	var old state
	if err := json.Unmarshal(raw, &old); err != nil {
		return err
	}

	st, tx, err := refund(&old, *txid, uint32(*vout), *sats, *rate)
	if err != nil {
		return err
	}

	dir := filepath.Dir(statePath())
	stamp := time.Now().UTC().Format("20060102T150405Z")

	if err := writeNew(filepath.Join(dir, "xfer.json."+stamp), raw); err != nil {
		return err
	}

	for _, name := range []string{"tx1_unsigned.hex", "tx1_signed.hex", "tx2_signed.hex"} {
		if err := os.Rename(filepath.Join(dir, name), filepath.Join(dir, name+"."+stamp)); err != nil && !os.IsNotExist(err) {
			return err
		}
	}

	data, _ := json.MarshalIndent(st, "", "  ")
	if err := os.WriteFile(statePath(), data, 0o600); err != nil {
		return err
	}

	if err := os.WriteFile(filepath.Join(dir, "tx1_unsigned.hex"), []byte(tx.Hex()), 0o600); err != nil {
		return err
	}

	fmt.Printf("same lock and keys kept; old state saved as xfer.json.%s\nlock output: %d sats (fee %d)\nunsigned tx1: %d bytes\n",
		stamp, st.LockSats, st.FundSats-st.LockSats, len(tx.Bytes()))

	return nil
}

func cmdSign(args []string) error {
	fs := flag.NewFlagSet("sign", flag.ExitOnError)
	keyFile := fs.String("key", "", "file with the private key (WIF or 64 hex characters)")
	_ = fs.Parse(args)

	raw, err := os.ReadFile(statePath())
	if err != nil {
		return err
	}

	var st state
	if err := json.Unmarshal(raw, &st); err != nil {
		return err
	}

	dir := filepath.Dir(statePath())

	unsigned, err := os.ReadFile(filepath.Join(dir, "tx1_unsigned.hex"))
	if err != nil {
		return err
	}

	kb, err := os.ReadFile(*keyFile)
	if err != nil {
		return err
	}

	key, err := parseKey(string(kb))
	if err != nil {
		return errors.New("key file is not a valid WIF or hex private key")
	}

	tx, addr, err := signFunding(&st, string(trim(unsigned)), key)
	if err != nil {
		return err
	}

	out := filepath.Join(dir, "tx1_signed.hex")
	if err := os.WriteFile(out, []byte(tx.Hex()), 0o600); err != nil {
		return err
	}

	fmt.Printf("signed tx1: %s\ntxid: %s\nsize: %d bytes\nkey address (must match the address that holds the coin): %s\n",
		out, tx.TxID(), len(tx.Bytes()), addr)

	return nil
}

func cmdSpend(args []string) error {
	fs := flag.NewFlagSet("spend", flag.ExitOnError)
	file := fs.String("tx1", "", "file with the signed tx1 hex")
	to := fs.String("to", "", "destination P2PKH address")
	rate := fs.Uint64("fee", 100, "fee in satoshis per kilobyte")
	_ = fs.Parse(args)

	raw, err := os.ReadFile(statePath())
	if err != nil {
		return err
	}

	var st state
	if err := json.Unmarshal(raw, &st); err != nil {
		return err
	}

	txHex, err := os.ReadFile(*file)
	if err != nil {
		return err
	}

	tx, err := buildTx2(&st, string(trim(txHex)), *to, *rate)
	if err != nil {
		return err
	}

	for _, consensus := range []bool{true, false} {
		if err := verify(tx, consensus); err != nil {
			return fmt.Errorf("tx2 rejected by the engine (consensus=%v): %w", consensus, err)
		}
	}

	out := filepath.Join(filepath.Dir(statePath()), "tx2_signed.hex")
	if err := os.WriteFile(out, []byte(tx.Hex()), 0o600); err != nil {
		return err
	}

	fmt.Printf("tx2 accepted by the engine in consensus and policy mode\ntxid: %s\nsize: %d bytes\nfee: %d sats\nfile: %s\n",
		tx.TxID(), len(tx.Bytes()), st.LockSats-tx.Outputs[0].Satoshis, out)

	return nil
}

func trim(b []byte) []byte {
	for len(b) > 0 && (b[len(b)-1] == '\n' || b[len(b)-1] == '\r' || b[len(b)-1] == ' ') {
		b = b[:len(b)-1]
	}

	return b
}
