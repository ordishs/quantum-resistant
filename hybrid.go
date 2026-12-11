package qsv

import (
	"bytes"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"math/big"

	ec "github.com/bsv-blockchain/go-sdk/primitives/ec"
	hash "github.com/bsv-blockchain/go-sdk/primitives/hash"
	"github.com/cloudflare/circl/sign/slhdsa"
)

const (
	opHash160        = 0xa9
	opEqualVerify    = 0x88
	opCheckSigVerify = 0xad
)

var secp256k1Order, _ = new(big.Int).SetString("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141", 16)

type Keys struct {
	EcdsaPriv    []byte
	EcdsaPub     []byte
	EcdsaHash160 []byte
	SkSeed       []byte
	SkPrf        []byte
	PkSeed       []byte
	PkRoot       []byte
	Slh          slhdsa.PrivateKey
	SlhPub       slhdsa.PublicKey
}

func labelMAC(seed []byte, name string, index uint32, counter byte) []byte {
	mac := hmac.New(sha256.New, seed)
	mac.Write([]byte("qsv/" + name + "/"))

	var idx [4]byte
	binary.BigEndian.PutUint32(idx[:], index)
	mac.Write(idx[:])
	mac.Write([]byte{counter})

	return mac.Sum(nil)
}

func DeriveKeys(p Params, seed []byte, index uint32) (*Keys, error) {
	k := &Keys{}

	for counter := 0; counter < 256; counter++ {
		cand := labelMAC(seed, "ecdsa", index, byte(counter))
		v := new(big.Int).SetBytes(cand)

		if v.Sign() > 0 && v.Cmp(secp256k1Order) < 0 {
			k.EcdsaPriv = cand

			break
		}
	}

	if k.EcdsaPriv == nil {
		return nil, fmt.Errorf("no valid ECDSA scalar found")
	}

	priv, pub := ec.PrivateKeyFromBytes(k.EcdsaPriv)
	_ = priv

	k.EcdsaPub = pub.Compressed()
	k.EcdsaHash160 = hash.Hash160(k.EcdsaPub)

	k.SkSeed = labelMAC(seed, "slh/skseed", index, 0)[:p.N]
	k.SkPrf = labelMAC(seed, "slh/skprf", index, 0)[:p.N]
	k.PkSeed = labelMAC(seed, "slh/pkseed", index, 0)[:p.N]

	random := bytes.NewReader(bytes.Join([][]byte{k.SkSeed, k.SkPrf, k.PkSeed}, nil))

	slhPub, slhPriv, err := slhdsa.GenerateKey(random, circlID(p))
	if err != nil {
		return nil, err
	}

	raw, err := slhPub.MarshalBinary()
	if err != nil {
		return nil, err
	}

	if !bytes.Equal(raw[:p.N], k.PkSeed) {
		return nil, fmt.Errorf("public seed mismatch")
	}

	k.PkRoot = raw[p.N:]
	k.Slh = slhPriv
	k.SlhPub = slhPub

	return k, nil
}

func HybridLock(p Params, pubKeyHash, pkSeed, pkRoot []byte) []byte {
	var e emitter

	e.emit(opDup)
	e.emit(opHash160)
	e.rawPush(pubKeyHash)
	e.emit(opEqualVerify)
	e.emit(opOver)
	e.emit(opSha256)
	e.emit(opToAlt)
	e.emit(opCheckSigVerify)
	e.emit(opFromAlt)

	return append(e.code, GenerateLock(p, pkSeed, pkRoot)...)
}

func HybridUnlock(p Params, slhSig, ecdsaSigWithType, pubKey []byte) []byte {
	items := sigItems(p, slhSig)
	order := consumptionOrder(p)[1:]

	var e emitter

	for i := len(order) - 1; i >= 0; i-- {
		e.rawPush(items[order[i]])
	}

	e.rawPush(ecdsaSigWithType)
	e.rawPush(pubKey)

	return e.code
}

func P2PKHLock(pubKeyHash []byte) []byte {
	var e emitter

	e.emit(opDup)
	e.emit(opHash160)
	e.rawPush(pubKeyHash)
	e.emit(opEqualVerify)
	e.emit(0xac)

	return e.code
}

func circlID(p Params) slhdsa.ID {
	switch p.Name {
	case SHA2_128s.Name:
		return slhdsa.SHA2_128s
	case SHA2_128f.Name:
		return slhdsa.SHA2_128f
	}

	panic("unknown parameter set")
}
