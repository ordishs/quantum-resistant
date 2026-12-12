package qsv

import (
	"crypto/hmac"
	"crypto/sha256"
	"encoding/binary"
	"math/big"
)

const (
	tWotsHash  = 0
	tWotsPk    = 1
	tTree      = 2
	tForsTree  = 3
	tForsRoots = 4
	tWotsPrf   = 5
	tForsPrf   = 6
)

type SlhKey struct {
	P      Params
	SkSeed []byte
	SkPrf  []byte
	PkSeed []byte
	PkRoot []byte
}

type adrs [22]byte

func (a *adrs) setLayer(l int) { a[0] = byte(l) }

func (a *adrs) setTree(t uint64) { binary.BigEndian.PutUint64(a[1:9], t) }

func (a *adrs) setType(t byte) {
	a[9] = t

	for i := 10; i < 22; i++ {
		a[i] = 0
	}
}

func (a *adrs) setKeypair(v uint32) { binary.BigEndian.PutUint32(a[10:14], v) }

func (a *adrs) keypair() uint32 { return binary.BigEndian.Uint32(a[10:14]) }

func (a *adrs) setChain(v uint32) { binary.BigEndian.PutUint32(a[14:18], v) }

func (a *adrs) setHeight(v uint32) { binary.BigEndian.PutUint32(a[14:18], v) }

func (a *adrs) setHash(v uint32) { binary.BigEndian.PutUint32(a[18:22], v) }

func (a *adrs) setIndex(v uint32) { binary.BigEndian.PutUint32(a[18:22], v) }

type slhCtx struct {
	p      Params
	pad    []byte
	skSeed []byte
}

func newCtx(p Params, pkSeed, skSeed []byte) *slhCtx {
	pad := make([]byte, 64)
	copy(pad, pkSeed)

	return &slhCtx{p: p, pad: pad, skSeed: skSeed}
}

func (c *slhCtx) h(parts ...[]byte) []byte {
	hh := sha256.New()
	hh.Write(c.pad)

	for _, p := range parts {
		hh.Write(p)
	}

	return hh.Sum(nil)[:c.p.N]
}

func (c *slhCtx) chain(x []byte, i, s int, a *adrs) []byte {
	tmp := x

	for j := i; j < i+s; j++ {
		a.setHash(uint32(j))
		tmp = c.h(a[:], tmp)
	}

	return tmp
}

func wotsDigitsOf(p Params, msg []byte) []int {
	d := make([]int, 0, p.WotsLen())
	sum := 0

	for _, b := range msg {
		d = append(d, int(b>>4), int(b&15))
		sum += int(b>>4) + int(b&15)
	}

	csum := 2*p.N*(wotsW-1) - sum

	return append(d, (csum>>8)&15, (csum>>4)&15, csum&15)
}

func (c *slhCtx) wotsSk(a *adrs, chainIdx int) []byte {
	sk := *a
	sk.setType(tWotsPrf)
	sk.setKeypair(a.keypair())
	sk.setChain(uint32(chainIdx))

	return c.h(sk[:], c.skSeed)
}

func (c *slhCtx) wotsPkGen(a *adrs) []byte {
	parts := make([][]byte, 0, c.p.WotsLen()+1)

	for i := 0; i < c.p.WotsLen(); i++ {
		sk := c.wotsSk(a, i)
		a.setChain(uint32(i))
		parts = append(parts, c.chain(sk, 0, wotsW-1, a))
	}

	pk := *a
	pk.setType(tWotsPk)
	pk.setKeypair(a.keypair())

	return c.h(append([][]byte{pk[:]}, parts...)...)
}

func (c *slhCtx) wotsSign(msg []byte, a *adrs) [][]byte {
	digits := wotsDigitsOf(c.p, msg)
	sig := make([][]byte, c.p.WotsLen())

	for i := range sig {
		sk := c.wotsSk(a, i)
		a.setChain(uint32(i))
		sig[i] = c.chain(sk, 0, digits[i], a)
	}

	return sig
}

func (c *slhCtx) wotsPkFromSig(sig [][]byte, msg []byte, a *adrs) []byte {
	digits := wotsDigitsOf(c.p, msg)
	parts := make([][]byte, 0, c.p.WotsLen()+1)

	for i := 0; i < c.p.WotsLen(); i++ {
		a.setChain(uint32(i))
		parts = append(parts, c.chain(sig[i], digits[i], wotsW-1-digits[i], a))
	}

	pk := *a
	pk.setType(tWotsPk)
	pk.setKeypair(a.keypair())

	return c.h(append([][]byte{pk[:]}, parts...)...)
}

func (c *slhCtx) xmssNode(i, z int, a *adrs) []byte {
	if z == 0 {
		a.setType(tWotsHash)
		a.setKeypair(uint32(i))

		return c.wotsPkGen(a)
	}

	l := c.xmssNode(2*i, z-1, a)
	r := c.xmssNode(2*i+1, z-1, a)

	a.setType(tTree)
	a.setHeight(uint32(z))
	a.setIndex(uint32(i))

	return c.h(a[:], l, r)
}

type xmssSig struct {
	wots [][]byte
	auth [][]byte
}

func (c *slhCtx) xmssSign(msg []byte, idx int, a *adrs) xmssSig {
	auth := make([][]byte, c.p.HP)

	for j := 0; j < c.p.HP; j++ {
		auth[j] = c.xmssNode((idx>>j)^1, j, a)
	}

	a.setType(tWotsHash)
	a.setKeypair(uint32(idx))

	return xmssSig{wots: c.wotsSign(msg, a), auth: auth}
}

func (c *slhCtx) xmssPkFromSig(idx int, sig xmssSig, msg []byte, a *adrs) []byte {
	a.setType(tWotsHash)
	a.setKeypair(uint32(idx))

	node := c.wotsPkFromSig(sig.wots, msg, a)
	a.setType(tTree)

	treeIdx := idx

	for k := 0; k < c.p.HP; k++ {
		a.setHeight(uint32(k + 1))

		if (idx>>k)&1 == 0 {
			treeIdx >>= 1
			a.setIndex(uint32(treeIdx))
			node = c.h(a[:], node, sig.auth[k])
		} else {
			treeIdx = (treeIdx - 1) >> 1
			a.setIndex(uint32(treeIdx))
			node = c.h(a[:], sig.auth[k], node)
		}
	}

	return node
}

func (c *slhCtx) forsSk(a *adrs, idx int) []byte {
	sk := *a
	sk.setType(tForsPrf)
	sk.setKeypair(a.keypair())
	sk.setIndex(uint32(idx))

	return c.h(sk[:], c.skSeed)
}

func (c *slhCtx) forsNode(i, z int, a *adrs) []byte {
	if z == 0 {
		sk := c.forsSk(a, i)
		a.setHeight(0)
		a.setIndex(uint32(i))

		return c.h(a[:], sk)
	}

	l := c.forsNode(2*i, z-1, a)
	r := c.forsNode(2*i+1, z-1, a)

	a.setHeight(uint32(z))
	a.setIndex(uint32(i))

	return c.h(a[:], l, r)
}

func (p Params) forsIndices(md []byte) []int {
	out := make([]int, p.K)
	bits := 0
	total := uint64(0)
	pos := 0
	mask := uint64(1)<<uint(p.A) - 1

	for i := 0; i < p.K; i++ {
		for bits < p.A {
			total = (total << 8) | uint64(md[pos])
			pos++
			bits += 8
		}

		bits -= p.A
		out[i] = int((total >> uint(bits)) & mask)
		total &= (uint64(1) << uint(bits)) - 1
	}

	return out
}

type forsTreeSig struct {
	sk   []byte
	auth [][]byte
}

func (c *slhCtx) forsSign(md []byte, a *adrs) []forsTreeSig {
	idxs := c.p.forsIndices(md)
	out := make([]forsTreeSig, c.p.K)

	for i := 0; i < c.p.K; i++ {
		sk := c.forsSk(a, i*(1<<uint(c.p.A))+idxs[i])
		auth := make([][]byte, c.p.A)

		for j := 0; j < c.p.A; j++ {
			s := (idxs[i] >> j) ^ 1
			auth[j] = c.forsNode(i*(1<<uint(c.p.A-j))+s, j, a)
		}

		out[i] = forsTreeSig{sk: sk, auth: auth}
	}

	return out
}

func (c *slhCtx) forsPkFromSig(trees []forsTreeSig, md []byte, a *adrs) []byte {
	idxs := c.p.forsIndices(md)
	roots := make([][]byte, 0, c.p.K+1)

	for i := 0; i < c.p.K; i++ {
		treeIdx := i*(1<<uint(c.p.A)) + idxs[i]

		a.setHeight(0)
		a.setIndex(uint32(treeIdx))

		node := c.h(a[:], trees[i].sk)

		for j := 0; j < c.p.A; j++ {
			if (idxs[i]>>j)&1 == 0 {
				treeIdx >>= 1
				a.setHeight(uint32(j + 1))
				a.setIndex(uint32(treeIdx))
				node = c.h(a[:], node, trees[i].auth[j])
			} else {
				treeIdx = (treeIdx - 1) >> 1
				a.setHeight(uint32(j + 1))
				a.setIndex(uint32(treeIdx))
				node = c.h(a[:], trees[i].auth[j], node)
			}
		}

		roots = append(roots, node)
	}

	ra := *a
	ra.setType(tForsRoots)
	ra.setKeypair(a.keypair())

	return c.h(append([][]byte{ra[:]}, roots...)...)
}

func NewSlhKey(p Params, skSeed, skPrf, pkSeed []byte) *SlhKey {
	c := newCtx(p, pkSeed, skSeed)

	var a adrs

	a.setLayer(p.D - 1)

	return &SlhKey{P: p, SkSeed: skSeed, SkPrf: skPrf, PkSeed: pkSeed, PkRoot: c.xmssNode(0, p.HP, &a)}
}

func (k *SlhKey) digest(r, mp []byte) []byte {
	p := k.P
	inner := sha256.Sum256(concatBytes(r, k.PkSeed, k.PkRoot, mp))
	seed := concatBytes(r, k.PkSeed, inner[:])

	var out []byte

	for ctr := uint32(0); len(out) < p.M; ctr++ {
		var cb [4]byte

		binary.BigEndian.PutUint32(cb[:], ctr)
		s := sha256.Sum256(concatBytes(seed, cb[:]))
		out = append(out, s[:]...)
	}

	return out[:p.M]
}

func concatBytes(parts ...[]byte) []byte {
	var out []byte

	for _, p := range parts {
		out = append(out, p...)
	}

	return out
}

func (k *SlhKey) Sign(msg []byte) []byte {
	return k.SignInternal(append([]byte{0, 0}, msg...), k.PkSeed)
}

func (k *SlhKey) SignInternal(mp, optRand []byte) []byte {
	p := k.P

	mac := hmac.New(sha256.New, k.SkPrf)
	mac.Write(optRand)
	mac.Write(mp)
	r := mac.Sum(nil)[:p.N]

	dg := k.digest(r, mp)
	md := dg[:p.l1()]
	treeBits := p.H - p.HP
	idxTree := new(big.Int).SetBytes(dg[p.l1() : p.l1()+p.l2()])
	idxTree.And(idxTree, new(big.Int).Sub(pow2(treeBits), big.NewInt(1)))

	idxLeafBig := new(big.Int).SetBytes(dg[p.l1()+p.l2():])
	idxLeafBig.And(idxLeafBig, new(big.Int).Sub(pow2(p.HP), big.NewInt(1)))

	tree := idxTree.Uint64()
	leaf := int(idxLeafBig.Uint64())

	c := newCtx(p, k.PkSeed, k.SkSeed)

	var fa adrs

	fa.setTree(tree)
	fa.setType(tForsTree)
	fa.setKeypair(uint32(leaf))

	forsTrees := c.forsSign(md, &fa)
	root := c.forsPkFromSig(forsTrees, md, &fa)

	var ha adrs

	ha.setTree(tree)

	layers := make([]xmssSig, p.D)

	for j := 0; j < p.D; j++ {
		if j > 0 {
			leaf = int(tree & (1<<uint(p.HP) - 1))
			tree >>= uint(p.HP)
			ha.setLayer(j)
			ha.setTree(tree)
		}

		layers[j] = c.xmssSign(root, leaf, &ha)

		if j < p.D-1 {
			root = c.xmssPkFromSig(leaf, layers[j], root, &ha)
		}
	}

	sig := append([]byte{}, r...)

	for _, t := range forsTrees {
		sig = append(sig, t.sk...)

		for _, a := range t.auth {
			sig = append(sig, a...)
		}
	}

	for _, l := range layers {
		for _, w := range l.wots {
			sig = append(sig, w...)
		}

		for _, a := range l.auth {
			sig = append(sig, a...)
		}
	}

	return sig
}
