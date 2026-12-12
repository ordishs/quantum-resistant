package qsv

import (
	"fmt"
	"math/big"
)

const (
	opVerify    = 0x69
	opToAlt     = 0x6b
	opFromAlt   = 0x6c
	op1Add      = 0x8b
	opFalse     = 0x00
	op1Negate   = 0x4f
	opIf        = 0x63
	opEndif     = 0x68
	opDrop      = 0x75
	opDup       = 0x76
	opNip       = 0x77
	opOver      = 0x78
	opPick      = 0x79
	opRoll      = 0x7a
	opRot       = 0x7b
	opSwap      = 0x7c
	opCat       = 0x7e
	opSplit     = 0x7f
	opNum2Bin   = 0x80
	opBin2Num   = 0x81
	opEqual     = 0x87
	opAdd       = 0x93
	opSub       = 0x94
	opDiv       = 0x96
	opMod       = 0x97
	opLTE       = 0xa1
	opSha256    = 0xa8
	pushData1   = 0x4c
	pushData2   = 0x4d
	pushData4   = 0x4e
	opSmallBase = 0x50
)

type Params struct {
	Name string
	N    int
	HP   int
	H    int
	D    int
	A    int
	K    int
	M    int
}

var (
	SHA2_128s = Params{Name: "SLH-DSA-SHA2-128s", N: 16, HP: 9, H: 63, D: 7, A: 12, K: 14, M: 30}
	SHA2_128f = Params{Name: "SLH-DSA-SHA2-128f", N: 16, HP: 3, H: 66, D: 22, A: 6, K: 33, M: 34}
)

const wotsW = 16

func NewParams(name string, hp, d, a, k int) Params {
	p := Params{Name: name, N: 16, HP: hp, H: hp * d, D: d, A: a, K: k}
	p.M = p.l1() + p.l2() + p.l3()

	return p
}

func (p Params) WotsLen() int { return 2*p.N + 3 }

func (p Params) l1() int { return (p.K*p.A + 7) / 8 }

func (p Params) l2() int { return (p.H - p.H/p.D + 7) / 8 }

func (p Params) l3() int { return (p.H + 8*p.D - 1) / (8 * p.D) }

func (p Params) SigSize() int {
	return p.N + p.K*(p.N+p.A*p.N) + p.D*(p.WotsLen()+p.HP)*p.N
}

type emitter struct {
	code  []byte
	stack []string
}

func scriptNum(v *big.Int) []byte {
	if v.Sign() == 0 {
		return nil
	}

	abs := new(big.Int).Abs(v)
	be := abs.Bytes()
	le := make([]byte, len(be))

	for i := range be {
		le[len(be)-1-i] = be[i]
	}

	if le[len(le)-1]&0x80 != 0 {
		if v.Sign() < 0 {
			le = append(le, 0x80)
		} else {
			le = append(le, 0x00)
		}
	} else if v.Sign() < 0 {
		le[len(le)-1] |= 0x80
	}

	return le
}

func (e *emitter) rawPush(data []byte) {
	switch {
	case len(data) == 0:
		e.code = append(e.code, opFalse)
	case len(data) == 1 && data[0] >= 1 && data[0] <= 16:
		e.code = append(e.code, opSmallBase+data[0])
	case len(data) == 1 && data[0] == 0x81:
		e.code = append(e.code, op1Negate)
	case len(data) <= 75:
		e.code = append(e.code, byte(len(data)))
		e.code = append(e.code, data...)
	case len(data) <= 0xff:
		e.code = append(e.code, pushData1, byte(len(data)))
		e.code = append(e.code, data...)
	case len(data) <= 0xffff:
		e.code = append(e.code, pushData2, byte(len(data)), byte(len(data)>>8))
		e.code = append(e.code, data...)
	default:
		e.code = append(e.code, pushData4, byte(len(data)), byte(len(data)>>8), byte(len(data)>>16), byte(len(data)>>24))
		e.code = append(e.code, data...)
	}
}

func (e *emitter) rawNum(n int) {
	e.rawPush(scriptNum(big.NewInt(int64(n))))
}

func (e *emitter) push(data []byte, name string) {
	e.rawPush(data)
	e.stack = append(e.stack, name)
}

func (e *emitter) pushInt(v *big.Int, name string) {
	e.rawPush(scriptNum(v))
	e.stack = append(e.stack, name)
}

func (e *emitter) pushSmall(n int, name string) {
	e.rawNum(n)
	e.stack = append(e.stack, name)
}

func (e *emitter) emit(b byte) {
	e.code = append(e.code, b)
}

func (e *emitter) pop(n int) {
	if len(e.stack) < n {
		panic(fmt.Sprintf("symbolic stack underflow: have %d need %d", len(e.stack), n))
	}

	e.stack = e.stack[:len(e.stack)-n]
}

func (e *emitter) depthOf(name string) int {
	for i := len(e.stack) - 1; i >= 0; i-- {
		if e.stack[i] == name {
			return len(e.stack) - 1 - i
		}
	}

	panic(fmt.Sprintf("unknown stack item %q", name))
}

func (e *emitter) name(name string) {
	e.stack[len(e.stack)-1] = name
}

func (e *emitter) nameAt(fromTop int, name string) {
	e.stack[len(e.stack)-1-fromTop] = name
}

func (e *emitter) cat() {
	e.emit(opCat)
	e.pop(2)
	e.stack = append(e.stack, "")
}

func (e *emitter) swap() {
	e.emit(opSwap)
	n := len(e.stack)
	e.stack[n-1], e.stack[n-2] = e.stack[n-2], e.stack[n-1]
}

func (e *emitter) rot() {
	e.emit(opRot)
	n := len(e.stack)
	a, b, c := e.stack[n-3], e.stack[n-2], e.stack[n-1]
	e.stack[n-3], e.stack[n-2], e.stack[n-1] = b, c, a
}

func (e *emitter) drop() {
	e.emit(opDrop)
	e.pop(1)
}

func (e *emitter) nip() {
	e.emit(opNip)
	n := len(e.stack)
	e.stack[n-2] = e.stack[n-1]
	e.pop(1)
}

func (e *emitter) dup() {
	e.emit(opDup)
	e.stack = append(e.stack, "")
}

func (e *emitter) unary(op byte) {
	e.emit(op)
	e.pop(1)
	e.stack = append(e.stack, "")
}

func (e *emitter) binary(op byte) {
	e.emit(op)
	e.pop(2)
	e.stack = append(e.stack, "")
}

func (e *emitter) sha256() { e.unary(opSha256) }

func (e *emitter) split(pos int) {
	e.rawNum(pos)
	e.emit(opSplit)
	e.pop(1)
	e.stack = append(e.stack, "", "")
}

func (e *emitter) trunc(n int) {
	e.rawNum(n)
	e.emit(opSplit)
	e.emit(opDrop)
}

func (e *emitter) pick(name string) {
	d := e.depthOf(name)

	switch d {
	case 0:
		e.emit(opDup)
	case 1:
		e.emit(opOver)
	default:
		e.rawNum(d)
		e.emit(opPick)
	}

	e.stack = append(e.stack, "")
}

func (e *emitter) roll(name string) {
	d := e.depthOf(name)

	switch d {
	case 0:
		return
	case 1:
		e.emit(opSwap)
	case 2:
		e.emit(opRot)
	default:
		e.rawNum(d)
		e.emit(opRoll)
	}

	idx := len(e.stack) - 1 - d
	item := e.stack[idx]
	copy(e.stack[idx:], e.stack[idx+1:])
	e.stack[len(e.stack)-1] = item
}

func (e *emitter) dropNamed(name string) {
	e.roll(name)
	e.drop()
}

func (e *emitter) reverse(n int) {
	if n <= 1 {
		return
	}

	for i := 0; i < n-1; i++ {
		e.split(1)
	}

	for i := 0; i < n-1; i++ {
		e.swap()
		e.cat()
	}
}

func (e *emitter) beToNum(nbytes int) {
	e.reverse(nbytes)
	e.push([]byte{0x00}, "")
	e.cat()
	e.unary(opBin2Num)
}

func (e *emitter) numToBE(width int) {
	e.rawNum(width)
	e.emit(opNum2Bin)
	e.pop(1)
	e.stack = append(e.stack, "")
	e.reverse(width)
}

func (e *emitter) divConst(v *big.Int) {
	e.pushInt(v, "")
	e.binary(opDiv)
}

func (e *emitter) modConst(v *big.Int) {
	e.pushInt(v, "")
	e.binary(opMod)
}

func pow2(n int) *big.Int {
	return new(big.Int).Lsh(big.NewInt(1), uint(n))
}

func be4(v int) []byte {
	return []byte{byte(v >> 24), byte(v >> 16), byte(v >> 8), byte(v)}
}

type gen struct {
	e        emitter
	p        Params
	pkSeed   []byte
	pkRoot   []byte
	seedPad  []byte
	counting bool
	rawMsg   bool
}

func consumptionOrder(p Params) []string {
	var order []string

	order = append(order, "M", "R")

	for i := 0; i < p.K; i++ {
		order = append(order, fmt.Sprintf("fsk%d", i))

		for j := 0; j < p.A; j++ {
			order = append(order, fmt.Sprintf("fau%d_%d", i, j))
		}
	}

	for l := 0; l < p.D; l++ {
		for c := 0; c < p.WotsLen(); c++ {
			order = append(order, fmt.Sprintf("w%d_%d", l, c))
		}

		for k := 0; k < p.HP; k++ {
			order = append(order, fmt.Sprintf("hau%d_%d", l, k))
		}
	}

	return order
}

func GenerateLock(p Params, pkSeed, pkRoot []byte) []byte {
	return generateLock(p, pkSeed, pkRoot, -1)
}

func GenerateLockCounting(p Params, pkSeed, pkRoot []byte, bound int) []byte {
	return generateLock(p, pkSeed, pkRoot, bound)
}

func generateLock(p Params, pkSeed, pkRoot []byte, bound int) []byte {
	g := &gen{p: p, pkSeed: pkSeed, pkRoot: pkRoot, counting: bound >= 0}

	return g.lock(bound)
}

func (g *gen) lock(bound int) []byte {
	p := g.p
	pkSeed := g.pkSeed

	g.seedPad = make([]byte, 64)
	copy(g.seedPad, pkSeed)

	order := consumptionOrder(p)

	for i := len(order) - 1; i >= 0; i-- {
		g.e.stack = append(g.e.stack, order[i])
	}

	if g.counting {
		g.e.rawNum(0)
		g.e.emit(opToAlt)
	}

	g.hashMessage()
	g.parseDigest()
	g.fors()

	for l := 0; l < p.D; l++ {
		g.layer(l)
	}

	if g.counting {
		g.e.emit(opFromAlt)
		g.e.rawNum(bound)
		g.e.emit(opLTE)
		g.e.emit(opVerify)
	}

	if len(g.e.stack) != 1 {
		panic(fmt.Sprintf("final stack has %d items: %v", len(g.e.stack), g.e.stack))
	}

	return g.e.code
}

func (g *gen) hashMessage() {
	e := &g.e

	e.roll("M")

	if !g.rawMsg {
		e.push([]byte{0x00, 0x00}, "")
		e.swap()
		e.cat()
	}

	sr := append(append([]byte{}, g.pkSeed...), g.pkRoot...)
	e.push(sr, "")
	e.swap()
	e.cat()

	e.pick("R")
	e.swap()
	e.cat()
	e.sha256()
	e.name("inner")

	e.roll("R")
	e.push(g.pkSeed, "")
	e.cat()
	e.swap()
	e.cat()

	blocks := (g.p.M + 31) / 32

	switch blocks {
	case 1:
		e.push(be4(0), "")
		e.cat()
		e.sha256()
	case 2:
		e.dup()
		e.push(be4(0), "")
		e.cat()
		e.sha256()
		e.swap()
		e.push(be4(1), "")
		e.cat()
		e.sha256()
		e.cat()
	default:
		panic("unsupported mask length")
	}

	e.split(g.p.M)
	e.drop()
	e.name("digest")
}

func (g *gen) parseDigest() {
	e := &g.e
	p := g.p

	e.split(p.l1())
	e.nameAt(1, "md")
	e.nameAt(0, "rest")

	if p.l2() == 0 {
		e.name("lb")
		e.beToNum(p.l3())
		e.modConst(pow2(p.H / p.D))
		e.name("leaf")
		e.pushInt(big.NewInt(0), "tree")
	} else {
		e.split(p.l2())
		e.nameAt(1, "tb")
		e.nameAt(0, "lb")

		e.beToNum(p.l3())
		e.modConst(pow2(p.H / p.D))
		e.name("leaf")

		e.roll("tb")
		e.beToNum(p.l2())
		e.modConst(pow2(p.H - p.H/p.D))
		e.name("tree")
	}

	e.roll("md")
	e.beToNum(p.l1())
	e.name("md")
}
