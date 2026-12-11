package qsv

import (
	"fmt"
	"math/big"
)

func (e *emitter) rename(oldName, newName string) {
	for i := len(e.stack) - 1; i >= 0; i-- {
		if e.stack[i] == oldName {
			e.stack[i] = newName

			return
		}
	}

	panic(fmt.Sprintf("unknown stack item %q", oldName))
}

func (g *gen) addrBytes() {
	e := &g.e

	e.pick("tree")
	e.numToBE(8)
	e.name("treeB")

	e.pick("leaf")
	e.numToBE(4)
	e.name("leafB")
}

func (g *gen) prefix(layer int, typ byte, withLeaf bool, tail []byte, name string) {
	e := &g.e

	head := append(append([]byte{}, g.seedPad...), byte(layer))
	e.push(head, "")
	e.pick("treeB")
	e.cat()
	e.push([]byte{typ}, "")
	e.cat()

	if withLeaf {
		e.pick("leafB")
		e.cat()
	}

	if len(tail) > 0 {
		e.push(tail, "")
		e.cat()
	}

	e.name(name)
}

func (g *gen) condSwap(bitName string, shift int) {
	e := &g.e

	e.pick(bitName)

	if shift > 0 {
		e.divConst(pow2(shift))
	}

	e.modConst(big.NewInt(2))
	e.emit(opIf)
	e.emit(opSwap)
	e.emit(opEndif)
	e.pop(1)

	n := len(e.stack)
	e.stack[n-1] = ""
	e.stack[n-2] = ""
}

func (g *gen) hashTree(prefixName string, height int, indexName string, indexShift int) {
	e := &g.e

	e.pick(indexName)
	e.divConst(pow2(indexShift))
	e.numToBE(4)
	e.push(be4(height), "")
	e.swap()
	e.cat()
	e.pick(prefixName)
	e.swap()
	e.cat()
	e.swap()
	e.cat()
	e.sha256()
	e.trunc(g.p.N)
}

func (g *gen) fors() {
	e := &g.e
	p := g.p

	g.addrBytes()
	g.prefix(0, 3, true, nil, "PF")
	g.prefix(0, 4, true, make([]byte, 8), "PR")

	for i := 0; i < p.K; i++ {
		shift := 8*p.l1() - (i+1)*p.A

		e.pick("md")

		if shift > 0 {
			e.divConst(pow2(shift))
		}

		e.modConst(pow2(p.A))
		e.name("idx")

		e.pick("idx")
		e.pushInt(new(big.Int).Lsh(big.NewInt(int64(i)), uint(p.A)), "")
		e.binary(opAdd)
		e.name("ti")

		e.roll(fmt.Sprintf("fsk%d", i))
		e.pick("ti")
		e.numToBE(4)
		e.push(be4(0), "")
		e.swap()
		e.cat()
		e.pick("PF")
		e.swap()
		e.cat()
		e.swap()
		e.cat()
		e.sha256()
		e.trunc(p.N)
		e.name("node")

		for j := 0; j < p.A; j++ {
			e.roll(fmt.Sprintf("fau%d_%d", i, j))
			g.condSwap("idx", j)
			e.cat()
			g.hashTree("PF", j+1, "ti", j+1)
			e.name("node")
		}

		if i == 0 {
			e.name("froots")
		} else {
			e.roll("froots")
			e.swap()
			e.cat()
			e.name("froots")
		}

		e.dropNamed("ti")
		e.dropNamed("idx")
	}

	e.roll("PR")
	e.swap()
	e.cat()
	e.sha256()
	e.trunc(p.N)
	e.name("node")

	e.dropNamed("PF")
	e.dropNamed("md")
	e.dropNamed("treeB")
	e.dropNamed("leafB")
}

func dg(i int) string { return fmt.Sprintf("dg%d", i) }

func (g *gen) digits() {
	e := &g.e
	p := g.p

	e.roll("node")

	for t := 0; t < p.N; t++ {
		e.split(1)
		e.swap()
		e.push([]byte{0x00}, "")
		e.cat()
		e.unary(opBin2Num)
		e.dup()
		e.divConst(big.NewInt(16))
		e.swap()
		e.modConst(big.NewInt(16))
		e.nameAt(1, dg(2*t))
		e.nameAt(0, dg(2*t+1))
		e.rot()
	}

	e.drop()

	e.pushSmall(0, "")

	for i := 0; i < 2*p.N; i++ {
		e.pick(dg(i))
		e.binary(opAdd)
	}

	e.pushInt(big.NewInt(int64(2*p.N*(wotsW-1))), "")
	e.swap()
	e.binary(opSub)

	e.dup()
	e.divConst(big.NewInt(256))
	e.modConst(big.NewInt(16))
	e.swap()
	e.dup()
	e.divConst(big.NewInt(16))
	e.modConst(big.NewInt(16))
	e.swap()
	e.modConst(big.NewInt(16))

	e.nameAt(2, dg(2*p.N))
	e.nameAt(1, dg(2*p.N+1))
	e.nameAt(0, dg(2*p.N+2))
}

func (g *gen) chainBlocks() {
	e := &g.e
	p := g.p

	for s := 0; s < wotsW-1; s++ {
		e.emit(opDup)
		e.rawNum(s)
		e.emit(opLTE)
		e.emit(opIf)
		e.emit(opSwap)
		e.rawNum(2)
		e.emit(opPick)

		if s == 0 {
			e.rawPush([]byte{0x00})
		} else {
			e.rawNum(s)
		}

		e.emit(opCat)
		e.emit(opSwap)
		e.emit(opCat)
		e.emit(opSha256)

		if g.counting {
			e.emit(opFromAlt)
			e.emit(op1Add)
			e.emit(opToAlt)
		}

		e.rawNum(p.N)
		e.emit(opSplit)
		e.emit(opDrop)
		e.emit(opSwap)
		e.emit(opEndif)
	}
}

func (g *gen) layer(l int) {
	e := &g.e
	p := g.p

	g.addrBytes()
	g.prefix(l, 0, true, nil, "PW")
	g.prefix(l, 1, true, make([]byte, 8), "PKp")
	g.prefix(l, 2, false, make([]byte, 4), "PT")
	e.dropNamed("treeB")
	e.dropNamed("leafB")

	g.digits()

	for c := 0; c < p.WotsLen(); c++ {
		suffix := append(be4(c), 0x00, 0x00, 0x00)

		e.pick("PW")
		e.push(suffix, "")
		e.cat()
		e.name("Pc")

		e.roll(fmt.Sprintf("w%d_%d", l, c))
		e.roll(dg(c))

		g.chainBlocks()

		e.drop()
		e.nip()

		if c == 0 {
			e.name("accW")
		} else {
			e.roll("accW")
			e.swap()
			e.cat()
			e.name("accW")
		}
	}

	e.roll("PKp")
	e.swap()
	e.cat()
	e.sha256()
	e.trunc(p.N)
	e.name("cur")

	for k := 0; k < p.HP; k++ {
		e.roll(fmt.Sprintf("hau%d_%d", l, k))
		g.condSwap("leaf", k)
		e.cat()
		g.hashTree("PT", k+1, "leaf", k+1)
		e.name("cur")
	}

	e.rename("cur", "node")
	e.dropNamed("PW")
	e.dropNamed("PT")

	if l < p.D-1 {
		e.pick("tree")
		e.modConst(pow2(p.HP))
		e.name("leaf2")

		e.pick("tree")
		e.divConst(pow2(p.HP))
		e.name("tree2")

		e.dropNamed("leaf")
		e.dropNamed("tree")
		e.rename("leaf2", "leaf")
		e.rename("tree2", "tree")

		return
	}

	e.dropNamed("leaf")
	e.dropNamed("tree")
	e.push(g.pkRoot, "")
	e.binary(opEqual)
}

func BuildUnlock(p Params, sig, msg []byte) []byte {
	items := sigItems(p, sig)
	items["M"] = msg

	var e emitter

	order := consumptionOrder(p)

	for i := len(order) - 1; i >= 0; i-- {
		e.rawPush(items[order[i]])
	}

	return e.code
}

func sigItems(p Params, sig []byte) map[string][]byte {
	items := map[string][]byte{}
	off := 0

	take := func(n int) []byte {
		b := sig[off : off+n]
		off += n

		return b
	}

	items["R"] = take(p.N)

	for i := 0; i < p.K; i++ {
		items[fmt.Sprintf("fsk%d", i)] = take(p.N)

		for j := 0; j < p.A; j++ {
			items[fmt.Sprintf("fau%d_%d", i, j)] = take(p.N)
		}
	}

	for l := 0; l < p.D; l++ {
		for c := 0; c < p.WotsLen(); c++ {
			items[fmt.Sprintf("w%d_%d", l, c)] = take(p.N)
		}

		for k := 0; k < p.HP; k++ {
			items[fmt.Sprintf("hau%d_%d", l, k)] = take(p.N)
		}
	}

	if off != len(sig) {
		panic(fmt.Sprintf("signature length mismatch: parsed %d of %d", off, len(sig)))
	}

	return items
}
