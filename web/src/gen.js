const OP = Object.freeze({
  FALSE: 0x00,
  NEGATE1: 0x4f,
  IF: 0x63,
  ELSE: 0x67,
  ENDIF: 0x68,
  VERIFY: 0x69,
  TOALT: 0x6b,
  FROMALT: 0x6c,
  DROP: 0x75,
  DUP: 0x76,
  NIP: 0x77,
  OVER: 0x78,
  PICK: 0x79,
  ROLL: 0x7a,
  ROT: 0x7b,
  SWAP: 0x7c,
  CAT: 0x7e,
  SPLIT: 0x7f,
  NUM2BIN: 0x80,
  BIN2NUM: 0x81,
  EQUAL: 0x87,
  EQUALVERIFY: 0x88,
  ADD1: 0x8b,
  ADD: 0x93,
  SUB: 0x94,
  DIV: 0x96,
  MOD: 0x97,
  LTE: 0xa1,
  SHA256: 0xa8,
  HASH160: 0xa9,
  CHECKSIG: 0xac,
  CHECKSIGVERIFY: 0xad,
  PUSHDATA1: 0x4c,
  PUSHDATA2: 0x4d,
  PUSHDATA4: 0x4e,
  SMALL: 0x50,
});

const OP_NAMES = {};

for (const [k, v] of Object.entries(OP)) {
  OP_NAMES[v] = 'OP_' + k;
}

OP_NAMES[0x4f] = 'OP_1NEGATE';
OP_NAMES[0x8b] = 'OP_1ADD';

function scriptNum(value) {
  let v = BigInt(value);

  if (v === 0n) {
    return new Uint8Array(0);
  }

  const neg = v < 0n;

  if (neg) {
    v = -v;
  }

  const bytes = [];

  while (v > 0n) {
    bytes.push(Number(v & 0xffn));
    v >>= 8n;
  }

  if (bytes[bytes.length - 1] & 0x80) {
    bytes.push(neg ? 0x80 : 0x00);
  } else if (neg) {
    bytes[bytes.length - 1] |= 0x80;
  }

  return Uint8Array.from(bytes);
}

function pow2(n) {
  return 1n << BigInt(n);
}

class Emitter {
  constructor() {
    this.code = [];
    this.stack = [];
    this.marks = [];
  }

  mark(label, kind, extra) {
    this.marks.push({ label, kind, start: this.code.length, ...(extra || {}) });
  }

  rawPush(data) {
    const c = this.code;
    const n = data.length;

    if (n === 0) {
      c.push(OP.FALSE);
    } else if (n === 1 && data[0] >= 1 && data[0] <= 16) {
      c.push(OP.SMALL + data[0]);
    } else if (n === 1 && data[0] === 0x81) {
      c.push(OP.NEGATE1);
    } else if (n <= 75) {
      c.push(n);
    } else if (n <= 0xff) {
      c.push(OP.PUSHDATA1, n);
    } else if (n <= 0xffff) {
      c.push(OP.PUSHDATA2, n & 255, n >> 8);
    } else {
      c.push(OP.PUSHDATA4, n & 255, (n >> 8) & 255, (n >> 16) & 255, (n >>> 24) & 255);
    }

    if (n > 0 && !(n === 1 && (data[0] <= 16 || data[0] === 0x81) && data[0] !== 0)) {
      for (let i = 0; i < n; i++) {
        c.push(data[i]);
      }
    }
  }

  rawNum(n) {
    this.rawPush(scriptNum(n));
  }

  push(data, name) {
    this.rawPush(data);
    this.stack.push(name || '');
  }

  pushInt(v, name) {
    this.rawPush(scriptNum(v));
    this.stack.push(name || '');
  }

  pushSmall(n, name) {
    this.rawNum(n);
    this.stack.push(name || '');
  }

  emit(b) {
    this.code.push(b);
  }

  pop(n) {
    if (this.stack.length < n) {
      throw new Error('symbolic stack underflow');
    }

    this.stack.length -= n;
  }

  depthOf(name) {
    for (let i = this.stack.length - 1; i >= 0; i--) {
      if (this.stack[i] === name) {
        return this.stack.length - 1 - i;
      }
    }

    throw new Error('unknown stack item ' + name);
  }

  name(n) {
    this.stack[this.stack.length - 1] = n;
  }

  nameAt(fromTop, n) {
    this.stack[this.stack.length - 1 - fromTop] = n;
  }

  rename(a, b) {
    for (let i = this.stack.length - 1; i >= 0; i--) {
      if (this.stack[i] === a) {
        this.stack[i] = b;

        return;
      }
    }

    throw new Error('unknown stack item ' + a);
  }

  cat() {
    this.emit(OP.CAT);
    this.pop(2);
    this.stack.push('');
  }

  swap() {
    this.emit(OP.SWAP);

    const n = this.stack.length;
    [this.stack[n - 1], this.stack[n - 2]] = [this.stack[n - 2], this.stack[n - 1]];
  }

  rot() {
    this.emit(OP.ROT);

    const n = this.stack.length;
    const a = this.stack[n - 3];
    this.stack[n - 3] = this.stack[n - 2];
    this.stack[n - 2] = this.stack[n - 1];
    this.stack[n - 1] = a;
  }

  drop() {
    this.emit(OP.DROP);
    this.pop(1);
  }

  nip() {
    this.emit(OP.NIP);

    const n = this.stack.length;
    this.stack[n - 2] = this.stack[n - 1];
    this.pop(1);
  }

  dup() {
    this.emit(OP.DUP);
    this.stack.push('');
  }

  unary(op) {
    this.emit(op);
    this.pop(1);
    this.stack.push('');
  }

  binary(op) {
    this.emit(op);
    this.pop(2);
    this.stack.push('');
  }

  sha256() {
    this.unary(OP.SHA256);
  }

  split(pos) {
    this.rawNum(pos);
    this.emit(OP.SPLIT);
    this.pop(1);
    this.stack.push('', '');
  }

  trunc(n) {
    this.rawNum(n);
    this.emit(OP.SPLIT);
    this.emit(OP.DROP);
  }

  pick(name) {
    const d = this.depthOf(name);

    if (d === 0) {
      this.emit(OP.DUP);
    } else if (d === 1) {
      this.emit(OP.OVER);
    } else {
      this.rawNum(d);
      this.emit(OP.PICK);
    }

    this.stack.push('');
  }

  roll(name) {
    const d = this.depthOf(name);

    if (d === 0) {
      return;
    }

    if (d === 1) {
      this.emit(OP.SWAP);
    } else if (d === 2) {
      this.emit(OP.ROT);
    } else {
      this.rawNum(d);
      this.emit(OP.ROLL);
    }

    const idx = this.stack.length - 1 - d;
    const item = this.stack[idx];
    this.stack.splice(idx, 1);
    this.stack.push(item);
  }

  dropNamed(name) {
    this.roll(name);
    this.drop();
  }

  reverse(n) {
    if (n <= 1) {
      return;
    }

    for (let i = 0; i < n - 1; i++) {
      this.split(1);
    }

    for (let i = 0; i < n - 1; i++) {
      this.swap();
      this.cat();
    }
  }

  beToNum(nbytes) {
    this.reverse(nbytes);
    this.push(Uint8Array.of(0), '');
    this.cat();
    this.unary(OP.BIN2NUM);
  }

  numToBE(width) {
    this.rawNum(width);
    this.emit(OP.NUM2BIN);
    this.pop(1);
    this.stack.push('');
    this.reverse(width);
  }

  divConst(v) {
    this.pushInt(v, '');
    this.binary(OP.DIV);
  }

  modConst(v) {
    this.pushInt(v, '');
    this.binary(OP.MOD);
  }
}

function consumptionOrder() {
  const order = ['M', 'R'];

  for (let i = 0; i < SLH.k; i++) {
    order.push('fsk' + i);

    for (let j = 0; j < SLH.a; j++) {
      order.push('fau' + i + '_' + j);
    }
  }

  for (let l = 0; l < SLH.d; l++) {
    for (let c = 0; c < SLH.len; c++) {
      order.push('w' + l + '_' + c);
    }

    for (let k = 0; k < SLH.hp; k++) {
      order.push('hau' + l + '_' + k);
    }
  }

  return order;
}

class LockGen {
  constructor(e, pkSeed, pkRoot) {
    this.e = e;
    this.pkSeed = pkSeed;
    this.pkRoot = pkRoot;
    this.seedPad = new Uint8Array(64);
    this.seedPad.set(pkSeed, 0);
  }

  run() {
    const e = this.e;
    const order = consumptionOrder();

    for (let i = order.length - 1; i >= 0; i--) {
      e.stack.push(order[i]);
    }

    this.hashMessage();
    this.parseDigest();
    this.fors();

    for (let l = 0; l < SLH.d; l++) {
      this.layer(l);
    }

    if (e.stack.length !== 1) {
      throw new Error('final stack has ' + e.stack.length + ' items');
    }
  }

  hashMessage() {
    const e = this.e;

    e.mark('Hash the message', 'hmsg');
    e.roll('M');
    e.push(Uint8Array.of(0, 0), '');
    e.swap();
    e.cat();

    e.push(concat(this.pkSeed, this.pkRoot), '');
    e.swap();
    e.cat();

    e.pick('R');
    e.swap();
    e.cat();
    e.sha256();
    e.name('inner');

    e.roll('R');
    e.push(this.pkSeed, '');
    e.cat();
    e.swap();
    e.cat();

    e.push(be4(0), '');
    e.cat();
    e.sha256();

    e.split(SLH.m);
    e.drop();
  }

  parseDigest() {
    const e = this.e;

    e.mark('Split the digest into indexes', 'parse');
    e.split(SLH.l1);
    e.nameAt(1, 'md');
    e.nameAt(0, 'rest');

    if (SLH.l2 === 0) {
      e.name('lb');
      e.beToNum(SLH.l3);
      e.modConst(pow2(SLH.hp));
      e.name('leaf');
      e.pushInt(0, 'tree');
    } else {
      e.split(SLH.l2);
      e.nameAt(1, 'tb');
      e.nameAt(0, 'lb');

      e.beToNum(SLH.l3);
      e.modConst(pow2(SLH.hp));
      e.name('leaf');

      e.roll('tb');
      e.beToNum(SLH.l2);
      e.modConst(pow2(SLH.h - SLH.hp));
      e.name('tree');
    }

    e.roll('md');
    e.beToNum(SLH.l1);
    e.name('md');
  }

  addrBytes() {
    const e = this.e;

    e.pick('tree');
    e.numToBE(8);
    e.name('treeB');

    e.pick('leaf');
    e.numToBE(4);
    e.name('leafB');
  }

  prefix(layer, typ, withLeaf, tail, name) {
    const e = this.e;

    e.push(concat(this.seedPad, Uint8Array.of(layer)), '');
    e.pick('treeB');
    e.cat();
    e.push(Uint8Array.of(typ), '');
    e.cat();

    if (withLeaf) {
      e.pick('leafB');
      e.cat();
    }

    if (tail && tail.length > 0) {
      e.push(tail, '');
      e.cat();
    }

    e.name(name);
  }

  condSwap(bitName, shift) {
    const e = this.e;

    e.pick(bitName);

    if (shift > 0) {
      e.divConst(pow2(shift));
    }

    e.modConst(2n);
    e.emit(OP.IF);
    e.emit(OP.SWAP);
    e.emit(OP.ENDIF);
    e.pop(1);

    const n = e.stack.length;
    e.stack[n - 1] = '';
    e.stack[n - 2] = '';
  }

  hashTree(prefixName, height, indexName, indexShift) {
    const e = this.e;

    e.pick(indexName);
    e.divConst(pow2(indexShift));
    e.numToBE(4);
    e.push(be4(height), '');
    e.swap();
    e.cat();
    e.pick(prefixName);
    e.swap();
    e.cat();
    e.swap();
    e.cat();
    e.sha256();
    e.trunc(SLH.n);
  }

  fors() {
    const e = this.e;

    e.mark('FORS setup', 'fors-setup');
    this.addrBytes();
    this.prefix(0, 3, true, null, 'PF');
    this.prefix(0, 4, true, new Uint8Array(8), 'PR');

    for (let i = 0; i < SLH.k; i++) {
      e.mark('FORS tree ' + (i + 1), 'fors', { tree: i });

      const shift = 8 * SLH.l1 - (i + 1) * SLH.a;

      e.pick('md');

      if (shift > 0) {
        e.divConst(pow2(shift));
      }

      e.modConst(pow2(SLH.a));
      e.name('idx');

      e.pick('idx');
      e.pushInt(BigInt(i) << BigInt(SLH.a), '');
      e.binary(OP.ADD);
      e.name('ti');

      e.roll('fsk' + i);
      e.pick('ti');
      e.numToBE(4);
      e.push(be4(0), '');
      e.swap();
      e.cat();
      e.pick('PF');
      e.swap();
      e.cat();
      e.swap();
      e.cat();
      e.sha256();
      e.trunc(SLH.n);
      e.name('node');

      for (let j = 0; j < SLH.a; j++) {
        e.roll('fau' + i + '_' + j);
        this.condSwap('idx', j);
        e.cat();
        this.hashTree('PF', j + 1, 'ti', j + 1);
        e.name('node');
      }

      if (i === 0) {
        e.name('froots');
      } else {
        e.roll('froots');
        e.swap();
        e.cat();
        e.name('froots');
      }

      e.dropNamed('ti');
      e.dropNamed('idx');
    }

    e.mark('FORS public key', 'fors-pk');
    e.roll('PR');
    e.swap();
    e.cat();
    e.sha256();
    e.trunc(SLH.n);
    e.name('node');

    e.dropNamed('PF');
    e.dropNamed('md');
    e.dropNamed('treeB');
    e.dropNamed('leafB');
  }

  digits() {
    const e = this.e;

    e.roll('node');

    for (let t = 0; t < SLH.n; t++) {
      e.split(1);
      e.swap();
      e.push(Uint8Array.of(0), '');
      e.cat();
      e.unary(OP.BIN2NUM);
      e.dup();
      e.divConst(16n);
      e.swap();
      e.modConst(16n);
      e.nameAt(1, 'dg' + 2 * t);
      e.nameAt(0, 'dg' + (2 * t + 1));
      e.rot();
    }

    e.drop();
    e.pushSmall(0, '');

    for (let i = 0; i < 2 * SLH.n; i++) {
      e.pick('dg' + i);
      e.binary(OP.ADD);
    }

    e.pushInt(BigInt(2 * SLH.n * (SLH.w - 1)), '');
    e.swap();
    e.binary(OP.SUB);

    e.dup();
    e.divConst(256n);
    e.modConst(16n);
    e.swap();
    e.dup();
    e.divConst(16n);
    e.modConst(16n);
    e.swap();
    e.modConst(16n);

    e.nameAt(2, 'dg' + 2 * SLH.n);
    e.nameAt(1, 'dg' + (2 * SLH.n + 1));
    e.nameAt(0, 'dg' + (2 * SLH.n + 2));
  }

  chainBlocks() {
    const e = this.e;

    for (let s = 0; s < SLH.w - 1; s++) {
      e.emit(OP.OVER);
      e.rawNum(s);
      e.emit(OP.LTE);
      e.emit(OP.IF);
      e.rawNum(2);
      e.emit(OP.PICK);

      if (s === 0) {
        e.rawPush(Uint8Array.of(0));
      } else {
        e.rawNum(s);
      }

      e.emit(OP.CAT);
      e.emit(OP.SWAP);
      e.emit(OP.CAT);
      e.emit(OP.SHA256);
      e.rawNum(SLH.n);
      e.emit(OP.SPLIT);
      e.emit(OP.DROP);
      e.emit(OP.ENDIF);
    }
  }

  layer(l) {
    const e = this.e;

    e.mark('Layer ' + (l + 1) + ': addresses', 'ht-setup', { layer: l });
    this.addrBytes();
    this.prefix(l, 0, true, null, 'PW');
    this.prefix(l, 1, true, new Uint8Array(8), 'PKp');
    this.prefix(l, 2, false, new Uint8Array(4), 'PT');
    e.dropNamed('treeB');
    e.dropNamed('leafB');

    e.mark('Layer ' + (l + 1) + ': read digits', 'ht-digits', { layer: l });
    this.digits();

    for (let c = 0; c < SLH.len; c++) {
      e.mark('Layer ' + (l + 1) + ': hash chain ' + (c + 1), 'ht-chain', { layer: l, chain: c });

      e.pick('PW');
      e.push(concat(be4(c), Uint8Array.of(0, 0, 0)), '');
      e.cat();
      e.name('Pc');

      e.roll('dg' + c);
      e.roll('w' + l + '_' + c);

      this.chainBlocks();

      e.nip();
      e.nip();

      if (c === 0) {
        e.name('accW');
      } else {
        e.roll('accW');
        e.swap();
        e.cat();
        e.name('accW');
      }
    }

    e.mark('Layer ' + (l + 1) + ': climb the tree', 'ht-auth', { layer: l });
    e.roll('PKp');
    e.swap();
    e.cat();
    e.sha256();
    e.trunc(SLH.n);
    e.name('cur');

    for (let k = 0; k < SLH.hp; k++) {
      e.roll('hau' + l + '_' + k);
      this.condSwap('leaf', k);
      e.cat();
      this.hashTree('PT', k + 1, 'leaf', k + 1);
      e.name('cur');
    }

    e.rename('cur', 'node');
    e.dropNamed('PW');
    e.dropNamed('PT');

    if (l < SLH.d - 1) {
      e.mark('Layer ' + (l + 1) + ': next indexes', 'ht-next', { layer: l });
      e.pick('tree');
      e.modConst(pow2(SLH.hp));
      e.name('leaf2');

      e.pick('tree');
      e.divConst(pow2(SLH.hp));
      e.name('tree2');

      e.dropNamed('leaf');
      e.dropNamed('tree');
      e.rename('leaf2', 'leaf');
      e.rename('tree2', 'tree');

      return;
    }

    e.mark('Compare with the public root', 'final');
    e.dropNamed('leaf');
    e.dropNamed('tree');
    e.push(this.pkRoot, '');
    e.binary(OP.EQUAL);
  }
}

function buildHybridLock(pubKeyHash, pkSeed, pkRoot) {
  const e = new Emitter();

  e.mark('ECDSA gate and message hash', 'gate');
  e.emit(OP.DUP);
  e.emit(OP.HASH160);
  e.rawPush(pubKeyHash);
  e.emit(OP.EQUALVERIFY);
  e.emit(OP.OVER);
  e.emit(OP.SHA256);
  e.emit(OP.TOALT);
  e.emit(OP.CHECKSIGVERIFY);
  e.emit(OP.FROMALT);

  new LockGen(e, pkSeed, pkRoot).run();

  const marks = e.marks.map((m, i) => ({
    ...m,
    end: i + 1 < e.marks.length ? e.marks[i + 1].start : e.code.length,
  }));

  return { code: Uint8Array.from(e.code), marks };
}

function buildSlhOnlyLock(pkSeed, pkRoot) {
  const e = new Emitter();

  new LockGen(e, pkSeed, pkRoot).run();

  return Uint8Array.from(e.code);
}

function buildHybridUnlock(slhSig, ecdsaSigWithType, pubKey) {
  const e = new Emitter();
  const chunks = [];

  for (let o = 0; o < slhSig.length; o += SLH.n) {
    chunks.push(slhSig.subarray(o, o + SLH.n));
  }

  for (let i = chunks.length - 1; i >= 0; i--) {
    e.rawPush(chunks[i]);
  }

  e.rawPush(ecdsaSigWithType);
  e.rawPush(pubKey);

  return Uint8Array.from(e.code);
}

function buildP2pkhLock(pubKeyHash) {
  const e = new Emitter();

  e.emit(OP.DUP);
  e.emit(OP.HASH160);
  e.rawPush(pubKeyHash);
  e.emit(OP.EQUALVERIFY);
  e.emit(OP.CHECKSIG);

  return Uint8Array.from(e.code);
}

function buildP2pkhUnlock(sigWithType, pubKey) {
  const e = new Emitter();

  e.rawPush(sigWithType);
  e.rawPush(pubKey);

  return Uint8Array.from(e.code);
}
