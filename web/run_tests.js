const m = require('./test.js');
const V = require('./vectors.json');
const { toHex, fromHex } = m;

let pass = 0;
let fail = 0;

function check(name, cond, extra) {
  if (cond) {
    pass++;
    console.log('PASS', name);
  } else {
    fail++;
    console.log('FAIL', name, extra || '');
  }
}

const eqHex = (a, b) => toHex(a) === b;

check('sha256 abc', eqHex(m.sha256(m.utf8('abc')), 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'));
check('ripemd160 abc', eqHex(m.ripemd160(m.utf8('abc')), '8eb208f7e05d987a9b044a8e98c6b087f15a0bfc'));
check('hmac rfc4231 #2', eqHex(m.hmacSha256(m.utf8('Jefe'), m.utf8('what do ya want for nothing?')), '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843'));

const seed = fromHex(V.seed);
let t = Date.now();
const k = m.deriveKeys(seed, V.index);
console.log('derive ms', Date.now() - t);

check('ecdsaPriv', eqHex(k.ecdsaPriv, V.ecdsaPriv));
check('ecdsaPub', eqHex(k.ecdsaPub, V.ecdsaPub));
check('hash160', eqHex(k.ecdsaHash160, V.ecdsaHash160));
check('skSeed', eqHex(k.skSeed, V.skSeed));
check('skPrf', eqHex(k.skPrf, V.skPrf));
check('pkSeed', eqHex(k.pkSeed, V.pkSeed));
check('pkRoot', eqHex(k.pkRoot, V.pkRoot), toHex(k.pkRoot) + ' vs ' + V.pkRoot);

const lock = m.buildHybridLock(k.ecdsaHash160, k.pkSeed, k.pkRoot);
check('lock bytes equal Go', eqHex(lock.code, V.lock), lock.code.length + ' vs ' + V.lock.length / 2);

const prev = m.txParse(fromHex(V.prevTx));
const spend = m.txParse(fromHex(V.spendTx));
const lockBytes = fromHex(V.lock);
const ctx = { tx: spend, inputIndex: 0, lockScript: lockBytes, prevValue: BigInt(V.prevSatoshis) };

check('sighash equals Go', eqHex(m.sighashForkId(spend, 0, lockBytes, BigInt(V.prevSatoshis), 0x41), V.sighash));

const sig = m.ecSign(fromHex(V.sighash), k.ecdsaPriv);
check('ecdsa sig equals Go', eqHex(sig.der, V.ecdsaSig.slice(0, -2)), toHex(sig.der) + ' vs ' + V.ecdsaSig);

const sigT = m.concat(sig.der, Uint8Array.of(0x41));
const M = m.sha256(sigT);
check('message M equals Go', eqHex(M, V.message));

t = Date.now();
const slhKey = { skSeed: k.skSeed, skPrf: k.skPrf, pkSeed: k.pkSeed, pkRoot: k.pkRoot };
const s = m.slhSign(slhKey, M);
console.log('slh sign ms', Date.now() - t);
check('slh signature equals Go', eqHex(s.sig, V.slhSig));

const unlock = m.buildHybridUnlock(s.sig, sigT, k.ecdsaPub);
check('unlock bytes equal Go', eqHex(unlock, V.unlock));

t = Date.now();
let r = m.runScripts(fromHex(V.unlock), lockBytes, ctx, {});
console.log('run ms', Date.now() - t, JSON.stringify(r.stats));
check('Go honest spend accepted', r.ok, r.error);

const attack = m.txParse(fromHex(V.attackTx));
r = m.runScripts(attack.inputs[0].script, lockBytes, { tx: attack, inputIndex: 0, lockScript: lockBytes, prevValue: BigInt(V.prevSatoshis) }, {});
check('Go attack rejected', !r.ok, r.error);
console.log('  reason:', r.error);

const plain = m.txParse(fromHex(V.plainAttackTx));
const plainLock = fromHex(V.plainLock);
r = m.runScripts(plain.inputs[0].script, plainLock, { tx: plain, inputIndex: 0, lockScript: plainLock, prevValue: 10000n }, {});
check('plain P2PKH control stolen', r.ok, r.error);

const tampered = Uint8Array.from(fromHex(V.unlock));
tampered[tampered.length - 100] ^= 1;
r = m.runScripts(tampered, lockBytes, ctx, {});
check('bit-flipped unlock rejected', !r.ok, r.error);

console.log(`\n${pass} passed, ${fail} failed`);
process.exit(fail ? 1 : 0);
