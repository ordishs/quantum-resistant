const PRESETS = {
  std: { id: 'std', title: 'Standard (FIPS 205, SLH-DSA-SHA2-128s)', hp: 9, d: 7, a: 12, k: 14 },
  d2: { id: 'd2', title: 'Smaller: 2 layers of 8', hp: 8, d: 2, a: 12, k: 14 },
  d1: { id: 'd1', title: 'Smallest: 1 layer of 12, smaller FORS', hp: 12, d: 1, a: 11, k: 14 },
};

function makeParams(pr) {
  const n = 16;
  const len = 2 * n + 3;
  const h = pr.hp * pr.d;
  const l1 = Math.ceil((pr.k * pr.a) / 8);
  const l2 = Math.ceil((h - pr.hp) / 8);
  const l3 = Math.ceil(pr.hp / 8);

  return Object.freeze({
    id: pr.id,
    title: pr.title,
    name: pr.id === 'std' ? 'SLH-DSA-SHA2-128s' : 'SPHINCS+-style SHA2, n=16, ' + pr.d + ' x ' + pr.hp,
    n,
    hp: pr.hp,
    h,
    d: pr.d,
    a: pr.a,
    k: pr.k,
    w: 16,
    len,
    m: l1 + l2 + l3,
    l1,
    l2,
    l3,
    sigSize: n * (1 + pr.k * (pr.a + 1) + pr.d * (len + pr.hp)),
  });
}

let SLH = makeParams(PRESETS.std);

function setParams(id) {
  SLH = makeParams(PRESETS[id]);

  if (SLH.m > 32) {
    throw new Error('digest longer than one SHA-256 block is not supported');
  }

  return SLH;
}

const T_WOTS_HASH = 0;
const T_WOTS_PK = 1;
const T_TREE = 2;
const T_FORS_TREE = 3;
const T_FORS_ROOTS = 4;
const T_WOTS_PRF = 5;
const T_FORS_PRF = 6;

function newAdrs() {
  return new Uint8Array(22);
}

function adrsSetTree(a, t) {
  for (let i = 0; i < 8; i++) {
    a[1 + i] = Number((t >> BigInt(8 * (7 - i))) & 0xffn);
  }
}

function adrsSetType(a, t) {
  a[9] = t;
  a.fill(0, 10, 22);
}

function adrsPut(a, off, v) {
  a[off] = (v >>> 24) & 255;
  a[off + 1] = (v >>> 16) & 255;
  a[off + 2] = (v >>> 8) & 255;
  a[off + 3] = v & 255;
}

function adrsGetKeypair(a) {
  return ((a[10] << 24) | (a[11] << 16) | (a[12] << 8) | a[13]) >>> 0;
}

const adrsSetKeypair = (a, v) => adrsPut(a, 10, v);
const adrsSetChain = (a, v) => adrsPut(a, 14, v);
const adrsSetHeight = (a, v) => adrsPut(a, 14, v);
const adrsSetHash = (a, v) => adrsPut(a, 18, v);
const adrsSetIndex = (a, v) => adrsPut(a, 18, v);

function slhContext(pkSeed) {
  const prefix = new Uint8Array(64);
  prefix.set(pkSeed, 0);

  return { pkSeed, mid: sha256Midstate(prefix), hashes: 0 };
}

function slhHash(ctx, ...parts) {
  ctx.hashes++;

  return sha256From(ctx.mid, 64, concat(...parts)).slice(0, SLH.n);
}

function slhChain(ctx, x, i, s, adrs) {
  let tmp = x;

  for (let j = i; j < i + s; j++) {
    adrsSetHash(adrs, j);
    tmp = slhHash(ctx, adrs, tmp);
  }

  return tmp;
}

function wotsDigits(msg) {
  const d = [];
  let sum = 0;

  for (let i = 0; i < msg.length; i++) {
    d.push(msg[i] >> 4, msg[i] & 15);
    sum += (msg[i] >> 4) + (msg[i] & 15);
  }

  const csum = SLH.n * 2 * (SLH.w - 1) - sum;
  d.push((csum >> 8) & 15, (csum >> 4) & 15, csum & 15);

  return d;
}

function wotsPkGen(ctx, skSeed, adrs) {
  const skAdrs = adrs.slice();
  adrsSetType(skAdrs, T_WOTS_PRF);
  adrsSetKeypair(skAdrs, adrsGetKeypair(adrs));

  const tmp = [];

  for (let i = 0; i < SLH.len; i++) {
    adrsSetChain(skAdrs, i);

    const sk = slhHash(ctx, skAdrs, skSeed);

    adrsSetChain(adrs, i);
    tmp.push(slhChain(ctx, sk, 0, SLH.w - 1, adrs));
  }

  const pkAdrs = adrs.slice();
  adrsSetType(pkAdrs, T_WOTS_PK);
  adrsSetKeypair(pkAdrs, adrsGetKeypair(adrs));

  return slhHash(ctx, pkAdrs, ...tmp);
}

function wotsSign(ctx, msg, skSeed, adrs) {
  const digits = wotsDigits(msg);
  const skAdrs = adrs.slice();
  adrsSetType(skAdrs, T_WOTS_PRF);
  adrsSetKeypair(skAdrs, adrsGetKeypair(adrs));

  const sig = [];

  for (let i = 0; i < SLH.len; i++) {
    adrsSetChain(skAdrs, i);

    const sk = slhHash(ctx, skAdrs, skSeed);

    adrsSetChain(adrs, i);
    sig.push(slhChain(ctx, sk, 0, digits[i], adrs));
  }

  return sig;
}

function wotsPkFromSig(ctx, sig, msg, adrs) {
  const digits = wotsDigits(msg);
  const tmp = [];

  for (let i = 0; i < SLH.len; i++) {
    adrsSetChain(adrs, i);
    tmp.push(slhChain(ctx, sig[i], digits[i], SLH.w - 1 - digits[i], adrs));
  }

  const pkAdrs = adrs.slice();
  adrsSetType(pkAdrs, T_WOTS_PK);
  adrsSetKeypair(pkAdrs, adrsGetKeypair(adrs));

  return slhHash(ctx, pkAdrs, ...tmp);
}

function xmssNode(ctx, skSeed, i, z, adrs, onLeaf) {
  if (z === 0) {
    adrsSetType(adrs, T_WOTS_HASH);
    adrsSetKeypair(adrs, i);

    if (onLeaf) {
      onLeaf();
    }

    return wotsPkGen(ctx, skSeed, adrs);
  }

  const l = xmssNode(ctx, skSeed, 2 * i, z - 1, adrs, onLeaf);
  const r = xmssNode(ctx, skSeed, 2 * i + 1, z - 1, adrs, onLeaf);

  adrsSetType(adrs, T_TREE);
  adrsSetHeight(adrs, z);
  adrsSetIndex(adrs, i);

  return slhHash(ctx, adrs, l, r);
}

function xmssSign(ctx, msg, skSeed, idx, adrs, onLeaf) {
  const auth = [];

  for (let j = 0; j < SLH.hp; j++) {
    auth.push(xmssNode(ctx, skSeed, (idx >> j) ^ 1, j, adrs, onLeaf));
  }

  adrsSetType(adrs, T_WOTS_HASH);
  adrsSetKeypair(adrs, idx);

  return { wots: wotsSign(ctx, msg, skSeed, adrs), auth };
}

function xmssPkFromSig(ctx, idx, sig, msg, adrs) {
  adrsSetType(adrs, T_WOTS_HASH);
  adrsSetKeypair(adrs, idx);

  let node = wotsPkFromSig(ctx, sig.wots, msg, adrs);
  adrsSetType(adrs, T_TREE);

  let treeIdx = idx;

  for (let k = 0; k < SLH.hp; k++) {
    adrsSetHeight(adrs, k + 1);

    if (((idx >> k) & 1) === 0) {
      treeIdx >>= 1;
      adrsSetIndex(adrs, treeIdx);
      node = slhHash(ctx, adrs, node, sig.auth[k]);
    } else {
      treeIdx = (treeIdx - 1) >> 1;
      adrsSetIndex(adrs, treeIdx);
      node = slhHash(ctx, adrs, sig.auth[k], node);
    }
  }

  return node;
}

function forsSk(ctx, skSeed, adrs, idx) {
  const skAdrs = adrs.slice();
  adrsSetType(skAdrs, T_FORS_PRF);
  adrsSetKeypair(skAdrs, adrsGetKeypair(adrs));
  adrsSetIndex(skAdrs, idx);

  return slhHash(ctx, skAdrs, skSeed);
}

function forsNode(ctx, skSeed, i, z, adrs) {
  if (z === 0) {
    const sk = forsSk(ctx, skSeed, adrs, i);

    adrsSetHeight(adrs, 0);
    adrsSetIndex(adrs, i);

    return slhHash(ctx, adrs, sk);
  }

  const l = forsNode(ctx, skSeed, 2 * i, z - 1, adrs);
  const r = forsNode(ctx, skSeed, 2 * i + 1, z - 1, adrs);

  adrsSetHeight(adrs, z);
  adrsSetIndex(adrs, i);

  return slhHash(ctx, adrs, l, r);
}

function forsIndices(md) {
  const out = [];
  const mask = (1 << SLH.a) - 1;
  let inPos = 0;
  let bits = 0;
  let total = 0;

  for (let i = 0; i < SLH.k; i++) {
    while (bits < SLH.a) {
      total = ((total << 8) | md[inPos++]) >>> 0;
      bits += 8;
    }

    bits -= SLH.a;
    out.push((total >>> bits) & mask);
  }

  return out;
}

function forsSign(ctx, md, skSeed, adrs, onTree) {
  const idxs = forsIndices(md);
  const trees = [];

  for (let i = 0; i < SLH.k; i++) {
    const sk = forsSk(ctx, skSeed, adrs, i * (1 << SLH.a) + idxs[i]);
    const auth = [];

    for (let j = 0; j < SLH.a; j++) {
      const s = (idxs[i] >> j) ^ 1;
      auth.push(forsNode(ctx, skSeed, i * (1 << (SLH.a - j)) + s, j, adrs));
    }

    trees.push({ sk, auth });

    if (onTree) {
      onTree(i + 1);
    }
  }

  return trees;
}

function forsPkFromSig(ctx, trees, md, adrs) {
  const idxs = forsIndices(md);
  const roots = [];

  for (let i = 0; i < SLH.k; i++) {
    let treeIdx = i * (1 << SLH.a) + idxs[i];

    adrsSetHeight(adrs, 0);
    adrsSetIndex(adrs, treeIdx);

    let node = slhHash(ctx, adrs, trees[i].sk);

    for (let j = 0; j < SLH.a; j++) {
      if (((idxs[i] >> j) & 1) === 0) {
        treeIdx >>= 1;
        adrsSetHeight(adrs, j + 1);
        adrsSetIndex(adrs, treeIdx);
        node = slhHash(ctx, adrs, node, trees[i].auth[j]);
      } else {
        treeIdx = (treeIdx - 1) >> 1;
        adrsSetHeight(adrs, j + 1);
        adrsSetIndex(adrs, treeIdx);
        node = slhHash(ctx, adrs, trees[i].auth[j], node);
      }
    }

    roots.push(node);
  }

  const rootsAdrs = adrs.slice();
  adrsSetType(rootsAdrs, T_FORS_ROOTS);
  adrsSetKeypair(rootsAdrs, adrsGetKeypair(adrs));

  return slhHash(ctx, rootsAdrs, ...roots);
}

function slhKeygen(skSeed, skPrf, pkSeed, onLeaf) {
  const ctx = slhContext(pkSeed);
  const adrs = newAdrs();
  adrs[0] = SLH.d - 1;

  const pkRoot = xmssNode(ctx, skSeed, 0, SLH.hp, adrs, onLeaf);

  return { skSeed, skPrf, pkSeed, pkRoot, hashes: ctx.hashes };
}

function slhMessageDigest(r, pkSeed, pkRoot, mp) {
  const inner = sha256(concat(r, pkSeed, pkRoot, mp));

  return sha256(concat(r, pkSeed, inner, be4(0))).slice(0, SLH.m);
}

function slhSign(key, message, progress) {
  const mp = concat(new Uint8Array([0, 0]), message);
  const r = hmacSha256(key.skPrf, concat(key.pkSeed, mp)).slice(0, SLH.n);
  const digest = slhMessageDigest(r, key.pkSeed, key.pkRoot, mp);

  const md = digest.slice(0, SLH.l1);
  const idxTree = bytesToBig(digest.slice(SLH.l1, SLH.l1 + SLH.l2)) & ((1n << BigInt(SLH.h - SLH.hp)) - 1n);
  const idxLeaf = Number(bytesToBig(digest.slice(SLH.l1 + SLH.l2)) & BigInt((1 << SLH.hp) - 1));

  const ctx = slhContext(key.pkSeed);
  const adrs = newAdrs();
  adrsSetTree(adrs, idxTree);
  adrsSetType(adrs, T_FORS_TREE);
  adrsSetKeypair(adrs, idxLeaf);

  const forsTrees = forsSign(ctx, md, key.skSeed, adrs, (i) => progress && progress('fors', i, SLH.k));
  const pkFors = forsPkFromSig(ctx, forsTrees, md, adrs);

  const layers = [];
  const htAdrs = newAdrs();
  adrsSetTree(htAdrs, idxTree);

  let tree = idxTree;
  let leaf = idxLeaf;
  let root = pkFors;

  for (let j = 0; j < SLH.d; j++) {
    if (j > 0) {
      leaf = Number(tree & BigInt((1 << SLH.hp) - 1));
      tree >>= BigInt(SLH.hp);
      htAdrs[0] = j;
      adrsSetTree(htAdrs, tree);
    }

    const s = xmssSign(ctx, root, key.skSeed, leaf, htAdrs);
    layers.push(s);

    if (j < SLH.d - 1) {
      root = xmssPkFromSig(ctx, leaf, s, root, htAdrs);
    }

    if (progress) {
      progress('ht', j + 1, SLH.d);
    }
  }

  const chunks = [r];

  for (const t of forsTrees) {
    chunks.push(t.sk, ...t.auth);
  }

  for (const l of layers) {
    chunks.push(...l.wots, ...l.auth);
  }

  const sig = concat(...chunks);

  if (sig.length !== SLH.sigSize) {
    throw new Error('bad signature length ' + sig.length);
  }

  return { sig, r, digest, md, idxTree, idxLeaf, pkFors, hashes: ctx.hashes };
}
