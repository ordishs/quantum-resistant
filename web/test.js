const fs = require('fs');
const path = require('path');
const vm = require('vm');

const files = ['hash', 'ecdsa', 'slh', 'gen', 'interp', 'derive'];
const src = files.map((f) => fs.readFileSync(path.join(__dirname, 'src', f + '.js'), 'utf8')).join('\n');
const exportsList = [
  'toHex', 'fromHex', 'concat', 'sha256', 'sha256d', 'hash160', 'ripemd160', 'hmacSha256', 'ecPublicKey', 'ecSign', 'ecVerify',
  'slhSign', 'slhKeygen', 'buildHybridLock', 'buildHybridUnlock', 'buildP2pkhLock', 'buildP2pkhUnlock', 'runScripts',
  'txParse', 'txSerialize', 'txId', 'sighashForkId', 'deriveKeys', 'parseScript', 'bytesEqual', 'utf8',
  'setParams', 'PRESETS', 'getSLH',
];
const tail = '\nfunction getSLH() { return SLH; }\n({' + exportsList.join(',') + '})';
const mod = vm.runInNewContext(src + tail, { TextEncoder, console });

module.exports = mod;
