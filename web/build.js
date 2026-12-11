const fs = require('fs');
const path = require('path');
const rd = (f) => fs.readFileSync(path.join(__dirname, 'src', f), 'utf8');
const js = ['hash', 'ecdsa', 'slh', 'gen', 'interp', 'derive', 'ui'].map((f) => rd(f + '.js')).join('\n');
const html = `<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Quantum-safe hybrid lock for BSV: working example</title>
<style>${rd('style.css')}</style></head>
<body>${rd('body.html')}
<script>${js}</script></body></html>`;
fs.writeFileSync(path.join(__dirname, 'index.html'), html);
console.log('index.html', html.length, 'bytes');
