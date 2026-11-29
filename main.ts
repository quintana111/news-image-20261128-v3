// news-image-20261128 v3 — "THE SATURDAY EDITION"
// A deterministic vector broadsheet renderer. Node 22, stdlib only.
// Draws the whole 1024x1024 image from code: own bitmap fonts, own PNG
// encoder, no network, no clock, no randomness. All facts come from the
// prose spec for this competition; nothing is read from disk.
import { deflateSync } from 'node:zlib';
import { createHash } from 'node:crypto';
import { writeFileSync, mkdirSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

// ---------------------------------------------------------------- canvas
const W = 1024, H = 1024;
const buf = new Uint8Array(W * H * 3);
function C(hex) { return [parseInt(hex.slice(1, 3), 16), parseInt(hex.slice(3, 5), 16), parseInt(hex.slice(5, 7), 16)]; }
const PAPER = C('#F7F1DE'), CARD = C('#FCF7E7'), INK = C('#1A1A1A'), NAVY = C('#1F2A44'),
  RED = C('#B3231B'), GREEN = C('#1E6B3A'), AMBER = C('#B97D10'), GOLD = C('#C9A227'),
  WHITE = [255, 255, 255], GREY = C('#6B6353'), SKYPALE = C('#DCE9F2'), SAGE = C('#8FA98F'),
  SAGED = C('#6E8F6E'), DUSK1 = C('#E8A85C'), DUSK2 = C('#C96A4A'), DUSK3 = C('#5B4A72'),
  NIGHT = C('#16233F'), NIGHT2 = C('#0E1830'), SEA = C('#3E6E8E'), SEA2 = C('#2C5570'),
  CREAM2 = C('#EFE6CC'), BROWN = C('#7A5230'), ORANGE = C('#E8722A'), YELLOW = C('#F2C230');

let clipX = 0, clipY = 0, clipW = W, clipH = H;
function setClip(x, y, w, h) { clipX = x; clipY = y; clipW = w; clipH = h; }
function resetClip() { clipX = 0; clipY = 0; clipW = W; clipH = H; }
function px(x, y, c) {
  x |= 0; y |= 0;
  if (x < clipX || y < clipY || x >= clipX + clipW || y >= clipY + clipH) return;
  const i = (y * W + x) * 3; buf[i] = c[0]; buf[i + 1] = c[1]; buf[i + 2] = c[2];
}
function fillRect(x, y, w, h, c) {
  for (let yy = y; yy < y + h; yy++) for (let xx = x; xx < x + w; xx++) px(xx, yy, c);
}
function rect(x, y, w, h, c) {
  for (let xx = x; xx < x + w; xx++) { px(xx, y, c); px(xx, y + h - 1, c); }
  for (let yy = y; yy < y + h; yy++) { px(x, yy, c); px(x + w - 1, yy, c); }
}
function hline(x, y, w, c) { for (let xx = x; xx < x + w; xx++) px(xx, y, c); }
function vline(x, y, h, c) { for (let yy = y; yy < y + h; yy++) px(x, yy, c); }
function line(x0, y0, x1, y1, c) {
  const dx = Math.abs(x1 - x0), dy = -Math.abs(y1 - y0);
  const sx = x0 < x1 ? 1 : -1, sy = y0 < y1 ? 1 : -1;
  let err = dx + dy;
  for (;;) {
    px(x0, y0, c);
    if (x0 === x1 && y0 === y1) break;
    const e2 = 2 * err;
    if (e2 >= dy) { err += dy; x0 += sx; }
    if (e2 <= dx) { err += dx; y0 += sy; }
  }
}
function fillCircle(cx, cy, r, c) {
  for (let yy = cy - r; yy <= cy + r; yy++) for (let xx = cx - r; xx <= cx + r; xx++) {
    if ((xx - cx) * (xx - cx) + (yy - cy) * (yy - cy) <= r * r) px(xx, yy, c);
  }
}
function ring(cx, cy, r, c) {
  for (let a = 0; a < 360; a += 2) {
    const t = a * Math.PI / 180;
    px(Math.round(cx + Math.cos(t) * r), Math.round(cy + Math.sin(t) * r), c);
  }
}
function polyFill(pts, c) {
  let minY = 1e9, maxY = -1e9;
  for (const p of pts) { minY = Math.min(minY, p[1]); maxY = Math.max(maxY, p[1]); }
  for (let y = Math.ceil(minY); y <= maxY; y++) {
    const xs = [];
    for (let i = 0; i < pts.length; i++) {
      const a = pts[i], b = pts[(i + 1) % pts.length];
      if ((a[1] <= y && b[1] > y) || (b[1] <= y && a[1] > y)) xs.push(a[0] + (y - a[1]) * (b[0] - a[0]) / (b[1] - a[1]));
    }
    xs.sort((p, q) => p - q);
    for (let k = 0; k + 1 < xs.length; k += 2) for (let x = Math.ceil(xs[k]); x <= xs[k + 1]; x++) px(x, y, c);
  }
}
function star5(cx, cy, r, c) {
  const pts = [];
  for (let i = 0; i < 10; i++) {
    const a = -Math.PI / 2 + i * Math.PI / 5, rr = i % 2 ? r * 0.45 : r;
    pts.push([cx + Math.cos(a) * rr, cy + Math.sin(a) * rr]);
  }
  polyFill(pts, c);
}
// deterministic pseudo-random from indices only (no Math.random, no clock)
function h1(i, s) {
  let v = ((Math.imul(i + 1, 2654435761) ^ Math.imul(s + 1, 40503)) >>> 0);
  v ^= v >>> 13; v = Math.imul(v, 1274126177) >>> 0; v ^= v >>> 16;
  return ((v >>> 8) % 1000) / 1000;
}

// ---------------------------------------------------------------- fonts
// SERIF: 7x9 bitmap, uppercase + digits + punctuation, slab feet baked in.
// SANS: 5x7 bitmap, mixed case. Both designed fresh for this entry.
const SERIF = { w: 7, h: 9, map: {} };
const SANS = { w: 5, h: 7, map: {} };
function addGlyphs(font, defs) {
  for (const [ch, rows] of Object.entries(defs)) font.map[ch] = rows;
}
addGlyphs(SERIF, {
  A: ['  ###  ', ' ## ## ', '##   ##', '##   ##', '#######', '##   ##', '##   ##', '##   ##', '##   ##'],
  B: ['###### ', '##   ##', '##   ##', '##   ##', '###### ', '##   ##', '##   ##', '##   ##', '###### '],
  C: [' ##### ', '##   ##', '##     ', '##     ', '##     ', '##     ', '##     ', '##   ##', ' ##### '],
  D: ['#####  ', '##  ## ', '##   ##', '##   ##', '##   ##', '##   ##', '##   ##', '##  ## ', '#####  '],
  E: ['#######', '##     ', '##     ', '##     ', '#####  ', '##     ', '##     ', '##     ', '#######'],
  F: ['#######', '##     ', '##     ', '##     ', '#####  ', '##     ', '##     ', '##     ', '##     '],
  G: [' ##### ', '##   ##', '##     ', '##     ', '##  ###', '##   ##', '##   ##', '##   ##', ' ##### '],
  H: ['##   ##', '##   ##', '##   ##', '##   ##', '#######', '##   ##', '##   ##', '##   ##', '##   ##'],
  I: ['#######', '   #   ', '   #   ', '   #   ', '   #   ', '   #   ', '   #   ', '   #   ', '#######'],
  J: ['  #####', '     ##', '     ##', '     ##', '     ##', '     ##', '     ##', '##   ##', ' ##### '],
  K: ['##   ##', '##  ## ', '## ##  ', '####   ', '###    ', '## ##  ', '##  ## ', '##   ##', '##   ##'],
  L: ['##     ', '##     ', '##     ', '##     ', '##     ', '##     ', '##     ', '##     ', '#######'],
  M: ['##   ##', '### ###', '#######', '#######', '## # ##', '##   ##', '##   ##', '##   ##', '##   ##'],
  N: ['##   ##', '###  ##', '#### ##', '## # ##', '## ## #', '##  ###', '##   ##', '##   ##', '##   ##'],
  O: [' ##### ', '##   ##', '##   ##', '##   ##', '##   ##', '##   ##', '##   ##', '##   ##', ' ##### '],
  P: ['###### ', '##   ##', '##   ##', '##   ##', '###### ', '##     ', '##     ', '##     ', '##     '],
  Q: [' ##### ', '##   ##', '##   ##', '##   ##', '##   ##', '##   ##', '## # ##', '##  ## ', ' ### # '],
  R: ['###### ', '##   ##', '##   ##', '##   ##', '###### ', '## ##  ', '##  ## ', '##   ##', '##   ##'],
  S: [' ##### ', '##   ##', '##     ', '##     ', ' ##### ', '     ##', '     ##', '##   ##', ' ##### '],
  T: ['#######', '   #   ', '   #   ', '   #   ', '   #   ', '   #   ', '   #   ', '   #   ', '   #   '],
  U: ['##   ##', '##   ##', '##   ##', '##   ##', '##   ##', '##   ##', '##   ##', '##   ##', ' ##### '],
  V: ['##   ##', '##   ##', '##   ##', '##   ##', '##   ##', '##   ##', ' ## ## ', ' ## ## ', '  ###  '],
  W: ['##   ##', '##   ##', '##   ##', '##   ##', '## # ##', '## # ##', '#######', '#######', '##   ##'],
  X: ['##   ##', '##   ##', ' ## ## ', '  ###  ', '  ###  ', '  ###  ', ' ## ## ', '##   ##', '##   ##'],
  Y: ['##   ##', '##   ##', ' ## ## ', '  ###  ', '   #   ', '   #   ', '   #   ', '   #   ', '   #   '],
  Z: ['#######', '     ##', '    ## ', '   ##  ', '  ##   ', ' ##    ', '##     ', '##     ', '#######'],
  '0': [' ##### ', '##   ##', '##  ###', '## # ##', '###  ##', '##   ##', '##   ##', '##   ##', ' ##### '],
  '1': ['   #   ', '  ##   ', ' ###   ', '   #   ', '   #   ', '   #   ', '   #   ', '   #   ', '#######'],
  '2': [' ##### ', '##   ##', '     ##', '    ## ', '   ##  ', '  ##   ', ' ##    ', '##     ', '#######'],
  '3': ['###### ', '     ##', '     ##', '     ##', ' ##### ', '     ##', '     ##', '     ##', '###### '],
  '4': ['   ##  ', '  ###  ', ' ## ## ', '##  ## ', '#######', '    ## ', '    ## ', '    ## ', '    ## '],
  '5': ['#######', '##     ', '##     ', '###### ', '     ##', '     ##', '     ##', '##   ##', ' ##### '],
  '6': [' ##### ', '##   ##', '##     ', '##     ', '###### ', '##   ##', '##   ##', '##   ##', ' ##### '],
  '7': ['#######', '     ##', '    ## ', '   ##  ', '   ##  ', '  ##   ', '  ##   ', '  ##   ', '  ##   '],
  '8': [' ##### ', '##   ##', '##   ##', '##   ##', ' ##### ', '##   ##', '##   ##', '##   ##', ' ##### '],
  '9': [' ##### ', '##   ##', '##   ##', '##   ##', ' ######', '     ##', '     ##', '##   ##', ' ##### '],
  '.': ['       ', '       ', '       ', '       ', '       ', '       ', '       ', '       ', '  ##   '],
  ',': ['       ', '       ', '       ', '       ', '       ', '       ', '       ', '  ##   ', ' ##    '],
  ':': ['       ', '       ', '  ##   ', '  ##   ', '       ', '       ', '  ##   ', '  ##   ', '       '],
  ';': ['       ', '       ', '  ##   ', '  ##   ', '       ', '       ', '  ##   ', '  ##   ', ' ##    '],
  '!': ['  ##   ', '  ##   ', '  ##   ', '  ##   ', '  ##   ', '  ##   ', '  ##   ', '       ', '  ##   '],
  '?': [' ##### ', '##   ##', '     ##', '    ## ', '   ##  ', '   ##  ', '       ', '   ##  ', '   ##  '],
  '-': ['       ', '       ', '       ', '       ', '#######', '       ', '       ', '       ', '       '],
  '\u00b7': ['       ', '       ', '       ', '  ##   ', '  ##   ', '       ', '       ', '       ', '       '],
  "'": ['  ##   ', '  ##   ', '  ##   ', '       ', '       ', '       ', '       ', '       ', '       '],
  '"': [' ## ## ', ' ## ## ', ' ## ## ', '       ', '       ', '       ', '       ', '       ', '       '],
  '(': ['    ## ', '   ##  ', '  ##   ', '  ##   ', '  ##   ', '  ##   ', '  ##   ', '   ##  ', '    ## '],
  ')': [' ##    ', '  ##   ', '   ##  ', '   ##  ', '   ##  ', '   ##  ', '   ##  ', '  ##   ', ' ##    '],
  '%': ['##   ##', '##  ## ', '    ## ', '   ##  ', '  ##   ', ' ##    ', '##  ## ', '##   ##', '##   ##'],
  '&': [' ##### ', '##   ##', '##   ##', ' ## ## ', '  ###  ', ' ## ## ', '##  ## ', '##   ##', ' ##### '],
  '/': ['     ##', '     ##', '    ## ', '    ## ', '   ##  ', '  ##   ', ' ##    ', '##     ', '##     '],
  '+': ['       ', '   #   ', '   #   ', '   #   ', '#######', '   #   ', '   #   ', '   #   ', '       '],
  '=': ['       ', '       ', '       ', '#######', '       ', '#######', '       ', '       ', '       '],
  '*': ['       ', '## # ##', ' ##### ', '#######', ' ##### ', '## # ##', '       ', '       ', '       '],
  '#': [' ## ## ', ' ## ## ', '#######', ' ## ## ', ' ## ## ', '#######', ' ## ## ', ' ## ## ', '       '],
  '$': ['   #   ', ' ##### ', '## # ##', '## #   ', ' ##### ', '   # ##', '## # ##', ' ##### ', '   #   '],
  '\u00b0': ['  ###  ', ' ## ## ', '  ###  ', '       ', '       ', '       ', '       ', '       ', '       '],
});
addGlyphs(SANS, {
  A: [' ### ', '#   #', '#   #', '#####', '#   #', '#   #', '#   #'],
  B: ['#### ', '#   #', '#   #', '#### ', '#   #', '#   #', '#### '],
  C: [' ####', '#    ', '#    ', '#    ', '#    ', '#    ', ' ####'],
  D: ['###  ', '#  # ', '#   #', '#   #', '#   #', '#  # ', '###  '],
  E: ['#####', '#    ', '#    ', '#### ', '#    ', '#    ', '#####'],
  F: ['#####', '#    ', '#    ', '#### ', '#    ', '#    ', '#    '],
  G: [' ####', '#    ', '#    ', '#  ##', '#   #', '#   #', ' ### '],
  H: ['#   #', '#   #', '#   #', '#####', '#   #', '#   #', '#   #'],
  I: ['###  ', ' #   ', ' #   ', ' #   ', ' #   ', ' #   ', '###  '],
  J: ['  ###', '   # ', '   # ', '   # ', '   # ', '#  # ', ' ##  '],
  K: ['#   #', '#  # ', '# #  ', '##   ', '# #  ', '#  # ', '#   #'],
  L: ['#    ', '#    ', '#    ', '#    ', '#    ', '#    ', '#####'],
  M: ['#   #', '## ##', '# # #', '# # #', '#   #', '#   #', '#   #'],
  N: ['#   #', '##  #', '# # #', '#  ##', '#   #', '#   #', '#   #'],
  O: [' ### ', '#   #', '#   #', '#   #', '#   #', '#   #', ' ### '],
  P: ['#### ', '#   #', '#   #', '#### ', '#    ', '#    ', '#    '],
  Q: [' ### ', '#   #', '#   #', '#   #', '# # #', '#  # ', ' ## #'],
  R: ['#### ', '#   #', '#   #', '#### ', '# #  ', '#  # ', '#   #'],
  S: [' ####', '#    ', '#    ', ' ### ', '    #', '    #', '#### '],
  T: ['#####', '  #  ', '  #  ', '  #  ', '  #  ', '  #  ', '  #  '],
  U: ['#   #', '#   #', '#   #', '#   #', '#   #', '#   #', ' ### '],
  V: ['#   #', '#   #', '#   #', '#   #', '#   #', ' # # ', '  #  '],
  W: ['#   #', '#   #', '#   #', '# # #', '# # #', '## ##', '#   #'],
  X: ['#   #', '#   #', ' # # ', '  #  ', ' # # ', '#   #', '#   #'],
  Y: ['#   #', '#   #', ' # # ', '  #  ', '  #  ', '  #  ', '  #  '],
  Z: ['#####', '    #', '   # ', '  #  ', ' #   ', '#    ', '#####'],
  a: ['     ', '     ', ' ### ', '    #', ' ####', '#   #', ' ####'],
  b: ['#    ', '#    ', '#### ', '#   #', '#   #', '#   #', '#### '],
  c: ['     ', '     ', ' ####', '#    ', '#    ', '#    ', ' ####'],
  d: ['    #', '    #', ' ####', '#   #', '#   #', '#   #', ' ####'],
  e: ['     ', '     ', ' ### ', '#   #', '#####', '#    ', ' ### '],
  f: ['  ## ', ' #  #', ' #   ', '#### ', ' #   ', ' #   ', ' #   '],
  g: ['     ', '     ', ' ### ', '#   #', '#   #', ' ####', '    #'],
  h: ['#    ', '#    ', '#### ', '#   #', '#   #', '#   #', '#   #'],
  i: ['     ', '  #  ', '     ', ' ##  ', '  #  ', '  #  ', ' ### '],
  j: ['     ', '   # ', '     ', '  ## ', '   # ', '   # ', '##   '],
  k: ['#    ', '#    ', '#  # ', '# #  ', '##   ', '# #  ', '#  # '],
  l: [' ##  ', '  #  ', '  #  ', '  #  ', '  #  ', '  #  ', ' ### '],
  m: ['     ', '     ', '## # ', '# # #', '# # #', '# # #', '# # #'],
  n: ['     ', '     ', '#### ', '#   #', '#   #', '#   #', '#   #'],
  o: ['     ', '     ', ' ### ', '#   #', '#   #', '#   #', ' ### '],
  p: ['     ', '     ', '#### ', '#   #', '#   #', '#### ', '#    '],
  q: ['     ', '     ', ' ####', '#   #', '#   #', ' ####', '    #'],
  r: ['     ', '     ', '# ## ', '##  #', '#    ', '#    ', '#    '],
  s: ['     ', '     ', ' ####', '#    ', ' ### ', '    #', '#### '],
  t: [' #   ', ' #   ', '#### ', ' #   ', ' #   ', ' #   ', '  ## '],
  u: ['     ', '     ', '#   #', '#   #', '#   #', '#   #', ' ### '],
  v: ['     ', '     ', '#   #', '#   #', '#   #', ' # # ', '  #  '],
  w: ['     ', '     ', '#   #', '#   #', '# # #', '# # #', ' # # '],
  x: ['     ', '     ', '#   #', ' # # ', '  #  ', ' # # ', '#   #'],
  y: ['     ', '     ', '#   #', '#   #', '#   #', ' ####', '    #'],
  z: ['     ', '     ', '#####', '   # ', '  #  ', ' #   ', '#####'],
  '0': [' ### ', '#  ##', '# # #', '##  #', '#   #', '#   #', ' ### '],
  '1': ['  #  ', ' ##  ', '  #  ', '  #  ', '  #  ', '  #  ', ' ### '],
  '2': [' ### ', '#   #', '    #', '   # ', '  #  ', ' #   ', '#####'],
  '3': ['#### ', '    #', '    #', ' ### ', '    #', '    #', '#### '],
  '4': ['   # ', '  ## ', ' # # ', '#  # ', '#####', '   # ', '   # '],
  '5': ['#####', '#    ', '#### ', '    #', '    #', '#   #', ' ### '],
  '6': [' ### ', '#    ', '#    ', '#### ', '#   #', '#   #', ' ### '],
  '7': ['#####', '    #', '   # ', '   # ', '  #  ', '  #  ', '  #  '],
  '8': [' ### ', '#   #', '#   #', ' ### ', '#   #', '#   #', ' ### '],
  '9': [' ### ', '#   #', '#   #', ' ####', '    #', '    #', ' ### '],
  '.': ['     ', '     ', '     ', '     ', '     ', '     ', ' ##  '],
  ',': ['     ', '     ', '     ', '     ', '     ', ' ##  ', ' #   '],
  ':': ['     ', ' ##  ', '     ', '     ', '     ', ' ##  ', '     '],
  ';': ['     ', ' ##  ', '     ', '     ', ' ##  ', ' ##  ', ' #   '],
  '!': ['  #  ', '  #  ', '  #  ', '  #  ', '  #  ', '     ', '  #  '],
  '?': [' ### ', '#   #', '    #', '   # ', '  #  ', '     ', '  #  '],
  '-': ['     ', '     ', '     ', '#####', '     ', '     ', '     '],
  '\u00b7': ['     ', '     ', '     ', '  #  ', '     ', '     ', '     '],
  "'": ['  #  ', '  #  ', ' #   ', '     ', '     ', '     ', '     '],
  '"': [' # # ', ' # # ', ' # # ', '     ', '     ', '     ', '     '],
  '(': ['   # ', '  #  ', ' #   ', ' #   ', ' #   ', '  #  ', '   # '],
  ')': [' #   ', '  #  ', '   # ', '   # ', '   # ', '  #  ', ' #   '],
  '%': ['#   #', '#  # ', '   # ', '  #  ', ' #   ', '#  # ', '#   #'],
  '&': [' ### ', '#   #', '#   #', ' # # ', '  #  ', ' # # ', '##  #'],
  '/': ['    #', '    #', '   # ', '  #  ', '  #  ', ' #   ', '#    '],
  '+': ['     ', '  #  ', '  #  ', '#####', '  #  ', '  #  ', '     '],
  '=': ['     ', '     ', '#####', '     ', '#####', '     ', '     '],
  '*': ['     ', '# # #', ' ### ', '#####', ' ### ', '# # #', '     '],
  '#': [' # # ', ' # # ', '#####', ' # # ', '#####', ' # # ', ' # # '],
  '$': ['  #  ', ' ####', '# # #', '# #  ', ' ### ', '  # #', '# # #', ' ####', '  #  '].slice(0, 7),
  '\u00b0': [' ### ', '#   #', ' ### ', '     ', '     ', '     ', '     '],
  _: ['     ', '     ', '     ', '     ', '     ', '     ', '#####'],
  '[': [' ### ', ' #   ', ' #   ', ' #   ', ' #   ', ' #   ', ' ### '],
  ']': [' ### ', '   # ', '   # ', '   # ', '   # ', '   # ', ' ### '],
});
// normalise characters the fonts do not carry
const NORM = { '\u2019': "'", '\u2018': "'", '\u201c': '"', '\u201d': '"', '\u2014': '-', '\u2013': '-', '\u00e9': 'e', '\u00f3': 'o', '\u00ed': 'i', '\u00e0': 'a', '\u2026': '.' };
function norm(s, upper) {
  let out = '';
  for (const ch of s) out += NORM[ch] || ch;
  return upper ? out.toUpperCase() : out;
}
function textW(font, s, sc) {
  s = norm(s, font === SERIF);
  let w = 0;
  for (const ch of s) { if (ch !== ' ') w += 0; w += (font.w + 1) * sc; }
  return Math.max(0, w - sc);
}
function drawText(font, s, x, y, sc, col, opts) {
  opts = opts || {};
  s = norm(s, font === SERIF);
  let cx = x;
  if (opts.align === 'center') cx = x - textW(font, s, sc) / 2;
  if (opts.align === 'right') cx = x - textW(font, s, sc);
  const ital = opts.italic ? 0.28 : 0;
  for (let i = 0; i < s.length; i++) {
    const g = font.map[s[i]];
    if (g) {
      for (let r = 0; r < g.length; r++) {
        const row = g[r];
        const skew = ital ? Math.floor(r * ital * sc) : 0;
        for (let cc = 0; cc < row.length; cc++) {
          if (row[cc] === '#') {
            const x0 = Math.floor(cx + cc * sc) + skew, y0 = Math.floor(y + r * sc);
            const x1 = Math.max(Math.floor(cx + (cc + 1) * sc) + skew, x0 + 1);
            const y1 = Math.max(Math.floor(y + (r + 1) * sc), y0 + 1);
            for (let yy = y0; yy < y1; yy++) for (let xx = x0; xx < x1; xx++) px(xx, yy, col);
          }
        }
      }
    }
    cx += (font.w + 1) * sc;
  }
}
function drawTextFit(font, s, cx, y, sc, maxW, col, opts) {
  // shrink scale until it fits maxW
  let s2 = sc;
  while (s2 > 0.5 && textW(font, s, s2) > maxW) s2 -= 0.1;
  drawText(font, s, cx, y, s2, col, Object.assign({ align: 'center' }, opts || {}));
  return s2;
}
function wrapText(font, s, sc, maxW) {
  const words = String(s).split(' ');
  const lines = [];
  let cur = '';
  for (const wd of words) {
    const t = cur ? cur + ' ' + wd : wd;
    if (textW(font, t, sc) <= maxW) { cur = t; continue; }
    if (cur) lines.push(cur);
    // hard-split a single overlong word
    let w2 = wd;
    while (textW(font, w2, sc) > maxW && w2.length > 1) {
      let cut = w2.length - 1;
      while (cut > 1 && textW(font, w2.slice(0, cut), sc) > maxW) cut--;
      lines.push(w2.slice(0, cut));
      w2 = w2.slice(cut);
    }
    cur = w2;
  }
  if (cur) lines.push(cur);
  return lines;
}
// fit wrapped text into maxLines lines, shrinking scale as needed
function fitWrap(font, s, sc, maxW, maxLines, minSc) {
  let s2 = sc;
  let lines = wrapText(font, s, s2, maxW);
  while (lines.length > maxLines && s2 > (minSc || 0.7)) {
    s2 = Math.round((s2 - 0.05) * 100) / 100;
    lines = wrapText(font, s, s2, maxW);
  }
  return { lines: lines.slice(0, maxLines), sc: s2 };
}
function drawLines(font, lines, x, y, sc, col, leading) {
  const lh = Math.round(font.h * sc) + (leading || 1);
  for (let i = 0; i < lines.length; i++) drawText(font, lines[i], x, y + i * lh, sc, col);
  return lines.length * lh;
}

// ---------------------------------------------------------------- scene helpers
function skyBands(x, y, w, h, cols) {
  const n = cols.length;
  for (let i = 0; i < n; i++) fillRect(x, y + Math.floor(h * i / n), w, Math.ceil(h / n) + 1, cols[i]);
}
function stars(x, y, w, h, n, seed) {
  for (let i = 0; i < n; i++) {
    const sx = x + 2 + h1(i, seed) * (w - 4), sy = y + 2 + h1(i, seed + 7) * (h * 0.7);
    px(Math.round(sx), Math.round(sy), WHITE);
    if (h1(i, seed + 13) > 0.7) px(Math.round(sx) + 1, Math.round(sy), WHITE);
  }
}
function birds(x, y, w, h, n, seed, col) {
  for (let i = 0; i < n; i++) {
    const bx = x + 6 + h1(i, seed) * (w - 14), by = y + 4 + h1(i, seed + 3) * h * 0.55;
    const s = 2 + Math.floor(h1(i, seed + 5) * 2);
    line(Math.round(bx - s), Math.round(by), Math.round(bx), Math.round(by - 1), col || INK);
    line(Math.round(bx), Math.round(by - 1), Math.round(bx + s), Math.round(by), col || INK);
  }
}
function clouds(x, y, w, h, n, seed, col) {
  for (let i = 0; i < n; i++) {
    const cx = x + 8 + h1(i, seed) * (w - 20), cy = y + 3 + h1(i, seed + 2) * h * 0.6;
    const r = 4 + Math.floor(h1(i, seed + 4) * 6);
    fillCircle(Math.round(cx), Math.round(cy), r, col || WHITE);
    fillCircle(Math.round(cx + r), Math.round(cy + 1), Math.round(r * 0.8), col || WHITE);
    fillCircle(Math.round(cx - r), Math.round(cy + 1), Math.round(r * 0.7), col || WHITE);
  }
}
function windowsGrid(x, y, w, h, cols, rows, lit, seed, dark) {
  const cw = w / cols, chh = h / rows;
  for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) {
    const on = h1(r * 31 + c, seed) < 0.55;
    const wx = Math.round(x + c * cw + cw * 0.2), wy = Math.round(y + r * chh + chh * 0.2);
    const ww = Math.max(1, Math.round(cw * 0.5)), hh = Math.max(1, Math.round(chh * 0.5));
    fillRect(wx, wy, ww, hh, on ? lit : (dark || C('#232838')));
  }
}
function crowdDots(x, y, w, n, seed, cols) {
  for (let i = 0; i < n; i++) {
    const cx = x + 2 + h1(i, seed) * (w - 4), cy = y + h1(i, seed + 11) * 6;
    const c = cols[Math.floor(h1(i, seed + 17) * cols.length) % cols.length];
    fillCircle(Math.round(cx), Math.round(cy), 1, c);
    fillRect(Math.round(cx) - 1, Math.round(cy) + 1, 3, 3, c);
  }
}
function waves(x, y, w, rows, seed, col) {
  for (let r = 0; r < rows; r++) {
    const yy = y + r * 4;
    for (let xx = x; xx < x + w; xx++) {
      const off = Math.round(Math.sin((xx + r * 13 + seed) * 0.35) * 1.5);
      if ((xx + r * 7) % 9 < 5) px(xx, yy + off, col);
    }
  }
}
function tree(x, y, s, col, trunk) {
  polyFill([[x, y - 3 * s], [x - 2 * s, y], [x + 2 * s, y]], col);
  fillRect(x - 1, y, 2, 2 * s, trunk || BROWN);
}
function flag(x, y, h, col1, col2) {
  vline(x, y - h, h, INK);
  polyFill([[x, y - h], [x + 8, y - h + 2], [x, y - h + 4]], col1);
  if (col2) polyFill([[x, y - h + 4], [x + 8, y - h + 6], [x, y - h + 8]], col2);
}
function smoke(x, y, n, seed, col) {
  for (let i = 0; i < n; i++) {
    const sx = x + Math.round((h1(i, seed) - 0.5) * 14) + Math.round(i * 1.2);
    const sy = y - i * 5;
    fillCircle(sx, sy, 3 + Math.floor(h1(i, seed + 3) * 4), col || C('#9A9A9A'));
  }
}
function seismo(x, y, w, amp, seed, col) {
  let px0 = x, py0 = y;
  const step = 6;
  for (let xx = x + step; xx <= x + w; xx += step) {
    const yy = y + Math.round((h1(Math.round(xx / step), seed) - 0.5) * 2 * amp);
    line(px0, py0, xx, yy, col);
    px0 = xx; py0 = yy;
  }
}
function banner(x, y, w, text, bg) {
  fillRect(x, y, w, 16, bg || RED);
  drawText(SANS, text, x + w / 2, y + 4, 1, WHITE, { align: 'center' });
}
function badgePill(x, y, text, bg) {
  const w = textW(SANS, text, 1) + 10, h = 12;
  fillRect(x + 1, y, w - 2, h, bg);
  fillRect(x, y + 1, w, h - 2, bg);
  drawText(SANS, text, x + w / 2, y + 3, 1, WHITE, { align: 'center' });
  return w;
}
const STATUS_FILL = { CONFIRMED: GREEN, OFFICIAL: NAVY, REPORTED: AMBER, CLAIM: RED };
function statusBadge(x, y, status) { return badgePill(x, y, status, STATUS_FILL[status] || NAVY); }

// ---------------------------------------------------------------- the 13 scenes
function sceneTaipei(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [DUSK1, DUSK2, DUSK3, NAVY]);
  fillCircle(x + Math.round(w * 0.78), y + 26, 11, C('#F6D98A'));
  clouds(x, y + 6, w, 40, 4, 11, C('#F2C9A0'));
  birds(x, y + 8, w, 40, 5, 21, WHITE);
  // skyline silhouettes
  const base = y + h - 26;
  const towers = [0.10, 0.30, 0.48, 0.62, 0.78, 0.90];
  for (let i = 0; i < towers.length; i++) {
    const tx = x + Math.round(w * towers[i]) - 14;
    const th = 34 + Math.floor(h1(i, 31) * 34);
    fillRect(tx, base - th, 28, th + 26, C('#232838'));
    windowsGrid(tx + 2, base - th + 3, 24, th - 4, 3, Math.max(3, Math.floor(th / 9)), C('#F6D98A'), 40 + i);
  }
  // Taipei 101, centre: stacked narrowing tiers + spire
  const cx = x + Math.round(w * 0.5);
  let tw = 46, ty = base;
  for (let t = 0; t < 7; t++) {
    const th = 9;
    fillRect(cx - tw / 2, ty - th, tw, th, t % 2 ? C('#2E3A55') : C('#3A4A6B'));
    windowsGrid(cx - tw / 2 + 2, ty - th + 1, tw - 4, th - 2, Math.max(2, Math.floor(tw / 9)), 1, C('#FFE9A8'), 60 + t);
    ty -= th; tw -= 5;
  }
  fillRect(cx - 2, ty - 16, 4, 16, C('#2E3A55'));
  fillCircle(cx, ty - 18, 2, C('#F6D98A'));
  // street + crowd + flags + ballot box
  fillRect(x, base, w, 26, C('#3A3F52'));
  for (let i = 0; i < 26; i++) hline(x + Math.floor(h1(i, 71) * w), base + 12 + Math.floor(h1(i, 73) * 10), 3, C('#D8C98A'));
  crowdDots(x + 8, base + 2, w - 16, 46, 81, [RED, WHITE, GOLD, C('#7FB3D5')]);
  flag(x + 12, base + 2, 12, RED, WHITE);
  flag(x + w - 22, base + 2, 12, RED, WHITE);
  // ballot box with check
  fillRect(x + Math.round(w * 0.5) - 16, base - 2, 32, 22, WHITE);
  rect(x + Math.round(w * 0.5) - 16, base - 2, 32, 22, INK);
  fillRect(x + Math.round(w * 0.5) - 10, base - 8, 20, 6, NAVY);
  line(x + Math.round(w * 0.5) - 9, base + 10, x + Math.round(w * 0.5) - 3, base + 16, RED);
  line(x + Math.round(w * 0.5) - 3, base + 16, x + Math.round(w * 0.5) + 9, base + 2, RED);
  banner(x, y + h - 16, w, '53.7% IN TAIPEI');
  resetClip();
}
function sceneKunar(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [C('#F2D8A0'), C('#E8B878'), C('#B98A5A'), C('#8A6A4A')]);
  fillCircle(x + Math.round(w * 0.16), y + 18, 10, C('#FFF2C8'));
  birds(x, y + 6, w, 30, 5, 91, INK);
  // mountains, layered
  polyFill([[x, y + h], [x + w * 0.22, y + 26], [x + w * 0.45, y + h]], C('#7A6A58'));
  polyFill([[x + w * 0.35, y + h], [x + w * 0.62, y + 18], [x + w * 0.9, y + h]], C('#5E5244'));
  polyFill([[x + w * 0.55, y + 18], [x + w * 0.62, y + 30], [x + w * 0.68, y + 18]], WHITE);
  polyFill([[x + w * 0.16, y + 26], [x + w * 0.22, y + 38], [x + w * 0.28, y + 26]], WHITE);
  // valley floor
  fillRect(x, y + h - 34, w, 34, C('#A8895F'));
  for (let i = 0; i < 14; i++) tree(x + 8 + Math.floor(h1(i, 101) * (w - 20)), y + h - 8 - Math.floor(h1(i, 103) * 18), 2, SAGED);
  // schoolhouse, red roof
  const sx = x + Math.round(w * 0.38), sy = y + h - 62;
  fillRect(sx, sy + 16, 62, 26, C('#F2E8D0'));
  polyFill([[sx - 5, sy + 17], [sx + 31, sy - 2], [sx + 67, sy + 17]], RED);
  fillRect(sx + 26, sy + 28, 10, 14, BROWN);
  fillRect(sx + 6, sy + 22, 8, 8, C('#7FB3D5')); fillRect(sx + 48, sy + 22, 8, 8, C('#7FB3D5'));
  // smoke plume
  smoke(sx + 52, sy - 4, 6, 111, C('#8A8A8A'));
  // ambulance
  const ax = x + Math.round(w * 0.68), ay = y + h - 26;
  fillRect(ax, ay, 34, 12, WHITE); rect(ax, ay, 34, 12, INK);
  fillRect(ax + 24, ay - 4, 10, 5, WHITE); rect(ax + 24, ay - 4, 10, 5, INK);
  fillRect(ax + 12, ay + 3, 8, 2, RED); fillRect(ax + 15, ay, 2, 8, RED);
  fillCircle(ax + 7, ay + 13, 3, INK); fillCircle(ax + 26, ay + 13, 3, INK);
  // rescue figures
  for (let i = 0; i < 6; i++) {
    const fx = x + 14 + i * 12 + Math.floor(h1(i, 121) * 6), fy = y + h - 16;
    fillCircle(fx, fy - 6, 2, C('#F2C9A0'));
    fillRect(fx - 2, fy - 4, 4, 7, i % 2 ? RED : NAVY);
  }
  banner(x, y + h - 16, w, '10 DEAD, 110 HURT');
  resetClip();
}
function sceneDrones(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [NIGHT2, NIGHT, C('#1E2F52')]);
  stars(x, y, w, h * 0.5, 26, 131);
  fillCircle(x + Math.round(w * 0.82), y + 20, 10, C('#E8E4D0'));
  fillCircle(x + Math.round(w * 0.82) - 3, y + 17, 2, C('#C8C4B0'));
  // cityscape, dense lit windows
  const base = y + h - 26;
  for (let i = 0; i < 9; i++) {
    const tx = x + i * Math.floor(w / 9);
    const th = 30 + Math.floor(h1(i, 141) * 44);
    fillRect(tx + 1, base - th, Math.floor(w / 9) - 2, th + 26, C('#1B2233'));
    windowsGrid(tx + 3, base - th + 3, Math.floor(w / 9) - 6, th - 4, 3, Math.max(3, Math.floor(th / 10)), C('#FFD97A'), 150 + i);
  }
  // dotted drone flight paths + drone silhouettes
  for (let d = 0; d < 7; d++) {
    const y0 = y + 14 + Math.floor(h1(d, 161) * (h * 0.45));
    const x0 = x + Math.floor(h1(d, 163) * w * 0.4);
    for (let s = 0; s < 26; s += 3) px(x0 + s, y0 + Math.round(Math.sin(s * 0.3) * 3), C('#FFD97A'));
    const dx = x0 + 30 + Math.floor(h1(d, 165) * 40), dy = y0;
    fillRect(dx - 5, dy - 1, 11, 2, INK);
    fillRect(dx - 1, dy - 5, 2, 11, INK);
    px(dx - 5, dy - 2, RED); px(dx + 5, dy - 2, RED);
    fillCircle(dx, dy, 2, C('#3A3F52'));
  }
  // explosion glow
  const ex = x + Math.round(w * 0.62), ey = base - 52;
  fillCircle(ex, ey, 16, ORANGE); fillCircle(ex, ey, 10, YELLOW); fillCircle(ex, ey, 5, WHITE);
  smoke(ex - 4, ey - 14, 4, 171, C('#5A5A5A'));
  // street
  fillRect(x, base, w, 26, C('#232838'));
  crowdDots(x + 8, base + 4, w - 16, 22, 181, [WHITE, GOLD, RED]);
  banner(x, y + h - 16, w, '1,246 DRONES CLAIMED');
  resetClip();
}
function sceneVictoria(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [NIGHT, C('#24365C'), C('#3A4A6B')]);
  stars(x, y, w, h * 0.5, 20, 191);
  fillCircle(x + Math.round(w * 0.85), y + 14, 7, C('#E8E4D0'));
  // parliament building
  const bx = x + Math.round(w * 0.5) - 52, by = y + h - 46;
  fillRect(bx, by + 10, 104, 36, C('#E8DCC0'));
  polyFill([[bx - 4, by + 11], [bx + 52, by - 8], [bx + 108, by + 11]], C('#D8C8A0'));
  for (let i = 0; i < 6; i++) fillRect(bx + 8 + i * 16, by + 12, 5, 24, WHITE);
  fillRect(bx + 44, by + 24, 16, 12, BROWN);
  // ballot box + VOTE sign
  fillRect(x + 14, by + 22, 22, 16, WHITE); rect(x + 14, by + 22, 22, 16, INK);
  fillRect(x + 19, by + 17, 12, 5, RED);
  fillRect(x + w - 40, by + 8, 26, 12, NAVY);
  drawText(SANS, 'VOTE', x + w - 27, by + 11, 1, WHITE);
  flag(x + w - 14, by + 6, 12, C('#1E6B3A'), GOLD);
  flag(x + 20, by + 6, 12, NAVY, WHITE);
  fillRect(x, y + h - 12, w, 12, C('#2E3A2E'));
  crowdDots(x + 8, y + h - 10, w - 16, 30, 201, [WHITE, RED, GOLD, C('#7FB3D5')]);
  resetClip();
}
function sceneMacys(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [C('#BFD9EE'), C('#DCE9F2'), C('#EFE6CC')]);
  clouds(x, y + 4, w, 26, 3, 211, WHITE);
  fillCircle(x + Math.round(w * 0.8), y + 14, 8, C('#FFE9A8'));
  // buildings both sides
  for (let i = 0; i < 3; i++) {
    const bx = x + 2 + i * 26, bh = 34 + Math.floor(h1(i, 221) * 18);
    fillRect(bx, y + h - 30 - bh, 22, bh + 30, C('#8A7A62'));
    windowsGrid(bx + 2, y + h - 28 - bh, 18, bh - 4, 2, 4, C('#FFE9A8'), 230 + i);
  }
  for (let i = 0; i < 3; i++) {
    const bx = x + w - 24 - i * 26, bh = 30 + Math.floor(h1(i, 241) * 20);
    fillRect(bx, y + h - 30 - bh, 22, bh + 30, C('#6E6252'));
    windowsGrid(bx + 2, y + h - 28 - bh, 18, bh - 4, 2, 4, C('#FFE9A8'), 250 + i);
  }
  // street
  fillRect(x, y + h - 30, w, 30, C('#5A5A5A'));
  for (let i = 0; i < 8; i++) fillRect(x + 10 + i * 24, y + h - 17, 12, 2, C('#F2E8D0'));
  // turkey balloon
  const tx = x + Math.round(w * 0.38), ty = y + 26;
  fillCircle(tx, ty, 12, C('#8A5A30'));
  fillCircle(tx - 12, ty + 2, 6, C('#8A5A30')); fillCircle(tx + 12, ty + 2, 6, C('#8A5A30'));
  polyFill([[tx - 3, ty - 12], [tx, ty - 20], [tx + 3, ty - 12]], RED);
  px(tx - 4, ty - 2, WHITE); px(tx + 4, ty - 2, WHITE);
  line(tx, ty + 12, tx - 2, y + h - 30, INK);
  // star balloon
  star5(x + Math.round(w * 0.68), y + 24, 11, GOLD);
  line(x + Math.round(w * 0.68), y + 35, x + Math.round(w * 0.68) + 3, y + h - 30, INK);
  // confetti
  for (let i = 0; i < 40; i++) px(x + 4 + Math.floor(h1(i, 261) * (w - 8)), y + 8 + Math.floor(h1(i, 263) * (h - 40)), [RED, GOLD, GREEN, NAVY, ORANGE][i % 5]);
  // marching band dots
  for (let r = 0; r < 2; r++) for (let i = 0; i < 12; i++) {
    const mx = x + 34 + i * 11, my = y + h - 26 + r * 6;
    fillCircle(mx, my, 1, NAVY); fillRect(mx - 1, my + 1, 3, 3, r ? RED : NAVY);
  }
  resetClip();
}
function sceneLAQuake(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [C('#F2D8A0'), C('#E8C88A'), C('#D8B878')]);
  fillCircle(x + Math.round(w * 0.2), y + 14, 9, C('#FFF2C8'));
  clouds(x, y + 4, w, 24, 3, 271, WHITE);
  // seismograph zigzag across the sky
  seismo(x + 6, y + 34, w - 12, 8, 281, RED);
  fillRect(x, y + 44, w, 1, INK);
  // houses
  for (let i = 0; i < 4; i++) {
    const hx = x + 12 + i * 44, hy = y + h - 34;
    fillRect(hx, hy, 30, 16, i % 2 ? C('#E8DCC0') : C('#D8C8A0'));
    polyFill([[hx - 2, hy], [hx + 15, hy - 10], [hx + 32, hy]], RED);
    fillRect(hx + 12, hy + 7, 6, 9, BROWN);
    if (i === 2) { line(hx + 4, hy, hx + 26, hy + 16, INK); line(hx + 26, hy, hx + 8, hy + 16, INK); }
  }
  // palm trees
  for (let i = 0; i < 3; i++) {
    const px0 = x + 30 + i * 62, py0 = y + h - 20;
    line(px0, py0, px0, py0 - 16, BROWN);
    line(px0, py0 - 16, px0 - 8, py0 - 20, SAGED); line(px0, py0 - 16, px0 + 8, py0 - 20, SAGED);
    line(px0, py0 - 16, px0 - 6, py0 - 12, SAGED); line(px0, py0 - 16, px0 + 6, py0 - 12, SAGED);
  }
  // cracked ground + ocean waves at bottom
  fillRect(x, y + h - 20, w, 20, C('#C8A878'));
  line(x + 10, y + h - 20, x + 40, y + h - 8, INK); line(x + 40, y + h - 8, x + 70, y + h - 18, INK);
  line(x + 90, y + h - 20, x + 130, y + h - 6, INK); line(x + 150, y + h - 20, x + 180, y + h - 10, INK);
  fillRect(x, y + h - 8, w, 8, SEA);
  waves(x, y + h - 7, w, 2, 291, WHITE);
  resetClip();
}
function sceneFalklands(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [C('#BFD9EE'), C('#DCE9F2'), C('#EFE6CC')]);
  clouds(x, y + 4, w, 24, 3, 301, WHITE);
  fillCircle(x + Math.round(w * 0.78), y + 14, 8, C('#FFE9A8'));
  birds(x, y + 6, w, 26, 4, 311, INK);
  // sea
  fillRect(x, y + 40, w, h - 40, SEA);
  waves(x, y + 44, w, 4, 321, C('#BFD9EE'));
  waves(x, y + 62, w, 3, 331, WHITE);
  // oil rig platform
  const rx = x + Math.round(w * 0.55), ry = y + 46;
  line(rx - 14, ry + 26, rx - 8, ry, INK); line(rx + 14, ry + 26, rx + 8, ry, INK);
  line(rx - 14, ry + 26, rx + 14, ry + 26, INK);
  fillRect(rx - 20, ry - 6, 40, 8, C('#8A7A62'));
  fillRect(rx - 12, ry - 22, 8, 16, C('#6E6252'));
  line(rx - 8, ry - 22, rx - 2, ry - 34, INK); line(rx - 2, ry - 34, rx + 4, ry - 22, INK);
  fillCircle(rx + 16, ry - 10, 3, ORANGE); fillCircle(rx + 16, ry - 10, 1, YELLOW);
  // ship
  const sx = x + 12, sy = y + 52;
  polyFill([[sx, sy], [sx + 52, sy], [sx + 46, sy + 10], [sx + 6, sy + 10]], C('#5A3A28'));
  fillRect(sx + 8, sy - 8, 12, 8, RED); fillRect(sx + 22, sy - 8, 12, 8, NAVY); fillRect(sx + 36, sy - 8, 10, 8, GOLD);
  fillRect(sx + 40, sy - 16, 5, 8, WHITE);
  smoke(sx + 42, sy - 18, 3, 341, C('#C8C8C8'));
  // gavel on a cream disc, bottom right
  fillCircle(x + w - 22, y + h - 20, 13, C('#F2E8D0'));
  ring(x + w - 22, y + h - 20, 13, INK);
  fillRect(x + w - 32, y + h - 24, 14, 5, BROWN);
  line(x + w - 25, y + h - 21, x + w - 12, y + h - 12, BROWN);
  fillRect(x + w - 26, y + h - 12, 12, 3, BROWN);
  resetClip();
}
function sceneTiangong(x, y, w, h) {
  setClip(x, y, w, h);
  fillRect(x, y, w, h, NIGHT2);
  stars(x, y, w, h * 0.7, 44, 351);
  // Earth curve at bottom
  fillCircle(x + Math.round(w * 0.5), y + h + 150, 190, C('#3E6E8E'));
  fillCircle(x + Math.round(w * 0.5) - 40, y + h + 148, 26, SAGED);
  fillCircle(x + Math.round(w * 0.5) + 52, y + h + 152, 18, SAGED);
  fillRect(x, y + h - 16, w, 2, C('#BFD9EE'));
  for (let i = 0; i < 10; i++) fillRect(x + Math.floor(h1(i, 361) * w), y + h - 12 + Math.floor(h1(i, 363) * 8), 8 + Math.floor(h1(i, 365) * 10), 2, WHITE);
  // station: core + solar wings
  const cx = x + Math.round(w * 0.5), cy = y + Math.round(h * 0.42);
  fillRect(cx - 66, cy - 5, 52, 10, C('#7A8A9A'));
  fillRect(cx + 14, cy - 5, 52, 10, C('#7A8A9A'));
  for (let i = 0; i < 5; i++) { vline(cx - 60 + i * 11, cy - 5, 10, C('#4A5A6A')); vline(cx + 20 + i * 11, cy - 5, 10, C('#4A5A6A')); }
  fillRect(cx - 16, cy - 7, 32, 14, C('#C8CCD4'));
  fillRect(cx - 16, cy - 7, 32, 3, C('#9AA0AC'));
  fillCircle(cx - 20, cy, 4, C('#E8E4D0'));
  fillCircle(cx + 20, cy, 4, C('#E8E4D0'));
  line(cx, cy - 7, cx, cy - 16, WHITE);
  fillCircle(cx, cy - 18, 2, RED);
  // small capsule + stars streak
  fillRect(x + Math.round(w * 0.2), y + 20, 10, 5, C('#C8CCD4'));
  fillCircle(x + Math.round(w * 0.2) + 10, y + 22, 3, C('#E8E4D0'));
  resetClip();
}
function sceneMyanmar(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [C('#F2D8A0'), C('#E8C88A'), C('#C8A878')]);
  fillCircle(x + Math.round(w * 0.8), y + 14, 9, C('#FFF2C8'));
  // hills
  polyFill([[x, y + 44], [x + w * 0.3, y + 24], [x + w * 0.6, y + 44]], SAGED);
  polyFill([[x + w * 0.4, y + 44], [x + w * 0.7, y + 20], [x + w, y + 44]], C('#6E8F6E'));
  // plane silhouette
  const px0 = x + Math.round(w * 0.3), py0 = y + 16;
  fillRect(px0, py0, 26, 3, INK);
  polyFill([[px0 + 8, py0], [px0 + 14, py0 - 6], [px0 + 18, py0]], INK);
  polyFill([[px0 + 20, py0], [px0 + 26, py0 - 4], [px0 + 26, py0]], INK);
  // village huts
  for (let i = 0; i < 4; i++) {
    const hx = x + 10 + i * 44, hy = y + h - 26;
    fillRect(hx, hy, 30, 14, C('#C8A878'));
    polyFill([[hx - 3, hy], [hx + 15, hy - 12], [hx + 33, hy]], C('#8A5A30'));
    fillRect(hx + 12, hy + 6, 6, 8, BROWN);
  }
  fillRect(x, y + h - 12, w, 12, C('#7A9A5A'));
  for (let i = 0; i < 8; i++) tree(x + 6 + Math.floor(h1(i, 371) * (w - 14)), y + h - 4, 2, SAGED);
  // smoke + flowers
  smoke(x + Math.round(w * 0.6), y + h - 34, 5, 381, C('#8A8A8A'));
  for (let i = 0; i < 16; i++) {
    const fx = x + 4 + Math.floor(h1(i, 391) * (w - 8)), fy = y + h - 8 + Math.floor(h1(i, 393) * 6);
    fillCircle(fx, fy, 1, [RED, GOLD, WHITE, ORANGE][i % 4]);
  }
  resetClip();
}
function sceneNetanyahu(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [C('#BFD9EE'), C('#DCE9F2'), C('#EFE6CC')]);
  clouds(x, y + 4, w, 22, 3, 401, WHITE);
  // government building with dome
  const bx = x + Math.round(w * 0.5) - 58, by = y + h - 40;
  fillRect(bx, by, 116, 40, C('#E8DCC0'));
  for (let i = 0; i < 7; i++) fillRect(bx + 6 + i * 16, by + 8, 5, 24, WHITE);
  fillRect(bx + 50, by + 24, 16, 8, BROWN);
  fillCircle(bx + 58, by, 20, C('#7FB3D5'));
  fillRect(bx + 38, by - 20, 40, 20, C('#7FB3D5'));
  fillRect(bx + 56, by - 28, 4, 8, GOLD);
  fillCircle(bx + 58, by - 30, 2, GOLD);
  // two podiums + flags
  for (let i = 0; i < 2; i++) {
    const px0 = x + 34 + i * 44, py0 = y + h - 22;
    fillRect(px0, py0, 16, 10, i ? NAVY : C('#8A7A62'));
    line(px0 + 8, py0, px0 + 8, py0 - 8, INK);
    fillCircle(px0 + 8, py0 - 9, 2, INK);
    fillCircle(px0 + 8, py0 - 14, 2, C('#F2C9A0'));
    fillRect(px0 + 6, py0 - 12, 4, 4, i ? RED : NAVY);
  }
  flag(x + 16, by + 4, 14, WHITE, C('#2C4A7A'));
  flag(x + w - 26, by + 4, 14, WHITE, C('#2C4A7A'));
  fillRect(x, y + h - 12, w, 12, C('#8A7A62'));
  crowdDots(x + 8, y + h - 10, w - 16, 18, 411, [WHITE, NAVY, GOLD]);
  resetClip();
}
function sceneAlgeria(x, y, w, h) {
  setClip(x, y, w, h);
  fillRect(x, y, w, h, C('#E8DCC0'));
  fillRect(x, y, w, 10, C('#D8C8A0'));
  // arches
  for (let i = 0; i < 3; i++) {
    const ax = x + 12 + i * 62;
    fillCircle(ax + 18, y + 26, 18, C('#F2E8D0'));
    fillRect(ax, y + 26, 36, 34, C('#F2E8D0'));
    rect(ax, y + 26, 36, 34, C('#C8B898'));
  }
  // ballot box centre
  const bx = x + Math.round(w * 0.5) - 16, by = y + h - 44;
  fillRect(bx, by, 32, 24, WHITE); rect(bx, by, 32, 24, INK);
  fillRect(bx + 6, by - 6, 20, 6, GREEN);
  fillRect(bx + 12, by + 8, 8, 2, RED); fillRect(bx + 15, by + 5, 2, 8, RED);
  // Algerian flag on the wall
  fillRect(x + w - 34, y + 14, 24, 14, GREEN);
  fillRect(x + w - 22, y + 14, 12, 14, WHITE);
  fillCircle(x + w - 22, y + 21, 4, RED);
  // crowd queue
  for (let i = 0; i < 10; i++) {
    const fx = x + 12 + i * 17, fy = y + h - 14;
    fillCircle(fx, fy - 7, 2, C('#F2C9A0'));
    fillRect(fx - 2, fy - 5, 4, 8, [NAVY, GREEN, RED, WHITE][i % 4]);
  }
  fillRect(x, y + h - 6, w, 6, C('#8A7A62'));
  resetClip();
}
function scenePalmeiras(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [NIGHT, C('#1E2F52'), C('#2E3A55')]);
  stars(x, y, w, h * 0.4, 14, 421);
  // floodlight towers
  for (const fx of [x + 14, x + w - 14]) {
    vline(fx, y + 8, 34, WHITE);
    fillRect(fx - 8, y + 4, 16, 6, WHITE);
    for (let i = 0; i < 4; i++) px(fx - 6 + i * 4, y + 6, YELLOW);
    polyFill([[fx - 8, y + 10], [fx + 8, y + 10], [fx + 26, y + 46], [fx - 26, y + 46]], C('#F2E8D0'));
  }
  // stands: tiered crowd
  for (let r = 0; r < 4; r++) {
    fillRect(x, y + 26 + r * 8, w, 8, r % 2 ? C('#2E4A2E') : C('#3A5A3A'));
    for (let i = 0; i < 34; i++) {
      const cx = x + 3 + Math.floor(h1(i + r * 40, 431) * (w - 6));
      px(cx, y + 29 + r * 8, [WHITE, GOLD, GREEN, RED][Math.floor(h1(i, 433 + r) * 4)]);
      px(cx, y + 31 + r * 8, [WHITE, GOLD, GREEN, RED][Math.floor(h1(i, 437 + r) * 4)]);
    }
  }
  // pitch
  fillRect(x, y + h - 30, w, 30, C('#2E7A3A'));
  for (let i = 0; i < 6; i++) fillRect(x, y + h - 30 + i * 5, w, 2, C('#358A42'));
  hline(x, y + h - 16, w, WHITE);
  // goal net
  const gx = x + Math.round(w * 0.62), gy = y + h - 28;
  rect(gx, gy, 34, 18, WHITE);
  for (let i = 1; i < 6; i++) vline(gx + i * 5, gy, 18, C('#D8D8D8'));
  for (let i = 1; i < 3; i++) hline(gx, gy + i * 6, 34, C('#D8D8D8'));
  // ball
  fillCircle(x + Math.round(w * 0.3), y + h - 10, 4, WHITE);
  px(x + Math.round(w * 0.3), y + h - 10, INK);
  // scoreboard
  fillRect(x + 8, y + 8, 34, 14, INK);
  drawText(SANS, '1-0', x + 25, y + 11, 1, WHITE, { align: 'center' });
  resetClip();
}
function sceneKamchatka(x, y, w, h) {
  setClip(x, y, w, h);
  skyBands(x, y, w, h, [C('#BFD9EE'), C('#DCE9F2'), C('#EFE6CC')]);
  clouds(x, y + 4, w, 22, 3, 441, WHITE);
  // seismograph line across the sky
  seismo(x + 6, y + 16, w - 12, 5, 451, RED);
  // snow peaks behind
  polyFill([[x, y + h], [x + w * 0.2, y + 30], [x + w * 0.4, y + h]], C('#D8DEE8'));
  polyFill([[x + w * 0.6, y + h], [x + w * 0.82, y + 26], [x + w, y + h]], C('#C8D2DE'));
  polyFill([[x + w * 0.16, y + 30], [x + w * 0.2, y + 38], [x + w * 0.24, y + 30]], WHITE);
  // volcano
  const vx = x + Math.round(w * 0.5);
  polyFill([[vx - 62, y + h - 12], [vx, y + 34], [vx + 62, y + h - 12]], C('#5A4A42'));
  polyFill([[vx - 14, y + 34], [vx, y + 48], [vx + 14, y + 34]], WHITE);
  fillRect(vx - 8, y + 34, 16, 4, ORANGE);
  smoke(vx - 2, y + 30, 5, 461, C('#8A8A8A'));
  // snow ground + trees
  fillRect(x, y + h - 12, w, 12, WHITE);
  for (let i = 0; i < 30; i++) px(x + Math.floor(h1(i, 471) * w), y + h - 10 + Math.floor(h1(i, 473) * 8), C('#BFD9EE'));
  for (let i = 0; i < 5; i++) tree(x + 10 + i * 38, y + h - 4, 2, SAGED);
  resetClip();
}
const SCENES = [sceneTaipei, sceneKunar, sceneDrones, sceneVictoria, sceneMacys, sceneLAQuake,
  sceneFalklands, sceneTiangong, sceneMyanmar, sceneNetanyahu, sceneAlgeria, scenePalmeiras, sceneKamchatka];

// ---------------------------------------------------------------- data (from the spec only)
const STORIES = [
  { n: 1, place: 'TAIPEI', region: 'E. ASIA', cat: 'ELECTION', status: 'CONFIRMED',
    headline: 'KMT holds Taipei as Taiwan votes',
    body: 'Chiang Wan-an re-elected mayor, 53.7%; Shen 45.7%. KMT 11, DPP 10 of 22. Nuclear vote passes.',
    why: 'DPP concedes; two recounts sought.', src: 'Focus Taiwan / CNA \u00b7 AP \u00b7 Reuters', banner: '53.7% IN TAIPEI' },
  { n: 2, place: 'KUNAR, AFGHANISTAN', region: 'S. ASIA', cat: 'DISASTER', status: 'REPORTED',
    headline: 'Afghan school blast kills 10, officials say',
    body: 'Interior Ministry count, Kunar province. About 110 hurt. Cause not established; officials blame depot negligence.',
    why: "Among the year's deadliest school blasts.", src: 'Reuters \u00b7 AP', banner: '10 DEAD, 110 HURT' },
  { n: 3, place: 'EUROPE', region: 'EUROPE', cat: 'WAR', status: 'CLAIM',
    headline: 'Russia claims 1,246 drones downed',
    body: 'Overnight into Saturday, Moscow says. Ukraine: Russian drones kill at least 10, seven in Nizhyn. Air force: 141 downed or jammed.',
    why: "Among the war's highest counts.", src: 'Reuters \u00b7 AP', banner: '1,246 DRONES CLAIMED' },
  { n: 4, place: 'MELBOURNE', region: 'OCEANIA', cat: 'ELECTION', status: 'CONFIRMED',
    headline: 'Victoria votes Labor out after 12 years',
    body: "Premier Carroll loses his own seat. Jess Wilson to be premier. 09:30 UTC concession.", src: 'ABC \u00b7 AAP' },
  { n: 5, place: 'NEW YORK', region: 'N. AMERICA', cat: 'CULTURE', status: 'CONFIRMED',
    headline: "Macy's 100th parade marches, two days late",
    body: 'First postponement ever; a storm put it off 2 days, from Thursday. 13:30 UTC.', src: 'CBS New York \u00b7 ABC News' },
  { n: 6, place: 'LOS ANGELES', region: 'N. AMERICA', cat: 'DISASTER', status: 'OFFICIAL',
    headline: 'M5.0 quake shakes Los Angeles; no injuries',
    body: 'Off Manhattan Beach; 40+ aftershocks. Strongest there in 12 years, USGS. 17:30 UTC.', src: 'USGS \u00b7 NBC \u00b7 CBS LA' },
  { n: 7, place: 'FALKLANDS', region: 'LATIN AM.', cat: 'LAW', status: 'CONFIRMED',
    headline: 'Tribunal rejects Argentina on Falklands oil',
    body: 'Judges vote 18-3 not to halt UK drilling. Sea Lion oil drilling can go ahead.', src: 'Reuters \u00b7 Hamburg' },
  { n: 8, place: 'SPACE', region: 'GLOBAL', cat: 'SCIENCE', status: 'OFFICIAL',
    headline: 'Tiangong crews hand over in orbit',
    body: "First foreign guest on Shenzhou-23: Pakistan's Zeeshan Ali.", src: 'CMSA via Xinhua' },
  { n: 9, place: 'MOE BYE, MYANMAR', region: 'SE ASIA', cat: 'CONFLICT', status: 'REPORTED',
    headline: 'Myanmar air strike hits a wedding',
    body: '21 dead, incl. 5 children, rights group. Army bombs, witnesses told AFP.', src: 'AFP \u00b7 Al Jazeera' },
  { n: 10, place: 'JERUSALEM', region: 'MID. EAST', cat: 'POLITICS', status: 'REPORTED',
    headline: 'Netanyahu offers rival Eisenkot first turn as PM',
    body: 'Rotation deal offered; no answer yet. Eisenkot holds the mandate to 6 Dec.', src: 'Times of Israel \u00b7 Haaretz' },
  { n: 11, place: 'ALGIERS', region: 'AFRICA', cat: 'ELECTION', status: 'OFFICIAL',
    headline: 'Algeria votes in local elections',
    body: 'Town councils and provincial assemblies renewed. Turnout 34.52%.', src: 'ANIE \u00b7 AFP' },
  { n: 12, place: 'MONTEVIDEO', region: 'LATIN AM.', cat: 'SPORT', status: 'CONFIRMED',
    headline: 'Palmeiras win Copa Libertadores',
    body: 'Ramon Sosa header, minute 52; 4th title. Final in Montevideo ends 1-0. 20:00 UTC kick-off.', src: 'Infobae \u00b7 Flashscore' },
  { n: 13, place: 'KAMCHATKA', region: 'RUS/UKR', cat: 'DISASTER', status: 'OFFICIAL',
    headline: 'Kamchatka Deep M6.7 quake, no damage',
    body: 'USGS. No damage reported.', src: 'USGS' },
];
const ALSO = [
  [14, 'Moscow', 'MoD: drones shot down', 'RFE/RL'],
  [15, 'Kyiv', 'Kyiv says it hit a refinery', 'RFE/RL'],
  [16, 'Kamchatka', 'Deep quake, no damage', 'USGS'],
  [17, 'Manchester', 'Brentford beat Utd 4-0', 'Sky'],
  [18, 'London', 'All Blacks beat England 26-8', 'AP'],
  [19, 'Paris', 'Femicide, prices protests', 'F24'],
  [20, 'Tirana', 'Rama protest clashes', 'Newsmax'],
  [21, 'Gavdos', '2 migrants die off Crete', 'AP'],
  [22, 'NYC', "Delayed 100th Macy's parade", 'AP'],
  [23, 'Columbus', 'Ohio State 45, Michigan 0', 'ESPN'],
  [24, 'Piura', 'El Ni\u00f1o floods, 400 saved', 'Euronews'],
  [25, 'Chiapas', 'Zapatista caravan sets off', 'EFE'],
  [26, 'Balhaf', 'Pirates seize, quit UAE ship', 'AFP'],
  [27, 'Japan', 'Signs Gaza recovery pact', 'ToI'],
  [28, 'Bissau', 'ECOWAS urges vote rethink', 'Xinhua'],
  [29, 'Sudan', 'Burhan: neighbours aid RSF', 'AFP'],
  [30, 'Morocco', 'Film prize to Cameroon', 'DNE'],
  [31, 'Gurugram', 'Meta protest hosed', 'Reuters'],
  [32, 'Dhaka', 'Bomb, arson attacks', 'TBS'],
  [33, 'Taiwan', 'Yes to nuclear power', 'Taipei Times'],
  [34, 'Tiangong', 'Shenzhou crew handover', 'Xinhua'],
  [35, 'Tokyo', 'Malinin wins NHK Trophy', 'CBC'],
  [36, 'Kuching', 'GPS: 29 seats unopposed', 'NST'],
  [37, 'Vietnam', 'Floods hit 1,700 homes', 'VnNet'],
  [38, 'Bangkok', 'BoI bans mine chemicals', 'BKK Post'],
  [39, 'Canberra', 'Sanctions over attacks', 'Guardian'],
  [40, 'Chess', 'Title match level at 2-2', 'Guardian'],
];
const DATECHECK = [
  ["Spain's snap general election", 'SUN 29 NOV'],
  ['Gaza MSF clinic strike, two staff killed', 'FRI 27 NOV'],
  ['Kenya cult-leader verdict, 123 deaths', 'FRI 27 NOV'],
  ['Indonesia M7.7 quake', 'FRI 27 NOV'],
  ['COP31 talks collapse', 'SUN 22 NOV'],
];
// map pins: [story no, label, lat, lon] — Tiangong (orbit) placed top-right
const PINS = [
  [1, 'Taipei', 25.0, 121.6], [2, 'Kunar', 35.0, 71.0], [3, 'Moscow', 55.8, 37.6],
  [4, 'Melbourne', -37.8, 145.0], [5, 'New York', 40.7, -74.0], [6, 'Los Angeles', 34.0, -118.2],
  [7, 'Falklands', -51.7, -57.8], [8, 'Tiangong', 999, 999], [9, 'Moe Bye', 19.0, 97.0],
  [10, 'Jerusalem', 31.8, 35.2], [11, 'Algiers', 36.8, 3.1], [12, 'Montevideo', -34.9, -56.2],
  [13, 'Kamchatka', 53.0, 158.0],
];
const REGION_ORDER = ['N. AMERICA', 'LATIN AM.', 'EUROPE', 'RUS/UKR', 'MID. EAST', 'AFRICA', 'S. ASIA', 'E. ASIA', 'SE ASIA', 'OCEANIA', 'GLOBAL'];
const REGION_COLOR = { 'N. AMERICA': NAVY, 'LATIN AM.': GREEN, EUROPE: C('#2C4A7A'), 'RUS/UKR': C('#6B3A5A'), 'MID. EAST': AMBER, AFRICA: C('#8A5A30'), 'S. ASIA': C('#4A7A6B'), 'E. ASIA': RED, 'SE ASIA': C('#2E6B6B'), OCEANIA: C('#3A6B8A'), GLOBAL: INK };
function regionCounts() {
  const counts = {};
  for (const r of REGION_ORDER) counts[r] = 0;
  const all = STORIES.concat(ALSO.map(a => ({ region: regionOfAlso(a[0]) })));
  for (const s of all) counts[s.region] = (counts[s.region] || 0) + 1;
  return counts;
}
function regionOfAlso(n) {
  // region by place for ALSO items 14-40 (honest recompute from the list)
  const m = { 14: 'RUS/UKR', 15: 'RUS/UKR', 16: 'RUS/UKR', 17: 'EUROPE', 18: 'EUROPE', 19: 'EUROPE',
    20: 'EUROPE', 21: 'EUROPE', 22: 'N. AMERICA', 23: 'N. AMERICA', 24: 'LATIN AM.', 25: 'LATIN AM.',
    26: 'MID. EAST', 27: 'E. ASIA', 28: 'AFRICA', 29: 'AFRICA', 30: 'AFRICA', 31: 'S. ASIA',
    32: 'S. ASIA', 33: 'E. ASIA', 34: 'GLOBAL', 35: 'E. ASIA', 36: 'SE ASIA', 37: 'SE ASIA',
    38: 'SE ASIA', 39: 'OCEANIA', 40: 'GLOBAL' };
  return m[n] || 'GLOBAL';
}

// ---------------------------------------------------------------- layout variants
const VARIANTS = {
  '1': { heroSceneH: 148, gridSceneH: 90, mapW: 500, statSc: 2.0, heroHeadSc: 1.5 },
  '2': { heroSceneH: 168, gridSceneH: 100, mapW: 560, statSc: 2.2, heroHeadSc: 1.6 },
  '3': { heroSceneH: 136, gridSceneH: 82, mapW: 450, statSc: 1.8, heroHeadSc: 1.6 },
};
const LAYOUT = process.env.MAKEFUN_LAYOUT || '2';
const V = VARIANTS[LAYOUT] || VARIANTS['1'];

// ---------------------------------------------------------------- draw the page
function drawPage() {
  fillRect(0, 0, W, H, PAPER);
  // --- kicker strip 0-22
  fillRect(0, 0, W, 22, NAVY);
  drawText(SANS, 'THE WORLD IN ONE DAY', 10, 7, 1, WHITE);
  drawText(SANS, '40 DATED STORIES \u00b7 11 REGIONS \u00b7 25 FIELDS \u00b7 ALL FROM SATURDAY 28 NOVEMBER 2026', W - 10, 7, 1, WHITE, { align: 'right' });
  // --- masthead 22-92
  drawTextFit(SERIF, 'SATURDAY 28 NOVEMBER 2026', W / 2, 30, 4.6, 1000, INK);
  hline(8, 88, W - 16, INK); hline(8, 90, W - 16, INK);
  // --- deck 92-112
  drawTextFit(SERIF, 'KMT HOLDS TAIPEI AS DPP DOUBLES \u00b7 AFGHAN SCHOOL BLAST KILLS 10 \u00b7 RUSSIA CLAIMS 1,246 DRONES DOWNED', W / 2, 96, 1.6, 1004, RED, { italic: true });
  hline(8, 112, W - 16, INK);
  // --- stat strip 112-150
  const stats = [
    ['53.7%', "KMT's vote in Taipei"], ['10', 'dead, 110 hurt in Kunar blast'],
    ['1,246', "drones: Russia's claim"], ['12 yrs', 'of Labor end, Victoria'],
    ['18-3', 'sea tribunal ruling'], ['100th', "Macy's parade, NYC"],
  ];
  const colW = (W - 16) / 6;
  for (let i = 0; i < 6; i++) {
    const cx = 8 + colW * i + colW / 2;
    if (i > 0) vline(Math.round(8 + colW * i), 118, 26, C('#C8BFA4'));
    drawTextFit(SERIF, stats[i][0], cx, 116, V.statSc, colW - 8, INK);
    drawText(SANS, stats[i][1], cx, 136, 1, GREY, { align: 'center' });
  }
  hline(8, 150, W - 16, INK);
  // --- region pills 150-172
  const counts = regionCounts();
  const pills = REGION_ORDER.map(r => ({ label: r + ' ' + counts[r], col: REGION_COLOR[r] }));
  let totalW = 0;
  for (const p of pills) totalW += textW(SANS, p.label, 1) + 16 + 6;
  totalW -= 6;
  let px0 = Math.round((W - totalW) / 2);
  for (const p of pills) {
    const w = textW(SANS, p.label, 1) + 16;
    fillRect(px0 + 1, 155, w - 2, 13, p.col);
    fillRect(px0, 156, w, 11, p.col);
    drawText(SANS, p.label, px0 + w / 2, 158, 1, WHITE, { align: 'center' });
    px0 += w + 6;
  }
  hline(8, 172, W - 16, INK);
  // --- timeline 172-192
  fillRect(0, 172, W, 20, NAVY);
  drawText(SANS, 'THE DAY IN UTC', 10, 178, 1, GOLD);
  drawText(SANS, "05:05 Kunar blast \u00b7 08:00 Taiwan polls close \u00b7 09:30 Victoria concession \u00b7 13:30 Macy's parade \u00b7 17:30 LA quake \u00b7 20:00 Libertadores kick-off", 128, 178, 1, WHITE);
  // --- hero row 192-470
  const heroY = 192, heroH = 278;
  const heroW = Math.floor((W - 16 - 12) / 3);
  for (let i = 0; i < 3; i++) {
    const s = STORIES[i];
    const x = 8 + i * (heroW + 6), y = heroY;
    fillRect(x, y, heroW, heroH, CARD);
    rect(x, y, heroW, heroH, INK);
    SCENES[i](x + 1, y + 1, heroW - 2, V.heroSceneH);
    const bw2 = textW(SANS, s.status, 1) + 10;
    statusBadge(x + heroW - bw2 - 5, y + 6, s.status);
    let ty = y + V.heroSceneH + 8;
    drawText(SANS, s.cat + ' \u00b7 ' + s.place, x + 8, ty, 1, RED);
    ty += 11;
    const head = fitWrap(SERIF, s.headline, V.heroHeadSc, heroW - 16, 2, 1.0);
    ty += drawLines(SERIF, head.lines, x + 8, ty, head.sc, INK, 2) + 2;
    const body = fitWrap(SANS, s.body, 1.15, heroW - 16, 2, 0.9);
    ty += drawLines(SANS, body.lines, x + 8, ty, body.sc, INK, 1) + 2;
    drawText(SANS, 'WHY IT MATTERS: ' + s.why, x + 8, ty, 0.9, RED);
    ty += 11;
    drawText(SANS, s.src, x + 8, ty, 0.9, GREY);
  }
  hline(8, 470, W - 16, INK);
  // --- grid 470-800: 2 rows x 5
  const gridY = 470, rowH = 165, cardW = Math.floor((W - 16 - 24) / 5);
  for (let i = 0; i < 10; i++) {
    const s = STORIES[3 + i];
    const r = Math.floor(i / 5), c = i % 5;
    const x = 8 + c * (cardW + 6), y = gridY + r * rowH;
    fillRect(x, y, cardW, rowH, CARD);
    rect(x, y, cardW, rowH, INK);
    SCENES[3 + i](x + 1, y + 1, cardW - 2, V.gridSceneH);
    statusBadge(x + cardW - (textW(SANS, s.status, 1) + 10) - 4, y + 5, s.status);
    let ty = y + V.gridSceneH + 7;
    drawText(SANS, s.cat + ' \u00b7 ' + s.place, x + 6, ty, 0.85, RED);
    ty += 10;
    const head = fitWrap(SERIF, s.headline, 1.0, cardW - 12, 2, 0.75);
    ty += drawLines(SERIF, head.lines, x + 6, ty, head.sc, INK, 1) + 1;
    const body = fitWrap(SANS, s.body, 0.95, cardW - 12, 2, 0.75);
    ty += drawLines(SANS, body.lines, x + 6, ty, body.sc, INK, 1) + 1;
    drawText(SANS, s.src, x + 6, ty, 0.8, GREY);
  }
  hline(8, 800, W - 16, INK);
  // --- bottom band 800-900: map + date check
  const mapX = 8, mapW = V.mapW, dateX = mapX + mapW + 8, dateW = W - 8 - dateX;
  fillRect(mapX, 800, mapW, 100, SKYPALE);
  rect(mapX, 800, mapW, 100, INK);
  drawText(SANS, 'WHERE IT HAPPENED', mapX + 8, 805, 1, NAVY);
  drawMap(mapX + 6, 818, 300, 78);
  drawMapLegend(mapX + 312, 818, mapW - 318, 78);
  // date check panel
  fillRect(dateX, 800, dateW, 100, CARD);
  rect(dateX, 800, dateW, 100, RED);
  hline(dateX, 801, dateW, RED); hline(dateX, 802, dateW, RED);
  drawText(SERIF, 'DATE CHECK', dateX + 8, 805, 1.2, RED);
  drawText(SANS, 'LEFT OUT, WRONG DAY', dateX + 8 + textW(SERIF, 'DATE CHECK', 1.2) + 10, 808, 1, GREY);
  let dy = 822;
  for (const [txt, tag] of DATECHECK) {
    const tagW = textW(SANS, tag, 0.9) + 10;
    fillRect(dateX + dateW - 8 - tagW, dy, tagW, 11, RED);
    drawText(SANS, tag, dateX + dateW - 8 - tagW / 2, dy + 2, 0.9, WHITE, { align: 'center' });
    drawText(SANS, txt, dateX + 8, dy + 2, 0.9, INK);
    dy += 12;
  }
  drawText(SANS, "None of these is Saturday's news \u2014 that is the point.", dateX + 8, 886, 0.9, RED);
  hline(8, 900, W - 16, INK);
  // --- ALSO list 900-990
  drawText(SERIF, 'ALSO ON SATURDAY 28 NOVEMBER \u2014 27 MORE DATED STORIES', W / 2, 904, 1.2, INK, { align: 'center' });
  hline(8, 918, W - 16, RED);
  const alsoColW = (W - 16) / 3;
  for (let col = 0; col < 3; col++) {
    for (let r = 0; r < 9; r++) {
      const a = ALSO[col * 9 + r];
      const ax = 10 + col * alsoColW, ay = 924 + r * 8;
      drawText(SANS, a[0] + '.', ax, ay, 1, RED);
      drawText(SANS, a[1] + ' \u2014 ' + a[2] + ' (' + a[3] + ')', ax + textW(SANS, a[0] + '.', 1) + 4, ay, 1, INK);
    }
  }
  hline(8, 990, W - 16, INK);
  // --- footer 990-1024
  let fx = 10;
  drawText(SANS, 'HOW SURE:', fx, 997, 1, INK);
  fx += textW(SANS, 'HOW SURE:', 1) + 6;
  const legend = [['OFFICIAL', NAVY, "authority's own word"], ['CONFIRMED', GREEN, '2+ outlets'], ['REPORTED', AMBER, 'one outlet/witnesses'], ['CLAIM', RED, "one side's account"]];
  for (const [t, col, desc] of legend) {
    const w = textW(SANS, t, 0.9) + 10;
    fillRect(fx, 995, w, 11, col);
    drawText(SANS, t, fx + w / 2, 997, 0.9, WHITE, { align: 'center' });
    fx += w + 3;
    drawText(SANS, desc, fx, 997, 0.9, GREY);
    fx += textW(SANS, desc, 0.9) + 10;
  }
  drawText(SANS, 'Sources (28 Nov reports): AP, AFP, Reuters, USGS, Al Jazeera, ABC (Aus.), Times of Israel, Interfax, Euronews, Infobae, F1. Original vector art & map. No speculation shown as fact. All times UTC.', 10, 1011, 0.8, GREY);
}

// ---------------------------------------------------------------- world map
function project(lon, lat, mx, my, mw, mh) {
  return [mx + (lon + 170) / 360 * mw, my + (75 - lat) / 130 * mh];
}
function drawContinent(pts, mx, my, mw, mh) {
  polyFill(pts.map(p => project(p[0], p[1], mx, my, mw, mh)), SAGE);
}
function drawMap(mx, my, mw, mh) {
  fillRect(mx, my, mw, mh, SKYPALE);
  const NA = [[-168, 66], [-140, 70], [-125, 72], [-110, 73], [-95, 80], [-85, 70], [-75, 62], [-65, 60], [-55, 52], [-60, 46], [-70, 42], [-75, 35], [-80, 26], [-85, 20], [-90, 15], [-95, 18], [-100, 20], [-105, 22], [-110, 25], [-115, 30], [-125, 40], [-125, 49], [-140, 60], [-155, 58], [-165, 60], [-168, 66]];
  const GL = [[-58, 64], [-45, 60], [-30, 68], [-22, 70], [-30, 76], [-55, 76], [-58, 70]];
  const SA = [[-78, 8], [-72, 12], [-62, 10], [-52, 5], [-50, 0], [-44, -3], [-35, -8], [-40, -20], [-48, -28], [-58, -38], [-65, -45], [-68, -52], [-70, -55], [-73, -45], [-73, -35], [-72, -20], [-78, -8]];
  const AF = [[-17, 15], [-10, 30], [0, 35], [10, 37], [20, 32], [30, 31], [35, 28], [43, 12], [51, 11], [48, 2], [40, -5], [40, -15], [35, -25], [28, -33], [20, -35], [15, -27], [12, -18], [13, -10], [9, 4], [-8, 4], [-17, 15]];
  const EU = [[-10, 36], [-9, 43], [-2, 48], [-5, 50], [0, 51], [5, 53], [8, 57], [10, 59], [18, 56], [21, 55], [24, 58], [28, 60], [30, 62], [25, 65], [20, 70], [15, 68], [12, 65], [8, 62], [5, 60], [5, 58], [0, 55], [-5, 50], [-10, 44], [-10, 36]];
  const AS = [[30, 62], [40, 68], [60, 70], [80, 73], [100, 76], [120, 73], [140, 72], [160, 70], [178, 66], [170, 60], [162, 56], [158, 52], [156, 50], [142, 45], [140, 40], [135, 35], [130, 33], [127, 35], [122, 38], [120, 32], [122, 28], [115, 23], [108, 18], [105, 10], [100, 8], [98, 12], [95, 16], [92, 21], [88, 22], [85, 19], [80, 13], [77, 8], [75, 20], [72, 20], [68, 23], [62, 25], [57, 26], [54, 27], [52, 29], [50, 30], [48, 30], [44, 29], [40, 31], [36, 36], [32, 36], [30, 36], [28, 40], [26, 42], [23, 40], [28, 45], [30, 48], [28, 52], [30, 55], [30, 62]];
  const AU = [[113, -22], [114, -30], [115, -35], [124, -33], [129, -32], [132, -32], [135, -35], [138, -35], [140, -38], [145, -38], [150, -37], [153, -32], [153, -27], [150, -22], [146, -19], [142, -15], [142, -11], [136, -12], [132, -12], [126, -14], [122, -17], [118, -20], [113, -22]];
  const JP = [[130, 31], [133, 34], [137, 35], [140, 37], [141, 40], [143, 42], [141, 44], [139, 42], [136, 36], [132, 33], [130, 31]];
  const ID = [[95, 5], [100, 0], [105, -5], [110, -7], [115, -8], [120, -9], [125, -9], [130, -3], [135, -2], [140, -4], [138, -7], [130, -8], [120, -10], [110, -8], [100, -2], [95, 5]];
  const NG = [[131, -1], [136, -2], [141, -3], [146, -6], [150, -9], [147, -9], [141, -8], [136, -4], [131, -1]];
  for (const c of [NA, GL, SA, AF, EU, AS, AU, JP, ID, NG]) drawContinent(c, mx, my, mw, mh);
  // pins
  for (const [n, label, lat, lon] of PINS) {
    let px0, py0;
    if (n === 8) { px0 = mx + mw - 14; py0 = my + 8; star5(px0, py0, 6, RED); }
    else {
      [px0, py0] = project(lon, lat, mx, my, mw, mh);
      py0 = Math.min(py0, my + mh - 8);
    }
    if (n !== 8) {
      fillCircle(Math.round(px0), Math.round(py0), 7, RED);
      ring(Math.round(px0), Math.round(py0), 7, WHITE);
      drawText(SANS, String(n), Math.round(px0), Math.round(py0) - 3, 0.9, WHITE, { align: 'center' });
    } else {
      drawText(SANS, '8', Math.round(px0), Math.round(py0) - 3, 0.9, WHITE, { align: 'center' });
    }
  }
}
function drawMapLegend(lx, ly, lw, lh) {
  drawText(SANS, 'pins = picture numbers', lx, ly, 0.9, GREY);
  const colW = Math.floor(lw / 2);
  for (let i = 0; i < PINS.length; i++) {
    const col = Math.floor(i / 7), row = i % 7;
    const x = lx + col * colW, y = ly + 11 + row * 9;
    drawText(SANS, PINS[i][0] + ' ' + PINS[i][1], x, y, 0.9, INK);
  }
}

// ---------------------------------------------------------------- PNG encoder (own, stdlib zlib for deflate)
function crc32(buf) {
  let table = crc32.t;
  if (!table) {
    table = crc32.t = new Int32Array(256);
    for (let n = 0; n < 256; n++) {
      let c = n;
      for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
      table[n] = c;
    }
  }
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = table[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function chunk(type, data) {
  const out = Buffer.alloc(12 + data.length);
  out.writeUInt32BE(data.length, 0);
  out.write(type, 4, 4, 'ascii');
  data.copy(out, 8);
  out.writeUInt32BE(crc32(out.subarray(4, 8 + data.length)), 8 + data.length);
  return out;
}
function paeth(a, b, c) {
  const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
function encodePNG(w, h, rgb) {
  const raw = Buffer.alloc(h * (1 + w * 3));
  const prev = Buffer.alloc(w * 3);
  for (let y = 0; y < h; y++) {
    const row = rgb.subarray(y * w * 3, (y + 1) * w * 3);
    let bestF = 0, bestScore = Infinity, bestRow = null;
    for (let f = 0; f < 5; f++) {
      const out = Buffer.alloc(w * 3);
      let score = 0;
      for (let i = 0; i < w * 3; i++) {
        const a = i >= 3 ? row[i - 3] : 0, b = prev[i], c = i >= 3 ? prev[i - 3] : 0;
        let v;
        if (f === 0) v = row[i];
        else if (f === 1) v = row[i] - a;
        else if (f === 2) v = row[i] - b;
        else if (f === 3) v = row[i] - ((a + b) >> 1);
        else v = row[i] - paeth(a, b, c);
        out[i] = v & 0xff;
        const s = v & 0xff;
        score += s < 128 ? s : 256 - s;
      }
      if (score < bestScore) { bestScore = score; bestF = f; bestRow = out; }
    }
    raw[y * (1 + w * 3)] = bestF;
    bestRow.copy(raw, y * (1 + w * 3) + 1);
    prev.set(row);
  }
  const idat = deflateSync(raw, { level: 9 });
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(w, 0); ihdr.writeUInt32BE(h, 4);
  ihdr[8] = 8; ihdr[9] = 2; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  return Buffer.concat([
    Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]),
    chunk('IHDR', ihdr), chunk('IDAT', idat), chunk('IEND', Buffer.alloc(0)),
  ]);
}

// ---------------------------------------------------------------- output resolution (spec chain)
function resolveOutFile() {
  const cands = [process.env.MAKEFUN_OUTPUT_DIR, process.env.OUTPUT_PATH, process.argv[2], '/output/entry.txt'];
  for (const c of cands) {
    if (!c) continue;
    if (c.endsWith('.png')) return c;
    if (c.endsWith('.txt')) return join(dirname(c), 'entry.png');
    return join(c, 'entry.png');
  }
  return '/output/entry.png';
}

drawPage();
const png = encodePNG(W, H, buf);
const outFile = resolveOutFile();
mkdirSync(dirname(outFile), { recursive: true });
writeFileSync(outFile, png);
const sha = createHash('sha256').update(png).digest('hex');
console.log('entry.png ' + png.length + ' bytes sha256 ' + sha + ' -> ' + outFile);
