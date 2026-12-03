#!/usr/bin/env node
/**
 * make_tabletop_figs.mjs — figures for docs/tabletop-bayes/*.md.
 *
 * The plots are plain SVG (no browser, no Python).  Every number in a figure
 * is computed here from the same distributions the prose describes: d20
 * thresholds, 2d6 sums, botched dice pools, order statistics, hypergeometric
 * draws, simulated duels, Beta posteriors, tower hazards, and push-your-luck
 * stopping rules.
 *
 * Run:  node docs/figures/make_tabletop_figs.mjs
 * Writes tt-*.svg next to this script.
 */

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));

/* ------------------------------------------------------------------ */
/* Catppuccin Latte palette (matches the Lean/Vizagrams figures)       */
/* ------------------------------------------------------------------ */
const C = {
  bg: "#eff1f5",
  panel: "#ffffff",
  text: "#4c4f69",
  sub: "#6c6f85",
  faint: "#9ca0b0",
  grid: "#dce0e8",
  axis: "#bcc0cc",
  blue: "#1e66f5",
  green: "#40a02b",
  peach: "#fe640b",
  red: "#d20f39",
  mauve: "#8839ef",
  teal: "#179299",
  yellow: "#df8e1d",
  pink: "#ea76cb",
};

const FONT =
  "ui-sans-serif, system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif";

/* ------------------------------------------------------------------ */
/* Small SVG helpers                                                   */
/* ------------------------------------------------------------------ */
const esc = (s) =>
  String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

const n2 = (v) => (Math.abs(v) < 1e-9 ? 0 : v).toFixed(2);

function text(x, y, s, o = {}) {
  const {
    size = 11,
    fill = C.text,
    anchor = "middle",
    weight = 400,
    rot = 0,
    leading = 1.25,
  } = o;
  const t = rot ? ` transform="rotate(${rot} ${n2(x)} ${n2(y)})"` : "";
  const lines = String(s).split("\n");
  const body =
    lines.length === 1
      ? esc(lines[0])
      : lines
          .map(
            (ln, i) =>
              `<tspan x="${n2(x)}" dy="${i === 0 ? 0 : size * leading}">${esc(ln)}</tspan>`
          )
          .join("");
  return (
    `<text x="${n2(x)}" y="${n2(y)}" font-family="${FONT}" font-size="${size}" ` +
    `fill="${fill}" text-anchor="${anchor}" font-weight="${weight}"${t}>${body}</text>`
  );
}

function line(x1, y1, x2, y2, stroke, width = 1.5, dash = null, opacity = 1) {
  return (
    `<line x1="${n2(x1)}" y1="${n2(y1)}" x2="${n2(x2)}" y2="${n2(y2)}" ` +
    `stroke="${stroke}" stroke-width="${width}" stroke-linecap="round" ` +
    `${dash ? `stroke-dasharray="${dash}" ` : ""}opacity="${opacity}"/>`
  );
}

function rect(x, y, w, h, fill, o = {}) {
  const { rx = 0, opacity = 1, stroke = null, sw = 0 } = o;
  if (!(w > 0) || !(h > 0)) return "";
  return (
    `<rect x="${n2(x)}" y="${n2(y)}" width="${n2(w)}" height="${n2(h)}" ` +
    `fill="${fill}" rx="${rx}" opacity="${opacity}"` +
    `${stroke ? ` stroke="${stroke}" stroke-width="${sw}"` : ""}/>`
  );
}

function circle(x, y, r, fill, o = {}) {
  const { stroke = null, sw = 0, opacity = 1 } = o;
  return (
    `<circle cx="${n2(x)}" cy="${n2(y)}" r="${r}" fill="${fill}" opacity="${opacity}"` +
    `${stroke ? ` stroke="${stroke}" stroke-width="${sw}"` : ""}/>`
  );
}

function polyline(pts, stroke, width = 2, dash = null, opacity = 1) {
  const d = pts
    .map(([x, y], i) => `${i ? "L" : "M"}${n2(x)},${n2(y)}`)
    .join(" ");
  return (
    `<path d="${d}" fill="none" stroke="${stroke}" stroke-width="${width}" ` +
    `stroke-linejoin="round" stroke-linecap="round" ` +
    `${dash ? `stroke-dasharray="${dash}" ` : ""}opacity="${opacity}"/>`
  );
}

function area(pts, base, fill, opacity = 0.18) {
  if (!pts.length) return "";
  const d =
    `M${n2(pts[0][0])},${n2(base)} ` +
    pts.map(([x, y]) => `L${n2(x)},${n2(y)}`).join(" ") +
    ` L${n2(pts[pts.length - 1][0])},${n2(base)} Z`;
  return `<path d="${d}" fill="${fill}" opacity="${opacity}"/>`;
}

function legend(items, x, y, o = {}) {
  const { gap = 19, size = 11.5, sw = 16 } = o;
  return items
    .map((it, i) => {
      const yy = y + i * gap;
      return (
        rect(x, yy - 8, sw, 3, it.color, { rx: 1.5 }) +
        text(x + sw + 7, yy - 2, it.label, {
          anchor: "start",
          fill: C.sub,
          size,
        })
      );
    })
    .join("");
}

function svgDoc(w, h, title, body) {
  return (
    `<?xml version="1.0" encoding="UTF-8"?>\n` +
    `<svg xmlns="http://www.w3.org/2000/svg" width="${w}" height="${h}" ` +
    `viewBox="0 0 ${w} ${h}">\n<title>${esc(title)}</title>\n` +
    `<rect width="${w}" height="${h}" fill="${C.bg}"/>\n${body}\n</svg>\n`
  );
}

/* ------------------------------------------------------------------ */
/* A tiny chart frame: scales, grid, axes, labels                      */
/* ------------------------------------------------------------------ */
function plot(o) {
  const {
    W = 760,
    H = 400,
    ox = 0,
    oy = 0,
    xd,
    yd,
    xticks,
    yticks,
    xlabel = "",
    ylabel = "",
    title = "",
    xfmt = (v) => String(v),
    yfmt = (v) => String(v),
    xgrid = false,
    ygrid = true,
  } = o;

  const pad = { l: 66, r: 26, t: 52, b: 62 };
  const L = pad.l;
  const R = W - pad.r;
  const T = pad.t;
  const B = H - pad.b;

  const sx = (v) => L + ((v - xd[0]) / (xd[1] - xd[0])) * (R - L);
  const sy = (v) => B - ((v - yd[0]) / (yd[1] - yd[0])) * (B - T);

  const parts = [];
  parts.push(`<g transform="translate(${ox},${oy})">`);
  parts.push(rect(0, 0, W, H, C.panel, { rx: 12 }));

  for (const t of yticks) {
    const yy = sy(t);
    if (ygrid) parts.push(line(L, yy, R, yy, C.grid, 1));
    parts.push(
      text(L - 10, yy + 4, yfmt(t), {
        anchor: "end",
        fill: C.sub,
        size: 10.5,
      })
    );
  }
  for (const t of xticks) {
    const xx = sx(t);
    if (xgrid) parts.push(line(xx, T, xx, B, C.grid, 0.8));
    parts.push(
      text(xx, B + 19, xfmt(t), {
        anchor: "middle",
        fill: C.sub,
        size: 10.5,
      })
    );
  }

  parts.push(line(L, T, L, B, C.axis, 1.4));
  parts.push(line(L, B, R, B, C.axis, 1.4));

  if (xlabel) parts.push(text((L + R) / 2, H - 18, xlabel, { size: 12 }));
  if (ylabel)
    parts.push(
      text(20, (T + B) / 2, ylabel, { size: 12, rot: -90 })
    );
  if (title)
    parts.push(
      text((L + R) / 2, 24, title, { size: 14, weight: 600 })
    );

  const api = {
    W,
    H,
    L,
    R,
    T,
    B,
    sx,
    sy,
    add: (s) => parts.push(s),
    end: () => {
      parts.push("</g>");
      return parts.join("\n");
    },
  };
  return api;
}

/* ------------------------------------------------------------------ */
/* Distributions used by the figures                                   */
/* ------------------------------------------------------------------ */
function mulberry32(a) {
  return function () {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function comb(n, k) {
  if (k < 0 || k > n) return 0;
  k = Math.min(k, n - k);
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}

function binomialPmf(n, p) {
  const out = [];
  for (let k = 0; k <= n; k++) out.push(comb(n, k) * p ** k * (1 - p) ** (n - k));
  return out;
}

function hypergeometricPmf(N, K, n) {
  const out = [];
  for (let k = 0; k <= Math.min(n, K); k++)
    out.push((comb(K, k) * comb(N - K, n - k)) / comb(N, n));
  return out;
}

function convolvePool(n, die) {
  let cur = new Map([[0, 1]]);
  for (let i = 0; i < n; i++) {
    const nxt = new Map();
    for (const [k, v] of cur)
      for (const [d, w] of die) nxt.set(k + d, (nxt.get(k + d) || 0) + v * w);
    cur = nxt;
  }
  return cur;
}

function logGamma(z) {
  const g = [
    676.5203681218851, -1259.1392167224028, 771.32342877765313,
    -176.61502916214059, 12.507343278686905, -0.13857109526572012,
    9.9843695780195716e-6, 1.5056327351493116e-7,
  ];
  if (z < 0.5) return Math.log(Math.PI / Math.sin(Math.PI * z)) - logGamma(1 - z);
  z -= 1;
  let x = 0.99999999999980993;
  for (let i = 0; i < g.length; i++) x += g[i] / (z + i + 1);
  const t = z + g.length - 0.5;
  return 0.5 * Math.log(2 * Math.PI) + (z + 0.5) * Math.log(t) - t + Math.log(x);
}

function betaPdf(x, a, b) {
  if (x <= 0 || x >= 1) return 0;
  return Math.exp(
    logGamma(a + b) -
      logGamma(a) -
      logGamma(b) +
      (a - 1) * Math.log(x) +
      (b - 1) * Math.log(1 - x)
  );
}

function betaQuantiles(a, b, ps) {
  const M = 4000;
  const xs = [];
  const cdf = [0];
  for (let i = 0; i <= M; i++) xs.push(i / M);
  let acc = 0;
  for (let i = 1; i <= M; i++) {
    acc += 0.5 * (betaPdf(xs[i - 1], a, b) + betaPdf(xs[i], a, b)) / M;
    cdf.push(acc);
  }
  const total = acc;
  return ps.map((p) => {
    const target = p * total;
    let j = 1;
    while (j < cdf.length && cdf[j] < target) j++;
    return xs[Math.min(j, M)];
  });
}

/* ------------------------------------------------------------------ */
/* Figure 1 — d20 threshold                                            */
/* ------------------------------------------------------------------ */
function figD20() {
  const W = 760,
    H = 400;
  const p = plot({
    W,
    H,
    xd: [1, 30],
    yd: [0, 1],
    xticks: [1, 5, 10, 15, 20, 25, 30],
    yticks: [0, 0.25, 0.5, 0.75, 1],
    yfmt: (v) => v.toFixed(2),
    xlabel: "target number (the total the roll must reach)",
    ylabel: "P(hit)",
    title: "d20 + modifier: a flat chance, clipped at both ends",
  });

  const mods = [
    [0, C.faint, "+0"],
    [3, C.blue, "+3"],
    [5, C.green, "+5"],
    [8, C.peach, "+8"],
  ];
  for (const [m, col] of mods) {
    const pts = [];
    for (let T = 1; T <= 30.001; T += 0.1) {
      const v = Math.min(1, Math.max(0, (21 - (T - m)) / 20));
      pts.push([p.sx(T), p.sy(v)]);
    }
    p.add(polyline(pts, col, 2.4));
  }

  p.add(
    legend(
      mods.map(([m, col]) => ({ color: col, label: `modifier ${m >= 0 ? "+" : ""}${m}` })),
      470,
      92
    )
  );
  p.add(
    text(
      p.sx(17),
      p.sy(0.12),
      "one extra point of modifier moves the curve one target to the right",
      { fill: C.sub, size: 11 }
    )
  );

  return svgDoc(W, H, "d20 threshold", p.end());
}

/* ------------------------------------------------------------------ */
/* Figure 2 — 2d6 bands                                                */
/* ------------------------------------------------------------------ */
function fig2d6() {
  const W = 760,
    H = 400;
  const p = plot({
    W,
    H,
    xd: [1.5, 12.5],
    yd: [0, 0.2],
    xticks: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    yticks: [0, 0.05, 0.1, 0.15, 0.2],
    yfmt: (v) => v.toFixed(2),
    xlabel: "2d6 total",
    ylabel: "probability",
    title: "2d6 + stat read through success bands",
  });

  const colorOf = (s) => (s <= 6 ? C.red : s <= 9 ? C.yellow : C.green);
  for (let s = 2; s <= 12; s++) {
    const h = (6 - Math.abs(s - 7)) / 36;
    p.add(
      rect(p.sx(s - 0.36), p.sy(h), p.sx(s + 0.36) - p.sx(s - 0.36), p.sy(0) - p.sy(h), colorOf(s), {
        rx: 3,
      })
    );
  }

  const bands = [
    { a: 1.5, b: 6.5, label: "miss\n15/36", col: C.red },
    { a: 6.5, b: 9.5, label: "mixed\n15/36", col: C.yellow },
    { a: 9.5, b: 12.5, label: "strong\n6/36", col: C.green },
  ];
  for (const b of bands) {
    p.add(
      text(
        (p.sx(b.a) + p.sx(b.b)) / 2,
        p.sy(0.188),
        b.label.split("\n")[0],
        { fill: b.col, size: 11.5, weight: 600 }
      )
    );
    p.add(
      text((p.sx(b.a) + p.sx(b.b)) / 2, p.sy(0.172), b.label.split("\n")[1], {
        fill: C.sub,
        size: 10.5,
      })
    );
  }

  p.add(
    text(
      p.sx(7),
      p.sy(0.118),
      "the middle is common; the tails are rare",
      { fill: C.sub, size: 11 }
    )
  );

  return svgDoc(W, H, "2d6 bands", p.end());
}

/* ------------------------------------------------------------------ */
/* Figure 3 — botched dice pool versus binomial                        */
/* ------------------------------------------------------------------ */
function figPool() {
  const W = 760,
    H = 400;
  const n = 5;
  const die = new Map([
    [-1, 0.1],
    [0, 0.4],
    [1, 0.4],
    [2, 0.1],
  ]);
  const pool = convolvePool(n, die);
  const bin = binomialPmf(n, 0.4);

  const keys = [...pool.keys()].sort((a, b) => a - b);
  const maxP = Math.max(...keys.map((k) => pool.get(k)), ...bin);

  const p = plot({
    W,
    H,
    xd: [-5.5, 10.5],
    yd: [0, maxP * 1.2],
    xticks: [-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    yticks: [0, 0.05, 0.1, 0.15, 0.2],
    yfmt: (v) => v.toFixed(2),
    xlabel: "net successes (a botch cancels one)",
    ylabel: "probability",
    title: "A d10 pool with botches and double successes is not binomial",
  });

  const bw = 0.34;
  for (let k = -5; k <= 10; k++) {
    const ph = pool.get(k) || 0;
    const bh = k >= 0 && k <= n ? bin[k] : 0;
    p.add(
      rect(p.sx(k - bw), p.sy(ph), p.sx(k - bw / 2) - p.sx(k - bw), p.sy(0) - p.sy(ph), C.peach, {
        rx: 2,
      })
    );
    p.add(
      rect(p.sx(k + 0.02), p.sy(bh), p.sx(k + bw / 2) - p.sx(k + 0.02), p.sy(0) - p.sy(bh), C.blue, {
        rx: 2,
      })
    );
  }

  p.add(
    legend(
      [
        { color: C.peach, label: "exact pool: 1 botches, 10 counts double" },
        { color: C.blue, label: "binomial(5, 0.4) approximation" },
      ],
      96,
      120
    )
  );

  p.add(
    text(p.sx(-3.7), p.sy(maxP * 0.62), "botch mass\nbelow zero", {
      fill: C.red,
      size: 11,
    })
  );
  p.add(
    text(p.sx(8.2), p.sy(maxP * 0.34), "double\nsuccesses", {
      fill: C.green,
      size: 11,
    })
  );

  return svgDoc(W, H, "botched dice pool", p.end());
}

/* ------------------------------------------------------------------ */
/* Figure 4 — highest of a pool                                        */
/* ------------------------------------------------------------------ */
function figHighest() {
  const W = 760,
    H = 380;
  const left = plot({
    W: 372,
    H,
    ox: 0,
    xd: [1, 10],
    yd: [1, 6],
    xticks: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    yticks: [1, 2, 3, 4, 5, 6],
    xlabel: "pool size (d6s)",
    ylabel: "expected highest face",
    title: "more dice raise the maximum",
  });
  const right = plot({
    W: 372,
    H,
    ox: 388,
    xd: [1, 10],
    yd: [0, 1],
    xticks: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    yticks: [0, 0.25, 0.5, 0.75, 1],
    yfmt: (v) => v.toFixed(2),
    xlabel: "pool size (d6s)",
    ylabel: "probability",
    title: "chance of a high face",
  });

  const eMax = [],
    p5 = [],
    p6 = [];
  for (let n = 1; n <= 10; n++) {
    let e = 0;
    for (let k = 1; k <= 6; k++) e += 1 - ((k - 1) / 6) ** n;
    eMax.push([left.sx(n), left.sy(e)]);
    p5.push([right.sx(n), right.sy(1 - (4 / 6) ** n)]);
    p6.push([right.sx(n), right.sy(1 - (5 / 6) ** n)]);
  }

  left.add(polyline(eMax, C.mauve, 2.4));
  for (const [x, y] of eMax) left.add(circle(x, y, 3.2, C.mauve));

  right.add(polyline(p5, C.teal, 2.4));
  right.add(polyline(p6, C.peach, 2.4));
  for (const [x, y] of p5) right.add(circle(x, y, 3.2, C.teal));
  for (const [x, y] of p6) right.add(circle(x, y, 3.2, C.peach));

  right.add(
    text(right.sx(9.7), right.sy(1 - (4 / 6) ** 9.7) - 8, "≥ 5", {
      anchor: "end",
      fill: C.teal,
      size: 11,
      weight: 600,
    })
  );
  right.add(
    text(right.sx(9.7), right.sy(1 - (5 / 6) ** 9.7) + 15, "= 6", {
      anchor: "end",
      fill: C.peach,
      size: 11,
      weight: 600,
    })
  );

  left.add(
    text(left.sx(5.5), left.sy(4.35), "diminishing returns", {
      fill: C.sub,
      size: 11,
    })
  );

  return svgDoc(W, H, "highest of a pool", left.end() + "\n" + right.end());
}

/* ------------------------------------------------------------------ */
/* Figure 5 — cards with and without replacement                       */
/* ------------------------------------------------------------------ */
function figCards() {
  const W = 760,
    H = 400;
  const N = 40,
    K = 10,
    n = 10;
  const hyper = hypergeometricPmf(N, K, n);
  const bin = binomialPmf(n, K / N);
  const maxP = Math.max(...hyper, ...bin);

  const p = plot({
    W,
    H,
    xd: [-0.5, 10.5],
    yd: [0, maxP * 1.2],
    xticks: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    yticks: [0, 0.05, 0.1, 0.15, 0.2, 0.25],
    yfmt: (v) => v.toFixed(2),
    xlabel: "successes in 10 draws",
    ylabel: "probability",
    title: "10 draws from 40 cards with 10 successes: the deck has memory",
  });

  const bw = 0.34;
  for (let k = 0; k <= 10; k++) {
    const hh = hyper[k] || 0;
    const bh = bin[k] || 0;
    p.add(
      rect(p.sx(k - bw), p.sy(hh), p.sx(k - bw / 2) - p.sx(k - bw), p.sy(0) - p.sy(hh), C.green, {
        rx: 2,
      })
    );
    p.add(
      rect(p.sx(k + 0.02), p.sy(bh), p.sx(k + bw / 2) - p.sx(k + 0.02), p.sy(0) - p.sy(bh), C.blue, {
        rx: 2,
      })
    );
  }

  p.add(
    legend(
      [
        { color: C.green, label: "without replacement (hypergeometric)" },
        { color: C.blue, label: "with replacement (binomial, p = 0.25)" },
      ],
      382,
      94
    )
  );

  p.add(
    text(
      p.sx(4.9),
      p.sy(maxP * 0.78),
      "removing cards makes the count less variable",
      { fill: C.sub, size: 11 }
    )
  );

  return svgDoc(W, H, "cards without replacement", p.end());
}

/* ------------------------------------------------------------------ */
/* Figure 6 — simulated duel                                           */
/* ------------------------------------------------------------------ */
function simulateDuel() {
  const rng = mulberry32(20261203);
  const d = (n) => 1 + Math.floor(rng() * n);
  const rounds = [];
  const normalDmg = [];
  const critDmg = [];

  for (let i = 0; i < 30000; i++) {
    let hp = 30;
    let t = 0;
    while (hp > 0 && t < 60) {
      t++;
      const roll = d(20);
      const total = roll + 5;
      if (total >= 15) {
        const crit = roll === 20;
        const dmg = 3 + d(6) + d(6) + (crit ? d(6) + d(6) : 0);
        hp -= dmg;
        (crit ? critDmg : normalDmg).push(dmg);
      }
    }
    rounds.push(t);
  }
  return { rounds, normalDmg, critDmg };
}

function figDuel() {
  const W = 760,
    H = 400;
  const { rounds, normalDmg, critDmg } = simulateDuel();

  const rMax = 16;
  const rCounts = Array(rMax + 1).fill(0);
  for (const t of rounds) rCounts[Math.min(t, rMax)]++;
  const rPmf = rCounts.map((c) => c / rounds.length);
  const meanRounds = rounds.reduce((a, b) => a + b, 0) / rounds.length;

  const left = plot({
    W: 372,
    H,
    ox: 0,
    xd: [0.5, 15.5],
    yd: [0, Math.max(...rPmf) * 1.25],
    xticks: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    yticks: [0, 0.05, 0.1, 0.15, 0.2],
    yfmt: (v) => v.toFixed(2),
    xlabel: "rounds until HP reaches 0",
    ylabel: "probability",
    title: "rounds to defeat (HP 30)",
  });

  for (let t = 1; t <= rMax; t++) {
    const h = rPmf[t];
    left.add(
      rect(left.sx(t - 0.4), left.sy(h), left.sx(t + 0.4) - left.sx(t - 0.4), left.sy(0) - left.sy(h), C.blue, {
        rx: 2,
      })
    );
  }
  left.add(
    line(
      left.sx(meanRounds),
      left.sy(0),
      left.sx(meanRounds),
      left.sy(Math.max(...rPmf) * 1.04),
      C.red,
      1.6,
      "5 4"
    )
  );
  left.add(
    text(
      left.sx(meanRounds) + 8,
      left.sy(Math.max(...rPmf) * 1.06),
      `mean ${meanRounds.toFixed(2)}`,
      {
        anchor: "start",
        fill: C.red,
        size: 10.5,
      }
    )
  );

  const dMax = 32;
  const nCounts = Array(dMax + 1).fill(0);
  const cCounts = Array(dMax + 1).fill(0);
  for (const v of normalDmg) nCounts[v]++;
  for (const v of critDmg) cCounts[v]++;
  const totalHits = normalDmg.length + critDmg.length;
  const nP = nCounts.map((c) => c / totalHits);
  const cP = cCounts.map((c) => c / totalHits);
  const dPeak = Math.max(...nP.map((v, i) => v + cP[i]));

  const right = plot({
    W: 372,
    H,
    ox: 388,
    xd: [3.5, 32.5],
    yd: [0, dPeak * 1.25],
    xticks: [4, 8, 12, 16, 20, 24, 28, 32],
    yticks: [0, 0.05, 0.1, 0.15],
    yfmt: (v) => v.toFixed(2),
    xlabel: "damage on a hit",
    ylabel: "probability per hit",
    title: "damage per hit (2d6 + 3; crit adds 2d6)",
  });

  for (let v = 4; v <= dMax; v++) {
    const hn = nP[v];
    const hc = cP[v];
    const x0 = right.sx(v - 0.42);
    const x1 = right.sx(v + 0.42);
    if (hn > 0)
      right.add(rect(x0, right.sy(hn), x1 - x0, right.sy(0) - right.sy(hn), C.blue, { rx: 1.5 }));
    if (hc > 0)
      right.add(
        rect(x0, right.sy(hn + hc), x1 - x0, right.sy(hn) - right.sy(hn + hc), C.peach, { rx: 1.5 })
      );
  }

  right.add(
    legend(
      [
        { color: C.blue, label: "normal hit" },
        { color: C.peach, label: "critical hit" },
      ],
      90,
      82
    )
  );

  return svgDoc(W, H, "simulated duel", left.end() + "\n" + right.end());
}

/* ------------------------------------------------------------------ */
/* Figure 7 — prior, likelihood, posterior for the hit chance          */
/* ------------------------------------------------------------------ */
function figPosterior() {
  const W = 760,
    H = 400;
  const n = 100,
    hits = 62;
  const a0 = 2,
    b0 = 2;
  const a1 = a0 + hits,
    b1 = b0 + n - hits;

  const p = plot({
    W,
    H,
    xd: [0, 1],
    yd: [0, 1.08],
    xticks: [0, 0.2, 0.4, 0.6, 0.8, 1],
    yticks: [0, 0.25, 0.5, 0.75, 1],
    xfmt: (v) => v.toFixed(1),
    yfmt: (v) => v.toFixed(1),
    xlabel: "p (probability that an attack hits)",
    ylabel: "density (each curve scaled to its peak)",
    title: "Bayes in one picture: prior, likelihood, posterior",
  });

  const N = 500;
  const prior = [],
    post = [],
    lik = [];
  let priorMax = 0,
    postMax = 0,
    likMax = 0;
  for (let i = 0; i <= N; i++) {
    const x = i / N;
    const lp = betaPdf(x, a0, b0);
    const lq = betaPdf(x, a1, b1);
    const ll = x > 0 && x < 1 ? x ** hits * (1 - x) ** (n - hits) : 0;
    priorMax = Math.max(priorMax, lp);
    postMax = Math.max(postMax, lq);
    likMax = Math.max(likMax, ll);
    prior.push([x, lp]);
    post.push([x, lq]);
    lik.push([x, ll]);
  }

  const curve = (arr, max, col, w, dash) =>
    p.add(polyline(arr.map(([x, y]) => [p.sx(x), p.sy(y / max)]), col, w, dash));

  curve(lik, likMax, C.blue, 1.8, "6 5");
  curve(prior, priorMax, C.faint, 2.2, null);
  curve(post, postMax, C.green, 2.6, null);

  p.add(line(p.sx(hits / n), p.sy(0), p.sx(hits / n), p.sy(1), C.peach, 1.4, "3 4"));
  p.add(
    text(p.sx(hits / n) + 7, p.sy(0.93), "observed 0.62", {
      anchor: "start",
      fill: C.peach,
      size: 10.5,
    })
  );

  const [lo, hi] = betaQuantiles(a1, b1, [0.025, 0.975]);
  p.add(line(p.sx(lo), p.sy(1.035), p.sx(hi), p.sy(1.035), C.green, 3.5));
  p.add(
    text((p.sx(lo) + p.sx(hi)) / 2, p.sy(1.065), `95% interval [${lo.toFixed(2)}, ${hi.toFixed(2)}]`, {
      fill: C.green,
      size: 10.5,
    })
  );

  p.add(
    legend(
      [
        { color: C.faint, label: `prior Beta(${a0}, ${b0})` },
        { color: C.blue, label: "likelihood (scaled)" },
        { color: C.green, label: `posterior Beta(${a1}, ${b1})` },
      ],
      520,
      232
    )
  );

  return svgDoc(W, H, "prior and posterior", p.end());
}

/* ------------------------------------------------------------------ */
/* Figure 8 — tower hazard and survival                                */
/* ------------------------------------------------------------------ */
function figTower() {
  const W = 760,
    H = 380;
  const left = plot({
    W: 372,
    H,
    ox: 0,
    xd: [0.5, 15.5],
    yd: [0, 0.24],
    xticks: [1, 3, 5, 7, 9, 11, 13, 15],
    yticks: [0, 0.05, 0.1, 0.15, 0.2],
    yfmt: (v) => v.toFixed(2),
    xlabel: "pull number",
    ylabel: "collapse hazard h_t",
    title: "risk per pull rises as the tower thins",
  });
  const right = plot({
    W: 372,
    H,
    ox: 388,
    xd: [0.5, 15.5],
    yd: [0, 1],
    xticks: [1, 3, 5, 7, 9, 11, 13, 15],
    yticks: [0, 0.25, 0.5, 0.75, 1],
    yfmt: (v) => v.toFixed(2),
    xlabel: "pull number",
    ylabel: "P(still standing after t pulls)",
    title: "survival curve",
  });

  let surv = 1;
  const hPts = [];
  const sPts = [];
  for (let t = 1; t <= 15; t++) {
    const h = Math.min(0.9, 0.03 + 0.012 * (t - 1));
    surv *= 1 - h;
    hPts.push([left.sx(t), left.sy(h)]);
    sPts.push([right.sx(t), right.sy(surv)]);
  }

  left.add(polyline(hPts, C.red, 2.4));
  for (const [x, y] of hPts) left.add(circle(x, y, 3.2, C.red));

  right.add(polyline(sPts, C.teal, 2.4));
  for (const [x, y] of sPts) right.add(circle(x, y, 3.2, C.teal));

  right.add(
    text(right.sx(8.5), right.sy(0.72), "a constant hazard would be geometric;\nthis one accelerates", {
      fill: C.sub,
      size: 10.5,
    })
  );

  return svgDoc(W, H, "tower hazard", left.end() + "\n" + right.end());
}

/* ------------------------------------------------------------------ */
/* Figure 9 — push-your-luck stopping rule                            */
/* ------------------------------------------------------------------ */
function simulatePush(threshold, reps = 12000) {
  const rng = mulberry32(9000 + threshold);
  const d = () => 1 + Math.floor(rng() * 6);
  const banked = [];
  let busts = 0;
  for (let i = 0; i < reps; i++) {
    let total = 0;
    let bust = false;
    while (true) {
      if (total >= threshold) break;
      const r = d();
      if (r === 1) {
        bust = true;
        break;
      }
      total += r;
    }
    if (bust) {
      busts++;
      banked.push(0);
    } else {
      banked.push(total);
    }
  }
  return { banked, bustRate: busts / reps };
}

function figPush() {
  const W = 760,
    H = 380;
  const left = plot({
    W: 372,
    H,
    ox: 0,
    xd: [4, 20],
    yd: [0, 10],
    xticks: [4, 6, 8, 10, 12, 14, 16, 18, 20],
    yticks: [0, 2, 4, 6, 8, 10],
    xlabel: "stop threshold",
    ylabel: "expected banked total",
    title: "choose when to stop",
  });
  const right = plot({
    W: 372,
    H,
    ox: 388,
    xd: [-0.5, 30.5],
    yd: [0, 0.6],
    xticks: [0, 5, 10, 15, 20, 25, 30],
    yticks: [0, 0.2, 0.4, 0.6],
    yfmt: (v) => v.toFixed(1),
    xlabel: "banked total (0 = bust)",
    ylabel: "probability",
    title: "the observed totals depend on the rule",
  });

  const means = [];
  for (let th = 4; th <= 20; th++) {
    const { banked } = simulatePush(th, 9000);
    const mean = banked.reduce((a, b) => a + b, 0) / banked.length;
    means.push([left.sx(th), left.sy(mean)]);
  }
  left.add(polyline(means, C.mauve, 2.5));
  for (const [x, y] of means) left.add(circle(x, y, 2.8, C.mauve));

  const show = [8, 16];
  const colors = [C.blue, C.peach];
  show.forEach((th, idx) => {
    const { banked } = simulatePush(th, 30000);
    const counts = Array(31).fill(0);
    for (const b of banked) counts[Math.min(b, 30)]++;
    const pts = [];
    for (let v = 0; v <= 30; v++) pts.push([right.sx(v), right.sy(counts[v] / banked.length)]);
    right.add(polyline(pts, colors[idx], 2.2));
  });

  right.add(
    legend(
      [
        { color: C.blue, label: "stop at 8" },
        { color: C.peach, label: "stop at 16" },
      ],
      226,
      92
    )
  );

  return svgDoc(W, H, "push your luck", left.end() + "\n" + right.end());
}

/* ------------------------------------------------------------------ */
/* Write the files                                                     */
/* ------------------------------------------------------------------ */
const figures = [
  ["tt-d20-threshold.svg", figD20()],
  ["tt-2d6-bands.svg", fig2d6()],
  ["tt-pool-botch.svg", figPool()],
  ["tt-highest-pool.svg", figHighest()],
  ["tt-cards.svg", figCards()],
  ["tt-duel.svg", figDuel()],
  ["tt-prior-posterior.svg", figPosterior()],
  ["tt-tower.svg", figTower()],
  ["tt-push-luck.svg", figPush()],
];

for (const [name, svg] of figures) {
  fs.writeFileSync(path.join(HERE, name), svg, "utf8");
  console.log("wrote", name);
}
