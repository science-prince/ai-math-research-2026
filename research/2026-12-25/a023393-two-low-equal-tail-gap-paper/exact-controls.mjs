// Node 18+, no imports. Exact arithmetic controls for the V608 paper only.
const gcd = (a, b) => {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
};
const R = (p, q = 1n) => {
  if (q <= 0n) throw new Error("denominator must be positive");
  const g = gcd(p, q);
  return [p / g, q / g];
};
const add = (a, b) => R(a[0] * b[1] + b[0] * a[1], a[1] * b[1]);
const neg = a => [-a[0], a[1]];
const sub = (a, b) => add(a, neg(b));
const mul = (a, b) => R(a[0] * b[0], a[1] * b[1]);
const div = (a, b) => R(a[0] * b[1], a[1] * b[0]);
const sq = a => mul(a, a);
const cube = a => mul(a, sq(a));
const fmt = a => a[1] === 1n ? a[0].toString() : a[0] + "/" + a[1];

const symmetricRadiusSquared = [R(9n), R(19n, 2n), R(10n), R(11n)].map(g => {
  const gm2 = sub(g, R(2n));
  const u = div(sq(gm2), mul(R(8n), g)), v = u;
  const s = div(mul(R(4n), sub(g, R(1n))), sq(g));
  const p = sub(add(add(u, v), s), R(1n));
  const m1 = sub(mul(u, v), s);
  const m2 = sub(sq(p), mul(R(4n), mul(s, mul(u, v))));
  const budget = sub(mul(R(2n), sq(gm2)), sq(g));
  const side = div(sq(sub(mul(R(3n), g), R(4n))), cube(g));
  const axis1 = sub(u, side), axis2 = sub(v, side);
  const inSixRayRegime = g[0] >= 2n * g[1] &&
    sub(mul(R(3n), sq(g)), mul(R(4n), sq(gm2)))[0] >= 0n;
  return {
    tailRadiusSquared: fmt(g), U: fmt(u), V: fmt(v), S: fmt(s),
    inSixRayRegime, hostBudgetMargin: fmt(budget),
    axisMarginA: fmt(axis1), axisMarginB: fmt(axis2),
    UVminusS: fmt(m1), P: fmt(p), squaredMargin: fmt(m2),
    gate: inSixRayRegime && [budget, axis1, axis2, m1, p, m2].every(x => x[0] >= 0n)
  };
});

const L = 70, k = 5, t = 10, A = 7, B = 7, C = 35;
const base = 2 * A + 2 * B + (k - 2) * t;
const same = Math.max(t, 2 * A, 2 * B, A + B + C) + (k - 1) * t;
const jrows = [0, 1, 2, 3].map(j => {
  const D = Math.max(0, C - A - B - j * t) + Math.max(0, C - A - B - (k - 2 - j) * t);
  const H = Math.max(0, t - 2 * A) + Math.max(0, t - 2 * B);
  const minTotal = base + Math.max(D, H);
  return {j, D, minTotal, feasible: minTotal <= L};
});
const witness = {
  hostA: [8, 18], hostB: [7, 7], empty: [10, 10, 10],
  twoArcs: [18 + 10 + 7, 7 + 20 + 8], total: 8 + 18 + 7 + 7 + 30
};
const [row9, row19over2, row10] = symmetricRadiusSquared;
if (symmetricRadiusSquared.map(x => x.gate).join(",") !== "false,false,true,true" ||
    !row9.axisMarginA.startsWith("-") ||
    row19over2.axisMarginA.startsWith("-") || !row19over2.squaredMargin.startsWith("-") ||
    row10.squaredMargin !== "0" ||
    same !== 89 || jrows.map(x => x.minTotal).join(",") !== "79,70,70,79" ||
    witness.total !== L || witness.twoArcs.some(x => x < C) ||
    Math.min(...witness.hostA) < A || Math.min(...witness.hostB) < B ||
    witness.hostA[0] + witness.hostA[1] < t || witness.hostB[0] + witness.hostB[1] < t)
  throw new Error("unexpected exact control");

const result = {
  scope: "exact controls for the stated analytic formulas only; not Lean, not a search",
  program: "V610", symmetricRadiusSquared,
  gapCapacityTicks: {L, k, t, A, B, C, base, same, jrows, witness}
};
console.log(JSON.stringify(result, null, 2));
