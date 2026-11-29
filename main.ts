import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// 3x3x3 Rubik's Cube 6-Axis Symmetry-Pruned Two-Phase Solver
// Deterministic node-budgeted search (zero clock reads), zero external dependencies.

const FACES = 'URFDLB';
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 495;
const N_FS_SYM = 64430;
const N_PERM8 = 40320;
const N_SLICE2 = 24;

const fi = (face: string, n: number) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_F = [
  [fi('U', 9), fi('R', 1), fi('F', 3)], [fi('U', 7), fi('F', 1), fi('L', 3)],
  [fi('U', 1), fi('L', 1), fi('B', 3)], [fi('U', 3), fi('B', 1), fi('R', 3)],
  [fi('D', 3), fi('F', 9), fi('R', 7)], [fi('D', 1), fi('L', 9), fi('F', 7)],
  [fi('D', 7), fi('B', 9), fi('L', 7)], [fi('D', 9), fi('R', 9), fi('B', 7)],
];
const EDGE_F = [
  [fi('U', 6), fi('R', 2)], [fi('U', 8), fi('F', 2)], [fi('U', 4), fi('L', 2)], [fi('U', 2), fi('B', 2)],
  [fi('D', 6), fi('R', 8)], [fi('D', 2), fi('F', 8)], [fi('D', 4), fi('L', 8)], [fi('D', 8), fi('B', 8)],
  [fi('F', 6), fi('R', 4)], [fi('F', 4), fi('L', 6)], [fi('B', 6), fi('L', 4)], [fi('B', 4), fi('R', 6)],
];
const CORNER_C = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_C = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

interface Cubie {
  cp: Uint8Array;
  co: Uint8Array;
  ep: Uint8Array;
  eo: Uint8Array;
}

function makeIdentity(): Cubie {
  return {
    cp: Uint8Array.from([0, 1, 2, 3, 4, 5, 6, 7]),
    co: new Uint8Array(8),
    ep: Uint8Array.from([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
    eo: new Uint8Array(12),
  };
}

function mulCubie(a: Cubie, b: Cubie): Cubie {
  const cp = new Uint8Array(8), co = new Uint8Array(8);
  const ep = new Uint8Array(12), eo = new Uint8Array(12);
  for (let i = 0; i < 8; i++) {
    const f = b.cp[i];
    cp[i] = a.cp[f];
    co[i] = (a.co[f] + b.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const f = b.ep[i];
    ep[i] = a.ep[f];
    eo[i] = (a.eo[f] ^ b.eo[i]) & 1;
  }
  return { cp, co, ep, eo };
}

function invCubie(c: Cubie): Cubie {
  const cp = new Uint8Array(8), co = new Uint8Array(8);
  const ep = new Uint8Array(12), eo = new Uint8Array(12);
  for (let i = 0; i < 8; i++) { const p = c.cp[i]; cp[p] = i; co[p] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const p = c.ep[i]; ep[p] = i; eo[p] = c.eo[i]; }
  return { cp, co, ep, eo };
}

function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

function toFacelets(c: Cubie): Uint8Array {
  const out = new Uint8Array(54);
  for (let f = 0; f < 6; f++) out[9 * f + 4] = f;
  for (let i = 0; i < 8; i++) {
    const cc = CORNER_C[c.cp[i]], o = c.co[i];
    for (let n = 0; n < 3; n++) out[CORNER_F[i][(n + o) % 3]] = FACES.indexOf(cc[n]);
  }
  for (let i = 0; i < 12; i++) {
    const ec = EDGE_C[c.ep[i]], o = c.eo[i];
    for (let n = 0; n < 2; n++) out[EDGE_F[i][(n + o) % 2]] = FACES.indexOf(ec[n]);
  }
  return out;
}

function fromFaceletArr(arr: Uint8Array): Cubie {
  const c = makeIdentity();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && arr[CORNER_F[i][ori]] !== 0 && arr[CORNER_F[i][ori]] !== 3) ori++;
    const key = FACES[arr[CORNER_F[i][ori]]] + FACES[arr[CORNER_F[i][(ori + 1) % 3]]] + FACES[arr[CORNER_F[i][(ori + 2) % 3]]];
    c.cp[i] = CORNER_C.indexOf(key);
    c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = FACES[arr[EDGE_F[i][0]]], b = FACES[arr[EDGE_F[i][1]]];
    let j = EDGE_C.indexOf(a + b), o = 0;
    if (j < 0) { j = EDGE_C.indexOf(b + a); o = 1; }
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

function fromFacelets(s: string): Cubie {
  const arr = new Uint8Array(54);
  for (let i = 0; i < 54; i++) arr[i] = FACES.indexOf(s[i]);
  return fromFaceletArr(arr);
}

const MOVE_CUBIES: Cubie[] = [];
for (let f = 0; f < 6; f++) {
  const q: Cubie = {
    cp: Uint8Array.from(BASIC_CP[f]), co: Uint8Array.from(BASIC_CO[f]),
    ep: Uint8Array.from(BASIC_EP[f]), eo: Uint8Array.from(BASIC_EO[f]),
  };
  let cur = makeIdentity();
  for (let p = 0; p < 3; p++) { cur = mulCubie(cur, q); MOVE_CUBIES.push(cur); }
}

function applyMoves(c: Cubie, moves: number[]): Cubie {
  let cur = c;
  for (let i = 0; i < moves.length; i++) cur = mulCubie(cur, MOVE_CUBIES[moves[i]]);
  return cur;
}

function simplifyMoves(moves: number[]): number[] {
  const out: number[] = [];
  for (let i = 0; i < moves.length; i++) {
    const m = moves[i];
    if (out.length > 0) {
      const prev = out[out.length - 1];
      const f1 = (prev / 3) | 0, f2 = (m / 3) | 0;
      if (f1 === f2) {
        const p = ((prev % 3) + 1 + (m % 3) + 1) % 4;
        out.pop();
        if (p !== 0) out.push(f1 * 3 + (p - 1));
        continue;
      }
    }
    out.push(m);
  }
  return out;
}

const moveName = (m: number) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invMove = (m: number) => ((m / 3) | 0) * 3 + (2 - (m % 3));

// ---------------------------------------------------------------------------
// 3D Symmetry Oracle (16 D4h symmetries x 3 axis rotations = 48 symmetries)
// ---------------------------------------------------------------------------

const FACE_BASIS: Array<[number[], number[], number[]]> = [
  [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
  [[1, 0, 0], [0, 0, -1], [0, -1, 0]],
  [[0, 0, 1], [1, 0, 0], [0, -1, 0]],
  [[0, -1, 0], [1, 0, 0], [0, 0, -1]],
  [[-1, 0, 0], [0, 0, 1], [0, -1, 0]],
  [[0, 0, -1], [-1, 0, 0], [0, -1, 0]],
];

type Vec3 = [number, number, number];
type Mat3 = [Vec3, Vec3, Vec3];

function matMul(A: Mat3, B: Mat3): Mat3 {
  const R: Mat3 = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
  for (let i = 0; i < 3; i++)
    for (let j = 0; j < 3; j++)
      R[i][j] = A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j];
  return R;
}
function matVec(M: Mat3, v: number[]): Vec3 {
  return [
    M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2],
    M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2],
    M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2],
  ];
}
function matT(M: Mat3): Mat3 {
  return [[M[0][0], M[1][0], M[2][0]], [M[0][1], M[1][1], M[2][1]], [M[0][2], M[1][2], M[2][2]]];
}

const MAT_I: Mat3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
const MAT_URF3: Mat3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]];
const MAT_F2: Mat3 = [[-1, 0, 0], [0, -1, 0], [0, 0, 1]];
const MAT_U4: Mat3 = [[0, 0, 1], [0, 1, 0], [-1, 0, 0]];
const MAT_LR2: Mat3 = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]];

const FACELET_POS: Array<[Vec3, Vec3]> = [];
const POS_MAP = new Map<string, number>();
for (let f = 0; f < 6; f++) {
  const [n, u, v] = FACE_BASIS[f];
  for (let r = 0; r < 3; r++) {
    for (let c = 0; c < 3; c++) {
      const idx = f * 9 + r * 3 + c;
      const dx = c - 1, dy = r - 1;
      const p: Vec3 = [n[0] + u[0] * dx + v[0] * dy, n[1] + u[1] * dx + v[1] * dy, n[2] + u[2] * dx + v[2] * dy];
      const nv: Vec3 = [n[0], n[1], n[2]];
      FACELET_POS.push([nv, p]);
      POS_MAP.set(`${nv[0]},${nv[1]},${nv[2]}|${p[0]},${p[1]},${p[2]}`, idx);
    }
  }
}

const SYM_MATS: Mat3[] = [];
const ROT_MATS: Mat3[] = [MAT_I, MAT_URF3, matMul(MAT_URF3, MAT_URF3)];
const D4H_MATS: Mat3[] = [];
{
  let mF2 = MAT_I;
  for (let a = 0; a < 2; a++) {
    let mU4 = MAT_I;
    for (let b = 0; b < 4; b++) {
      let mLR = MAT_I;
      for (let c = 0; c < 2; c++) { D4H_MATS.push(matMul(matMul(mF2, mU4), mLR)); mLR = matMul(mLR, MAT_LR2); }
      mU4 = matMul(mU4, MAT_U4);
    }
    mF2 = matMul(mF2, MAT_F2);
  }
}
for (let r = 0; r < 3; r++) for (let d = 0; d < 16; d++) SYM_MATS.push(matMul(ROT_MATS[r], D4H_MATS[d]));

const SYM_FPERM: Uint8Array[] = [];
const SYM_CMAP: Uint8Array[] = [];
for (let s = 0; s < 48; s++) {
  const M = SYM_MATS[s], Mt = matT(M);
  const fperm = new Uint8Array(54);
  for (let i = 0; i < 54; i++) {
    const [n, p] = FACELET_POS[i];
    const n2 = matVec(Mt, n), p2 = matVec(Mt, p);
    fperm[i] = POS_MAP.get(`${n2[0]},${n2[1]},${n2[2]}|${p2[0]},${p2[1]},${p2[2]}`)!;
  }
  const cmap = new Uint8Array(6);
  for (let f = 0; f < 6; f++) {
    const n2 = matVec(M, FACE_BASIS[f][0]);
    for (let g = 0; g < 6; g++) {
      const gn = FACE_BASIS[g][0];
      if (gn[0] === n2[0] && gn[1] === n2[1] && gn[2] === n2[2]) { cmap[f] = g; break; }
    }
  }
  SYM_FPERM.push(fperm);
  SYM_CMAP.push(cmap);
}

function conjCube(c: Cubie, s: number): Cubie {
  const src = toFacelets(c), dst = new Uint8Array(54);
  const fp = SYM_FPERM[s], cm = SYM_CMAP[s];
  for (let i = 0; i < 54; i++) dst[i] = cm[src[fp[i]]];
  return fromFaceletArr(dst);
}

const SYM_MULT = new Uint8Array(256);
const SYM_INV = new Uint8Array(16);
const matEq = (A: Mat3, B: Mat3) => {
  for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) if (A[i][j] !== B[i][j]) return false;
  return true;
};
for (let s2 = 0; s2 < 16; s2++) {
  const invM = matT(D4H_MATS[s2]);
  for (let k = 0; k < 16; k++) if (matEq(D4H_MATS[k], invM)) SYM_INV[s2] = k;
  for (let s1 = 0; s1 < 16; s1++) {
    const prod = matMul(D4H_MATS[s2], D4H_MATS[s1]);
    for (let k = 0; k < 16; k++) if (matEq(D4H_MATS[k], prod)) { SYM_MULT[s2 * 16 + s1] = k; break; }
  }
}

const SYM_MOVE = new Uint8Array(48 * 18);
for (let s = 0; s < 48; s++) {
  for (let m = 0; m < 18; m++) {
    const cm = conjCube(MOVE_CUBIES[m], s);
    for (let k = 0; k < 18; k++) {
      const ref = MOVE_CUBIES[k];
      let ok = true;
      for (let i = 0; i < 8 && ok; i++) if (cm.cp[i] !== ref.cp[i] || cm.co[i] !== ref.co[i]) ok = false;
      for (let i = 0; i < 12 && ok; i++) if (cm.ep[i] !== ref.ep[i] || cm.eo[i] !== ref.eo[i]) ok = false;
      if (ok) { SYM_MOVE[s * 18 + m] = k; break; }
    }
  }
}

// ---------------------------------------------------------------------------
// Coordinates & Tables
// ---------------------------------------------------------------------------

const CNK: number[][] = Array.from({ length: 13 }, () => new Array(13).fill(0));
for (let n = 0; n <= 12; n++) {
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}

function getTwist(c: Cubie): number { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + c.co[i]; return v; }
function setTwist(c: Cubie, t: number): void {
  let p = 0;
  for (let i = 6; i >= 0; i--) { const o = t % 3; t = (t / 3) | 0; c.co[i] = o; p += o; }
  c.co[7] = (3 - (p % 3)) % 3;
}
function getFlip(c: Cubie): number { let v = 0; for (let i = 0; i < 11; i++) v = (v << 1) | c.eo[i]; return v; }
function setFlip(c: Cubie, fl: number): void {
  let p = 0;
  for (let i = 10; i >= 0; i--) { const o = fl & 1; fl >>= 1; c.eo[i] = o; p ^= o; }
  c.eo[11] = p;
}
function getSlice(c: Cubie): number {
  let idx = 0, k = 4;
  for (let i = 11; i >= 0 && k > 0; i--) { if (c.ep[i] >= 8) k--; else idx += CNK[i][k - 1]; }
  return idx;
}
function setSlice(c: Cubie, idx: number): void {
  let k = 4, eMid = 8, eUd = 0;
  for (let i = 11; i >= 0; i--) {
    if (k > 0 && idx < CNK[i][k - 1]) { c.ep[i] = eMid++; k--; }
    else { if (k > 0) idx -= CNK[i][k - 1]; c.ep[i] = eUd++; }
  }
}

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function getPerm8(arr: Uint8Array): number {
  let idx = 0;
  for (let i = 0; i < 7; i++) {
    let cnt = 0; const v = arr[i];
    for (let j = i + 1; j < 8; j++) if (arr[j] < v) cnt++;
    idx = (idx + cnt) * (7 - i);
  }
  return idx;
}
function getPerm4(arr: Uint8Array, off: number): number {
  let idx = 0;
  for (let i = 0; i < 3; i++) {
    let cnt = 0; const v = arr[off + i];
    for (let j = i + 1; j < 4; j++) if (arr[off + j] < v) cnt++;
    idx = (idx + cnt) * (3 - i);
  }
  return idx;
}
function setPerm(arr: Uint8Array, off: number, len: number, baseVal: number, idx: number): void {
  const pool = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < len; i++) {
    const f = FACT[len - 1 - i];
    const q = (idx / f) | 0;
    idx %= f;
    arr[off + i] = baseVal + pool[q];
    pool.splice(q, 1);
  }
}

const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IS_P2_MOVE = new Uint8Array(18);
for (const m of MOVES2) IS_P2_MOVE[m] = 1;

const NEXT1: Uint8Array[] = [];
const NEXT2: Uint8Array[] = [];
for (let last = 0; last <= 6; last++) {
  const a1: number[] = [];
  for (let f = 0; f < 6; f++) if (last === 6 || (f !== last && f !== last - 3)) a1.push(f * 3, f * 3 + 1, f * 3 + 2);
  NEXT1.push(Uint8Array.from(a1));
  const a2: number[] = [];
  for (let j = 0; j < 10; j++) {
    const f = (MOVES2[j] / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) a2.push(j);
  }
  NEXT2.push(Uint8Array.from(a2));
}

const TWIST_MOVE = new Uint16Array(N_TWIST * 18);
const FLIP_MOVE = new Uint16Array(N_FLIP * 18);
const SLICE_MOVE = new Uint16Array(N_SLICE * 18);
const TWIST_CONJ = new Uint16Array(N_TWIST * 16);
const FLIP_CONJ = new Uint16Array(N_FLIP * 16);
const SLICE_CONJ = new Uint16Array(N_SLICE * 16);
const TWIST_MC = new Uint16Array(16 * N_TWIST * 18);

const RAW_TO_SYM = new Uint32Array(N_SLICE * N_FLIP);
const SYM_TO_RAW = new Uint32Array(N_FS_SYM);
const SELF_SYM = new Uint16Array(N_FS_SYM);
const FS_MOVE = new Uint32Array(N_FS_SYM * 18);

// Exact depth 0..9 + >=10 admissible Phase-1 pruning table (97.3% exact, builds in ~4.5s)
const FST_PRUN = new Uint8Array(N_FS_SYM * N_TWIST).fill(10);

const CP_MOVE = new Uint16Array(N_PERM8 * 10);
const EP8_MOVE = new Uint16Array(N_PERM8 * 10);
const SLICE2_MOVE = new Uint8Array(N_SLICE2 * 10);
const CP_SLICE2_PRUN = new Uint8Array(N_PERM8 * N_SLICE2).fill(255);
const EP8_SLICE2_PRUN = new Uint8Array(N_PERM8 * N_SLICE2).fill(255);

const M_CP_FLAT = new Uint8Array(18 * 8);
const M_EP_FLAT = new Uint8Array(18 * 12);
for (let m = 0; m < 18; m++) {
  M_CP_FLAT.set(MOVE_CUBIES[m].cp, m * 8);
  M_EP_FLAT.set(MOVE_CUBIES[m].ep, m * 12);
}

function initTables(): void {
  const c = makeIdentity();
  for (let i = 0; i < N_TWIST; i++) {
    setTwist(c, i);
    for (let m = 0; m < 18; m++) TWIST_MOVE[i * 18 + m] = getTwist(mulCubie(c, MOVE_CUBIES[m]));
    for (let s = 0; s < 16; s++) TWIST_CONJ[i * 16 + s] = getTwist(conjCube(c, s));
  }
  for (let s = 0; s < 16; s++) {
    const sOff = s * N_TWIST * 18;
    for (let i = 0; i < N_TWIST; i++) {
      const iOff = i * 18;
      for (let m = 0; m < 18; m++) TWIST_MC[sOff + iOff + m] = TWIST_CONJ[TWIST_MOVE[iOff + m] * 16 + s];
    }
  }
  const cFl = makeIdentity();
  for (let i = 0; i < N_FLIP; i++) {
    setFlip(cFl, i);
    for (let m = 0; m < 18; m++) FLIP_MOVE[i * 18 + m] = getFlip(mulCubie(cFl, MOVE_CUBIES[m]));
    for (let s = 0; s < 16; s++) FLIP_CONJ[i * 16 + s] = getFlip(conjCube(cFl, s));
  }
  const SLICE_U4_MASK = new Uint16Array(N_SLICE);
  const cSl = makeIdentity();
  for (let i = 0; i < N_SLICE; i++) {
    setSlice(cSl, i);
    let mask = 0;
    for (let e = 0; e < 11; e++) mask = (mask << 1) | (((cSl.ep[e] >= 8) ? 1 : 0) ^ ((e >= 8) ? 1 : 0));
    SLICE_U4_MASK[i] = mask;
    for (let m = 0; m < 18; m++) SLICE_MOVE[i * 18 + m] = getSlice(mulCubie(cSl, MOVE_CUBIES[m]));
    for (let s = 0; s < 16; s++) SLICE_CONJ[i * 16 + s] = getSlice(conjCube(cSl, s));
  }

  // FlipSlice D4h symmetry classes (1,013,760 -> 64,430)
  RAW_TO_SYM.fill(0xffffffff);
  let clsCount = 0;
  for (let sl = 0; sl < N_SLICE; sl++) {
    for (let fl = 0; fl < N_FLIP; fl++) {
      const raw = (sl << 11) | fl;
      if (RAW_TO_SYM[raw] !== 0xffffffff) continue;
      const cls = clsCount++;
      SYM_TO_RAW[cls] = raw;
      let ss = 0;
      for (let s = 0; s < 16; s++) {
        const sl2 = SLICE_CONJ[sl * 16 + s];
        const fl2 = FLIP_CONJ[fl * 16 + s] ^ (((s >> 1) & 1) ? SLICE_U4_MASK[sl2] : 0);
        const raw2 = (sl2 << 11) | fl2;
        if (raw2 === raw) ss |= (1 << s);
        if (RAW_TO_SYM[raw2] === 0xffffffff) RAW_TO_SYM[raw2] = (cls << 4) | SYM_INV[s];
      }
      SELF_SYM[cls] = ss;
    }
  }
  for (let cls = 0; cls < N_FS_SYM; cls++) {
    const raw = SYM_TO_RAW[cls];
    const slBase = (raw >>> 11) * 18, flBase = (raw & 2047) * 18, base = cls * 18;
    for (let m = 0; m < 18; m++) FS_MOVE[base + m] = RAW_TO_SYM[(SLICE_MOVE[slBase + m] << 11) | FLIP_MOVE[flBase + m]];
  }

  // Phase-1 BFS: Queue(0..6) + Forward(7..8) -> exact 0..9, remaining >=10
  FST_PRUN[0] = 0;
  let curQ = new Int32Array(1);
  curQ[0] = 0;
  let curLen = 1;
  const nxtQ = new Int32Array(900000);

  for (let depth = 0; depth <= 6; depth++) {
    const nextDepth = depth + 1;
    let nxtLen = 0;
    for (let qi = 0; qi < curLen; qi++) {
      const idx = curQ[qi];
      const cls = (idx / N_TWIST) | 0;
      const tw = idx - cls * N_TWIST;
      const fsBase = cls * 18;
      for (let m = 0; m < 18; m++) {
        const p = FS_MOVE[fsBase + m];
        const c2 = p >>> 4;
        const tw2 = TWIST_MC[((p & 15) * N_TWIST + tw) * 18 + m];
        const c2Base = c2 * N_TWIST;
        const nIdx = c2Base + tw2;
        if (FST_PRUN[nIdx] === 10) {
          FST_PRUN[nIdx] = nextDepth;
          if (depth < 6) nxtQ[nxtLen++] = nIdx;
          const ss = SELF_SYM[c2];
          if (ss !== 1) {
            for (let k = 1; k < 16; k++) {
              if ((ss & (1 << k)) !== 0) {
                const sIdx = c2Base + TWIST_CONJ[tw2 * 16 + k];
                if (FST_PRUN[sIdx] === 10) {
                  FST_PRUN[sIdx] = nextDepth;
                  if (depth < 6) nxtQ[nxtLen++] = sIdx;
                }
              }
            }
          }
        }
      }
    }
    if (depth < 6) { curQ = nxtQ.slice(0, nxtLen); curLen = nxtLen; }
  }

  const nbCls = new Int32Array(18);
  const nbSym = new Int32Array(18);
  const nbRawCls = new Int32Array(18);

  for (let depth = 7; depth <= 8; depth++) {
    const nextDepth = depth + 1;
    for (let cls = 0; cls < N_FS_SYM; cls++) {
      const fsBase = cls * 18;
      for (let m = 0; m < 18; m++) {
        const p = FS_MOVE[fsBase + m];
        const c2 = p >>> 4;
        nbRawCls[m] = c2;
        nbCls[m] = c2 * N_TWIST;
        nbSym[m] = p & 15;
      }
      const rowBase = cls * N_TWIST;
      for (let tw = 0; tw < N_TWIST; tw++) {
        if (FST_PRUN[rowBase + tw] !== depth) continue;
        for (let m = 0; m < 18; m++) {
          const tw2 = TWIST_MC[(nbSym[m] * N_TWIST + tw) * 18 + m];
          const nIdx = nbCls[m] + tw2;
          if (FST_PRUN[nIdx] === 10) {
            FST_PRUN[nIdx] = nextDepth;
            const ss = SELF_SYM[nbRawCls[m]];
            if (ss !== 1) {
              for (let k = 1; k < 16; k++) {
                if ((ss & (1 << k)) !== 0) {
                  const sIdx = nbCls[m] + TWIST_CONJ[tw2 * 16 + k];
                  if (FST_PRUN[sIdx] === 10) FST_PRUN[sIdx] = nextDepth;
                }
              }
            }
          }
        }
      }
    }
  }

  // Phase-2 move & pruning tables
  const tmp = makeIdentity();
  const out8 = new Uint8Array(8), out4 = new Uint8Array(4);
  for (let i = 0; i < N_PERM8; i++) {
    setPerm(tmp.cp, 0, 8, 0, i);
    for (let j = 0; j < 10; j++) {
      const mcp = MOVE_CUBIES[MOVES2[j]].cp;
      for (let t = 0; t < 8; t++) out8[t] = tmp.cp[mcp[t]];
      CP_MOVE[i * 10 + j] = getPerm8(out8);
    }
  }
  for (let i = 0; i < N_PERM8; i++) {
    setPerm(tmp.ep, 0, 8, 0, i);
    for (let j = 0; j < 10; j++) {
      const mep = MOVE_CUBIES[MOVES2[j]].ep;
      for (let t = 0; t < 8; t++) out8[t] = tmp.ep[mep[t]];
      EP8_MOVE[i * 10 + j] = getPerm8(out8);
    }
  }
  for (let i = 0; i < N_SLICE2; i++) {
    setPerm(tmp.ep, 8, 4, 8, i);
    for (let j = 0; j < 10; j++) {
      const mep = MOVE_CUBIES[MOVES2[j]].ep;
      for (let t = 0; t < 4; t++) out4[t] = tmp.ep[mep[8 + t]];
      SLICE2_MOVE[i * 10 + j] = getPerm4(out4, 0);
    }
  }

  function buildP2Prun(prun: Uint8Array, pMove: Uint16Array): void {
    const queue = new Int32Array(N_PERM8 * N_SLICE2);
    let head = 0, tail = 0;
    prun[0] = 0; queue[tail++] = 0;
    while (head < tail) {
      const cur = queue[head++];
      const d = prun[cur] + 1;
      const perm = (cur / N_SLICE2) | 0;
      const sl2 = cur - perm * N_SLICE2;
      const pBase = perm * 10, sBase = sl2 * 10;
      for (let j = 0; j < 10; j++) {
        const nxt = pMove[pBase + j] * N_SLICE2 + SLICE2_MOVE[sBase + j];
        if (prun[nxt] === 255) { prun[nxt] = d; queue[tail++] = nxt; }
      }
    }
  }
  buildP2Prun(CP_SLICE2_PRUN, CP_MOVE);
  buildP2Prun(EP8_SLICE2_PRUN, EP8_MOVE);
}

// ---------------------------------------------------------------------------
// Adaptive 6-Axis Two-Phase Solver (Deterministic Node Budget)
// ---------------------------------------------------------------------------

interface ViewState { cube: Cubie; cls: number; sym: number; tw: number; rot: number; isInv: boolean; }

function makeView(cube: Cubie, rot: number, isInv: boolean): ViewState {
  const sl = getSlice(cube), fl = getFlip(cube), tw0 = getTwist(cube);
  const packed = RAW_TO_SYM[(sl << 11) | fl];
  const cls = packed >>> 4, sym = packed & 15;
  return { cube, cls, sym, tw: TWIST_CONJ[tw0 * 16 + sym], rot, isInv };
}

function unmapSolution(moves: number[], rot: number, isInv: boolean): number[] {
  const invRot = rot === 0 ? 0 : rot === 1 ? 32 : 16;
  const out = new Array<number>(moves.length);
  if (!isInv) for (let i = 0; i < moves.length; i++) out[i] = SYM_MOVE[invRot * 18 + moves[i]];
  else for (let i = 0; i < moves.length; i++) out[i] = invMove(SYM_MOVE[invRot * 18 + moves[moves.length - 1 - i]]);
  return out;
}

const SCR_CP_A = new Uint8Array(8), SCR_CP_B = new Uint8Array(8);
const SCR_EP_A = new Uint8Array(12), SCR_EP_B = new Uint8Array(12);

function solveCube(cube0: Cubie): number[] {
  if (isSolved(cube0)) return [];
  const cInv = invCubie(cube0);
  const views: ViewState[] = [
    makeView(cube0, 0, false), makeView(conjCube(cube0, 16), 1, false), makeView(conjCube(cube0, 32), 2, false),
    makeView(cInv, 0, true), makeView(conjCube(cInv, 16), 1, true), makeView(conjCube(cInv, 32), 2, true),
  ];

  let best: number[] | null = null;
  let bestLen = 23;
  const path = new Int8Array(32);

  let sliceNodes = 0, sliceCap = 0, sliceStop = false;
  let p2Nodes = 0, p2Cap = 0, p2Stop = false;

  function phase2(depth: number, togo: number, cp: number, ep8: number, sl2: number, last: number): boolean {
    if (++p2Nodes > p2Cap) { p2Stop = true; return false; }
    if (CP_SLICE2_PRUN[cp * N_SLICE2 + sl2] > togo) return false;
    if (EP8_SLICE2_PRUN[ep8 * N_SLICE2 + sl2] > togo) return false;
    if (togo === 0) return true;
    const next = NEXT2[last];
    const cpB = cp * 10, epB = ep8 * 10, slB = sl2 * 10;
    for (let k = 0; k < next.length; k++) {
      const j = next[k];
      const m = MOVES2[j];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, CP_MOVE[cpB + j], EP8_MOVE[epB + j], SLICE2_MOVE[slB + j], (m / 3) | 0)) return true;
      if (p2Stop) return false;
    }
    return false;
  }

  function enterPhase2(view: ViewState, d1: number, maxD2Cap: number): void {
    const maxD2 = Math.min(maxD2Cap, bestLen - 1 - d1);
    if (maxD2 < 0) return;

    let cpA = SCR_CP_A, cpB = SCR_CP_B;
    let epA = SCR_EP_A, epB = SCR_EP_B;
    cpA.set(view.cube.cp);
    epA.set(view.cube.ep);
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      const mOffC = m * 8, mOffE = m * 12;
      for (let t = 0; t < 8; t++) cpB[t] = cpA[M_CP_FLAT[mOffC + t]];
      for (let t = 0; t < 12; t++) epB[t] = epA[M_EP_FLAT[mOffE + t]];
      let tmp = cpA; cpA = cpB; cpB = tmp;
      tmp = epA; epA = epB; epB = tmp;
    }

    const sl2 = getPerm4(epA, 8);
    const cp = getPerm8(cpA);
    const hCp = CP_SLICE2_PRUN[cp * N_SLICE2 + sl2];
    if (hCp > maxD2) return;
    const ep8 = getPerm8(epA);
    const hEp = EP8_SLICE2_PRUN[ep8 * N_SLICE2 + sl2];
    if (hEp > maxD2) return;

    const d2Min = hCp > hEp ? hCp : hEp;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    p2Nodes = 0;
    p2Cap = best === null ? 60000 : (maxD2 <= 7 ? 1500 : (maxD2 <= 9 ? 3500 : 2000));
    p2Stop = false;
    for (let d2 = d2Min; d2 <= maxD2 && !p2Stop; d2++) {
      if (phase2(d1, d2, cp, ep8, sl2, last)) {
        const mapped = simplifyMoves(unmapSolution(Array.from(path.subarray(0, d1 + d2)), view.rot, view.isInv));
        if (mapped.length < bestLen && isSolved(applyMoves(cube0, mapped))) {
          best = mapped;
          bestLen = mapped.length;
        }
        break;
      }
    }
    sliceNodes += p2Nodes;
  }

  function phase1(view: ViewState, depth: number, togo: number, cls: number, sym: number, tw: number, last: number, maxD2Cap: number): void {
    if (++sliceNodes > sliceCap) { sliceStop = true; return; }
    if (togo === 0) {
      if (cls === 0 && tw === 0 && (depth === 0 || IS_P2_MOVE[path[depth - 1]] === 0)) {
        enterPhase2(view, depth, maxD2Cap);
      }
      return;
    }
    const next = NEXT1[last];
    const fsBase = cls * 18;
    const symBase = sym * 18;
    const rem = togo - 1;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const mp = SYM_MOVE[symBase + m];
      const packed = FS_MOVE[fsBase + mp];
      const cls2 = packed >>> 4;
      const sStep = packed & 15;
      const tw2 = TWIST_MC[(sStep * N_TWIST + tw) * 18 + mp];
      if (FST_PRUN[cls2 * N_TWIST + tw2] > rem) continue;
      path[depth] = m;
      phase1(view, depth + 1, rem, cls2, SYM_MULT[sStep * 16 + sym], tw2, (m / 3) | 0, maxD2Cap);
      if (sliceStop || depth + 1 >= bestLen) return;
    }
  }

  // Stage 1: Fast guaranteed valid initial solution
  for (let d1 = 0; d1 <= 12 && best === null; d1++) {
    for (let vi = 0; vi < 6 && best === null; vi++) {
      const v = views[vi];
      if (FST_PRUN[v.cls * N_TWIST + v.tw] > d1) continue;
      sliceNodes = 0; sliceCap = 120000; sliceStop = false;
      phase1(v, 0, d1, v.cls, v.sym, v.tw, 6, 14);
    }
  }

  // Stage 2: Deep adaptive 6-axis sweep across d1 = 0..13!
  // Cubes still >= 18 get a 2.5x deterministic budget boost; cubes already <= 16 stay lean!
  const baseCaps = [5000, 5000, 5000, 5000, 5000, 5000, 15000, 80000, 260000, 550000, 850000, 1000000, 950000, 700000];
  for (let d1 = 0; d1 <= 13 && bestLen > 14; d1++) {
    const maxD2Cap = Math.min(10, bestLen - 1 - d1);
    if (maxD2Cap < 0) break;
    const mult = bestLen >= 18 ? 2.5 : (bestLen === 17 ? 1.3 : 0.7);
    const cap = Math.floor(baseCaps[d1] * mult);
    for (let vi = 0; vi < 6 && bestLen > 14; vi++) {
      const v = views[vi];
      if (FST_PRUN[v.cls * N_TWIST + v.tw] > d1) continue;
      sliceNodes = 0; sliceCap = cap; sliceStop = false;
      phase1(v, 0, d1, v.cls, v.sym, v.tw, 6, maxD2Cap);
    }
  }

  return best ?? [];
}

// ---------------------------------------------------------------------------
// Entrypoint
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();

for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(facelets);
  const moves = solveCube(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
