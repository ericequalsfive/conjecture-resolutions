/-!
# Sanity certificate: Table II from truncated `q`-expansions mod 5 (kernel computation)

This module deliberately imports only Lean core (no Mathlib), so that the kernel evaluation
below runs with a small memory footprint (about 1.5 GB peak, a few seconds).

## What is computed

Truncated power series over `𝔽₅` are stored *packed* in one natural number:
`f = Σ_{m < L} f_m q^m` with `0 ≤ f_m < 2^16` is the number `Σ f_m 2^{16 m}` ("lane" `m`).
All arithmetic is done with the kernel's GMP-accelerated `Nat` operations
(`*`, `+`, `-`, `&&&`, `>>>`, `<<<`):
* `red L x` reduces every lane of `x` (lane values `< 2^16`) to its residue mod 5, lane-parallel:
  since `16 ≡ 1 (mod 5)` the four nibbles of a lane are added (values `≤ 60`), then again
  (values `≤ 18`), then `5` is subtracted three times where the lane is `≥ 5` (the test adds
  `251` and reads bit 8 of each lane); no carry ever crosses a lane boundary.
* `mulT L f g` is the product mod `(5, q^L)`; lane sums are `≤ 16 L < 2^16` for `L ≤ 4095`.
* `eulerE L = ∏_{n=1}^{L-1} (1 - q^n) mod (5, q^L)` (each factor as `1 + 4 q^n`),
  `deltaP L = q · eulerE(L)^24 = Δ̃ mod q^L` (`Δ = q ∏ (1 - qⁿ)²⁴`).
* `heckeCoefs P dk` packs `a_n = c(19 n) - c(n / 19) [19 ∣ n]` (`n < P`), where
  `dk = Σ c(m) q^m = Δ̃^k mod q^L`: this is the formula `f | T₁₉ = Σ (c(19n) + 19^{w-1} c(n/19)) qⁿ`
  for weight `w = 12k`, where `19^{w-1} ≡ -1 (mod 5)`. So `heckeCoefs P (Δ̃^k) = T₁₉(Δ̃^k) mod q^P`.
* `elim P pows t` subtracts `p_m Δ̃^m` for `m = 1, …, k-1` (`Δ̃^m = q^m + O(q^{m+1})`), choosing
  `p_m` = the current coefficient of `q^m`; it returns the remainder and the largest `m` with
  `p_m ≠ 0` (`none` if all vanish).

For `k ≤ 130` we take `L = 19·130 + 1 = 2471` and `P = 131`. If the remainder is `0`, then
`T₁₉(Δ̃^k) ≡ Σ_{m<k} p_m Δ̃^m (mod q^{131})`, i.e. `T₁₉(Δ̃^k)` agrees to precision `q^{131}` with a
polynomial in `Δ̃` of degree `< k`, whose degree is the computed one. Since the true
`T₁₉(Δ̃^k)` is a polynomial in `Δ̃` of degree `< k` (for `5 ∤ k` this follows from
`boylanSwati_part1` in `ConjRes.BoylanSwati.Final`: the degree is `tableII k`), and a polynomial of degree `≤ 130` in
`Δ̃ = q + O(q²)` is determined by its expansion mod `q^{131}`, the computed degree is the true
`D₁₉(k, 5)`. This last step is not stated as a theorem: the computation is a sanity certificate
for the transcription of Table II and is not used in the proof of part (1).

`checkAll_eq_true` verifies, by `decide +kernel`, that for every `1 ≤ k ≤ 130` the remainder is
`0`, and for `5 ∤ k` the computed degree equals the Table II value `tIIc k` (a core-only copy of
`tableII`, proved equal to it in `ConjRes.BoylanSwati.Certificate`).
-/

namespace ConjRes.BoylanSwati.Cert

/-- The mask of the first `n` lanes. -/
def fullM (n : Nat) : Nat := 2 ^ (16 * n) - 1

/-- `v` repeated in each of the first `n` lanes. -/
def rep (n v : Nat) : Nat := v * ((2 ^ (16 * n) - 1) / (2 ^ 16 - 1))

/-- Lane-wise reduction mod 5 of the first `n` lanes (lane values `< 2^16`). -/
def red (n x : Nat) : Nat :=
  let m4 := rep n 15
  let y := (x &&& m4) + ((x >>> 4) &&& m4) + ((x >>> 8) &&& m4) + ((x >>> 12) &&& m4)
  let y := (y &&& m4) + ((y >>> 4) &&& m4)
  let c := rep n 251
  let one := rep n 1
  let y := y - 5 * (((y + c) >>> 8) &&& one)
  let y := y - 5 * (((y + c) >>> 8) &&& one)
  y - 5 * (((y + c) >>> 8) &&& one)

/-- Product of truncated series mod `(5, q^n)`. -/
def mulT (n f g : Nat) : Nat := red n ((f * g) &&& fullM n)

/-- The coefficient of `q^i`. -/
def coef (f i : Nat) : Nat := (f >>> (16 * i)) &&& 65535

/-- `∏_{n=1}^{L-1} (1 - q^n) mod (5, q^L)`. -/
def eulerE (L : Nat) : Nat :=
  (List.range (L - 1)).foldl (fun acc i => red L ((acc + 4 * (acc <<< (16 * (i + 1)))) &&& fullM L)) 1

/-- `Δ̃ = q ∏ (1 - qⁿ)²⁴ mod (5, q^L)`. -/
def deltaP (L : Nat) : Nat :=
  let e := eulerE L
  let e2 := mulT L e e
  let e3 := mulT L e2 e
  let e6 := mulT L e3 e3
  let e12 := mulT L e6 e6
  let e24 := mulT L e12 e12
  (e24 <<< 16) &&& fullM L

/-- `[Δ̃, Δ̃², …, Δ̃^K] mod (5, q^L)`. -/
def powList (L K d : Nat) : List Nat :=
  ((List.range K).foldl (fun (acc : List Nat × Nat) _ =>
    let nx := mulT L acc.2 d
    (nx :: acc.1, nx)) ([], 1)).1.reverse

/-- `T₁₉(f) mod (5, q^P)` for `f = Σ c(m) q^m` (packed, weight `≡ 0 mod 12`):
coefficient `n` is `c(19 n) - c(n/19) [19 ∣ n]`. -/
def heckeCoefs (P dk : Nat) : Nat :=
  (List.range P).foldl (fun acc n =>
     let a := coef dk (19 * n)
     let b := if n % 19 = 0 then coef dk (n / 19) else 0
     acc + ((a + 4 * b) % 5) * 2 ^ (16 * n)) 0

/-- Triangular elimination of `t` (precision `P`) by `pows = [Δ̃, …, Δ̃^{k-1}]`: returns the
remainder and the degree of the eliminating polynomial (`none` for the zero polynomial). -/
def elim (P : Nat) (pows : List Nat) (t : Nat) : Nat × Option Nat :=
  let r := pows.foldl (fun (st : Nat × Nat × Option Nat) pm =>
    let (t, m, dg) := st
    let p := coef t m
    if p = 0 then (t, m + 1, dg)
    else (red P (t + (5 - p) * (pm &&& fullM P)), m + 1, some m)) (t, 1, none)
  (r.1, r.2.2)

/-- The computation for `k = i + 1`, given `pw = [Δ̃, …, Δ̃^K]` at precision `L ≥ 19(P-1)+1`:
(remainder, degree) of `T₁₉(Δ̃^k)` eliminated by `Δ̃, …, Δ̃^{k-1}` at precision `q^P`. -/
def resultFor (P : Nat) (pw : List Nat) (i : Nat) : Nat × Option Nat :=
  elim P (pw.take i) (heckeCoefs P (pw.getD i 0))

/-- The parameters of the certificate: `k ≤ 130`, precision `q^131` for `T₁₉(Δ̃^k)`. -/
def Kmax : Nat := 130
def Pprec : Nat := 131
def Lprec : Nat := 2471

/-- `[Δ̃, …, Δ̃^130] mod (5, q^2471)`. -/
def pw130 : List Nat := powList Lprec Kmax (deltaP Lprec)

/-- `v₅(n)` with fuel `f` (correct for `f ≥ n`). -/
def v5 : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n ≠ 0 ∧ n % 5 = 0 then v5 f (n / 5) + 1 else 0

/-- Table II (core-only copy of `ConjRes.BoylanSwati.tableII`, with `v₅` computed by `v5`). -/
def tIIc (k : Nat) : Option Nat :=
  if k = 1 ∨ k = 2 then none
  else if k % 5 = 1 ∨ k % 5 = 2 then
    (let t := v5 k (k - k % 5)
     if t % 2 = 1 then some (k - (5 ^ t + 1) / 3) else some (k - (5 ^ t + 5) / 3))
  else if k % 25 = 13 then some (k - 3)
  else if k % 25 = 14 then some (k - 4)
  else some (k - 2)

/-- The check for one `k = i + 1`. -/
def checkOne (pw : List Nat) (i : Nat) : Bool :=
  let r := resultFor Pprec pw i
  r.1 == 0 && ((i + 1) % 5 == 0 || r.2 == tIIc (i + 1))

/-- The whole certificate. -/
def checkAll : Bool := (List.range Kmax).all (checkOne pw130)

/-- **Kernel certificate**: for all `1 ≤ k ≤ 130`, `T₁₉(Δ̃^k) mod (5, q^131)` is a polynomial of
degree `< k` in `Δ̃`, and for `5 ∤ k` its degree is the Table II value. -/
theorem checkAll_eq_true : checkAll = true := by decide +kernel

end ConjRes.BoylanSwati.Cert
