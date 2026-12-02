/-!
# Boylan-Swati part (1): a small verified-by-kernel model of `𝔽₅[u][V]/(H)` mod `u^N`

This module imports only Lean core. It contains

* `hTab`: the coefficient table of `H(u,V) = u⁴⁰ E(u⁻³, u⁻³(1+uV)) ∈ 𝔽₅[u][V]`
  (row `b` lists the coefficients of `u⁰, …, u³⁵` in the coefficient of `V^b`, `b ≤ 20`).
  It is *checked* (in `ConjRes.BoylanSwati.Core.HPoly`, by `decide +kernel`) against the rows
  `eRows` of the modular polynomial `E`; it is not trusted.
* a model of the remainders `V^m mod H` truncated mod `u^N`: a state is a list of `20` rows,
  row `l` being the coefficients of `u⁰, …, u^{N-1}` of the coefficient of `V^l`; `shiftM`
  is multiplication by `V` (using `V²⁰ = -Σ_{l<20} h_l V^l`), `iterM N m` is `V^m`;
* `sigM N M m n`: the coefficient of `u^n` of `Tr(V^m) = Σ_{i<20} [V^i](V^{m+i} mod H)`;
* `trM N M j n`: the coefficients of `u^0, …, u^{N-1}` of
  `Tr(U^j V^n) = Σ_{b ≤ j} C(j,b) u^b Tr(V^{n+b})`, `U = 1 + uV` (binomials mod 5 by Lucas);
* the finite facts used in the proof of Table II, checked by `decide +kernel`.

The link between this model and `Algebra.trace` on `AdjoinRoot H` is proved in
`ConjRes.BoylanSwati.Core.ModelCorrect`.
-/

namespace ConjRes.BoylanSwati.Core.Mdl

/-- Coefficients of `H = Σ_{b ≤ 20} Σ_{n ≤ 35} hTab[b][n] u^n V^b` (values in `0..4`). -/
def hTab : List (List Nat) :=
  [[0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,3,0,0,1,0,0,4,0,0,1,0,0,4,0,0,2,0,0,4,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,1,0,0,2,0,0,0,0,0,3,0,0,3,0,0,4],
  [3,0,0,1,0,0,3,0,0,3,0,0,4,0,0,0,0,0,2,0,0,0,0,0,1,0,0,3,0,0,4,0,0,1,0,0],
  [0,3,0,0,3,0,0,0,0,0,1,0,0,1,0,0,0,0,0,4,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0],
  [0,0,2,0,0,4,0,0,4,0,0,4,0,0,0,0,0,3,0,0,3,0,0,1,0,0,2,0,0,3,0,0,0,0,0,0],
  [0,0,0,0,0,0,3,0,0,1,0,0,1,0,0,3,0,0,0,0,0,0,0,0,2,0,0,3,0,0,0,0,0,0,0,0],
  [0,0,0,0,1,0,0,4,0,0,2,0,0,1,0,0,0,0,0,1,0,0,2,0,0,1,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,2,0,0,1,0,0,3,0,0,4,0,0,2,0,0,4,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,0,0,3,0,0,1,0,0,4,0,0,3,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,4,0,0,3,0,0,2,0,0,2,0,0,3,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,2,0,0,1,0,0,1,0,0,0,0,0,3,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,2,0,0,0,0,0,0,0,0,1,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,3,0,0,2,0,0,4,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,4,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [3,0,0,2,0,0,3,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,1,0,0,3,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,2,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

/-- `[u^n] [V^b] H`. -/
def hc (b n : Nat) : Nat := (hTab.getD b []).getD n 0

/-- Binomial coefficients (same recursion as `Nat.choose`; only used for arguments `≤ 4`). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- `C(j,b) mod 5` by Lucas' theorem (two base-5 digits suffice for `j < 25`). -/
def lucas (j b : Nat) : Nat := binom (j % 5) (b % 5) * binom (j / 5) (b / 5)

/-- `Σ_{x ∈ l} f x`. -/
def lsum (l : List Nat) (f : Nat → Nat) : Nat := l.foldl (fun acc x => acc + f x) 0

/-- Entry `(l, n)` of a state. -/
def get (st : List (List Nat)) (l n : Nat) : Nat := (st.getD l []).getD n 0

/-- `Σ_{a ≤ n} r[a] · hc l (n - a)`: coefficient of `u^n` in `r · h_l`. -/
def conv (r : List Nat) (l n : Nat) : Nat :=
  lsum (List.range (n + 1)) fun a => r.getD a 0 * hc l (n - a)

/-- Multiplication by `V` modulo `(5, u^N, H)`: `(r V)_l = r_{l-1} - r_{19} h_l`. -/
def shiftM (N : Nat) (st : List (List Nat)) : List (List Nat) :=
  (List.range 20).map fun l => (List.range N).map fun n =>
    ((if l = 0 then 0 else get st (l - 1) n) + 4 * conv (st.getD 19 []) l n) % 5

/-- The state of `1`. -/
def st0 (N : Nat) : List (List Nat) :=
  (List.range 20).map fun l => (List.range N).map fun n => if l = 0 ∧ n = 0 then 1 else 0

/-- The state of `V^m`. -/
def iterM (N : Nat) : Nat → List (List Nat)
  | 0 => st0 N
  | m + 1 => shiftM N (iterM N m)

/-- `[iterM N M, …, iterM N 0]` (computed once, for the kernel). -/
def statesRev (N : Nat) : Nat → List (List (List Nat))
  | 0 => [st0 N]
  | M + 1 => shiftM N ((statesRev N M).headD []) :: statesRev N M

/-- `[u^n] Tr(V^m)` (needs `m + 19 ≤ M`). -/
def sigM (N M m n : Nat) : Nat :=
  lsum (List.range 20) (fun i => get ((statesRev N M).getD (M - (m + i)) []) i n) % 5

/-- `[u^c] Tr(U^j V^n)` for `c < N` (needs `n + j + 19 ≤ M`). -/
def trM (N M j n : Nat) : List Nat :=
  (List.range N).map fun c =>
    lsum (List.range (j + 1)) (fun b => if b ≤ c then lucas j b * sigM N M (n + b) (c - b) else 0) % 5

/-- The valuation of `Tr(U^s)` for `s ≡ 3, 4 (mod 5)`, `s < 25`. -/
def lowA (s : Nat) : Nat := if s = 13 then 9 else if s = 14 then 12 else 6

/-! ### The finite facts (kernel computations) -/

/-- `Tr(U) ≡ Tr(U²) ≡ 0 (mod u⁷)`. -/
theorem chk_tau12 : trM 7 25 1 0 = [0, 0, 0, 0, 0, 0, 0] ∧ trM 7 25 2 0 = [0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- `Tr(U V⁵) ≡ 2u`, `Tr(U² V⁵) ≡ 4u (mod u²)`. -/
theorem chk_V5 : trM 2 30 1 5 = [0, 2] ∧ trM 2 30 2 5 = [0, 4] := by
  decide +kernel

/-- `Tr(U V²⁵) ≡ Tr(U² V²⁵) ≡ u⁵ (mod u⁶)`. -/
theorem chk_V25 : trM 6 50 1 25 = [0, 0, 0, 0, 0, 1] ∧ trM 6 50 2 25 = [0, 0, 0, 0, 0, 1] := by
  decide +kernel

/-- `Tr(U V¹²⁵) ≡ 2u`, `Tr(U² V¹²⁵) ≡ 4u (mod u²)`. -/
theorem chk_V125 : trM 2 150 1 125 = [0, 2] ∧ trM 2 150 2 125 = [0, 4] := by
  decide +kernel

/-- For `s < 25`, `s ≡ 3, 4 (mod 5)`: `Tr(U^s) ≡ c u^a (mod u^{a+1})` with `c ≠ 0`,
`a = 6`, except `a = 9` for `s = 13` and `a = 12` for `s = 14`. -/
theorem chk_low : ∀ s < 25, s % 5 = 3 ∨ s % 5 = 4 →
    (∀ c < lowA s, (trM 13 45 s 0).getD c 0 = 0) ∧ (trM 13 45 s 0).getD (lowA s) 0 % 5 ≠ 0 := by
  decide +kernel

/-- `(V²⁵ - V)² = V⁵⁰ - 2V²⁶ + V² ≡ 0 (mod u, H)`. -/
theorem chk_F : ∀ l < 20,
    (get (iterM 1 50) l 0 + 3 * get (iterM 1 26) l 0 + get (iterM 1 2) l 0) % 5 = 0 := by
  decide +kernel

end ConjRes.BoylanSwati.Core.Mdl
