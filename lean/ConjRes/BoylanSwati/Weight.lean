import ConjRes.BoylanSwati.Defs

/-!
# The digit weight `W` (written proof, Sec. 5)

`B : {0, …, 24} → ℕ` is the table of `S'` on the two-digit block (values at multiples of `5` are
auxiliary), `G i M = Σ_j d_j(M) c_{i+j}` (base-5 digits `d_j` of `M`) and
`W n = B (n mod 25) + G 2 (n / 25)`, i.e. `W(Σ aᵢ5ⁱ) = B(a₀ + 5a₁) + Σ_{i ≥ 2} aᵢcᵢ`.
-/

namespace ConjRes.BoylanSwati

/-- The table `B(s)`, `0 ≤ s < 25` (written proof, Sec. 5). -/
def B (s : ℕ) : ℕ :=
  [0, 1, 1, 2, 2, 1, 3, 3, 4, 4, 1, 5, 5, 5, 5, 2, 6, 6, 7, 7, 2, 8, 8, 9, 9].getD s 0

/-- `G i M = Σ_j d_j c_{i+j}` where `M = Σ_j d_j 5^j` in base 5. -/
def G (i M : ℕ) : ℕ :=
  if M = 0 then 0 else (M % 5) * c i + G (i + 1) (M / 5)
termination_by M
decreasing_by omega

/-- The weight `W(n) = B(n mod 25) + Σ_{i ≥ 2} aᵢ cᵢ`. -/
def W (n : ℕ) : ℕ := B (n % 25) + G 2 (n / 25)

theorem c_add_two (i : ℕ) : c (i + 2) = 3 * c (i + 1) + 2 * c i := rfl

theorem G_eq (i M : ℕ) : G i M = if M = 0 then 0 else (M % 5) * c i + G (i + 1) (M / 5) := by
  rw [G]

@[simp] theorem G_zero (i : ℕ) : G i 0 = 0 := by
  rw [G_eq]; simp

theorem G_digit (i a M : ℕ) (ha : a < 5) : G i (a + 5 * M) = a * c i + G (i + 1) M := by
  by_cases h : a + 5 * M = 0
  · have ha0 : a = 0 := by omega
    have hM0 : M = 0 := by omega
    subst ha0 hM0
    simp
  · rw [G_eq]
    simp only [h, ↓reduceIte]
    have h1 : (a + 5 * M) % 5 = a := by omega
    have h2 : (a + 5 * M) / 5 = M := by omega
    rw [h1, h2]

/-- Adding a multiple of `5^a` above a block of `a` digits. -/
theorem G_split (a : ℕ) : ∀ (i M R : ℕ), R < 5 ^ a → G i (5 ^ a * M + R) = G i R + G (i + a) M := by
  induction a with
  | zero =>
    intro i M R hR
    have : R = 0 := by simpa using hR
    subst this
    simp
  | succ a ih =>
    intro i M R hR
    have hp : 5 ^ (a + 1) = 5 * 5 ^ a := by rw [pow_succ]; ring
    rw [hp] at hR ⊢
    have hR5 : R / 5 < 5 ^ a := by omega
    have e1 : 5 * 5 ^ a * M + R = R % 5 + 5 * (5 ^ a * M + R / 5) := by
      rw [mul_assoc]
      generalize 5 ^ a * M = x
      omega
    have e2 : R = R % 5 + 5 * (R / 5) := by omega
    rw [e1, G_digit _ _ _ (Nat.mod_lt _ (by norm_num)), ih _ _ _ hR5]
    conv_rhs => rw [e2, G_digit _ _ _ (Nat.mod_lt _ (by norm_num))]
    have : i + 1 + a = i + (a + 1) := by ring
    rw [this]
    have h3 : (R % 5 + 5 * (R / 5)) / 5 = R / 5 := by omega
    have h4 : (R % 5 + 5 * (R / 5)) % 5 = R % 5 := by omega
    ring

theorem G_pow_mul (a i M : ℕ) : G i (5 ^ a * M) = G (i + a) M := by
  have := G_split a i M 0 (by positivity)
  simpa using this

theorem W_lt_25 (s : ℕ) (hs : s < 25) : W s = B s := by
  simp [W, Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs]

/-- `W(5^a M + R) = W(R) + G_a(M)` for `a ≥ 2`, `R < 5^a`. -/
theorem W_split (a M R : ℕ) (ha : 2 ≤ a) (hR : R < 5 ^ a) :
    W (5 ^ a * M + R) = W R + G a M := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have hp : 5 ^ (b + 2) = 25 * 5 ^ b := by rw [pow_add]; ring
  rw [hp] at hR ⊢
  have hRb : R / 25 < 5 ^ b := by omega
  have e : 25 * 5 ^ b * M + R = 25 * (5 ^ b * M) + R := by ring
  rw [e]
  unfold W
  have h1 : (25 * (5 ^ b * M) + R) % 25 = R % 25 := by omega
  have h2 : (25 * (5 ^ b * M) + R) / 25 = 5 ^ b * M + R / 25 := by omega
  rw [h1, h2, G_split b 2 M (R / 25) hRb]
  have : 2 + b = b + 2 := by ring
  rw [this]
  ring

theorem B_le (s : ℕ) : B s ≤ 9 := by
  by_cases hs : s < 25
  · interval_cases s <;> decide
  · unfold B
    rw [List.getD_eq_default _ _ (by simp; omega)]
    norm_num

end ConjRes.BoylanSwati
