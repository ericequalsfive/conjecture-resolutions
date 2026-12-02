import ConjRes.Reflection.Basic

namespace ConjRes.Reflection

private theorem power_large (t : ℕ) : t < 3^t := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

private theorem zero_at_power (t : ℕ) : x (3^t) = 0 := by
  induction t with
  | zero => simpa [digit] using x_digit 0 1
  | succ t ih =>
    simpa [pow_succ,Nat.mul_comm,digit,ih] using x_digit (3^t) 0

private theorem two_block (t k : ℕ) (hk : k < 3^t) : x (6 * 3^t + k) = 2 := by
  induction t generalizing k with
  | zero =>
    have e : k = 0 := by simpa using hk
    have h2 : x 2 = 1 := by simpa [digit] using x_digit 0 2
    simpa [e,digit,h2] using x_digit 2 0
  | succ t ih =>
    rw [pow_succ] at hk ⊢
    have h := x_digit (6*3^t+k/3) (rem3 k)
    rw [ih _ (by omega)] at h
    have e : 3*(6*3^t+k/3)+(rem3 k).val = 6*(3^t*3)+k := by dsimp [rem3]; omega
    simpa [e,digit] using h

/-- A zero occurs at every power of three, while the iterates of the letter 2
give arbitrarily long constant intervals. -/
theorem x_aperiodic : aperiodic x := by
  rintro ⟨N,p,hp,hper⟩
  let t := N+p
  let b := 6*3^t
  have ht := power_large t
  have hb : N ≤ b := by dsimp [b,t] at *; omega
  let z := 3^b
  have hz : b ≤ z := (power_large b).le
  let k := (z-b)%p
  have hk : k < p := Nat.mod_lt _ hp
  have hz' : z = b+k+p*((z-b)/p) := by
    have := Nat.mod_add_div (z-b) p
    dsimp [k]; omega
  have iter (l : ℕ) : x (b+k+p*l) = x (b+k) := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ,← Nat.add_assoc,hper _ (by omega),ih]
  have hh : x z = x (b+k) := by conv_lhs => rw [hz']; exact iter _
  have h0 := zero_at_power b
  have h2 := two_block t k (by dsimp [t] at *; omega)
  change x z = 0 at h0
  change x (b+k) = 2 at h2
  rw [h0,h2] at hh
  exact (by decide : (0 : Letter) ≠ 2) hh

end ConjRes.Reflection

