import ConjRes

/-! Axiom audit: every main theorem must depend only on propext, Classical.choice, Quot.sound. -/
#print axioms conjres_smoke
-- Theorem A: the ternary fixed point x refutes Conjecture 35
#print axioms ConjRes.Reflection.factor_complexity
#print axioms ConjRes.Reflection.reflection_complexity
#print axioms ConjRes.Reflection.x_aperiodic
#print axioms ConjRes.Reflection.ratio_limit
#print axioms ConjRes.Reflection.not_BDPConjecture35
-- Theorem B: the binary, recurrent, 3-automatic coding z refutes Conjecture 35
#print axioms ConjRes.Reflection23.pi_images
#print axioms ConjRes.Reflection23.z_digits
#print axioms ConjRes.Reflection23.z_recurrent
#print axioms ConjRes.Reflection23.z_aperiodic
#print axioms ConjRes.Reflection23.factor_complexity
#print axioms ConjRes.Reflection23.reflection_complexity
#print axioms ConjRes.Reflection23.ratio_limit
#print axioms ConjRes.Reflection23.not_BDPConjecture35
-- Every limit lies in [1/2, 1]
#print axioms ConjRes.ReflectionX.two_mul_r_add_Refl
#print axioms ConjRes.ReflectionX.C_le_two_mul_r
#print axioms ConjRes.ReflectionX.r_le_C
#print axioms ConjRes.ReflectionX.limit_mem_Icc
#print axioms ConjRes.ReflectionX.limit_mem_Icc_fintype
#print axioms ConjRes.ReflectionX.not_limit_mem_Icc_unrestricted
-- Every value in [1/2, 1] is attained; the limit set is exactly [1/2, 1]
#print axioms ConjRes.Spectrum.seq_ratio_limit
#print axioms ConjRes.Spectrum.spectrum_surj_recurrent
#print axioms ConjRes.Spectrum.spectrum_surj
#print axioms ConjRes.Spectrum.limit_set_eq
#print axioms ConjRes.Spectrum.limit_set_eq_recurrent
#print axioms ConjRes.Spectrum.limit_set_eq_finite
-- Boylan–Swati Conjecture 1.7 (all four parts, for every k ≥ 1 with 5 ∤ k), unconditionally
#print axioms ConjRes.BoylanSwati.boylanSwati_conj17
#print axioms ConjRes.BoylanSwati.boylanSwati_part1
#print axioms ConjRes.BoylanSwati.modEq19_holds
#print axioms ConjRes.BoylanSwati.heckeTraceHyp_holds
#print axioms ConjRes.BoylanSwati.tableII_Ddeg
#print axioms ConjRes.BoylanSwati.part3_sharp
#print axioms ConjRes.ModularHecke.heckeT_qExpansion_coeff
#print axioms ConjRes.ModularBridge.qExpansion_discriminant
#print axioms ConjRes.BoylanSwati.part1_genuine
#print axioms ConjRes.BoylanSwati.Nnil_eq_genuine
#print axioms ConjRes.BoylanSwati.reduce_iterate
