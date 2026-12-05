module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_17883.EigenvalueComparison
public import Papers.arxiv_2610_17883.OneBodyReduction
public import Papers.arxiv_2610_17883.SingularOperators

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of the Main Theorem and Remarks 1.1(a)–(b)

This module formalizes Section 4, Theorem 1 (`\label{thm:wave-kacket}`,
`\eqref{theorem: main equation}`), Remark 1.1(a) (`\eqref{norm_diff_final}`), and Remark 1.1(b)
of `arXiv:2610.17883v1`.

## Main declarations

- `Papers.arxiv_2610_17883.inner_spinOneBodyEigVec_cosModeVec_mul_sub`: exact eigenmode-cosine
  overlap identity `\eqref{exact_f_and_cos_overlap}` in division-free form.
- `Papers.arxiv_2610_17883.norm_sq_wavePacket_diff_eq`: exact spectral Parseval formula
  `\eqref{norm_difsec:main-krooff_2}` for `‖Ψ_K^t - Ψ_K^{t,free}‖^2`.
- `Papers.arxiv_2610_17883.remark_1_1_a`: Remark 1.1(a) (`\eqref{norm_diff_final}`), giving the
  explicit `O_K(t^2 ε^4 / L^2 + t^2 / L^5 + ε^2)` bound uniformly in `ε > 0` and `t ≥ 0`.
- `Papers.arxiv_2610_17883.thm_wave_packet`: Theorem 1 (`\label{thm:wave-kacket}`,
  `\eqref{theorem: main equation}`), bounding `‖Ψ_K^t - Ψ_K^{t,free}‖^2 ≤ C_K (t^2 ε^4 / L^2 + ε^2)`
  for `L ≥ L_0(K, ε)`.
- `Papers.arxiv_2610_17883.remark_1_1_b`: Remark 1.1(b), exact norm defect of the free evolution
  `‖Ψ_K^{t,free}‖^2 - 1`.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`:
  Section 1.3 (lines 269–318: Theorem 1 `\label{thm:wave-kacket}`, Remark 1.1(a)–(b)) and
  Section 4 (lines 1056–1681: `\eqref{norm_diff_step_1}`–`\eqref{norm_diff_final}`).

## Formalization Notes

None for Section 4, Theorem 1, and Remarks 1.1(a)–(b).
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace

/-! ### 1. Private Algebraic, Trigonometric, and Integral Helpers -/

section Helpers

private lemma norm_exp_I_mul_mul (ω s : ℝ) :
    ‖Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))‖ = 1 := by
  rw [show Complex.I * (ω : ℂ) * (s : ℂ) = ((ω * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (ω * s)

private lemma norm_exp_neg_I_mul_mul (ω s : ℝ) :
    ‖Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))‖ = 1 := by
  rw [show -Complex.I * (ω : ℂ) * (s : ℂ) = ((-(ω * s) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-(ω * s))

private lemma hasDerivAt_exp_I_mul (ω s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
      ((Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (ω : ℂ) * (x : ℂ)) (Complex.I * (ω : ℂ) * 1) s :=
    (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (ω : ℂ))
  simpa [mul_one, mul_comm] using h1.cexp

private lemma neg_I_mul_mul_integral_exp (ω t : ℝ) :
    (-Complex.I * (ω : ℂ)) * (∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) =
      1 - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  have hcont : Continuous (fun s : ℝ ↦
      (Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_I_mul ω s) (hcont.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
  linear_combination -hftc

private lemma exp_sub_exp_mul_eq_integral {lam E t : ℝ} {w B : ℂ}
    (h : ((lam : ℂ) - (E : ℂ)) * w = B) :
    (Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) -
        Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ))) * w =
      -Complex.I * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * B *
        ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((lam - E : ℝ) : ℂ) * (s : ℂ)) := by
  have hfac : Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) -
      Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) =
      Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) *
        (1 - Complex.exp (Complex.I * ((lam - E : ℝ) : ℂ) * (t : ℂ))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hid := neg_I_mul_mul_integral_exp (lam - E) t
  rw [hfac, ← hid, ← h]; push_cast; ring

private lemma neg_I_integral_exp_split {lam Ej E t : ℝ} (hne : Ej ≠ E) :
    -Complex.I * (∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((lam - E : ℝ) : ℂ) * (s : ℂ))) =
      (1 - Complex.exp (Complex.I * ((lam - E : ℝ) : ℂ) * (t : ℂ))) / ((Ej - E : ℝ) : ℂ) +
        Complex.I * (((lam - Ej : ℝ) : ℂ) / ((Ej - E : ℝ) : ℂ)) *
          ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((lam - E : ℝ) : ℂ) * (s : ℂ)) := by
  have hne_c : ((Ej - E : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
  have hid := neg_I_mul_mul_integral_exp (lam - E) t
  field_simp [hne_c]
  push_cast at hid ⊢
  linear_combination hid

private lemma norm_integral_exp_I_le (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))‖ ≤ t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := 1)
    (f := fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
    (fun s _ ↦ (norm_exp_I_mul_mul ω s).le)
  simpa [sub_zero, abs_of_nonneg ht] using h

private lemma norm_add_sq_le_two (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

private lemma norm_add4_sq_le_four (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 := norm_add_sq_le_two (a + b) (c + d)
  have h2 := norm_add_sq_le_two a b
  have h3 := norm_add_sq_le_two c d
  rw [show a + b + c + d = (a + b) + (c + d) by ring]
  linarith

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma zero_mem_relMomentaSet_iff' {L : ℕ} (hL : 2 ≤ L) (K : ℤ) :
    (0 : ℚ) ∈ relMomentaSet L K ↔ Even K := by
  rw [relMomentaSet_def]
  by_cases hLe : Even L <;> by_cases hK : Even K <;>
    simp only [hLe, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range, iff_true, iff_false]
  · exact ⟨0, by omega, by simp⟩
  · rintro ⟨m, _, hm⟩; linarith [show (0 : ℚ) ≤ m from Nat.cast_nonneg m]
  · rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩; exact ⟨0, by omega, by simp⟩
  · rintro ⟨m, _, hm⟩; linarith [show (0 : ℚ) ≤ m from Nat.cast_nonneg m]

private lemma mem_relMomentaSet_erase_zero_bounds {L : ℕ} {K : ℤ} {k : ℚ}
    (hk : k ∈ (relMomentaSet L K).erase 0) :
    0 < (k : ℝ) ∧ 2 * (k : ℝ) < (L : ℝ) := by
  obtain ⟨hk0, hkmem⟩ := Finset.mem_erase.mp hk
  rw [relMomentaSet_def] at hkmem
  by_cases hLe : Even L <;> by_cases hK : Even K <;>
    simp only [hLe, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hkmem <;>
    rcases hkmem with ⟨m, hm, rfl⟩
  · have hm0 : m ≠ 0 := fun h ↦ hk0 (by simp [h])
    exact ⟨by exact_mod_cast (by omega : 0 < m), by exact_mod_cast (by omega : 2 * m < L)⟩
  · push_cast; refine ⟨by positivity, ?_⟩
    have hlt : ((2 * m + 1 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 < L)
    push_cast at hlt; linarith
  · have hm0 : m ≠ 0 := fun h ↦ hk0 (by simp [h])
    exact ⟨by exact_mod_cast (by omega : 0 < m), by exact_mod_cast (by omega : 2 * m < L)⟩
  · rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩
    push_cast; refine ⟨by positivity, ?_⟩
    have hlt : ((2 * m + 1 : ℕ) : ℝ) < ((2 * q + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * m + 1 < 2 * q + 1)
    push_cast at hlt; linarith

private lemma wavePacketTildeEPrime_pos {L : ℕ} (hL : 2 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K)
    {k : ℚ} (hk : k ∈ (relMomentaSet L K).erase 0) :
    0 < wavePacketTildeEPrime L K k := by
  obtain ⟨hk0, hkL⟩ := mem_relMomentaSet_erase_zero_bounds hk
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2 * Real.pi * (k : ℝ) / (L : ℝ))
    (by rw [div_lt_iff₀ hLpos]; nlinarith [Real.pi_pos])
  rw [wavePacketTildeEPrime_def, ← deltaParam_def]; positivity

private lemma spinApproxEnergy_sub_freePairEnergy (L : ℕ) (K : ℤ) (j : ℕ) (k : ℚ) :
    spinApproxEnergy L K j - freePairEnergy L 1 K k =
      2 * deltaParam L K *
        (Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
          Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) := by
  rw [spinApproxEnergy_def, freePairEnergy_half_spin, deltaParam_def]; ring

private lemma cos_sub_cos_ne_zero_of_target {L : ℕ} (hL : 2 ≤ L) {K : ℤ} {j : ℕ}
    (hj : j ∈ targetIndexSet L K) {k : ℚ} (hk : k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ)) :
    Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
      Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ)) ≠ 0 := by
  obtain ⟨hkj, hk0⟩ := Finset.mem_erase.mp hk
  obtain ⟨hk_pos, hk_lt⟩ := mem_relMomentaSet_erase_zero_bounds hk0
  obtain ⟨hj1, hjL⟩ := (mem_targetIndexSet_iff hL K j).mp hj
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_lt : 2 * (j : ℝ) < (L : ℝ) := by exact_mod_cast hjL
  have hθk : 2 * Real.pi * (k : ℝ) / (L : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hLpos).mpr (by nlinarith [Real.pi_pos])⟩
  have hθj : 2 * Real.pi * (j : ℝ) / (L : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hLpos).mpr (by nlinarith [Real.pi_pos])⟩
  have hθ_ne : 2 * Real.pi * (k : ℝ) / (L : ℝ) ≠ 2 * Real.pi * (j : ℝ) / (L : ℝ) := fun heq ↦ by
    have hk_eq : (k : ℝ) = (j : ℝ) :=
      mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ((div_left_inj₀ hLpos.ne').mp heq)
    exact hkj (by exact_mod_cast hk_eq)
  exact sub_ne_zero.mpr (fun heq ↦ hθ_ne (Real.strictAntiOn_cos.injOn hθk hθj heq))

private lemma spinApproxEnergy_ne_freePairEnergy {L : ℕ} (hL : 2 ≤ L) {K : ℤ}
    (hδ0 : 0 < deltaParam L K) {j : ℕ} (hj : j ∈ targetIndexSet L K)
    {k : ℚ} (hk : k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ)) :
    spinApproxEnergy L K j ≠ freePairEnergy L 1 K k := by
  rw [← sub_ne_zero, spinApproxEnergy_sub_freePairEnergy]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hδ0.ne') (cos_sub_cos_ne_zero_of_target hL hj hk)

private lemma tildeEPrime_div_energy_diff_eq_singularKernelT {L : ℕ} (hL : 2 ≤ L) {K : ℤ}
    (hδ0 : 0 < deltaParam L K) {j : ℕ} (hj : j ∈ targetIndexSet L K)
    {k : ℚ} (hk : k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ)) :
    (((wavePacketTildeEPrime L K k / (L : ℝ) : ℝ) : ℂ) /
        ((spinApproxEnergy L K j - freePairEnergy L 1 K k : ℝ) : ℂ)) =
      singularKernelT L j k := by
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hcos := cos_sub_cos_ne_zero_of_target hL hj hk
  rw [singularKernelT_def, ← Complex.ofReal_div]
  congr 1; rw [wavePacketTildeEPrime_def, spinApproxEnergy_sub_freePairEnergy, ← deltaParam_def]
  field_simp [hLne, hδ0.ne', hcos]; ring

private lemma spinApproxEnergyDeriv_div_energy_diff_eq_singularKernelTPrime {L : ℕ} (hL : 2 ≤ L)
    {K : ℤ} (hδ0 : 0 < deltaParam L K) {j : ℕ} (hj : j ∈ targetIndexSet L K)
    {k : ℚ} (hk : k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ)) :
    ((spinApproxEnergyDeriv L K j : ℂ) /
        ((spinApproxEnergy L K j - freePairEnergy L 1 K k : ℝ) : ℂ)) =
      singularKernelTPrime L j k := by
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hcos := cos_sub_cos_ne_zero_of_target hL hj hk
  rw [singularKernelTPrime_def, ← Complex.ofReal_div]
  congr 1; rw [spinApproxEnergyDeriv_def, spinApproxEnergy_sub_freePairEnergy]
  field_simp [hLne, hδ0.ne', hcos]; ring

private lemma sum_Icc_eq_half_add_target {L : ℕ} (hL : 4 ≤ L) (K : ℤ) (G : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card, G j =
      (if Even L ∧ Even K then G (L / 2) else 0) + ∑ j ∈ targetIndexSet L K, G j := by
  rw [targetIndexSet_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (relMomentaSet L K).card)
      (fun j ↦ 2 * j ≠ L), add_comm]
  congr 1
  by_cases hLK : Even L ∧ Even K
  · have hcard : (relMomentaSet L K).card = L / 2 := by
      rw [card_relMomentaSet, ite_eq_left_iff.mpr fun h ↦ absurd hLK.1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hLK.2 h]
    have hfilt : (Finset.Icc 1 (relMomentaSet L K).card).filter (fun j ↦ ¬ 2 * j ≠ L) =
        {L / 2} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, not_not, hcard]
      rcases hLK.1 with ⟨q, rfl⟩; omega
    rw [hfilt, Finset.sum_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hLK h]
  · have hfilt : (Finset.Icc 1 (relMomentaSet L K).card).filter (fun j ↦ ¬ 2 * j ≠ L) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, not_not, iff_false,
        card_relMomentaSet]
      by_cases hLe : Even L
      · have hKodd : ¬ Even K := fun hK ↦ hLK ⟨hLe, hK⟩
        simp only [hLe, hKodd, ↓reduceIte]; rcases hLe with ⟨q, rfl⟩; omega
      · simp only [hLe, ↓reduceIte]
        rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩; omega
    rw [hfilt, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hLK]

private lemma intervalIntegrable_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hf_t : ∀ j ∈ t, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i t))
      (intervalIntegrable_finset_sum_complex t f a b hf_t), ih hf_t]

/-- Private shorthand for the `(j, k)` spectral mode summand in
`\eqref{norm_difsec:main-krooff_2}`. -/
private noncomputable def modeTerm (L : ℕ) (K : ℤ) (c : ℚ → ℂ) (t : ℝ) (j : ℕ) (k : ℚ) : ℂ :=
  c k * (wavePacketGamma L K k : ℂ) *
    (-Complex.I *
      ∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I *
          ((spinOneBodyEigVal L K j - freePairEnergy L 1 K k : ℝ) : ℂ) * (s : ℂ)))

private lemma norm_modeTerm_le (L : ℕ) (K : ℤ) (c : ℚ → ℂ) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) (k : ℚ) :
    ‖modeTerm L K c t j k‖ ≤ ‖c k * (wavePacketGamma L K k : ℂ)‖ * t := by
  dsimp only [modeTerm]
  rw [norm_mul (c k * (wavePacketGamma L K k : ℂ)), norm_mul (-Complex.I),
    norm_neg, Complex.norm_I, one_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_exp_I_le _ ht) (norm_nonneg _)

/-- Private shorthand for the `T' h_K^s` time integral in `\eqref{R_neq_0_terms}`. -/
private noncomputable def intTermTPrime (L : ℕ) (K : ℤ) (c : ℚ → ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  ∫ s in (0 : ℝ)..t,
    Complex.exp (Complex.I * (spinOneBodyEigVal L K j : ℂ) * (s : ℂ)) *
      ∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
        singularKernelTPrime L j k *
          (c k * (wavePacketGamma L K k : ℂ) *
            Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ)))

end Helpers

/-! ### 2. Exact Spectral Representation (`\eqref{exact_f_and_cos_overlap}`) -/

section ExactSpectralFormula

/-- Exact overlap identity `\eqref{exact_f_and_cos_overlap}` in division-free form:
`(λ_{K,j} - E_{K,k}) ⟪f_{K,j}, w_k⟫ = 2 \overline{f_{K,j}(1)} Γ_{K,k}`. -/
theorem inner_spinOneBodyEigVec_cosModeVec_mul_sub {L : ℕ} (hL : 4 ≤ L) {K : ℤ}
    (hδ0 : 0 < deltaParam L K) {j : ℕ} (hj : j ∈ Finset.Icc 1 (relMomentaSet L K).card)
    {k : ℚ} (hk : k ∈ relMomentaSet L K) :
    ((spinOneBodyEigVal L K j : ℂ) - (freePairEnergy L 1 K k : ℂ)) *
        ⟪spinOneBodyEigVec L K j, cosModeVec L k⟫_ℂ =
      2 * starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩) *
        (wavePacketGamma L K k : ℂ) := by
  have hj' := Finset.mem_Icc.mp hj
  have hsymm : ⟪oneBodyHamOp L K (spinOneBodyEigVec L K j), cosModeVec L k⟫_ℂ =
      ⟪spinOneBodyEigVec L K j, oneBodyHamOp L K (cosModeVec L k)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (oneBodyHamOp_isSelfAdjoint L K)]
  have hlhs : ((spinOneBodyEigVal L K j : ℂ) - (freePairEnergy L 1 K k : ℂ)) *
        ⟪spinOneBodyEigVec L K j, cosModeVec L k⟫_ℂ =
      ⟪spinOneBodyEigVec L K j,
        oneBodyHamOp L K (cosModeVec L k) - (freePairEnergy L 1 K k : ℂ) • cosModeVec L k⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, ← hsymm,
      oneBodyHamOp_spinOneBodyEigVec hL hδ0 hj'.1 hj'.2, inner_smul_left,
      Complex.conj_ofReal]; ring
  rw [hlhs, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hterm : ∀ i : Fin (L - 1),
      (oneBodyHamOp L K (cosModeVec L k) -
          (freePairEnergy L 1 K k : ℂ) • cosModeVec L k).ofLp i *
        star (spinOneBodyEigVec L K j).ofLp i =
        (wavePacketGamma L K k : ℂ) * starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp i) *
            (if i.1 = 0 then (1 : ℂ) else 0) +
          (wavePacketGamma L K k : ℂ) * starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp i) *
            ((-1 : ℂ) ^ K * (if i.1 + 1 = L - 1 then 1 else 0)) := fun i ↦ by
    rw [Pi.star_apply, RCLike.star_def]
    change ((oneBodyHamOp L K (cosModeVec L k)).ofLp i -
        (freePairEnergy L 1 K k : ℂ) * (cosModeVec L k).ofLp i) *
      starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp i) = _
    rw [oneBodyHamOp_cosModeVec_sub (by omega) hk i]; ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_add_distrib]
  let i₀ : Fin (L - 1) := ⟨0, by omega⟩
  have h1 : ∑ i : Fin (L - 1),
      (wavePacketGamma L K k : ℂ) * starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp i) *
        (if i.1 = 0 then (1 : ℂ) else 0) =
      (wavePacketGamma L K k : ℂ) * starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp i₀) := by
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ by simp [show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0)])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp [i₀]
  have h2 : ∑ i : Fin (L - 1),
      (wavePacketGamma L K k : ℂ) * starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp i) *
        ((-1 : ℂ) ^ K * (if i.1 + 1 = L - 1 then 1 else 0)) =
      (wavePacketGamma L K k : ℂ) * starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp i₀.rev) *
        (-1 : ℂ) ^ K := by
    have hrev_val : i₀.rev.1 + 1 = L - 1 := by rw [Fin.val_rev]; dsimp [i₀]; omega
    rw [Finset.sum_eq_single i₀.rev
      (fun i _ hi ↦ by
        have hne : i.1 + 1 ≠ L - 1 := fun hl ↦
          hi (Fin.ext (by rw [Fin.val_rev]; dsimp [i₀]; omega))
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ i₀.rev) h)]
    rw [hrev_val]; simp
  have hrev := mem_oneBodySpace_iff_rev.mp
    (spinOneBodyEigVec_mem_oneBodySpace (by omega) hj'.1 hj'.2) i₀
  have hsign : starRingEnd ℂ ((-1 : ℂ) ^ K) * (-1 : ℂ) ^ K = 1 := by
    rw [map_zpow₀, map_neg, map_one, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show K + K = 2 * K by ring, zpow_mul]; norm_num
  rw [h1, h2, hrev, map_mul]
  linear_combination (wavePacketGamma L K k : ℂ) *
    starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp i₀) * hsign

/-- Exact spectral representation `\eqref{norm_difsec:main-krooff_2}` of
`‖Ψ_K^t - Ψ_K^{t,free}‖^2` in division-free integral form (valid uniformly whether
`λ_{K,j} = E_{K,k}` or `λ_{K,j} ≠ E_{K,k}`). -/
theorem norm_sq_wavePacket_diff_eq {L : ℕ} [NeZero L] (hL : 4 ≤ L) {K : ℤ}
    (hδ0 : 0 < deltaParam L K) (c : ℚ → ℂ) (t : ℝ) :
    ‖wavePacketExact L K c t - wavePacketFree L K c t‖ ^ 2 =
      (8 / (L : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
          ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
            ‖∑ k ∈ relMomentaSet L K,
              c k * (wavePacketGamma L K k : ℂ) *
                (-Complex.I *
                  ∫ s in (0 : ℝ)..t,
                    Complex.exp (Complex.I *
                      ((spinOneBodyEigVal L K j - freePairEnergy L 1 K k : ℝ) : ℂ) *
                      (s : ℂ)))‖ ^ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  let fExact : EuclideanSpace ℂ (Fin (L - 1)) :=
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • oneBodyHamOp L K) (wavePacketInitVec L K c)
  let fFree : EuclideanSpace ℂ (Fin (L - 1)) := wavePacketFreeVec L K c t
  have hmem : fExact - fFree ∈ OneBodySpace L K :=
    (OneBodySpace L K).sub_mem
      (exp_oneBodyHamOp_mem_oneBodySpace _ (wavePacketInitVec_mem_oneBodySpace L K c))
      (wavePacketFreeVec_mem_oneBodySpace L K c t)
  rw [wavePacketExact_eq_oneBodyAnsatzMap (by omega), wavePacketFree_eq_oneBodyAnsatzMap,
    ← map_sub, norm_sq_oneBodyAnsatzMap hmem, norm_sq_eq_sum_inner_spinOneBodyEigVec hL hδ0 hmem,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hinner : ⟪spinOneBodyEigVec L K j, fExact - fFree⟫_ℂ =
      ((2 / (L : ℂ)) * Complex.exp (-Complex.I * (spinOneBodyEigVal L K j : ℂ) * (t : ℂ)) *
          starRingEnd ℂ ((spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩)) *
        ∑ k ∈ relMomentaSet L K, modeTerm L K c t j k := by
    rw [inner_sub_right, exp_oneBodyHamOp_inner_spinOneBodyEigVec hL hδ0 hj]
    dsimp only [fFree]
    rw [wavePacketInitVec_def, wavePacketFreeVec_def, inner_sum, inner_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    have hmul :
        Complex.exp (-Complex.I * (spinOneBodyEigVal L K j : ℂ) * (t : ℂ)) *
            (c k / (L : ℂ) * ⟪spinOneBodyEigVec L K j, cosModeVec L k⟫_ℂ) -
          c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (t : ℂ)) / (L : ℂ) *
            ⟪spinOneBodyEigVec L K j, cosModeVec L k⟫_ℂ =
        (c k / (L : ℂ)) *
          ((Complex.exp (-Complex.I * (spinOneBodyEigVal L K j : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (t : ℂ))) *
            ⟪spinOneBodyEigVec L K j, cosModeVec L k⟫_ℂ) := by ring
    rw [hmul, exp_sub_exp_mul_eq_integral (inner_spinOneBodyEigVec_cosModeVec_mul_sub hL hδ0 hj hk)]
    dsimp only [modeTerm]; field_simp [hLne]
  rw [hinner, norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_natCast,
    norm_exp_neg_I_mul_mul, RCLike.norm_conj, mul_one, mul_pow, mul_pow, div_pow]
  have hcoef : 2 * (L : ℝ) * (2 ^ 2 / (L : ℝ) ^ 2) = 8 / (L : ℝ) := by
    field_simp [hLpos.ne']; norm_num
  rw [← mul_assoc, ← mul_assoc, hcoef, mul_assoc]; rfl

end ExactSpectralFormula

/-! ### 3. Private Remainder Bounds (`R_0`, `R_{L/2}`, `R_{≠0}`) -/

section RemainderBounds

/-- Bound `\eqref{eq:R0boundfinal}` on the `k = 0` contribution `R_0(t)`. -/
private lemma bound_R0 {L : ℕ} [NeZero L] (hL : 4 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K)
    {c : ℚ → ℂ} (hnorm : ‖wavePacketInit L K c‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (8 / (L : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
          ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
            ‖if (0 : ℚ) ∈ relMomentaSet L K then modeTerm L K c t j 0 else 0‖ ^ 2 ≤
      2 * Real.pi ^ 4 * (K : ℝ) ^ 4 * t ^ 2 / (L : ℝ) ^ 5 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hK : Even K
  · have h0mem : (0 : ℚ) ∈ relMomentaSet L K := (zero_mem_relMomentaSet_iff' (by omega) K).mpr hK
    have hc0 : ‖c 0‖ ≤ 1 := norm_zero_mode_le_one_of_norm_eq_one (by omega) hK hnorm
    have hΓ0 : |wavePacketGamma L K 0| ≤ Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) := by
      rw [wavePacketGamma_def]
      simp only [Rat.cast_zero, mul_zero, zero_div, Real.cos_zero]
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)), neg_sub]
      calc 1 - Real.cos (Real.pi * (K : ℝ) / (L : ℝ))
          ≤ (Real.pi * (K : ℝ) / (L : ℝ)) ^ 2 / 2 := one_sub_cos_le_half_sq _
        _ = Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) := by ring
    have hterm_le : ∀ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
        ‖modeTerm L K c t j 0‖ ^ 2 ≤
          (Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) * t) ^ 2 := fun j _ ↦ by
      have h1 : ‖modeTerm L K c t j 0‖ ≤ Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) * t := by
        refine (norm_modeTerm_le L K c ht j 0).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖c 0‖ * |wavePacketGamma L K 0| * t
            ≤ 1 * (Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2)) * t :=
              mul_le_mul_of_nonneg_right (mul_le_mul hc0 hΓ0 (abs_nonneg _) zero_le_one) ht
          _ = Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) * t := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsum_le :
        ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
          ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
            ‖if (0 : ℚ) ∈ relMomentaSet L K then modeTerm L K c t j 0 else 0‖ ^ 2 ≤
        (Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) * t) ^ 2 := by
      calc _ ≤ ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
              ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
                (Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) * t) ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ by
              simp only [h0mem, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (hterm_le j hj) (sq_nonneg _)
        _ = (∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
              ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2) *
            (Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) * t) ^ 2 := (Finset.sum_mul ..).symm
        _ ≤ 1 * (Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) * t) ^ 2 :=
            mul_le_mul_of_nonneg_right (sum_abs_spinOneBodyEigVec_zero_sq_le_one hL hδ0)
              (sq_nonneg _)
        _ = _ := one_mul _
    calc (8 / (L : ℝ)) * _
        ≤ (8 / (L : ℝ)) * (Real.pi ^ 2 * (K : ℝ) ^ 2 / (2 * (L : ℝ) ^ 2) * t) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * Real.pi ^ 4 * (K : ℝ) ^ 4 * t ^ 2 / (L : ℝ) ^ 5 := by field_simp [hLpos.ne']; ring
  · have h0not : (0 : ℚ) ∉ relMomentaSet L K :=
      fun h ↦ hK ((zero_mem_relMomentaSet_iff' (by omega) K).mp h)
    simp only [h0not, ↓reduceIte, norm_zero, sq, mul_zero, Finset.sum_const_zero]
    positivity

/-- Bound `\eqref{eq:RL/2finalbound}` on the highest-mode contribution `R_{L/2}(t)`. -/
private lemma bound_RLhalf {L : ℕ} [NeZero L] (hL : 4 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K)
    {c : ℚ → ℂ} {ε : ℝ} (hε : WavePacketAssumptions L K c ε) {t : ℝ} (ht : 0 ≤ t) :
    (if Even L ∧ Even K then
      (8 / (L : ℝ)) * ‖(spinOneBodyEigVec L K (L / 2)).ofLp ⟨0, by omega⟩‖ ^ 2 *
        ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t (L / 2) k‖ ^ 2
    else 0) ≤ 64 * Real.pi ^ 2 * t ^ 2 * ε ^ 4 / (L : ℝ) ^ 3 := by
  obtain ⟨_, hΓ, _⟩ := (wavePacketAssumptions_def L K c ε).mp hε
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  by_cases hLK : Even L ∧ Even K
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hLK h]
    have hvec : ‖(spinOneBodyEigVec L K (L / 2)).ofLp ⟨0, by omega⟩‖ ^ 2 ≤
        8 * Real.pi ^ 2 / (L : ℝ) ^ 3 := by
      have hb := abs_spinOneBodyEigVec_last_zero hL hLK.1 hLK.2 hδ0
      have hsq : ‖(spinOneBodyEigVec L K (L / 2)).ofLp ⟨0, by omega⟩‖ ^ 2 ≤
          Real.pi ^ 2 / ((L : ℝ) - 1) ^ 3 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
        rw [div_pow, ← Real.rpow_natCast (((L : ℝ) - 1) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul hL1pos.le] at h
        simpa [show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast] using h
      have hLcmp : (L : ℝ) ^ 3 ≤ 8 * ((L : ℝ) - 1) ^ 3 := by
        have h2 : (L : ℝ) ≤ 2 * ((L : ℝ) - 1) := by
          have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
        have h3 := pow_le_pow_left₀ hLpos.le h2 3
        linarith [show (2 * ((L : ℝ) - 1)) ^ 3 = 8 * ((L : ℝ) - 1) ^ 3 by ring]
      exact hsq.trans (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg Real.pi])
    have hsum_le :
        ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t (L / 2) k‖ ^ 2 ≤
          (L : ℝ) * t ^ 2 * ε ^ 4 := by
      have htri :
          ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t (L / 2) k‖ ≤
            ∑ k ∈ (relMomentaSet L K).erase 0, ‖c k * (wavePacketGamma L K k : ℂ)‖ * t :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_modeTerm_le L K c ht (L / 2) k)
      have hcs :
          (∑ k ∈ (relMomentaSet L K).erase 0, ‖c k * (wavePacketGamma L K k : ℂ)‖ * t) ^ 2 ≤
          (∑ k ∈ (relMomentaSet L K).erase 0, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2) *
            ((((relMomentaSet L K).erase 0).card : ℝ) * t ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq ((relMomentaSet L K).erase 0)
          (fun k ↦ ‖c k * (wavePacketGamma L K k : ℂ)‖) (fun _ ↦ t)
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      have hsub :
          ∑ k ∈ (relMomentaSet L K).erase 0, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 ≤ ε ^ 4 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
          (fun _ _ _ ↦ sq_nonneg _)).trans hΓ
      have hcard : (((relMomentaSet L K).erase 0).card : ℝ) ≤ (L : ℝ) := by
        have h1 : ((relMomentaSet L K).erase 0).card ≤ (relMomentaSet L K).card :=
          Finset.card_erase_le
        have h2 : (relMomentaSet L K).card ≤ L := by rw [card_relMomentaSet]; split_ifs <;> omega
        exact_mod_cast h1.trans h2
      calc _ ≤ (∑ k ∈ (relMomentaSet L K).erase 0, ‖c k * (wavePacketGamma L K k : ℂ)‖ * t) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ k ∈ (relMomentaSet L K).erase 0, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2) *
              ((((relMomentaSet L K).erase 0).card : ℝ) * t ^ 2) := hcs
        _ ≤ ε ^ 4 * ((L : ℝ) * t ^ 2) :=
            mul_le_mul hsub (mul_le_mul_of_nonneg_right hcard (sq_nonneg t)) (by positivity)
              (by positivity)
        _ = (L : ℝ) * t ^ 2 * ε ^ 4 := by ring
    calc (8 / (L : ℝ)) * ‖(spinOneBodyEigVec L K (L / 2)).ofLp ⟨0, by omega⟩‖ ^ 2 * _
        ≤ (8 / (L : ℝ)) * (8 * Real.pi ^ 2 / (L : ℝ) ^ 3) * ((L : ℝ) * t ^ 2 * ε ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvec (by positivity)) hsum_le (sq_nonneg _)
            (by positivity)
      _ = 64 * Real.pi ^ 2 * t ^ 2 * ε ^ 4 / (L : ℝ) ^ 3 := by field_simp [hLpos.ne']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hLK]; positivity

/-- Bochner-integral Minkowski bound `\eqref{eq:Rneq0lasttermbound}` on the `T' h_K^s` term. -/
private lemma bound_Rneq0_integral {L : ℕ} (hL : 4 ≤ L) (K : ℤ) (c : ℚ → ℂ) {ε : ℝ}
    (hΓ : ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 ≤ ε ^ 4)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ targetIndexSet L K, ‖intTermTPrime L K c t j‖ ^ 2 ≤
      (2 * Real.sqrt 2 * Real.pi) ^ 2 * t ^ 2 * ε ^ 4 := by
  let hVec : ℝ → EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0} := fun s ↦
    WithLp.toLp 2 fun k ↦
      c k.1 * (wavePacketGamma L K k.1 : ℂ) *
        Complex.exp (-Complex.I * (freePairEnergy L 1 K k.1 : ℂ) * (s : ℂ))
  let v : ℝ → EuclideanSpace ℂ {j // j ∈ targetIndexSet L K} := fun s ↦
    WithLp.toLp 2 fun j ↦
      Complex.exp (Complex.I * (spinOneBodyEigVal L K j.1 : ℂ) * (s : ℂ)) *
        (singularOpTPrime L K (hVec s)).ofLp j
  have hv_apply : ∀ (s : ℝ) (j : {j // j ∈ targetIndexSet L K}),
      (v s).ofLp j =
        Complex.exp (Complex.I * (spinOneBodyEigVal L K j.1 : ℂ) * (s : ℂ)) *
          ∑ k ∈ ((relMomentaSet L K).erase 0).erase (j.1 : ℚ),
            singularKernelTPrime L j.1 k *
              (c k * (wavePacketGamma L K k : ℂ) *
                Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))) := fun s j ↦ by
    change Complex.exp _ * (singularOpTPrime L K (hVec s)).ofLp j = _
    congr 1; rw [singularOpTPrime_def, WithLp.ofLp_toLp]
    refine Finset.sum_bij (fun (k : {k // k ∈ (relMomentaSet L K).erase 0}) _ ↦ k.1)
      (fun k hk ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hk).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hv_cont : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    have hcoord : (fun s : ℝ ↦
        Complex.exp (Complex.I * (spinOneBodyEigVal L K j.1 : ℂ) * (s : ℂ)) *
          (singularOpTPrime L K (hVec s)).ofLp j) = fun s : ℝ ↦
        Complex.exp (Complex.I * (spinOneBodyEigVal L K j.1 : ℂ) * (s : ℂ)) *
          ∑ k ∈ ((relMomentaSet L K).erase 0).erase (j.1 : ℚ),
            singularKernelTPrime L j.1 k *
              (c k * (wavePacketGamma L K k : ℂ) *
                Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))) :=
      funext fun s ↦ hv_apply s j
    rw [hcoord]
    fun_prop
  have hproj : ∀ j : {j // j ∈ targetIndexSet L K},
      (∫ s in (0 : ℝ)..t, v s).ofLp j = ∫ s in (0 : ℝ)..t, (v s).ofLp j := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) j).intervalIntegral_comp_comm
      (hv_cont.intervalIntegrable 0 t)).symm
  have hnorm_v : ∀ s : ℝ, ‖v s‖ ≤ (2 * Real.sqrt 2 * Real.pi) * ε ^ 2 := fun s ↦ by
    have hsq_v : ‖v s‖ ^ 2 ≤ ((2 * Real.sqrt 2 * Real.pi) * ε ^ 2) ^ 2 := by
      have hv_eq : ‖v s‖ ^ 2 = ∑ j : {j // j ∈ targetIndexSet L K},
          ‖(singularOpTPrime L K (hVec s)).ofLp j‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖Complex.exp _ * _‖ ^ 2 = _
        rw [norm_mul, norm_exp_I_mul_mul, one_mul]
      have hh_le : ∑ k : {k // k ∈ (relMomentaSet L K).erase 0}, ‖(hVec s).ofLp k‖ ^ 2 ≤ ε ^ 4 := by
        have heq : ∑ k : {k // k ∈ (relMomentaSet L K).erase 0}, ‖(hVec s).ofLp k‖ ^ 2 =
            ∑ k ∈ (relMomentaSet L K).erase 0, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 := by
          rw [← Finset.sum_coe_sort ((relMomentaSet L K).erase 0)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change ‖c k.1 * (wavePacketGamma L K k.1 : ℂ) * Complex.exp _‖ ^ 2 = _
          rw [norm_mul, norm_exp_neg_I_mul_mul, mul_one]
        rw [heq]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
          (fun _ _ _ ↦ sq_nonneg _)).trans hΓ
      rw [hv_eq, mul_pow, show (ε ^ 2) ^ 2 = ε ^ 4 by ring]
      exact (sum_norm_singularOpTPrime_apply_sq_le (by omega) K (hVec s)).trans
        (mul_le_mul_of_nonneg_left hh_le (sq_nonneg _))
    exact le_of_sq_le_sq hsq_v (by positivity)
  have hint_norm : ‖∫ s in (0 : ℝ)..t, v s‖ ≤ (2 * Real.sqrt 2 * Real.pi) * ε ^ 2 * t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := (2 * Real.sqrt 2 * Real.pi) * ε ^ 2) (f := v) (fun s _ ↦ hnorm_v s)
    simpa [sub_zero, abs_of_nonneg ht] using h
  have hsum_eq : ∑ j ∈ targetIndexSet L K, ‖intTermTPrime L K c t j‖ ^ 2 =
      ‖∫ s in (0 : ℝ)..t, v s‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_coe_sort (targetIndexSet L K)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hproj j]; congr 2
    exact intervalIntegral.integral_congr fun s _ ↦ (hv_apply s j).symm
  rw [hsum_eq]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hint_norm 2
  linarith [show ((2 * Real.sqrt 2 * Real.pi) * ε ^ 2 * t) ^ 2 =
    (2 * Real.sqrt 2 * Real.pi) ^ 2 * t ^ 2 * ε ^ 4 by ring]

/-- Bound `\eqref{eq:Rneq0finalbound}` on the bulk `k ≠ 0, j ≠ L/2` contribution `R_{≠0}(t)`. -/
private lemma bound_Rneq0 (K : ℤ) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧ 4 ≤ L₀ ∧
      ∀ {L : ℕ} [NeZero L], L₀ ≤ L → (hL : 4 ≤ L) →
        0 < deltaParam L K ∧
        ∀ {ε : ℝ}, 0 < ε → ∀ (c : ℚ → ℂ), WavePacketAssumptions L K c ε →
          ∀ {t : ℝ}, 0 ≤ t →
            (8 / (L : ℝ)) *
              ∑ j ∈ targetIndexSet L K,
                ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
                  ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k‖ ^ 2 ≤
              C * (t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2 + ε ^ 2) := by
  obtain ⟨C_cmp, L₁, hL₁, hC_cmp, hprop37⟩ := prop_eigenvalue_comparison_spin K
  obtain ⟨C_eig, L₂, hL₂, hC_eig, heig⟩ := abs_spinOneBodyEigVec_le K
  let Ksing : ℝ := (2 * Real.sqrt 2 * Real.pi) ^ 2
  let B : ℝ := (128 / 3) * C_eig ^ 2
  let C : ℝ := B * max (1 + C_cmp ^ 2 * Ksing) (2 * Ksing)
  let L₀ : ℕ := max L₁ L₂
  have hKsing_pos : 0 < Ksing := by dsimp [Ksing]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hC_pos : 0 < C := by
    dsimp [C]; exact mul_pos hB_pos (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  refine ⟨C, L₀, hC_pos, le_trans hL₁ (le_max_left _ _), fun {L} _ hLge hL ↦ ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hLge
  have hL2 : L₂ ≤ L := le_trans (le_max_right _ _) hLge
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  obtain ⟨hδ0, hcmp⟩ := hprop37 hL1
  refine ⟨hδ0, fun {ε} hεpos c hε {t} ht ↦ ?_⟩
  obtain ⟨_, hΓ, hE'⟩ := (wavePacketAssumptions_def L K c ε).mp hε
  let gfn : ℝ → ℚ → ℂ := fun τ k ↦
    c k * (wavePacketGamma L K k : ℂ) *
      Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (τ : ℂ)) /
      ((wavePacketTildeEPrime L K k / (L : ℝ) : ℝ) : ℂ)
  -- Pointwise 4-term decomposition (`\eqref{eq:Rneq0}`–`\eqref{R_neq_0_terms}`) for each `j`.
  have hsplit_j : ∀ j ∈ targetIndexSet L K,
      ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k‖ ^ 2 ≤
      4 * ((if (j : ℚ) ∈ (relMomentaSet L K).erase 0 then
              ‖c j * (wavePacketGamma L K j : ℂ)‖ ^ 2 * t ^ 2 else 0) +
        ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
          singularKernelT L j k * gfn 0 k‖ ^ 2 +
        ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
          singularKernelT L j k * gfn t k‖ ^ 2 +
        C_cmp ^ 2 * ‖intTermTPrime L K c t j‖ ^ 2) := by
    intro j hj
    obtain ⟨hderiv_pos, _, hratio_le⟩ := hcmp j hj
    let a₁ : ℂ := if (j : ℚ) ∈ (relMomentaSet L K).erase 0 then modeTerm L K c t j j else 0
    let a₂ : ℂ := ∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
      singularKernelT L j k * gfn 0 k
    let a₃ : ℂ := -Complex.exp (Complex.I * (spinOneBodyEigVal L K j : ℂ) * (t : ℂ)) *
      ∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ), singularKernelT L j k * gfn t k
    let a₄ : ℂ := Complex.I *
      (((spinOneBodyEigVal L K j - spinApproxEnergy L K j) / spinApproxEnergyDeriv L K j : ℝ) : ℂ) *
      intTermTPrime L K c t j
    have hsum_eq :
        ∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k = a₁ + a₂ + a₃ + a₄ := by
      have herase :
          ∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k =
            a₁ + ∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ), modeTerm L K c t j k := by
        by_cases hjmem : (j : ℚ) ∈ (relMomentaSet L K).erase 0
        · dsimp only [a₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjmem h]
          exact (Finset.add_sum_erase _ _ hjmem).symm
        · dsimp only [a₁]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjmem, zero_add,
            Finset.erase_eq_of_notMem hjmem]
      rw [herase, show a₁ + a₂ + a₃ + a₄ = a₁ + ((a₂ + a₃) + a₄) by ring]; congr 1
      have hterm_split :
          ∀ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
            modeTerm L K c t j k =
            (singularKernelT L j k * gfn 0 k +
              -Complex.exp (Complex.I * (spinOneBodyEigVal L K j : ℂ) * (t : ℂ)) *
                (singularKernelT L j k * gfn t k)) +
            Complex.I *
              (((spinOneBodyEigVal L K j - spinApproxEnergy L K j) /
                spinApproxEnergyDeriv L K j : ℝ) : ℂ) *
              ∫ s in (0 : ℝ)..t,
                Complex.exp (Complex.I * (spinOneBodyEigVal L K j : ℂ) * (s : ℂ)) *
                  (singularKernelTPrime L j k *
                    (c k * (wavePacketGamma L K k : ℂ) *
                      Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ)))) := by
        intro k hk
        have hk0 : k ∈ (relMomentaSet L K).erase 0 := (Finset.mem_erase.mp hk).2
        have hne := spinApproxEnergy_ne_freePairEnergy (by omega) hδ0 hj hk
        have hE'k_ne : ((wavePacketTildeEPrime L K k / (L : ℝ) : ℝ) : ℂ) ≠ 0 := by
          have := wavePacketTildeEPrime_pos (by omega) hδ0 hk0
          exact_mod_cast (div_pos this hLpos).ne'
        have hE'j_ne : (spinApproxEnergyDeriv L K j : ℂ) ≠ 0 := by exact_mod_cast hderiv_pos.ne'
        have hT := tildeEPrime_div_energy_diff_eq_singularKernelT (by omega) hδ0 hj hk
        have hT' :=
          spinApproxEnergyDeriv_div_energy_diff_eq_singularKernelTPrime (by omega) hδ0 hj hk
        dsimp only [modeTerm]; rw [neg_I_integral_exp_split hne, mul_add]
        congr 1
        · dsimp only [gfn]
          rw [← hT, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
          have hexp_fac :
              Complex.exp (Complex.I *
                ((spinOneBodyEigVal L K j - freePairEnergy L 1 K k : ℝ) : ℂ) * (t : ℂ)) =
              Complex.exp (Complex.I * (spinOneBodyEigVal L K j : ℂ) * (t : ℂ)) *
                Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (t : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp_fac]; field_simp [hE'k_ne]; ring
        · have hint_pull :
              ∫ s in (0 : ℝ)..t,
                Complex.exp (Complex.I * (spinOneBodyEigVal L K j : ℂ) * (s : ℂ)) *
                  (singularKernelTPrime L j k *
                    (c k * (wavePacketGamma L K k : ℂ) *
                      Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ)))) =
              singularKernelTPrime L j k * (c k * (wavePacketGamma L K k : ℂ)) *
                ∫ s in (0 : ℝ)..t,
                  Complex.exp (Complex.I *
                    ((spinOneBodyEigVal L K j - freePairEnergy L 1 K k : ℝ) : ℂ) * (s : ℂ)) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            have hexp_s :
                Complex.exp (Complex.I *
                  ((spinOneBodyEigVal L K j - freePairEnergy L 1 K k : ℝ) : ℂ) * (s : ℂ)) =
                Complex.exp (Complex.I * (spinOneBodyEigVal L K j : ℂ) * (s : ℂ)) *
                  Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [hexp_s]; ring
          rw [hint_pull, ← hT', Complex.ofReal_div]
          field_simp [hE'j_ne]
      rw [Finset.sum_congr rfl hterm_split, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1; dsimp only [a₄, intTermTPrime]; congr 1
      rw [← intervalIntegral_finset_sum_complex]
      · refine intervalIntegral.integral_congr fun s _ ↦ (Finset.mul_sum ..).symm
      · intro k _
        have hcont : Continuous (fun s : ℝ ↦
            Complex.exp (Complex.I * (spinOneBodyEigVal L K j : ℂ) * (s : ℂ)) *
              (singularKernelTPrime L j k *
                (c k * (wavePacketGamma L K k : ℂ) *
                  Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))))) := by
          fun_prop
        exact hcont.intervalIntegrable 0 t
    have ha₁ : ‖a₁‖ ^ 2 ≤ if (j : ℚ) ∈ (relMomentaSet L K).erase 0 then
        ‖c j * (wavePacketGamma L K j : ℂ)‖ ^ 2 * t ^ 2 else 0 := by
      dsimp only [a₁]; split_ifs
      · simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_modeTerm_le L K c ht j j) 2
      · simp
    have ha₃ : ‖a₃‖ ^ 2 = ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
        singularKernelT L j k * gfn t k‖ ^ 2 := by
      dsimp only [a₃]; rw [norm_mul, norm_neg, norm_exp_I_mul_mul, one_mul]
    have ha₄ : ‖a₄‖ ^ 2 ≤ C_cmp ^ 2 * ‖intTermTPrime L K c t j‖ ^ 2 := by
      dsimp only [a₄]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hratio_le 2) (sq_nonneg _)
    rw [hsum_eq]; linarith [norm_add4_sq_le_four a₁ a₂ a₃ a₄]
  -- Uniform boundary eigenvector factor `(8 / L) |f_{K,j}(1)|^2 ≤ (32 / 3) C_eig^2 / L^2`.
  have hvec_le : ∀ j ∈ targetIndexSet L K,
      (8 / (L : ℝ)) * ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 ≤
        (32 / 3) * C_eig ^ 2 / (L : ℝ) ^ 2 := fun j hj ↦ by
    have hj_icc : j ∈ Finset.Icc 1 (relMomentaSet L K).card := by
      rw [targetIndexSet_def, Finset.mem_filter] at hj; exact hj.1
    have hb := heig hL2 j hj_icc ⟨0, by omega⟩
    have hsq : ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 ≤
        C_eig ^ 2 / ((L : ℝ) - 1) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
      rwa [div_pow, Real.sq_sqrt hL1pos.le] at h
    have hLcmp : 3 * (L : ℝ) ≤ 4 * ((L : ℝ) - 1) := by
      have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
    have hinv : 1 / ((L : ℝ) - 1) ≤ (4 / 3) / (L : ℝ) := by
      rw [div_le_div_iff₀ hL1pos hLpos]; linarith
    calc (8 / (L : ℝ)) * ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2
        ≤ (8 / (L : ℝ)) * (C_eig ^ 2 * (1 / ((L : ℝ) - 1))) := by
          rw [mul_one_div]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (8 / (L : ℝ)) * (C_eig ^ 2 * ((4 / 3) / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)) (by positivity)
      _ = (32 / 3) * C_eig ^ 2 / (L : ℝ) ^ 2 := by ring
  -- Sum the 4 terms over `j ∈ targetIndexSet L K`.
  have hsum_diag :
      ∑ j ∈ targetIndexSet L K,
        (if (j : ℚ) ∈ (relMomentaSet L K).erase 0 then
          ‖c j * (wavePacketGamma L K j : ℂ)‖ ^ 2 * t ^ 2 else 0) ≤ t ^ 2 * ε ^ 4 := by
    rw [← Finset.sum_filter]
    let filt : Finset ℕ :=
      (targetIndexSet L K).filter (fun j : ℕ ↦ (j : ℚ) ∈ (relMomentaSet L K).erase 0)
    have himg :
        ∑ j ∈ filt, ‖c j * (wavePacketGamma L K j : ℂ)‖ ^ 2 * t ^ 2 =
        ∑ k ∈ filt.image (fun j : ℕ ↦ (j : ℚ)),
          ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 * t ^ 2 :=
      (Finset.sum_image (g := fun j : ℕ ↦ (j : ℚ))
        (f := fun k : ℚ ↦ ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 * t ^ 2)
        (fun _ _ _ _ h ↦ Nat.cast_injective h)).symm
    change ∑ j ∈ filt, _ ≤ _
    rw [himg, ← Finset.sum_mul]
    have hsub : filt.image (fun j : ℕ ↦ (j : ℚ)) ⊆ relMomentaSet L K := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact Finset.erase_subset 0 _ (Finset.mem_filter.mp hj).2
    calc _ ≤ (∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2) * t ^ 2 :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ ≤ ε ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right hΓ (sq_nonneg _)
      _ = t ^ 2 * ε ^ 4 := mul_comm _ _
  have hsum_gfn : ∀ τ : ℝ,
      ∑ k ∈ (relMomentaSet L K).erase 0, ‖gfn τ k‖ ^ 2 ≤ (L : ℝ) ^ 2 * ε ^ 2 := fun τ ↦ by
    have heq : ∑ k ∈ (relMomentaSet L K).erase 0, ‖gfn τ k‖ ^ 2 =
        (L : ℝ) ^ 2 * ∑ k ∈ (relMomentaSet L K).erase 0,
          ‖c k * ((wavePacketGamma L K k / wavePacketTildeEPrime L K k : ℝ) : ℂ)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hE'pos := wavePacketTildeEPrime_pos (by omega) hδ0 hk
      dsimp only [gfn]
      rw [norm_div, norm_mul, norm_exp_neg_I_mul_mul, mul_one, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hE'pos hLpos),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hE'pos, div_pow,
        mul_pow, mul_pow, div_pow, div_pow]
      field_simp [hLpos.ne', hE'pos.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_left hE' (sq_nonneg _)
  have hsum_T : ∀ τ : ℝ,
      ∑ j ∈ targetIndexSet L K,
        ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
          singularKernelT L j k * gfn τ k‖ ^ 2 ≤ Ksing * ((L : ℝ) ^ 2 * ε ^ 2) := fun τ ↦ by
    simp_rw [singularKernelT_def]
    exact (sum_norm_singularOpT_sq_le (by omega : 2 ≤ L) K (gfn τ)).trans
      (mul_le_mul_of_nonneg_left (hsum_gfn τ) hKsing_pos.le)
  have hsum_int :
      ∑ j ∈ targetIndexSet L K, C_cmp ^ 2 * ‖intTermTPrime L K c t j‖ ^ 2 ≤
        C_cmp ^ 2 * (Ksing * t ^ 2 * ε ^ 4) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (bound_Rneq0_integral hL K c hΓ ht) (sq_nonneg _)
  -- Assemble the full `R_{≠0}` bound.
  have hmain :
      (8 / (L : ℝ)) *
        ∑ j ∈ targetIndexSet L K,
          ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
            ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k‖ ^ 2 ≤
      (B / (L : ℝ) ^ 2) *
        ((1 + C_cmp ^ 2 * Ksing) * (t ^ 2 * ε ^ 4) + 2 * Ksing * ((L : ℝ) ^ 2 * ε ^ 2)) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ targetIndexSet L K,
            (8 / (L : ℝ)) * (‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 * _)
        ≤ ∑ j ∈ targetIndexSet L K,
            ((32 / 3) * C_eig ^ 2 / (L : ℝ) ^ 2) *
              (4 * ((if (j : ℚ) ∈ (relMomentaSet L K).erase 0 then
                  ‖c j * (wavePacketGamma L K j : ℂ)‖ ^ 2 * t ^ 2 else 0) +
                ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
                  singularKernelT L j k * gfn 0 k‖ ^ 2 +
                ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
                  singularKernelT L j k * gfn t k‖ ^ 2 +
                C_cmp ^ 2 * ‖intTermTPrime L K c t j‖ ^ 2)) :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [← mul_assoc]
            exact mul_le_mul (hvec_le j hj) (hsplit_j j hj) (sq_nonneg _) (by positivity)
      _ = (B / (L : ℝ) ^ 2) *
            ((∑ j ∈ targetIndexSet L K,
                if (j : ℚ) ∈ (relMomentaSet L K).erase 0 then
                  ‖c j * (wavePacketGamma L K j : ℂ)‖ ^ 2 * t ^ 2 else 0) +
              (∑ j ∈ targetIndexSet L K,
                ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
                  singularKernelT L j k * gfn 0 k‖ ^ 2) +
              (∑ j ∈ targetIndexSet L K,
                ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
                  singularKernelT L j k * gfn t k‖ ^ 2) +
              (∑ j ∈ targetIndexSet L K, C_cmp ^ 2 * ‖intTermTPrime L K c t j‖ ^ 2)) := by
          simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [B]; ring
      _ ≤ (B / (L : ℝ) ^ 2) *
            ((1 + C_cmp ^ 2 * Ksing) * (t ^ 2 * ε ^ 4) + 2 * Ksing * ((L : ℝ) ^ 2 * ε ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [hsum_diag, hsum_T 0, hsum_T t, hsum_int]) (by positivity)
  have hrew :
      (B / (L : ℝ) ^ 2) *
        ((1 + C_cmp ^ 2 * Ksing) * (t ^ 2 * ε ^ 4) + 2 * Ksing * ((L : ℝ) ^ 2 * ε ^ 2)) =
      B * (1 + C_cmp ^ 2 * Ksing) * (t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2) +
        B * (2 * Ksing) * ε ^ 2 := by
    field_simp [hLpos.ne']
  refine hmain.trans ?_
  rw [hrew]
  have hm1 : B * (1 + C_cmp ^ 2 * Ksing) ≤ C :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hB_pos.le
  have hm2 : B * (2 * Ksing) ≤ C :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hB_pos.le
  have h1 : B * (1 + C_cmp ^ 2 * Ksing) * (t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2) ≤
      C * (t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hm1 (by positivity)
  have h2 : B * (2 * Ksing) * ε ^ 2 ≤ C * ε ^ 2 :=
    mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
  linarith

end RemainderBounds

/-! ### 4. Remark 1.1(a), Theorem 1, and Remark 1.1(b) -/

section MainResults

/-- **Remark 1.1(a) (`\eqref{norm_diff_final}`)**: explicit estimate of the wave-packet
approximation error with the `t^2 / L^5` zero-mode remainder kept explicit and with both `C` and
`L₀` depending only on `K`. -/
theorem remark_1_1_a (K : ℤ) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧ 4 ≤ L₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ {L : ℕ} [NeZero L], L₀ ≤ L →
        ∀ (c : ℚ → ℂ), WavePacketAssumptions L K c ε →
          ∀ {t : ℝ}, 0 ≤ t →
            ‖wavePacketExact L K c t - wavePacketFree L K c t‖ ^ 2 ≤
              C * (t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2 + t ^ 2 / (L : ℝ) ^ 5 + ε ^ 2) := by
  obtain ⟨C_neq, L₀, hC_neq, hL₀, hRneq⟩ := bound_Rneq0 K
  let C : ℝ := max (2 * (64 * Real.pi ^ 2 + C_neq)) (4 * Real.pi ^ 4 * (K : ℝ) ^ 4 + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, L₀, hC_pos, hL₀, fun {ε} hεpos {L} _ hLge c hε {t} ht ↦ ?_⟩
  have hL : 4 ≤ L := le_trans hL₀ hLge
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hnorm, _, _⟩ := (wavePacketAssumptions_def L K c ε).mp hε
  obtain ⟨hδ0, hneq_bound⟩ := hRneq hLge hL
  have hsplit :
      ‖wavePacketExact L K c t - wavePacketFree L K c t‖ ^ 2 ≤
        2 * ((8 / (L : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
            ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
              ‖if (0 : ℚ) ∈ relMomentaSet L K then modeTerm L K c t j 0 else 0‖ ^ 2) +
        2 * ((8 / (L : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
            ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
              ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k‖ ^ 2) := by
    have hterm_j : ∀ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
        ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
          ‖∑ k ∈ relMomentaSet L K, modeTerm L K c t j k‖ ^ 2 ≤
        2 * (‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
          ‖if (0 : ℚ) ∈ relMomentaSet L K then modeTerm L K c t j 0 else 0‖ ^ 2) +
        2 * (‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
          ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k‖ ^ 2) := fun j _ ↦ by
      have hsum0 :
          ∑ k ∈ relMomentaSet L K, modeTerm L K c t j k =
          (if (0 : ℚ) ∈ relMomentaSet L K then modeTerm L K c t j 0 else 0) +
          ∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k := by
        by_cases h0 : (0 : ℚ) ∈ relMomentaSet L K
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
          exact (Finset.add_sum_erase _ _ h0).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_add, Finset.erase_eq_of_notMem h0]
      rw [hsum0]
      have h2 := norm_add_sq_le_two
        (if (0 : ℚ) ∈ relMomentaSet L K then modeTerm L K c t j 0 else 0)
        (∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k)
      have hmul := mul_le_mul_of_nonneg_left h2
        (sq_nonneg ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖)
      linarith
    have hparseval : ‖wavePacketExact L K c t - wavePacketFree L K c t‖ ^ 2 =
        (8 / (L : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
            ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
              ‖∑ k ∈ relMomentaSet L K, modeTerm L K c t j k‖ ^ 2 :=
      norm_sq_wavePacket_diff_eq hL hδ0 c t
    rw [hparseval]
    calc (8 / (L : ℝ)) * _
        ≤ (8 / (L : ℝ)) * ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
            (2 * (‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
              ‖if (0 : ℚ) ∈ relMomentaSet L K then modeTerm L K c t j 0 else 0‖ ^ 2) +
            2 * (‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
              ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_j) (by positivity)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hR0 := bound_R0 hL hδ0 hnorm ht
  have hRLh := bound_RLhalf hL hδ0 hε ht
  have hRneq' := hneq_bound hεpos c hε ht
  have hsplit2 := sum_Icc_eq_half_add_target hL K fun j ↦
    ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 *
      ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t j k‖ ^ 2
  have hL3_le_L2 : t ^ 2 * ε ^ 4 / (L : ℝ) ^ 3 ≤ t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3) (by positivity)
  have hmul_half :
      (8 / (L : ℝ)) *
        (if Even L ∧ Even K then
          ‖(spinOneBodyEigVec L K (L / 2)).ofLp ⟨0, by omega⟩‖ ^ 2 *
            ‖∑ k ∈ (relMomentaSet L K).erase 0, modeTerm L K c t (L / 2) k‖ ^ 2
        else 0) ≤ 64 * Real.pi ^ 2 * t ^ 2 * ε ^ 4 / (L : ℝ) ^ 3 := by
    split_ifs with hLK
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hLK h] at hRLh; linarith
    · rw [mul_zero]; positivity
  rw [hsplit2, mul_add] at hsplit
  have hcomb :
      ‖wavePacketExact L K c t - wavePacketFree L K c t‖ ^ 2 ≤
        4 * Real.pi ^ 4 * (K : ℝ) ^ 4 * (t ^ 2 / (L : ℝ) ^ 5) +
        (2 * (64 * Real.pi ^ 2 + C_neq)) * (t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2) +
        (2 * C_neq) * ε ^ 2 := by
    have hR0' : 2 * (2 * Real.pi ^ 4 * (K : ℝ) ^ 4 * t ^ 2 / (L : ℝ) ^ 5) =
        4 * Real.pi ^ 4 * (K : ℝ) ^ 4 * (t ^ 2 / (L : ℝ) ^ 5) := by ring
    have hRLh' : 2 * (64 * Real.pi ^ 2 * t ^ 2 * ε ^ 4 / (L : ℝ) ^ 3) ≤
        2 * (64 * Real.pi ^ 2) * (t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hL3_le_L2 (by positivity : 0 ≤ 2 * (64 * Real.pi ^ 2))
      linarith [show 2 * (64 * Real.pi ^ 2) * (t ^ 2 * ε ^ 4 / (L : ℝ) ^ 3) =
        2 * (64 * Real.pi ^ 2 * t ^ 2 * ε ^ 4 / (L : ℝ) ^ 3) by ring]
    linarith
  have hC1 : 2 * (64 * Real.pi ^ 2 + C_neq) ≤ C := le_max_left _ _
  have hC2 : 4 * Real.pi ^ 4 * (K : ℝ) ^ 4 ≤ C :=
    le_trans (by linarith) (le_max_right _ _)
  have hC3 : 2 * C_neq ≤ C := le_trans (by linarith [sq_nonneg Real.pi]) hC1
  refine hcomb.trans ?_
  have ht1 := mul_le_mul_of_nonneg_right hC1 (by positivity : 0 ≤ t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2)
  have ht2 := mul_le_mul_of_nonneg_right hC2 (by positivity : 0 ≤ t ^ 2 / (L : ℝ) ^ 5)
  have ht3 := mul_le_mul_of_nonneg_right hC3 (sq_nonneg ε)
  linarith

/-- **Theorem 1 (`\label{thm:wave-kacket}`, `\eqref{theorem: main equation}`)**: for fixed total
momentum `K ∈ ℤ`, there exists `C_K > 0` independent of `ε`, `L`, and `t` such that for every
`ε > 0` and all sufficiently large `L ≥ L_0(K, ε)`, any normalized wave packet satisfying
`\eqref{c_assumption_1}` obeys
`‖Ψ_K^t - Ψ_K^{t,free}‖^2 ≤ C_K (t^2 ε^4 / L^2 + ε^2)` for all `t ≥ 0`. -/
theorem thm_wave_packet (K : ℤ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ L₀ : ℕ, 4 ≤ L₀ ∧
        ∀ {L : ℕ} [NeZero L], L₀ ≤ L →
          ∀ (c : ℚ → ℂ), WavePacketAssumptions L K c ε →
            ∀ {t : ℝ}, 0 ≤ t →
              ‖wavePacketExact L K c t - wavePacketFree L K c t‖ ^ 2 ≤
                C * (t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2 + ε ^ 2) := by
  obtain ⟨C₁, L₁, hC₁, hL₁, hrem⟩ := remark_1_1_a K
  refine ⟨2 * C₁, by positivity, fun {ε} hεpos ↦ ?_⟩
  refine ⟨max L₁ (Nat.ceil (ε⁻¹ ^ 4)), le_trans hL₁ (le_max_left _ _),
    fun {L} _ hLge c hε {t} ht ↦ ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hLge
  have hLceil : Nat.ceil (ε⁻¹ ^ 4) ≤ L := le_trans (le_max_right _ _) hLge
  have hL4 : 4 ≤ L := le_trans hL₁ hL1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge_inv : ε⁻¹ ^ 4 ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hLceil)
  have hL3_ge : ε⁻¹ ^ 4 ≤ (L : ℝ) ^ 3 := by
    have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hL2r : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    exact hL_ge_inv.trans (by nlinarith)
  have hdom : t ^ 2 / (L : ℝ) ^ 5 ≤ t ^ 2 * ε ^ 4 / (L : ℝ) ^ 2 := by
    have h1 : 1 ≤ ε ^ 4 * (L : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hL3_ge (by positivity : 0 ≤ ε ^ 4)
      rwa [← mul_pow, mul_inv_cancel₀ hεpos.ne', one_pow] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t ^ 2 * (L : ℝ) ^ 2)
    linarith [show t ^ 2 * (L : ℝ) ^ 2 * (ε ^ 4 * (L : ℝ) ^ 3) =
      t ^ 2 * ε ^ 4 * (L : ℝ) ^ 5 by ring]
  have hbase := hrem hεpos hL1 c hε ht
  have hεsq : 0 ≤ C₁ * ε ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hdom hC₁.le]

/-- **Remark 1.1(b)** (lines 310–318): exact norm defect of the non-interacting free evolution
`Ψ_K^{t,free}` for any normalized initial wave packet `‖Ψ_K^0‖ = 1` (`L ≥ 2`). -/
theorem remark_1_1_b {L : ℕ} [NeZero L] (hL : 2 ≤ L) (K : ℤ) (c : ℚ → ℂ)
    (hnorm : ‖wavePacketInit L K c‖ = 1) (t : ℝ) :
    ‖wavePacketFree L K c t‖ ^ 2 - 1 =
      (2 / (L : ℝ)) *
        (‖∑ k ∈ relMomentaSet L K, c k‖ ^ 2 -
          ‖∑ k ∈ relMomentaSet L K,
            c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (t : ℂ))‖ ^ 2) := by
  let c' : ℚ → ℂ := fun k ↦
    c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (t : ℂ))
  have hfree_eq : wavePacketFree L K c t = wavePacketInit L K c' := by
    rw [wavePacketFree_def, wavePacketInit_def]
  have hnorm_c' : ∀ k : ℚ, ‖c' k‖ = ‖c k‖ := fun k ↦ by
    dsimp only [c']; rw [norm_mul, norm_exp_neg_I_mul_mul, mul_one]
  have h1 := norm_sq_wavePacketInit hL K c
  have h2 := norm_sq_wavePacketInit hL K c'
  rw [hnorm, one_pow] at h1
  rw [← hfree_eq] at h2
  simp_rw [hnorm_c'] at h2
  linarith

end MainResults

end Papers.arxiv_2610_17883
