module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.PoissonSummation
public import PaperLib.Analysis.Spectral.AdiabaticIBP.IntegrationByParts

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Poisson Summation on `[0, 1]` and Two-IBP Non-Stationary Tail Bounds

This module formalizes Appendix A and the two-IBP non-stationary tail bound from Appendix B of
Sain–Dwivedi (arXiv:2601.00406) under standard Lean axioms:

* **Shared `[a, b]` calculus helpers**: `contDiffOn_derivWithin_Icc`, `exists_norm_bound_Icc`,
  `intervalIntegrable_Icc`, `integral_split_of_mem_Icc`, `norm_cexp_I_mul`, `norm_cexp_I_mul_mul`,
  `norm_cexp_neg_I_mul_mul`.
* **Appendix A (Poisson summation on `[0, 1]`)**: `unitZeroExtend` (with `unitZeroExtend_def`
  and `@[simp] unitZeroExtend_apply`), `poisson_sum_unitInterval_hasSum`,
  `poisson_sum_unitInterval_eq`, `poisson_sum_sinSq_exp_hasSum`, `poisson_sum_sinSq_exp_eq`, and
  `exists_largeKformula_boundary_counterexample` (Eq. (A.7) counterexample).
* **Two-IBP non-stationary tail bound on `[0, 1]`**: `nonstationary_ibp_two_norm_le_of_pos` and
  `nonstationary_ibp_two_norm_le` (`O(K⁻² Δ⁻²)` uniformly in `β`).
-/

public section

noncomputable section

open Asymptotics Complex Filter intervalIntegral MeasureTheory Set
open scoped FourierTransform Interval Real Topology

namespace Papers.arxiv_2601_00406

/-! ### Shared `[a, b]` Calculus and Exponential Norm Helpers -/

/-- Derivative of a `C^{n+1}` function on `[a, b]` (`a < b`) is `C^n` on `[a, b]`. -/
lemma contDiffOn_derivWithin_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {n : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ (n + 1) f (Icc a b)) :
    ContDiffOn ℝ n (derivWithin f (Icc a b)) (Icc a b) :=
  ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hf).2.2

/-- A continuous function on a nonempty compact interval `[a, b]` admits a uniform nonnegative
norm bound. -/
lemma exists_norm_bound_Icc {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, ‖g x‖ ≤ M := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hg.norm
  exact ⟨‖g x‖, norm_nonneg _, fun y hy ↦ isMaxOn_iff.mp hx y hy⟩

/-- Continuity on `[a, b]` (`a ≤ b`) implies interval integrability on `a..b`. -/
lemma intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable g volume a b :=
  (hg.mono (by rw [uIcc_of_le hab])).intervalIntegrable

/-- Interval integral additivity at an intermediate point `c ∈ [a, b]`. -/
lemma integral_split_of_mem_Icc {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..c, g x) + (∫ x in c..b, g x) = ∫ x in a..b, g x :=
  integral_add_adjacent_intervals
    (hg.mono_set (by
      rw [uIcc_of_le hac, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_right hcb))
    (hg.mono_set (by
      rw [uIcc_of_le hcb, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_left hac))

/-- Unit norm of `exp(i r)` for `r : ℝ`. -/
lemma norm_cexp_I_mul (r : ℝ) : ‖cexp (I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Unit norm of `exp(i K r)` for `K r : ℝ`. -/
lemma norm_cexp_I_mul_mul (K r : ℝ) : ‖cexp (I * (K : ℂ) * (r : ℂ))‖ = 1 := by
  rw [show I * (K : ℂ) * (r : ℂ) = I * ((K * r : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul]

/-- Unit norm of `exp(-i K r)` for `K r : ℝ`. -/
lemma norm_cexp_neg_I_mul_mul (K r : ℝ) : ‖cexp (-I * (K : ℂ) * (r : ℂ))‖ = 1 := by
  simpa [neg_mul] using norm_cexp_I_mul_mul (-K) r

/-! ### Appendix A: Poisson Summation on `[0, 1]` -/

/-- Zero-extension of `g : ℝ → ℂ` outside the unit interval `[0, 1]`. -/
def unitZeroExtend (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x ∈ Icc (0 : ℝ) 1 then g x else 0

/-- Defining formula for `unitZeroExtend`. -/
theorem unitZeroExtend_def (g : ℝ → ℂ) :
    unitZeroExtend g = fun x ↦ if x ∈ Icc (0 : ℝ) 1 then g x else 0 := by rfl

/-- Evaluation lemma for `unitZeroExtend`. -/
@[simp]
theorem unitZeroExtend_apply (g : ℝ → ℂ) (x : ℝ) :
    unitZeroExtend g x = if x ∈ Icc (0 : ℝ) 1 then g x else 0 := by rfl

private lemma continuous_unitZeroExtend {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) : Continuous (unitZeroExtend g) := by
  have huniv : (univ : Set ℝ) = (Iic 0 ∪ Icc 0 1) ∪ Ici 1 := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
    rcases le_total x 0 with h | h
    · exact Or.inl (Or.inl h)
    · exact (le_total x 1).elim (fun h1 ↦ Or.inl (Or.inr ⟨h, h1⟩)) Or.inr
  have hz (s : Set ℝ) (hs : ∀ x ∈ s, unitZeroExtend g x = 0) :
      ContinuousOn (unitZeroExtend g) s := (continuousOn_const (c := (0 : ℂ))).congr hs
  rw [← continuousOn_univ, huniv]
  refine ((hz (Iic 0) fun x hx ↦ (lt_or_eq_of_le hx).elim (fun h ↦ by simp [not_le.mpr h])
      fun h ↦ by simp [h, hg0]).union_of_isClosed (hg.congr fun x hx ↦ by simp [hx])
    isClosed_Iic isClosed_Icc).union_of_isClosed (hz (Ici 1) fun x hx ↦
      (lt_or_eq_of_le hx).elim (fun h ↦ by simp [not_le.mpr h]) fun h ↦ by simp [← h, hg1])
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma fourier_unitZeroExtend_eq_integral {g : ℝ → ℂ} (w : ℝ) :
    𝓕 (unitZeroExtend g) w =
      ∫ x in (0 : ℝ)..1, g x * cexp (-2 * Real.pi * I * (w : ℂ) * (x : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc (0 : ℝ) 1) (fun x hx ↦ by simp [hx]), integral_Icc_eq_integral_Ioc,
    ← integral_of_le zero_le_one]
  refine integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [unitZeroExtend_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h, smul_eq_mul, mul_comm]
  congr 2; push_cast; ring

private lemma fourier_unitZeroExtend_bound {g : ℝ → ℂ} (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg'0 : derivWithin g (Icc 0 1) 0 = 0)
    (hg'1 : derivWithin g (Icc 0 1) 1 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℝ, w ≠ 0 →
      ‖𝓕 (unitZeroExtend g) w‖ ≤ (M / (4 * Real.pi ^ 2)) * |w| ^ (-2 : ℝ) := by
  let g' := derivWithin g (Icc 0 1); let g'' := derivWithin g' (Icc 0 1)
  have hg'_c1 := contDiffOn_derivWithin_Icc zero_lt_one hg
  have hg''_cont := hg'_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨M, hM_nn, hM⟩ := exists_norm_bound_Icc zero_le_one hg''_cont
  refine ⟨M, hM_nn, fun w hw ↦ ?_⟩; rw [fourier_unitZeroExtend_eq_integral]
  let c : ℂ := -2 * Real.pi * I * (w : ℂ)
  have hc : c ≠ 0 := by simp [c, hw, Real.pi_ne_zero]
  have hibp {u u' : ℝ → ℂ} (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc 0 1) x)
      (hu' : ContinuousOn u' (Icc 0 1)) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
      ∫ x in (0 : ℝ)..1, u x * cexp (c * (x : ℂ)) =
        -c⁻¹ * ∫ x in (0 : ℝ)..1, u' x * cexp (c * (x : ℂ)) := by
    have hexp : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ c⁻¹ * cexp (c * t))
        (cexp (c * (x : ℂ))) (uIcc 0 1) x := fun x _ ↦
      ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp).const_mul c⁻¹).congr_deriv
        (by simp; field_simp [hc]) |>.hasDerivWithinAt
    have h1 := integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (by rw [uIcc_of_le zero_le_one]; exact hu) hexp
      (intervalIntegrable_Icc zero_le_one hu') (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [h1, hu0, hu1, zero_mul, zero_mul, sub_zero, zero_sub,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact integral_congr fun x _ ↦ by ring
  have h1 := hibp (fun x hx ↦ (hg.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    hg'_c1.continuousOn hg0 hg1
  have h2 := hibp (fun x hx ↦ (hg'_c1.differentiableOn one_ne_zero x hx).hasDerivWithinAt)
    hg''_cont hg'0 hg'1
  have hint_bd : ‖∫ x in (0 : ℝ)..1, g'' x * cexp (c * (x : ℂ))‖ ≤ M :=
    (norm_integral_le_of_norm_le_const (C := M) fun x hx ↦ by
      rw [uIoc_of_le zero_le_one] at hx; rw [norm_mul, show c * (x : ℂ) =
        I * ((-2 * Real.pi * w * x : ℝ) : ℂ) by simp only [c]; push_cast; ring,
        norm_cexp_I_mul, mul_one]; exact hM x ⟨hx.1.le, hx.2⟩).trans_eq (by simp)
  have hnorm_c : ‖c‖ = 2 * Real.pi * |w| := by
    rw [show c = ((-2 * Real.pi * w : ℝ) : ℂ) * I by simp only [c]; push_cast; ring, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_two, abs_of_pos Real.pi_pos]
  rw [show (∫ x in (0 : ℝ)..1, g x * cexp (-2 * Real.pi * I * (w : ℂ) * x)) =
      (-c⁻¹) * ((-c⁻¹) * ∫ x in (0 : ℝ)..1, g'' x * cexp (c * (x : ℂ))) by rw [← h2, ← h1],
    norm_mul, norm_mul, norm_neg, norm_inv, hnorm_c]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_bd (by positivity))
    (by positivity)).trans_eq ?_
  rw [Real.rpow_neg (abs_nonneg w), show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
  field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hw]; ring

private lemma isBigO_cocompact_rpow_neg_two {f : ℝ → ℂ} (C : ℝ)
    (hbot : ∀ᶠ x : ℝ in atBot, ‖f x‖ ≤ C * |x| ^ (-2 : ℝ))
    (htop : ∀ᶠ x : ℝ in atTop, ‖f x‖ ≤ C * |x| ^ (-2 : ℝ)) :
    f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  refine ⟨IsBigO.of_bound C ?_, IsBigO.of_bound C ?_⟩ <;>
    [filter_upwards [hbot] with x hx; filter_upwards [htop] with x hx] <;>
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (-2 : ℝ))] using hx

/-- **Poisson summation on `[0, 1]` (`HasSum` form)**: if `g : ℝ → ℂ` is `C^2` on `[0, 1]` and
vanishes to first order at `0` and `1`, then the scaled Fourier series converges to the interior
lattice sum `∑ b ∈ Finset.Ico 1 K, g (b / K)` for every `K ≥ 1`. -/
theorem poisson_sum_unitInterval_hasSum {g : ℝ → ℂ} (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg'0 : derivWithin g (Icc 0 1) 0 = 0)
    (hg'1 : derivWithin g (Icc 0 1) 1 = 0) {K : ℕ} (hK : 1 ≤ K) :
    HasSum
      (fun s : ℤ ↦ (K : ℂ) * ∫ x in (0 : ℝ)..1,
        g x * Complex.exp (-2 * Real.pi * Complex.I * (K : ℂ) * (s : ℂ) * (x : ℂ)))
      (∑ b ∈ Finset.Ico 1 K, g ((b : ℝ) / (K : ℝ))) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let h : ℝ → ℂ := fun y ↦ unitZeroExtend g (y / (K : ℝ))
  have hh_decay : h =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    have h0 (y : ℝ) (hy : (K : ℝ) < |y|) : h y = 0 := by
      simp only [h, unitZeroExtend_apply, ite_eq_right_iff]; intro ⟨h1, h2⟩
      rcases le_total 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy; linarith [(div_le_one hKpos).mp h2]
      · rw [abs_of_nonpos hy0] at hy
        rcases div_nonneg_iff.mp h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    refine isBigO_cocompact_rpow_neg_two 1
      ((eventually_lt_atBot (-(K : ℝ))).mono fun y hy ↦ by
        rw [h0 y (by rw [abs_of_neg (by linarith)]; linarith), norm_zero]; positivity)
      ((eventually_gt_atTop (K : ℝ)).mono fun y hy ↦ by
        rw [h0 y (by rw [abs_of_pos (by linarith)]; linarith), norm_zero]; positivity)
  have hFh_eq (ξ : ℝ) : 𝓕 h ξ = (K : ℂ) * 𝓕 (unitZeroExtend g) ((K : ℝ) * ξ) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    have hsub := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ cexp (↑(-2 * Real.pi * ((K : ℝ) * x) * ξ) * I) • unitZeroExtend g x) (K : ℝ)⁻¹
    simp only [inv_inv, abs_of_pos hKpos, smul_eq_mul] at hsub
    have hleft : (∫ v : ℝ, cexp (↑(-2 * Real.pi * v * ξ) * I) • h v) =
        ∫ x : ℝ, cexp (↑(-2 * Real.pi * (↑K * ((↑K)⁻¹ * x)) * ξ) * I) *
          unitZeroExtend g ((↑K)⁻¹ * x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp only [h, smul_eq_mul, div_eq_inv_mul, mul_assoc, mul_inv_cancel_left₀ hKpos.ne'])
    rw [hleft, hsub, ← Complex.coe_smul, smul_eq_mul]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring_nf)
  obtain ⟨M, _, hM_bd⟩ := fourier_unitZeroExtend_bound hg hg0 hg1 hg'0 hg'1
  have hFh_bd (ξ : ℝ) (hξ : ξ ≠ 0) : ‖𝓕 h ξ‖ ≤ (M / (4 * Real.pi ^ 2 * K)) * |ξ| ^ (-2 : ℝ) := by
    rw [hFh_eq, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (hM_bd _ (mul_ne_zero hKpos.ne' hξ)) hKpos.le).trans_eq ?_
    rw [abs_mul, abs_of_pos hKpos, Real.mul_rpow hKpos.le (abs_nonneg ξ), Real.rpow_neg hKpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
    field_simp [hKpos.ne', Real.pi_ne_zero]
  have hFh_decay : (𝓕 h) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) :=
    isBigO_cocompact_rpow_neg_two (M / (4 * Real.pi ^ 2 * K))
      ((eventually_lt_atBot (0 : ℝ)).mono fun ξ hξ ↦ hFh_bd ξ hξ.ne)
      ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ hFh_bd ξ hξ.ne')
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay
    ((continuous_unitZeroExtend hg.continuousOn hg0 hg1).comp (continuous_id.div_const (K : ℝ)))
    one_lt_two hh_decay hFh_decay 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hpoisson
  have hsumm : Summable fun s : ℤ ↦ 𝓕 h s := summable_of_isBigO
    (Real.summable_abs_int_rpow one_lt_two) (hFh_decay.comp_tendsto Int.tendsto_coe_cofinite)
  have hLHS : (∑' n : ℤ, h n) = ∑ b ∈ Finset.Ico 1 K, g ((b : ℝ) / (K : ℝ)) := by
    have hsupp : ∀ n : ℤ, n ∉ (Finset.Ico 1 K).image Int.ofNat → h n = 0 := fun n hn ↦ by
      simp only [Finset.mem_image, Finset.mem_Ico, not_exists, not_and] at hn
      simp only [h, unitZeroExtend_apply, ite_eq_right_iff]; rintro ⟨h0, h1⟩
      have hn0 : 0 ≤ n := by
        exact_mod_cast ((div_nonneg_iff.mp h0).resolve_right (fun _ ↦ by linarith)).1
      have hnK : n ≤ K := by exact_mod_cast (div_le_one hKpos).mp h1
      rcases eq_or_lt_of_le hn0 with rfl | hpos; · simp [hg0]
      rcases eq_or_lt_of_le hnK with hKe | hlt
      · subst hKe; simp [div_self hKpos.ne', hg1]
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
        exact absurd rfl (hn m ⟨by omega, by omega⟩)
    rw [tsum_eq_sum hsupp, Finset.sum_image fun a _ b _ hab ↦ Int.ofNat.inj hab]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Ico] at hb
    simp only [h, unitZeroExtend_apply, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨div_nonneg (Nat.cast_nonneg b) hKpos.le,
      (div_le_one hKpos).mpr (Nat.cast_le.mpr hb.2.le)⟩ hnot
  have hhas : HasSum (fun s : ℤ ↦ 𝓕 h s) (∑ b ∈ Finset.Ico 1 K, g ((b : ℝ) / (K : ℝ))) := by
    rw [← hLHS]; convert hsumm.hasSum using 1; exact hpoisson
  refine hhas.congr_fun fun s ↦ ?_
  rw [hFh_eq, fourier_unitZeroExtend_eq_integral]
  congr 1; exact integral_congr fun x _ ↦ by congr 2; push_cast; ring

/-- **Poisson summation on `[0, 1]` (`tsum` equality form)**. -/
theorem poisson_sum_unitInterval_eq {g : ℝ → ℂ} (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg'0 : derivWithin g (Icc 0 1) 0 = 0)
    (hg'1 : derivWithin g (Icc 0 1) 1 = 0) {K : ℕ} (hK : 1 ≤ K) :
    (∑' s : ℤ, (K : ℂ) * ∫ x in (0 : ℝ)..1,
        g x * Complex.exp (-2 * Real.pi * Complex.I * (K : ℂ) * (s : ℂ) * (x : ℂ))) =
      ∑ b ∈ Finset.Ico 1 K, g ((b : ℝ) / (K : ℝ)) :=
  (poisson_sum_unitInterval_hasSum hg hg0 hg1 hg'0 hg'1 hK).tsum_eq

private lemma sinSq_mul_cexp_boundary {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (K : ℕ) :
    let g : ℝ → ℂ := fun x ↦
      ((Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) * cexp (I * (K : ℂ) * (φ x : ℂ))
    g 0 = 0 ∧ g 1 = 0 ∧ derivWithin g (Icc 0 1) 0 = 0 ∧ derivWithin g (Icc 0 1) 1 = 0 := by
  intro g
  have hsin_d (x : ℝ) : HasDerivAt (fun t : ℝ ↦ ((Real.sin (Real.pi * t) ^ 2 : ℝ) : ℂ))
      (((2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) * Real.pi : ℝ) : ℂ)) x :=
    (((hasDerivAt_id x).const_mul Real.pi).sin.pow 2 |>.congr_deriv
      (by simp [mul_assoc])).ofReal_comp
  have hg_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      (((2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) * Real.pi : ℝ) : ℂ) *
          cexp (I * (K : ℂ) * (φ x : ℂ)) +
        ((Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) * (cexp (I * (K : ℂ) * (φ x : ℂ)) *
          (I * (K : ℂ) * ((derivWithin φ (Icc 0 1) x : ℝ) : ℂ)))) (Icc 0 1) x := fun x hx ↦
    (hsin_d x).hasDerivWithinAt.mul
      ((((hφ.differentiableOn (by norm_num) x hx).hasDerivWithinAt.ofReal_comp).const_mul
        (I * (K : ℂ))).cexp)
  refine ⟨by simp [g], by simp [g], ?_, ?_⟩
  · simpa using (hg_d 0 (left_mem_Icc.mpr zero_le_one)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))
  · simpa using (hg_d 1 (right_mem_Icc.mpr zero_le_one)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))

/-- **Poisson summation for `sin²(π x) exp(i K φ(x))` (`HasSum` form)**. -/
theorem poisson_sum_sinSq_exp_hasSum {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1))
    {K : ℕ} (hK : 1 ≤ K) :
    HasSum
      (fun s : ℤ ↦ (K : ℂ) * ∫ x in (0 : ℝ)..1,
        ((Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (K : ℂ) * (φ x : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (K : ℂ) * (s : ℂ) * (x : ℂ)))
      (∑ b ∈ Finset.Ico 1 K,
        ((Real.sin (Real.pi * ((b : ℝ) / (K : ℝ))) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (K : ℂ) * (φ ((b : ℝ) / (K : ℝ)) : ℂ))) := by
  obtain ⟨hg0, hg1, hg'0, hg'1⟩ := sinSq_mul_cexp_boundary hφ K
  exact poisson_sum_unitInterval_hasSum
    ((Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)).contDiffOn.mul
      (Complex.contDiff_exp.comp_contDiffOn
        (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hφ))))
    hg0 hg1 hg'0 hg'1 hK

/-- **Poisson summation for `sin²(π x) exp(i K φ(x))` (`tsum` form)**. -/
theorem poisson_sum_sinSq_exp_eq {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1))
    {K : ℕ} (hK : 1 ≤ K) :
    (∑' s : ℤ, (K : ℂ) * ∫ x in (0 : ℝ)..1,
        ((Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (K : ℂ) * (φ x : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (K : ℂ) * (s : ℂ) * (x : ℂ))) =
      ∑ b ∈ Finset.Ico 1 K,
        ((Real.sin (Real.pi * ((b : ℝ) / (K : ℝ))) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (K : ℂ) * (φ ((b : ℝ) / (K : ℝ)) : ℂ)) :=
  (poisson_sum_sinSq_exp_hasSum hφ hK).tsum_eq

/-- **Boundary counterexample for literal Eq. (A.7) (`\eqref{LargeKformula}`)**:
taking `f ≡ 1`, `φ ≡ 0`, and `K = 4`, the unshifted sum `∑ a ∈ range (4 - 1)` evaluates to `3`,
whereas `4 * ∑' s : ℤ, ∫_0^1 exp(-2π i · 4 s x) dx = 4 ≠ 3`. -/
theorem exists_largeKformula_boundary_counterexample :
    let f : ℝ → ℂ := fun _ ↦ 1
    let φ : ℝ → ℝ := fun _ ↦ 0
    let K : ℕ := 4
    (∑ a ∈ Finset.range (K - 1),
        f ((a : ℝ) / (K : ℝ)) *
          Complex.exp (Complex.I * (K : ℂ) * (φ ((a : ℝ) / (K : ℝ)) : ℂ))) = 3 ∧
    ((K : ℂ) * ∑' s : ℤ, ∫ x in (0 : ℝ)..1,
        f x * Complex.exp (Complex.I * (K : ℂ) * (φ x : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (K : ℂ) * (s : ℂ) * (x : ℂ))) = 4 ∧
    (3 : ℂ) ≠ 4 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  dsimp only; simp only [Nat.cast_ofNat]
  have hint (s : ℤ) : (∫ x in (0 : ℝ)..1, (1 : ℂ) * cexp (I * 4 * ((0 : ℝ) : ℂ)) *
      cexp (-2 * Real.pi * I * 4 * (s : ℂ) * (x : ℂ))) = if s = 0 then (1 : ℂ) else 0 := by
    have hfun : (fun x : ℝ ↦ (1 : ℂ) * cexp (I * 4 * ((0 : ℝ) : ℂ)) *
          cexp (-2 * Real.pi * I * 4 * (s : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ cexp ((-8 * Real.pi * I * (s : ℂ)) * (x : ℂ)) := funext fun x ↦ by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; ring_nf
    rw [hfun]; split_ifs with hs
    · subst hs; simp
    · let c : ℂ := -8 * Real.pi * I * (s : ℂ)
      have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hs]
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ c⁻¹ * cexp (c * (t : ℂ)))
          (cexp (c * (x : ℂ))) x := fun x _ ↦
        ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp).const_mul c⁻¹).congr_deriv
          (by simp; field_simp [hc])
      rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      have hexp1 : cexp c = 1 := by
        rw [show c = ((-4 * s : ℤ) : ℂ) * (2 * Real.pi * I) by simp only [c]; push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-4 * s)
      simp [hexp1]
  rw [tsum_congr hint, tsum_ite_eq]; norm_num

/-! ### Appendix B: Two-IBP Non-Stationary Tail Bound on `[0, 1]` -/

/-- **Two-step non-stationary IBP bound on `[0, 1]` (explicit `Δ > 0` form, uniform in `β`)**:
for `f ∈ C^2([0, 1])` with `f 0 = f 1 = f' 0 = f' 1 = 0`, `φ(x) = ω/2 x² - β x` satisfying
`Δ ≤ |ω x - β|` (`0 < Δ`) on `[0, 1]`, and `0 < K`, the integral decays as `O(K⁻² Δ⁻²)`
uniformly in `β`. -/
theorem nonstationary_ibp_two_norm_le_of_pos {ω : ℝ} {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf'0 : derivWithin f (Icc 0 1) 0 = 0) (hf'1 : derivWithin f (Icc 0 1) 1 = 0) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ {β Δ K : ℝ}, 0 < Δ → 0 < K →
      (∀ x ∈ Icc (0 : ℝ) 1, Δ ≤ |ω * x - β|) →
      ‖∫ x in (0 : ℝ)..1, f x * Complex.exp (Complex.I * (K : ℂ) *
          ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ))‖ ≤
        (M₂ / Δ ^ 2 + 3 * |ω| * M₁ / Δ ^ 3 + 3 * ω ^ 2 * M₀ / Δ ^ 4) / K ^ 2 := by
  let f' := derivWithin f (Icc 0 1); let f'' := derivWithin f' (Icc 0 1)
  have hf'_c1 := contDiffOn_derivWithin_Icc zero_lt_one hf
  have hf''_cont := hf'_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_norm_bound_Icc zero_le_one hf.continuousOn
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_norm_bound_Icc zero_le_one hf'_c1.continuousOn
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_norm_bound_Icc zero_le_one hf''_cont
  refine ⟨M₀, M₁, M₂, hM₀_nn, hM₁_nn, hM₂_nn, fun {β Δ K} hΔ hK hlb ↦ ?_⟩
  let w : ℝ → ℂ := fun x ↦ I * ((ω * x - β : ℝ) : ℂ)
  have hw_c1 : ContDiffOn ℝ 1 w (Icc 0 1) := contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffOn
  have hw_lb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Δ ≤ ‖w x‖ := by
    rw [show w x = I * ((ω * x - β : ℝ) : ℂ) from rfl, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]; exact hlb x hx
  have hw_ne (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : w x ≠ 0 :=
    norm_pos_iff.mp (hΔ.trans_le (hw_lb x hx))
  have hwd (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt w (I * (ω : ℂ)) (Icc 0 1) x :=
    ((((hasDerivWithinAt_id x (Icc 0 1)).const_mul ω).sub_const β |>.congr_deriv
      (by simp)).ofReal_comp).const_mul I
  have hw' (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : derivWithin w (Icc 0 1) x = I * (ω : ℂ) :=
    (hwd x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hφ_eq (x : ℝ) : (∫ u in (0 : ℝ)..x, w u) = I * ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ I * ((ω / 2 * t ^ 2 - β * t : ℝ) : ℂ)) (w u) u := fun u _ ↦
      (((((hasDerivAt_id u).pow 2).const_mul (ω / 2)).sub
        ((hasDerivAt_id u).const_mul β)).congr_deriv
        (by simp [id_eq]; ring)).ofReal_comp.const_mul I
    rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) 0 x)]; simp
  have hibp {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Icc 0 1)) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
      ‖∫ x in (0 : ℝ)..1, cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ *
          (I * ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ))) • u x‖ =
        K⁻¹ * ‖∫ s in (0 : ℝ)..1, cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ *
            (I * ((ω / 2 * s ^ 2 - β * s : ℝ) : ℂ))) •
          ((w s)⁻¹ • derivWithin u (Icc 0 1) s -
            (derivWithin w (Icc 0 1) s / w s ^ 2) • u s)‖ := by
    have h := integral_nonstationary_phase_eq (a := 0) (b := 1) (r := 0) (t := 1) (ε := K⁻¹)
      zero_lt_one (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (inv_ne_zero hK.ne') hw_c1 hu hw_ne
    dsimp only at h; simp_rw [hφ_eq] at h
    rw [h, hu0, hu1, smul_zero, smul_zero, sub_self, smul_zero, zero_sub, norm_neg, norm_smul,
      norm_inv, Real.norm_of_nonneg hK.le]
  let g : ℝ → ℂ := fun x ↦ (w x)⁻¹ * f' x - (derivWithin w (Icc 0 1) x / w x ^ 2) * f x
  have hg0 : g 0 = 0 := by simp [g, f', hf0, show f' 0 = 0 from hf'0]
  have hg1 : g 1 = 0 := by simp [g, f', hf1, show f' 1 = 0 from hf'1]
  have hg_c1 : ContDiffOn ℝ 1 g (Icc 0 1) :=
    (((hw_c1.inv hw_ne).mul hf'_c1).sub
      (((contDiffOn_const (c := I * (ω : ℂ))).mul
          ((hw_c1.pow 2).inv fun x hx ↦ pow_ne_zero 2 (hw_ne x hx))).mul
        (hf.of_le (by norm_num)))).congr fun x hx ↦ by
      dsimp only [g, f', Pi.inv_apply]; rw [hw' x hx, div_eq_mul_inv]
  have hg'_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : derivWithin g (Icc 0 1) x =
      (w x)⁻¹ * f'' x - 2 * (I * (ω : ℂ) / w x ^ 2) * f' x +
        2 * ((I * (ω : ℂ)) ^ 2 / w x ^ 3) * f x := by
    have hq_d : HasDerivWithinAt (fun t : ℝ ↦ (I * (ω : ℂ)) / w t ^ 2)
        (-(I * (ω : ℂ)) * (2 * w x * (I * (ω : ℂ))) / (w x ^ 2) ^ 2) (Icc 0 1) x :=
      ((hasDerivWithinAt_const x (Icc 0 1) (I * (ω : ℂ))).div
        ((hwd x hx).pow 2) (pow_ne_zero 2 (hw_ne x hx))).congr_deriv
          (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    have hg_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (w⁻¹ * derivWithin f (Icc 0 1) - (fun t ↦ I * (ω : ℂ) / w t ^ 2) * f) t = g t := by
      dsimp only [g]; rw [hw' t ht]; simp only [f', Pi.sub_apply, Pi.mul_apply, Pi.inv_apply]
    have hfull := (((hwd x hx).inv (hw_ne x hx)).mul
        ((hf'_c1.differentiableOn one_ne_zero) x hx).hasDerivWithinAt).sub
      (hq_d.mul ((hf.differentiableOn (by norm_num)) x hx).hasDerivWithinAt)
    rw [(hfull.congr (fun t ht ↦ (hg_eq t ht).symm) (hg_eq x hx).symm).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)]
    dsimp only [f', f'']; simp only [Pi.inv_apply]; field_simp [hw_ne x hx]; ring
  have hrew : (∫ x in (0 : ℝ)..1,
        f x * cexp (I * (K : ℂ) * ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ))) =
      ∫ x in (0 : ℝ)..1, cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ *
        (I * ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ))) • f x :=
    integral_congr fun x _ ↦ by rw [smul_eq_mul, mul_comm]; congr 2; push_cast; simp; ring
  have hconst : ‖∫ s in (0 : ℝ)..1, cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ *
      (I * ((ω / 2 * s ^ 2 - β * s : ℝ) : ℂ))) •
      ((w s)⁻¹ • derivWithin g (Icc 0 1) s - (derivWithin w (Icc 0 1) s / w s ^ 2) • g s)‖ ≤
      M₂ / Δ ^ 2 + 3 * |ω| * M₁ / Δ ^ 3 + 3 * ω ^ 2 * M₀ / Δ ^ 4 := by
    refine (norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := M₂ / Δ ^ 2 + 3 * |ω| * M₁ / Δ ^ 3 + 3 * ω ^ 2 * M₀ / Δ ^ 4) fun x hx ↦ ?_).trans_eq
      (by simp)
    rw [uIoc_of_le zero_le_one] at hx; have hmem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hexp_n : ‖cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ * (I * ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ)))‖ = 1 := by
      rw [show (((K⁻¹ : ℝ) : ℂ)⁻¹ * (I * ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ))) =
          I * (K : ℂ) * ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ) by push_cast; simp; ring,
        norm_cexp_I_mul_mul]
    have hwx := hw_lb x hmem
    have hIω : ‖I * (ω : ℂ)‖ = |ω| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(2 : ℂ)‖ = 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]
    have hg_bd : ‖g x‖ ≤ M₁ / Δ + |ω| * M₀ / Δ ^ 2 := by
      dsimp only [g]; rw [hw' x hmem]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_inv]
        exact (mul_le_mul (inv_anti₀ hΔ hwx) (hM₁ x hmem) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      · rw [norm_mul, norm_div, hIω, norm_pow]
        exact (mul_le_mul (div_le_div₀ (abs_nonneg ω) le_rfl (sq_pos_of_pos hΔ) (by gcongr))
          (hM₀ x hmem) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hg'_bd : ‖derivWithin g (Icc 0 1) x‖ ≤
        M₂ / Δ + 2 * |ω| * M₁ / Δ ^ 2 + 2 * ω ^ 2 * M₀ / Δ ^ 3 := by
      rw [hg'_eq x hmem]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul, norm_inv]
        exact (mul_le_mul (inv_anti₀ hΔ hwx) (hM₂ x hmem) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      · rw [norm_mul, norm_mul, norm_div, h2, hIω, norm_pow]; have := hM₁ x hmem
        calc 2 * (|ω| / ‖w x‖ ^ 2) * ‖f' x‖ ≤ 2 * (|ω| / Δ ^ 2) * M₁ := by gcongr
          _ = 2 * |ω| * M₁ / Δ ^ 2 := by ring
      · rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, h2, hIω, ← sq_abs ω]
        have := hM₀ x hmem
        calc 2 * (|ω| ^ 2 / ‖w x‖ ^ 3) * ‖f x‖ ≤ 2 * (|ω| ^ 2 / Δ ^ 3) * M₀ := by gcongr
          _ = 2 * |ω| ^ 2 * M₀ / Δ ^ 3 := by ring
    rw [norm_smul, hexp_n, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [smul_eq_mul, smul_eq_mul, hw' x hmem, norm_mul ((w x)⁻¹), norm_inv, norm_mul _ (g x),
      norm_div, hIω, norm_pow]
    calc ‖w x‖⁻¹ * ‖derivWithin g (Icc 0 1) x‖ + (|ω| / ‖w x‖ ^ 2) * ‖g x‖
        ≤ Δ⁻¹ * (M₂ / Δ + 2 * |ω| * M₁ / Δ ^ 2 + 2 * ω ^ 2 * M₀ / Δ ^ 3) +
            (|ω| / Δ ^ 2) * (M₁ / Δ + |ω| * M₀ / Δ ^ 2) := add_le_add
          (mul_le_mul (inv_anti₀ hΔ hwx) hg'_bd (norm_nonneg _) (by positivity))
          (mul_le_mul (div_le_div₀ (abs_nonneg ω) le_rfl (sq_pos_of_pos hΔ) (by gcongr)) hg_bd
            (norm_nonneg _) (by positivity))
      _ = M₂ / Δ ^ 2 + 3 * |ω| * M₁ / Δ ^ 3 + 3 * ω ^ 2 * M₀ / Δ ^ 4 := by rw [← sq_abs ω]; ring
  rw [hrew, hibp (hf.of_le (by norm_num)) hf0 hf1]
  change K⁻¹ * ‖∫ s in (0 : ℝ)..1, cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ *
      (I * ((ω / 2 * s ^ 2 - β * s : ℝ) : ℂ))) • g s‖ ≤ _
  rw [hibp hg_c1 hg0 hg1]
  calc K⁻¹ * (K⁻¹ * ‖∫ s in (0 : ℝ)..1, _‖)
      ≤ K⁻¹ * (K⁻¹ * (M₂ / Δ ^ 2 + 3 * |ω| * M₁ / Δ ^ 3 + 3 * ω ^ 2 * M₀ / Δ ^ 4)) := by gcongr
    _ = _ := by ring

/-- **Two-step non-stationary IBP bound on `[0, 1]` (`1 ≤ Δ` uniform `C / (K² Δ²)` form,
uniform in `β`)**. -/
theorem nonstationary_ibp_two_norm_le {ω : ℝ} {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf'0 : derivWithin f (Icc 0 1) 0 = 0) (hf'1 : derivWithin f (Icc 0 1) 1 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β Δ K : ℝ}, 1 ≤ Δ → 0 < K →
      (∀ x ∈ Icc (0 : ℝ) 1, Δ ≤ |ω * x - β|) →
      ‖∫ x in (0 : ℝ)..1, f x * Complex.exp (Complex.I * (K : ℂ) *
          ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ))‖ ≤ C / (K ^ 2 * Δ ^ 2) := by
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, hbd⟩ :=
    nonstationary_ibp_two_norm_le_of_pos (ω := ω) hf hf0 hf1 hf'0 hf'1
  refine ⟨M₂ + 3 * |ω| * M₁ + 3 * ω ^ 2 * M₀, by positivity, fun {β Δ K} hΔ1 hK hlb ↦ ?_⟩
  have hΔ : 0 < Δ := by linarith
  have hΔ3 : Δ ^ 2 ≤ Δ ^ 3 := by nlinarith
  have hΔ4 : Δ ^ 2 ≤ Δ ^ 4 := by nlinarith [sq_nonneg Δ]
  calc ‖∫ x in (0 : ℝ)..1, f x * cexp (I * (K : ℂ) * ((ω / 2 * x ^ 2 - β * x : ℝ) : ℂ))‖
      ≤ (M₂ / Δ ^ 2 + 3 * |ω| * M₁ / Δ ^ 3 + 3 * ω ^ 2 * M₀ / Δ ^ 4) / K ^ 2 := hbd hΔ hK hlb
    _ ≤ (M₂ / Δ ^ 2 + 3 * |ω| * M₁ / Δ ^ 2 + 3 * ω ^ 2 * M₀ / Δ ^ 2) / K ^ 2 := by gcongr
    _ = (M₂ + 3 * |ω| * M₁ + 3 * ω ^ 2 * M₀) / (K ^ 2 * Δ ^ 2) := by ring

end Papers.arxiv_2601_00406
