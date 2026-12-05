module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Huang, Wei Li, Jie Wang, "Complete
   Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based
   Structure-Aware Approach", arXiv:2606.09609v1, https://arxiv.org/abs/2606.09609v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09609.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Dynamic Counterexamples Refuting Definition 7 and Theorems 6–8

Formalizes explicit PDVI counterexamples refuting Section 4 of Huang, Li, and Wang
(`arXiv:2606.09609`, `PDVI.tex`):
- `intervalSwitchPDVI`, `def7_discont_not_subset_bifurcation` (`PDVI.tex:531`,
  `def:switching_degree`): `K = [-1, 1]`, `F = -u`, `f = 0` has `ℬ = ∅` yet jumps at `t = 1`.
- `annulusDriftPDVI`, `thm6_counterexample_zero`, `thm6_counterexample_nonzero_finite_blowup`,
  `thm7_thm8_counterexample_annulus` (`PDVI.tex:562-633`): `1 ≤ ‖u‖₂² ≤ 4`, `F = -x`, `f = -u`
  has `𝒟 = ℝ²`, no solution from `0`, and termination by `T ≤ ‖x₀‖₂ / 2 < ∞` for `x₀ ≠ 0`.
- `rotationSwitchPDVI`, `thm7_thm8_counterexample_convex_rotation` (`PDVI.tex:609-633`): on convex
  `K = [-1, 1]` a global regular solution exists from `(1, 0)`, yet every global solution has
  infinitely many discontinuities.

See `README.md#formalization-notes` for full correspondence.
-/

public section

open Filter Function MeasureTheory MvPolynomial Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_09609

open PDVISystem (discontSetWithin IsPiecewiseContinuousOn mem_discontSetWithin_iff
  isPiecewiseContinuousOn_iff)

/-! ### 1. Shared Geometric, Analytic, and `[-1, 1]` Helpers -/

section SharedHelpers

private lemma fin1_eq_zero (i : Fin 1) : i = 0 := by fin_cases i; rfl
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma exists_gt_ofReal_lt {a : ℝ} {T : ℝ≥0∞} (ha : 0 ≤ a) (hT : ENNReal.ofReal a < T) :
    ∃ b : ℝ, a < b ∧ ENNReal.ofReal b < T := by
  rcases eq_or_ne T ⊤ with rfl | hne
  · exact ⟨a + 1, lt_add_one a, ENNReal.ofReal_lt_top⟩
  · have hlt : a < T.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff'.mp (by simpa [ENNReal.ofReal_toReal hne] using hT)).1
    exact ⟨(a + T.toReal) / 2, by linarith, ((ENNReal.ofReal_lt_ofReal_iff
      (ha.trans_lt hlt)).mpr (by linarith)).trans_eq (ENNReal.ofReal_toReal hne)⟩

private lemma caratheodorySolOn_init {n m p : ℕ} (P : PDVISystem n m p) {T : ℝ≥0∞}
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (h : P.IsCaratheodorySolOn T x₀ x u) : x 0 = x₀ := by
  rw [P.isCaratheodorySolOn_iff] at h
  obtain ⟨b, hb0, hbT⟩ := exists_gt_ofReal_lt le_rfl (by simpa using h.1)
  exact (P.isCaratheodorySol_iff.mp (h.2.1 b hb0 hbT)).2.2.2.2.2.2

private lemma isCompact_closedDisk {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2} := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin 2 → ℝ) R)
    (isClosed_le (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2)
      continuous_const) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro i; rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hR, sq_abs]
  rcases fin2_cases i with rfl | rfl <;>
    linarith [sq_nonneg (x 0), sq_nonneg (x 1), show x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 from hx]

private lemma continuousWithinAt_of_eventuallyEq_const {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {u : α → β} {S : Set α} {t : α} (c : β)
    (h : ∀ᶠ s in 𝓝 t, u s = c) : ContinuousWithinAt u S t :=
  (continuousAt_const.congr (h.mono fun _ hs ↦ hs.symm)).continuousWithinAt

private lemma ac_interval_of_isAC {n : ℕ} {x : ℝ → Fin n → ℝ} {b : ℝ} (hb : 0 < b)
    (hx : ODE.IsAbsolutelyContinuousOn x 0 b) : AbsolutelyContinuousOnInterval x 0 b := by
  obtain ⟨v, hv, hrep⟩ := hx
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hb.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp hv)).mpr hrep).1

private lemma sum_sq_comp_ac {x : ℝ → Fin 2 → ℝ} {b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 b) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t 0 ^ 2 + x t 1 ^ 2) 0 b :=
  hx.comp_of_contDiffAt fun _ _ ↦
    (by fun_prop : ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2)).contDiffAt

private lemma ae_hasDerivAt_subinterval {f f' : ℝ → ℝ} {t₁ t₂ b : ℝ}
    (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ b)
    (hdr : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 b)), HasDerivAt f (f' t) t) :
    ∀ᵐ t, t ∈ Set.uIoc t₁ t₂ → HasDerivAt f (f' t) t := by
  rw [ae_restrict_iff' measurableSet_Icc] at hdr; filter_upwards [hdr] with t ht hmem
  rw [Set.uIoc_of_le h12] at hmem; exact ht ⟨ht₁.trans hmem.1.le, hmem.2.trans ht₂⟩

private lemma nonincreasing_of_ae_deriv_nonpos {r d : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hr : AbsolutelyContinuousOnInterval r 0 b)
    (hdr : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 b)), HasDerivAt r (d t) t)
    (hd : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 b)), d t ≤ 0)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ b) : r t₂ ≤ r t₁ := by
  have hr_sub := hr.mono <| by
    rw [Set.uIcc_of_le h12, Set.uIcc_of_le hb.le]; exact Set.Icc_subset_Icc ht₁ ht₂
  have hdr_sub := ae_hasDerivAt_subinterval ht₁ h12 ht₂ hdr
  have hint := (intervalIntegral.integral_mono_ae_restrict h12
    (hr_sub.intervalIntegrable_of_ae_hasDerivAt hdr_sub) intervalIntegrable_const
    (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ht₁ ht₂) hd)).trans_eq
    intervalIntegral.integral_zero
  linarith [hr_sub.integral_eq_sub_of_ae_hasDerivAt hdr_sub]

private lemma eq_const_of_ae_deriv_zero {r : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hr : AbsolutelyContinuousOnInterval r 0 b)
    (hdr : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 b)), HasDerivAt r 0 t)
    {t : ℝ} (ht0 : 0 ≤ t) (htb : t ≤ b) : r t = r 0 := by
  have hftc := (hr.mono <| by
    rw [Set.uIcc_of_le ht0, Set.uIcc_of_le hb.le]; exact Set.Icc_subset_Icc_right htb
  ).integral_eq_sub_of_ae_hasDerivAt (ae_hasDerivAt_subinterval le_rfl ht0 htb hdr)
  rw [intervalIntegral.integral_zero] at hftc; exact sub_eq_zero.mp hftc.symm

private lemma linearIndependent_two_disjoint {m : ℕ} (g : Fin 2 → MvPolynomial (Fin m) ℝ)
    (z : Fin m → ℂ)
    (hdisj : eval z (MvPolynomial.map (algebraMap ℝ ℂ) (g 0)) = 0 →
      eval z (MvPolynomial.map (algebraMap ℝ ℂ) (g 1)) = 0 → False)
    (hgrad : ∀ i : {a : Fin 2 // eval z (MvPolynomial.map (algebraMap ℝ ℂ) (g a)) = 0},
      ∃ j : Fin m, eval z (pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) (g i.1))) ≠ 0) :
    LinearIndependent ℂ
      (fun i : {a : Fin 2 // eval z (MvPolynomial.map (algebraMap ℝ ℂ) (g a)) = 0} ↦
        fun j : Fin m ↦ eval z (pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) (g i.1)))) := by
  have hsub : Subsingleton {a : Fin 2 // eval z (MvPolynomial.map (algebraMap ℝ ℂ) (g a)) = 0} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
      exacts [rfl, absurd hb (hdisj ha), absurd ha (hdisj hb), rfl]⟩
  rw [Fintype.linearIndependent_iff]; intro c hc i; obtain ⟨j, hj⟩ := hgrad i
  have hsum := congr_fun hc j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single i (fun b _ hbi ↦ absurd (@Subsingleton.elim _ hsub b i) hbi)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hj

section UnitInterval

variable {n : ℕ} (P : PDVISystem n 1 2) (hg0 : P.g 0 = X 0 + 1) (hg1 : P.g 1 = 1 - X 0)
include hg0 hg1

private lemma unitInterval_mem_feasibleSet_iff {u : Fin 1 → ℝ} :
    u ∈ P.feasibleSet ↔ -1 ≤ u 0 ∧ u 0 ≤ 1 := by
  rw [P.mem_feasibleSet_iff, Fin.forall_fin_two]
  simp only [PDVISystem.evalg_apply, hg0, hg1, map_add, map_sub, eval_X, map_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma unitInterval_interior_feasibleSet :
    interior P.feasibleSet = {u : Fin 1 → ℝ | -1 < u 0 ∧ u 0 < 1} := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (interior_maximal (fun u hu ↦
    (unitInterval_mem_feasibleSet_iff P hg0 hg1).mpr ⟨hu.1.le, hu.2.le⟩)
    (isOpen_Ioo.preimage (continuous_apply 0)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hpm (s : ℝ) (hs : |s| < r) : (fun _ : Fin 1 ↦ u 0 + s) ∈ P.feasibleSet := hball <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; obtain rfl := fin1_eq_zero i
    simpa [Real.dist_eq] using hs
  have hhr : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr
  exact ⟨by linarith [((unitInterval_mem_feasibleSet_iff P hg0 hg1).mp (hpm (-(r / 2))
    (by rwa [abs_neg]))).1],
    by linarith [((unitInterval_mem_feasibleSet_iff P hg0 hg1).mp (hpm (r / 2) hhr)).2]⟩

private lemma unitInterval_frontier_feasibleSet : frontier P.feasibleSet = {![-1], ![1]} := by
  rw [frontier, P.isClosed_feasibleSet.closure_eq, unitInterval_interior_feasibleSet P hg0 hg1]
  ext u; rw [Set.mem_sdiff, unitInterval_mem_feasibleSet_iff P hg0 hg1]
  simp only [mem_ofPred_eq, not_and, not_lt, mem_insert_iff, mem_singleton_iff]; constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩; by_cases hlt : -1 < u 0 <;> [right; left] <;>
      (ext i; obtain rfl := fin1_eq_zero i; simp only [Matrix.cons_val_zero])
    · exact le_antisymm h2 (hnot hlt)
    · exact le_antisymm (not_lt.mp hlt) h1
  · rintro (rfl | rfl) <;> simp

private lemma unitInterval_isNonsingular : P.IsNonsingular := by
  rw [P.isNonsingular_iff]; intro z
  refine linearIndependent_two_disjoint P.g z (fun h0 h1 ↦ ?_) fun i ↦ ⟨0, ?_⟩
  · rw [hg0] at h0; rw [hg1] at h1; simp only [map_add, map_sub, map_X, map_one, eval_X] at h0 h1
    exact absurd (by linear_combination h0 + h1 : (2 : ℂ) = 0) (by norm_num)
  · rcases fin2_cases i.1 with h0 | h1 <;> [rw [h0, hg0]; rw [h1, hg1]] <;> simp

private lemma unitInterval_satisfiesArchimedean : P.SatisfiesArchimedean := by
  rw [P.satisfiesArchimedean_iff_exists_sos_repr]; refine ⟨1, zero_lt_one, 0,
    ![(C (Real.sqrt (1 / 2)) * (1 - X 0)) ^ 2, (C (Real.sqrt (1 / 2)) * (1 + X 0)) ^ 2],
    IsSumSq.zero, fun i ↦ by
      rcases fin2_cases i with rfl | rfl <;> exact (IsSquare.sq _).isSumSq, ?_⟩
  have hC : (C (1 / 2 : ℝ) : MvPolynomial (Fin 1) ℝ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hg0, hg1, zero_add, mul_pow, ← map_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), map_one]
  rw [show (1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2 = (C (1 / 2) * 2) * (1 - X 0 ^ 2) by
    rw [hC, one_mul]]; ring

private lemma unitInterval_satisfiesAssCore : P.SatisfiesAssCore := by
  refine ⟨⟨![0], (unitInterval_mem_feasibleSet_iff P hg0 hg1).mpr (by norm_num)⟩,
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin 1 → ℝ) 1) P.isClosed_feasibleSet
      fun u hu ↦ ?_,
    fun u _ ↦ PDVISystem.IsNonsingular.hasLICQAt P (unitInterval_isNonsingular P hg0 hg1) u⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; obtain rfl := fin1_eq_zero i
  exact abs_le.mpr ((unitInterval_mem_feasibleSet_iff P hg0 hg1).mp hu)

private lemma unitInterval_convex : Convex ℝ P.feasibleSet := by
  intro u hu v hv a b ha hb _; rw [unitInterval_mem_feasibleSet_iff P hg0 hg1] at hu hv ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩

private lemma unitInterval_one_le_dim :
    (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim P.feasibleSet :=
  (show (1 : WithBot ℕ∞) = TauCeti.semialgebraicDim (interior P.feasibleSet) by
    exact_mod_cast (isOpen_interior.semialgebraicDim_eq ⟨![0], by
      rw [unitInterval_interior_feasibleSet P hg0 hg1]; norm_num⟩).symm).trans_le
    (TauCeti.semialgebraicDim_mono interior_subset)

end UnitInterval

end SharedHelpers

/-! ### 2. Definition 7 Prose Claim Refutation (`discont ⊆ ℬ`) -/

section Definition7Refutation

/-- One-dimensional PDVI system on `K = [-1, 1]` with `F(x, u) = -u` and `f(x, u) = 0`. -/
noncomputable def intervalSwitchPDVI : PDVISystem 1 1 2 where
  f := fun _ ↦ 0
  F := fun _ ↦ -MvPolynomial.X (Sum.inr 0)
  g := ![MvPolynomial.X 0 + 1, 1 - MvPolynomial.X 0]

private lemma intervalSwitchPDVI_g0 : intervalSwitchPDVI.g 0 = X 0 + 1 := rfl
private lemma intervalSwitchPDVI_g1 : intervalSwitchPDVI.g 1 = 1 - X 0 := rfl

/-- `intervalSwitchPDVI` is nonsingular over `ℂ`. -/
theorem intervalSwitchPDVI_isNonsingular : intervalSwitchPDVI.IsNonsingular :=
  unitInterval_isNonsingular intervalSwitchPDVI intervalSwitchPDVI_g0 intervalSwitchPDVI_g1

/-- `intervalSwitchPDVI` satisfies the Archimedean condition. -/
theorem intervalSwitchPDVI_satisfiesArchimedean : intervalSwitchPDVI.SatisfiesArchimedean :=
  unitInterval_satisfiesArchimedean intervalSwitchPDVI intervalSwitchPDVI_g0 intervalSwitchPDVI_g1

/-- `intervalSwitchPDVI` satisfies Assumption 1. -/
theorem intervalSwitchPDVI_satisfiesAssCore : intervalSwitchPDVI.SatisfiesAssCore :=
  unitInterval_satisfiesAssCore intervalSwitchPDVI intervalSwitchPDVI_g0 intervalSwitchPDVI_g1

/-- Static VI solution set `𝒮(x) = {![-1], ![0], ![1]}` for `intervalSwitchPDVI`. -/
theorem intervalSwitchPDVI_solSet (x : Fin 1 → ℝ) :
    intervalSwitchPDVI.solSet x = {![-1], ![0], ![1]} := by
  have hK := @unitInterval_mem_feasibleSet_iff 1 intervalSwitchPDVI
    intervalSwitchPDVI_g0 intervalSwitchPDVI_g1
  ext u; rw [intervalSwitchPDVI.mem_solSet_iff, hK]
  simp only [Fin.sum_univ_one, PDVISystem.evalF_apply, mem_insert_iff, mem_singleton_iff]
  have hF (v : Fin 1 → ℝ) : MvPolynomial.eval (Sum.elim x v) (intervalSwitchPDVI.F 0) = -v 0 := by
    simp [intervalSwitchPDVI]
  simp_rw [hF]; constructor
  · rintro ⟨⟨hu1, hu2⟩, hvi⟩
    have h1 := hvi ![1] (hK.mpr (by norm_num)); have hm1 := hvi ![-1] (hK.mpr (by norm_num))
    simp only [Matrix.cons_val_zero] at h1 hm1
    rcases lt_trichotomy (u 0) 0 with hn | hz | hp <;> [left; (right; left); (right; right)] <;>
      (ext i; obtain rfl := fin1_eq_zero i; simp only [Matrix.cons_val_zero]) <;>
      [exact le_antisymm (by nlinarith) hu1; exact hz; exact le_antisymm hu2 (by nlinarith)]
  · rintro (rfl | rfl | rfl) <;> refine ⟨by norm_num, fun z hz ↦ ?_⟩ <;>
      rw [hK] at hz <;> simp only [Matrix.cons_val_zero] <;> nlinarith [hz.1, hz.2]

/-- Parameter partition and empty bifurcation set `ℬ = ∅` of `intervalSwitchPDVI`. -/
theorem intervalSwitchPDVI_bifurcationSet :
    intervalSwitchPDVI.paramFeasibleSet = Set.univ ∧ intervalSwitchPDVI.contRegion = ∅ ∧
      intervalSwitchPDVI.intRegion = Set.univ ∧ intervalSwitchPDVI.bdryRegion = ∅ ∧
      intervalSwitchPDVI.bifurcationSet = ∅ := by
  have hparam : intervalSwitchPDVI.paramFeasibleSet = Set.univ := by
    ext x; simp [intervalSwitchPDVI.mem_paramFeasibleSet_iff, intervalSwitchPDVI_solSet]
  have hcont : intervalSwitchPDVI.contRegion = ∅ := by
    ext x; simp only [intervalSwitchPDVI.mem_contRegion_iff, intervalSwitchPDVI_solSet,
      mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun _ ↦ (TauCeti.semialgebraicDim_le_zero_of_finite (by simp)).trans_lt (by norm_num)
  have hint : intervalSwitchPDVI.intRegion = Set.univ := by
    ext x; simp only [intervalSwitchPDVI.mem_intRegion_iff, Set.mem_sdiff, hparam, hcont,
      mem_univ, Set.notMem_empty, not_false_eq_true, and_self, true_and, iff_true]
    exact ⟨![0], Set.mem_inter (by rw [intervalSwitchPDVI_solSet]; simp) (by
      rw [unitInterval_interior_feasibleSet _ intervalSwitchPDVI_g0 intervalSwitchPDVI_g1]
      norm_num)⟩
  have hbdry : intervalSwitchPDVI.bdryRegion = ∅ := by
    ext x; simp only [intervalSwitchPDVI.mem_bdryRegion_iff, mem_empty_iff_false, iff_false,
      not_and]; intro _ hsub
    have hfr := hsub (by rw [intervalSwitchPDVI_solSet]; simp : (![0] : Fin 1 → ℝ) ∈ _)
    rw [unitInterval_frontier_feasibleSet _ intervalSwitchPDVI_g0 intervalSwitchPDVI_g1] at hfr
    rcases hfr with heq | heq <;> have := congrFun heq 0 <;> norm_num at this
  exact ⟨hparam, hcont, hint, hbdry,
    by rw [intervalSwitchPDVI.bifurcationSet_def, hint, hbdry, hcont]; simp⟩

/-- Refutation of the prose discontinuity inclusion claim in Definition 7 (`disc ⊆ ℬ`). -/
theorem def7_discont_not_subset_bifurcation :
    let P := intervalSwitchPDVI
    let x : ℝ → Fin 1 → ℝ := fun _ ↦ ![0]
    let u : ℝ → Fin 1 → ℝ := fun t ↦ if t < 1 then ![-1] else ![1]
    P.SatisfiesAssCore ∧ P.IsNonsingular ∧ P.SatisfiesArchimedean ∧
      (interior P.feasibleSet).Nonempty ∧ P.IsRegularSol 2 ![0] x u ∧
      (1 : ℝ) ∈ discontSetWithin u (Set.Icc 0 2) ∧ x 1 ∉ P.bifurcationSet := by
  intro P x u
  have hdiscont1 : (1 : ℝ) ∈ discontSetWithin u (Set.Icc 0 2) := by
    rw [mem_discontSetWithin_iff]; refine ⟨⟨by norm_num, by norm_num⟩, fun hcont ↦ ?_⟩
    have htend : Tendsto (fun _ : ℝ ↦ (![-1] : Fin 1 → ℝ)) (𝓝[<] 1) (𝓝 (u 1)) :=
      (hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr (Filter.mem_of_superset
        (Ioo_mem_nhdsLT zero_lt_one) (Set.Ioo_subset_Icc_self.trans
        (Set.Icc_subset_Icc_right (by norm_num)))))).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ by simp [u, hs.2])
    have h0 := congrFun (tendsto_const_nhds_iff.mp htend) 0; simp [u] at h0; norm_num at h0
  have hpc : IsPiecewiseContinuousOn u (Set.Icc 0 2) := by
    rw [isPiecewiseContinuousOn_iff]
    refine ⟨fun _ _ _ _ ↦ (Set.finite_singleton (1 : ℝ)).subset fun t ⟨ht, _⟩ ↦ by
      rw [mem_discontSetWithin_iff] at ht; by_contra hne; apply ht.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact continuousWithinAt_of_eventuallyEq_const ![-1]
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by simp [u, Set.mem_Iio.mp hs])
      · exact continuousWithinAt_of_eventuallyEq_const ![1] (Filter.eventually_of_mem
          (Ioi_mem_nhds hgt) fun s hs ↦ by simp [u, not_lt_of_gt (Set.mem_Ioi.mp hs)]),
      fun _ _ _ _ ↦ ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩⟩
    · by_cases h : t ≤ 1
      · exact ⟨![-1], tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
          fun s hs ↦ by simp [u, (Set.mem_Iio.mp hs).trans_le h])⟩
      · exact ⟨![1], tendsto_const_nhds.congr' (Filter.eventually_of_mem
          (Ioo_mem_nhdsLT (lt_of_not_ge h)) fun s hs ↦ by simp [u, not_lt_of_gt hs.1])⟩
    · by_cases h : t < 1
      · exact ⟨![-1], tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT h)
          fun s hs ↦ by simp [u, hs.2])⟩
      · exact ⟨![1], tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
          fun s hs ↦ by simp [u, not_lt_of_gt ((not_lt.mp h).trans_lt (Set.mem_Ioi.mp hs))])⟩
  refine ⟨intervalSwitchPDVI_satisfiesAssCore, intervalSwitchPDVI_isNonsingular,
    intervalSwitchPDVI_satisfiesArchimedean, ⟨![0], by
      rw [unitInterval_interior_feasibleSet _ intervalSwitchPDVI_g0 intervalSwitchPDVI_g1]
      norm_num⟩,
    P.isRegularSol_iff.mpr ⟨P.isCaratheodorySol_iff.mpr ⟨by norm_num, ?_,
      (Measurable.piecewise measurableSet_Iio measurable_const measurable_const).nullMeasurable,
      ⟨1, Eventually.of_forall fun t ↦ ?_⟩, Eventually.of_forall fun t ↦ ?_,
      Eventually.of_forall fun t ↦ ?_, rfl⟩, hpc⟩,
    hdiscont1, by rw [intervalSwitchPDVI_bifurcationSet.2.2.2.2]; exact Set.notMem_empty _⟩
  · rw [ODE.isAbsolutelyContinuousOn_iff]; exact ⟨0, intervalIntegrable_const, by simp [x]⟩
  · dsimp only [u]; split_ifs <;> rw [pi_norm_le_iff_of_nonneg zero_le_one] <;>
      intro i <;> obtain rfl := fin1_eq_zero i <;> norm_num
  · rw [show P.evalf (x t) (u t) = 0 by
      ext i; obtain rfl := fin1_eq_zero i; simp [PDVISystem.evalf_apply, P, intervalSwitchPDVI]]
    exact hasDerivAt_const t (![0] : Fin 1 → ℝ)
  · rw [intervalSwitchPDVI_solSet]; dsimp only [u]; split_ifs <;> simp

end Definition7Refutation

/-! ### 3. Annular Drift Counterexample (Refuting Maximal, Regular, and Global Existence) -/

section AnnulusCounterexample

/-- Two-dimensional PDVI system on `1 ≤ u₀² + u₁² ≤ 4` with `F(x, u) = -x`, `f(x, u) = -u`. -/
noncomputable def annulusDriftPDVI : PDVISystem 2 2 2 where
  f := fun i ↦ -MvPolynomial.X (Sum.inr i)
  F := fun j ↦ -MvPolynomial.X (Sum.inl j)
  g := ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1,
    4 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)]

private lemma annulusDriftPDVI_g0 : annulusDriftPDVI.g 0 = X 0 ^ 2 + X 1 ^ 2 - 1 := rfl
private lemma annulusDriftPDVI_g1 : annulusDriftPDVI.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2) := rfl

private lemma pderiv_sum_sq_eval (z : Fin 2 → ℂ) (j : Fin 2) :
    MvPolynomial.eval z (MvPolynomial.pderiv j (X 0 ^ 2 + X 1 ^ 2)) = 2 * z j := by
  rcases fin2_cases j with rfl | rfl <;> simp [MvPolynomial.pderiv_X, mul_comm]

/-- Membership characterization for the annulus constraint set of `annulusDriftPDVI`. -/
theorem annulusDriftPDVI_mem_feasibleSet_iff {u : Fin 2 → ℝ} :
    u ∈ annulusDriftPDVI.feasibleSet ↔ 1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ 4 := by
  rw [annulusDriftPDVI.mem_feasibleSet_iff, Fin.forall_fin_two]
  simp only [PDVISystem.evalg_apply, annulusDriftPDVI_g0, annulusDriftPDVI_g1,
    map_sub, map_add, map_pow, eval_X, map_one, map_ofNat]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- `annulusDriftPDVI` is nonsingular over `ℂ`. -/
theorem annulusDriftPDVI_isNonsingular : annulusDriftPDVI.IsNonsingular := by
  rw [annulusDriftPDVI.isNonsingular_iff]; intro z
  refine linearIndependent_two_disjoint annulusDriftPDVI.g z (fun h0 h1 ↦ ?_) fun i ↦ ?_
  · rw [annulusDriftPDVI_g0] at h0; rw [annulusDriftPDVI_g1] at h1
    simp only [map_sub, map_add, map_pow, map_X, map_one, map_ofNat, eval_X] at h0 h1
    exact absurd (by linear_combination h0 + h1 : (3 : ℂ) = 0) (by norm_num)
  · have hz_ne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hboth; push Not at hboth; have hi := i.2
      rcases fin2_cases i.1 with h0 | h1 <;> [rw [h0, annulusDriftPDVI_g0] at hi;
        rw [h1, annulusDriftPDVI_g1] at hi] <;> simp [hboth.1, hboth.2] at hi
    have hgrad (j : Fin 2) (hj : z j ≠ 0) : MvPolynomial.eval z (MvPolynomial.pderiv j
        (MvPolynomial.map (algebraMap ℝ ℂ) (annulusDriftPDVI.g i.1))) ≠ 0 := by
      have hp4 : MvPolynomial.pderiv j (4 : MvPolynomial (Fin 2) ℂ) = 0 := by
        change MvPolynomial.pderiv j (C 4) = 0; exact MvPolynomial.pderiv_C
      rcases fin2_cases i.1 with h0 | h1
      · have hg0C : MvPolynomial.map (algebraMap ℝ ℂ) (annulusDriftPDVI.g 0) =
            (X 0 ^ 2 + X 1 ^ 2 : _) - 1 := by rw [annulusDriftPDVI_g0]; simp
        rw [h0, hg0C, map_sub, show MvPolynomial.pderiv j (1 : MvPolynomial (Fin 2) ℂ) = 0 from
          MvPolynomial.pderiv_C, sub_zero, pderiv_sum_sq_eval]
        exact mul_ne_zero (by norm_num) hj
      · have hg1C : MvPolynomial.map (algebraMap ℝ ℂ) (annulusDriftPDVI.g 1) =
            (4 : _) - (X 0 ^ 2 + X 1 ^ 2) := by rw [annulusDriftPDVI_g1]; simp
        rw [h1, hg1C, map_sub, hp4, zero_sub, map_neg, pderiv_sum_sq_eval]
        exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hj)
    rcases hz_ne with hz0 | hz1; exacts [⟨0, hgrad 0 hz0⟩, ⟨1, hgrad 1 hz1⟩]

/-- `annulusDriftPDVI` satisfies the Archimedean condition. -/
theorem annulusDriftPDVI_satisfiesArchimedean : annulusDriftPDVI.SatisfiesArchimedean := by
  rw [annulusDriftPDVI.satisfiesArchimedean_iff_exists_sos_repr]
  refine ⟨4, by norm_num, 0, ![0, 1], IsSumSq.zero,
    fun i ↦ by rcases fin2_cases i with rfl | rfl <;> [exact IsSumSq.zero; exact IsSumSq.one], ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    annulusDriftPDVI_g0, annulusDriftPDVI_g1, zero_add, zero_mul, one_mul, map_ofNat]

/-- `annulusDriftPDVI` satisfies Assumption 1. -/
theorem annulusDriftPDVI_satisfiesAssCore : annulusDriftPDVI.SatisfiesAssCore := by
  refine ⟨⟨![1, 0], annulusDriftPDVI_mem_feasibleSet_iff.mpr (by norm_num)⟩,
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin 2 → ℝ) 2)
      annulusDriftPDVI.isClosed_feasibleSet fun u hu ↦ ?_, fun u _ ↦
      PDVISystem.IsNonsingular.hasLICQAt annulusDriftPDVI annulusDriftPDVI_isNonsingular u⟩
  rw [annulusDriftPDVI_mem_feasibleSet_iff] at hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i; rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
  rcases fin2_cases i with rfl | rfl <;> linarith [sq_nonneg (u 0), sq_nonneg (u 1), hu.2]

/-- The interior of the annulus constraint set of `annulusDriftPDVI` is nonempty. -/
theorem annulusDriftPDVI_interior_nonempty :
    (interior annulusDriftPDVI.feasibleSet).Nonempty := by
  let S : Set (Fin 2 → ℝ) := {u | 1 < u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 < 4}
  have hsub : S ⊆ annulusDriftPDVI.feasibleSet := fun _ hu ↦
    annulusDriftPDVI_mem_feasibleSet_iff.mpr ⟨hu.1.le, hu.2.le⟩
  have hsum : Continuous fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1 ^ 2 := by fun_prop
  exact ⟨![3 / 2, 0], interior_maximal hsub
    ((isOpen_lt continuous_const hsum).inter (isOpen_lt hsum continuous_const)) (by norm_num [S])⟩

private lemma annulusDrift_evalF_sum (x u z : Fin 2 → ℝ) :
    (∑ j : Fin 2, annulusDriftPDVI.evalF x u j * (z j - u j)) =
      -x 0 * (z 0 - u 0) + -x 1 * (z 1 - u 1) := by
  simp only [Fin.sum_univ_two, PDVISystem.evalF_apply]
  dsimp only [annulusDriftPDVI]; simp [map_neg, eval_X, Sum.elim_inl]

private lemma annulusDrift_polar_witness {x : Fin 2 → ℝ} (hrpos : 0 < x 0 ^ 2 + x 1 ^ 2) :
    let s := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    let w : Fin 2 → ℝ := ![2 * x 0 / s, 2 * x 1 / s]
    w ∈ annulusDriftPDVI.feasibleSet ∧ x 0 * w 0 + x 1 * w 1 = 2 * s := by
  intro s w; have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
  have hs2 : s ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hrpos.le
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 4 := by
    dsimp only [w]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hspos.ne']; rw [hs2]; ring
  refine ⟨annulusDriftPDVI_mem_feasibleSet_iff.mpr (by rw [hw2]; norm_num), by
    dsimp only [w]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hspos.ne']; rw [hs2]⟩

/-- The parameter feasible set of `annulusDriftPDVI` is all of `ℝ²`, so `∂𝒟 = ∅`. -/
theorem annulusDriftPDVI_paramFeasibleSet :
    annulusDriftPDVI.paramFeasibleSet = Set.univ ∧
      frontier annulusDriftPDVI.paramFeasibleSet = ∅ := by
  have hparam : annulusDriftPDVI.paramFeasibleSet = Set.univ := by
    ext x; simp only [annulusDriftPDVI.mem_paramFeasibleSet_iff, mem_univ, iff_true]
    by_cases hx0 : x 0 ^ 2 + x 1 ^ 2 = 0
    · refine ⟨![1, 0], annulusDriftPDVI.mem_solSet_iff.mpr
        ⟨annulusDriftPDVI_mem_feasibleSet_iff.mpr (by norm_num), fun z _ ↦ ?_⟩⟩
      rw [annulusDrift_evalF_sum, show x 0 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
        show x 1 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]]; norm_num
    · have hrpos : 0 < x 0 ^ 2 + x 1 ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hx0)
      obtain ⟨hu_feas, hu_dot⟩ := annulusDrift_polar_witness hrpos
      refine ⟨_, annulusDriftPDVI.mem_solSet_iff.mpr ⟨hu_feas, fun z hz ↦ ?_⟩⟩
      rw [annulusDriftPDVI_mem_feasibleSet_iff] at hz; rw [annulusDrift_evalF_sum]
      have hcs : (x 0 * z 0 + x 1 * z 1) ^ 2 ≤ (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg (x 0 * z 1 - x 1 * z 0), Real.sq_sqrt hrpos.le, hrpos.le, hz.2,
          show (x 0 * z 0 + x 1 * z 1) ^ 2 + (x 0 * z 1 - x 1 * z 0) ^ 2 =
            (x 0 ^ 2 + x 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) by ring]
      linarith [(le_abs_self _).trans (abs_le.mpr (abs_le_of_sq_le_sq' hcs (by positivity)))]
  exact ⟨hparam, by rw [hparam, frontier_univ]⟩

private lemma annulusDrift_evalf_neg {x u : Fin 2 → ℝ} : annulusDriftPDVI.evalf x u = -u := by
  ext i; rcases fin2_cases i with rfl | rfl <;> simp [PDVISystem.evalf_apply, annulusDriftPDVI]

private lemma annulusDrift_solSet_lower_bound {x u : Fin 2 → ℝ}
    (hu : u ∈ annulusDriftPDVI.solSet x) :
    2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 0 * u 0 + x 1 * u 1 := by
  rw [annulusDriftPDVI.mem_solSet_iff] at hu; by_cases hr0 : x 0 ^ 2 + x 1 ^ 2 = 0
  · simp [show x 0 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
      show x 1 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]]
  · have hrpos : 0 < x 0 ^ 2 + x 1 ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hr0)
    obtain ⟨hz_mem, hdot⟩ := annulusDrift_polar_witness hrpos
    have hvi := hu.2 _ hz_mem; rw [annulusDrift_evalF_sum] at hvi; linarith

private lemma annulusDrift_norm_sq_antitone_and_bound {b : ℝ} {x₀ : Fin 2 → ℝ}
    {x u : ℝ → Fin 2 → ℝ} (hsol : annulusDriftPDVI.IsCaratheodorySol b x₀ x u) :
    (∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
      x t₂ 0 ^ 2 + x t₂ 1 ^ 2 ≤ x t₁ 0 ^ 2 + x t₁ 1 ^ 2) ∧
      2 * b ≤ Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) := by
  rcases annulusDriftPDVI.isCaratheodorySol_iff.mp hsol with ⟨hb, hx_ac, _, _, hderiv, hvi, hx0⟩
  let r : ℝ → ℝ := fun t ↦ x t 0 ^ 2 + x t 1 ^ 2
  have hr_AC := sum_sq_comp_ac (ac_interval_of_isAC hb hx_ac)
  let d : ℝ → ℝ := fun t ↦ -2 * (x t 0 * u t 0 + x t 1 * u t 1)
  have hdr : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 b)), HasDerivAt r (d t) t := by
    filter_upwards [hderiv] with t hdt; rw [annulusDrift_evalf_neg] at hdt
    exact (((hasDerivAt_pi.mp hdt 0).pow 2).add ((hasDerivAt_pi.mp hdt 1).pow 2)).congr_deriv
      (by simp [d]; ring)
  have hd_le : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 b)), d t ≤ -4 * Real.sqrt (r t) :=
    hvi.mono fun t hvt ↦ by have := annulusDrift_solSet_lower_bound hvt; dsimp [d, r]; linarith
  have hantitone : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → r t₂ ≤ r t₁ := fun t₁ t₂ ↦
    nonincreasing_of_ae_deriv_nonpos hb hr_AC hdr
      (hd_le.mono fun t h ↦ by linarith [Real.sqrt_nonneg (r t)])
  have hpos_half_open : ∀ t, 0 ≤ t → t < b → 0 < r t := fun t₀ ht₀ ht₀b ↦ by
    by_contra hle; have hr0 : r t₀ = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hx_zero : ∀ t ∈ Set.Icc t₀ b, x t = 0 := fun t ht ↦ by
      have hrt : r t = 0 := le_antisymm ((hantitone t₀ t ht₀ ht.1 ht.2).trans_eq hr0)
        (by positivity)
      ext i; simp only [Pi.zero_apply]
      rcases fin2_cases i with rfl | rfl <;> nlinarith [sq_nonneg (x t 0), sq_nonneg (x t 1), hrt]
    have : NeBot (ae (volume.restrict (Set.Ioo t₀ b))) := ae_neBot.mpr fun h ↦ by
      have := congrArg (fun m : Measure ℝ ↦ m (Set.Ioo t₀ b)) h; simp at this; linarith
    obtain ⟨t, ⟨hdt, hvt⟩, ht_Ioo⟩ := ((ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht₀)) (hderiv.and hvi)).and
      (ae_restrict_mem measurableSet_Ioo)).exists
    have hdx0 : HasDerivAt x 0 t := (hasDerivAt_const t (0 : Fin 2 → ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2) fun s hs ↦
        hx_zero s (Set.Ioo_subset_Icc_self hs))
    rw [annulusDrift_evalf_neg] at hdt; have hfeas := (annulusDriftPDVI.mem_solSet_iff.mp hvt).1
    rw [annulusDriftPDVI_mem_feasibleSet_iff, neg_eq_zero.mp (hdt.unique hdx0)] at hfeas
    norm_num at hfeas
  have hbound_c (c : ℝ) (hc0 : 0 < c) (hcb : c < b) :
      2 * c < Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) := by
    let R : ℝ → ℝ := fun t ↦ Real.sqrt (r t)
    have hR_pos_c : 0 < R c := Real.sqrt_pos.mpr (hpos_half_open c hc0.le hcb)
    have hR_AC : AbsolutelyContinuousOnInterval R 0 c := (hr_AC.mono <| by
      rw [Set.uIcc_of_le hc0.le, Set.uIcc_of_le hb.le]; exact Set.Icc_subset_Icc_right hcb.le
    ).comp_of_contDiffAt fun _ ⟨t, ht, hrt⟩ ↦ Real.contDiffAt_sqrt (hrt ▸ (by
      rw [Set.uIcc_of_le hc0.le] at ht
      exact (hpos_half_open t ht.1 (ht.2.trans_lt hcb)).ne'))
    have hR_deriv : ∀ᵐ t, t ∈ Set.uIoc 0 c → HasDerivAt R (d t / (2 * R t)) t := by
      rw [ae_restrict_iff' measurableSet_Icc] at hdr; filter_upwards [hdr] with t ht htmem
      rw [Set.uIoc_of_le hc0.le] at htmem; have htc := Set.Ioc_subset_Icc_self htmem
      exact ((ht ⟨htc.1, htc.2.trans hcb.le⟩).sqrt
        (hpos_half_open t htc.1 (htc.2.trans_lt hcb)).ne').congr_deriv
        (by simp [R, div_eq_mul_inv])
    have hslope_le : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 c)), d t / (2 * R t) ≤ -2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hcb.le)
        hd_le, ae_restrict_mem measurableSet_Icc] with t hdt htmem
      have hRt : 0 < R t := Real.sqrt_pos.mpr (hpos_half_open t htmem.1 (htmem.2.trans_lt hcb))
      exact (div_le_iff₀ (by positivity : 0 < 2 * R t)).mpr (by linarith)
    have hint_le := (intervalIntegral.integral_mono_ae_restrict hc0.le
      (hR_AC.intervalIntegrable_of_ae_hasDerivAt hR_deriv) intervalIntegrable_const
      hslope_le).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
    rw [hR_AC.integral_eq_sub_of_ae_hasDerivAt hR_deriv, sub_zero] at hint_le
    linarith [hR_pos_c, show R 0 = Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) by simp [R, r, hx0]]
  refine ⟨hantitone, ?_⟩; by_contra! hgt
  have hR0_nn : 0 ≤ Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) := Real.sqrt_nonneg _
  linarith [hbound_c ((b + Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) / 2) / 2) (by linarith) (by linarith)]

/-- Refutation of maximal existence at `x₀ = 0` on `annulusDriftPDVI`. -/
theorem thm6_counterexample_zero :
    annulusDriftPDVI.SatisfiesAssCore ∧ annulusDriftPDVI.IsNonsingular ∧
      annulusDriftPDVI.SatisfiesArchimedean ∧ (interior annulusDriftPDVI.feasibleSet).Nonempty ∧
      ((![0, 0] : Fin 2 → ℝ) ∈ annulusDriftPDVI.paramFeasibleSet) ∧
      (∀ (b : ℝ) (x u : ℝ → Fin 2 → ℝ), ¬ annulusDriftPDVI.IsCaratheodorySol b ![0, 0] x u) ∧
      (∀ (T : ℝ≥0∞) (x u : ℝ → Fin 2 → ℝ),
        0 < T → ¬ annulusDriftPDVI.IsCaratheodorySolOn T ![0, 0] x u) := by
  have hno_b (b : ℝ) (x u : ℝ → Fin 2 → ℝ) :
      ¬ annulusDriftPDVI.IsCaratheodorySol b ![0, 0] x u := fun hsol ↦ by
    have h2b := (annulusDrift_norm_sq_antitone_and_bound hsol).2; norm_num at h2b
    linarith [(annulusDriftPDVI.isCaratheodorySol_iff.mp hsol).1]
  refine ⟨annulusDriftPDVI_satisfiesAssCore, annulusDriftPDVI_isNonsingular,
    annulusDriftPDVI_satisfiesArchimedean, annulusDriftPDVI_interior_nonempty,
    by rw [annulusDriftPDVI_paramFeasibleSet.1]; exact Set.mem_univ _, hno_b,
    fun T x u hT hOn ↦ ?_⟩
  obtain ⟨b, hb0, hbT⟩ := exists_gt_ofReal_lt le_rfl (by simpa using hT)
  exact hno_b b x u ((annulusDriftPDVI.isCaratheodorySolOn_iff.mp hOn).2.1 b hb0 hbT)

/-- Refutation of the blow-up alternative at any `x₀ ≠ 0` on `annulusDriftPDVI`. -/
theorem thm6_counterexample_nonzero_finite_blowup {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ≠ 0) :
    x₀ ∈ annulusDriftPDVI.paramFeasibleSet ∧ 0 < Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) / 2 ∧
      frontier annulusDriftPDVI.paramFeasibleSet = ∅ ∧
      IsCompact {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ x₀ 0 ^ 2 + x₀ 1 ^ 2} ∧
      {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ x₀ 0 ^ 2 + x₀ 1 ^ 2} ⊆
        annulusDriftPDVI.paramFeasibleSet ∧
      ∀ (T : ℝ≥0∞) (x u : ℝ → Fin 2 → ℝ), annulusDriftPDVI.IsCaratheodorySolOn T x₀ x u →
        T ≤ ENNReal.ofReal (Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) / 2) ∧ T < ⊤ ∧
          ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
            x t 0 ^ 2 + x t 1 ^ 2 ≤ x₀ 0 ^ 2 + x₀ 1 ^ 2 := by
  set R₀ := Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2)
  have hr_pos : 0 < x₀ 0 ^ 2 + x₀ 1 ^ 2 := lt_of_le_of_ne (by positivity) fun h ↦ hx₀ <| by
    ext i; simp only [Pi.zero_apply]
    rcases fin2_cases i with rfl | rfl <;> nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1)]
  have hR_pos : 0 < R₀ / 2 := half_pos (Real.sqrt_pos.mpr hr_pos)
  refine ⟨by rw [annulusDriftPDVI_paramFeasibleSet.1]; exact Set.mem_univ _, hR_pos,
    annulusDriftPDVI_paramFeasibleSet.2,
    by simpa [R₀, Real.sq_sqrt hr_pos.le] using isCompact_closedDisk (R := R₀) (by positivity),
    by rw [annulusDriftPDVI_paramFeasibleSet.1]; exact Set.subset_univ _, fun T x u hsolOn ↦ ?_⟩
  have hsolOn' := annulusDriftPDVI.isCaratheodorySolOn_iff.mp hsolOn
  have hT_le : T ≤ ENNReal.ofReal (R₀ / 2) := by
    by_contra! hgt; obtain ⟨b, hb_gt, hbT⟩ := exists_gt_ofReal_lt hR_pos.le hgt
    linarith [(annulusDrift_norm_sq_antitone_and_bound
      (hsolOn'.2.1 b (hR_pos.trans hb_gt) hbT)).2]
  refine ⟨hT_le, hT_le.trans_lt ENNReal.ofReal_lt_top, fun t ht0 htT ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [caratheodorySolOn_init annulusDriftPDVI hsolOn]
  · have hsol_t := hsolOn'.2.1 t ht_pos htT
    simpa [(annulusDriftPDVI.isCaratheodorySol_iff.mp hsol_t).2.2.2.2.2.2] using
      (annulusDrift_norm_sq_antitone_and_bound hsol_t).1 0 t le_rfl ht_pos.le le_rfl

/-- Refutation of regular and global existence on `annulusDriftPDVI`. -/
theorem thm7_thm8_counterexample_annulus :
    let 𝒞 : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}
    IsCompact 𝒞 ∧ 𝒞 ⊆ annulusDriftPDVI.paramFeasibleSet ∧
      (∀ y₀ ∈ 𝒞, ∀ (T : ℝ≥0∞) (x u : ℝ → Fin 2 → ℝ),
        annulusDriftPDVI.IsCaratheodorySolOn T y₀ x u →
        ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → x t ∈ 𝒞) ∧
      ((![0, 0] : Fin 2 → ℝ) ∈ 𝒞 ∧ (![1, 0] : Fin 2 → ℝ) ∈ annulusDriftPDVI.solSet ![0, 0] ∧
        ∀ (T : ℝ≥0∞) (x u : ℝ → Fin 2 → ℝ),
          0 < T → ¬ annulusDriftPDVI.IsRegularSolOn T ![0, 0] x u) ∧
      ((![1, 0] : Fin 2 → ℝ) ∈ 𝒞 ∧ (![2, 0] : Fin 2 → ℝ) ∈ annulusDriftPDVI.solSet ![1, 0] ∧
        ∀ (T : ℝ≥0∞) (x u : ℝ → Fin 2 → ℝ), annulusDriftPDVI.IsRegularSolOn T ![1, 0] x u →
          T ≤ ENNReal.ofReal (1 / 2) ∧ T < ⊤) := by
  intro 𝒞; refine ⟨by simpa [𝒞] using isCompact_closedDisk (R := 1) zero_le_one,
    by rw [annulusDriftPDVI_paramFeasibleSet.1]; exact Set.subset_univ _,
    fun y₀ hy₀ T x u hsolOn t ht0 htT ↦ ?_,
    ⟨by norm_num [𝒞], annulusDriftPDVI.mem_solSet_iff.mpr
      ⟨annulusDriftPDVI_mem_feasibleSet_iff.mpr (by norm_num),
        fun _ _ ↦ by rw [annulusDrift_evalF_sum]; norm_num⟩,
      fun T x u hT hreg ↦ thm6_counterexample_zero.2.2.2.2.2.2 T x u hT
        (annulusDriftPDVI.isRegularSolOn_iff.mp hreg).1⟩,
    ⟨by norm_num [𝒞], annulusDriftPDVI.mem_solSet_iff.mpr
      ⟨annulusDriftPDVI_mem_feasibleSet_iff.mpr (by norm_num), fun z hz ↦ by
        rw [annulusDriftPDVI_mem_feasibleSet_iff] at hz; rw [annulusDrift_evalF_sum]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_mul, add_zero]
        nlinarith [sq_nonneg (z 1), hz.2]⟩,
      fun T x u hreg ↦ by
        have h := (thm6_counterexample_nonzero_finite_blowup fun h ↦ by
          have := congrFun h 0; norm_num at this).2.2.2.2.2 T x u
          (annulusDriftPDVI.isRegularSolOn_iff.mp hreg).1
        norm_num at h; exact ⟨h.1, h.2.1⟩⟩⟩
  rcases eq_or_ne y₀ ![0, 0] with rfl | hy₀_ne
  · exact absurd hsolOn (thm6_counterexample_zero.2.2.2.2.2.2 T x u (pos_of_gt htT))
  · have hy₀_ne0 : y₀ ≠ 0 :=
      fun h ↦ hy₀_ne (by ext i; rcases fin2_cases i with rfl | rfl <;> simp [h])
    exact ((thm6_counterexample_nonzero_finite_blowup hy₀_ne0).2.2.2.2.2 T x u hsolOn).2.2
      t ht0 htT |>.trans hy₀

end AnnulusCounterexample

/-! ### 4. Convex `K = [-1, 1]` Planar Rotation Infinite-Switching Counterexample -/

section ConvexRotationCounterexample

/-- Two-dimensional PDVI system on the convex interval `K = [-1, 1]` with `F(x, u) = -x₀` and
rotational vector field `f(x, u) = (x₁, -x₀)`. -/
noncomputable def rotationSwitchPDVI : PDVISystem 2 1 2 where
  f := ![MvPolynomial.X (Sum.inl 1), -MvPolynomial.X (Sum.inl 0)]
  F := fun _ ↦ -MvPolynomial.X (Sum.inl 0)
  g := ![MvPolynomial.X 0 + 1, 1 - MvPolynomial.X 0]

private lemma rotationSwitchPDVI_g0 : rotationSwitchPDVI.g 0 = X 0 + 1 := rfl
private lemma rotationSwitchPDVI_g1 : rotationSwitchPDVI.g 1 = 1 - X 0 := rfl

private lemma rotationSwitchPDVI_evalF (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    rotationSwitchPDVI.evalF x u 0 = -x 0 := by
  rw [PDVISystem.evalF_apply]; dsimp only [rotationSwitchPDVI]; simp

/-- `rotationSwitchPDVI` is nonsingular over `ℂ`. -/
theorem rotationSwitchPDVI_isNonsingular : rotationSwitchPDVI.IsNonsingular :=
  unitInterval_isNonsingular rotationSwitchPDVI rotationSwitchPDVI_g0 rotationSwitchPDVI_g1

/-- `rotationSwitchPDVI` satisfies the Archimedean condition. -/
theorem rotationSwitchPDVI_satisfiesArchimedean : rotationSwitchPDVI.SatisfiesArchimedean :=
  unitInterval_satisfiesArchimedean rotationSwitchPDVI rotationSwitchPDVI_g0 rotationSwitchPDVI_g1

/-- `rotationSwitchPDVI` satisfies Assumption 1. -/
theorem rotationSwitchPDVI_satisfiesAssCore : rotationSwitchPDVI.SatisfiesAssCore :=
  unitInterval_satisfiesAssCore rotationSwitchPDVI rotationSwitchPDVI_g0 rotationSwitchPDVI_g1

/-- The constraint set `K = [-1, 1]` of `rotationSwitchPDVI` is convex with nonempty interior. -/
theorem rotationSwitchPDVI_convex_and_interior_nonempty :
    Convex ℝ rotationSwitchPDVI.feasibleSet ∧
      (interior rotationSwitchPDVI.feasibleSet).Nonempty :=
  ⟨unitInterval_convex _ rotationSwitchPDVI_g0 rotationSwitchPDVI_g1, ⟨![0], by
    rw [unitInterval_interior_feasibleSet _ rotationSwitchPDVI_g0 rotationSwitchPDVI_g1]
    norm_num⟩⟩

private lemma rotationSwitchPDVI_solSet_of_sign {x : Fin 2 → ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hxs : 0 < s * x 0) : rotationSwitchPDVI.solSet x = {![s]} := by
  have hK := @unitInterval_mem_feasibleSet_iff 2 rotationSwitchPDVI
    rotationSwitchPDVI_g0 rotationSwitchPDVI_g1
  ext u; rw [rotationSwitchPDVI.mem_solSet_iff, hK, mem_singleton_iff]
  simp only [Fin.sum_univ_one, rotationSwitchPDVI_evalF]; constructor
  · rintro ⟨⟨hu1, hu2⟩, hvi⟩
    have hs' := hvi ![s] (hK.mpr (by rcases hs with rfl | rfl <;> norm_num))
    ext i; obtain rfl := fin1_eq_zero i; simp only [Matrix.cons_val_zero] at hs' ⊢
    rcases hs with rfl | rfl <;>
      [exact le_antisymm hu2 (by nlinarith); exact le_antisymm (by nlinarith) hu1]
  · rintro rfl; refine ⟨by rcases hs with rfl | rfl <;> norm_num, fun z hz ↦ ?_⟩
    rw [hK] at hz; simp only [Matrix.cons_val_zero]
    rcases hs with rfl | rfl <;> nlinarith [hz.1, hz.2]

/-- When `x 0 > 0`, the unique VI solution for `rotationSwitchPDVI` is `![1]`. -/
theorem rotationSwitchPDVI_solSet_of_pos {x : Fin 2 → ℝ} (hx : 0 < x 0) :
    rotationSwitchPDVI.solSet x = {![1]} :=
  rotationSwitchPDVI_solSet_of_sign (Or.inl rfl) (by linarith)

/-- When `x 0 < 0`, the unique VI solution for `rotationSwitchPDVI` is `![-1]`. -/
theorem rotationSwitchPDVI_solSet_of_neg {x : Fin 2 → ℝ} (hx : x 0 < 0) :
    rotationSwitchPDVI.solSet x = {![-1]} :=
  rotationSwitchPDVI_solSet_of_sign (Or.inr rfl) (by linarith)

/-- When `x 0 = 0`, every feasible control `u ∈ K` solves the VI for `rotationSwitchPDVI`. -/
theorem rotationSwitchPDVI_solSet_of_zero {x : Fin 2 → ℝ} (hx : x 0 = 0) :
    rotationSwitchPDVI.solSet x = rotationSwitchPDVI.feasibleSet := by
  ext u; rw [rotationSwitchPDVI.mem_solSet_iff]
  simp only [Fin.sum_univ_one, rotationSwitchPDVI_evalF, hx, neg_zero, zero_mul, le_refl,
    implies_true, and_true]

/-- Parameter partition and bifurcation set of `rotationSwitchPDVI`. -/
theorem rotationSwitchPDVI_partition :
    rotationSwitchPDVI.paramFeasibleSet = Set.univ ∧
      rotationSwitchPDVI.contRegion = {x : Fin 2 → ℝ | x 0 = 0} ∧
      rotationSwitchPDVI.intRegion = ∅ ∧
      rotationSwitchPDVI.bdryRegion = {x : Fin 2 → ℝ | x 0 ≠ 0} ∧
      rotationSwitchPDVI.bifurcationSet = {x : Fin 2 → ℝ | x 0 = 0} := by
  have hparam : rotationSwitchPDVI.paramFeasibleSet = Set.univ := by
    ext x; simp only [rotationSwitchPDVI.mem_paramFeasibleSet_iff, mem_univ, iff_true]
    rcases lt_trichotomy (x 0) 0 with hn | hz | hp
    · exact ⟨![-1], by rw [rotationSwitchPDVI_solSet_of_neg hn]; rfl⟩
    · rw [rotationSwitchPDVI_solSet_of_zero hz]
      exact rotationSwitchPDVI_satisfiesAssCore.nonempty
    · exact ⟨![1], by rw [rotationSwitchPDVI_solSet_of_pos hp]; rfl⟩
  have hcont : rotationSwitchPDVI.contRegion = {x : Fin 2 → ℝ | x 0 = 0} := by
    ext x; simp only [rotationSwitchPDVI.mem_contRegion_iff, hparam, mem_univ, true_and,
      mem_ofPred_eq]; rcases lt_trichotomy (x 0) 0 with hn | hz | hp
    · rw [rotationSwitchPDVI_solSet_of_neg hn, TauCeti.semialgebraicDim_singleton]
      exact ⟨fun h ↦ by norm_num at h, fun hx0 ↦ absurd hx0 hn.ne⟩
    · rw [rotationSwitchPDVI_solSet_of_zero hz]; exact ⟨fun _ ↦ hz, fun _ ↦
        unitInterval_one_le_dim _ rotationSwitchPDVI_g0 rotationSwitchPDVI_g1⟩
    · rw [rotationSwitchPDVI_solSet_of_pos hp, TauCeti.semialgebraicDim_singleton]
      exact ⟨fun h ↦ by norm_num at h, fun hx0 ↦ absurd hx0 hp.ne'⟩
  have hint : rotationSwitchPDVI.intRegion = ∅ := by
    ext x; simp only [rotationSwitchPDVI.mem_intRegion_iff, Set.mem_sdiff, hparam, hcont,
      mem_univ, Set.mem_ofPred_eq, true_and, mem_empty_iff_false, iff_false, not_and,
      Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
    intro hx0 u hu
    rw [unitInterval_interior_feasibleSet _ rotationSwitchPDVI_g0 rotationSwitchPDVI_g1]
    rcases lt_or_gt_of_ne hx0 with hn | hp <;> [rw [rotationSwitchPDVI_solSet_of_neg hn] at hu;
      rw [rotationSwitchPDVI_solSet_of_pos hp] at hu] <;> rw [hu] <;> norm_num
  have hbdry : rotationSwitchPDVI.bdryRegion = {x : Fin 2 → ℝ | x 0 ≠ 0} := by
    ext x; simp only [rotationSwitchPDVI.mem_bdryRegion_iff, Set.mem_sdiff, hparam, hcont,
      mem_univ, mem_ofPred_eq, true_and]; refine ⟨fun ⟨hx0, _⟩ ↦ hx0, fun hx0 ↦ ⟨hx0, ?_⟩⟩
    rw [unitInterval_frontier_feasibleSet _ rotationSwitchPDVI_g0 rotationSwitchPDVI_g1]
    rcases lt_or_gt_of_ne hx0 with hn | hp <;> [rw [rotationSwitchPDVI_solSet_of_neg hn];
      rw [rotationSwitchPDVI_solSet_of_pos hp]] <;> simp
  have hcl_bdry : closure ({x : Fin 2 → ℝ | x 0 ≠ 0}) = Set.univ := by
    ext x; simp only [mem_univ, iff_true, Metric.mem_closure_iff]; intro ε hε
    by_cases hx0 : x 0 = 0
    · exact ⟨![ε / 2, x 1], by simp [(half_pos hε).ne'], (dist_pi_lt_iff hε).mpr fun i ↦ by
        rcases fin2_cases i with rfl | rfl <;>
          simp [hx0, Real.dist_eq, abs_of_pos (half_pos hε), half_lt_self hε, hε]⟩
    · exact ⟨x, hx0, by simpa using hε⟩
  have hopen_bdry : IsOpen {x : Fin 2 → ℝ | x 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
  exact ⟨hparam, hcont, hint, hbdry, by rw [rotationSwitchPDVI.bifurcationSet_def, hint,
    frontier_empty, hbdry, hcont, frontier, hcl_bdry, hopen_bdry.interior_eq]; ext x; simp⟩

private lemma rotationSwitchPDVI_evalf {x : Fin 2 → ℝ} {u : Fin 1 → ℝ} :
    rotationSwitchPDVI.evalf x u = ![x 1, -x 0] := by
  ext i; rcases fin2_cases i with rfl | rfl <;> simp [PDVISystem.evalf_apply, rotationSwitchPDVI]

private lemma rotation_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (![Real.cos s, -Real.sin s] : Fin 2 → ℝ))
      (![-Real.sin t, -Real.cos t] : Fin 2 → ℝ) t :=
  hasDerivAt_pi.mpr fun i ↦ by rcases fin2_cases i with rfl | rfl <;>
    [simpa using Real.hasDerivAt_cos t; exact (Real.hasDerivAt_sin t).neg]

private lemma rotation_isAC {b : ℝ} :
    ODE.IsAbsolutelyContinuousOn (fun s : ℝ ↦ (![Real.cos s, -Real.sin s] : Fin 2 → ℝ)) 0 b := by
  have hvc : Continuous fun s : ℝ ↦ (![-Real.sin s, -Real.cos s] : Fin 2 → ℝ) :=
    continuous_pi fun i ↦ by rcases fin2_cases i with rfl | rfl <;> fun_prop
  refine ⟨_, hvc.intervalIntegrable 0 b, fun t _ ↦ ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ rotation_hasDerivAt s)
    (hvc.intervalIntegrable 0 t)]; abel

private lemma rotationSwitchPDVI_norm_sq_const {b : ℝ} {x₀ : Fin 2 → ℝ}
    {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ}
    (hsol : rotationSwitchPDVI.IsCaratheodorySol b x₀ x u) :
    ∀ t ∈ Set.Icc 0 b, x t 0 ^ 2 + x t 1 ^ 2 = x₀ 0 ^ 2 + x₀ 1 ^ 2 := by
  rcases rotationSwitchPDVI.isCaratheodorySol_iff.mp hsol with ⟨hb, hx_ac, _, _, hderiv, _, hx0⟩
  have hdr : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 b)),
      HasDerivAt (fun t ↦ x t 0 ^ 2 + x t 1 ^ 2) 0 t := by
    filter_upwards [hderiv] with t hdt; rw [rotationSwitchPDVI_evalf] at hdt
    exact (((hasDerivAt_pi.mp hdt 0).pow 2).add ((hasDerivAt_pi.mp hdt 1).pow 2)).congr_deriv
      (by simp; ring)
  intro t ht; simpa [hx0] using eq_const_of_ae_deriv_zero hb
    (sum_sq_comp_ac (ac_interval_of_isAC hb hx_ac)) hdr ht.1 ht.2

private lemma rotationSwitchPDVI_caratheodorySol_eq_rotation {b : ℝ}
    {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ}
    (hsol : rotationSwitchPDVI.IsCaratheodorySol b ![1, 0] x u) :
    ∀ t ∈ Set.Icc 0 b, x t = ![Real.cos t, -Real.sin t] := by
  rcases rotationSwitchPDVI.isCaratheodorySol_iff.mp hsol with ⟨hb, hx_ac, _, _, hderiv, _, hx0⟩
  let y : ℝ → Fin 2 → ℝ := fun t ↦ x t - ![Real.cos t, -Real.sin t]
  let e : ℝ → ℝ := fun t ↦ y t 0 ^ 2 + y t 1 ^ 2
  have he_AC : AbsolutelyContinuousOnInterval e 0 b :=
    sum_sq_comp_ac ((ac_interval_of_isAC hb hx_ac).sub (ac_interval_of_isAC hb rotation_isAC))
  have hde : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 b)), HasDerivAt e 0 t := by
    filter_upwards [hderiv] with t hdt; rw [rotationSwitchPDVI_evalf] at hdt
    exact ((((hasDerivAt_pi.mp hdt 0).sub (Real.hasDerivAt_cos t)).pow 2).add
      (((hasDerivAt_pi.mp hdt 1).sub (Real.hasDerivAt_sin t).neg).pow 2)).congr_deriv (by
      simp only [Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  intro t ht; have het : e t = 0 :=
    (eq_const_of_ae_deriv_zero hb he_AC hde ht.1 ht.2).trans (by simp [e, y, hx0])
  have hy (i : Fin 2) : y t i = 0 := by
    rcases fin2_cases i with rfl | rfl <;>
      nlinarith [sq_nonneg (y t 0), sq_nonneg (y t 1), het]
  ext i; rcases fin2_cases i with rfl | rfl <;> exact sub_eq_zero.mp (hy _)

/-- Existence of a global regular solution on `[0, ∞)` for `rotationSwitchPDVI` from `(1, 0)`. -/
theorem rotationSwitchPDVI_exists_regularSolOn_top :
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos t, -Real.sin t]
    let u : ℝ → Fin 1 → ℝ := fun t ↦ if 0 ≤ Real.cos t then ![1] else ![-1]
    rotationSwitchPDVI.IsRegularSolOn ⊤ ![1, 0] x u ∧
      u 0 = ![1] ∧ ContinuousWithinAt u (Set.Ici 0) 0 := by
  intro x u
  have hposF {F : Filter ℝ} (hF : ∀ᶠ s in F, 0 < Real.cos s) : ∃ l, Tendsto u F (𝓝 l) :=
    ⟨![1], tendsto_const_nhds.congr' (hF.mono fun s hs ↦ by simp [u, hs.le])⟩
  have hnegF {F : Filter ℝ} (hF : ∀ᶠ s in F, Real.cos s < 0) : ∃ l, Tendsto u F (𝓝 l) :=
    ⟨![-1], tendsto_const_nhds.congr' (hF.mono fun s hs ↦ by simp [u, not_le_of_gt hs])⟩
  have hvi_all (t : ℝ) : u t ∈ rotationSwitchPDVI.solSet (x t) := by
    rcases lt_trichotomy (Real.cos t) 0 with hn | hz | hp
    · rw [show u t = ![-1] by simp [u, not_le_of_gt hn],
        rotationSwitchPDVI_solSet_of_neg (by simpa [x] using hn)]; rfl
    · rw [show u t = ![1] by simp [u, hz.ge],
        rotationSwitchPDVI_solSet_of_zero (by simpa [x] using hz)]
      exact (unitInterval_mem_feasibleSet_iff _ rotationSwitchPDVI_g0
        rotationSwitchPDVI_g1).mpr (by norm_num)
    · rw [show u t = ![1] by simp [u, hp.le],
        rotationSwitchPDVI_solSet_of_pos (by simpa [x] using hp)]; rfl
  have hcarOn : rotationSwitchPDVI.IsCaratheodorySolOn ⊤ ![1, 0] x u :=
    rotationSwitchPDVI.isCaratheodorySolOn_iff.mpr ⟨WithTop.top_pos, fun b hb _ ↦
      rotationSwitchPDVI.isCaratheodorySol_iff.mpr ⟨hb, rotation_isAC,
        (Measurable.piecewise (measurableSet_le measurable_const Real.continuous_cos.measurable)
          measurable_const measurable_const).nullMeasurable,
        ⟨1, Eventually.of_forall fun t ↦ by
          dsimp only [u]; split_ifs <;> rw [pi_norm_le_iff_of_nonneg zero_le_one] <;>
            intro i <;> obtain rfl := fin1_eq_zero i <;> norm_num⟩,
        Eventually.of_forall fun t ↦ by
          rw [rotationSwitchPDVI_evalf]; simpa [x] using rotation_hasDerivAt t,
        Eventually.of_forall hvi_all,
        by ext i; rcases fin2_cases i with rfl | rfl <;> simp [x]⟩, fun t _ _ ↦ hvi_all t⟩
  have hpc : IsPiecewiseContinuousOn u (Set.Ici 0) := by
    have hzero_fin (a b : ℝ) : ({t ∈ Set.Icc a b | Real.cos t = 0}).Finite := by
      refine ((Set.finite_Icc ⌊a / Real.pi - 1 / 2⌋ ⌈b / Real.pi - 1 / 2⌉).image
        fun k : ℤ ↦ (2 * (k : ℝ) + 1) * Real.pi / 2).subset fun t ⟨ht, hcos⟩ ↦ ?_
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
      have h1 : a / Real.pi ≤ (2 * (k : ℝ) + 1) / 2 :=
        (div_le_iff₀ Real.pi_pos).mpr (by linarith [hk ▸ ht.1])
      have h2 : (2 * (k : ℝ) + 1) / 2 ≤ b / Real.pi :=
        (le_div_iff₀ Real.pi_pos).mpr (by linarith [hk ▸ ht.2])
      exact ⟨k, ⟨Int.cast_le.mp ((Int.floor_le _).trans (by linarith)), Int.cast_le.mp
        ((by linarith : (k : ℝ) ≤ b / Real.pi - 1 / 2).trans (Int.le_ceil _))⟩, hk.symm⟩
    have hcos_sign {c : ℝ} (hc : c ≠ 0) {F : Filter ℝ} (hF : ∀ᶠ s in F, 0 < c * Real.cos s) :=
      (lt_or_gt_of_ne hc).elim (fun h ↦ hnegF (hF.mono fun _ hp ↦ neg_of_mul_pos_right hp h.le))
        fun h ↦ hposF (hF.mono fun _ hp ↦ pos_of_mul_pos_right hp h.le)
    have hlim (t : ℝ) :
        (∃ l, Tendsto u (𝓝[<] t) (𝓝 l)) ∧ (∃ r, Tendsto u (𝓝[>] t) (𝓝 r)) := by
      rcases lt_trichotomy (Real.cos t) 0 with hn | hz | hp
      · have h := (isOpen_lt Real.continuous_cos continuous_const).mem_nhds hn
        exact ⟨hnegF (nhdsWithin_le_nhds h), hnegF (nhdsWithin_le_nhds h)⟩
      · have hsin : Real.sin t ≠ 0 := fun h ↦ by nlinarith [Real.sin_sq_add_cos_sq t]
        refine ⟨hcos_sign hsin (Filter.eventually_of_mem
            (Ioo_mem_nhdsLT (sub_lt_self t Real.pi_pos)) fun s hs ↦ ?_),
          hcos_sign (neg_ne_zero.mpr hsin) (Filter.eventually_of_mem
            (Ioo_mem_nhdsGT (lt_add_of_pos_right t Real.pi_pos)) fun s hs ↦ ?_)⟩
        · rw [show Real.cos s = Real.sin t * Real.sin (t - s) by
            conv_lhs => rw [show s = t - (t - s) by ring]
            rw [Real.cos_sub, hz, zero_mul, zero_add], ← mul_assoc]
          exact mul_pos (mul_self_pos.mpr hsin)
            (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.2) (by linarith [hs.1]))
        · rw [show Real.cos s = -(Real.sin t * Real.sin (s - t)) by
            conv_lhs => rw [show s = (s - t) + t by ring]
            rw [Real.cos_add, hz, mul_zero, zero_sub]; ring, neg_mul_neg, ← mul_assoc]
          exact mul_pos (mul_self_pos.mpr hsin)
            (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.1) (by linarith [hs.2]))
      · have h := (isOpen_lt continuous_const Real.continuous_cos).mem_nhds hp
        exact ⟨hposF (nhdsWithin_le_nhds h), hposF (nhdsWithin_le_nhds h)⟩
    rw [isPiecewiseContinuousOn_iff]
    refine ⟨fun a b _ _ ↦ (hzero_fin a b).subset fun t ⟨ht, hab⟩ ↦ ⟨hab, ?_⟩,
      fun _ _ _ _ ↦ ⟨fun t _ ↦ (hlim t).1, fun t _ ↦ (hlim t).2⟩⟩
    rw [mem_discontSetWithin_iff] at ht; by_contra hne; apply ht.2
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact continuousWithinAt_of_eventuallyEq_const ![-1] (Filter.eventually_of_mem
        ((isOpen_lt Real.continuous_cos continuous_const).mem_nhds hn)
        fun s hs ↦ by simp [u, not_le_of_gt hs])
    · exact continuousWithinAt_of_eventuallyEq_const ![1] (Filter.eventually_of_mem
        ((isOpen_lt continuous_const Real.continuous_cos).mem_nhds hp)
        fun s hs ↦ by simp [u, hs.le])
  rw [rotationSwitchPDVI.isRegularSolOn_iff,
    show {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ⊤} = Set.Ici 0 by ext t; simp]
  exact ⟨⟨hcarOn, hpc⟩, by simp [u], continuousWithinAt_of_eventuallyEq_const ![1]
    (Filter.eventually_of_mem (((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage
      Real.continuous_cos).mem_nhds (by simp)) fun s hs ↦ by simp [u, hs.le])⟩

private lemma rotationSwitchPDVI_infinite_discont {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ}
    (hcarOn : rotationSwitchPDVI.IsCaratheodorySolOn ⊤ ![1, 0] x u) :
    (∀ t ≥ 0, x t = ![Real.cos t, -Real.sin t]) ∧
      (discontSetWithin u (Set.Ici 0)).Infinite := by
  have hcarOn' := rotationSwitchPDVI.isCaratheodorySolOn_iff.mp hcarOn
  have hx_eq : ∀ t ≥ 0, x t = ![Real.cos t, -Real.sin t] := fun t ht ↦
    rotationSwitchPDVI_caratheodorySol_eq_rotation
      (hcarOn'.2.1 (t + 1) (by linarith) ENNReal.ofReal_lt_top) t ⟨ht, by linarith⟩
  refine ⟨hx_eq, ?_⟩; let tk : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1 / 2) * Real.pi
  refine (Set.infinite_range_of_injective (f := tk) fun k₁ k₂ h ↦ by
    exact_mod_cast (by linarith [mul_right_cancel₀ Real.pi_ne_zero h] : (k₁ : ℝ) = k₂)).mono ?_
  rintro _ ⟨k, rfl⟩; rw [mem_discontSetWithin_iff]
  have hpi := Real.pi_pos; have htk0 : 0 < tk k := by dsimp only [tk]; positivity
  refine ⟨htk0.le, fun hcont ↦ ?_⟩
  have hIooL := Ioo_mem_nhdsLT (by linarith : tk k - Real.pi / 2 < tk k)
  have hsubL : Set.Ioo (tk k - Real.pi / 2) (tk k) ⊆ Set.Ici 0 := fun s hs ↦ by
    have h0 : 0 ≤ tk k - Real.pi / 2 := by
      rw [show tk k - Real.pi / 2 = 2 * (k : ℝ) * Real.pi by dsimp only [tk]; ring]
      positivity
    exact h0.trans hs.1.le
  have hIooR := Ioo_mem_nhdsGT (by linarith : tk k < tk k + Real.pi / 2)
  have hsubR : Set.Ioo (tk k) (tk k + Real.pi / 2) ⊆ Set.Ici 0 := fun s hs ↦ (htk0.trans hs.1).le
  have huL : u =ᶠ[𝓝[<] (tk k)] fun _ ↦ ![1] := Filter.eventually_of_mem hIooL fun s hs ↦ by
    have hcos : 0 < Real.cos s := by
      rw [show s = (s - 2 * (k : ℝ) * Real.pi) + k * (2 * Real.pi) by ring,
        Real.cos_periodic.nat_mul k]; dsimp only [tk] at hs
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, hpi], by linarith [hs.2]⟩
    have hus := hcarOn'.2.2 s (hsubL hs) ENNReal.ofReal_lt_top
    rwa [rotationSwitchPDVI_solSet_of_pos (by rw [hx_eq s (hsubL hs)]; simpa using hcos),
      mem_singleton_iff] at hus
  have huR : u =ᶠ[𝓝[>] (tk k)] fun _ ↦ ![-1] := Filter.eventually_of_mem hIooR fun s hs ↦ by
    have hcos : Real.cos s < 0 := by
      rw [show s = ((s - (2 * (k : ℝ) + 1) * Real.pi) + Real.pi) + k * (2 * Real.pi) by ring,
        Real.cos_periodic.nat_mul k, Real.cos_add_pi]; dsimp only [tk] at hs
      exact neg_neg_of_pos <|
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2, hpi]⟩
    have hus := hcarOn'.2.2 s (hsubR hs) ENNReal.ofReal_lt_top
    rwa [rotationSwitchPDVI_solSet_of_neg (by rw [hx_eq s (hsubR hs)]; simpa using hcos),
      mem_singleton_iff] at hus
  have h0 := congrFun ((tendsto_const_nhds_iff.mp ((hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr
    (Filter.mem_of_superset hIooL hsubL))).congr' huL)).trans
    (tendsto_const_nhds_iff.mp ((hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr
    (Filter.mem_of_superset hIooR hsubR))).congr' huR)).symm) 0; norm_num at h0

/-- Refutation of regular and global finite-switching existence on `rotationSwitchPDVI`. -/
theorem thm7_thm8_counterexample_convex_rotation :
    let 𝒞 : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}
    rotationSwitchPDVI.SatisfiesAssCore ∧ rotationSwitchPDVI.IsNonsingular ∧
      rotationSwitchPDVI.SatisfiesArchimedean ∧ Convex ℝ rotationSwitchPDVI.feasibleSet ∧
      (interior rotationSwitchPDVI.feasibleSet).Nonempty ∧
      IsCompact 𝒞 ∧ 𝒞 ⊆ rotationSwitchPDVI.paramFeasibleSet ∧
      (∀ y₀ ∈ 𝒞, ∀ (T : ℝ≥0∞) (x : ℝ → Fin 2 → ℝ) (u : ℝ → Fin 1 → ℝ),
        rotationSwitchPDVI.IsCaratheodorySolOn T y₀ x u →
        ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → x t ∈ 𝒞) ∧
      ((![1, 0] : Fin 2 → ℝ) ∈ 𝒞 ∧ (![1] : Fin 1 → ℝ) ∈ rotationSwitchPDVI.solSet ![1, 0]) ∧
      (∃ x u, rotationSwitchPDVI.IsRegularSolOn ⊤ ![1, 0] x u ∧
        u 0 = ![1] ∧ ContinuousWithinAt u (Set.Ici 0) 0) ∧
      (∀ (x : ℝ → Fin 2 → ℝ) (u : ℝ → Fin 1 → ℝ),
        rotationSwitchPDVI.IsCaratheodorySolOn ⊤ ![1, 0] x u →
        (∀ t ≥ 0, x t = ![Real.cos t, -Real.sin t]) ∧
        (discontSetWithin u (Set.Ici 0)).Infinite) ∧
      (∀ (T : ℝ≥0∞) (x : ℝ → Fin 2 → ℝ) (u : ℝ → Fin 1 → ℝ),
        rotationSwitchPDVI.IsRegularSolOn T ![1, 0] x u →
        ¬ (T = ⊤ ∧ (discontSetWithin u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}).Finite)) := by
  intro 𝒞; refine ⟨rotationSwitchPDVI_satisfiesAssCore, rotationSwitchPDVI_isNonsingular,
    rotationSwitchPDVI_satisfiesArchimedean, rotationSwitchPDVI_convex_and_interior_nonempty.1,
    rotationSwitchPDVI_convex_and_interior_nonempty.2,
    by simpa [𝒞] using isCompact_closedDisk (R := 1) zero_le_one,
    by rw [rotationSwitchPDVI_partition.1]; exact Set.subset_univ _,
    fun y₀ hy₀ T x u hsolOn t ht0 htT ↦ ?_,
    ⟨by norm_num [𝒞], by rw [rotationSwitchPDVI_solSet_of_pos (by norm_num)]; rfl⟩,
    ⟨_, _, rotationSwitchPDVI_exists_regularSolOn_top⟩,
    fun x u hcarOn ↦ rotationSwitchPDVI_infinite_discont hcarOn,
    fun T x u hreg ⟨hT, hfin⟩ ↦ ?_⟩
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rwa [caratheodorySolOn_init rotationSwitchPDVI hsolOn]
    · have heq := rotationSwitchPDVI_norm_sq_const
        ((rotationSwitchPDVI.isCaratheodorySolOn_iff.mp hsolOn).2.1 t ht_pos htT) t ⟨ht0, le_rfl⟩
      simpa [𝒞, heq] using hy₀
  · subst hT
    rw [show {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ⊤} = Set.Ici 0 by ext t; simp] at hfin
    exact (rotationSwitchPDVI_infinite_discont
      (rotationSwitchPDVI.isRegularSolOn_iff.mp hreg).1).2 hfin

end ConvexRotationCounterexample

end Papers.arxiv_2606_09609
