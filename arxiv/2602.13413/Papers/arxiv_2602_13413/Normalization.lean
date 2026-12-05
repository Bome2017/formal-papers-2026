module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, James Demmel, Javad Lavaei,
   "Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically
   Preconditioned SGD under Heavy-Tailed Noise", arXiv:2602.13413 (v1),
   https://arxiv.org/abs/2602.13413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.HilbertVonBahr
public import Papers.arxiv_2602_13413.Preconditioner

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Robustness and Momentum Error Analysis of Normalized Stochastically Preconditioned SGD

This module formalizes the scalar and vector Burkholder-type martingale inequalities, the
single-step and telescoped descent bounds for normalized stochastically preconditioned updates,
the momentum-error unrolling and heavy-tailed noise bounds, and the accumulated expected
gradient-norm bound in `arXiv:2602.13413v1`, proved under standard Lean axioms. The parameter-known
and parameter-unknown convergence rate theorems are proved in
`Papers.arxiv_2602_13413.NormalizationRates`.

## Main declarations

* `Papers.arxiv_2602_13413.scalar_burkholder_ineq`,
  `Papers.arxiv_2602_13413.vector_burkholder_ineq`: scalar and finite-dimensional Euclidean
  Burkholder / von Bahr–Esseen `L^p` martingale-difference inequalities (`1 < p ≤ 2`).
* `Papers.arxiv_2602_13413.spsgdNormStep_descent_le`,
  `Papers.arxiv_2602_13413.spsgd_pathwise_sum_norm_grad_le`,
  `Papers.arxiv_2602_13413.spsgd_sum_expected_norm_grad_le`: single-step descent and pathwise /
  expected accumulated gradient-norm bounds controlled by `√κ_D`.
* `Papers.arxiv_2602_13413.spsgdMomentumErr_eq_unroll`,
  `Papers.arxiv_2602_13413.spsgd_expected_weighted_noise_le`,
  `Papers.arxiv_2602_13413.spsgd_expected_momentumErr_le`: exact momentum-error recursion
  unrolling, weighted martingale-noise `L^1` bound, and expected momentum-error bound.
* `Papers.arxiv_2602_13413.spsgd_accumulated_grad_bound`: accumulated expected gradient-norm
  bound combining step normalization and momentum error control.

## Source correspondence

* `sec/3_algo_design.tex` (`arXiv:2602.13413v1`): `\label{lemma:normalization1}`,
  `\label{Burkholder}`.
* `sec/appendix_B.tex` (`arXiv:2602.13413v1`): `\label{lemma:append1}`,
  `\label{lemma:append3}`.
* `sec/appendix_D.tex` (`arXiv:2602.13413v1`): `\label{append_C:lemma1}`, `\label{append_C:lemma2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13413

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### Scalar and vector Burkholder-type martingale inequalities -/

section BurkholderInequalities

/-- Scalar Burkholder-type `L^p` martingale-difference inequality for `1 < p ≤ 2`:
`𝔼[|∑_{k=0}^{T-1} X_k|^p] ≤ 2^(2 - p) ∑_{k=0}^{T-1} 𝔼[|X_k|^p]`. -/
theorem scalar_burkholder_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {X : ℕ → Ω → ℝ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ |X k ω| ^ p) μ) :
    ∫ ω, |∑ k ∈ Finset.range T, X k ω| ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, |X k ω| ^ p ∂μ := by
  simpa only [martingaleSum_def] using
    hX.integral_abs_martingaleSum_rpow_le hp₁ hp₂ hint

/-- Vector-valued Burkholder-type `L^p` martingale-difference inequality in `EuclideanSpace ℝ ι`
for `1 < p ≤ 2`: `𝔼[‖∑_{k=0}^{T-1} X_k‖^p] ≤ 2^(2 - p) ∑_{k=0}^{T-1} 𝔼[‖X_k‖^p]`. -/
theorem vector_burkholder_ineq {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    ∫ ω, ‖∑ k ∈ Finset.range T, X k ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ := by
  simpa only [martingaleSum_def] using
    hX.integral_norm_martingaleSum_rpow_le hp₁.le hp₂ hint

end BurkholderInequalities

/-! ### Finite-sum, bounded-step trajectory, and integrability helpers -/

section TrajectoryHelpers

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, g t = ∑ j ∈ Finset.range n, g (j + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.sum_range_succ, ih]

private lemma sum_Icc_one_sub {G : Type*} [AddCommGroup G] (g : ℕ → G) {T : ℕ} (hT : 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, (g k - g (k + 1)) = g 1 - g (T + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih (Nat.succ_pos n)]
    abel

private lemma integrable_sum_finset {Ω α E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω} (s : Finset α) {g : α → Ω → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha := hg a (Finset.mem_insert_self a t)
    have ht := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (ha.add ht).congr (.of_forall fun ω ↦ by
      rw [Pi.add_apply]
      dsimp only
      rw [Finset.sum_insert hat])

private lemma integral_sum_finset {Ω α E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} (s : Finset α) {g : α → Ω → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha := hg a (Finset.mem_insert_self a t)
    have ht : Integrable (fun ω ↦ ∑ i ∈ t, g i ω) μ :=
      integrable_sum_finset t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun ω ↦ ∑ i ∈ insert a t, g i ω) =
        fun ω ↦ g a ω + ∑ i ∈ t, g i ω := funext fun ω ↦ Finset.sum_insert hat
    rw [hcongr, integral_add ha ht, Finset.sum_insert hat,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma integrable_spsgdMomentum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {μ : Measure Ω} (θ : ℝ) {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {T : ℕ}
    (hg_int : ∀ j ∈ Finset.Icc 1 T, Integrable (gBar j) μ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    Integrable (spsgdMomentum θ gBar k) μ := by
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hkT⟩ := hk
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : Integrable (gBar 1) μ := hg_int 1 (Finset.mem_Icc.mpr ⟨le_rfl, hkT⟩)
      exact h1.congr (.of_forall fun ω ↦ (spsgdMomentum_one θ gBar ω).symm)
    | succ m =>
      have hm_int : Integrable (spsgdMomentum θ gBar (m + 1)) μ :=
        ih (Nat.succ_pos m) (by omega)
      have hg_m2 : Integrable (gBar (m + 2)) μ :=
        hg_int (m + 2) (Finset.mem_Icc.mpr ⟨by omega, hkT⟩)
      exact ((hm_int.smul θ).add (hg_m2.smul (1 - θ))).congr
        (.of_forall fun ω ↦ (spsgdMomentum_succ θ gBar (m + 1) ω).symm)

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

private lemma norm_spsgdNormStep_sub_le_abs (η : ℝ) (x : EuclideanSpace ℝ ι)
    (D : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    ‖spsgdNormStep η x D m - x‖ ≤ |η| := by
  rw [spsgdNormStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_div, abs_norm]
  by_cases hDm : D.toEuclideanLin m = 0
  · rw [hDm, norm_zero, div_zero, zero_mul]
    exact abs_nonneg η
  · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hDm)]

private lemma norm_spsgdIterates_sub_init_le (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ) (k : ℕ) (ω : Ω) :
    ‖spsgdIterates x₁ θ η gBar D k ω - x₁‖ ≤ (k : ℝ) * |η| := by
  induction k with
  | zero =>
    rw [spsgdIterates_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    cases n with
    | zero =>
      rw [Nat.zero_add, spsgdIterates_one, sub_self, norm_zero, Nat.cast_one, one_mul]
      exact abs_nonneg η
    | succ m =>
      have hstep := norm_spsgdNormStep_sub_le_abs η
        (spsgdIterates x₁ θ η gBar D (m + 1) ω) (D (m + 1) ω) (spsgdMomentum θ gBar (m + 1) ω)
      rw [← spsgdIterates_succ_of_pos x₁ θ η gBar D (Nat.succ_pos m) ω] at hstep
      calc
        ‖spsgdIterates x₁ θ η gBar D (m + 2) ω - x₁‖
          ≤ ‖spsgdIterates x₁ θ η gBar D (m + 2) ω -
              spsgdIterates x₁ θ η gBar D (m + 1) ω‖ +
            ‖spsgdIterates x₁ θ η gBar D (m + 1) ω - x₁‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ |η| + ((m + 1 : ℕ) : ℝ) * |η| := add_le_add hstep ih
        _ = ((m + 2 : ℕ) : ℝ) * |η| := by push_cast; ring

private lemma stronglyMeasurable_grad_spsgdIterates {ℱ : Filtration ℕ mΩ}
    {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → Matrix ι ι ℝ}
    {T : ℕ} (hg : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (gBar j))
    (hD : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (D j))
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T + 1) :
    StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradient f (spsgdIterates x₁ θ η gBar D k ω)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Nat.add_sub_cancel]
  have hmT : m ≤ T := by omega
  have hx : StronglyMeasurable[ℱ m] (spsgdIterates x₁ θ η gBar D (m + 1)) :=
    stronglyMeasurable_spsgdIterates x₁ θ η
      (fun j hj1 hjm ↦ hg j (Finset.mem_Icc.mpr ⟨hj1, hjm.trans hmT⟩))
      (fun j hj1 hjm ↦ hD j (Finset.mem_Icc.mpr ⟨hj1, hjm.trans hmT⟩))
  exact hsmooth.continuous_grad.comp_stronglyMeasurable hx

private lemma integrable_grad_spsgdIterates (μ : Measure Ω) [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → Matrix ι ι ℝ}
    {T : ℕ} (hg : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (gBar j))
    (hD : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (D j))
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T + 1) :
    Integrable (fun ω ↦ gradient f (spsgdIterates x₁ θ η gBar D k ω)) μ := by
  have hsm := (stronglyMeasurable_grad_spsgdIterates hsmooth x₁ θ η hg hD hk1 hkT).mono
    (ℱ.le (k - 1))
  refine Integrable.of_bound hsm.aestronglyMeasurable
    (‖gradient f x₁‖ + L * ((k : ℝ) * |η|)) (.of_forall fun ω ↦ ?_)
  have hstep := norm_spsgdIterates_sub_init_le x₁ θ η gBar D k ω
  have hlip := hsmooth.lipschitz (spsgdIterates x₁ θ η gBar D k ω) x₁
  calc
    ‖gradient f (spsgdIterates x₁ θ η gBar D k ω)‖
      ≤ ‖gradient f x₁‖ +
          ‖gradient f (spsgdIterates x₁ θ η gBar D k ω) - gradient f x₁‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (gradient f x₁)
            (gradient f (spsgdIterates x₁ θ η gBar D k ω) - gradient f x₁)
    _ ≤ ‖gradient f x₁‖ + L * ‖spsgdIterates x₁ θ η gBar D k ω - x₁‖ :=
      add_le_add le_rfl hlip
    _ ≤ ‖gradient f x₁‖ + L * ((k : ℝ) * |η|) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep hsmooth.nonneg)

private lemma integrable_spsgdMomentumErr {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → Matrix ι ι ℝ}
    {T : ℕ} (hg_meas : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (gBar j))
    (hg_int : ∀ j ∈ Finset.Icc 1 T, Integrable (gBar j) μ)
    (hD_meas : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (D j))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    Integrable (spsgdMomentumErr f x₁ θ η gBar D k) μ := by
  have hk_pair := Finset.mem_Icc.mp hk
  have hm := integrable_spsgdMomentum θ hg_int hk
  have hg := integrable_grad_spsgdIterates μ hsmooth x₁ θ η hg_meas hD_meas
    hk_pair.1 (by omega)
  exact (hm.sub hg).congr (.of_forall fun ω ↦ (spsgdMomentumErr_def f x₁ θ η gBar D k ω).symm)

end TrajectoryHelpers

/-! ### Robustness of step normalization: single-step, pathwise, and expected bounds -/

section StepNormalizationBounds

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Single-step descent bound for normalized preconditioned updates: for any `L`-smooth `f`,
`0 ≤ η`, and symmetric positive-definite `D` with `D.l2CondNumber ≤ κ_D`,
`f (spsgdNormStep η x D m) ≤ f x - η ‖∇f(x)‖ / √κ_D + 2 η ‖m - ∇f(x)‖ + η^2 L / 2`. -/
theorem spsgdNormStep_descent_le {f : EuclideanSpace ℝ ι → ℝ} {L η κ_D : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hη : 0 ≤ η)
    (D : Matrix ι ι ℝ) (hPD : D.PosDef) (hcond : D.l2CondNumber ≤ κ_D)
    (x m : EuclideanSpace ℝ ι) :
    f (spsgdNormStep η x D m) ≤
      f x - η * ‖gradient f x‖ / Real.sqrt κ_D +
        2 * η * ‖m - gradient f x‖ + η ^ 2 * L / 2 := by
  have hmin_pos : 0 < hPD.isHermitian.minEigenvalue := hPD.minEigenvalue_pos
  have hmin_le_max : hPD.isHermitian.minEigenvalue ≤ hPD.isHermitian.maxEigenvalue :=
    hPD.isHermitian.minEigenvalue_le_maxEigenvalue
  have hmax_pos : 0 < hPD.isHermitian.maxEigenvalue := hmin_pos.trans_le hmin_le_max
  have hcond_eq := PosDef.maxEigenvalue_div_minEigenvalue_eq_l2CondNumber hPD
  have hone_le_cond : 1 ≤ D.l2CondNumber := by
    rw [← hcond_eq]
    exact (one_le_div hmin_pos).mpr hmin_le_max
  have hone_le_κ : 1 ≤ κ_D := hone_le_cond.trans hcond
  have hone_le_sqrt_κ : 1 ≤ Real.sqrt κ_D := by
    simpa using Real.sqrt_le_sqrt hone_le_κ
  have hsqrt_κ_pos : 0 < Real.sqrt κ_D := zero_lt_one.trans_le hone_le_sqrt_κ
  have hL_nn : 0 ≤ L := hsmooth.nonneg
  by_cases hm0 : m = 0
  · subst hm0
    have hstep0 : spsgdNormStep η x D 0 = x := by simp
    rw [hstep0, zero_sub, norm_neg]
    have hdiv : η * ‖gradient f x‖ / Real.sqrt κ_D ≤ η * ‖gradient f x‖ :=
      div_le_self (mul_nonneg hη (norm_nonneg _)) hone_le_sqrt_κ
    have hsq_nn : 0 ≤ η ^ 2 * L / 2 := by positivity
    have hgn_nn : 0 ≤ η * ‖gradient f x‖ := mul_nonneg hη (norm_nonneg _)
    linarith
  · have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
    have hsqrt_min_pos : 0 < Real.sqrt hPD.isHermitian.minEigenvalue :=
      Real.sqrt_pos.mpr hmin_pos
    have hsqrt_max_pos : 0 < Real.sqrt hPD.isHermitian.maxEigenvalue :=
      Real.sqrt_pos.mpr hmax_pos
    have hsqrt_m_pos : 0 < ‖(CFC.sqrt D).toEuclideanLin m‖ :=
      (mul_pos hsqrt_min_pos hm_pos).trans_le (PosDef.sqrt_minEigenvalue_mul_norm_le hPD m)
    have hDm_ne : D.toEuclideanLin m ≠ 0 := by
      intro hzero
      have hq := inner_toEuclideanLin_eq_norm_sqrt_sq hPD.posSemidef m
      rw [hzero, inner_zero_right] at hq
      linarith [sq_pos_of_pos hsqrt_m_pos]
    have hDm_pos : 0 < ‖D.toEuclideanLin m‖ := norm_pos_iff.mpr hDm_ne
    let y := spsgdNormStep η x D m
    let ε := m - gradient f x
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x y
    have hy_norm : ‖y - x‖ = η := norm_spsgdNormStep_sub_eq hη x D hDm_ne
    have hinner_eq : ⟪gradient f x, y - x⟫_ℝ =
        -(η * (⟪m, D.toEuclideanLin m⟫_ℝ / ‖D.toEuclideanLin m‖)) +
          η * (⟪ε, D.toEuclideanLin m⟫_ℝ / ‖D.toEuclideanLin m‖) := by
      have hy_sub : y - x = (-(η / ‖D.toEuclideanLin m‖)) • D.toEuclideanLin m := by
        dsimp only [y]
        rw [spsgdNormStep_def, sub_sub_cancel_left, neg_smul]
      have hg_eq : gradient f x = m - ε := by simp [ε]
      rw [hy_sub, hg_eq, inner_smul_right, inner_sub_left]
      ring
    have herr_term : ⟪ε, D.toEuclideanLin m⟫_ℝ / ‖D.toEuclideanLin m‖ ≤ ‖ε‖ := by
      rw [div_le_iff₀ hDm_pos]
      exact real_inner_le_norm ε (D.toEuclideanLin m)
    have hm_quad :
        ‖(CFC.sqrt D).toEuclideanLin m‖ / Real.sqrt hPD.isHermitian.maxEigenvalue ≤
          ⟪m, D.toEuclideanLin m⟫_ℝ / ‖D.toEuclideanLin m‖ := by
      rw [inner_toEuclideanLin_eq_norm_sqrt_sq hPD.posSemidef m]
      have hD_ub := PosDef.norm_toEuclideanLin_le_sqrt_maxEigenvalue_mul_sqrt hPD m
      calc
        ‖(CFC.sqrt D).toEuclideanLin m‖ / Real.sqrt hPD.isHermitian.maxEigenvalue
          = ‖(CFC.sqrt D).toEuclideanLin m‖ ^ 2 /
              (Real.sqrt hPD.isHermitian.maxEigenvalue * ‖(CFC.sqrt D).toEuclideanLin m‖) := by
            rw [sq, mul_div_mul_right _ _ hsqrt_m_pos.ne']
        _ ≤ ‖(CFC.sqrt D).toEuclideanLin m‖ ^ 2 / ‖D.toEuclideanLin m‖ :=
            div_le_div_of_nonneg_left (sq_nonneg _) hDm_pos hD_ub
    have htri :
        ‖(CFC.sqrt D).toEuclideanLin (gradient f x)‖ -
            ‖(CFC.sqrt D).toEuclideanLin ε‖ ≤
          ‖(CFC.sqrt D).toEuclideanLin m‖ := by
      have hlin : (CFC.sqrt D).toEuclideanLin (gradient f x) =
          (CFC.sqrt D).toEuclideanLin m - (CFC.sqrt D).toEuclideanLin ε := by
        rw [← map_sub]
        congr 1
        simp [ε]
      linarith [hlin ▸ norm_sub_le ((CFC.sqrt D).toEuclideanLin m)
        ((CFC.sqrt D).toEuclideanLin ε)]
    have herr_sqrt :
        ‖(CFC.sqrt D).toEuclideanLin ε‖ / Real.sqrt hPD.isHermitian.maxEigenvalue ≤ ‖ε‖ := by
      rw [div_le_iff₀ hsqrt_max_pos]
      simpa only [mul_comm] using PosDef.norm_sqrt_le_sqrt_maxEigenvalue_mul hPD ε
    have hgrad_sqrt :
        ‖gradient f x‖ / Real.sqrt κ_D ≤
          ‖(CFC.sqrt D).toEuclideanLin (gradient f x)‖ /
            Real.sqrt hPD.isHermitian.maxEigenvalue := by
      have hsqrt_ratio :
          Real.sqrt hPD.isHermitian.maxEigenvalue /
              Real.sqrt hPD.isHermitian.minEigenvalue ≤ Real.sqrt κ_D := by
        rw [← Real.sqrt_div hmax_pos.le, hcond_eq]
        exact Real.sqrt_le_sqrt hcond
      have hratio_pos :
          0 < Real.sqrt hPD.isHermitian.maxEigenvalue /
            Real.sqrt hPD.isHermitian.minEigenvalue :=
        div_pos hsqrt_max_pos hsqrt_min_pos
      calc
        ‖gradient f x‖ / Real.sqrt κ_D
          ≤ ‖gradient f x‖ /
              (Real.sqrt hPD.isHermitian.maxEigenvalue /
                Real.sqrt hPD.isHermitian.minEigenvalue) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hratio_pos hsqrt_ratio
        _ = (Real.sqrt hPD.isHermitian.minEigenvalue * ‖gradient f x‖) /
              Real.sqrt hPD.isHermitian.maxEigenvalue := by
            rw [div_div_eq_mul_div, mul_comm]
        _ ≤ ‖(CFC.sqrt D).toEuclideanLin (gradient f x)‖ /
              Real.sqrt hPD.isHermitian.maxEigenvalue :=
            div_le_div_of_nonneg_right
              (PosDef.sqrt_minEigenvalue_mul_norm_le hPD (gradient f x)) hsqrt_max_pos.le
    have hm_lb :
        ‖gradient f x‖ / Real.sqrt κ_D - ‖ε‖ ≤
          ⟪m, D.toEuclideanLin m⟫_ℝ / ‖D.toEuclideanLin m‖ := by
      have hdiv_tri :
          ‖(CFC.sqrt D).toEuclideanLin (gradient f x)‖ /
              Real.sqrt hPD.isHermitian.maxEigenvalue -
            ‖(CFC.sqrt D).toEuclideanLin ε‖ /
              Real.sqrt hPD.isHermitian.maxEigenvalue ≤
          ‖(CFC.sqrt D).toEuclideanLin m‖ / Real.sqrt hPD.isHermitian.maxEigenvalue := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right htri hsqrt_max_pos.le
      linarith
    have hinner_ub :
        ⟪gradient f x, y - x⟫_ℝ ≤
          -(η * ‖gradient f x‖ / Real.sqrt κ_D) + 2 * η * ‖ε‖ := by
      have h1 : η * (‖gradient f x‖ / Real.sqrt κ_D - ‖ε‖) ≤
          η * (⟪m, D.toEuclideanLin m⟫_ℝ / ‖D.toEuclideanLin m‖) :=
        mul_le_mul_of_nonneg_left hm_lb hη
      have h2 : η * (⟪ε, D.toEuclideanLin m⟫_ℝ / ‖D.toEuclideanLin m‖) ≤ η * ‖ε‖ :=
        mul_le_mul_of_nonneg_left herr_term hη
      have h3 : -(η * (‖gradient f x‖ / Real.sqrt κ_D - ‖ε‖)) =
          -(η * ‖gradient f x‖ / Real.sqrt κ_D) + η * ‖ε‖ := by ring
      linarith
    rw [hy_norm] at hdesc
    dsimp only [y, ε] at hdesc hinner_ub
    have h4 : f x - η * ‖gradient f x‖ / Real.sqrt κ_D +
        2 * η * ‖m - gradient f x‖ + η ^ 2 * L / 2 =
      f x + (-(η * ‖gradient f x‖ / Real.sqrt κ_D) + 2 * η * ‖m - gradient f x‖) +
        L / 2 * η ^ 2 := by ring
    linarith

/-- Pathwise telescoped accumulated gradient-norm bound along normalized SPSGD iterates. -/
theorem spsgd_pathwise_sum_norm_grad_le {f : EuclideanSpace ℝ ι → ℝ} {L θ η κ_D : ℝ}
    (hbdd : BddBelow (Set.range f)) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hη : 0 < η) {x₁ : EuclideanSpace ℝ ι}
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → Matrix ι ι ℝ} {T : ℕ} (hT : 1 ≤ T)
    (ω : Ω) (hD : ∀ k ∈ Finset.Icc 1 T, (D k ω).PosDef ∧ (D k ω).l2CondNumber ≤ κ_D) :
    ∑ k ∈ Finset.Icc 1 T, ‖gradient f (spsgdIterates x₁ θ η gBar D k ω)‖ ≤
      Real.sqrt κ_D * (initGap f x₁ / η +
        2 * ∑ k ∈ Finset.Icc 1 T, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ +
        η * L * (T : ℝ) / 2) := by
  have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  obtain ⟨hPD1, hcond1⟩ := hD 1 h1_mem
  have hone_le_κ : 1 ≤ κ_D := by
    have h1 : 1 ≤ (D 1 ω).l2CondNumber := by
      rw [← PosDef.maxEigenvalue_div_minEigenvalue_eq_l2CondNumber hPD1]
      exact (one_le_div hPD1.minEigenvalue_pos).mpr hPD1.isHermitian.minEigenvalue_le_maxEigenvalue
    exact h1.trans hcond1
  have hsqrt_κ_pos : 0 < Real.sqrt κ_D :=
    zero_lt_one.trans_le (by simpa using Real.sqrt_le_sqrt hone_le_κ)
  have hstep : ∀ k ∈ Finset.Icc 1 T,
      ‖gradient f (spsgdIterates x₁ θ η gBar D k ω)‖ ≤
        Real.sqrt κ_D *
          ((f (spsgdIterates x₁ θ η gBar D k ω) -
              f (spsgdIterates x₁ θ η gBar D (k + 1) ω)) / η +
            2 * ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ + η * L / 2) := by
    intro k hk
    obtain ⟨hPD, hcond⟩ := hD k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdesc := spsgdNormStep_descent_le hsmooth hη.le (D k ω) hPD hcond
      (spsgdIterates x₁ θ η gBar D k ω) (spsgdMomentum θ gBar k ω)
    rw [← spsgdIterates_succ_of_pos x₁ θ η gBar D hk1 ω,
      ← spsgdMomentumErr_def f x₁ θ η gBar D k ω] at hdesc
    have hrearr :
        η * ‖gradient f (spsgdIterates x₁ θ η gBar D k ω)‖ / Real.sqrt κ_D ≤
          f (spsgdIterates x₁ θ η gBar D k ω) -
            f (spsgdIterates x₁ θ η gBar D (k + 1) ω) +
          2 * η * ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ + η ^ 2 * L / 2 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hrearr hη.le
    have hmul := mul_le_mul_of_nonneg_left hdiv hsqrt_κ_pos.le
    calc
      ‖gradient f (spsgdIterates x₁ θ η gBar D k ω)‖
        = Real.sqrt κ_D *
            ((η * ‖gradient f (spsgdIterates x₁ θ η gBar D k ω)‖ / Real.sqrt κ_D) / η) := by
          field_simp [hη.ne', hsqrt_κ_pos.ne']
      _ ≤ Real.sqrt κ_D *
            ((f (spsgdIterates x₁ θ η gBar D k ω) -
                f (spsgdIterates x₁ θ η gBar D (k + 1) ω) +
              2 * η * ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ + η ^ 2 * L / 2) / η) := hmul
      _ = Real.sqrt κ_D *
            ((f (spsgdIterates x₁ θ η gBar D k ω) -
                f (spsgdIterates x₁ θ η gBar D (k + 1) ω)) / η +
              2 * ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ + η * L / 2) := by
          congr 1
          field_simp [hη.ne']
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hsqrt_κ_pos.le)
  have htel :
      ∑ k ∈ Finset.Icc 1 T,
          (f (spsgdIterates x₁ θ η gBar D k ω) -
            f (spsgdIterates x₁ θ η gBar D (k + 1) ω)) =
        f x₁ - f (spsgdIterates x₁ θ η gBar D (T + 1) ω) := by
    rw [sum_Icc_one_sub (fun k ↦ f (spsgdIterates x₁ θ η gBar D k ω)) hT, spsgdIterates_one]
  have hcard : (Finset.Icc 1 T).card = T := by simp
  have hgap :
      (f x₁ - f (spsgdIterates x₁ θ η gBar D (T + 1) ω)) / η ≤ initGap f x₁ / η :=
    div_le_div_of_nonneg_right (sub_le_initGap hbdd x₁ _) hη.le
  have hsplit :
      ∑ k ∈ Finset.Icc 1 T,
          ((f (spsgdIterates x₁ θ η gBar D k ω) -
              f (spsgdIterates x₁ θ η gBar D (k + 1) ω)) / η +
            2 * ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ + η * L / 2) =
        (f x₁ - f (spsgdIterates x₁ θ η gBar D (T + 1) ω)) / η +
          2 * ∑ k ∈ Finset.Icc 1 T, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ +
          η * L * (T : ℝ) / 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
      hcard, nsmul_eq_mul, htel]
    ring
  linarith

/-- Expected accumulated gradient-norm bound under step normalization:
`∑_{k=1}^T 𝔼[‖∇f(x_k)‖] ≤ √κ_D (Δ / η + 2 ∑_{k=1}^T 𝔼[‖ε_k‖] + η L T / 2)`. -/
theorem spsgd_sum_expected_norm_grad_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ} {L θ η κ_D : ℝ}
    (hbdd : BddBelow (Set.range f)) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hη : 0 < η) {x₁ : EuclideanSpace ℝ ι}
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → Matrix ι ι ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hD : IsBoundedCondPrecond ℱ D κ_D T)
    (hg_meas : ∀ k ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ k] (gBar k))
    (hg_int : ∀ k ∈ Finset.Icc 1 T, Integrable (gBar k) μ) :
    ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (spsgdIterates x₁ θ η gBar D k ω)‖ ∂μ ≤
      Real.sqrt κ_D * (initGap f x₁ / η +
        2 * ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ ∂μ +
        η * L * (T : ℝ) / 2) := by
  rw [isBoundedCondPrecond_iff] at hD
  have hD_meas : ∀ k ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ k] (D k) := fun k hk ↦ (hD k hk).1
  have hgrad_int : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ‖gradient f (spsgdIterates x₁ θ η gBar D k ω)‖) μ := by
    intro k hk
    have hk_pair := Finset.mem_Icc.mp hk
    exact (integrable_grad_spsgdIterates μ hsmooth x₁ θ η hg_meas hD_meas
      hk_pair.1 (by omega)).norm
  have herr_int : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖) μ := fun k hk ↦
    (integrable_spsgdMomentumErr hsmooth x₁ θ η hg_meas hg_int hD_meas hk).norm
  rw [← integral_sum_finset (Finset.Icc 1 T) hgrad_int,
    ← integral_sum_finset (Finset.Icc 1 T) herr_int]
  have hsum_err_int : Integrable
      (fun ω ↦ ∑ k ∈ Finset.Icc 1 T, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖) μ :=
    integrable_sum_finset (Finset.Icc 1 T) herr_int
  have hrhs_int : Integrable
      (fun ω ↦ Real.sqrt κ_D * (initGap f x₁ / η +
        2 * ∑ k ∈ Finset.Icc 1 T, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ +
        η * L * (T : ℝ) / 2)) μ :=
    (((integrable_const _).add (hsum_err_int.const_mul 2)).add
      (integrable_const _)).const_mul (Real.sqrt κ_D)
  have hmono := integral_mono_of_nonneg
    (.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _) hrhs_int
    (.of_forall fun ω ↦ spsgd_pathwise_sum_norm_grad_le hbdd hsmooth hη hT ω
      fun k hk ↦ (hD k hk).2 ω)
  refine hmono.trans_eq ?_
  have h1_int : Integrable (fun ω ↦ initGap f x₁ / η +
      2 * ∑ k ∈ Finset.Icc 1 T, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖) μ :=
    (integrable_const _).add (hsum_err_int.const_mul 2)
  rw [integral_const_mul,
    integral_add (f := fun ω ↦ initGap f x₁ / η +
        2 * ∑ k ∈ Finset.Icc 1 T, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖)
      (g := fun _ ↦ η * L * (T : ℝ) / 2) h1_int (integrable_const _),
    integral_add (f := fun _ ↦ initGap f x₁ / η)
      (g := fun ω ↦ 2 * ∑ k ∈ Finset.Icc 1 T, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖)
      (integrable_const _) (hsum_err_int.const_mul 2),
    integral_const_mul]
  simp

end StepNormalizationBounds

/-! ### Momentum-error recursion unrolling and heavy-tailed noise bounds -/

section MomentumErrorBounds

private lemma integral_norm_le_rpow_integral_norm_rpow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → E} (hZ_int : Integrable Z μ) {p : ℝ} (hp : 1 < p)
    (hZp_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) μ) :
    ∫ ω, ‖Z ω‖ ∂μ ≤ (∫ ω, ‖Z ω‖ ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun u : ℝ ↦ u ^ p) := convexOn_rpow hp.le
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ p) (Set.Ici 0) :=
    (Real.continuous_rpow_const hp_pos.le).continuousOn
  have hjensen := hconv.map_integral_le hcont isClosed_Ici
    (.of_forall fun ω ↦ norm_nonneg (Z ω)) hZ_int.norm hZp_int
  have hnn : 0 ≤ ∫ ω, ‖Z ω‖ ∂μ := integral_nonneg fun ω ↦ norm_nonneg _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn p) hjensen (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul hnn, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow

private lemma integrable_norm_add_rpow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω} {Z₁ Z₂ : Ω → E} {p : ℝ} (hp : 0 ≤ p)
    (hZ₁_meas : AEStronglyMeasurable Z₁ μ) (hZ₂_meas : AEStronglyMeasurable Z₂ μ)
    (hZ₁ : Integrable (fun ω ↦ ‖Z₁ ω‖ ^ p) μ) (hZ₂ : Integrable (fun ω ↦ ‖Z₂ ω‖ ^ p) μ) :
    Integrable (fun ω ↦ ‖Z₁ ω + Z₂ ω‖ ^ p) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖Z₁ ω + Z₂ ω‖ ^ p) μ :=
    (Real.continuous_rpow_const hp).comp_aestronglyMeasurable (hZ₁_meas.add hZ₂_meas).norm
  refine ((hZ₁.add hZ₂).const_mul ((2 : ℝ) ^ p)).mono' hmeas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hmax : ‖Z₁ ω + Z₂ ω‖ ≤ 2 * max ‖Z₁ ω‖ ‖Z₂ ω‖ := by
    have htri := norm_add_le (Z₁ ω) (Z₂ ω)
    linarith [le_max_left ‖Z₁ ω‖ ‖Z₂ ω‖, le_max_right ‖Z₁ ω‖ ‖Z₂ ω‖]
  have hmax_p : (max ‖Z₁ ω‖ ‖Z₂ ω‖) ^ p ≤ ‖Z₁ ω‖ ^ p + ‖Z₂ ω‖ ^ p := by
    rcases le_total ‖Z₁ ω‖ ‖Z₂ ω‖ with hle | hle
    · rw [max_eq_right hle]
      linarith [Real.rpow_nonneg (norm_nonneg (Z₁ ω)) p]
    · rw [max_eq_left hle]
      linarith [Real.rpow_nonneg (norm_nonneg (Z₂ ω)) p]
  calc
    ‖Z₁ ω + Z₂ ω‖ ^ p
      ≤ (2 * max ‖Z₁ ω‖ ‖Z₂ ω‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hmax hp
    _ = (2 : ℝ) ^ p * (max ‖Z₁ ω‖ ‖Z₂ ω‖) ^ p :=
        Real.mul_rpow zero_le_two ((norm_nonneg _).trans (le_max_left _ _))
    _ ≤ (2 : ℝ) ^ p * (‖Z₁ ω‖ ^ p + ‖Z₂ ω‖ ^ p) :=
        mul_le_mul_of_nonneg_left hmax_p (Real.rpow_nonneg zero_le_two p)

private lemma integrable_norm_finset_sum_rpow {Ω α E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω} (s : Finset α) {Z : α → Ω → E}
    {p : ℝ} (hp : 0 < p)
    (hmeas : ∀ i ∈ s, AEStronglyMeasurable (Z i) μ)
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ ‖Z i ω‖ ^ p) μ) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, Z i ω‖ ^ p) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hp.ne']
  | insert a t hat ih =>
    have ha_meas := hmeas a (Finset.mem_insert_self a t)
    have ht_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ t, Z i ω) μ := by
      have h1 := Finset.aestronglyMeasurable_sum t fun i hi ↦
        hmeas i (Finset.mem_insert_of_mem hi)
      exact h1.congr (.of_forall fun ω ↦ Finset.sum_apply ω t Z)
    have ha_int := hint a (Finset.mem_insert_self a t)
    have ht_int := ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
    have hadd := integrable_norm_add_rpow hp.le ha_meas ht_meas ha_int ht_int
    exact hadd.congr (.of_forall fun ω ↦ by
      dsimp only
      rw [Finset.sum_insert hat])

private lemma integral_norm_noise_rpow_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : EuclideanSpace ℝ ι → ℝ} {x gBar : ℕ → Ω → EuclideanSpace ℝ ι}
    {p σ : ℝ} {T : ℕ} (hPBCM : IsFilteredPBCM μ ℱ f x gBar p σ T)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    ∫ ω, ‖gBar k ω - gradient f (x k ω)‖ ^ p ∂μ ≤ σ ^ p := by
  rw [isFilteredPBCM_iff] at hPBCM
  obtain ⟨_, _, _, hstep⟩ := hPBCM
  obtain ⟨_, _, _, _, hcond_le⟩ := hstep k hk
  calc
    ∫ ω, ‖gBar k ω - gradient f (x k ω)‖ ^ p ∂μ
      = ∫ ω, (μ[fun ω' ↦ ‖gBar k ω' - gradient f (x k ω')‖ ^ p | ℱ (k - 1)]) ω ∂μ :=
        (integral_condExp (ℱ.le (k - 1))).symm
    _ ≤ ∫ _, σ ^ p ∂μ := integral_mono_ae integrable_condExp (integrable_const _) hcond_le
    _ = σ ^ p := by simp

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

/-- Exact unrolled momentum-error identity along Algorithm 1:
`ε_k = θ^k ε_0 + ∑_{t=1}^k θ^(k - t + 1) (∇f(x_{t-1}) - ∇f(x_t))`
`+ (1 - θ) ∑_{t=1}^k θ^(k - t) (gBar_t - ∇f(x_t))`. -/
theorem spsgdMomentumErr_eq_unroll (f : EuclideanSpace ℝ ι → ℝ) (x₁ : EuclideanSpace ℝ ι)
    (θ η : ℝ) (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ)
    (k : ℕ) (ω : Ω) :
    spsgdMomentumErr f x₁ θ η gBar D k ω =
      θ ^ k • spsgdMomentumErr f x₁ θ η gBar D 0 ω +
        ∑ t ∈ Finset.Icc 1 k,
          θ ^ (k - t + 1) •
            (gradient f (spsgdIterates x₁ θ η gBar D (t - 1) ω) -
              gradient f (spsgdIterates x₁ θ η gBar D t ω)) +
        (1 - θ) • ∑ t ∈ Finset.Icc 1 k,
          θ ^ (k - t) • (gBar t ω - gradient f (spsgdIterates x₁ θ η gBar D t ω)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hrec : spsgdMomentumErr f x₁ θ η gBar D (n + 1) ω =
        θ • spsgdMomentumErr f x₁ θ η gBar D n ω +
          θ • (gradient f (spsgdIterates x₁ θ η gBar D n ω) -
            gradient f (spsgdIterates x₁ θ η gBar D (n + 1) ω)) +
          (1 - θ) • (gBar (n + 1) ω -
            gradient f (spsgdIterates x₁ θ η gBar D (n + 1) ω)) := by
      simp only [spsgdMomentumErr_def, spsgdMomentum_succ]
      module
    rw [hrec, ih]
    have hsum1 :
        ∑ t ∈ Finset.Icc 1 (n + 1),
            θ ^ (n + 1 - t + 1) •
              (gradient f (spsgdIterates x₁ θ η gBar D (t - 1) ω) -
                gradient f (spsgdIterates x₁ θ η gBar D t ω)) =
          θ • ∑ t ∈ Finset.Icc 1 n,
              θ ^ (n - t + 1) •
                (gradient f (spsgdIterates x₁ θ η gBar D (t - 1) ω) -
                  gradient f (spsgdIterates x₁ θ η gBar D t ω)) +
            θ • (gradient f (spsgdIterates x₁ θ η gBar D n ω) -
              gradient f (spsgdIterates x₁ θ η gBar D (n + 1) ω)) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.smul_sum]
      simp only [Nat.sub_self, zero_add, pow_one, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
      have hexp : n + 1 - t + 1 = (n - t + 1) + 1 := by omega
      rw [hexp, pow_succ', smul_smul]
    have hsum2 :
        ∑ t ∈ Finset.Icc 1 (n + 1),
            θ ^ (n + 1 - t) • (gBar t ω - gradient f (spsgdIterates x₁ θ η gBar D t ω)) =
          θ • ∑ t ∈ Finset.Icc 1 n,
              θ ^ (n - t) • (gBar t ω - gradient f (spsgdIterates x₁ θ η gBar D t ω)) +
            (gBar (n + 1) ω - gradient f (spsgdIterates x₁ θ η gBar D (n + 1) ω)) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.smul_sum]
      simp only [Nat.sub_self, pow_zero, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
      have hexp : n + 1 - t = (n - t) + 1 := by omega
      rw [hexp, pow_succ', smul_smul]
    rw [hsum1, hsum2, pow_succ']
    module

/-- Expected `L^1` norm bound on the exponentially weighted stochastic-gradient noise sum via the
vector-valued Burkholder-type inequality:
`𝔼[‖∑_{t=1}^k θ^(k - t) (gBar_t - ∇f(x_t))‖] ≤ 2^(2/p - 1) σ / (1 - θ^p)^(1/p)`. -/
theorem spsgd_expected_weighted_noise_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ} {L θ η p σ : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) {x₁ : EuclideanSpace ℝ ι}
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → Matrix ι ι ℝ} {T : ℕ}
    (hPBCM : IsFilteredPBCM μ ℱ f (spsgdIterates x₁ θ η gBar D) gBar p σ T)
    (hD_meas : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (D j))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    ∫ ω, ‖∑ t ∈ Finset.Icc 1 k,
        θ ^ (k - t) • (gBar t ω - gradient f (spsgdIterates x₁ θ η gBar D t ω))‖ ∂μ ≤
      (2 : ℝ) ^ (2 / p - 1) * σ / (1 - θ ^ p) ^ (1 / p) := by
  have hk_pair := Finset.mem_Icc.mp hk
  have hPBCM' := isFilteredPBCM_iff.mp hPBCM
  obtain ⟨hp₁, hp₂, hσ, hstep⟩ := hPBCM'
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hg_meas : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (gBar j) :=
    fun j hj ↦ (hstep j hj).1
  let x := spsgdIterates x₁ θ η gBar D
  let Y : ℕ → Ω → EuclideanSpace ℝ ι := fun j ω ↦
    if j < k then θ ^ (k - 1 - j) • (gBar (j + 1) ω - gradient f (x (j + 1) ω)) else 0
  have hY_md : IsMartingaleDifference Y ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hjk : j < k
      · have hj_mem : j + 1 ∈ Finset.Icc 1 T :=
          Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
        have hg_sm : StronglyMeasurable[ℱ (j + 1)] (gBar (j + 1)) := hg_meas (j + 1) hj_mem
        have hgrad_sm : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦ gradient f (x (j + 1) ω)) :=
          (stronglyMeasurable_grad_spsgdIterates hsmooth x₁ θ η hg_meas hD_meas
            (Nat.succ_pos j) (by omega)).mono (ℱ.mono (Nat.le_succ j))
        have heq : Y j = fun ω ↦
            θ ^ (k - 1 - j) • (gBar (j + 1) ω - gradient f (x (j + 1) ω)) := by
          ext ω; simp [Y, hjk]
        rw [heq]
        exact (hg_sm.sub hgrad_sm).const_smul (θ ^ (k - 1 - j))
      · have heq : Y j = 0 := by ext ω; simp [Y, hjk]
        rw [heq]; exact stronglyMeasurable_const
    · by_cases hjk : j < k
      · have hj_mem : j + 1 ∈ Finset.Icc 1 T :=
          Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
        have hg_i : Integrable (gBar (j + 1)) μ := (hstep (j + 1) hj_mem).2.1
        have hgrad_i : Integrable (fun ω ↦ gradient f (x (j + 1) ω)) μ :=
          integrable_grad_spsgdIterates μ hsmooth x₁ θ η hg_meas hD_meas
            (Nat.succ_pos j) (by omega)
        have heq : Y j = fun ω ↦
            θ ^ (k - 1 - j) • (gBar (j + 1) ω - gradient f (x (j + 1) ω)) := by
          ext ω; simp [Y, hjk]
        rw [heq]
        exact (hg_i.sub hgrad_i).smul (θ ^ (k - 1 - j))
      · have heq : Y j = 0 := by ext ω; simp [Y, hjk]
        rw [heq]; exact integrable_zero _ _ _
    · by_cases hjk : j < k
      · have hj_mem : j + 1 ∈ Finset.Icc 1 T :=
          Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
        have hg_i : Integrable (gBar (j + 1)) μ := (hstep (j + 1) hj_mem).2.1
        have hgrad_sm : StronglyMeasurable[ℱ j] (fun ω ↦ gradient f (x (j + 1) ω)) :=
          stronglyMeasurable_grad_spsgdIterates hsmooth x₁ θ η hg_meas hD_meas
            (Nat.succ_pos j) (by omega)
        have hgrad_i : Integrable (fun ω ↦ gradient f (x (j + 1) ω)) μ :=
          integrable_grad_spsgdIterates μ hsmooth x₁ θ η hg_meas hD_meas
            (Nat.succ_pos j) (by omega)
        have hunb : μ[gBar (j + 1) | ℱ j] =ᵐ[μ] fun ω ↦ gradient f (x (j + 1) ω) :=
          (hstep (j + 1) hj_mem).2.2.2.1
        have hgrad_ce : μ[fun ω ↦ gradient f (x (j + 1) ω) | ℱ j] =
            fun ω ↦ gradient f (x (j + 1) ω) :=
          condExp_of_stronglyMeasurable (ℱ.le j) hgrad_sm hgrad_i
        have heq : Y j = (θ ^ (k - 1 - j)) •
            (gBar (j + 1) - fun ω ↦ gradient f (x (j + 1) ω)) := by
          ext ω; simp [Y, hjk]
        rw [heq]
        filter_upwards [condExp_smul (θ ^ (k - 1 - j))
            (gBar (j + 1) - fun ω ↦ gradient f (x (j + 1) ω)) (ℱ j),
          condExp_sub hg_i hgrad_i (ℱ j), hunb] with ω hsm hsub hu
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply] at hsm hsub ⊢
        rw [hsm, hsub, hu, hgrad_ce, sub_self, smul_zero]
      · have heq : Y j = 0 := by ext ω; simp [Y, hjk]
        rw [heq, condExp_zero]
  have hY_norm_eq : ∀ j < k, ∀ ω,
      ‖Y j ω‖ ^ p = (θ ^ p) ^ (k - 1 - j) *
        ‖gBar (j + 1) ω - gradient f (x (j + 1) ω)‖ ^ p := by
    intro j hjk ω
    have hθ_nn : 0 ≤ θ ^ (k - 1 - j) := pow_nonneg hθ₀ _
    simp only [Y, hjk, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ_nn]
    rw [Real.mul_rpow hθ_nn (norm_nonneg _), ← Real.rpow_natCast θ, ← Real.rpow_mul hθ₀,
      mul_comm ((k - 1 - j : ℕ) : ℝ) p, Real.rpow_mul hθ₀, Real.rpow_natCast]
  have hY_int : ∀ j < k, Integrable (fun ω ↦ ‖Y j ω‖ ^ p) μ := by
    intro j hjk
    have hj_mem : j + 1 ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
    have hbase := ((hstep (j + 1) hj_mem).2.2.1).const_mul ((θ ^ p) ^ (k - 1 - j))
    exact hbase.congr (.of_forall fun ω ↦ (hY_norm_eq j hjk ω).symm)
  have hsum_eq : ∀ ω, ∑ j ∈ Finset.range k, Y j ω =
      ∑ t ∈ Finset.Icc 1 k, θ ^ (k - t) • (gBar t ω - gradient f (x t ω)) := by
    intro ω
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hexp : k - 1 - j = k - (j + 1) := by omega
    simp [Y, hjk, hexp]
  have hburk := vector_burkholder_ineq hY_md hp₁ hp₂ hY_int
  have hθp_nn : 0 ≤ θ ^ p := Real.rpow_nonneg hθ₀ p
  have hθp_lt : θ ^ p < 1 := Real.rpow_lt_one hθ₀ hθ₁ hp_pos
  have hsub_pos : 0 < 1 - θ ^ p := sub_pos.mpr hθp_lt
  have hsum_bound :
      ∑ j ∈ Finset.range k, ∫ ω, ‖Y j ω‖ ^ p ∂μ ≤ σ ^ p / (1 - θ ^ p) := by
    have hterm : ∀ j ∈ Finset.range k,
        ∫ ω, ‖Y j ω‖ ^ p ∂μ ≤ (θ ^ p) ^ (k - 1 - j) * σ ^ p := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hj_mem : j + 1 ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
      have heq_int : ∫ ω, ‖Y j ω‖ ^ p ∂μ =
          (θ ^ p) ^ (k - 1 - j) * ∫ ω, ‖gBar (j + 1) ω - gradient f (x (j + 1) ω)‖ ^ p ∂μ := by
        rw [integral_congr_ae (.of_forall (hY_norm_eq j hjk)), integral_const_mul]
      rw [heq_int]
      exact mul_le_mul_of_nonneg_left (integral_norm_noise_rpow_le hPBCM hj_mem)
        (pow_nonneg hθp_nn _)
    calc
      ∑ j ∈ Finset.range k, ∫ ω, ‖Y j ω‖ ^ p ∂μ
        ≤ ∑ j ∈ Finset.range k, (θ ^ p) ^ (k - 1 - j) * σ ^ p := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range k, (θ ^ p) ^ (k - 1 - j)) * σ ^ p := by rw [← Finset.sum_mul]
      _ = (∑ j ∈ Finset.range k, (θ ^ p) ^ j) * σ ^ p := by
          rw [Finset.sum_range_reflect (fun j ↦ (θ ^ p) ^ j) k]
      _ ≤ (1 / (1 - θ ^ p)) * σ ^ p := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hσ p)
          rw [geom_sum_eq hθp_lt.ne]
          have h1 : (θ ^ p) ^ k - 1 = -(1 - (θ ^ p) ^ k) := by ring
          have h2 : θ ^ p - 1 = -(1 - θ ^ p) := by ring
          rw [h1, h2, neg_div_neg_eq]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθp_nn k]) hsub_pos.le
      _ = σ ^ p / (1 - θ ^ p) := one_div_mul_eq_div _ _
  have hS_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, Y j ω) μ :=
    integrable_sum_finset (Finset.range k) fun j _ ↦ hY_md.integrable j
  have hSp_int : Integrable (fun ω ↦ ‖∑ j ∈ Finset.range k, Y j ω‖ ^ p) μ :=
    integrable_norm_finset_sum_rpow (Finset.range k) hp_pos
      (fun j _ ↦ (hY_md.integrable j).aestronglyMeasurable)
      (fun j hj ↦ hY_int j (Finset.mem_range.mp hj))
  have hjensen := integral_norm_le_rpow_integral_norm_rpow hS_int hp₁ hSp_int
  have hLp_ub : ∫ ω, ‖∑ j ∈ Finset.range k, Y j ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * (σ ^ p / (1 - θ ^ p)) :=
    hburk.trans (mul_le_mul_of_nonneg_left hsum_bound (Real.rpow_nonneg zero_le_two _))
  have hnn_int : 0 ≤ ∫ ω, ‖∑ j ∈ Finset.range k, Y j ω‖ ^ p ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hrpow_ub := hjensen.trans
    (Real.rpow_le_rpow hnn_int hLp_ub (by positivity : 0 ≤ 1 / p))
  have hsimp_rhs : ((2 : ℝ) ^ (2 - p) * (σ ^ p / (1 - θ ^ p))) ^ (1 / p) =
      (2 : ℝ) ^ (2 / p - 1) * σ / (1 - θ ^ p) ^ (1 / p) := by
    have hσp_nn : 0 ≤ σ ^ p := Real.rpow_nonneg hσ p
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (div_nonneg hσp_nn hsub_pos.le),
      Real.div_rpow hσp_nn hsub_pos.le, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul hσ, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hexp : (2 - p) * (1 / p) = 2 / p - 1 := by field_simp [hp_pos.ne']
    rw [hexp, mul_div_assoc]
  rw [hsimp_rhs] at hrpow_ub
  simpa only [hsum_eq] using hrpow_ub

/-- Expected momentum-error bound along Algorithm 1 under the `p`-BCM condition:
`𝔼[‖ε_k‖] ≤ θ^k σ + θ η L / (1 - θ) + 2^(2/p - 1) (1 - θ) σ / (1 - θ^p)^(1/p)`. -/
theorem spsgd_expected_momentumErr_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ} {L θ η p σ : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hη : 0 ≤ η) {x₁ : EuclideanSpace ℝ ι}
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → Matrix ι ι ℝ} {T : ℕ}
    (hPBCM : IsFilteredPBCM μ ℱ f (spsgdIterates x₁ θ η gBar D) gBar p σ T)
    (hD_meas : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (D j))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    ∫ ω, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ ∂μ ≤
      θ ^ k * σ + θ * η * L / (1 - θ) +
        (2 : ℝ) ^ (2 / p - 1) * (1 - θ) * σ / (1 - θ ^ p) ^ (1 / p) := by
  have hk_pair := Finset.mem_Icc.mp hk
  have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hk_pair.1.trans hk_pair.2⟩
  have hPBCM' := isFilteredPBCM_iff.mp hPBCM
  obtain ⟨hp₁, _, hσ, hstep⟩ := hPBCM'
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hsub_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hg_meas : ∀ j ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ j] (gBar j) :=
    fun j hj ↦ (hstep j hj).1
  have hdrift : ∀ ω,
      ‖∑ t ∈ Finset.Icc 1 k,
          θ ^ (k - t + 1) •
            (gradient f (spsgdIterates x₁ θ η gBar D (t - 1) ω) -
              gradient f (spsgdIterates x₁ θ η gBar D t ω))‖ ≤
        θ * η * L / (1 - θ) := by
    intro ω
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pair.1
    calc
      ‖∑ t ∈ Finset.Icc 1 (m + 1),
          θ ^ (m + 1 - t + 1) •
            (gradient f (spsgdIterates x₁ θ η gBar D (t - 1) ω) -
              gradient f (spsgdIterates x₁ θ η gBar D t ω))‖
        ≤ ∑ t ∈ Finset.Icc 1 (m + 1),
            θ ^ (m + 1 - t + 1) *
              ‖gradient f (spsgdIterates x₁ θ η gBar D (t - 1) ω) -
                gradient f (spsgdIterates x₁ θ η gBar D t ω)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hθ₀ _)]
      _ = ∑ j ∈ Finset.range (m + 1),
            θ ^ (m + 1 - (j + 1) + 1) *
              ‖gradient f (spsgdIterates x₁ θ η gBar D j ω) -
                gradient f (spsgdIterates x₁ θ η gBar D (j + 1) ω)‖ := by
          rw [sum_Icc_one_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.add_sub_cancel]
      _ = ∑ i ∈ Finset.range m,
            θ ^ (m + 1 - (i + 2) + 1) *
              ‖gradient f (spsgdIterates x₁ θ η gBar D (i + 1) ω) -
                gradient f (spsgdIterates x₁ θ η gBar D (i + 2) ω)‖ := by
          rw [Finset.sum_range_succ']
          rw [spsgdIterates_zero, spsgdIterates_one, sub_self, norm_zero, mul_zero, add_zero]
      _ ≤ ∑ i ∈ Finset.range m, (θ * θ ^ (m - 1 - i)) * (L * η) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have him : i < m := Finset.mem_range.mp hi
          have hexp : m + 1 - (i + 2) + 1 = (m - 1 - i) + 1 := by omega
          rw [hexp, pow_succ']
          have hstep_norm :
              ‖spsgdIterates x₁ θ η gBar D (i + 1) ω -
                  spsgdIterates x₁ θ η gBar D (i + 2) ω‖ ≤ η := by
            rw [norm_sub_rev, spsgdIterates_succ_of_pos x₁ θ η gBar D (Nat.succ_pos i) ω]
            exact norm_spsgdNormStep_sub_le hη _ _ _
          have hlip :
              ‖gradient f (spsgdIterates x₁ θ η gBar D (i + 1) ω) -
                  gradient f (spsgdIterates x₁ θ η gBar D (i + 2) ω)‖ ≤ L * η :=
            (hsmooth.lipschitz _ _).trans (mul_le_mul_of_nonneg_left hstep_norm hsmooth.nonneg)
          exact mul_le_mul_of_nonneg_left hlip (mul_nonneg hθ₀ (pow_nonneg hθ₀ _))
      _ = θ * (∑ i ∈ Finset.range m, θ ^ i) * (L * η) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_range_reflect (fun i ↦ θ ^ i) m]
      _ ≤ θ * (1 / (1 - θ)) * (L * η) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ hθ₀) (mul_nonneg hsmooth.nonneg hη)
          rw [geom_sum_eq hθ₁.ne]
          have h1 : θ ^ m - 1 = -(1 - θ ^ m) := by ring
          have h2 : θ - 1 = -(1 - θ) := by ring
          rw [h1, h2, neg_div_neg_eq]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ₀ m]) hsub_pos.le
      _ = θ * η * L / (1 - θ) := by ring
  let S : Ω → EuclideanSpace ℝ ι := fun ω ↦
    ∑ t ∈ Finset.Icc 1 k,
      θ ^ (k - t) • (gBar t ω - gradient f (spsgdIterates x₁ θ η gBar D t ω))
  have hpw : ∀ ω, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ ≤
      θ ^ k * ‖spsgdMomentumErr f x₁ θ η gBar D 0 ω‖ +
        θ * η * L / (1 - θ) + (1 - θ) * ‖S ω‖ := by
    intro ω
    rw [spsgdMomentumErr_eq_unroll f x₁ θ η gBar D k ω]
    have h1 := norm_add_le
      (θ ^ k • spsgdMomentumErr f x₁ θ η gBar D 0 ω +
        ∑ t ∈ Finset.Icc 1 k,
          θ ^ (k - t + 1) •
            (gradient f (spsgdIterates x₁ θ η gBar D (t - 1) ω) -
              gradient f (spsgdIterates x₁ θ η gBar D t ω)))
      ((1 - θ) • S ω)
    have h2 := norm_add_le
      (θ ^ k • spsgdMomentumErr f x₁ θ η gBar D 0 ω)
      (∑ t ∈ Finset.Icc 1 k,
        θ ^ (k - t + 1) •
          (gradient f (spsgdIterates x₁ θ η gBar D (t - 1) ω) -
            gradient f (spsgdIterates x₁ θ η gBar D t ω)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hθ₀ k)] at h2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsub_pos.le] at h1
    linarith [hdrift ω]
  have hε0_eq : spsgdMomentumErr f x₁ θ η gBar D 0 =
      fun ω ↦ gBar 1 ω - gradient f (spsgdIterates x₁ θ η gBar D 1 ω) := by
    ext ω
    rw [spsgdMomentumErr_def, spsgdMomentum_zero, spsgdIterates_zero, spsgdIterates_one]
  have hε0_int : Integrable (spsgdMomentumErr f x₁ θ η gBar D 0) μ := by
    rw [hε0_eq]
    exact (hstep 1 h1_mem).2.1.sub
      (integrable_grad_spsgdIterates μ hsmooth x₁ θ η hg_meas hD_meas le_rfl (by omega))
  have hε0_bound : ∫ ω, ‖spsgdMomentumErr f x₁ θ η gBar D 0 ω‖ ∂μ ≤ σ := by
    have hp_int : Integrable (fun ω ↦ ‖spsgdMomentumErr f x₁ θ η gBar D 0 ω‖ ^ p) μ := by
      rw [hε0_eq]
      exact (hstep 1 h1_mem).2.2.1
    have hj := integral_norm_le_rpow_integral_norm_rpow hε0_int hp₁ hp_int
    have hle_p : ∫ ω, ‖spsgdMomentumErr f x₁ θ η gBar D 0 ω‖ ^ p ∂μ ≤ σ ^ p := by
      rw [hε0_eq]
      exact integral_norm_noise_rpow_le hPBCM h1_mem
    have hnn : 0 ≤ ∫ ω, ‖spsgdMomentumErr f x₁ θ η gBar D 0 ω‖ ^ p ∂μ :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hr := hj.trans (Real.rpow_le_rpow hnn hle_p (by positivity : 0 ≤ 1 / p))
    rwa [← Real.rpow_mul hσ, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
  have hS_int : Integrable S μ := by
    refine integrable_sum_finset (Finset.Icc 1 k) fun t ht ↦ ?_
    have ht_pair := Finset.mem_Icc.mp ht
    have ht_mem : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨ht_pair.1, ht_pair.2.trans hk_pair.2⟩
    exact ((hstep t ht_mem).2.1.sub
      (integrable_grad_spsgdIterates μ hsmooth x₁ θ η hg_meas hD_meas
        ht_pair.1 (by omega))).smul (θ ^ (k - t))
  have hrhs_int : Integrable
      (fun ω ↦ θ ^ k * ‖spsgdMomentumErr f x₁ θ η gBar D 0 ω‖ +
        θ * η * L / (1 - θ) + (1 - θ) * ‖S ω‖) μ :=
    ((hε0_int.norm.const_mul (θ ^ k)).add (integrable_const _)).add
      (hS_int.norm.const_mul (1 - θ))
  have hmono := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hrhs_int
    (.of_forall hpw)
  rw [integral_add
      (f := fun ω ↦ θ ^ k * ‖spsgdMomentumErr f x₁ θ η gBar D 0 ω‖ + θ * η * L / (1 - θ))
      (g := fun ω ↦ (1 - θ) * ‖S ω‖)
      ((hε0_int.norm.const_mul _).add (integrable_const _)) (hS_int.norm.const_mul _),
    integral_add
      (f := fun ω ↦ θ ^ k * ‖spsgdMomentumErr f x₁ θ η gBar D 0 ω‖)
      (g := fun _ ↦ θ * η * L / (1 - θ))
      (hε0_int.norm.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul] at hmono
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  have hnoise := spsgd_expected_weighted_noise_le hsmooth hθ₀ hθ₁ hPBCM hD_meas hk
  have hterm1 : θ ^ k * ∫ ω, ‖spsgdMomentumErr f x₁ θ η gBar D 0 ω‖ ∂μ ≤ θ ^ k * σ :=
    mul_le_mul_of_nonneg_left hε0_bound (pow_nonneg hθ₀ k)
  have hterm3 : (1 - θ) * ∫ ω, ‖S ω‖ ∂μ ≤
      (2 : ℝ) ^ (2 / p - 1) * (1 - θ) * σ / (1 - θ ^ p) ^ (1 / p) := by
    have hm := mul_le_mul_of_nonneg_left hnoise hsub_pos.le
    calc
      (1 - θ) * ∫ ω, ‖S ω‖ ∂μ
        ≤ (1 - θ) * ((2 : ℝ) ^ (2 / p - 1) * σ / (1 - θ ^ p) ^ (1 / p)) := hm
      _ = (2 : ℝ) ^ (2 / p - 1) * (1 - θ) * σ / (1 - θ ^ p) ^ (1 / p) := by ring
  linarith

end MomentumErrorBounds

/-! ### Accumulated gradient bound and worst-case convergence rates -/

section MainConvergenceRates

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Accumulated expected gradient-norm bound combining step normalization and momentum error
control:
`∑_{k=1}^T 𝔼[‖∇f(x_k)‖] ≤ √κ_D (Δ / η + 2 σ / (1 - θ)`
`+ 2^(2/p) σ (1 - θ)^(1 - 1/p) T + 2 η L T / (1 - θ))`. -/
theorem spsgd_accumulated_grad_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ} {L θ η p σ κ_D : ℝ}
    (hbdd : BddBelow (Set.range f)) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hη : 0 < η) {x₁ : EuclideanSpace ℝ ι}
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → Matrix ι ι ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hPBCM : IsFilteredPBCM μ ℱ f (spsgdIterates x₁ θ η gBar D) gBar p σ T)
    (hD : IsBoundedCondPrecond ℱ D κ_D T) :
    ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (spsgdIterates x₁ θ η gBar D k ω)‖ ∂μ ≤
      Real.sqrt κ_D * (initGap f x₁ / η + 2 * σ / (1 - θ) +
        (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) +
        2 * η * L * (T : ℝ) / (1 - θ)) := by
  have hPBCM' := isFilteredPBCM_iff.mp hPBCM
  obtain ⟨hp₁, _, hσ, hstep⟩ := hPBCM'
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hD_iff := isBoundedCondPrecond_iff.mp hD
  have hbase := spsgd_sum_expected_norm_grad_le (x₁ := x₁) (θ := θ)
    hbdd hsmooth hη hT hD (fun k hk ↦ (hstep k hk).1) (fun k hk ↦ (hstep k hk).2.1)
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg κ_D))
  have hsub_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hθp_le : θ ^ p ≤ θ := by
    rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
    · rw [Real.zero_rpow hp_pos.ne']
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ₁.le hp₁.le
  have hθp_lt : θ ^ p < 1 := hθp_le.trans_lt hθ₁
  have hsub_p_pos : 0 < 1 - θ ^ p := sub_pos.mpr hθp_lt
  have hratio_θ : (1 - θ) / (1 - θ ^ p) ^ (1 / p) ≤ (1 - θ) ^ (1 - 1 / p) := by
    have hle_base : 1 - θ ≤ 1 - θ ^ p := by linarith
    have hrpow_le : (1 - θ) ^ (1 / p) ≤ (1 - θ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow hsub_pos.le hle_base (by positivity)
    calc
      (1 - θ) / (1 - θ ^ p) ^ (1 / p)
        ≤ (1 - θ) / (1 - θ) ^ (1 / p) :=
          div_le_div_of_nonneg_left hsub_pos.le (Real.rpow_pos_of_pos hsub_pos _) hrpow_le
      _ = (1 - θ) ^ (1 : ℝ) / (1 - θ) ^ (1 / p) := by rw [Real.rpow_one]
      _ = (1 - θ) ^ (1 - 1 / p) := (Real.rpow_sub hsub_pos 1 (1 / p)).symm
  have hgeom_sum : ∑ k ∈ Finset.Icc 1 T, θ ^ k ≤ 1 / (1 - θ) := by
    rw [sum_Icc_one_eq_sum_range]
    calc
      ∑ j ∈ Finset.range T, θ ^ (j + 1)
        ≤ ∑ j ∈ Finset.range T, θ ^ j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [pow_succ']
          exact mul_le_of_le_one_left (pow_nonneg hθ₀ j) hθ₁.le
      _ ≤ 1 / (1 - θ) := by
          rw [geom_sum_eq hθ₁.ne]
          have h1 : θ ^ T - 1 = -(1 - θ ^ T) := by ring
          have h2 : θ - 1 = -(1 - θ) := by ring
          rw [h1, h2, neg_div_neg_eq]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ₀ T]) hsub_pos.le
  have herr_sum :
      ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ ∂μ ≤
        (1 / (1 - θ)) * σ +
          (θ * η * L / (1 - θ)) * (T : ℝ) +
          ((2 : ℝ) ^ (2 / p - 1) * σ * (1 - θ) ^ (1 - 1 / p)) * (T : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 1 T,
        ∫ ω, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ ∂μ ≤
          θ ^ k * σ + θ * η * L / (1 - θ) +
            (2 : ℝ) ^ (2 / p - 1) * σ * (1 - θ) ^ (1 - 1 / p) := by
      intro k hk
      have hb := spsgd_expected_momentumErr_le hsmooth hθ₀ hθ₁ hη.le hPBCM
        (fun j hj ↦ (hD_iff j hj).1) hk
      have h3 : (2 : ℝ) ^ (2 / p - 1) * (1 - θ) * σ / (1 - θ ^ p) ^ (1 / p) ≤
          (2 : ℝ) ^ (2 / p - 1) * σ * (1 - θ) ^ (1 - 1 / p) := by
        have heq : (2 : ℝ) ^ (2 / p - 1) * (1 - θ) * σ / (1 - θ ^ p) ^ (1 / p) =
            ((2 : ℝ) ^ (2 / p - 1) * σ) * ((1 - θ) / (1 - θ ^ p) ^ (1 / p)) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hratio_θ
          (mul_nonneg (Real.rpow_nonneg zero_le_two _) hσ)
      linarith
    have hcard : (Finset.Icc 1 T).card = T := by simp
    calc
      ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖spsgdMomentumErr f x₁ θ η gBar D k ω‖ ∂μ
        ≤ ∑ k ∈ Finset.Icc 1 T,
            (θ ^ k * σ + θ * η * L / (1 - θ) +
              (2 : ℝ) ^ (2 / p - 1) * σ * (1 - θ) ^ (1 - 1 / p)) := Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Icc 1 T, θ ^ k) * σ +
            (θ * η * L / (1 - θ)) * (T : ℝ) +
            ((2 : ℝ) ^ (2 / p - 1) * σ * (1 - θ) ^ (1 - 1 / p)) * (T : ℝ) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, hcard,
            nsmul_eq_mul]
          ring
      _ ≤ (1 / (1 - θ)) * σ +
            (θ * η * L / (1 - θ)) * (T : ℝ) +
            ((2 : ℝ) ^ (2 / p - 1) * σ * (1 - θ) ^ (1 - 1 / p)) * (T : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hgeom_sum hσ]
  have htwo_pow : 2 * (2 : ℝ) ^ (2 / p - 1) = (2 : ℝ) ^ (2 / p) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]
    congr 1; ring
  have hdrift_comb :
      2 * ((θ * η * L / (1 - θ)) * (T : ℝ)) + η * L * (T : ℝ) / 2 ≤
        2 * η * L * (T : ℝ) / (1 - θ) := by
    have hdiff :
        2 * η * L * (T : ℝ) / (1 - θ) -
            (2 * ((θ * η * L / (1 - θ)) * (T : ℝ)) + η * L * (T : ℝ) / 2) =
          (3 / 2 : ℝ) * (η * L * (T : ℝ)) := by
      field_simp [hsub_pos.ne']
      ring
    have hnn : 0 ≤ (3 / 2 : ℝ) * (η * L * (T : ℝ)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hη.le hsmooth.nonneg) (Nat.cast_nonneg T))
    linarith
  have hnoise_comb :
      2 * (((2 : ℝ) ^ (2 / p - 1) * σ * (1 - θ) ^ (1 - 1 / p)) * (T : ℝ)) =
        (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) := by
    calc
      2 * (((2 : ℝ) ^ (2 / p - 1) * σ * (1 - θ) ^ (1 - 1 / p)) * (T : ℝ))
        = (2 * (2 : ℝ) ^ (2 / p - 1)) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) := by ring
      _ = (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) := by rw [htwo_pow]
  have hinit_comb : 2 * ((1 / (1 - θ)) * σ) = 2 * σ / (1 - θ) := by ring
  linarith

end MainConvergenceRates

end Papers.arxiv_2602_13413

end
