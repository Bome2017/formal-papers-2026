module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Yukhimchuk, Mladen Kolar, Martin
   Takáč, Sayantan Choudhury, "Gradient Clipping Beyond Vector Norms: A Spectral Approach for
   Matrix-Valued Parameters", arXiv:2605.11838 (v1), https://arxiv.org/abs/2605.11838v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_11838.SpectralClipping
public import Papers.arxiv_2605_11838.TechnicalLemmas
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Papers.arxiv_2605_11838.AppendixInequalities
import Papers.arxiv_2605_11838.SGDConvergence
import Papers.arxiv_2605_11838.SecondMoment

/-!
# Heavy-Tailed Potential Convergence of Spectrally Clipped SGD (Theorem 2 Part 1)

This module formalizes the potential function `φ(t) = min t (t^2)` (`phiPotential`) and
Theorem 2 Part 1 (`theorem:main_theorem`, `eq:main_theorem_eq1`) of Section 3 and Appendix C,
splitting the conditional descent step into small-gradient (`‖∇f(X_k)‖ ≤ τ/2`, controlled via
conditional Markov and Hölder bias bounds + Young's inequality) and large-gradient
(`τ/2 < ‖∇f(X_k)‖`, controlled via `half_mul_le_inner_spectralClip_self`) regimes.

## Main declarations

* `Papers.arxiv_2605_11838.phiPotential`, `Papers.arxiv_2605_11838.phiPotential_def`,
  `Papers.arxiv_2605_11838.phiPotential_apply`,
  `Papers.arxiv_2605_11838.phiPotential_nonneg`,
  `Papers.arxiv_2605_11838.phiPotential_le_self`,
  `Papers.arxiv_2605_11838.phiPotential_le_sq`: potential `φ(t) = min t (t^2)` and bounds.
* `Papers.arxiv_2605_11838.main_theorem_part1`: **Theorem 2 Part 1** (`theorem:main_theorem`,
  `eq:main_theorem_eq1`) convergence guarantee under `AssumptionBV` heavy-tailed gradient noise.

## Source correspondence

Read against `neurips26_submission.tex` (`arXiv:2605.11838v1`):

* `\label{theorem:main_theorem}`, `\label{eq:main_theorem_eq1}` (lines 371--377, 980--1197):
  `phiPotential`, `main_theorem_part1`.

## Formalization Notes

Appendix line 1188: dividing `(η^2 L / 2) C_{α,1} τ^{2-α} σ^α`
by `η / 4` yields `2 η L C_{α,1}` rather than `η L C_{α,1}` (exceeding `8 d` at `α = 2, d = 1`);
the headline Theorem 2 Part 1 bound (`main_theorem_part1`) holds verbatim via the variational
projection bound `‖G_k - C_τ(G_k)‖_F ≤ ‖G_k - ∇f(X_k)‖_F` and Young parameter `1/4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11838

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal Gradient Topology

/-! ### 1. Potential Function `φ(t) = min t (t^2)` -/

section PhiPotential

/-- Potential function `φ(t) = min t (t ^ 2)` used in Theorem 2. -/
def phiPotential (t : ℝ) : ℝ := min t (t ^ 2)

/-- Definitional formula for `phiPotential`. -/
theorem phiPotential_def (t : ℝ) : phiPotential t = min t (t ^ 2) := by rfl

/-- Evaluation lemma for `phiPotential` in `simp` normal form. -/
@[simp, grind =]
theorem phiPotential_apply (t : ℝ) : phiPotential t = min t (t ^ 2) := by rfl

/-- Nonnegativity of `phiPotential t` when `0 ≤ t`. -/
theorem phiPotential_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phiPotential t := le_min ht (sq_nonneg t)

/-- `phiPotential t ≤ t` for all `t`. -/
theorem phiPotential_le_self (t : ℝ) : phiPotential t ≤ t := min_le_left _ _

/-- `phiPotential t ≤ t ^ 2` for all `t`. -/
theorem phiPotential_le_sq (t : ℝ) : phiPotential t ≤ t ^ 2 := min_le_right _ _

end PhiPotential

/-! ### 2. Heavy-Tailed Potential Convergence (`theorem:main_theorem`, `eq:main_theorem_eq1`) -/

section Theorem2Part1

private abbrev comapX {Ω : Type*} {m n : ℕ}
    (X : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (X k) inferInstance

private lemma integrable_sub_grad_and_grad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) (k : ℕ) :
    Integrable (fun ω ↦ G k ω - ∇ f (X k ω)) μ ∧ Integrable (fun ω ↦ ∇ f (X k ω)) μ ∧
      Integrable (fun ω ↦ ‖G k ω - ∇ f (X k ω)‖) μ := by
  have hm : Measurable (fun ω ↦ G k ω - ∇ f (X k ω)) := Measurable.of_eval_matrix _ fun _ _ ↦
    (hbv.G_measurable k).eval_matrix.sub
      ((measurable_grad_matrix f).comp (hbv.X_measurable k)).eval_matrix
  have hnorm := integrable_of_integrable_rpow hbv.alpha_gt_one.le
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (measurable_norm_matrix hm).aestronglyMeasurable (hbv.noise_integrable k)
  have hdiff := hnorm.mono' (aestronglyMeasurable_of_measurable_matrix hm)
    (Eventually.of_forall fun _ ↦ le_rfl)
  have hgrad : Integrable (fun ω ↦ ∇ f (X k ω)) μ := by
    rw [show (fun ω ↦ ∇ f (X k ω)) = fun ω ↦ G k ω - (G k ω - ∇ f (X k ω)) from
      funext fun ω ↦ (sub_sub_cancel _ _).symm]
    exact (hbv.G_integrable k).sub hdiff
  exact ⟨hdiff, hgrad, hnorm⟩

private lemma frobenius_norm_sub_spectralClip_le_sub {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A M : Matrix (Fin m) (Fin n) ℝ} (hM : Matrix.spectralNorm M ≤ τ) :
    ‖A - spectralClip τ A‖ ≤ ‖A - M‖ := by
  have hsq : ‖A - spectralClip τ A‖ ^ 2 ≤ ‖A - spectralClip τ A‖ * ‖A - M‖ := by
    calc ‖A - spectralClip τ A‖ ^ 2
        = ⟪A - spectralClip τ A, A - M⟫_ℝ + ⟪A - spectralClip τ A, M - spectralClip τ A⟫_ℝ := by
          rw [← inner_add_right, sub_add_sub_cancel, real_inner_self_eq_norm_sq]
      _ ≤ ⟪A - spectralClip τ A, A - M⟫_ℝ :=
          add_le_of_nonpos_right (inner_sub_spectralClip_nonpos hτ A M hM)
      _ ≤ ‖A - spectralClip τ A‖ * ‖A - M‖ := real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (A - spectralClip τ A)) with h0 | hpos
  · exact h0 ▸ norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hpos

private lemma condExp_le_of_indicator_le {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} (hm : m ≤ m₀) {A : Set Ω}
    (hA : MeasurableSet[m] A) {Y₁ Y₂ : Ω → ℝ} (hY₁ : Integrable Y₁ μ)
    (hY₂ : Integrable Y₂ μ) (hle : A.indicator Y₁ ≤ᵐ[μ] A.indicator Y₂) :
    ∀ᵐ ω ∂μ, ω ∈ A → μ[Y₁ | m] ω ≤ μ[Y₂ | m] ω := by
  have hmono := condExp_mono (hY₁.indicator (hm A hA)) (hY₂.indicator (hm A hA)) hle (m := m)
  filter_upwards [condExp_indicator hY₁ hA, condExp_indicator hY₂ hA, hmono] with ω h1 h2 hmω hωA
  rw [Set.indicator_of_mem hωA] at h1 h2; linarith

private lemma condExp_clipBias_le_case1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ τ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) (hτ_pos : 0 < τ) (k : ℕ) :
    ∀ᵐ ω ∂μ, ‖∇ f (X k ω)‖ ≤ τ / 2 →
      ‖∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') |
        MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2 ≤
      4 * τ ^ (-2 * (α - 1)) * σ ^ (2 * α) := by
  have hm := (hbv.X_measurable k).comap_le
  have hm_grad0 : @Measurable Ω _ (comapX X k) _ (fun ω ↦ ∇ f (X k ω)) :=
    (measurable_grad_matrix f).comp (measurable_iff_comap_le.mpr le_rfl)
  let A : Set Ω := {ω | ‖∇ f (X k ω)‖ ≤ τ / 2}
  have hA : MeasurableSet[comapX X k] A := (measurable_norm_matrix hm_grad0) measurableSet_Iic
  let N : Set Ω := {ω | τ / 2 < ‖G k ω - ∇ f (X k ω)‖}
  have hs_N : MeasurableSet N := measurableSet_lt measurable_const (measurable_norm_matrix
    (Measurable.of_eval_matrix _ fun _ _ ↦
      (hbv.G_measurable k).eval_matrix.sub (hm_grad0.mono hm le_rfl).eval_matrix))
  have hs_N_eq : N = {ω | (τ / 2) ^ α < ‖G k ω - ∇ f (X k ω)‖ ^ α} := by
    ext ω; exact (Real.rpow_lt_rpow_iff (by positivity) (norm_nonneg _)
      (lt_trans zero_lt_one hbv.alpha_gt_one)).symm
  have hN_markov :
      μ[N.indicator (fun _ ↦ (1 : ℝ)) | comapX X k] ≤ᵐ[μ] fun _ ↦ (2 / τ) ^ α * σ ^ α := by
    have hmk := condExp_indicator_gt_le_div (m := comapX X k)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) α) (hbv.noise_integrable k)
      (Real.rpow_pos_of_pos (by positivity : 0 < τ / 2) α)
      (show MeasurableSet {ω | (τ / 2) ^ α < ‖G k ω - ∇ f (X k ω)‖ ^ α} from hs_N_eq ▸ hs_N)
    rw [← hs_N_eq] at hmk
    have hinv : 1 / (τ / 2) ^ α = (2 / τ) ^ α := by
      rw [one_div, ← Real.inv_rpow (by positivity), inv_div]
    filter_upwards [hmk, hbv.alpha_moment_le k] with ω hω hmom
    rw [hinv] at hω; exact hω.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
  have hclip_int := integrable_spectralClip (μ := μ) hτ_pos.le (hbv.G_measurable k)
  obtain ⟨_, _, hint_dnorm⟩ := integrable_sub_grad_and_grad hbv k
  have hint_prod : Integrable (fun ω ↦ ‖G k ω - ∇ f (X k ω)‖ *
      N.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    rw [show (fun ω ↦ ‖G k ω - ∇ f (X k ω)‖ * N.indicator (fun _ ↦ (1 : ℝ)) ω) =
        N.indicator (fun ω ↦ ‖G k ω - ∇ f (X k ω)‖) from
      funext fun ω ↦ by by_cases hω : ω ∈ N <;> simp [hω]]
    exact hint_dnorm.indicator hs_N
  have hbias_pt : A.indicator (fun ω ↦ ‖G k ω - spectralClip τ (G k ω)‖) ≤ᵐ[μ]
      A.indicator (fun ω ↦ ‖G k ω - ∇ f (X k ω)‖ * N.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hωA : ω ∈ A
    · simp only [Set.indicator_of_mem hωA]; have hωA' : ‖∇ f (X k ω)‖ ≤ τ / 2 := hωA
      by_cases hGτ : ‖G k ω‖ ≤ τ
      · rw [spectralClip_eq_self_of_frobenius_norm_le hτ_pos.le hGτ, sub_self, norm_zero]
        exact mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      · have hτlt : τ < ‖G k ω‖ := not_le.mp hGτ
        have htri : ‖G k ω‖ ≤ ‖G k ω - ∇ f (X k ω)‖ + ‖∇ f (X k ω)‖ := by
          simpa only [sub_add_cancel] using norm_add_le (G k ω - ∇ f (X k ω)) (∇ f (X k ω))
        have hωN : ω ∈ N := by change τ / 2 < ‖G k ω - ∇ f (X k ω)‖; linarith
        simp only [Set.indicator_of_mem hωN, mul_one]
        exact frobenius_norm_sub_spectralClip_le_sub hτ_pos.le
          ((Matrix.spectralNorm_le_frobenius_norm _).trans (by linarith))
    · simp only [Set.indicator_of_notMem hωA, le_rfl]
  have hC2_alg : ((σ ^ α) ^ (1 / α) * ((2 / τ) ^ α * σ ^ α) ^ (1 - 1 / α)) ^ 2 ≤
      4 * τ ^ (-2 * (α - 1)) * σ ^ (2 * α) := by
    have hα0 : α ≠ 0 := (lt_trans zero_lt_one hbv.alpha_gt_one).ne'
    have h2τ_nn : 0 ≤ 2 / τ := div_nonneg zero_le_two hτ_pos.le
    have hbase : (σ ^ α) ^ (1 / α) * ((2 / τ) ^ α * σ ^ α) ^ (1 - 1 / α) =
        (2 / τ) ^ (α - 1) * σ ^ α := by
      rw [← Real.rpow_mul hbv.sigma_pos.le, mul_one_div_cancel hα0, Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg h2τ_nn α) (Real.rpow_nonneg hbv.sigma_pos.le α),
        ← Real.rpow_mul h2τ_nn, ← Real.rpow_mul hbv.sigma_pos.le,
        show α * (1 - 1 / α) = α - 1 by field_simp [hα0],
        show σ * ((2 / τ) ^ (α - 1) * σ ^ (α - 1)) =
          (2 / τ) ^ (α - 1) * (σ ^ (1 : ℝ) * σ ^ (α - 1)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hbv.sigma_pos, show (1 + (α - 1) : ℝ) = α by ring]
    have h3 : (2 / τ) ^ (α - 1) ≤ 2 * τ ^ (-(α - 1)) := by
      rw [Real.div_rpow zero_le_two hτ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith [hbv.alpha_le_two])).trans_eq (Real.rpow_one 2)) (by positivity)
    rw [hbase]
    refine (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg h2τ_nn _)
        (Real.rpow_nonneg hbv.sigma_pos.le _))
      (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hbv.sigma_pos.le _)) 2).trans_eq ?_
    rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_two (τ ^ _),
      ← Real.rpow_mul hτ_pos.le, ← Real.rpow_two (σ ^ _), ← Real.rpow_mul hbv.sigma_pos.le,
      show -(α - 1) * 2 = -2 * (α - 1) by ring, show α * 2 = 2 * α by ring]
  filter_upwards [condExp_le_of_indicator_le hm hA ((hbv.G_integrable k).sub hclip_int.1).norm
      hint_prod hbias_pt,
    condExp_mul_indicator_le hm hbv.alpha_gt_one hs_N (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hbv.noise_integrable k) hint_dnorm,
    hbv.alpha_moment_le k, hN_markov, clipBias_eq_expected_clip_diff hbv hτ_pos.le k,
    _root_.norm_condExp_le (m := comapX X k) (μ := μ)
      (fun ω' ↦ G k ω' - spectralClip τ (G k ω')),
    condExp_nonneg (m := comapX X k) (μ := μ)
      (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (s := N)
        (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω),
    condExp_nonneg (m := comapX X k) (μ := μ)
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg (G k ω - ∇ f (X k ω))) α)]
    with ω hcbA hhold hmom hNm hdeq hnce hN0 hM0 hωA
  have hα_pos : 0 < α := lt_trans zero_lt_one hbv.alpha_gt_one
  have hq_nn : 0 ≤ 1 - 1 / α := sub_nonneg.mpr (div_le_one_of_le₀ hbv.alpha_gt_one.le hα_pos.le)
  have hlin : ‖∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω‖ ≤
      (σ ^ α) ^ (1 / α) * ((2 / τ) ^ α * σ ^ α) ^ (1 - 1 / α) :=
    (by rw [hdeq] :
        ‖∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω‖ =
          ‖(μ[fun ω' ↦ G k ω' - spectralClip τ (G k ω') | comapX X k]) ω‖).trans_le
      (hnce.trans ((hcbA hωA).trans (hhold.trans (mul_le_mul
        (Real.rpow_le_rpow hM0 hmom (by positivity)) (Real.rpow_le_rpow hN0 hNm hq_nn)
        (Real.rpow_nonneg hN0 _) (Real.rpow_nonneg (Real.rpow_nonneg hbv.sigma_pos.le _) _)))))
  exact (pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans hC2_alg

private lemma main_theorem_case1_condExp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm_pos : 0 < m) (hn_pos : 0 < n) {L : ℝ}
    (hL : 0 < L) {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf : IsLSmooth L f)
    (hbdd : BddBelow (Set.range f)) {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ η τ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * L)) (hτ_pos : 0 < τ) (k : ℕ) :
    ∀ᵐ ω ∂μ, ‖∇ f (X k ω)‖ ≤ τ / 2 →
      μ[fun ω' ↦ f (X (k + 1) ω') | MeasurableSpace.comap (X k) inferInstance] ω ≤
        f (X k ω) - (η / 4) * phiPotential ‖∇ f (X k ω)‖ +
          8 * η * τ ^ (-2 * (α - 1)) * σ ^ (2 * α) +
          2 * η ^ 2 * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α := by
  have hd_ge1 : (1 : ℝ) ≤ (min m n : ℝ) := by
    have : 1 ≤ min m n := Nat.le_min.mpr ⟨hm_pos, hn_pos⟩; exact_mod_cast this
  have hC1_le : (5 / 32 : ℝ) * CAlphaD α m n ≤ 2 * (min m n : ℝ) := by
    rw [CAlphaD_def]
    have h2 : (2 : ℝ) ^ (4 - α) ≤ 8 := (Real.rpow_le_rpow_of_exponent_le one_le_two
      (show 4 - α ≤ (3 : ℝ) by linarith [hbv.alpha_gt_one])).trans_eq (by norm_num)
    have hd : ((min m n : ℝ)) ^ (1 - α / 2) ≤ (min m n : ℝ) := (Real.rpow_le_rpow_of_exponent_le
      hd_ge1 (show 1 - α / 2 ≤ (1 : ℝ) by linarith [hbv.alpha_gt_one])).trans_eq (Real.rpow_one _)
    linarith [mul_le_mul h2 hd (Real.rpow_nonneg (by linarith) _) (by norm_num : (0 : ℝ) ≤ 8)]
  filter_upwards [condExp_f_succ_le_inner hL hf hbdd hbv hX₀ hsgd hη_pos.le hτ_pos.le k,
    condExp_norm_sq_spectralClip_young_le hbv hτ_pos.le (by norm_num : (0 : ℝ) < 1 / 4) k,
    condExp_clipBias_le_case1 hbv hτ_pos k] with ω hin hy h_bias_imp hωA
  have hy_in : η * ⟪∇ f (X k ω), ∇ f (X k ω) -
        (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω⟫_ℝ ≤
      (η / 8) * ‖∇ f (X k ω)‖ ^ 2 + 2 * η * ‖∇ f (X k ω) -
        (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (inner_le_young (by norm_num : (0 : ℝ) < 1 / 4)
      (∇ f (X k ω)) (∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω))
      hη_pos.le).trans_eq (by ring)
  have hid : ⟪∇ f (X k ω), (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω⟫_ℝ =
      ‖∇ f (X k ω)‖ ^ 2 - ⟪∇ f (X k ω), ∇ f (X k ω) -
        (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  rw [show 1 + 1 / (1 / 4 : ℝ) = (5 : ℝ) by norm_num,
    show (1 + (1 / 4 : ℝ)) / 4 = (5 / 16 : ℝ) by norm_num] at hy
  have hm_y : (η ^ 2 * L / 2) * (μ[fun ω' ↦ ‖spectralClip τ (G k ω')‖ ^ 2 | comapX X k]) ω ≤
      (5 / 2) * η ^ 2 * L * ‖∇ f (X k ω)‖ ^ 2 +
        (η ^ 2 * L / 2) * ((5 / 16 : ℝ) * CAlphaD α m n * τ ^ (2 - α) * σ ^ α) :=
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ η ^ 2 * L / 2)).trans_eq (by ring)
  have h_err_y : (η ^ 2 * L / 2) * ((5 / 16 : ℝ) * CAlphaD α m n * τ ^ (2 - α) * σ ^ α) ≤
      2 * η ^ 2 * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α :=
    ((show (η ^ 2 * L / 2) * ((5 / 16 : ℝ) * CAlphaD α m n * τ ^ (2 - α) * σ ^ α) =
        (η ^ 2 * L * τ ^ (2 - α) * σ ^ α) * ((5 / 32 : ℝ) * CAlphaD α m n) by ring).trans_le
      (mul_le_mul_of_nonneg_left hC1_le (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg η) hL.le)
        (Real.rpow_nonneg hτ_pos.le _)) (Real.rpow_nonneg hbv.sigma_pos.le _)))).trans_eq (by ring)
  have h52 : (5 / 2 : ℝ) * η * L ≤ 5 / 8 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (by norm_num)) hL.le).trans_eq
      (by field_simp [hL.ne']; norm_num)
  have h14 : η / 4 ≤ (7 / 8) * η - (5 / 2) * η ^ 2 * L := by
    have hsub : (1 / 4 : ℝ) ≤ 7 / 8 - (5 / 2) * η * L := by linarith
    calc η / 4 = η * (1 / 4) := by ring
      _ ≤ η * (7 / 8 - (5 / 2) * η * L) := mul_le_mul_of_nonneg_left hsub hη_pos.le
      _ = (7 / 8) * η - (5 / 2) * η ^ 2 * L := by ring
  have hdrop : (η / 4) * phiPotential ‖∇ f (X k ω)‖ ≤
      (7 / 8) * η * ‖∇ f (X k ω)‖ ^ 2 - (5 / 2) * η ^ 2 * L * ‖∇ f (X k ω)‖ ^ 2 :=
    ((mul_le_mul_of_nonneg_left (phiPotential_le_sq _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right h14 (sq_nonneg _))).trans_eq (by ring)
  have h8bias := (mul_le_mul_of_nonneg_left (h_bias_imp hωA)
    (by positivity : 0 ≤ 2 * η)).trans_eq
    (by ring : 2 * η * (4 * τ ^ (-2 * (α - 1)) * σ ^ (2 * α)) =
      8 * η * τ ^ (-2 * (α - 1)) * σ ^ (2 * α))
  dsimp only [comapX] at hy_in hid hm_y
  rw [hid, mul_sub] at hin; linarith

private lemma main_theorem_case2_condExp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm_pos : 0 < m) (hn_pos : 0 < n) {L : ℝ}
    (hL : 0 < L) {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf : IsLSmooth L f)
    (hbdd : BddBelow (Set.range f)) {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ η τ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (min m n : ℝ) * L)) (hτ : max 2 (8 * σ) ≤ τ)
    (k : ℕ) :
    ∀ᵐ ω ∂μ, τ / 2 < ‖∇ f (X k ω)‖ →
      μ[fun ω' ↦ f (X (k + 1) ω') | MeasurableSpace.comap (X k) inferInstance] ω ≤
        f (X k ω) - (η / 4) * phiPotential ‖∇ f (X k ω)‖ +
          8 * η * τ ^ (-2 * (α - 1)) * σ ^ (2 * α) +
          2 * η ^ 2 * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α := by
  have h2τ : 2 ≤ τ := (le_max_left _ _).trans hτ
  have h8σ : 8 * σ ≤ τ := (le_max_right _ _).trans hτ
  have hτ_pos : 0 < τ := by linarith
  have hm := (hbv.X_measurable k).comap_le
  have hclip_int := integrable_spectralClip (μ := μ) hτ_pos.le (hbv.G_measurable k)
  have hsm_clipGrad := stronglyMeasurable_of_measurable_matrix
    (((measurable_spectralClip hτ_pos.le).comp (measurable_grad_matrix f)).comp
      (measurable_iff_comap_le.mpr le_rfl : @Measurable Ω _ (comapX X k) _ (X k)))
  have hint_cGrad : Integrable (fun ω ↦ spectralClip τ (∇ f (X k ω))) μ :=
    Integrable.of_bound (hsm_clipGrad.mono hm).aestronglyMeasurable (Real.sqrt (min m n : ℝ) * τ)
      (Eventually.of_forall fun ω ↦ frobenius_norm_spectralClip_le_sqrt_min_mul hτ_pos.le _)
  have hce_cGrad : μ[fun ω ↦ spectralClip τ (∇ f (X k ω)) | comapX X k] =
      fun ω ↦ spectralClip τ (∇ f (X k ω)) :=
    condExp_of_stronglyMeasurable hm hsm_clipGrad hint_cGrad
  have hsub_int :
      Integrable (fun ω ↦ spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))) μ :=
    hclip_int.1.sub hint_cGrad
  have hce_split : μ[fun ω ↦ spectralClip τ (G k ω) | comapX X k] =ᵐ[μ] fun ω ↦
      spectralClip τ (∇ f (X k ω)) +
        (μ[fun ω' ↦ spectralClip τ (G k ω') - spectralClip τ (∇ f (X k ω')) | comapX X k]) ω := by
    have heq : (fun ω ↦ spectralClip τ (G k ω)) = (fun ω ↦ spectralClip τ (∇ f (X k ω))) +
        (fun ω ↦ spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))) := by ext ω; simp
    filter_upwards [condExp_add hint_cGrad hsub_int (comapX X k)] with ω hω
    rw [heq]; simpa only [Pi.add_apply, hce_cGrad] using hω
  obtain ⟨_, _, hint_dnorm⟩ := integrable_sub_grad_and_grad hbv k
  have hce_lip := condExp_mono (m := comapX X k) hsub_int.norm hint_dnorm
    (Eventually.of_forall fun ω ↦ frobenius_norm_spectralClip_sub_le hτ_pos.le _ _)
  have hce_jensen : μ[fun ω ↦ ‖G k ω - ∇ f (X k ω)‖ | comapX X k] ≤ᵐ[μ] fun _ ↦ σ := by
    have hα_pos : 0 < α := lt_trans zero_lt_one hbv.alpha_gt_one
    have hj := condExp_rpow_le_rpow_condExp hm (q := 1 / α) (by positivity)
      (div_le_one_of_le₀ hbv.alpha_gt_one.le hα_pos.le)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) α) (hbv.noise_integrable k)
    have heq : (fun ω ↦ (‖G k ω - ∇ f (X k ω)‖ ^ α) ^ (1 / α)) = fun ω ↦ ‖G k ω - ∇ f (X k ω)‖ :=
      funext fun ω ↦ by rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hα_pos.ne',
        Real.rpow_one]
    filter_upwards [hj, hbv.alpha_moment_le k, condExp_nonneg (m := comapX X k) (μ := μ)
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg (G k ω - ∇ f (X k ω))) α)]
      with ω hjω hmom hnn
    rw [heq] at hjω
    exact hjω.trans ((Real.rpow_le_rpow hnn hmom (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hbv.sigma_pos.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one]))
  have hce_clip2 : μ[fun ω ↦ ‖spectralClip τ (G k ω)‖ ^ 2 | comapX X k] ≤ᵐ[μ]
      fun _ ↦ (min m n : ℝ) * τ ^ 2 :=
    (condExp_mono hclip_int.2 (integrable_const _) (Eventually.of_forall fun ω ↦
      frobenius_norm_spectralClip_sq_le_min_mul hτ_pos.le (G k ω)) (m := comapX X k)).trans_eq
      (EventuallyEq.of_eq (condExp_const hm ((min m n : ℝ) * τ ^ 2)))
  filter_upwards [condExp_f_succ_le_inner hL hf hbdd hbv hX₀ hsgd hη_pos.le hτ_pos.le k,
    hce_split, _root_.norm_condExp_le (m := comapX X k) (μ := μ)
      (fun ω ↦ spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))),
    hce_lip, hce_jensen, hce_clip2] with ω h1 hsp hnce hlip hjen hc2 hωgt
  rw [hsp, inner_add_right, mul_add] at h1
  have hcs : -⟪∇ f (X k ω), (μ[fun ω' ↦ spectralClip τ (G k ω') -
      spectralClip τ (∇ f (X k ω')) | comapX X k]) ω⟫_ℝ ≤ ‖∇ f (X k ω)‖ * σ :=
    ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left (hnce.trans (hlip.trans hjen)) (norm_nonneg _))
  have h_in_diff : -(η * ⟪∇ f (X k ω), (μ[fun ω' ↦ spectralClip τ (G k ω') -
      spectralClip τ (∇ f (X k ω')) | comapX X k]) ω⟫_ℝ) ≤ η * σ * ‖∇ f (X k ω)‖ := by
    calc -(η * ⟪∇ f (X k ω), _⟫_ℝ) = η * (-⟪∇ f (X k ω), _⟫_ℝ) := by ring
      _ ≤ η * (‖∇ f (X k ω)‖ * σ) := mul_le_mul_of_nonneg_left hcs hη_pos.le
      _ = η * σ * ‖∇ f (X k ω)‖ := by ring
  have hm_self := mul_le_mul_of_nonneg_left (half_mul_le_inner_spectralClip_self hτ_pos.le hωgt)
    hη_pos.le
  have hm_c2 := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ η ^ 2 * L / 2)
  have hquad_d : (η ^ 2 * L / 2) * ((min m n : ℝ) * τ ^ 2) ≤
      η ^ 2 * (min m n : ℝ) * L * τ * ‖∇ f (X k ω)‖ :=
    (show (η ^ 2 * L / 2) * ((min m n : ℝ) * τ ^ 2) =
        (η ^ 2 * (min m n : ℝ) * L * τ) * (τ / 2) by ring).trans_le
      (mul_le_mul_of_nonneg_left hωgt.le (by positivity))
  have hd_pos : (0 : ℝ) < (min m n : ℝ) := by
    have : 1 ≤ min m n := Nat.le_min.mpr ⟨hm_pos, hn_pos⟩; exact_mod_cast (by omega : 0 < min m n)
  have h_eta_d : 1 / 2 ≤ 1 - 2 * η * (min m n : ℝ) * L := by
    have hmul := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le zero_le_two)
      (mul_nonneg hd_pos.le hL.le)).trans_eq
      (by field_simp [hd_pos.ne', hL.ne']; norm_num :
        2 * (1 / (4 * (min m n : ℝ) * L)) * ((min m n : ℝ) * L) = 1 / 2)
    linarith
  have h2' := mul_le_mul_of_nonneg_left h_eta_d hτ_pos.le
  have h_coeff : (η / 4) * ‖∇ f (X k ω)‖ ≤
      η * ((τ / 2) * ‖∇ f (X k ω)‖) - η * σ * ‖∇ f (X k ω)‖ -
        η ^ 2 * (min m n : ℝ) * L * τ * ‖∇ f (X k ω)‖ :=
    (mul_le_mul_of_nonneg_right ((show (η / 4 : ℝ) = (η / 2) * (1 / 2) by ring).trans_le
      (mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ τ * (1 - 2 * η * (min m n : ℝ) * L) - 2 * σ)
        (by positivity : 0 ≤ η / 2))) (norm_nonneg _)).trans_eq (by ring)
  have hphi := mul_le_mul_of_nonneg_left (phiPotential_le_self ‖∇ f (X k ω)‖)
    (by positivity : 0 ≤ η / 4)
  have herr1 : 0 ≤ 8 * η * τ ^ (-2 * (α - 1)) * σ ^ (2 * α) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hτ_pos.le _))
      (Real.rpow_nonneg hbv.sigma_pos.le _)
  have herr2 : 0 ≤ 2 * η ^ 2 * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hτ_pos.le _))
      (Real.rpow_nonneg hbv.sigma_pos.le _)
  dsimp only [comapX] at h_in_diff
  linarith

/-- **Theorem 2 Part 1 (`theorem:main_theorem`, `eq:main_theorem_eq1`)**: convergence of spectrally
clipped SGD in the `φ(‖∇f(X_k)‖)` potential under heavy-tailed `AssumptionBV` noise. -/
theorem main_theorem_part1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm_pos : 0 < m) (hn_pos : 0 < n) {L : ℝ}
    (hL : 0 < L) {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf : IsLSmooth L f)
    (hbdd : BddBelow (Set.range f)) {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) {η τ : ℝ}
    (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (min m n : ℝ) * L))
    (hτ : max 2 (8 * σ) ≤ τ) {K : ℕ} (hK : 1 ≤ K) :
    Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∫ ω, phiPotential ‖∇ f (X k ω)‖ ∂μ) ≤
      4 * (f X₀ - sInf (Set.range f)) / (η * (K : ℝ)) +
        32 * τ ^ (-2 * (α - 1)) * σ ^ (2 * α) +
        8 * η * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α := by
  have hd_ge1 : (1 : ℝ) ≤ (min m n : ℝ) := by
    have : 1 ≤ min m n := Nat.le_min.mpr ⟨hm_pos, hn_pos⟩; exact_mod_cast this
  have hη_le_1 : η ≤ 1 / (4 * L) :=
    hη_le.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_two ((le_max_left _ _).trans hτ)
  let err0 : ℝ := 8 * η * τ ^ (-2 * (α - 1)) * σ ^ (2 * α) +
    2 * η ^ 2 * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α
  let fStar := sInf (Set.range f)
  have hlow : ∀ Z, fStar ≤ f Z := fun Z ↦ csInf_le hbdd (Set.mem_range_self Z)
  have htel := telescoping_inf_bound_condExp μ hf hbdd hX₀ hbv.X_measurable hsgd hη_pos.le
    hτ_pos.le hK (by positivity : 0 < η / 4) (fun k ω ↦ phiPotential ‖∇ f (X k ω)‖)
    (fun _ _ ↦ err0)
    (fun k ↦ by
      obtain ⟨Bgrad, _, hBgrad⟩ := exists_bound_grad_of_clippedSGD hf hL hsgd hX₀
        (fun _ ↦ hη_pos.le) (fun _ ↦ hτ_pos.le) fStar hlow k
      exact (integrable_const (Bgrad ^ 2)).mono'
        ((continuous_id.min (continuous_pow 2)).measurable.comp
          (measurable_norm_matrix ((measurable_grad_matrix f).comp
            (hbv.X_measurable k)))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (phiPotential_nonneg
          (norm_nonneg _))).trans_le ((phiPotential_le_sq _).trans
            (pow_le_pow_left₀ (norm_nonneg _) (hBgrad ω) 2))))
    (fun _ ↦ integrable_const err0)
    (fun k ↦ by
      filter_upwards [main_theorem_case1_condExp hm_pos hn_pos hL hf hbdd hbv hX₀ hsgd hη_pos
          hη_le_1 hτ_pos k,
        main_theorem_case2_condExp hm_pos hn_pos hL hf hbdd hbv hX₀ hsgd hη_pos hη_le hτ k] with
        ω hc1 hc2
      by_cases hω : ‖∇ f (X k ω)‖ ≤ τ / 2
      · exact (hc1 hω).trans_eq (by dsimp only [err0]; ring)
      · exact (hc2 (lt_of_not_ge hω)).trans_eq (by dsimp only [err0]; ring))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine htel.trans_eq ?_
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp only [err0]; field_simp [hη_pos.ne', hK_pos.ne']; ring

end Theorem2Part1

end Papers.arxiv_2605_11838

end
