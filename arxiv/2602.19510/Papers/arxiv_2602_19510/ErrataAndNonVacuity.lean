module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19510.Defs
public import Papers.arxiv_2602_19510.QuadraticExample
public import Papers.arxiv_2602_19510.DeterministicConvergence
public import Papers.arxiv_2602_19510.StochasticOracles
public import Papers.arxiv_2602_19510.StochasticConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Calculus.Gradient

/-!
# Formalization Notes Disproofs and Counterexamples

This module provides compiling counterexamples for the mathematical discrepancies identified in
Das, Patel, Razaviyayn, and Mirrokni, `arXiv:2602.19510v1` (documented in
`README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2602_19510.erratum_literal_domain_loss_unsat`,
  `erratum_quadDomainLoss_not_literal`, `erratum_quadDomainLoss_unbounded_grad`,
  `quad_satisfies_repaired_assumptions` — Erratum 1: literal global `G`-Lipschitzness +
  `μ`-strong convexity has no inhabitants on any nontrivial inner product space,
  whereas localized `trajectoryTube` bounds hold.
* `Papers.arxiv_2602_19510.erratum_stoc_first_moment_regret_false` — Erratum 2a: the
  first-moment mirror-descent regret extension (`main.tex:1410-1413`) fails under independent
  stochastic gradient steps.
* `Papers.arxiv_2602_19510.erratum_eq_30_dec30_ii_false` — Erratum 2b: Eq. `(30-dec30-ii)`
  (`main.tex:1404-1409`) fails under bounded variance alone due to the coordinate maximum
  preceding the expectation.
* `Papers.arxiv_2602_19510.erratum_stoc_threshold_missing_log` — Erratum 3: the horizon lower
  bound (`main.tex:1360`, `1582`) requires an extra `log(σ^2 / (μ^2 R_bar^2))` factor.

## Source correspondence

* Section 5.1 Assumption 5.1 (`\label{asmp-1}`, `main.tex:419-422`, `180`):
  `erratum_literal_domain_loss_unsat`, `erratum_quadDomainLoss_not_literal`.
* Appendix D Theorem D.1 proof (`\label{eq:30-dec30-ii}`, `main.tex:1404-1413`, `1360`, `1582`):
  `erratum_stoc_first_moment_regret_false`, `erratum_eq_30_dec30_ii_false`,
  `erratum_stoc_threshold_missing_log`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_19510

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Gradient BigOperators InnerProductSpace ENNReal NNReal

/-! ### Common Quadratic Curvature Helpers -/

private lemma hasGradientAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c θ : E) :
    HasGradientAt (fun y : E ↦ ‖y - c‖ ^ 2 / 2) (θ - c) θ := by
  have hg := (hasGradientAt_iff_hasFDerivAt.mp
    (TauCeti.hasGradientAt_norm_sq_sub c θ)).const_mul (1 / 2 : ℝ)
  have hfn : (fun y : E ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) = fun y ↦ ‖y - c‖ ^ 2 / 2 := by
    ext y; ring
  have hderiv : (1 / 2 : ℝ) • (toDual ℝ E) ((2 : ℝ) • (θ - c)) = toDual ℝ E (θ - c) := by
    rw [← map_smul, smul_smul]; norm_num
  rw [hfn, hderiv] at hg
  exact hasGradientAt_iff_hasFDerivAt.mpr hg

private lemma gradient_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c θ : E) :
    ∇ (fun y : E ↦ ‖y - c‖ ^ 2 / 2) θ = θ - c :=
  (hasGradientAt_half_norm_sq_sub c θ).gradient

private lemma hasLipschitzGrad_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun y : E ↦ ‖y - c‖ ^ 2 / 2)
      (∇ (fun y : E ↦ ‖y - c‖ ^ 2 / 2)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hg := hasGradientAt_half_norm_sq_sub c x
    rw [hasGradientAt_iff_hasFDerivAt, show toDual ℝ E (x - c) = innerSL ℝ (x - c) by ext; rfl]
      at hg
    rwa [gradient_half_norm_sq_sub]
  · simp [gradient_half_norm_sq_sub]

private lemma strongConvexOn_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn univ 1 (fun y : E ↦ ‖y - c‖ ^ 2 / 2) := by
  have hbase := TauCeti.strongConvexOn_half_mul_norm_sq (E := E) 1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h2 := hbase.2 (mem_univ (x - c)) (mem_univ (y - c)) ha hb hab
  have hlin : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    have hsm : (1 : ℝ) • c = a • c + b • c := by rw [← add_smul, hab]
    rw [one_smul] at hsm
    conv_lhs => rw [hsm]
    simp only [smul_sub]
    abel
  have hdiff : (x - c) - (y - c) = x - y := by abel
  rw [← hlin, hdiff] at h2
  dsimp only at h2
  simp only [smul_eq_mul] at h2 ⊢
  linarith

private lemma contDiff_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    ContDiff ℝ 2 (fun y : E ↦ ‖y - c‖ ^ 2 / 2) := by
  have heq : (fun y : E ↦ ‖y - c‖ ^ 2 / 2) = fun y ↦ ⟪y - c, y - c⟫_ℝ / 2 := by
    ext y; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).div_const 2

/-! ### Erratum 1: Literal Global Assumption 5.1 Unsatisfiability and Localized Repair -/

/-- **Erratum 1** (`\label{asmp-1}`, `main.tex:419-422` and `main.tex:180`): combining global
$\mu$-strong convexity ($\mu > 0$) with a global gradient norm bound $\|\nabla f(\theta)\| \le G$
on all of $E$ is unsatisfiable on any nontrivial complete inner product space. -/
theorem erratum_literal_domain_loss_unsat {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] (G L μ : ℝ) (f : E → ℝ) :
    ¬ IsLiteralDomainLoss G L μ f := by
  intro h
  obtain ⟨hμ, hG, hconv, hsmooth, hbd⟩ := isLiteralDomainLoss_iff.mp h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (2 * G + 1) / (μ * ‖v‖)
  have ht_pos : 0 < t := div_pos (by linarith) (mul_pos hμ hv_pos)
  have hco := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hconv hsmooth.hasFDerivAt
    (t • v) 0
  have hlhs : μ * ‖t • v - 0‖ = 2 * G + 1 := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp only [t]
    have h1 := hμ.ne'
    have h2 := hv_pos.ne'
    field_simp
  have hrhs : ‖∇ f (t • v) - ∇ f 0‖ ≤ 2 * G :=
    (norm_sub_le _ _).trans ((add_le_add (hbd (t • v)) (hbd 0)).trans_eq (two_mul G).symm)
  linarith

/-- Concrete instance of Erratum 1: the Section 5 motivating quadratic domain loss
`quadDomainLoss j` violates `IsLiteralDomainLoss G L μ` for all `G L μ : ℝ`. -/
theorem erratum_quadDomainLoss_not_literal (G L μ : ℝ) (j : Fin 2) :
    ¬ IsLiteralDomainLoss G L μ (quadDomainLoss j) :=
  erratum_literal_domain_loss_unsat G L μ (quadDomainLoss j)

/-- Even without `IsLiteralDomainLoss`, `‖∇ (quadDomainLoss 0) θ‖` is unbounded over
`EuclideanSpace ℝ (Fin 1)`. -/
theorem erratum_quadDomainLoss_unbounded_grad (G : ℝ) :
    ∃ θ : EuclideanSpace ℝ (Fin 1), G < ‖∇ (quadDomainLoss 0) θ‖ := by
  refine ⟨ofScalar (max G 0 + 1), ?_⟩
  have hfn : quadDomainLoss 0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - 0‖ ^ 2 / 2 := by
    ext θ; simp [EuclideanSpace.norm_sq_eq]
  rw [hfn, gradient_half_norm_sq_sub, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [ofScalar_apply, Real.norm_eq_abs, sq_abs]
  have h1 : 0 ≤ max G 0 + 1 := by positivity
  rw [Real.sqrt_sq h1]
  exact lt_of_le_of_lt (le_max_left G 0) (lt_add_one _)

/-- Repaired assumptions hold for the Section 5 motivating quadratic example on every
nonnegative-radius `trajectoryTube`. -/
theorem quad_satisfies_repaired_assumptions {R : ℝ} (hR : 0 ≤ R) :
    HasDomainCurvature 1 1 quadDomainLoss ∧
      HasValLossSmoothness 1 quadValLoss ∧
      (∀ j : Fin 2, HasGradNormBoundOn (trajectoryTube quadDomainLoss R) (R + 1)
        (quadDomainLoss j)) ∧
      HasGradNormBoundOn (trajectoryTube quadDomainLoss R) (R + 1) quadValLoss ∧
      ConvexOn ℝ (simplexSet 2) (outerObj quadDomainLoss quadValLoss) ∧
      IsHessianApproximator quadDomainLoss 1 1 0 (isotropicHessianApprox (fun _ ↦ 1)) := by
  have hfn0 : quadDomainLoss 0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - 0‖ ^ 2 / 2 := by
    ext θ; simp [EuclideanSpace.norm_sq_eq]
  have hfn1 : quadDomainLoss 1 = fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - ofScalar 1‖ ^ 2 / 2 := by
    ext θ; simp [EuclideanSpace.norm_sq_eq]
  have hfnV : quadValLoss = fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - 0‖ ^ 2 / 2 := by
    ext θ; simp [EuclideanSpace.norm_sq_eq]
  have hcurv : HasDomainCurvature 1 1 quadDomainLoss := by
    rw [hasDomainCurvature_iff]
    refine ⟨zero_lt_one, zero_lt_one, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [hfn0]
      exact ⟨contDiff_half_norm_sq_sub 0, strongConvexOn_half_norm_sq_sub 0,
        hasLipschitzGrad_half_norm_sq_sub 0⟩
    · rw [hfn1]
      exact ⟨contDiff_half_norm_sq_sub (ofScalar 1), strongConvexOn_half_norm_sq_sub (ofScalar 1),
        hasLipschitzGrad_half_norm_sq_sub (ofScalar 1)⟩
  have hval : HasValLossSmoothness 1 quadValLoss := by
    rw [hasValLossSmoothness_iff, hfnV]
    exact ⟨zero_le_one, (contDiff_half_norm_sq_sub 0).of_le (by norm_num),
      hasLipschitzGrad_half_norm_sq_sub 0⟩
  have htube : ∀ θ ∈ trajectoryTube quadDomainLoss R, ‖θ‖ ≤ R + 1 ∧ ‖θ - ofScalar 1‖ ≤ R + 1 := by
    rintro θ hθ
    obtain ⟨w, hw, hle⟩ := mem_trajectoryTube_iff.mp hθ
    rw [thetaStar_quadDomainLoss hw] at hle
    obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
    have hw0' : 0 ≤ w 0 := hw_nn 0
    have hw1' : 0 ≤ w 1 := hw_nn 1
    have hsum' : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw_sum
    have hnorm_star : ‖ofScalar (1 - w 0)‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [ofScalar_apply, Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq (by linarith)]
      linarith
    have hnorm_sub1 : ‖ofScalar (1 - w 0) - ofScalar 1‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, ofScalar_apply, Real.norm_eq_abs, sq_abs,
        show (1 - w 0) - 1 = -w 0 by ring, neg_sq]
      rw [Real.sqrt_sq hw0']
      linarith
    have h1 : ‖θ‖ ≤ R + 1 :=
      by linarith [hle, norm_sub_norm_le θ (ofScalar (1 - w 0)), hnorm_star]
    have h2 : ‖θ - ofScalar 1‖ ≤ R + 1 := by
      have hsub : θ - ofScalar 1 =
          (θ - ofScalar (1 - w 0)) + (ofScalar (1 - w 0) - ofScalar 1) := by abel
      rw [hsub]
      linarith [hle, norm_add_le (θ - ofScalar (1 - w 0)) (ofScalar (1 - w 0) - ofScalar 1),
        hnorm_sub1]
    exact ⟨h1, h2⟩
  have hG : ∀ j : Fin 2, HasGradNormBoundOn (trajectoryTube quadDomainLoss R) (R + 1)
      (quadDomainLoss j) := Fin.forall_fin_two.mpr ⟨
    hasGradNormBoundOn_iff.mpr ⟨by linarith, fun θ hθ ↦ by
      rw [hfn0, gradient_half_norm_sq_sub, sub_zero]; exact (htube θ hθ).1⟩,
    hasGradNormBoundOn_iff.mpr ⟨by linarith, fun θ hθ ↦ by
      rw [hfn1, gradient_half_norm_sq_sub]; exact (htube θ hθ).2⟩⟩
  have hGV : HasGradNormBoundOn (trajectoryTube quadDomainLoss R) (R + 1) quadValLoss := by
    rw [hasGradNormBoundOn_iff, hfnV]
    exact ⟨by linarith, fun θ hθ ↦ by
      rw [gradient_half_norm_sq_sub, sub_zero]; exact (htube θ hθ).1⟩
  have hconv : ConvexOn ℝ (simplexSet 2) (outerObj quadDomainLoss quadValLoss) := by
    refine ⟨convex_simplexSet 2, fun w hw w' hw' a b ha hb hab ↦ ?_⟩
    have hwm : a • w + b • w' ∈ simplexSet 2 := (convex_simplexSet 2) hw hw' ha hb hab
    rw [outerObj_quad hwm, outerObj_quad hw, outerObj_quad hw']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hl : 1 - (a * w 0 + b * w' 0) = a * (1 - w 0) + b * (1 - w' 0) := by nlinarith
    rw [hl]
    nlinarith [sq_nonneg (w 0 - w' 0), mul_nonneg ha hb]
  have hH : IsHessianApproximator quadDomainLoss 1 1 0 (isotropicHessianApprox (fun _ ↦ 1)) := by
    simpa using isHessianApproximator_isotropicHessianApprox hcurv zero_lt_one
  exact ⟨hcurv, hval, hG, hGV, hconv, hH⟩

/-! ### Erratum 2a: First-Moment Stochastic Mirror-Descent Regret Counterexample -/

private noncomputable def erratum2aBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 100, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure erratum2aBoolMeasure := by
  dsimp [erratum2aBoolMeasure]; infer_instance

private noncomputable def erratum2aGrad (k : ℕ) (ω : Fin 10 → Bool) : Fin 2 → ℝ :=
  if hk : k < 10 then (if ω ⟨k, hk⟩ then ![(-20 : ℝ), 20] else 0) else 0

private noncomputable def erratum2aWeights : ℕ → (Fin 10 → Bool) → Fin 2 → ℝ
  | 0, _ => uniformWeights 2
  | k + 1, ω => mirrorStep 1 (erratum2aWeights k ω) (erratum2aGrad k ω)

private lemma erratum2aGrad_norm_eq {k : ℕ} (hk : k < 10) (ω : Fin 10 → Bool) :
    ‖erratum2aGrad k ω‖ = if ω ⟨k, hk⟩ then (20 : ℝ) else 0 := by
  have heq : erratum2aGrad k ω = if ω ⟨k, hk⟩ then ![(-20 : ℝ), 20] else 0 := by
    simp [erratum2aGrad, hk]
  rw [heq]
  split_ifs
  · refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        fin_cases i <;> norm_num) ?_
    calc (20 : ℝ) = ‖(![(-20 : ℝ), 20] : Fin 2 → ℝ) 1‖ := by norm_num
      _ ≤ ‖(![(-20 : ℝ), 20] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 1
  · simp

private lemma erratum2aWeights_eq_uniform_of_false {k : ℕ} (hk : k < 10) {ω : Fin 10 → Bool}
    (hfalse : ∀ i : Fin 10, (i : ℕ) < k → ω i = false) :
    erratum2aWeights k ω = uniformWeights 2 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    have hr : r < 10 := by omega
    have hprev := ih hr (fun i hi ↦ hfalse i (Nat.lt_succ_of_lt hi))
    have hgrad : erratum2aGrad r ω = 0 := by
      simp [erratum2aGrad, hr, hfalse ⟨r, hr⟩ (Nat.lt_succ_self r)]
    rw [erratum2aWeights, hprev, hgrad]
    ext j
    simp only [mirrorStep_apply, uniformWeights_apply, Pi.zero_apply, mul_zero,
      Real.exp_zero, mul_one]
    norm_num

/-- **Erratum 2a** (`main.tex:1410-1413`): extending Lemma C.2 to stochastic
mirror descent using only the first-moment bound $\mathbb{E}[\|g_k\|_\infty] \le G_{\max}$ fails
even when the gradient sequence $(g_k)_{k < K}$ is mutually independent across rounds. -/
theorem erratum_stoc_first_moment_regret_false :
    ∃ (m K : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (α G_max : ℝ) (wSeq gSeq : ℕ → Ω → Fin m → ℝ) (wStar : Fin m → ℝ),
      0 < m ∧ 0 < K ∧ 0 < α ∧ 0 ≤ G_max ∧ wStar ∈ simplexSet m ∧
        (∀ ω, wSeq 0 ω = uniformWeights m) ∧
        (∀ k ω, wSeq (k + 1) ω = mirrorStep α (wSeq k ω) (gSeq k ω)) ∧
        ProbabilityTheory.iIndepFun (fun k : Fin K ↦ gSeq k) P ∧
        (∀ k < K, Integrable (fun ω ↦ ‖gSeq k ω‖) P ∧ ∫ ω, ‖gSeq k ω‖ ∂P ≤ G_max) ∧
        (∀ k < K, Integrable (fun ω ↦ ∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) P) ∧
        Real.log m / α + (K : ℝ) * α * G_max ^ 2 / 2 <
          ∑ k ∈ Finset.range K, ∫ ω, (∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) ∂P := by
  let P : Measure (Fin 10 → Bool) := Measure.pi (fun _ : Fin 10 ↦ erratum2aBoolMeasure)
  let wStar : Fin 2 → ℝ := pairWeight 1
  have hwStar : wStar ∈ simplexSet 2 := pairWeight_mem_simplexSet_iff.mpr (by norm_num)
  have hiid_coord : ProbabilityTheory.iIndepFun (fun (k : Fin 10) (ω : Fin 10 → Bool) ↦ ω k) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hiid_g : ProbabilityTheory.iIndepFun (fun k : Fin 10 ↦ erratum2aGrad k) P := by
    have hcomp : (fun k : Fin 10 ↦ erratum2aGrad k) =
        fun (k : Fin 10) (ω : Fin 10 → Bool) ↦ if ω k then ![(-20 : ℝ), 20] else 0 := by
      ext k ω j; simp [erratum2aGrad]
    rw [hcomp]
    exact hiid_coord.comp (fun (_ : Fin 10) (b : Bool) ↦ if b then ![(-20 : ℝ), 20] else 0)
      fun _ ↦ measurable_of_finite _
  have hg_int : ∀ k < 10,
      Integrable (fun ω ↦ ‖erratum2aGrad k ω‖) P ∧ ∫ ω, ‖erratum2aGrad k ω‖ ∂P ≤ (1 / 5 : ℝ) := by
    intro k hk
    have hmp := measurePreserving_eval (fun _ : Fin 10 ↦ erratum2aBoolMeasure) ⟨k, hk⟩
    let f : Bool → ℝ := fun b ↦ if b then (20 : ℝ) else 0
    have heq : (fun ω : Fin 10 → Bool ↦ ‖erratum2aGrad k ω‖) = f ∘ Function.eval ⟨k, hk⟩ :=
      funext (erratum2aGrad_norm_eq hk)
    rw [heq]
    refine ⟨show Integrable (f ∘ Function.eval ⟨k, hk⟩) P from
      hmp.integrable_comp_of_integrable Integrable.of_finite, ?_⟩
    have hint_eq : ∫ ω, (f ∘ Function.eval ⟨k, hk⟩) ω ∂P =
        ∫ b, f b ∂erratum2aBoolMeasure := by
      calc ∫ ω, f (Function.eval ⟨k, hk⟩ ω) ∂P
          = ∫ b, f b ∂(Measure.map (Function.eval ⟨k, hk⟩) P) :=
              (integral_map hmp.measurable.aemeasurable
                (measurable_of_finite _).aestronglyMeasurable).symm
        _ = ∫ b, f b ∂erratum2aBoolMeasure := by
              rw [show P = Measure.pi (fun _ : Fin 10 ↦ erratum2aBoolMeasure) from rfl, hmp.map_eq]
    rw [hint_eq]
    dsimp [erratum2aBoolMeasure, f]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    norm_num
  have hw_mem : ∀ k ω, erratum2aWeights k ω ∈ simplexSet 2 := fun k ω ↦ by
    induction k with
    | zero => exact uniformWeights_mem_simplexSet two_pos
    | succ r ih => exact mirrorStep_mem_simplexSet 1 ih _
  have hterm_nn : ∀ k < 10, ∀ ω,
      0 ≤ ∑ j : Fin 2, erratum2aGrad k ω j * (erratum2aWeights k ω j - wStar j) := by
    intro k hk ω
    have heq : erratum2aGrad k ω = if ω ⟨k, hk⟩ then ![(-20 : ℝ), 20] else 0 := by
      simp [erratum2aGrad, hk]
    rw [heq]
    split_ifs
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, wStar,
        pairWeight_zero, pairWeight_one]
      obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp (hw_mem k ω)
      have hw1 : 0 ≤ erratum2aWeights k ω 1 := hw_nn 1
      have hsum : erratum2aWeights k ω 0 + erratum2aWeights k ω 1 = 1 := by
        simpa [Fin.sum_univ_two] using hw_sum
      nlinarith
    · simp
  have hreg_int : ∀ k < 10, Integrable
      (fun ω ↦ ∑ j : Fin 2, erratum2aGrad k ω j * (erratum2aWeights k ω j - wStar j)) P :=
    fun _ _ ↦ Integrable.of_finite
  have hterm_ge : ∀ k < 10,
      (9 / 50 : ℝ) ≤
        ∫ ω, (∑ j : Fin 2, erratum2aGrad k ω j * (erratum2aWeights k ω j - wStar j)) ∂P := by
    intro k hk
    let A : Set (Fin 10 → Bool) := Set.univ.pi fun i : Fin 10 ↦
      if (i : ℕ) < k then {false} else if (i : ℕ) = k then {true} else Set.univ
    have hA_meas : MeasurableSet A :=
      MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
    have hon : ∀ ω ∈ A,
        (20 : ℝ) = ∑ j : Fin 2, erratum2aGrad k ω j * (erratum2aWeights k ω j - wStar j) := by
      intro ω hω
      have hmem : ∀ i : Fin 10, ω i ∈
          (if (i : ℕ) < k then ({false} : Set Bool)
           else if (i : ℕ) = k then {true} else Set.univ) := fun i ↦ hω i trivial
      have hfalse : ∀ i : Fin 10, (i : ℕ) < k → ω i = false := fun i hi ↦ by
        simpa [hi] using hmem i
      have htrue : ω ⟨k, hk⟩ = true := by simpa [lt_irrefl] using hmem ⟨k, hk⟩
      rw [erratum2aWeights_eq_uniform_of_false hk hfalse]
      simp only [erratum2aGrad, hk, ↓reduceDIte, htrue, ↓reduceIte, Fin.sum_univ_two, wStar]
      norm_num
    have hge_set := setIntegral_le_integral (hreg_int k hk) (Eventually.of_forall (hterm_nn k hk))
      (s := A)
    have hset_val : ∫ ω in A, (∑ j : Fin 2,
        erratum2aGrad k ω j * (erratum2aWeights k ω j - wStar j)) ∂P = 20 * P.real A := by
      rw [setIntegral_congr_fun hA_meas (fun ω hω ↦ (hon ω hω).symm), setIntegral_const,
        smul_eq_mul, mul_comm]
    have hP_A : P A = ∏ i : Fin 10, erratum2aBoolMeasure
        (if (i : ℕ) < k then ({false} : Set Bool)
         else if (i : ℕ) = k then {true} else Set.univ) :=
      Measure.pi_pi (fun _ : Fin 10 ↦ erratum2aBoolMeasure) _
    have hp_false : erratum2aBoolMeasure ({false} : Set Bool) = (99 / 100 : ℝ≥0∞) := by
      dsimp [erratum2aBoolMeasure]
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
        (MeasurableSet.singleton false) (by simp) (by simp),
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      norm_num [ENNReal.ofReal_div_of_pos]
    have hp_true : erratum2aBoolMeasure ({true} : Set Bool) = (1 / 100 : ℝ≥0∞) := by
      dsimp [erratum2aBoolMeasure]
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
        (MeasurableSet.singleton true) (by simp) (by simp),
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      norm_num [ENNReal.ofReal_div_of_pos]
    have hP_A_val : P.real A = (99 / 100 : ℝ) ^ k * (1 / 100) := by
      rw [Measure.real, hP_A, ENNReal.toReal_prod]
      have hterm_toReal : ∀ i : Fin 10,
          (erratum2aBoolMeasure (if (i : ℕ) < k then ({false} : Set Bool)
            else if (i : ℕ) = k then {true} else Set.univ)).toReal =
          if (i : ℕ) < k then (99 / 100 : ℝ) else if (i : ℕ) = k then (1 / 100) else 1 := by
        intro i
        split_ifs with h1 h2
        · rw [hp_false]; norm_num
        · rw [hp_true]; norm_num
        · rw [measure_univ]; norm_num
      simp_rw [hterm_toReal]
      have hsplit : ∀ i : Fin 10,
          (if (i : ℕ) < k then (99 / 100 : ℝ) else if (i : ℕ) = k then 1 / 100 else 1) =
          (if (i : ℕ) < k then (99 / 100 : ℝ) else 1) *
            (if i = ⟨k, hk⟩ then (1 / 100 : ℝ) else 1) := fun i ↦ by
        by_cases h1 : (i : ℕ) < k
        · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ absurd (congrArg Fin.val h) h1.ne
          simp [h1, hne]
        · by_cases h2 : (i : ℕ) = k
          · have heq : i = ⟨k, hk⟩ := Fin.ext h2
            simp [heq]
          · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ h2 (congrArg Fin.val h)
            simp [h1, h2, hne]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      have hprod1 :
          (∏ i : Fin 10, if (i : ℕ) < k then (99 / 100 : ℝ) else 1) = (99 / 100 : ℝ) ^ k := by
        rw [Fin.prod_univ_eq_prod_range (fun n ↦ if n < k then (99 / 100 : ℝ) else 1) 10,
          ← Finset.prod_filter]
        have hflt : Finset.filter (fun n ↦ n < k) (Finset.range 10) = Finset.range k := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hflt, Finset.prod_const, Finset.card_range]
      simp [hprod1]
    have hpow_ge : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ k := by
      have hdec : (99 / 100 : ℝ) ^ 9 ≤ (99 / 100 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k ≤ 9)
      have h9 : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ 9 := by norm_num
      linarith
    have h20 : (9 / 50 : ℝ) ≤ 20 * P.real A := by rw [hP_A_val]; nlinarith
    linarith
  have hsum_ge : (9 / 5 : ℝ) ≤ ∑ k ∈ Finset.range 10,
      ∫ ω, (∑ j : Fin 2, erratum2aGrad k ω j * (erratum2aWeights k ω j - wStar j)) ∂P := by
    have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range 10) ↦
      hterm_ge k (Finset.mem_range.mp hk)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h1.trans' (by norm_num)
  have hrhs_lt : Real.log (2 : ℕ) / 1 + (10 : ℕ) * (1 : ℝ) * (1 / 5 : ℝ) ^ 2 / 2 < 9 / 5 := by
    have hlog2 := Real.log_two_lt_d9
    norm_num at hlog2 ⊢
    linarith
  exact ⟨2, 10, Fin 10 → Bool, inferInstance, P, inferInstance, 1, 1 / 5,
    erratum2aWeights, erratum2aGrad, wStar, two_pos, by norm_num, zero_lt_one, by norm_num,
    hwStar, fun _ ↦ rfl, fun _ _ ↦ rfl, hiid_g, hg_int, hreg_int, lt_of_lt_of_le hrhs_lt hsum_ge⟩

/-! ### Erratum 2b: Eq. `(30-dec30-ii)` Coordinate-Max vs. Expectation Counterexample -/

private noncomputable def erratum30OraclePMF : PMF (Fin 100 × Bool) :=
  PMF.ofFintype (fun _ : Fin 100 × Bool ↦ (200 : ENNReal)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    norm_num [ENNReal.mul_inv_cancel])

private noncomputable def erratum30Measure : Measure (Fin 100 × Bool) :=
  erratum30OraclePMF.toMeasure

private instance : IsProbabilityMeasure erratum30Measure := by
  dsimp [erratum30Measure]; infer_instance

private noncomputable def erratum30GradEst (j : Fin 100) (θ : EuclideanSpace ℝ (Fin 1))
    (z : Fin 100 × Bool) : EuclideanSpace ℝ (Fin 1) :=
  ∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 / 2) θ +
    (if z.1 = j then (if z.2 then ofScalar 10 else ofScalar (-10)) else 0)

private lemma erratum30_grad_sq (θ : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 / 2) θ = θ := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 / 2) = fun x ↦ ‖x - 0‖ ^ 2 / 2 := by
    ext x; simp [EuclideanSpace.norm_sq_eq]
  rw [hfn, gradient_half_norm_sq_sub, sub_zero]

private lemma erratum30_grad_val (θ : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) θ = ofScalar 1 := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = ⇑(innerSL ℝ (ofScalar 1)) := by
    ext x; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (innerSL ℝ (ofScalar 1)) θ := heq ▸ (innerSL ℝ (ofScalar 1)).hasFDerivAt
  rw [← show toDual ℝ (EuclideanSpace ℝ (Fin 1)) (ofScalar 1) = innerSL ℝ (ofScalar 1) by ext; rfl]
    at hf
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

private lemma erratum30_stocInnerTraj_two (θ₀ : EuclideanSpace ℝ (Fin 1))
    (ζ : Fin 3 → Fin 100 × Bool) :
    |(stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) ζ 2) 0| = 1 / 10 := by
  have hstep : ∀ (θ : EuclideanSpace ℝ (Fin 1)) (z : Fin 100 × Bool),
      θ - (1 : ℝ) • ∑ j : Fin 100, (uniformWeights 100 j) • erratum30GradEst j θ z =
        -(if z.2 then ofScalar (1 / 10) else ofScalar (-1 / 10)) := by
    intro θ z
    ext i
    rw [Subsingleton.elim i 0]
    simp only [erratum30GradEst, erratum30_grad_sq, uniformWeights_apply, one_smul, PiLp.sub_apply,
      PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hwsum : (∑ _j : Fin 100, ((100 : ℕ) : ℝ)⁻¹) = 1 := by norm_num
    rw [hwsum, one_mul]
    have hite : (∑ j : Fin 100, ((100 : ℕ) : ℝ)⁻¹ *
        (if z.1 = j then (if z.2 then ofScalar 10 else ofScalar (-10)) else 0).ofLp 0) =
        ((100 : ℕ) : ℝ)⁻¹ * (if z.2 then ofScalar 10 else ofScalar (-10)).ofLp 0 := by
      have heq : ∀ j : Fin 100, ((100 : ℕ) : ℝ)⁻¹ *
          (if z.1 = j then (if z.2 then ofScalar 10 else ofScalar (-10)) else 0).ofLp 0 =
          if j = z.1 then ((100 : ℕ) : ℝ)⁻¹ *
            (if z.2 then ofScalar 10 else ofScalar (-10)).ofLp 0 else 0 := fun j ↦ by
        by_cases h : z.1 = j
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hite]
    cases z.2 <;> simp <;> norm_num
  have h1 : stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) ζ 1 =
      -(if (ζ ⟨0, by omega⟩).2 then ofScalar (1 / 10) else ofScalar (-1 / 10)) := by
    rw [stocInnerTraj_succ_of_lt (t := 0) _ _ _ _ _ (by omega : 0 < 3), stocInnerTraj_zero]
    rw [hstep]
  have h2 : stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) ζ 2 =
      -(if (ζ ⟨1, by omega⟩).2 then ofScalar (1 / 10) else ofScalar (-1 / 10)) := by
    rw [stocInnerTraj_succ_of_lt (t := 1) _ _ _ _ _ (by omega : 1 < 3), h1]
    rw [hstep]
  rw [h2]
  cases (ζ ⟨1, by omega⟩).2 <;> simp [PiLp.neg_apply, ofScalar_apply]; norm_num

/-- **Erratum 2b** (`\label{eq:30-dec30-ii}`, `main.tex:1404-1409`): Eq. `(30-dec30-ii)` fails
under unbiasedness and bounded variance alone because the coordinate maximum
precedes the expectation; for `m = 100`, an oracle spiking with probability `1/m` on one random
coordinate satisfies `E[‖∇̃ - ∇‖^2] = 1` yet `E[‖g̃‖_∞] ≥ 9.9 > √74 = G̃ G̃_V / μ̂`. -/
theorem erratum_eq_30_dec30_ii_false :
    ∃ (m T : ℕ) (Z : Type) (_ : MeasurableSpace Z) (ν : Measure Z) (_ : IsProbabilityMeasure ν)
      (μ L D μ_hat L_hat δ L_V G G_V σ η : ℝ)
      (ℓ : Fin m → EuclideanSpace ℝ (Fin 1) → ℝ) (valLoss : EuclideanSpace ℝ (Fin 1) → ℝ)
      (H_approx : (Fin m → ℝ) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (gradEst : Fin m → EuclideanSpace ℝ (Fin 1) → Z → EuclideanSpace ℝ (Fin 1))
      (valGradEst : EuclideanSpace ℝ (Fin 1) → Z → EuclideanSpace ℝ (Fin 1))
      (θ₀ : EuclideanSpace ℝ (Fin 1)),
      2 ≤ m ∧ 2 ≤ T ∧ 0 < σ ∧
        HasDomainCurvature μ L ℓ ∧ HasValLossSmoothness L_V valLoss ∧
        IsHessianApproximator ℓ μ_hat L_hat δ H_approx ∧
        ConvexOn ℝ (simplexSet m) (outerObj ℓ valLoss) ∧
        (∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j)) ∧
        IsUnbiasedBoundedVarOracle ν σ valLoss valGradEst ∧
        0 ≤ D ∧ (∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) ∧
        (∀ j, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G (ℓ j)) ∧
        HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G_V valLoss ∧
        Real.log 9 / (μ * (T : ℝ)) ≤ η ∧ η ≤ min (1 / L_hat) (μ / L ^ 2) ∧
        η ≤ μ * (stocTubeRadius ℓ μ L D σ θ₀) ^ 2 / (9 * σ ^ 2) ∧
        Integrable (fun s ↦ ‖stocHypergrad H_approx gradEst valGradEst η T θ₀
          (uniformWeights m) s‖) (roundMeasure ν T) ∧
        Real.sqrt (G ^ 2 + σ ^ 2) * Real.sqrt (G_V ^ 2 + σ ^ 2) / μ_hat <
          ∫ s, ‖stocHypergrad H_approx gradEst valGradEst η T θ₀
            (uniformWeights m) s‖ ∂(roundMeasure ν T) := by
  let ℓ : Fin 100 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (x 0) ^ 2 / 2
  let valLoss : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let H_approx : (Fin 100 → ℝ) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    isotropicHessianApprox (fun _ ↦ 1)
  let valGradEst : EuclideanSpace ℝ (Fin 1) → Fin 100 × Bool → EuclideanSpace ℝ (Fin 1) :=
    fun θ _ ↦ ∇ valLoss θ
  let θ₀ : EuclideanSpace ℝ (Fin 1) := ofScalar 1
  have hℓ_fn : ∀ j : Fin 100, ℓ j = fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x - 0‖ ^ 2 / 2 := by
    intro _; ext x; simp [ℓ, EuclideanSpace.norm_sq_eq]
  have hcurv : HasDomainCurvature 1 1 ℓ := by
    rw [hasDomainCurvature_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun j ↦ ?_⟩
    rw [hℓ_fn j]
    exact ⟨contDiff_half_norm_sq_sub 0, strongConvexOn_half_norm_sq_sub 0,
      hasLipschitzGrad_half_norm_sq_sub 0⟩
  have hval : HasValLossSmoothness 0 valLoss := by
    rw [hasValLossSmoothness_iff]
    have heq : valLoss = ⇑(innerSL ℝ (ofScalar 1)) := by
      ext x; simp [valLoss, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hgrad_eq : ∇ valLoss = fun _ ↦ ofScalar 1 := funext erratum30_grad_val
    refine ⟨le_rfl, (heq ▸ (innerSL ℝ (ofScalar 1)).contDiff).of_le le_top, ?_⟩
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ by simp [hgrad_eq]⟩
    rw [hgrad_eq]
    exact heq ▸ (innerSL ℝ (ofScalar 1)).hasFDerivAt
  have hhess : IsHessianApproximator ℓ 1 1 0 H_approx := by
    simpa [H_approx] using isHessianApproximator_isotropicHessianApprox hcurv zero_lt_one
  have htheta : ∀ w ∈ simplexSet 100, thetaStar ℓ w = 0 := fun w hw ↦ by
    refine thetaStar_eq_of_isMinOn_of_unique (isMinOn_univ_iff.mpr fun θ ↦ ?_) fun θ' hmin ↦ ?_
    · rw [trainLoss_apply]
      have hw_nn := (mem_simplexSet_iff.mp hw).1
      have hnn : 0 ≤ ∑ i : Fin 100, w i * ((θ 0) ^ 2 / 2) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (by positivity)
      simpa [ℓ] using hnn
    · have hle := isMinOn_iff.mp hmin 0 (mem_univ _)
      rw [trainLoss_apply, trainLoss_apply] at hle
      simp only [ℓ, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, mul_zero, Finset.sum_const_zero] at hle
      rw [← Finset.sum_mul, (mem_simplexSet_iff.mp hw).2, one_mul] at hle
      have hsq : (θ' 0) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      ext i; rw [Subsingleton.elim i 0]; exact sq_eq_zero_iff.mp hsq
  have hdomOpt : ∀ j : Fin 100, domainOpt ℓ j = 0 := fun j ↦ by
    refine domainOpt_eq_of_isMinOn_of_unique (isMinOn_univ_iff.mpr fun θ ↦ by
      rw [hℓ_fn j]
      simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div]
      positivity) fun θ' hmin ↦ ?_
    have hle := isMinOn_iff.mp hmin 0 (mem_univ _)
    simp only [ℓ, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div] at hle
    have hsq : (θ' 0) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    ext i; rw [Subsingleton.elim i 0]; exact sq_eq_zero_iff.mp hsq
  have hconv : ConvexOn ℝ (simplexSet 100) (outerObj ℓ valLoss) := by
    refine ⟨convex_simplexSet 100, fun w hw w' hw' a b ha hb hab ↦ ?_⟩
    have hwm := (convex_simplexSet 100) hw hw' ha hb hab
    simp [outerObj_apply, htheta w hw, htheta w' hw', htheta _ hwm, valLoss]
  have horacle : ∀ j : Fin 100, IsUnbiasedBoundedVarOracle erratum30Measure 1 (ℓ j)
      (erratum30GradEst j) := fun j ↦ by
    rw [isUnbiasedBoundedVarOracle_def]
    have hmeas : StronglyMeasurable (Function.uncurry (erratum30GradEst j)) := by
      have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × (Fin 100 × Bool) ↦ p.1) :=
        measurable_fst
      have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × (Fin 100 × Bool) ↦
          if p.2.1 = j then (if p.2.2 then ofScalar 10 else ofScalar (-10)) else (0 : _)) :=
        (measurable_of_finite (fun z : Fin 100 × Bool ↦
          if z.1 = j then (if z.2 then ofScalar 10 else ofScalar (-10)) else (0 : _))).comp
          measurable_snd
      have heq : Function.uncurry (erratum30GradEst j) = fun p ↦
          p.1 + if p.2.1 = j then (if p.2.2 then ofScalar 10 else ofScalar (-10)) else 0 := by
        ext ⟨θ, z⟩ i; simp [erratum30GradEst, erratum30_grad_sq]
      rw [heq]
      exact (h1.add h2).stronglyMeasurable
    have hmean : ∀ θ, ∫ z, erratum30GradEst j θ z ∂erratum30Measure = ∇ (ℓ j) θ := fun θ ↦ by
      dsimp only [erratum30Measure]
      rw [PMF.integral_eq_sum]
      have hsub : ∀ z : Fin 100 × Bool, erratum30GradEst j θ z =
          ∇ (ℓ j) θ + (if z.1 = j then (if z.2 then ofScalar 10 else ofScalar (-10)) else 0) :=
        fun _ ↦ rfl
      simp_rw [hsub, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      have hpmf_sum : ∑ z : Fin 100 × Bool, (erratum30OraclePMF z).toReal = 1 := by
        simp only [erratum30OraclePMF, PMF.ofFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
        norm_num
      have hnoise_sum : ∑ z : Fin 100 × Bool, (erratum30OraclePMF z).toReal •
          (if z.1 = j then (if z.2 then ofScalar 10 else ofScalar (-10)) else 0) = 0 := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ x : Fin 100, (∑ b : Bool, (erratum30OraclePMF (x, b)).toReal •
            (if x = j then (if b then ofScalar 10 else ofScalar (-10)) else 0)) = 0 := fun x ↦ by
          rw [Fintype.sum_bool]
          simp only [erratum30OraclePMF, PMF.ofFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat]
          ext i
          by_cases hxj : x = j
          · simp only [hxj, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              ofScalar_apply, PiLp.zero_apply, Bool.false_eq_true]
            norm_num
          · simp only [hxj, ↓reduceIte, smul_zero, add_zero, PiLp.zero_apply]
        simp_rw [hinner, Finset.sum_const_zero]
      rw [hpmf_sum, one_smul, hnoise_sum, add_zero]
    have hvar : ∀ θ, ∫ z, ‖erratum30GradEst j θ z - ∇ (ℓ j) θ‖ ^ 2 ∂erratum30Measure ≤ 1 ^ 2 := by
      intro θ
      dsimp only [erratum30Measure]
      rw [PMF.integral_eq_sum]
      have hdiff : ∀ z : Fin 100 × Bool, ‖erratum30GradEst j θ z - ∇ (ℓ j) θ‖ ^ 2 =
          if z.1 = j then (100 : ℝ) else 0 := fun z ↦ by
        have h1 : erratum30GradEst j θ z - ∇ (ℓ j) θ =
            if z.1 = j then (if z.2 then ofScalar 10 else ofScalar (-10)) else 0 := by
          simp [erratum30GradEst, ℓ]
        rw [h1]
        by_cases h : z.1 = j
        · simp only [h, ↓reduceIte]; cases z.2 <;> simp [EuclideanSpace.norm_sq_eq] <;> norm_num
        · simp [h]
      simp_rw [hdiff, smul_eq_mul, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, erratum30OraclePMF, PMF.ofFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      have heq_ite : ∀ x : Fin 100,
          ((200 : ℝ)⁻¹ * (if x = j then (100 : ℝ) else 0) +
            (200 : ℝ)⁻¹ * (if x = j then (100 : ℝ) else 0)) =
          if x = j then (1 : ℝ) else 0 := fun x ↦ by split_ifs <;> norm_num
      simp_rw [heq_ite, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [ite_true]
      norm_num
    exact ⟨zero_le_one, hmeas, fun _ ↦ Integrable.of_finite, hmean,
      fun _ ↦ Integrable.of_finite, hvar⟩
  have hval_oracle : IsUnbiasedBoundedVarOracle erratum30Measure 1 valLoss valGradEst := by
    rw [isUnbiasedBoundedVarOracle_def]
    have hgrad_c : ∇ valLoss = fun _ ↦ ofScalar 1 := funext erratum30_grad_val
    refine ⟨zero_le_one, ?_, fun _ ↦ integrable_const _, fun θ ↦ ?_, ?_, fun θ ↦ ?_⟩
    · have heq : Function.uncurry valGradEst = fun _ ↦ ofScalar 1 := by
        ext ⟨θ, z⟩ i; simp [valGradEst, hgrad_c]
      rw [heq]; exact stronglyMeasurable_const
    · simp [valGradEst, integral_const, probReal_univ]
    · intro θ; simp [valGradEst]
    · simp [valGradEst]
  have hdist : ∀ i j : Fin 100, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ 0 := fun i j ↦ by
    simp [hdomOpt i, hdomOpt j]
  have hRbar : stocTubeRadius ℓ 1 1 0 1 θ₀ = 6 := by
    rw [stocTubeRadius_def,
      htheta (uniformWeights 100) (uniformWeights_mem_simplexSet (by norm_num))]
    have hnorm1 : ‖θ₀ - 0‖ = 1 := by simp [θ₀, EuclideanSpace.norm_eq]
    rw [hnorm1]; norm_num
  have hG : ∀ j : Fin 100, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ 1 1 0 1 θ₀)) 6
      (ℓ j) := fun j ↦ by
    rw [hasGradNormBoundOn_iff, hRbar]
    refine ⟨by norm_num, fun θ hθ ↦ ?_⟩
    obtain ⟨w, hw, hle⟩ := mem_trajectoryTube_iff.mp hθ
    rw [htheta w hw, sub_zero] at hle
    rw [hℓ_fn j, gradient_half_norm_sq_sub, sub_zero]
    exact hle
  have hGV : HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ 1 1 0 1 θ₀)) 1 valLoss := by
    rw [hasGradNormBoundOn_iff]
    refine ⟨zero_le_one, fun θ _ ↦ ?_⟩
    rw [erratum30_grad_val]
    simp [EuclideanSpace.norm_eq]
  have hη_low : Real.log 9 / (1 * (3 : ℕ)) ≤ 1 := by
    have hexp : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow3 : (2.71 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
    have hpow : (9 : ℝ) < Real.exp 3 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]; linarith [show (9 : ℝ) < (2.71 : ℝ) ^ 3 by norm_num]
    have hlog9 : Real.log 9 < 3 := by simpa using Real.log_lt_log (by norm_num) hpow
    rw [one_mul, div_le_one (by norm_num)]
    exact hlog9.le
  have hnorm_ge : ∀ s : (Fin 3 → Fin 100 × Bool) × (Fin 100 × Bool),
      (99 / 10 : ℝ) ≤
        ‖stocHypergrad H_approx erratum30GradEst valGradEst 1 3 θ₀ (uniformWeights 100) s‖ := by
    intro s
    let j : Fin 100 := (s.1 ⟨2, by omega⟩).1
    have hj_abs : (99 / 10 : ℝ) ≤ |stocHypergrad H_approx erratum30GradEst valGradEst 1 3 θ₀
        (uniformWeights 100) s j| := by
      rw [stocHypergrad_apply, stocSensitivity_eq_sum _ _ _ _ _ _ le_rfl]
      have hP0 : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) -
          (1 : ℝ) • H_approx (uniformWeights 100) = 0 := by
        ext x i; simp [H_approx]
      rw [hP0, Fin.sum_univ_three]
      have hsum_eq :
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ^ (3 - 1 - 0) = 0 := by
        norm_num
      have hsum_eq1 :
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ^ (3 - 1 - 1) = 0 := by
        norm_num
      have hsum_eq2 :
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ^ (3 - 1 - 2) = 1 := by
        simp
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hsum_eq, hsum_eq1, hsum_eq2,
        zero_apply, one_apply_eq_self, zero_add]
      have hval_g : valGradEst (stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) s.1 3)
          s.2 = ofScalar 1 := erratum30_grad_val _
      rw [hval_g]
      have hinner : ⟪ofScalar 1, erratum30GradEst j
          (stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) s.1 2)
          (s.1 ⟨2, by omega⟩)⟫_ℝ =
          (stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) s.1 2) 0 +
            if (s.1 ⟨2, by omega⟩).2 then 10 else -10 := by
        simp only [erratum30GradEst, erratum30_grad_sq, j, ↓reduceIte,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, Fin.isValue]
        split_ifs <;> simp
      rw [hinner, abs_mul, abs_neg, abs_one, one_mul]
      have hθ2 := erratum30_stocInnerTraj_two θ₀ s.1
      split_ifs
      · have h1 := abs_sub_abs_le_abs_sub 10
          (-(stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) s.1 2 0))
        rw [abs_neg, hθ2, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h1
        have h2 : |10 - -(stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) s.1 2 0)| =
            |(stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) s.1 2 0) + 10| := by
          congr 1; ring
        linarith
      · have h1 := abs_sub_abs_le_abs_sub 10
          (stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) s.1 2 0)
        rw [hθ2, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h1
        have h2 : |stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) s.1 2 0 + (-10)| =
            |10 - stocInnerTraj erratum30GradEst 1 3 θ₀ (uniformWeights 100) s.1 2 0| := by
          rw [← abs_neg]; congr 1; ring
        linarith
    exact hj_abs.trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm _ j)
  have hint_hg : Integrable (fun s ↦ ‖stocHypergrad H_approx erratum30GradEst valGradEst 1 3 θ₀
      (uniformWeights 100) s‖) (roundMeasure erratum30Measure 3) := Integrable.of_finite
  have hint_ge : (99 / 10 : ℝ) ≤ ∫ s, ‖stocHypergrad H_approx erratum30GradEst valGradEst 1 3 θ₀
      (uniformWeights 100) s‖ ∂(roundMeasure erratum30Measure 3) := by
    have hmono := integral_mono (integrable_const (99 / 10 : ℝ)) hint_hg hnorm_ge
    simpa [integral_const, probReal_univ] using hmono
  have hsqrt_lt : Real.sqrt ((6 : ℝ) ^ 2 + 1 ^ 2) * Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) / 1 <
      99 / 10 := by
    rw [div_one, ← Real.sqrt_mul (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨100, 3, Fin 100 × Bool, inferInstance, erratum30Measure, inferInstance,
    1, 1, 0, 1, 1, 0, 0, 6, 1, 1, 1, ℓ, valLoss, H_approx, erratum30GradEst, valGradEst, θ₀,
    by norm_num, by norm_num, zero_lt_one, hcurv, hval, hhess, hconv, horacle, hval_oracle,
    le_rfl, hdist, hG, hGV, hη_low, by norm_num, by rw [hRbar]; norm_num, hint_hg,
    lt_of_lt_of_le hsqrt_lt hint_ge⟩

/-! ### Erratum 3: Missing Logarithmic Factor in Stochastic Threshold -/

/-- **Erratum 3** (`main.tex:1360`, `main.tex:1582`): omitting the logarithmic factor
$\log(\sigma^2 / (\mu^2 \overline{R}^2))$ from the stochastic inner-horizon lower bound
`T ≥ max(2, ⌈C * σ^2 / (μ^2 * R_bar^2)⌉)` violates the variance step-size condition
`4 * log T / (μ * T) ≤ μ * R_bar^2 / (9 * σ^2)` for large noise $\sigma$. -/
theorem erratum_stoc_threshold_missing_log (C : ℝ) (hC : 0 < C) :
    ∃ σ : ℝ, 0 < σ ∧
      let μ : ℝ := 1
      let R_bar : ℝ := 1
      let T : ℕ := max 2 (Nat.ceil (C * σ ^ 2 / (μ ^ 2 * R_bar ^ 2)))
      let η : ℝ := 4 * Real.log T / (μ * (T : ℝ))
      μ * R_bar ^ 2 / (9 * σ ^ 2) < η := by
  let M : ℝ := max 2 (Real.exp (C / 18 + 1))
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_exp : Real.exp (C / 18 + 1) ≤ M := le_max_right _ _
  let σ : ℝ := Real.sqrt (M / C)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos (by linarith) hC)
  have hCσ2 : C * σ ^ 2 = M := by
    dsimp only [σ]
    rw [Real.sq_sqrt (div_nonneg (by linarith) hC.le), mul_div_cancel₀ _ hC.ne']
  refine ⟨σ, hσ_pos, ?_⟩
  intro μ R_bar T η
  have harg_eq : C * σ ^ 2 / (μ ^ 2 * R_bar ^ 2) = M := by
    dsimp only [μ, R_bar]; rw [one_pow, mul_one, div_one, hCσ2]
  have hT_eq : T = Nat.ceil M := by
    dsimp only [T]
    rw [harg_eq]
    have h2ceil : 2 ≤ Nat.ceil M :=
      Nat.cast_le.mp ((by exact_mod_cast hM_ge2 : ((2 : ℕ) : ℝ) ≤ M).trans (Nat.le_ceil M))
    exact max_eq_right h2ceil
  have hMT : M ≤ (T : ℝ) := by rw [hT_eq]; exact Nat.le_ceil M
  have hTM : (T : ℝ) < 2 * M := by
    rw [hT_eq]
    exact (Nat.ceil_lt_add_one (by linarith)).trans_le (by linarith)
  have hT_pos : (0 : ℝ) < T := by linarith
  have hlog_ge : C / 18 + 1 ≤ Real.log T := by
    calc C / 18 + 1 = Real.log (Real.exp (C / 18 + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos _) hM_exp
      _ ≤ Real.log T := Real.log_le_log (by linarith) hMT
  have hnum : (2 / 9 : ℝ) * C < 4 * Real.log T := by linarith
  have hmul : (T : ℝ) / (9 * σ ^ 2) < 4 * Real.log T := by
    have h1 : (T : ℝ) / (9 * σ ^ 2) < (2 * M) / (9 * σ ^ 2) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    have h2 : (2 * M) / (9 * σ ^ 2) = (2 / 9) * C := by
      rw [← hCσ2]; have := hσ_pos.ne'; field_simp
    linarith
  dsimp only [μ, R_bar, η]
  rw [one_pow, one_mul, one_mul, div_lt_div_iff₀ (by positivity) hT_pos]
  linarith [(div_lt_iff₀ (by positivity : 0 < 9 * σ ^ 2)).mp hmul]

end Papers.arxiv_2602_19510
