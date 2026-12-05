module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded
   Scheduler", arXiv:2606.01827 (main.tex), https://arxiv.org/abs/2606.01827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_01827.DeterministicConvergence
public import Papers.arxiv_2606_01827.StochasticConvex
public import Papers.arxiv_2606_01827.StochasticStronglyConvex

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# Canonical Mini-Batch Space, Boundary Counterexamples, and Non-Vacuity Witnesses

Constructs the canonical infinite-product probability space (`MeasureTheory.Measure.infinitePi`) for
i.i.d. uniform without-replacement size-$\tau$ mini-batch sampling, formalizes compiling
counterexamples on `EuclideanSpace ℝ (Fin d)` for the smoothness and boundary-radius discrepancies
documented in `README.md#formalization-notes`, and provides `EuclideanSpace ℝ (Fin 2)` joint
non-vacuity witnesses.

## Main declarations

- Canonical i.i.d. uniform mini-batch probability space:
  `Papers.arxiv_2606_01827.iidUniformBatchMeasure`,
  `Papers.arxiv_2606_01827.iidUniformBatchSeq`,
  `Papers.arxiv_2606_01827.isProbabilityMeasure_iidUniformBatchMeasure`,
  `Papers.arxiv_2606_01827.measurable_iidUniformBatchSeq`,
  `Papers.arxiv_2606_01827.iIndepFun_iidUniformBatchSeq`,
  `Papers.arxiv_2606_01827.map_iidUniformBatchSeq_eq_uniform`.
- Source-errata counterexamples and $\mathbb{R}^2$ non-vacuity witnesses:
  `Papers.arxiv_2606_01827.counterexample_smooth_descent_not_lipschitzGrad`,
  `Papers.arxiv_2606_01827.counterexample_det_convex_boundary_rho`,
  `Papers.arxiv_2606_01827.counterexample_cor_constant_boundary_rho`,
  `Papers.arxiv_2606_01827.counterexample_stoch_boundary_rho`,
  `Papers.arxiv_2606_01827.nonvacuous_det_usam_R2`,
  `Papers.arxiv_2606_01827.nonvacuous_stoch_usam_R2`,
  `Papers.arxiv_2606_01827.nonvacuous_stoch_usam_interpolated_R2`.

## Source correspondence

Accompanies Appendix B.1 (`\eqref{eq:smooth}`, `\eqref{eq:smooth-more}`), Section 3.1, and
Section 3.2
(`\label{thm:stoch-st-convex}`, Corollary 3.6)
of `main.tex` (`arXiv:2606.01827`).

## Formalization Notes

Provides compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` for (1) the non-convex failure of
`\eqref{eq:smooth-more} -> \eqref{eq:smooth}` in Appendix B.1 Definition B.2 and (2) the boundary
endpoint $\rho = 1 / L$ ($\rho = 1 / L_{\max}$) in `\label{thm:det-convex}`, and
`\label{thm:stoch-convex}`
(`README.md#formalization-notes`).
-/

public section

open Filter Finset MeasureTheory PaperLib.Optimization.FirstOrder ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_01827

section CanonicalBatchSpace

/-- Canonical infinite-product measure on `ℕ → Finset (Fin n)` with independent coordinates
distributed uniformly over `(Finset.univ : Finset (Fin n)).powersetCard τ`. -/
noncomputable def iidUniformBatchMeasure (n τ : ℕ) : Measure (ℕ → Finset (Fin n)) :=
  Measure.infinitePi fun _ : ℕ ↦
    Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ)

/-- Definitional formula for `Papers.arxiv_2606_01827.iidUniformBatchMeasure`. -/
theorem iidUniformBatchMeasure_def (n τ : ℕ) :
    iidUniformBatchMeasure n τ =
      Measure.infinitePi fun _ : ℕ ↦
        Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ) := by rfl

/-- Canonical coordinate projection sequence `ω ↦ ω t` on `ℕ → Finset (Fin n)`. -/
def iidUniformBatchSeq (n : ℕ) (t : ℕ) (ω : ℕ → Finset (Fin n)) : Finset (Fin n) := ω t

/-- Definitional formula for `Papers.arxiv_2606_01827.iidUniformBatchSeq`. -/
theorem iidUniformBatchSeq_def (n t : ℕ) :
    iidUniformBatchSeq n t = fun ω : ℕ → Finset (Fin n) ↦ ω t := by rfl

/-- Coordinate evaluation formula for `iidUniformBatchSeq`. -/
@[simp, grind =]
theorem iidUniformBatchSeq_apply (n t : ℕ) (ω : ℕ → Finset (Fin n)) :
    iidUniformBatchSeq n t ω = ω t := by rfl

private lemma isProbabilityMeasure_uniformOfFinset_powersetCard {n τ : ℕ} (hτn : τ ≤ n) :
    IsProbabilityMeasure
      (Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ)) := by
  set Bset := (Finset.univ : Finset (Fin n)).powersetCard τ
  have hpos : 0 < #Bset := by simp [Bset, Nat.choose_pos hτn]
  refine ⟨?_⟩; rw [Measure.uniformOfFinset_apply]
  convert ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top #Bset); simp

/-- When `τ ≤ n`, `iidUniformBatchMeasure n τ` is a probability measure on `ℕ → Finset (Fin n)`. -/
theorem isProbabilityMeasure_iidUniformBatchMeasure {n τ : ℕ} (hτn : τ ≤ n) :
    IsProbabilityMeasure (iidUniformBatchMeasure n τ) := by
  let _ := isProbabilityMeasure_uniformOfFinset_powersetCard hτn
  rw [iidUniformBatchMeasure_def]; infer_instance

/-- Each coordinate mini-batch map `iidUniformBatchSeq n t` is measurable. -/
theorem measurable_iidUniformBatchSeq (n t : ℕ) : Measurable (iidUniformBatchSeq n t) :=
  measurable_pi_apply t

/-- Under `iidUniformBatchMeasure n τ` (`τ ≤ n`), `iidUniformBatchSeq n` is mutually independent. -/
theorem iIndepFun_iidUniformBatchSeq {n τ : ℕ} (hτn : τ ≤ n) :
    iIndepFun (iidUniformBatchSeq n) (iidUniformBatchMeasure n τ) := by
  let _ := isProbabilityMeasure_uniformOfFinset_powersetCard hτn
  rw [iidUniformBatchMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (B : Finset (Fin n)) ↦ B) (fun _ ↦ measurable_id)

/-- Under `iidUniformBatchMeasure n τ` (`τ ≤ n`), every coordinate `iidUniformBatchSeq n t` has the
uniform law on `(Finset.univ : Finset (Fin n)).powersetCard τ`. -/
theorem map_iidUniformBatchSeq_eq_uniform {n τ : ℕ} (hτn : τ ≤ n) (t : ℕ) :
    (iidUniformBatchMeasure n τ).map (iidUniformBatchSeq n t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ) := by
  let _ := isProbabilityMeasure_uniformOfFinset_powersetCard hτn
  rw [iidUniformBatchMeasure_def, iidUniformBatchSeq_def]; exact Measure.infinitePi_map_eval _ t

end CanonicalBatchSpace

section QuadraticNormMin

variable {E : Type*} [NormedAddCommGroup E]

private lemma isMinOn_quad_shift {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (z : E) :
    IsMinOn (fun y : E ↦ c / 2 * ‖y - z‖ ^ 2 + b) univ z := fun y _ ↦ by
  change c / 2 * ‖z - z‖ ^ 2 + b ≤ c / 2 * ‖y - z‖ ^ 2 + b
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add, le_add_iff_nonneg_left]
  exact mul_nonneg (div_nonneg hc zero_le_two) (sq_nonneg _)

end QuadraticNormMin

section QuadraticInnerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma strongConvexOn_quad_shift (c b : ℝ) (z : E) :
    StrongConvexOn univ c (fun y : E ↦ c / 2 * ‖y - z‖ ^ 2 + b) := by
  rw [strongConvexOn_iff_sub_half_norm_sq_convexOn]
  have heq : (fun y : E ↦ (c / 2 * ‖y - z‖ ^ 2 + b) - c / 2 * ‖y‖ ^ 2) =
      fun y : E ↦ -c * ⟪y, z⟫_ℝ + (c / 2 * ‖z‖ ^ 2 + b) := by ext y; rw [norm_sub_sq_real]; ring
  rw [heq]; refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩; dsimp only
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; simp only [smul_eq_mul]
  exact (show -c * (u * ⟪x, z⟫_ℝ + v * ⟪y, z⟫_ℝ) + (c / 2 * ‖z‖ ^ 2 + b) =
      u * (-c * ⟪x, z⟫_ℝ + (c / 2 * ‖z‖ ^ 2 + b)) +
        v * (-c * ⟪y, z⟫_ℝ + (c / 2 * ‖z‖ ^ 2 + b)) by
    conv_lhs => rw [← one_mul (c / 2 * ‖z‖ ^ 2 + b), ← huv]
    ring).le

private lemma twoComp_finiteSum_eq {e : E} (he : ‖e‖ = 1) (x : E) :
    finiteSumObj ![fun y : E ↦ (1 / 4 : ℝ) * ‖y - (2 : ℝ) • e‖ ^ 2,
      fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2] x =
      (3 / 4 : ℝ) / 2 * ‖x - (2 / 3 : ℝ) • e‖ ^ 2 + 1 / 3 := by
  rw [finiteSumObj_def, miniBatchObj_def, ProbabilityTheory.miniBatchAvg_def]
  simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), he]; ring

private lemma twoCompShifted_props {e : E} (he : ‖e‖ = 1) :
    let f_comp : Fin 2 → E → ℝ :=
      ![fun y ↦ (1 / 4 : ℝ) * ‖y - (2 : ℝ) • e‖ ^ 2, fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2]
    let xStar : E := (2 / 3 : ℝ) • e
    StrongConvexOn univ (3 / 4) (finiteSumObj f_comp) ∧
      IsMinOn (finiteSumObj f_comp) univ xStar ∧
      usamVarianceMeasure 2 1 f_comp (fun _ ↦ 0) xStar = 1 / 3 := by
  intro f_comp xStar
  have hsum : finiteSumObj f_comp = fun x ↦ (3 / 4 : ℝ) / 2 * ‖x - xStar‖ ^ 2 + 1 / 3 :=
    funext (twoComp_finiteSum_eq he)
  refine ⟨by rw [hsum]; exact strongConvexOn_quad_shift (3 / 4) (1 / 3) xStar,
    by rw [hsum]; exact isMinOn_quad_shift (by norm_num) (1 / 3) xStar, ?_⟩
  rw [usamVarianceMeasure_eq_sub le_rfl (by omega : 1 ≤ 2), hsum]; simp

end QuadraticInnerHelpers

section QuadraticGradHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_quad_shift (c b : ℝ) (z x : E) :
    HasGradientAt (fun y : E ↦ c / 2 * ‖y - z‖ ^ 2 + b) (c • (x - z)) x := by
  have h0 := (hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (TauCeti.hasGradientAt_norm_sq_sub z x)).const_mul (c / 2)
  have h1 : (c / 2) • innerSL ℝ ((2 : ℝ) • (x - z)) = innerSL ℝ (c • (x - z)) := by
    ext u; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
  rw [h1] at h0; exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr (h0.add_const b)

private lemma gradient_quad_shift (c b : ℝ) (z x : E) :
    ∇ (fun y : E ↦ c / 2 * ‖y - z‖ ^ 2 + b) x = c • (x - z) :=
  (hasGradientAt_quad_shift c b z x).gradient

private lemma hasLipschitzGrad_quad_shift {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (z : E) :
    TauCeti.HasLipschitzGrad c (fun y : E ↦ c / 2 * ‖y - z‖ ^ 2 + b)
      (∇ (fun y : E ↦ c / 2 * ‖y - z‖ ^ 2 + b)) := by
  refine (hasLipschitzGrad_grad_iff hc
    (fun x ↦ (hasGradientAt_quad_shift c b z x).differentiableAt)).mpr fun x y ↦ ?_
  rw [gradient_quad_shift, gradient_quad_shift, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, Real.norm_of_nonneg hc]

private lemma twoCompQuad_reg (z₀ z₁ : E) :
    let f_comp : Fin 2 → E → ℝ :=
      ![fun x ↦ (1 / 4 : ℝ) * ‖x - z₀‖ ^ 2, fun x ↦ (1 / 2 : ℝ) * ‖x - z₁‖ ^ 2]
    let L_comp : Fin 2 → ℝ := ![1 / 2, 1]
    (∀ i, ConvexOn ℝ univ (f_comp i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i))) ∧
      (∀ i, L_comp i ≤ 1) ∧
      (∀ S' ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
        ∀ y, (0 : ℝ) ≤ miniBatchObj f_comp S' y) := by
  intro f_comp L_comp
  have hf0 : f_comp 0 = fun y ↦ (1 / 2 : ℝ) / 2 * ‖y - z₀‖ ^ 2 + 0 := by
    ext y; simp only [f_comp, Matrix.cons_val_zero]; ring
  have hf1 : f_comp 1 = fun y ↦ (1 : ℝ) / 2 * ‖y - z₁‖ ^ 2 + 0 := by ext y; simp [f_comp]
  refine ⟨?_, ?_, ?_, fun S' _ y ↦ ?_⟩
  · rw [Fin.forall_fin_two, hf0, hf1]
    exact ⟨strongConvexOn_zero.mp ((strongConvexOn_quad_shift (1 / 2) 0 z₀).mono (by norm_num)),
      strongConvexOn_zero.mp ((strongConvexOn_quad_shift 1 0 z₁).mono zero_le_one)⟩
  · rw [Fin.forall_fin_two, hf0, hf1]; dsimp only [L_comp, Matrix.cons_val_zero]
    exact ⟨hasLipschitzGrad_quad_shift (by norm_num) 0 z₀,
      hasLipschitzGrad_quad_shift zero_le_one 0 z₁⟩
  · rw [Fin.forall_fin_two]; dsimp only [L_comp, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · have hnn : ∀ i, 0 ≤ f_comp i y :=
      Fin.forall_fin_two.mpr ⟨by dsimp [f_comp]; positivity, by dsimp [f_comp]; positivity⟩
    rw [miniBatchObj_def, ProbabilityTheory.miniBatchAvg_def, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hnn i)

end QuadraticGradHelpers

section SmoothnessCounterexample

private lemma hasDerivAt_one_sub_cos_sq (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (1 - Real.cos v) ^ 2) (2 * (1 - Real.cos u) * Real.sin u) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ 1 - Real.cos v) (Real.sin u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u) using 1; ring
  exact ((h1.mul h1).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ sq (1 - Real.cos v))).congr_deriv (by ring)

private lemma one_sub_cos_sq_descent (t s : ℝ) :
    (1 - Real.cos t) ^ 2 ≤
      (1 - Real.cos s) ^ 2 + (2 * (1 - Real.cos s) * Real.sin s) * (t - s) +
        (9 / 4 : ℝ) / 2 * (t - s) ^ 2 := by
  let h : ℝ → ℝ := fun u ↦ (9 / 8 : ℝ) * u ^ 2 - (1 - Real.cos u) ^ 2
  let h' : ℝ → ℝ := fun u ↦ (9 / 4 : ℝ) * u - 2 * Real.sin u + 2 * (Real.cos u * Real.sin u)
  let h'' : ℝ → ℝ := fun u ↦
    (9 / 4 : ℝ) - 2 * Real.cos u + 2 * (-Real.sin u * Real.sin u + Real.cos u * Real.cos u)
  have hh' : ∀ u, HasDerivAt h (h' u) u := fun u ↦ by
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u :=
      (((hasDerivAt_id u).mul (hasDerivAt_id u)).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ sq v)).congr_deriv (by dsimp only [id]; ring)
    have hq := (hsq.const_mul (9 / 8 : ℝ)).congr_deriv (by ring : (9 / 8 : ℝ) * (2 * u) = 9 / 4 * u)
    exact ((hq.sub (hasDerivAt_one_sub_cos_sq u)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [h']; ring)
  have hh'' : ∀ u, HasDerivAt h' (h'' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ (9 / 4 : ℝ) * v) (9 / 4 : ℝ) u :=
      ((hasDerivAt_id u).const_mul (9 / 4 : ℝ)).congr_deriv (by ring)
    have h2 := (Real.hasDerivAt_sin u).const_mul 2
    have h3 := ((Real.hasDerivAt_cos u).mul (Real.hasDerivAt_sin u)).const_mul 2
    exact (((h1.sub h2).add h3).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hh''_nn : ∀ u ∈ (univ : Set ℝ), 0 ≤ h'' u := fun u _ ↦ by
    dsimp only [h'']; nlinarith [sq_nonneg (2 * Real.cos u - 1 / 2), Real.sin_sq_add_cos_sq u]
  have hconv : ConvexOn ℝ univ h := strongConvexOn_zero.mp
    (strongConvexOn_of_deriv2_ge convex_univ (fun u _ ↦ hh' u) (fun u _ ↦ hh'' u) hh''_nn)
  have hfderiv : HasFDerivAt h (innerSL ℝ (h' s)) s :=
    (hh' s).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have htan := hconv.add_inner_le_of_hasFDerivAt hfderiv t
  rw [show ⟪h' s, t - s⟫_ℝ = h' s * (t - s) by simp [mul_comm]] at htan; dsimp only [h, h'] at htan
  linarith [(by ring : (9 / 8 : ℝ) * t ^ 2 - (9 / 8 : ℝ) * s ^ 2 -
    ((9 / 4 : ℝ) * s - 2 * Real.sin s + 2 * (Real.cos s * Real.sin s)) * (t - s) =
    (2 * (1 - Real.cos s) * Real.sin s) * (t - s) + (9 / 4 : ℝ) / 2 * (t - s) ^ 2)]

private lemma fin1_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

private lemma fin1_norm_sq_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin1_inner_eq, sq]

private lemma fin1_norm_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [← Real.sqrt_sq (norm_nonneg u), fin1_norm_sq_eq, Real.sqrt_sq_eq_abs]

/-- Smooth non-convex objective `f(x) = (1 - cos(x₀))²` on `EuclideanSpace ℝ (Fin 1)` satisfying
standing regularity assumptions (`Differentiable ℝ f`, `BddBelow`, global minimizer at `0`) and the
global one-sided quadratic upper bound with `L = 9 / 4`, while failing `9 / 4`-Lipschitz gradient
continuity (`¬ TauCeti.HasLipschitzGrad (9 / 4) f (∇ f)`). -/
theorem counterexample_smooth_descent_not_lipschitzGrad :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 - Real.cos (x 0)) ^ 2
    (0 : ℝ) < 9 / 4 ∧ Differentiable ℝ f ∧ BddBelow (Set.range f) ∧ IsMinOn f Set.univ 0 ∧
      (∀ x y : EuclideanSpace ℝ (Fin 1),
        f x ≤ f y + ⟪∇ f y, x - y⟫_ℝ + (9 / 4 : ℝ) / 2 * ‖x - y‖ ^ 2) ∧
      ¬ TauCeti.HasLipschitzGrad (9 / 4 : ℝ) f (∇ f) ∧
      ∃ x y : EuclideanSpace ℝ (Fin 1), (9 / 4 : ℝ) * ‖x - y‖ < ‖∇ f x - ∇ f y‖ := by
  intro f
  let g' : ℝ → ℝ := fun t ↦ 2 * (1 - Real.cos t) * Real.sin t
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) 1)
  have hp0 : ∀ y, p0 y = y 0 := fun y ↦ by simp [p0, innerSL_apply_apply, fin1_inner_eq]
  have hgrad : ∀ x, HasGradientAt f (EuclideanSpace.single 0 (g' (x 0))) x := fun x ↦ by
    have hcomp := (hasDerivAt_one_sub_cos_sq (p0 x)).hasFDerivAt.comp x p0.hasFDerivAt
    rw [show ((fun v : ℝ ↦ (1 - Real.cos v) ^ 2) ∘ p0) = f by ext y; simp [f, hp0]] at hcomp
    refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (hcomp.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_))
    simp [g', hp0, innerSL_apply_apply, fin1_inner_eq, mul_comm]
  have hf_diff : Differentiable ℝ f := fun x ↦ (hgrad x).differentiableAt
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact sq_nonneg _⟩
  have hmin : IsMinOn f Set.univ 0 := fun x _ ↦ by change f 0 ≤ f x; simp [f, sq_nonneg]
  have hdesc : ∀ x y, f x ≤ f y + ⟪∇ f y, x - y⟫_ℝ + (9 / 4 : ℝ) / 2 * ‖x - y‖ ^ 2 := fun x y ↦ by
    rw [(hgrad y).gradient, fin1_inner_eq, fin1_norm_sq_eq,
      show (EuclideanSpace.single (0 : Fin 1) (g' (y 0))) 0 = g' (y 0) by simp, PiLp.sub_apply]
    exact one_sub_cos_sq_descent (x 0) (y 0)
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 * Real.pi / 3)
  let y₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 Real.pi
  have hwit : (9 / 4 : ℝ) * ‖x₁ - y₁‖ < ‖∇ f x₁ - ∇ f y₁‖ := by
    rw [(hgrad x₁).gradient, (hgrad y₁).gradient, fin1_norm_eq, fin1_norm_eq]
    simp only [PiLp.sub_apply, show x₁ 0 = 2 * Real.pi / 3 by simp [x₁],
      show y₁ 0 = Real.pi by simp [y₁],
      show (EuclideanSpace.single (0 : Fin 1) (g' (2 * Real.pi / 3))) 0 =
        g' (2 * Real.pi / 3) by simp,
      show (EuclideanSpace.single (0 : Fin 1) (g' Real.pi)) 0 = g' Real.pi by simp]
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [show g' (2 * Real.pi / 3) = 3 * Real.sqrt 3 / 2 by dsimp only [g']; rw [hcos, hsin]; ring,
      show g' Real.pi = 0 by simp [g'], sub_zero,
      show (2 * Real.pi / 3 - Real.pi : ℝ) = -(Real.pi / 3) by ring, abs_neg,
      abs_of_pos (div_pos Real.pi_pos three_pos),
      abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.sqrt 3 / 2)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.pi_lt_d2, Real.pi_pos,
      Real.sqrt_nonneg 3]
  exact ⟨by norm_num, hf_diff, hbdd, hmin, hdesc,
    fun hsm ↦ not_le_of_gt hwit (hsm.lipschitz x₁ y₁), ⟨x₁, y₁, hwit⟩⟩

end SmoothnessCounterexample

section BoundaryCounterexamples

/-- At the boundary sharpness radius `ρ = 1 / L = 1` on `EuclideanSpace ℝ (Fin 1)` with the
1-strongly convex, 1-smooth quadratic `f(x) = (1 / 2) * ‖x‖²` and initial point
`x₀ = EuclideanSpace.single 0 1`, every iterate has non-vanishing perturbed gradient while the
deterministic USAM Polyak step size vanishes identically, freezing `x^t = x₀` so that the Cesàro
optimality gap stays at `1 / 2` and fails to converge to `0`. -/
theorem counterexample_det_convex_boundary_rho :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ConvexOn ℝ univ f ∧ StrongConvexOn univ 1 f ∧
      TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ IsMinOn f univ 0 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 / 1 ∧
      (∀ t : ℕ, ∇ f (usamPerturb f 1 (usamDetPolyakIter f (f 0) (fun _ ↦ 1) x₀ t)) ≠ 0 ∧
        usamDetPolyakStepsize f (f 0) 1 (usamDetPolyakIter f (f 0) (fun _ ↦ 1) x₀ t) = 0 ∧
        usamDetPolyakIter f (f 0) (fun _ ↦ 1) x₀ t = x₀) ∧
      (∀ T : ℕ, 1 ≤ T → f (cesaroAvg (usamDetPolyakIter f (f 0) (fun _ ↦ 1) x₀) T) - f 0 = 1 / 2) ∧
      ¬ Tendsto (fun T : ℕ ↦ f (cesaroAvg (usamDetPolyakIter f (f 0) (fun _ ↦ 1) x₀) T) - f 0)
        atTop (𝓝 0) ∧ (∀ T : ℕ, (T : ℝ) * (1 - 1 * 1) ^ 2 = 0) ∧
      ¬ (f (cesaroAvg (usamDetPolyakIter f (f 0) (fun _ ↦ 1) x₀) 1) - f 0 ≤
        2 * 1 * ‖x₀ - 0‖ ^ 2 / ((1 : ℕ) * (1 - 1 * 1) ^ 2)) := by
  intro f x₀
  have hf_eq : f = fun x ↦ (1 : ℝ) / 2 * ‖x - 0‖ ^ 2 + 0 := by ext x; simp [f]
  have hf_sc : StrongConvexOn univ 1 f := by rw [hf_eq]; exact strongConvexOn_quad_shift 1 0 0
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf_sc.mono zero_le_one)
  have hsmooth : TauCeti.HasLipschitzGrad 1 f (∇ f) := by
    rw [hf_eq]; exact hasLipschitzGrad_quad_shift zero_le_one 0 0
  have hmin : IsMinOn f univ 0 := by rw [hf_eq]; exact isMinOn_quad_shift zero_le_one 0 0
  have hgrad : ∀ y, ∇ f y = y := fun y ↦ by rw [hf_eq, gradient_quad_shift, sub_zero, one_smul]
  have hx0_norm : ‖x₀‖ ^ 2 = 1 := by simp [x₀]
  have hf0 : f 0 = 0 := by simp [f]
  have hpert : usamPerturb f 1 x₀ = (2 : ℝ) • x₀ := by
    rw [usamPerturb_def, hgrad, one_smul, ← two_smul ℝ x₀]
  have hgrad_pert_ne : ∇ f (usamPerturb f 1 x₀) ≠ 0 := by
    rw [hpert, hgrad]; intro h0; simpa [x₀] using congr_arg (fun v ↦ v 0) h0
  have hstep0 : usamDetPolyakStepsize f (f 0) 1 x₀ = 0 := by
    rw [usamDetPolyakStepsize_def, usamDetPolyakNumerator_def, hpert, hgrad, hgrad, hf0]
    simp only [f, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hx0_norm]; norm_num
  have hiter_eq : ∀ t : ℕ, usamDetPolyakIter f (f 0) (fun _ ↦ 1) x₀ t = x₀ := fun t ↦ by
    induction t with
    | zero => exact usamDetPolyakIter_zero f (f 0) (fun _ ↦ 1) x₀
    | succ _ ih =>
      rw [usamDetPolyakIter_succ, ih, usamDetPolyakStep_def, hstep0, usamStep_zero_gamma]
  have hcesaro : ∀ T : ℕ, 1 ≤ T →
      f (cesaroAvg (usamDetPolyakIter f (f 0) (fun _ ↦ 1) x₀) T) - f 0 = 1 / 2 := fun T hT ↦ by
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [cesaroAvg_def, Finset.sum_congr rfl (fun t _ ↦ hiter_eq t), Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hT0, one_smul,
      hf0]; simp [f, hx0_norm]
  have hnot_lim : ¬ Tendsto
      (fun T : ℕ ↦ f (cesaroAvg (usamDetPolyakIter f (f 0) (fun _ ↦ 1) x₀) T) - f 0)
      atTop (𝓝 0) := fun hlim ↦ by
    have heq0 : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds
      (hlim.congr' (eventually_atTop.mpr ⟨1, hcesaro⟩)); norm_num at heq0
  exact ⟨hf_conv, hf_sc, hsmooth, hmin, zero_le_one, by norm_num,
    fun t ↦ by rw [hiter_eq t]; exact ⟨hgrad_pert_ne, hstep0, rfl⟩,
    hcesaro, hnot_lim, fun T ↦ by ring, by rw [hcesaro 1 le_rfl]; norm_num⟩

/-- For any `0 < L_max`, at the boundary sharpness radius `ρ = 1 / L_max`, the constant-step-size
upper cap `(1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))` evaluates to `0`, ruling out any
positive step size `0 < γ_b`, while both `(1 - L_max * ρ) ^ 2` and `usamAlpha L_max ρ γ_b` vanish
identically. -/
theorem counterexample_cor_constant_boundary_rho {L_max : ℝ} (hL : 0 < L_max) :
    (1 - L_max * (1 / L_max)) / (2 * L_max * (1 + L_max * (1 / L_max))) = 0 ∧
      (¬ ∃ γ_b : ℝ, 0 < γ_b ∧
        γ_b ≤ (1 - L_max * (1 / L_max)) / (2 * L_max * (1 + L_max * (1 / L_max)))) ∧
      (1 - L_max * (1 / L_max)) ^ 2 = 0 ∧ ∀ γ_b : ℝ, usamAlpha L_max (1 / L_max) γ_b = 0 := by
  have hmul : L_max * (1 / L_max) = 1 := mul_one_div_cancel hL.ne'
  have hcap0 : (1 - L_max * (1 / L_max)) / (2 * L_max * (1 + L_max * (1 / L_max))) = 0 := by
    rw [hmul, sub_self, zero_div]
  exact ⟨hcap0, fun ⟨γ_b, hpos, hle⟩ ↦ by rw [hcap0] at hle; linarith,
    by rw [hmul]; norm_num, fun γ_b ↦ by rw [usamAlpha_def, hmul]; norm_num⟩

/-- At the boundary sharpness radius `ρ = 1 / L_max = 1` on `EuclideanSpace ℝ (Fin 1)` with two
strongly convex smooth components (`L₀ = 1 / 2`, `L₁ = 1`, `L_max = 1`, `τ = 1`, `n = 2`,
`ellStar = 0`, `γ_b = 1`) on `iidUniformBatchMeasure 2 1`, `usamAlpha 1 1 1 = 0` while
`(2 * γ_b - α) * σ² > 0`, and starting from `x₀ = xStar` yields strictly positive expected distance
at `t = 1` and strictly positive expected Cesàro suboptimality at `T = 2`. -/
theorem counterexample_stoch_boundary_rho :
    let xShift : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 / 3)
    let f_comp : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![fun x ↦ (1 / 4 : ℝ) * ‖x - xShift‖ ^ 2, fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2]
    let L_comp : Fin 2 → ℝ := ![1 / 2, 1]
    let ellStar : Finset (Fin 2) → ℝ := fun _ ↦ 0
    let μm := iidUniformBatchMeasure 2 1
    let S := iidUniformBatchSeq 2
    IsProbabilityMeasure μm ∧ (∀ t, Measurable (S t)) ∧ iIndepFun S μm ∧
      (∀ t, μm.map (S t) =
        Measure.uniformOfFinset ((Finset.univ : Finset (Fin 2)).powersetCard 1)) ∧
      (∀ i, ConvexOn ℝ univ (f_comp i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i))) ∧
      (∀ i, L_comp i ≤ 1) ∧ StrongConvexOn univ (3 / 4) (finiteSumObj f_comp) ∧
      IsMinOn (finiteSumObj f_comp) univ xStar ∧
      (∀ S' ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
        ∀ y, ellStar S' ≤ miniBatchObj f_comp S' y) ∧
      usamAlpha 1 1 1 = 0 ∧
      0 < (2 * 1 - usamAlpha 1 1 1) * usamVarianceMeasure 2 1 f_comp ellStar xStar ∧
      0 < ∫ ω, ‖usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar 1 - xStar‖ ^ 2 ∂μm ∧
      0 < ∫ ω, (finiteSumObj f_comp
        (cesaroAvg (fun t ↦ usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar t) 2) -
        finiteSumObj f_comp xStar) ∂μm := by
  intro xShift xStar f_comp L_comp ellStar μm S
  have hτn : 1 ≤ 2 := by omega
  let _ : IsProbabilityMeasure μm := isProbabilityMeasure_iidUniformBatchMeasure hτn
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hxShift : xShift = (2 : ℝ) • e₀ := by ext i; fin_cases i; simp [xShift, e₀]
  have hxStar : xStar = (2 / 3 : ℝ) • e₀ := by ext i; fin_cases i; simp [xStar, e₀]
  have hf_eqs : f_comp = ![fun x ↦ (1 / 4 : ℝ) * ‖x - xShift‖ ^ 2,
      fun x ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2] := by ext i y; fin_cases i <;> simp [f_comp]
  obtain ⟨hf_conv, hL, hle, hlow⟩ := by simpa only [← hf_eqs] using twoCompQuad_reg xShift 0
  have hf_shift : f_comp = ![fun x ↦ (1 / 4 : ℝ) * ‖x - (2 : ℝ) • e₀‖ ^ 2,
      fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2] := by simp only [f_comp, hxShift]
  obtain ⟨hf_sc, hmin, hvar⟩ := by
    simpa only [← hf_shift, ← hxStar] using twoCompShifted_props he₀
  have hsum_eq : finiteSumObj f_comp = fun x ↦ (3 / 4 : ℝ) / 2 * ‖x - xStar‖ ^ 2 + 1 / 3 := by
    rw [hf_shift, hxStar]; exact funext (twoComp_finiteSum_eq he₀)
  have hα0 : usamAlpha 1 1 1 = 0 := by simp [usamAlpha_def]
  have hstep_B0 : usamStochPolyakStep f_comp ellStar 1 1 {0} xStar = e₀ := by
    have hmb : miniBatchObj f_comp {0} = f_comp 0 := funext (miniBatchObj_singleton f_comp 0)
    have hf0_eq : f_comp 0 = fun y ↦ (1 / 2 : ℝ) / 2 * ‖y - xShift‖ ^ 2 + 0 := by
      ext y; simp only [f_comp, Matrix.cons_val_zero]; ring
    have hg0 : ∀ y, ∇ (f_comp 0) y = (1 / 2 : ℝ) • (y - xShift) := fun y ↦ by
      rw [hf0_eq, gradient_quad_shift]
    have hdiff_star : xStar - xShift = (-4 / 3 : ℝ) • e₀ := by
      rw [hxStar, hxShift, ← sub_smul]; norm_num
    let p := usamPerturb (f_comp 0) 1 xStar
    have hp_sub : p - xShift = (-2 : ℝ) • e₀ := by
      rw [show p = xShift + (-2 : ℝ) • e₀ by
        dsimp only [p]; rw [usamPerturb_def, hg0, one_smul, hdiff_star]
        ext i; fin_cases i; simp [xStar, xShift, e₀]; ring, add_sub_cancel_left]
    have hgp : ∇ (f_comp 0) p = (-1 : ℝ) • e₀ := by rw [hg0, hp_sub, smul_smul]; norm_num
    have hg_star : ∇ (f_comp 0) xStar = (-2 / 3 : ℝ) • e₀ := by
      rw [hg0, hdiff_star, smul_smul]; norm_num
    have hfp : f_comp 0 p = 1 := by
      change (1 / 4 : ℝ) * ‖p - xShift‖ ^ 2 = 1; rw [hp_sub, norm_smul, Real.norm_eq_abs, he₀]
      norm_num
    have hss : usamStochPolyakStepsize f_comp ellStar 1 1 {0} xStar = 1 / 3 := by
      rw [usamStochPolyakStepsize_def, usamStochPolyakUncappedStepsize_def, hmb,
        usamDetPolyakStepsize_def, usamDetPolyakNumerator_def, hgp, hg_star, hfp,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, he₀]; dsimp only [ellStar]; norm_num
    rw [usamStochPolyakStep_def, hss, usamStep_def, hmb, hgp]
    ext i; fin_cases i; simp [xStar, e₀]; ring
  have hint_g : Integrable (fun ω ↦
      ‖usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar 1 - xStar‖ ^ 2) μm := by
    simpa only [usamStochPolyakIter_def] using integrable_batchIter_norm_sq (μ := μm)
      (measurable_iidUniformBatchSeq 2) (usamStochPolyakStep f_comp ellStar 1 1) xStar xStar 1
  have hint_t1 : 0 < ∫ ω,
      ‖usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar 1 - xStar‖ ^ 2 ∂μm := by
    let A₀ : Set (ℕ → Finset (Fin 2)) := S 0 ⁻¹' {{0}}
    have hA₀_meas : MeasurableSet A₀ :=
      measurable_iidUniformBatchSeq 2 0 (measurableSet_singleton {0})
    have hμA₀ : μm.real A₀ = 1 / 2 := by
      rw [measureReal_def, ← Measure.map_apply (measurable_iidUniformBatchSeq 2 0)
        (measurableSet_singleton {0}), map_iidUniformBatchSeq_eq_uniform hτn 0,
        Measure.uniformOfFinset_apply_singleton_of_mem (by simp)]; simp
    have hpt : ∀ ω, A₀.indicator (fun _ ↦ (1 / 9 : ℝ)) ω ≤
        ‖usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar 1 - xStar‖ ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ A₀
      · rw [Set.indicator_of_mem hω, usamStochPolyakIter_def, batchIter_succ, batchIter_zero,
          show S 0 ω = {0} by simpa [A₀] using hω, hstep_B0, hxStar,
          show e₀ - (2 / 3 : ℝ) • e₀ = (1 / 3 : ℝ) • e₀ by ext i; fin_cases i; simp [e₀]; ring,
          norm_smul, Real.norm_eq_abs, he₀]; norm_num
      · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
    have hle_int := integral_mono ((integrable_const (1 / 9 : ℝ)).indicator hA₀_meas) hint_g hpt
    rw [integral_indicator_const _ hA₀_meas, smul_eq_mul, hμA₀] at hle_int; linarith
  have hint_T2 : 0 < ∫ ω, (finiteSumObj f_comp
      (cesaroAvg (fun t ↦ usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar t) 2) -
      finiteSumObj f_comp xStar) ∂μm := by
    have hfun : (fun ω ↦ finiteSumObj f_comp
        (cesaroAvg (fun t ↦ usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar t) 2) -
        finiteSumObj f_comp xStar) = fun ω ↦ (3 / 32 : ℝ) *
          ‖usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar 1 - xStar‖ ^ 2 := by
      ext ω; set x₁ := usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar 1
      have hces : cesaroAvg
          (fun t ↦ usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar t) 2 - xStar =
          (1 / 2 : ℝ) • (x₁ - xStar) := by
        rw [cesaroAvg_def, Finset.sum_range_succ, Finset.sum_range_one,
          show usamStochPolyakIter f_comp ellStar 1 1 (fun k ↦ S k ω) xStar 0 = xStar by
            simp [usamStochPolyakIter_def]]
        ext i; fin_cases i; simp; ring
      rw [hsum_eq]; dsimp only
      rw [hces, norm_smul, Real.norm_eq_abs]; simp only [sub_self, norm_zero]; ring_nf
    rw [hfun, integral_const_mul]; exact mul_pos (by norm_num) hint_t1
  exact ⟨inferInstance, measurable_iidUniformBatchSeq 2, iIndepFun_iidUniformBatchSeq hτn,
    map_iidUniformBatchSeq_eq_uniform hτn, hf_conv, hL, hle, hf_sc, hmin, hlow, hα0,
    by rw [hα0, hvar]; norm_num, hint_t1, hint_T2⟩

end BoundaryCounterexamples

section NonVacuityR2

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

/-- Joint intended-domain non-vacuity witness on 2-dimensional `EuclideanSpace ℝ (Fin 2)` for
deterministic USAM with the Polyak Scheduler, instantiating strongly convex linear convergence,
convex `O(1 / T)` Cesàro convergence at `ρ = 1 / 4 ∈ (0, 1 / L)`, and vanishing gradients under the
decreasing radius schedule `ρ_t = 1 / (t + 1)` with `0 < ‖x₀ - xStar‖²`. -/
theorem nonvacuous_det_usam_R2 :
    let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2
    0 < ‖x₀ - xStar‖ ^ 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 1 ∧
      StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ IsMinOn f univ xStar ∧
      (∀ t : ℕ, ‖usamDetPolyakIter f (f xStar) (fun _ ↦ 1 / 4) x₀ t - xStar‖ ^ 2 ≤
        (1 - 1 * (1 - 1 * (1 / 4)) ^ 2 / (4 * 1)) ^ t * ‖x₀ - xStar‖ ^ 2) ∧
      (∀ T : ℕ, 1 ≤ T →
        f (cesaroAvg (usamDetPolyakIter f (f xStar) (fun _ ↦ 1 / 4) x₀) T) - f xStar ≤
          2 * 1 * ‖x₀ - xStar‖ ^ 2 / (T * (1 - 1 * (1 / 4)) ^ 2)) ∧
      Summable (fun t ↦
        ‖∇ f (usamDetPolyakIter f (f xStar) (fun k ↦ 1 / ((k : ℝ) + 1)) x₀ t)‖ ^ 2) ∧
      Tendsto (fun t ↦
        ‖∇ f (usamDetPolyakIter f (f xStar) (fun k ↦ 1 / ((k : ℝ) + 1)) x₀ t)‖) atTop (𝓝 0) := by
  intro xStar x₀ f
  have hf_eq : f = fun x ↦ (1 : ℝ) / 2 * ‖x - xStar‖ ^ 2 + 0 := by ext x; simp [f]
  have hf_sc : StrongConvexOn univ 1 f := by rw [hf_eq]; exact strongConvexOn_quad_shift 1 0 xStar
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf_sc.mono zero_le_one)
  have hsmooth : TauCeti.HasLipschitzGrad 1 f (∇ f) := by
    rw [hf_eq]; exact hasLipschitzGrad_quad_shift zero_le_one 0 xStar
  have hmin : IsMinOn f univ xStar := by rw [hf_eq]; exact isMinOn_quad_shift zero_le_one 0 xStar
  have hx0_pos : 0 < ‖x₀ - xStar‖ ^ 2 := by rw [fin2_norm_sq_eq]; simp [x₀, xStar]
  have hρ_anti : Antitone (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := fun a b hab ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hdec := usamDetPolyak_tendsto_grad_zero_of_tendsto_zero x₀ zero_lt_one hf_conv hsmooth hmin
    (fun k ↦ by positivity) hρ_anti tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨hx0_pos, by norm_num, by norm_num, hf_sc, hsmooth, hmin,
    usamDetPolyak_stronglyConvex_rate x₀ zero_lt_one zero_lt_one hf_sc hsmooth hmin
      (by norm_num) (by norm_num),
    fun T hT ↦ usamDetPolyak_convex_rate x₀ zero_lt_one hf_conv hsmooth hmin
      (by norm_num) (by norm_num) hT, hdec.1, hdec.2⟩

/-- Joint intended-domain non-vacuity witness on 2-dimensional `EuclideanSpace ℝ (Fin 2)` for
non-interpolated mini-batch stochastic USAM (`n = 2`, `τ = 1`, `L₀ = 1 / 2 < L₁ = 1 = L_max`,
`μ = 3 / 4`, `ρ = 1 / 4`, `γ_b = 1 / 5`) on `iidUniformBatchMeasure 2 1` with `0 < σ²` and
`0 < ‖x₀ - xStar‖²`, simultaneously instantiating strongly convex neighborhood convergence, convex
`O(1 / T)` Cesàro convergence, and the constant-step-size specializations. -/
theorem nonvacuous_stoch_usam_R2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let xStar : EuclideanSpace ℝ (Fin 2) := (2 / 3 : ℝ) • e₀
    let f_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ (1 / 4 : ℝ) * ‖x - (2 : ℝ) • e₀‖ ^ 2, fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2]
    let L_comp : Fin 2 → ℝ := ![1 / 2, 1]
    let ellStar : Finset (Fin 2) → ℝ := fun _ ↦ 0
    let μm := iidUniformBatchMeasure 2 1
    let S := iidUniformBatchSeq 2
    0 < ‖x₀ - xStar‖ ^ 2 ∧ 0 < usamVarianceMeasure 2 1 f_comp ellStar xStar ∧
      L_comp 0 < L_comp 1 ∧
      (∀ t : ℕ, ∫ ω, ‖usamStochPolyakIter f_comp ellStar (1 / 4) (1 / 5) (fun k ↦ S k ω) x₀ t -
          xStar‖ ^ 2 ∂μm ≤
        (1 - (3 / 4) * usamAlpha 1 (1 / 4) (1 / 5) / 2) ^ t * ‖x₀ - xStar‖ ^ 2 +
          2 * (2 * (1 / 5) - usamAlpha 1 (1 / 4) (1 / 5)) /
            ((3 / 4) * usamAlpha 1 (1 / 4) (1 / 5)) *
            usamVarianceMeasure 2 1 f_comp ellStar xStar) ∧
      (∀ T : ℕ, 1 ≤ T → ∫ ω, (finiteSumObj f_comp
          (cesaroAvg (fun t ↦
            usamStochPolyakIter f_comp ellStar (1 / 4) (1 / 5) (fun k ↦ S k ω) x₀ t) T) -
          finiteSumObj f_comp xStar) ∂μm ≤
        ‖x₀ - xStar‖ ^ 2 / (usamAlpha 1 (1 / 4) (1 / 5) * T) +
          (2 * (1 / 5) - usamAlpha 1 (1 / 4) (1 / 5)) / usamAlpha 1 (1 / 4) (1 / 5) *
            usamVarianceMeasure 2 1 f_comp ellStar xStar) ∧
      (∀ t : ℕ, ∫ ω, ‖usamStochPolyakIter f_comp ellStar (1 / 4) (1 / 5) (fun k ↦ S k ω) x₀ t -
          xStar‖ ^ 2 ∂μm ≤
        (1 - (3 / 4) * (1 - 1 * (1 / 4)) ^ 2 * (1 / 5) / 2) ^ t * ‖x₀ - xStar‖ ^ 2 +
          2 * (2 - (1 - 1 * (1 / 4)) ^ 2) / ((3 / 4) * (1 - 1 * (1 / 4)) ^ 2) *
            usamVarianceMeasure 2 1 f_comp ellStar xStar) ∧
      (∀ t : ℕ, ∫ ω, ‖usamStochConstIter f_comp (1 / 4) (1 / 5) (fun k ↦ S k ω) x₀ t -
          xStar‖ ^ 2 ∂μm ≤
        (1 - (3 / 4) * (1 - 1 * (1 / 4)) ^ 2 * (1 / 5) / 2) ^ t * ‖x₀ - xStar‖ ^ 2 +
          2 * (2 - (1 - 1 * (1 / 4)) ^ 2) / ((3 / 4) * (1 - 1 * (1 / 4)) ^ 2) *
            usamVarianceMeasure 2 1 f_comp ellStar xStar) := by
  intro e₀ x₀ xStar f_comp L_comp ellStar μm S
  have hτn : 1 ≤ 2 := by omega
  let _ : IsProbabilityMeasure μm := isProbabilityMeasure_iidUniformBatchMeasure hτn
  have hm := measurable_iidUniformBatchSeq 2; have hi := iIndepFun_iidUniformBatchSeq hτn
  have hl := map_iidUniformBatchSeq_eq_uniform hτn; have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hf_eqs : f_comp = ![fun x ↦ (1 / 4 : ℝ) * ‖x - (2 : ℝ) • e₀‖ ^ 2,
      fun x ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2] := by ext i y; fin_cases i <;> simp [f_comp]
  obtain ⟨hf_conv, hL, hle, hlow⟩ := by
    simpa only [← hf_eqs] using twoCompQuad_reg ((2 : ℝ) • e₀) 0
  obtain ⟨hf_sc, hmin, hvar⟩ := twoCompShifted_props he₀
  have hx0_pos : 0 < ‖x₀ - xStar‖ ^ 2 := by rw [fin2_norm_sq_eq]; simp [x₀, xStar, e₀]; norm_num
  exact ⟨hx0_pos, by rw [hvar]; norm_num, by dsimp [L_comp]; norm_num,
    usamStochPolyak_stronglyConvex_rate le_rfl hτn hm hi hl x₀ (by norm_num) zero_lt_one
      hf_conv hL hle hf_sc hmin hlow (by norm_num) (by norm_num) (by norm_num),
    fun T hT ↦ usamStochPolyak_convex_rate le_rfl hτn hm hi hl x₀ zero_lt_one
      hf_conv hL hle hlow (by norm_num) (by norm_num) (by norm_num) hT,
    usamStochPolyak_constant_rate le_rfl hτn hm hi hl x₀ (by norm_num) zero_lt_one
      hf_conv hL hle hf_sc hmin hlow (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usamStochConst_rate le_rfl hτn hm hi hl x₀ (by norm_num) zero_lt_one
      hf_conv hL hle hf_sc hmin hlow (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Joint intended-domain non-vacuity witness on 2-dimensional `EuclideanSpace ℝ (Fin 2)` for
interpolated mini-batch stochastic USAM (`n = 2`, `τ = 1`, `L₀ = 1 / 2 < L₁ = 1 = L_max`,
`μ = 3 / 4`, `ρ = 1 / 4`, `σ² = 0`, `0 < ‖x₀ - xStar‖²`) on `iidUniformBatchMeasure 2 1`,
instantiating finite-cap (`γ_b = 1 ≥ 1 / (2 * L_max)`) and uncapped (`γ_b = ∞`) strongly convex and
convex interpolation convergence guarantees. -/
theorem nonvacuous_stoch_usam_interpolated_R2 :
    let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let f_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ (1 / 4 : ℝ) * ‖x - xStar‖ ^ 2, fun x ↦ (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2]
    let L_comp : Fin 2 → ℝ := ![1 / 2, 1]
    let ellStar : Finset (Fin 2) → ℝ := fun _ ↦ 0
    let μm := iidUniformBatchMeasure 2 1
    let S := iidUniformBatchSeq 2
    0 < ‖x₀ - xStar‖ ^ 2 ∧ usamVarianceMeasure 2 1 f_comp ellStar xStar = 0 ∧
      L_comp 0 < L_comp 1 ∧
      (∀ t : ℕ, ∫ ω, ‖usamStochPolyakIter f_comp ellStar (1 / 4) 1 (fun k ↦ S k ω) x₀ t -
          xStar‖ ^ 2 ∂μm ≤
        (1 - (3 / 4) * (1 - 1 * (1 / 4)) ^ 2 / (4 * 1)) ^ t * ‖x₀ - xStar‖ ^ 2) ∧
      (∀ t : ℕ, ∫ ω, ‖usamStochPolyakUncappedIter f_comp ellStar (1 / 4) (fun k ↦ S k ω) x₀ t -
          xStar‖ ^ 2 ∂μm ≤
        (1 - (3 / 4) * (1 - 1 * (1 / 4)) ^ 2 / (4 * 1)) ^ t * ‖x₀ - xStar‖ ^ 2) ∧
      (∀ T : ℕ, 1 ≤ T → ∫ ω, (finiteSumObj f_comp
          (cesaroAvg (fun t ↦
            usamStochPolyakUncappedIter f_comp ellStar (1 / 4) (fun k ↦ S k ω) x₀ t) T) -
          finiteSumObj f_comp xStar) ∂μm ≤
        2 * 1 * ‖x₀ - xStar‖ ^ 2 / (T * (1 - 1 * (1 / 4)) ^ 2)) := by
  intro xStar x₀ f_comp L_comp ellStar μm S
  have hτn : 1 ≤ 2 := by omega
  let _ : IsProbabilityMeasure μm := isProbabilityMeasure_iidUniformBatchMeasure hτn
  have hm := measurable_iidUniformBatchSeq 2; have hi := iIndepFun_iidUniformBatchSeq hτn
  have hl := map_iidUniformBatchSeq_eq_uniform hτn
  obtain ⟨hf_conv, hL, hle, hlow⟩ := twoCompQuad_reg xStar xStar
  have hsum_eq : finiteSumObj f_comp = fun x ↦ (3 / 4 : ℝ) / 2 * ‖x - xStar‖ ^ 2 + 0 := by
    ext x; rw [finiteSumObj_def, miniBatchObj_def, ProbabilityTheory.miniBatchAvg_def]
    simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two,
      f_comp, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
  have hf_sc : StrongConvexOn univ (3 / 4) (finiteSumObj f_comp) := by
    rw [hsum_eq]; exact strongConvexOn_quad_shift (3 / 4) 0 xStar
  have hmin : IsMinOn (finiteSumObj f_comp) univ xStar := by
    rw [hsum_eq]; exact isMinOn_quad_shift (by norm_num) 0 xStar
  have hx0_pos : 0 < ‖x₀ - xStar‖ ^ 2 := by rw [fin2_norm_sq_eq]; simp [x₀, xStar]
  have hinterp : usamVarianceMeasure 2 1 f_comp ellStar xStar = 0 := by
    rw [usamVarianceMeasure_eq_sub le_rfl hτn, hsum_eq]; simp [ellStar]
  exact ⟨hx0_pos, hinterp, by dsimp [L_comp]; norm_num,
    usamStochPolyak_interpolation_rate le_rfl hτn hm hi hl x₀ (by norm_num) zero_lt_one
      hf_conv hL hle hf_sc hmin hlow (by norm_num) (by norm_num) (by norm_num) hinterp,
    usamStochPolyak_interpolation_uncapped_rate le_rfl hτn hm hi hl x₀ (by norm_num) zero_lt_one
      hf_conv hL hle hf_sc hmin hlow (by norm_num) (by norm_num) hinterp,
    fun T hT ↦ usamStochPolyak_convex_interpolation_uncapped_rate le_rfl hτn hm hi hl x₀
      zero_lt_one hf_conv hL hle hlow (by norm_num) (by norm_num) hinterp hT⟩

end NonVacuityR2

end Papers.arxiv_2606_01827
