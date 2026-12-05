module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2610_29510.AsymptoticEfficiency
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Probability.Density

/-!
# Weighted Gradient Operator, Diffusion Score Matching, and Gamma Example

Formalization of the weighted gradient operator, diffusion score matching, and the Gamma
distribution efficiency example from Section 6.1 and Appendix C.1 of Nagai and Yano (2026),
"A unified approach for estimation of unnormalized models via Stein operators"
(`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.euclidDiv`, `Papers.arxiv_2610_29510.euclidLaplacian`,
  `Papers.arxiv_2610_29510.euclidGradL`, `Papers.arxiv_2610_29510.euclidDivLStar`,
  `Papers.arxiv_2610_29510.scoreMatchingH`: Euclidean differential operators and generator.
- `Papers.arxiv_2610_29510.weightedGradL`, `Papers.arxiv_2610_29510.weightedDivLStar`,
  `Papers.arxiv_2610_29510.unifiedScoringRule_weightedGrad_eq`,
  `Papers.arxiv_2610_29510.steinOp_weightedGrad_eq`,
  `Papers.arxiv_2610_29510.scoringDivergence_weightedGrad_eq`,
  `Papers.arxiv_2610_29510.dirichletForm_weightedGrad_eq`: weighted gradient formulas.
- `Papers.arxiv_2610_29510.hasDKernel_weightedGrad`,
  `Papers.arxiv_2610_29510.isSteinPair_weightedGrad_of_comp_mem`: kernel and Stein pair.
- `Papers.arxiv_2610_29510.gammaDensity`, `Papers.arxiv_2610_29510.gamma_steinOp_eq`,
  `Papers.arxiv_2610_29510.gamma_steinOp_fisherScore_eq`,
  `Papers.arxiv_2610_29510.gamma_isSteinScore`, `Papers.arxiv_2610_29510.gammaDomL`,
  `Papers.arxiv_2610_29510.gammaDomLStar`, `Papers.arxiv_2610_29510.gamma_isAdjointPair`,
  `Papers.arxiv_2610_29510.gamma_asymptoticEfficiency`: Gamma distribution efficiency example.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`): Section 6.1 and Appendix C.1.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped InnerProductSpace Topology Gradient Matrix

namespace Papers.arxiv_2610_29510

private abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)

section Helpers

private lemma densityExpect_congr_ae {X' : Type*} [MeasurableSpace X']
    {μ : Measure X'} {q f g : X' → ℝ} (h : f =ᵐ[μ] g) : densityExpect μ q f = densityExpect μ q g :=
  integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma densityExpect_eq_zero_iff_of_nonneg_ae {X' : Type*} [MeasurableSpace X']
    {μ : Measure X'} {q f : X' → ℝ} (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hf_int : Integrable (fun x ↦ q x * f x) μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    densityExpect μ q f = 0 ↔ f =ᵐ[μ] 0 := by
  rw [densityExpect_def, integral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards [hq, hf_nn] with x hqx hfx; exact mul_nonneg hqx.le hfx) hf_int]
  exact eventually_congr (hq.mono fun x hx ↦ by simp [hx.ne'])

private lemma densityExpect_steinOp_eq_zero_ae {d m : ℕ} {X' : Type*} [MeasurableSpace X']
    {μ : Measure X'} {q : E d → X' → ℝ} {domL : Set (X' → ℝ)} {L : (X' → ℝ) → (X' → E m)}
    {domLStar : Set (X' → E m)} {LStar : (X' → E m) → (X' → ℝ)} {h : X' → E m → ℝ}
    (θ : E d) (hp_meas : AEMeasurable (q θ) μ) (hp_pos : ∀ᵐ x ∂μ, 0 < q θ x)
    (hp_int : ∫ x, q θ x ∂μ = 1) (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hpθ : q θ ∈ domL) {f : X' → ℝ} (hf : f ∈ domSteinOp μ q domL L domLStar LStar h θ) :
    densityExpect μ (q θ) (steinOp L LStar h q θ f) = 0 := by
  have hp_nn : 0 ≤ᵐ[μ] q θ := hp_pos.mono fun z hz ↦ hz.le
  have := isProbabilityMeasure_modelMeasure hp_meas hp_nn hp_int
  let u := fun z ↦ (q θ z)⁻¹ • L (q θ) z; let V := fun z ↦ yHess h z (u z) (steinDiff L q θ f z)
  have h1 : Integrable (fun x ↦ q θ x * LStar V x) μ := by
    simpa [V, u, modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hp_meas hp_nn] using hf.2.2.2.1.integrable one_le_two
  have h2 : Integrable (fun x ↦ q θ x * ⟪V x, u x⟫_ℝ) μ := by
    simpa [V, u, modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hp_meas hp_nn] using hf.2.2.2.2.1.integrable one_le_two
  have hInner_ae : (fun z ↦ q θ z * ⟪V z, u z⟫_ℝ) =ᵐ[μ] fun z ↦ ⟪V z, L (q θ) z⟫_ℝ :=
    hp_pos.mono fun z hz ↦ by
      dsimp only [u]; rw [← real_inner_smul_right, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
  simp only [densityExpect_def, steinOp_def, mul_sub]
  rw [integral_sub h1 h2, hAdj (q θ) hpθ V hf.2.2.1 h1 (h2.congr hInner_ae),
    integral_congr_ae hInner_ae.symm, sub_self]

end Helpers

/-! ### Euclidean Differential Operators and Calculus Helpers -/

section EuclidOperators

variable {p : ℕ}

/-- Coordinate divergence `div_x V(x) = ∑ j, ∂_{x_j} V_j(x)` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def euclidDiv (V : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : ℝ := ∑ j : Fin p, partialDeriv j (fun z ↦ V z j) x

theorem euclidDiv_def (V : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) :
    euclidDiv V x = ∑ j : Fin p, partialDeriv j (fun z ↦ V z j) x := rfl

/-- Euclidean Laplacian `Δ_x f(x) = div_x (∇_x f)(x)` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def euclidLaplacian (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ := euclidDiv (gradient f) x

theorem euclidLaplacian_def (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : euclidLaplacian f x = euclidDiv (gradient f) x := rfl

/-- Euclidean gradient operator `L f = ∇_x f`. -/
noncomputable def euclidGradL (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) := gradient f x

@[simp, grind =] theorem euclidGradL_def (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : euclidGradL f x = gradient f x := rfl

/-- Formal adjoint `L* V = -div_x V` of the Euclidean gradient operator. -/
noncomputable def euclidDivLStar (V : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : ℝ := -euclidDiv V x

@[simp, grind =]
theorem euclidDivLStar_def (V : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : euclidDivLStar V x = -euclidDiv V x := rfl

/-- Quadratic concave potential `h(x, y) = -(1 / 2) * ‖y‖²` for score matching. -/
noncomputable def scoreMatchingH {X : Type*} {m : ℕ}
    (_ : X) (y : EuclideanSpace ℝ (Fin m)) : ℝ := -(1 / 2 : ℝ) * ‖y‖ ^ 2

@[simp, grind =] theorem scoreMatchingH_def {X : Type*} {m : ℕ}
    (x : X) (y : EuclideanSpace ℝ (Fin m)) : scoreMatchingH x y = -(1 / 2 : ℝ) * ‖y‖ ^ 2 := rfl

private lemma gradient_eq_partialDeriv (f : E p → ℝ) (x : E p) (j : Fin p) :
    gradient f x j = partialDeriv j f x := by
  rw [← show ⟪gradient f x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = gradient f x j by
      rw [EuclideanSpace.inner_single_right]; simp,
    ← InnerProductSpace.toDual_apply_apply, toDual_gradient, partialDeriv_def]

theorem euclidLaplacian_eq_sum (f : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    euclidLaplacian f x = ∑ j : Fin p, partialDeriv j (fun z ↦ partialDeriv j f z) x := by
  rw [euclidLaplacian_def, euclidDiv_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [gradient_eq_partialDeriv]

private lemma euclidDiv_neg (V : E p → E p) (x : E p) :
    euclidDiv (fun z ↦ -V z) x = -euclidDiv V x := by
  simp only [euclidDiv_def, PiLp.neg_apply, partialDeriv_neg, Finset.sum_neg_distrib]

private lemma euclidDiv_const (c : E p) (x : E p) : euclidDiv (fun _ ↦ c) x = 0 := by
  simp only [euclidDiv_def, partialDeriv_const, Finset.sum_const_zero]

private lemma euclidDiv_congr_nhds {V₁ V₂ : E p → E p} {x : E p} (hV : V₁ =ᶠ[𝓝 x] V₂) :
    euclidDiv V₁ x = euclidDiv V₂ x := Finset.sum_congr rfl fun j _ ↦ by
  have hj : (fun z ↦ V₁ z j) =ᶠ[𝓝 x] fun z ↦ V₂ z j :=
    hV.mono fun z hz ↦ congrArg (fun v : E p ↦ v j) hz
  rw [partialDeriv_def, hj.fderiv_eq, ← partialDeriv_def]

private lemma gradient_congr_nhds {f₁ f₂ : E p → ℝ} {x : E p} (hf : f₁ =ᶠ[𝓝 x] f₂) :
    gradient f₁ x = gradient f₂ x := by rw [gradient, hf.fderiv_eq, ← gradient]

private lemma gradient_log_eq {f : E p → ℝ} {x : E p}
    (hf : DifferentiableAt ℝ f x) (hf0 : f x ≠ 0) :
    gradient (fun z ↦ Real.log (f z)) x = (f x)⁻¹ • gradient f x := by
  rw [((hf.hasFDerivAt.log hf0).hasGradientAt).gradient, map_smul, gradient]

private lemma gradient_mul_eq {f g : E p → ℝ} {x : E p}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun z ↦ f z * g z) x = f x • gradient g x + g x • gradient f x := by
  apply (InnerProductSpace.toDual ℝ (E p)).injective
  have hfg : fderiv ℝ (fun z ↦ f z * g z) x = fderiv ℝ (f * g) x := rfl
  rw [toDual_gradient, hfg, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv, map_add, map_smul,
    map_smul, toDual_gradient, toDual_gradient]

private lemma yGrad_scoreMatchingH {X : Type*} {m : ℕ} (x : X) (y : E m) :
    yGrad scoreMatchingH x y = -y := by
  change gradient (fun w : E m ↦ scoreMatchingH x w) y = -y
  rw [show (fun w : E m ↦ scoreMatchingH x w) = fun w ↦ ((-1 : ℝ) / 2) * ‖w‖ ^ 2 + 0 from
      funext fun w ↦ by simp [scoreMatchingH_def]; ring, TauCeti.gradient_mul_norm_sq_add]; simp

@[simp] private lemma yHess_scoreMatchingH_apply {X : Type*} {m : ℕ} (x : X) (u v : E m) :
    yHess scoreMatchingH x u v = -v := yHess_neg_norm_sq_apply x u v

private lemma scoreMatchingH_bregman {X : Type*} {m : ℕ} (x : X) (u₁ u₂ : E m) :
    scoreMatchingH x u₁ - scoreMatchingH x u₂ -
      ⟪yGrad scoreMatchingH x u₁, u₁ - u₂⟫_ℝ = (1 / 2 : ℝ) * ‖u₂ - u₁‖ ^ 2 := by
  rw [yGrad_scoreMatchingH, scoreMatchingH_def, scoreMatchingH_def, inner_neg_left,
    inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm u₁ u₂]; ring

private lemma continuousOn_gradient_of_contDiffOn {X : Set (E p)}
    (hX : IsOpen X) {f : E p → ℝ} (hf : ContDiffOn ℝ 1 f X) : ContinuousOn (gradient f) X :=
  (InnerProductSpace.toDual ℝ (E p)).symm.continuous.comp_continuousOn
    ((hf.continuousOn_fderivWithin hX.uniqueDiffOn le_rfl).congr
      fun _ hx ↦ (fderivWithin_of_isOpen hX hx).symm)

end EuclidOperators

/-! ### Weighted Gradient Operators and Diffusion Score Matching (Section 6.1) -/

section WeightedGradient

variable {d p : ℕ}

/-- Weighted gradient operator `L f(x) = M(x)^{1/2} ∇_x f(x)` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def weightedGradL (M_sqrt : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := (M_sqrt x).toEuclideanLin (gradient f x)

@[simp, grind =] theorem weightedGradL_def
    (M_sqrt : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    weightedGradL M_sqrt f x = (M_sqrt x).toEuclideanLin (gradient f x) := rfl

/-- Formal adjoint `L* V(x) = -div_x (M(x)^{1/2} V(x))` of `weightedGradL`. -/
noncomputable def weightedDivLStar (M_sqrt : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (V : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  -euclidDiv (fun z ↦ (M_sqrt z).toEuclideanLin (V z)) x

@[simp, grind =] theorem weightedDivLStar_def
    (M_sqrt : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (V : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    weightedDivLStar M_sqrt V x = -euclidDiv (fun z ↦ (M_sqrt z).toEuclideanLin (V z)) x := rfl

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin p) (Fin p) ℝ) (v : E p) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_self_of_isSymm {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsSymm) (v w : E p) :
    ⟪A.toEuclideanLin v, A.toEuclideanLin w⟫_ℝ = ⟪(A * A).toEuclideanLin v, w⟫_ℝ := by
  have hadj : A.toEuclideanLin.adjoint = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [← LinearMap.adjoint_inner_left, hadj, toEuclideanLin_mul_apply]

private lemma toEuclideanLin_injective_of_posDef {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) : Function.Injective A.toEuclideanLin := by
  rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
  have hpos : 0 < star v.ofLp ⬝ᵥ A *ᵥ v.ofLp :=
    hA.dotProduct_mulVec_pos fun h ↦ hv0 ((WithLp.equiv 2 (Fin p → ℝ)).injective h)
  have hzero : star v.ofLp ⬝ᵥ A *ᵥ v.ofLp = 0 := by
    simpa [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm] using
      (by rw [hv, inner_zero_right] : ⟪v, A.toEuclideanLin v⟫_ℝ = 0)
  linarith

private lemma u_weightedGrad_eq (M_sqrt : E p → Matrix (Fin p) (Fin p) ℝ)
    {q : E p → ℝ} {z : E p} (hq_pos : 0 < q z) (hq_diff : DifferentiableAt ℝ q z) :
    (q z)⁻¹ • weightedGradL M_sqrt q z =
      (M_sqrt z).toEuclideanLin (gradient (fun w ↦ Real.log (q w)) z) := by
  rw [weightedGradL_def, gradient_log_eq hq_diff hq_pos.ne', map_smul]

private lemma steinDiff_weightedGrad_eq (M_sqrt : E p → Matrix (Fin p) (Fin p) ℝ)
    (q : E d → E p → ℝ) (θ : E d) (f : E p → ℝ) {x : E p} (hq0 : q θ x ≠ 0)
    (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℝ (q θ) x) :
    steinDiff (weightedGradL M_sqrt) q θ f x = (M_sqrt x).toEuclideanLin (gradient f x) := by
  rw [steinDiff_def, weightedGradL_def, weightedGradL_def, gradient_mul_eq hf hq,
    map_add, map_smul, map_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hq0, one_smul]

/-- **Scoring rule formula for weighted gradient (Section 6.1).**
`S(x, q_θ) = div_x(M ∇_x log q_θ)(x) + (1 / 2) * ‖M(x)^{1/2} ∇_x log q_θ(x)‖²` for `x ∈ X`. -/
theorem unifiedScoringRule_weightedGrad_eq {X : Set (EuclideanSpace ℝ (Fin p))} (hX : IsOpen X)
    (M_sqrt M : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (hM : ∀ z ∈ X, M z = M_sqrt z * M_sqrt z)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ X) (hq_pos : ∀ z ∈ X, 0 < q θ z)
    (hq_diff : ∀ z ∈ X, DifferentiableAt ℝ (q θ) z) :
    unifiedScoringRule (weightedGradL M_sqrt) (weightedDivLStar M_sqrt) scoreMatchingH x (q θ) =
      euclidDiv (fun z ↦ (M z).toEuclideanLin (gradient (fun w ↦ Real.log (q θ w)) z)) x +
        (1 / 2 : ℝ) * ‖(M_sqrt x).toEuclideanLin (gradient (fun w ↦ Real.log (q θ w)) x)‖ ^ 2 := by
  have hu_eq := fun z hz ↦ u_weightedGrad_eq M_sqrt (hq_pos z hz) (hq_diff z hz)
  have hV_nhds : (fun z ↦ (M_sqrt z).toEuclideanLin (yGrad scoreMatchingH z
      ((q θ z)⁻¹ • weightedGradL M_sqrt (q θ) z))) =ᶠ[𝓝 x]
      fun z ↦ -((M z).toEuclideanLin (gradient (fun w ↦ Real.log (q θ w)) z)) :=
    Filter.eventually_of_mem (hX.mem_nhds hx) fun z hz ↦ by
      dsimp only
      rw [yGrad_scoreMatchingH, map_neg, hu_eq z hz, ← toEuclideanLin_mul_apply, ← hM z hz]
  rw [unifiedScoringRule_def, weightedDivLStar_def, euclidDiv_congr_nhds hV_nhds,
    euclidDiv_neg (fun z ↦ (M z).toEuclideanLin (gradient (fun w ↦ Real.log (q θ w)) z)),
    neg_neg, yGrad_scoreMatchingH, inner_neg_left, real_inner_self_eq_norm_sq, scoreMatchingH_def,
    hu_eq x hx]; ring

/-- **Stein operator formula for weighted gradient (Section 6.1).**
`A_θ f(x) = div_x(M ∇_x f)(x) + ⟪M(x) ∇_x f(x), ∇_x log q_θ(x)⟫` for `x ∈ X`. -/
theorem steinOp_weightedGrad_eq {X : Set (EuclideanSpace ℝ (Fin p))} (hX : IsOpen X)
    (M_sqrt M : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (hM : ∀ z ∈ X, M z = M_sqrt z * M_sqrt z)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin p) → ℝ) {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ X)
    (hM_symm : (M_sqrt x).IsSymm) (hq_pos : ∀ z ∈ X, 0 < q θ z)
    (hq_diff : ∀ z ∈ X, DifferentiableAt ℝ (q θ) z) (hf_diff : ∀ z ∈ X, DifferentiableAt ℝ f z) :
    steinOp (weightedGradL M_sqrt) (weightedDivLStar M_sqrt) scoreMatchingH q θ f x =
      euclidDiv (fun z ↦ (M z).toEuclideanLin (gradient f z)) x +
        ⟪(M x).toEuclideanLin (gradient f x), gradient (fun w ↦ Real.log (q θ w)) x⟫_ℝ := by
  let u := fun z ↦ (q θ z)⁻¹ • weightedGradL M_sqrt (q θ) z
  have hHess_eq : ∀ z ∈ X, yHess scoreMatchingH z (u z) (steinDiff (weightedGradL M_sqrt) q θ f z) =
      -((M_sqrt z).toEuclideanLin (gradient f z)) := fun z hz ↦ by
    rw [yHess_scoreMatchingH_apply,
      steinDiff_weightedGrad_eq M_sqrt q θ f (hq_pos z hz).ne' (hf_diff z hz) (hq_diff z hz)]
  have hV_nhds : (fun z ↦ (M_sqrt z).toEuclideanLin
      (yHess scoreMatchingH z (u z) (steinDiff (weightedGradL M_sqrt) q θ f z))) =ᶠ[𝓝 x]
      fun z ↦ -((M z).toEuclideanLin (gradient f z)) :=
    Filter.eventually_of_mem (hX.mem_nhds hx) fun z hz ↦ by
      dsimp only
      rw [hHess_eq z hz, map_neg, ← toEuclideanLin_mul_apply, ← hM z hz]
  rw [steinOp_def, weightedDivLStar_def, euclidDiv_congr_nhds hV_nhds,
    euclidDiv_neg (fun z ↦ (M z).toEuclideanLin (gradient f z)), neg_neg, hHess_eq x hx,
    u_weightedGrad_eq M_sqrt (hq_pos x hx) (hq_diff x hx), inner_neg_left, sub_neg_eq_add,
    inner_toEuclideanLin_self_of_isSymm hM_symm, ← hM x hx]

/-- **Divergence formula for weighted gradient (Section 6.1).**
`D(q_{θ*} ‖ q_θ) = (1 / 2) * E_{θ*}[‖M(X)^{1/2} (∇_x log q_{θ*}(X) - ∇_x log q_θ(X))‖²]`. -/
theorem scoringDivergence_weightedGrad_eq {X : Set (EuclideanSpace ℝ (Fin p))} (hX : IsOpen X)
    (M_sqrt : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ}
    {domL : Set (EuclideanSpace ℝ (Fin p) → ℝ)}
    {domLStar : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))}
    (hq_pos : ∀ ϑ ∈ Θ, ∀ z ∈ X, 0 < q ϑ z)
    (hAdj : IsAdjointPair (volume.restrict X) domL (weightedGradL M_sqrt)
      domLStar (weightedDivLStar M_sqrt))
    (hReg : HasScoringRuleRegularity (volume.restrict X) Θ q Set.univ domL
      (weightedGradL M_sqrt) domLStar (weightedDivLStar M_sqrt) scoreMatchingH)
    {θStar θ : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) (hθ : θ ∈ Θ)
    (hqStar_diff : ∀ z ∈ X, DifferentiableAt ℝ (q θStar) z)
    (hq_diff : ∀ z ∈ X, DifferentiableAt ℝ (q θ) z) : scoringDivergence (volume.restrict X)
      (unifiedScoringRule (weightedGradL M_sqrt) (weightedDivLStar M_sqrt) scoreMatchingH)
      (q θStar) (q θ) = (1 / 2 : ℝ) * densityExpect (volume.restrict X) (q θStar) fun x ↦
        ‖(M_sqrt x).toEuclideanLin (gradient (fun z ↦ Real.log (q θStar z)) x -
            gradient (fun z ↦ Real.log (q θ z)) x)‖ ^ 2 := by
  let μ := volume.restrict X; let u := fun ϑ z ↦ (q ϑ z)⁻¹ • weightedGradL M_sqrt (q ϑ) z
  let V := fun ϑ z ↦ yGrad scoreMatchingH z (u ϑ z)
  obtain ⟨hqDom, _, h1Int, hVDom, h3Int, h4Int, h5Int⟩ := hReg
  have hInner_ae : ∀ ϑ, (fun z ↦ q θStar z * ⟪V ϑ z, u θStar z⟫_ℝ) =ᵐ[μ]
      fun z ↦ ⟪V ϑ z, weightedGradL M_sqrt (q θStar) z⟫_ℝ := fun ϑ ↦
    (ae_restrict_mem hX.measurableSet).mono fun z hz ↦ by
      dsimp only [u]; rw [← real_inner_smul_right, smul_smul,
        mul_inv_cancel₀ (hq_pos θStar hθStar z hz).ne', one_smul]
  have hrule : ∀ ϑ ∈ Θ, densityExpect μ (q θStar)
      (fun x ↦ unifiedScoringRule (weightedGradL M_sqrt) (weightedDivLStar M_sqrt)
        scoreMatchingH x (q ϑ)) = (∫ x, q θStar x * scoreMatchingH x (u ϑ x) ∂μ) +
        (∫ x, q θStar x * ⟪V ϑ x, u θStar x⟫_ℝ ∂μ) - (∫ x, q θStar x * ⟪V ϑ x, u ϑ x⟫_ℝ ∂μ) :=
    fun ϑ hϑ ↦ by
      simp only [densityExpect_def, unifiedScoringRule_def, mul_sub, mul_add]
      erw [integral_sub ((h1Int ϑ hϑ θStar hθStar).add (h3Int ϑ hϑ θStar hθStar))
        (h4Int ϑ hϑ θStar hθStar), integral_add (h1Int ϑ hϑ θStar hθStar) (h3Int ϑ hϑ θStar hθStar)]
      rw [hAdj (q θStar) (hqDom θStar hθStar) (V ϑ) (hVDom ϑ hϑ) (h3Int ϑ hϑ θStar hθStar)
        ((h5Int ϑ hϑ θStar hθStar).congr (hInner_ae ϑ)), integral_congr_ae (hInner_ae ϑ).symm]
  have hae : (fun x ↦ q θStar x * ((1 / 2 : ℝ) * ‖(M_sqrt x).toEuclideanLin
      (gradient (fun z ↦ Real.log (q θStar z)) x -
        gradient (fun z ↦ Real.log (q θ z)) x)‖ ^ 2)) =ᵐ[μ]
      fun x ↦ (q θStar x * scoreMatchingH x (u θ x) - q θStar x * scoreMatchingH x (u θStar x)) -
        (q θStar x * ⟪V θ x, u θ x⟫_ℝ - q θStar x * ⟪V θ x, u θStar x⟫_ℝ) :=
    (ae_restrict_mem hX.measurableSet).mono fun x hx ↦ by
      dsimp only [V]
      rw [map_sub, ← u_weightedGrad_eq M_sqrt (hq_pos θ hθ x hx) (hq_diff x hx),
        ← u_weightedGrad_eq M_sqrt (hq_pos θStar hθStar x hx) (hqStar_diff x hx),
        ← scoreMatchingH_bregman x (u θ x) (u θStar x), inner_sub_right]; ring
  rw [← densityExpect_const_mul μ (q θStar) (1 / 2 : ℝ), scoringDivergence_def,
    hrule θ hθ, hrule θStar hθStar, densityExpect_def, integral_congr_ae hae]
  erw [integral_sub ((h1Int θ hθ θStar hθStar).sub (h1Int θStar hθStar θStar hθStar))
    ((h4Int θ hθ θStar hθStar).sub (h5Int θ hθ θStar hθStar)),
    integral_sub (h1Int θ hθ θStar hθStar) (h1Int θStar hθStar θStar hθStar),
    integral_sub (h4Int θ hθ θStar hθStar) (h5Int θ hθ θStar hθStar)]; ring

/-- **Dirichlet form formula for weighted gradient (Section 6.1).**
`E_θ(f, g) = E_θ[⟪M(X) ∇_x f(X), ∇_x g(X)⟫]` on `volume.restrict X`. -/
theorem dirichletForm_weightedGrad_eq {X : Set (EuclideanSpace ℝ (Fin p))} (hX : IsOpen X)
    (M_sqrt M : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (hM : ∀ z ∈ X, M z = M_sqrt z * M_sqrt z) (hM_symm : ∀ z ∈ X, (M_sqrt z).IsSymm)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin p) → ℝ) (hq_pos : ∀ z ∈ X, 0 < q θ z)
    (hq_diff : ∀ z ∈ X, DifferentiableAt ℝ (q θ) z) (hf_diff : ∀ z ∈ X, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ X, DifferentiableAt ℝ g z) :
    dirichletForm (volume.restrict X) (weightedGradL M_sqrt) scoreMatchingH q θ f g =
      densityExpect (volume.restrict X) (q θ) fun x ↦
        ⟪(M x).toEuclideanLin (gradient f x), gradient g x⟫_ℝ := by
  rw [dirichletForm_def, ← densityExpect_neg]
  refine densityExpect_congr_ae ((ae_restrict_mem hX.measurableSet).mono fun x hx ↦ ?_)
  dsimp only
  rw [yHess_scoreMatchingH_apply,
    steinDiff_weightedGrad_eq M_sqrt q θ f (hq_pos x hx).ne' (hf_diff x hx) (hq_diff x hx),
    steinDiff_weightedGrad_eq M_sqrt q θ g (hq_pos x hx).ne' (hg_diff x hx) (hq_diff x hx),
    inner_neg_left, neg_neg, inner_toEuclideanLin_self_of_isSymm (hM_symm x hx), ← hM x hx]

/-- **Proposition.**
For a connected open set `X ⊆ ℝ^p` and symmetric positive-definite `M(x)^{1/2}`, `weightedGradL`
satisfies `HasDKernel` on `(X, volume.restrict X)`. -/
theorem hasDKernel_weightedGrad {X : Set (EuclideanSpace ℝ (Fin p))}
    (hX_open : IsOpen X) (hX_conn : IsPreconnected X)
    (M_sqrt : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (hM_pos : ∀ x ∈ X, (M_sqrt x).PosDef) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ}
    {domL : Set (EuclideanSpace ℝ (Fin p) → ℝ)}
    (hq_pos : ∀ θ ∈ Θ, ∀ x ∈ X, 0 < q θ x) (hq_cd : ∀ θ ∈ Θ, ContDiffOn ℝ 1 (q θ) X)
    (hDom_cd : ∀ f ∈ domL, ContDiffOn ℝ 1 f X) :
    HasDKernel (volume.restrict X) Θ q domL (weightedGradL M_sqrt) := by
  intro θ hθ f _ hfDom
  have hX : ∀ᵐ x ∂(volume.restrict X), x ∈ X := ae_restrict_mem hX_open.measurableSet
  have hq_diff : ∀ x ∈ X, DifferentiableAt ℝ (q θ) x := fun x hx ↦
    ((hq_cd θ hθ).differentiableOn one_ne_zero).differentiableAt (hX_open.mem_nhds hx)
  have hf_cd : ContDiffOn ℝ 1 f X :=
    ((hDom_cd _ hfDom).div (hq_cd θ hθ) fun z hz ↦ (hq_pos θ hθ z hz).ne').congr
      fun z hz ↦ (mul_div_cancel_right₀ (f z) (hq_pos θ hθ z hz).ne').symm
  have hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x := fun x hx ↦
    (hf_cd.differentiableOn one_ne_zero).differentiableAt (hX_open.mem_nhds hx)
  refine ⟨fun hD0 ↦ ?_, fun ⟨c, hfc⟩ ↦ ?_⟩
  · have hgrad_zero : Set.EqOn (gradient f) 0 X := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hX_open
        (continuousOn_gradient_of_contDiffOn hX_open hf_cd) continuousOn_const
      filter_upwards [hD0, hX] with x hxD hxX
      exact toEuclideanLin_injective_of_posDef (hM_pos x hxX) (by
        rw [← steinDiff_weightedGrad_eq M_sqrt q θ f (hq_pos θ hθ x hxX).ne'
          (hf_diff x hxX) (hq_diff x hxX), hxD, Pi.zero_apply, map_zero])
    obtain ⟨c, hc⟩ := hX_open.exists_is_const_of_fderiv_eq_zero hX_conn
      (hf_cd.differentiableOn one_ne_zero)
      (fun x hx ↦ by rw [← toDual_gradient, hgrad_zero hx, Pi.zero_apply, map_zero, Pi.zero_apply])
    exact ⟨c, hX.mono hc⟩
  · have hf_const := Measure.eqOn_open_of_ae_eq (μ := volume)
      hfc hX_open hf_cd.continuousOn continuousOn_const
    refine hX.mono fun x hx ↦ ?_
    rw [steinDiff_weightedGrad_eq M_sqrt q θ f (hq_pos θ hθ x hx).ne' (hf_diff x hx) (hq_diff x hx),
      gradient_congr_nhds (Filter.eventually_of_mem (hX_open.mem_nhds hx) fun z hz ↦ hf_const hz)]
    simp [gradient]

private lemma steinDiff_comp_weightedGrad_eq {X : Set (E p)} (hX_open : IsOpen X)
    (M_sqrt : E p → Matrix (Fin p) (Fin p) ℝ) (q : E d → E p → ℝ) (θStar θ : E d)
    {Ψ : ℝ → ℝ} (hΨ_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ Ψ t)
    (hq_pos : ∀ z ∈ X, 0 < q θ z) (hqStar_pos : ∀ z ∈ X, 0 < q θStar z)
    (hq_diff : ∀ z ∈ X, DifferentiableAt ℝ (q θ) z)
    (hqStar_diff : ∀ z ∈ X, DifferentiableAt ℝ (q θStar) z) {z : E p} (hz : z ∈ X) :
    steinDiff (weightedGradL M_sqrt) q θ (fun x ↦ Ψ (q θStar x / q θ x)) z =
      (deriv Ψ (q θStar z / q θ z) * (q θStar z / q θ z)) •
        ((q θStar z)⁻¹ • weightedGradL M_sqrt (q θStar) z -
          (q θ z)⁻¹ • weightedGradL M_sqrt (q θ) z) := by
  have hp1 := (hq_pos z hz).ne'; have hp2 := (hqStar_pos z hz).ne'
  let gLog := fun w ↦ Real.log (q θStar w) - Real.log (q θ w)
  have hgLog_diff := ((hqStar_diff z hz).log hp2).sub ((hq_diff z hz).log hp1)
  have hnhds : (fun x ↦ Ψ (q θStar x / q θ x)) =ᶠ[𝓝 z] fun w ↦ Ψ (Real.exp (gLog w)) :=
    Filter.eventually_of_mem (hX_open.mem_nhds hz) fun w hw ↦ by
      dsimp only [gLog]
      rw [← Real.log_div (hqStar_pos w hw).ne' (hq_pos w hw).ne',
        Real.exp_log (div_pos (hqStar_pos w hw) (hq_pos w hw))]
  have hexp_eq : Real.exp (gLog z) = q θStar z / q θ z := by
    dsimp only [gLog]
    rw [← Real.log_div hp2 hp1, Real.exp_log (div_pos (hqStar_pos z hz) (hq_pos z hz))]
  have hderiv_comp := ((hexp_eq ▸ (hΨ_diff _ (div_pos (hqStar_pos z hz) (hq_pos z hz))).hasDerivAt :
    HasDerivAt Ψ (deriv Ψ (q θStar z / q θ z)) (Real.exp (gLog z))).comp (gLog z)
    (Real.hasDerivAt_exp (gLog z)))
  rw [hexp_eq] at hderiv_comp
  have hgrad_comp : gradient (fun w ↦ Ψ (Real.exp (gLog w))) z =
      (deriv Ψ (q θStar z / q θ z) * (q θStar z / q θ z)) • gradient gLog z :=
    (HasDerivAt.comp_hasGradientAt (g := gLog) hderiv_comp hgLog_diff.hasGradientAt).gradient
  have hgrad_sub : gradient gLog z =
      gradient (fun x ↦ Real.log (q θStar x)) z - gradient (fun x ↦ Real.log (q θ x)) z :=
    TauCeti.gradient_sub ((hqStar_diff z hz).log hp2) ((hq_diff z hz).log hp1)
  rw [steinDiff_weightedGrad_eq M_sqrt q θ _ hp1
      (hnhds.differentiableAt_iff.mpr (hderiv_comp.differentiableAt.comp z hgLog_diff))
      (hq_diff z hz), gradient_congr_nhds hnhds, hgrad_comp, hgrad_sub, map_smul,
    u_weightedGrad_eq M_sqrt (hq_pos z hz) (hq_diff z hz),
    u_weightedGrad_eq M_sqrt (hqStar_pos z hz) (hqStar_diff z hz), ← map_sub]

/-- **Proposition.**
If `Ψ : ℝ → ℝ` satisfies `Ψ' > 0` on `(0, ∞)` and `Ψ(q_{θ*} / q_θ) ∈ F_θ` for all `θ*, θ ∈ Θ`,
and `h_{yy}` is negative definite on `Y`, then `(A_θ, F_θ)` is a Stein pair. -/
theorem isSteinPair_weightedGrad_of_comp_mem {X : Set (EuclideanSpace ℝ (Fin p))}
    (hX_open : IsOpen X) (hX_conn : IsPreconnected X)
    (M_sqrt : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (hM_pos : ∀ x ∈ X, (M_sqrt x).PosDef)
    {Y : Set (EuclideanSpace ℝ (Fin p))} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ}
    {domL : Set (EuclideanSpace ℝ (Fin p) → ℝ)}
    {domLStar : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))}
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ}
    (hq_meas : ∀ ϑ ∈ Θ, AEMeasurable (q ϑ) (volume.restrict X))
    (hq_pos : ∀ ϑ ∈ Θ, ∀ x ∈ X, 0 < q ϑ x) (hq_int : ∀ ϑ ∈ Θ, ∫ x in X, q ϑ x = 1)
    (hq_ident : ∀ ϑ ∈ Θ, ∀ ϑ' ∈ Θ, (q ϑ =ᵐ[volume.restrict X] q ϑ') ↔ ϑ = ϑ')
    (hq_cd : ∀ ϑ ∈ Θ, ContDiffOn ℝ 1 (q ϑ) X)
    (hAdj : IsAdjointPair (volume.restrict X) domL (weightedGradL M_sqrt)
      domLStar (weightedDivLStar M_sqrt))
    (hqDom : ∀ ϑ ∈ Θ, q ϑ ∈ domL)
    (huY : ∀ ϑ ∈ Θ, ∀ x ∈ X, (q ϑ x)⁻¹ • weightedGradL M_sqrt (q ϑ) x ∈ Y)
    (hNegDef : IsNegDef h Y) (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin p) → ℝ))
    (hClass : ∀ ϑ ∈ Θ, IsSteinClass (volume.restrict X) Θ q domL
      (weightedGradL M_sqrt) domLStar (weightedDivLStar M_sqrt) h ϑ (F ϑ))
    {Ψ : ℝ → ℝ} (hΨ_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ Ψ t)
    (hΨ_pos : ∀ t : ℝ, 0 < t → 0 < deriv Ψ t)
    (hCompMem : ∀ θStar ∈ Θ, ∀ ϑ ∈ Θ, (fun x ↦ Ψ (q θStar x / q ϑ x)) ∈ F ϑ)
    (hIntCross : ∀ θStar ∈ Θ, ∀ ϑ ∈ Θ, Integrable (fun x ↦
      ⟪yHess h x ((q ϑ x)⁻¹ • weightedGradL M_sqrt (q ϑ) x)
        (steinDiff (weightedGradL M_sqrt) q ϑ (fun z ↦ Ψ (q θStar z / q ϑ z)) x),
        weightedGradL M_sqrt (q θStar) x⟫_ℝ) (volume.restrict X))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) : IsSteinPair (volume.restrict X) Θ
      (weightedGradL M_sqrt) (weightedDivLStar M_sqrt) h q θ (F θ) := by
  let μ := volume.restrict X
  have hX : ∀ᵐ x ∂μ, x ∈ X := ae_restrict_mem hX_open.measurableSet
  intro θStar hθStar; refine ⟨fun hZero ↦ ?_, fun hEq f hf ↦ ?_⟩
  · let fComp := fun x ↦ Ψ (q θStar x / q θ x)
    let u := fun ϑ z ↦ (q ϑ z)⁻¹ • weightedGradL M_sqrt (q ϑ) z
    let V := fun z ↦ yHess h z (u θ z) (steinDiff (weightedGradL M_sqrt) q θ fComp z)
    have hqθ_diff : ∀ z ∈ X, DifferentiableAt ℝ (q θ) z := fun z hz ↦
      ((hq_cd θ hθ).differentiableOn one_ne_zero).differentiableAt (hX_open.mem_nhds hz)
    have hqStar_diff : ∀ z ∈ X, DifferentiableAt ℝ (q θStar) z := fun z hz ↦
      ((hq_cd θStar hθStar).differentiableOn one_ne_zero).differentiableAt (hX_open.mem_nhds hz)
    have hInnerStar : (fun z ↦ ⟪V z, weightedGradL M_sqrt (q θStar) z⟫_ℝ) =ᵐ[μ]
        fun z ↦ q θStar z * ⟪V z, u θStar z⟫_ℝ := hX.mono fun z hz ↦ by
      dsimp only [u]; rw [← real_inner_smul_right, smul_smul,
        mul_inv_cancel₀ (hq_pos θStar hθStar z hz).ne', one_smul]
    let Δ := fun z ↦ (deriv Ψ (q θStar z / q θ z) * (q θStar z / q θ z)) *
      (-⟪yHess h z (u θ z) (u θStar z - u θ z), u θStar z - u θ z⟫_ℝ)
    have hΔ_ae_eq : (fun z ↦ q θStar z * (-⟪V z, u θStar z - u θ z⟫_ℝ)) =ᵐ[μ]
        fun z ↦ q θStar z * Δ z := hX.mono fun z hz ↦ by
      have hV_eq : V z = (deriv Ψ (q θStar z / q θ z) * (q θStar z / q θ z)) •
          yHess h z (u θ z) (u θStar z - u θ z) := by
        dsimp only [V]
        rw [steinDiff_comp_weightedGrad_eq hX_open M_sqrt q θStar θ hΨ_diff (hq_pos θ hθ)
          (hq_pos θStar hθStar) hqθ_diff hqStar_diff hz, map_smul]
      dsimp only
      rw [hV_eq, inner_smul_left]; dsimp only [Δ]; simp only [conj_trivial]; ring
    have hInt1 := (hClass θ hθ).2.1 fComp (hCompMem θStar hθStar θ hθ) θStar hθStar
    have hInt2 := (hClass θ hθ).2.2 fComp (hCompMem θStar hθStar θ hθ) θStar hθStar
    have hInt_diff : Integrable (fun z ↦ q θStar z * (-⟪V z, u θStar z - u θ z⟫_ℝ)) μ :=
      (((hIntCross θStar hθStar θ hθ).congr hInnerStar).sub hInt2).neg.congr
        (Eventually.of_forall fun z ↦ by
          simp only [Pi.neg_apply, Pi.sub_apply]; dsimp only [V, u]
          rw [← mul_sub, ← inner_sub_right, ← neg_mul_eq_mul_neg])
    have hΔ_ae : Δ =ᵐ[μ] 0 := by
      refine (densityExpect_eq_zero_iff_of_nonneg_ae (hX.mono fun z hz ↦ hq_pos θStar hθStar z hz)
        (hInt_diff.congr hΔ_ae_eq)
        (hX.mono fun z hz ↦ mul_nonneg (mul_nonneg (hΨ_pos _ (div_pos (hq_pos θStar hθStar z hz)
            (hq_pos θ hθ z hz))).le (div_pos (hq_pos θStar hθStar z hz) (hq_pos θ hθ z hz)).le)
            (neg_nonneg.mpr ((hNegDef z (u θ z) (huY θ hθ z hz)).nonpos _)))).mp ?_
      rw [← neg_zero, ← hZero fComp (hCompMem θStar hθStar θ hθ), densityExpect_def,
        densityExpect_def, integral_congr_ae hΔ_ae_eq.symm]
      simp only [steinOp_def, mul_sub]
      rw [integral_sub hInt1 hInt2, hAdj (q θStar) (hqDom θStar hθStar) V
          ((hClass θ hθ).1 (hCompMem θStar hθStar θ hθ)).2.2.1
          hInt1 (hIntCross θStar hθStar θ hθ), integral_congr_ae hInnerStar,
        ← integral_sub ((hIntCross θStar hθStar θ hθ).congr hInnerStar) hInt2, ← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only [V, u]; rw [inner_sub_right]; ring)
    let gLog := fun z ↦ Real.log (q θStar z / q θ z)
    have hgLog_cd : ContDiffOn ℝ 1 gLog X :=
      ((hq_cd θStar hθStar).div (hq_cd θ hθ) fun z hz ↦ (hq_pos θ hθ z hz).ne').log
        fun z hz ↦ (div_pos (hq_pos θStar hθStar z hz) (hq_pos θ hθ z hz)).ne'
    have hgLog_zero : Set.EqOn (gradient gLog) 0 X := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hX_open
        (continuousOn_gradient_of_contDiffOn hX_open hgLog_cd) continuousOn_const
      filter_upwards [hΔ_ae, hX] with z hzΔ hzX
      have hr_pos := div_pos (hq_pos θStar hθStar z hzX) (hq_pos θ hθ z hzX)
      have hu_eq : u θStar z - u θ z = (0 : E p) :=
        ((hNegDef z (u θ z) (huY θ hθ z hzX)).eq_zero_iff _).mp
          (by rw [Pi.zero_apply] at hzΔ
              rcases mul_eq_zero.mp hzΔ with h0 | h0
              · exact absurd h0 (mul_ne_zero (hΨ_pos _ hr_pos).ne' hr_pos.ne')
              · linarith)
      exact toEuclideanLin_injective_of_posDef (hM_pos z hzX) (by
        rw [gradient_congr_nhds (Filter.eventually_of_mem (hX_open.mem_nhds hzX) fun w hw ↦
            Real.log_div (hq_pos θStar hθStar w hw).ne' (hq_pos θ hθ w hw).ne'),
          show (fun w ↦ Real.log (q θStar w) - Real.log (q θ w)) =
            (fun w ↦ Real.log (q θStar w)) - (fun w ↦ Real.log (q θ w)) from rfl,
          TauCeti.gradient_sub ((hqStar_diff z hzX).log (hq_pos θStar hθStar z hzX).ne')
            ((hqθ_diff z hzX).log (hq_pos θ hθ z hzX).ne'),
          map_sub, ← u_weightedGrad_eq M_sqrt (hq_pos θ hθ z hzX) (hqθ_diff z hzX),
          ← u_weightedGrad_eq M_sqrt (hq_pos θStar hθStar z hzX) (hqStar_diff z hzX),
          hu_eq, Pi.zero_apply, map_zero])
    obtain ⟨c, hc⟩ := hX_open.exists_is_const_of_fderiv_eq_zero hX_conn
      (hgLog_cd.differentiableOn one_ne_zero)
      (fun z hz ↦ by rw [← toDual_gradient, hgLog_zero hz, Pi.zero_apply, map_zero, Pi.zero_apply])
    have hmul_eq : Set.EqOn (q θStar) (fun z ↦ Real.exp c * q θ z) X := fun z hz ↦
      (div_eq_iff (hq_pos θ hθ z hz).ne').mp (by
        rw [← hc z hz, Real.exp_log (div_pos (hq_pos θStar hθStar z hz) (hq_pos θ hθ z hz))])
    have hc_exp : Real.exp c = 1 := by
      have h1 := setIntegral_congr_fun (μ := volume) hX_open.measurableSet hmul_eq
      rw [hq_int θStar hθStar, integral_const_mul, hq_int θ hθ, mul_one] at h1; exact h1.symm
    refine (hq_ident θ hθ θStar hθStar).mp (hX.mono fun z hz ↦ ?_)
    have h : q θStar z = Real.exp c * q θ z := hmul_eq hz; rw [hc_exp, one_mul] at h; exact h.symm
  · subst hEq
    exact densityExpect_steinOp_eq_zero_ae θ (hq_meas θ hθ)
      (hX.mono fun z hz ↦ hq_pos θ hθ z hz) (hq_int θ hθ) hAdj (hqDom θ hθ) ((hClass θ hθ).1 hf)

end WeightedGradient


/-! ### Gamma Distribution Diffusion Score Matching Example (Section 6.1) -/

section GammaExample

/-- Gamma probability density `p_θ(x) = (θ^α / Γ(α)) x^{α - 1} exp(-x θ)` on `(0, ∞)`. -/
noncomputable def gammaDensity (α θ x : ℝ) : ℝ :=
  θ ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-x * θ)

@[simp, grind =] theorem gammaDensity_def (α θ x : ℝ) :
    gammaDensity α θ x = θ ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-x * θ) := rfl

/-- Positivity of `gammaDensity α θ x` for `α > 0`, `θ > 0`, and `x ∈ (0, ∞)`. -/
theorem gammaDensity_pos {α θ x : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    0 < gammaDensity α θ x := by
  rw [gammaDensity_def]; have hG := Real.Gamma_pos_of_pos hα; have hx0 : 0 < x := hx; positivity

/-- Normalization `∫ x in (0, ∞), gammaDensity α θ x = 1` for `α > 0` and `θ > 0`. -/
theorem gammaDensity_integral_eq_one {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∫ x in Set.Ioi (0 : ℝ), gammaDensity α θ x = 1 := by
  have hcong : Set.EqOn (gammaDensity α θ)
      (fun x ↦ (θ ^ α / Real.Gamma α) * (x ^ (α - 1) * Real.exp (-(θ * x))))
      (Set.Ioi (0 : ℝ)) := fun x _ ↦ by dsimp only; rw [gammaDensity_def]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcong, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hα hθ, one_div, Real.inv_rpow hθ.le]
  field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.rpow_pos_of_pos hθ α).ne']

/-- Positive half-line `{z : EuclideanSpace ℝ (Fin 1) | 0 < z 0}` for the Gamma model. -/
def gammaSet : Set (EuclideanSpace ℝ (Fin 1)) := {z | 0 < z 0}

/-- Diffusion weight square-root `M(z)^{1/2} = [[√(z_0)]]` for the Gamma model. -/
noncomputable def gammaMSqrt (z : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.sqrt (z 0)

/-- Parametric Gamma density model on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def gammaModel (α : ℝ) (ϑ z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gammaDensity α (ϑ 0) (z 0)

private noncomputable def e0 (x : ℝ) : E 1 := EuclideanSpace.single (0 : Fin 1) x

private noncomputable def gammaEquiv : E 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma gammaEquiv_mp : MeasurePreserving gammaEquiv :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma fin1_ext {u v : E 1} (h : u 0 = v 0) : u = v := by
  ext i; obtain rfl : i = 0 := Fin.eq_zero i; exact h

private lemma e0_inner_e0 (a b : ℝ) : ⟪e0 a, e0 b⟫_ℝ = a * b := by
  simp [e0, EuclideanSpace.inner_single_left, EuclideanSpace.single]

private lemma isOpen_gammaSet : IsOpen gammaSet :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

private lemma hasDerivAt_gammaDensity {α θ x : ℝ} (hx : 0 < x) :
    HasDerivAt (gammaDensity α θ) (((α - 1) / x - θ) * gammaDensity α θ x) x := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (α - 1)) ((α - 1) * x ^ (α - 2)) x := by
    simpa [show α - 1 - 1 = α - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * θ)) (-θ * Real.exp (-x * θ)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).neg.mul_const θ).exp
  refine ((hrpow.mul hexp).const_mul (θ ^ α / Real.Gamma α)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; rw [gammaDensity_def]; ring)
    |>.congr_deriv ?_
  rw [gammaDensity_def, show x ^ (α - 2) = x ^ (α - 1) / x by
    rw [show α - 2 = (α - 1) - 1 by ring, Real.rpow_sub hx, Real.rpow_one]]
  field_simp [hx.ne']; ring

private lemma partialDeriv_fin1_eq {g : ℝ → ℝ} {x g' : ℝ} (hg' : HasDerivAt g g' x) :
    partialDeriv (0 : Fin 1) (fun z : E 1 ↦ g (z 0)) (e0 x) = g' := by
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  rw [partialDeriv_def, show (fun z : E 1 ↦ g (z 0)) = g ∘ proj0 from rfl,
    (hg'.comp_hasFDerivAt (e0 x) proj0.hasFDerivAt).fderiv]
  simp [proj0, EuclideanSpace.single]

private lemma gradient_fin1_comp {f : ℝ → ℝ} {z : E 1} (hf : DifferentiableAt ℝ f (z 0)) :
    gradient (fun w : E 1 ↦ f (w 0)) z = e0 (deriv f (z 0)) := by
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  apply (InnerProductSpace.toDual ℝ (E 1)).injective
  rw [toDual_gradient, show (fun w : E 1 ↦ f (w 0)) = f ∘ proj0 from rfl,
    (hf.hasDerivAt.comp_hasFDerivAt z proj0.hasFDerivAt).fderiv]
  ext v; simp [proj0, e0, EuclideanSpace.single, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_left]

private lemma partialDeriv_log_gammaModel {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    {z : E 1} (hz : z ∈ gammaSet) :
    partialDeriv (0 : Fin 1) (fun ϑ ↦ Real.log (gammaModel α ϑ z)) (e0 θ) = α / θ - z 0 := by
  have hx : 0 < z 0 := hz; have hG := Real.Gamma_pos_of_pos hα
  let c₀ := Real.log (Real.Gamma α); let c₁ := (α - 1) * Real.log (z 0)
  let g := fun r : ℝ ↦ α * Real.log r - c₀ + c₁ - z 0 * r
  have hg' : HasDerivAt g (α / θ - z 0) θ :=
    ((((Real.hasDerivAt_log hθ.ne').const_mul α).sub_const c₀ |>.add_const c₁).sub
      ((hasDerivAt_id θ).const_mul (z 0))).congr_deriv (by simp [div_eq_mul_inv])
  have hev : (fun ϑ : E 1 ↦ Real.log (gammaModel α ϑ z)) =ᶠ[𝓝 (e0 θ)] fun ϑ ↦ g (ϑ 0) := by
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).mem_nhds
      (by simpa [e0, EuclideanSpace.single] using hθ)] with ϑ (hϑ : 0 < ϑ 0)
    dsimp only [gammaModel, gammaDensity, g, c₀, c₁]
    have h1 := Real.rpow_pos_of_pos hϑ α; have h2 := Real.rpow_pos_of_pos hx (α - 1)
    rw [Real.log_mul (mul_pos (div_pos h1 hG) h2).ne' (Real.exp_pos _).ne',
      Real.log_mul (div_pos h1 hG).ne' h2.ne', Real.log_div h1.ne' hG.ne',
      Real.log_rpow hϑ, Real.log_rpow hx, Real.log_exp]; ring
  rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def]; exact partialDeriv_fin1_eq hg'

/-- **Gamma distribution Stein operator formula (Section 6.1).**
For `M(x) = x` and `h(x, y) = -y² / 2`, the Gamma Stein operator acts as
`A_θ f(x) = (α - θ x) f'(x) + x f''(x)` for `x ∈ (0, ∞)`. -/
theorem gamma_steinOp_eq {α θ x : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hx : x ∈ Set.Ioi (0 : ℝ))
    {f : ℝ → ℝ} (hf1 : Differentiable ℝ f) (hf2 : DifferentiableAt ℝ (deriv f) x) :
    steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH
      (gammaModel α) (EuclideanSpace.single (0 : Fin 1) θ)
      (fun z ↦ f (z 0)) (EuclideanSpace.single (0 : Fin 1) x) =
      (α - θ * x) * deriv f x + x * deriv (deriv f) x := by
  let θVec := e0 θ; let xVec := e0 x; let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let M : E 1 → Matrix (Fin 1) (Fin 1) ℝ := fun z ↦ Matrix.of fun _ _ ↦ z 0
  have hx_mem : xVec ∈ gammaSet := by simpa [gammaSet, xVec, e0, EuclideanSpace.single] using hx
  have hM : ∀ z ∈ gammaSet, M z = gammaMSqrt z * gammaMSqrt z := fun z (hz : 0 < z 0) ↦ by
    ext i j; obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
    simp [M, gammaMSqrt, Matrix.mul_apply, Real.mul_self_sqrt hz.le]
  have hM_symm : (gammaMSqrt xVec).IsSymm := by
    ext i j; obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j; rfl
  change steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH
    (gammaModel α) θVec (fun w ↦ f (w 0)) xVec = _
  rw [steinOp_weightedGrad_eq isOpen_gammaSet gammaMSqrt M hM (gammaModel α) θVec
    (fun w ↦ f (w 0)) hx_mem hM_symm
    (fun z (hz : 0 < z 0) ↦ by
      simpa [gammaModel, θVec, e0, EuclideanSpace.single] using gammaDensity_pos hα hθ hz)
    (fun z (hz : 0 < z 0) ↦
      (hasDerivAt_gammaDensity hz).differentiableAt.comp z proj0.differentiableAt)
    (fun z _ ↦ (hf1 (z 0)).comp z proj0.differentiableAt)]
  have hMf : ∀ z : E 1, (M z).toEuclideanLin (gradient (fun w : E 1 ↦ f (w 0)) z) =
      e0 (z 0 * deriv f (z 0)) := fun z ↦ by
    rw [gradient_fin1_comp (hf1 (z 0))]; apply fin1_ext
    simp [M, e0, Matrix.toLpLin_apply, EuclideanSpace.single, mul_comm]
  let gProd : ℝ → ℝ := fun t ↦ t * deriv f t
  have hMf_eq : (fun z : E 1 ↦ (e0 (z 0 * deriv f (z 0))) 0) = fun z ↦ gProd (z 0) :=
    funext fun z ↦ by simp [e0, EuclideanSpace.single, gProd]
  have hdiv : euclidDiv (fun z ↦ (M z).toEuclideanLin
      (gradient (fun w : E 1 ↦ f (w 0)) z)) xVec = deriv f x + x * deriv (deriv f) x := by
    simp_rw [hMf, euclidDiv_def, Fin.sum_univ_one]
    rw [hMf_eq]; dsimp only [gProd]
    rw [partialDeriv_fin1_eq (g := fun t : ℝ ↦ t * deriv f t)
      ((hasDerivAt_id x).mul hf2.hasDerivAt)]
    simp
  have hxVec0 : xVec 0 = x := by simp [xVec, e0, EuclideanSpace.single]
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (gammaDensity α θ t)) ((α - 1) / x - θ) x := by
    have hpos := (gammaDensity_pos hα hθ hx).ne'
    refine ((hasDerivAt_gammaDensity hx).log hpos).congr_deriv ?_; field_simp [hpos]
  let gLog : ℝ → ℝ := fun t ↦ Real.log (gammaDensity α θ t)
  have hlog_eq : (fun z : E 1 ↦ Real.log (gammaModel α θVec z)) = fun z ↦ gLog (z 0) :=
    funext fun z ↦ by simp [gammaModel, θVec, e0, EuclideanSpace.single, gLog]
  rw [hdiv, hMf xVec, hxVec0, hlog_eq, gradient_fin1_comp (hxVec0 ▸ hd_log.differentiableAt),
    hxVec0, hd_log.deriv, e0_inner_e0]; field_simp [(hx : 0 < x).ne']; ring

private lemma gamma_steinOp_affine_eq {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (c₀ c₁ : ℝ)
    {z : E 1} (hz : z ∈ gammaSet) {φ : E 1 → ℝ} (hφ : φ =ᶠ[𝓝 z] fun w : E 1 ↦ c₀ + c₁ * w 0) :
    steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH
      (gammaModel α) (e0 θ) φ z = (α - θ * z 0) * c₁ := by
  let θVec := e0 θ; let fAff := fun t : ℝ ↦ c₀ + c₁ * t
  have hderiv_aff : deriv fAff = fun _ ↦ c₁ := funext fun t ↦ by dsimp only [fAff]; simp
  have hdf_nhds : steinDiff (weightedGradL gammaMSqrt) (gammaModel α) θVec φ =ᶠ[𝓝 z]
      steinDiff (weightedGradL gammaMSqrt) (gammaModel α) θVec (fun w ↦ fAff (w 0)) := by
    filter_upwards [isOpen_gammaSet.mem_nhds hz, hφ.eventuallyEq_nhds] with w _ hfw
    have hmul : (fun u ↦ φ u * gammaModel α θVec u) =ᶠ[𝓝 w]
        fun u ↦ fAff (u 0) * gammaModel α θVec u := hfw.mono fun u hu ↦ by simp [fAff, hu]
    simp only [steinDiff_def, weightedGradL_def, gradient_congr_nhds hmul, hfw.self_of_nhds, fAff]
  rw [steinOp_def, weightedDivLStar_def]
  rw [euclidDiv_congr_nhds (hdf_nhds.mono fun w hw ↦
      congrArg (fun v ↦ (Matrix.toEuclideanLin (gammaMSqrt w))
        (yHess scoreMatchingH w ((gammaModel α θVec w)⁻¹ •
          weightedGradL gammaMSqrt (gammaModel α θVec) w) v)) hw),
    hdf_nhds.self_of_nhds, ← weightedDivLStar_def, ← steinOp_def]
  conv_lhs => rw [fin1_ext (by simp [e0, EuclideanSpace.single] : z 0 = (e0 (z 0)) 0)]
  change steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH
    (gammaModel α) (EuclideanSpace.single (0 : Fin 1) θ)
    (fun w ↦ fAff (w 0)) (EuclideanSpace.single (0 : Fin 1) (z 0)) = _
  rw [gamma_steinOp_eq hα hθ hz (f := fAff)
      (fun t ↦ (differentiableAt_const c₀).add (differentiableAt_id.const_mul c₁))
      (hderiv_aff ▸ differentiableAt_const c₁), hderiv_aff, deriv_const, mul_zero, add_zero]

/-- **Action of the Gamma Stein operator on the Fisher score (Section 6.1).**
`A_θ (∂_θ log p_θ)(x) = -θ ∂_θ log p_θ(x)` for `x ∈ (0, ∞)`. -/
theorem gamma_steinOp_fisherScore_eq {α θ x : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (hx : x ∈ Set.Ioi (0 : ℝ)) :
    let θVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) θ
    let xVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) x
    steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH
      (gammaModel α) θVec
      (fun z ↦ partialDeriv 0 (fun ϑ ↦ Real.log (gammaModel α ϑ z)) θVec) xVec =
      -θ * partialDeriv 0 (fun ϑ ↦ Real.log (gammaModel α ϑ xVec)) θVec := by
  intro θVec xVec
  have hx_mem : xVec ∈ gammaSet := by simpa [gammaSet, xVec, EuclideanSpace.single] using hx
  change steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH
    (gammaModel α) (e0 θ)
    (fun z ↦ partialDeriv 0 (fun ϑ ↦ Real.log (gammaModel α ϑ z)) (e0 θ)) xVec =
    -θ * partialDeriv 0 (fun ϑ ↦ Real.log (gammaModel α ϑ xVec)) (e0 θ)
  rw [gamma_steinOp_affine_eq hα hθ (α / θ) (-1) hx_mem
      (Filter.eventually_of_mem (isOpen_gammaSet.mem_nhds hx_mem) fun z hz ↦ by
        rw [partialDeriv_log_gammaModel hα hθ hz]; ring), partialDeriv_log_gammaModel hα hθ hx_mem]
  simp only [xVec, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]; field_simp [hθ.ne']

private lemma integrableOn_rpow_one_add_pow_exp {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * (1 + t) ^ m * Real.exp (-a * t))
      (Set.Ioi (0 : ℝ)) volume := by
  have hterm : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ (α + (k : ℝ) - 1) * Real.exp (-a * t))
      (Set.Ioi (0 : ℝ)) volume := fun k ↦ by
    have hconv : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (α + (k : ℝ) - 1))
        (Set.Ioi (0 : ℝ)) volume := Real.GammaIntegral_convergent (by positivity : 0 < α + (k : ℝ))
    have hscale := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (α + (k : ℝ) - 1)) 0 ha).mpr (by simpa using hconv)
    refine (hscale.const_mul (a ^ (α + (k : ℝ) - 1))⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.mul_rpow ha.le ht.le]; field_simp [(Real.rpow_pos_of_pos ha _).ne']
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * (t ^ (α + (k : ℝ) - 1) * Real.exp (-a * t)))
      (Set.Ioi (0 : ℝ)) volume := by
    induction Finset.range (m + 1) using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (((hterm k).const_mul _).add ih).congr (Eventually.of_forall fun _ ↦ rfl)
  refine hsum.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [add_comm 1 t, add_pow t 1 m, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, show α + (k : ℝ) - 1 = (α - 1) + (k : ℝ) by ring,
    Real.rpow_add ht, Real.rpow_natCast]; ring

private lemma integrableOn_gamma_moment {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ gammaDensity α θ t * t ^ k) (Set.Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_rpow_one_add_pow_exp hα hθ k).const_mul (θ ^ α / Real.Gamma α)).mono'
    (by change Measurable fun t : ℝ ↦
        (θ ^ α / Real.Gamma α * t ^ (α - 1) * Real.exp (-t * θ)) * t ^ k
        fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hG := Real.Gamma_pos_of_pos hα
  have hpow := pow_le_pow_left₀ ht.le (by linarith : t ≤ 1 + t) k
  have hnn := mul_nonneg (gammaDensity_pos hα hθ ht).le (pow_nonneg ht.le k)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, gammaDensity_def, show -t * θ = -θ * t by ring,
    show (θ ^ α / Real.Gamma α) * t ^ (α - 1) * Real.exp (-θ * t) * t ^ k =
      (θ ^ α / Real.Gamma α) * (t ^ (α - 1) * t ^ k * Real.exp (-θ * t)) by ring]
  gcongr

private lemma gamma_integrable_poly {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    Integrable (fun z : E 1 ↦ gammaModel α (e0 θ) z *
      (a₀ + a₁ * z 0 + a₂ * (z 0) ^ 2 + a₃ * (z 0) ^ 3 + a₄ * (z 0) ^ 4))
      (volume.restrict gammaSet) := by
  have hIoi : Integrable (fun t : ℝ ↦
      gammaDensity α θ t * (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h0 := (integrableOn_gamma_moment hα hθ 0).const_mul a₀
    have h1 := (integrableOn_gamma_moment hα hθ 1).const_mul a₁
    have h2 := (integrableOn_gamma_moment hα hθ 2).const_mul a₂
    have h3 := (integrableOn_gamma_moment hα hθ 3).const_mul a₃
    have h4 := (integrableOn_gamma_moment hα hθ 4).const_mul a₄
    exact ((((h0.add h1).add h2).add h3).add h4).congr
      (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; ring)
  change Integrable _ (volume.restrict gammaSet)
  rw [show gammaSet = gammaEquiv ⁻¹' Set.Ioi (0 : ℝ) from rfl]
  exact ((gammaEquiv_mp.integrableOn_comp_preimage gammaEquiv.measurableEmbedding).mpr hIoi).congr
    (Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_apply, gammaModel]
      rw [show gammaEquiv x = x 0 from rfl]; simp [e0, EuclideanSpace.single])

private lemma gamma_moment_one {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∫ t in Set.Ioi (0 : ℝ), gammaDensity α θ t * t = α / θ := by
  have hcong : Set.EqOn (fun t ↦ gammaDensity α θ t * t)
      (fun t ↦ (θ ^ α / Real.Gamma α) * (t ^ (α + 1 - 1) * Real.exp (-(θ * t))))
      (Set.Ioi (0 : ℝ)) := fun t (ht : 0 < t) ↦ by
    dsimp only; rw [gammaDensity_def, show α + 1 - 1 = (α - 1) + 1 by ring,
      Real.rpow_add ht, Real.rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcong, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < α + 1) hθ,
    Real.Gamma_add_one hα.ne', one_div, Real.inv_rpow hθ.le, Real.rpow_add hθ, Real.rpow_one]
  field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.rpow_pos_of_pos hθ α).ne', hθ.ne']

/-- **Stein score property for the Gamma distribution (Section 6.1).**
For the Gamma distribution with shape `α > 0` and rate `θ > 0` on `gammaSet = {z | 0 < z 0}`,
`ψ_θ(x) = θ⁻¹ ∂_θ log p_θ(x)` satisfies `IsSteinScore` for any operator domains `domL`, `domLStar`
containing `ψ_θ * p_θ` and `-M(·)^{1/2} ∇_x ψ_θ`, respectively. -/
theorem gamma_isSteinScore {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    {domL : Set (EuclideanSpace ℝ (Fin 1) → ℝ)}
    {domLStar : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))}
    (hDomL : (fun z : EuclideanSpace ℝ (Fin 1) ↦
      (θ⁻¹ * partialDeriv 0 (fun ϑ ↦ Real.log (gammaModel α ϑ z))
        (EuclideanSpace.single (0 : Fin 1) θ)) *
      gammaModel α (EuclideanSpace.single (0 : Fin 1) θ) z) ∈ domL)
    (hDomLStar : (fun z : EuclideanSpace ℝ (Fin 1) ↦
      EuclideanSpace.single (0 : Fin 1) (θ⁻¹ * Real.sqrt (z 0))) ∈ domLStar) :
    let θVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) θ
    IsSteinScore (volume.restrict gammaSet) (gammaModel α)
      domL (weightedGradL gammaMSqrt) domLStar (weightedDivLStar gammaMSqrt)
      scoreMatchingH θVec 0
      (fun z ↦ θ⁻¹ * partialDeriv 0 (fun ϑ ↦ Real.log (gammaModel α ϑ z)) θVec) := by
  intro θVec; let μ : Measure (E 1) := volume.restrict gammaSet; let pθ := gammaModel α θVec
  let ψ := fun z ↦ θ⁻¹ * partialDeriv 0 (fun ϑ ↦ Real.log (gammaModel α ϑ z)) θVec
  let df := steinDiff (weightedGradL gammaMSqrt) (gammaModel α) θVec ψ
  let V := fun z ↦ yHess scoreMatchingH z ((pθ z)⁻¹ • weightedGradL gammaMSqrt pθ z) (df z)
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hX : ∀ᵐ z ∂μ, z ∈ gammaSet := ae_restrict_mem isOpen_gammaSet.measurableSet
  have hpθ_meas : Measurable pθ := by
    change Measurable fun z : E 1 ↦ θ ^ α / Real.Gamma α * (z 0) ^ (α - 1) * Real.exp (-(z 0) * θ)
    fun_prop
  have hpθ_nn : 0 ≤ᵐ[μ] pθ := hX.mono fun z hz ↦ (gammaDensity_pos hα hθ hz).le
  have hpθ_int : ∫ z, pθ z ∂μ = 1 := by
    have h1 : ∫ z in gammaSet, pθ z = ∫ z in gammaSet, gammaDensity α θ (gammaEquiv z) :=
      setIntegral_congr_fun isOpen_gammaSet.measurableSet fun z _ ↦ by
        change gammaDensity α (θVec 0) (z 0) = gammaDensity α θ (gammaEquiv z)
        simp [θVec, EuclideanSpace.single]; rfl
    change ∫ z in gammaSet, pθ z = 1
    rw [h1, show gammaSet = gammaEquiv ⁻¹' Set.Ioi (0 : ℝ) from rfl,
      gammaEquiv_mp.setIntegral_preimage_emb gammaEquiv.measurableEmbedding
        (gammaDensity α θ) (Set.Ioi (0 : ℝ)), gammaDensity_integral_eq_one hα hθ]
  have := isProbabilityMeasure_modelMeasure hpθ_meas.aemeasurable hpθ_nn hpθ_int
  have hmemLp_poly : ∀ a₀ a₁ a₂ : ℝ,
      MemLp (fun z : E 1 ↦ a₀ + a₁ * z 0 + a₂ * (z 0) ^ 2) 2 (modelMeasure μ pθ) :=
    fun a₀ a₁ a₂ ↦ by
      rw [memLp_two_iff_integrable_sq (by fun_prop), modelMeasure_def,
        TauCeti.Probability.integrable_withDensity_ofReal_iff hpθ_meas.aemeasurable hpθ_nn]
      exact (gamma_integrable_poly hα hθ (a₀ ^ 2) (2 * a₀ * a₁)
        (a₁ ^ 2 + 2 * a₀ * a₂) (2 * a₁ * a₂) (a₂ ^ 2)).congr
        (Eventually.of_forall fun z ↦ by
          dsimp only [pθ, θVec]; rw [show (EuclideanSpace.single (0 : Fin 1) θ) = e0 θ from rfl]
          simp only [smul_eq_mul]; ring)
  have hψ_on : ∀ z ∈ gammaSet, ψ z = α / θ ^ 2 - θ⁻¹ * z 0 := fun z hz ↦ by
    change θ⁻¹ * partialDeriv 0 (fun ϑ ↦ Real.log (gammaModel α ϑ z)) (e0 θ) = _
    rw [partialDeriv_log_gammaModel hα hθ hz]; ring
  have hdf_on : ∀ z ∈ gammaSet, df z = e0 (-θ⁻¹ * Real.sqrt (z 0)) := fun z hz ↦ by
    have hnhds : ψ =ᶠ[𝓝 z] fun w : E 1 ↦ α / θ ^ 2 - θ⁻¹ * w 0 :=
      Filter.eventually_of_mem (isOpen_gammaSet.mem_nhds hz) fun w hw ↦ hψ_on w hw
    have hfd : HasFDerivAt (fun w : E 1 ↦ (α / θ ^ 2 : ℝ) - θ⁻¹ * proj0 w)
        (-(θ⁻¹ • (proj0 : E 1 →L[ℝ] ℝ))) z := ((hasFDerivAt_const (α / θ ^ 2 : ℝ) z).sub
        (proj0.hasFDerivAt.const_mul θ⁻¹)).congr_fderiv (by ext v; simp)
    have hgrad : gradient ψ z = e0 (-θ⁻¹) := by
      apply (InnerProductSpace.toDual ℝ (E 1)).injective; rw [toDual_gradient, hnhds.fderiv_eq]
      change fderiv ℝ (fun w : E 1 ↦ (α / θ ^ 2 : ℝ) - θ⁻¹ * proj0 w) z = _
      rw [hfd.fderiv]; ext v; simp [proj0, e0, EuclideanSpace.single,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    dsimp only [df]
    rw [steinDiff_weightedGrad_eq gammaMSqrt (gammaModel α) θVec ψ (gammaDensity_pos hα hθ hz).ne'
      ((hfd.differentiableAt : DifferentiableAt ℝ (fun w : E 1 ↦ α / θ ^ 2 - θ⁻¹ * w 0)
        z).congr_of_eventuallyEq hnhds)
      ((hasDerivAt_gammaDensity hz).differentiableAt.comp z proj0.differentiableAt), hgrad]
    apply fin1_ext; simp [gammaMSqrt, e0, Matrix.toLpLin_apply, EuclideanSpace.single, mul_comm]
  have hV_all : V = fun z : E 1 ↦ e0 (θ⁻¹ * Real.sqrt (z 0)) := by
    refine funext fun z ↦ fin1_ext ?_; simp only [V, yHess_scoreMatchingH_apply]
    by_cases hz : z ∈ gammaSet
    · rw [hdf_on z hz]; simp [e0, EuclideanSpace.single]
    · simp [df, steinDiff_def, weightedGradL_def, gammaMSqrt, e0,
        Real.sqrt_eq_zero_of_nonpos (not_lt.mp hz), Matrix.mulVec, dotProduct]
  refine ⟨⟨?_, hDomL, ?_, ?_, ?_, ?_⟩, hX.mono fun z hz ↦ ?_, ?_⟩
  · change MemLp ψ 2 (modelMeasure μ pθ)
    exact (hmemLp_poly (α / θ ^ 2) (-θ⁻¹) 0).ae_eq
      ((withDensity_absolutelyContinuous μ _).ae_eq (hX.mono fun z hz ↦ by rw [hψ_on z hz]; ring))
  · change V ∈ domLStar; rw [hV_all]; exact hDomLStar
  · change MemLp (weightedDivLStar gammaMSqrt V) 2 (modelMeasure μ pθ); rw [hV_all]
    refine (memLp_const (-θ⁻¹)).ae_eq ((withDensity_absolutelyContinuous μ _).ae_eq
      (hX.mono fun z hz ↦ ?_))
    have hnhds : (fun w ↦ (gammaMSqrt w).toEuclideanLin (e0 (θ⁻¹ * Real.sqrt (w 0)))) =ᶠ[𝓝 z]
        fun w ↦ e0 (θ⁻¹ * w 0) :=
      Filter.eventually_of_mem (isOpen_gammaSet.mem_nhds hz) fun w (hw : 0 < w 0) ↦ by
        apply fin1_ext
        simp only [gammaMSqrt, e0, Fin.isValue, Matrix.ofLp_toLpLin, PiLp.ofLp_single,
          Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_mul, Pi.smul_apply,
          Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_mul,
          MulOpposite.unop_op, Matrix.of_apply, PiLp.single_eq_same, EuclideanSpace.single]
        rw [mul_left_comm, Real.mul_self_sqrt hw.le, mul_comm]
    rw [weightedDivLStar_def, euclidDiv_congr_nhds hnhds, euclidDiv_def, Fin.sum_univ_one,
      show (fun w : E 1 ↦ (e0 (θ⁻¹ * w 0)) 0) = fun w ↦ θ⁻¹ * w 0 from
        funext fun w ↦ by simp [e0, EuclideanSpace.single],
      fin1_ext (by simp [e0, EuclideanSpace.single] : z 0 = (e0 (z 0)) 0),
      partialDeriv_fin1_eq (by simpa using (hasDerivAt_id (z 0)).const_mul θ⁻¹)]
  · change MemLp (fun z ↦ ⟪V z, (pθ z)⁻¹ • weightedGradL gammaMSqrt pθ z⟫_ℝ) 2
      (modelMeasure μ pθ); rw [hV_all]
    refine (hmemLp_poly (θ⁻¹ * (α - 1)) (-1) 0).ae_eq
      ((withDensity_absolutelyContinuous μ _).ae_eq (hX.mono fun z (hz : 0 < z 0) ↦ ?_))
    have hu_z : (pθ z)⁻¹ • weightedGradL gammaMSqrt pθ z =
        e0 (Real.sqrt (z 0) * ((α - 1) / z 0 - θ)) := by
      rw [weightedGradL_def, show pθ = fun w ↦ gammaDensity α θ (w 0) from rfl,
        gradient_fin1_comp (hasDerivAt_gammaDensity hz).differentiableAt,
        (hasDerivAt_gammaDensity hz).deriv]
      apply fin1_ext; have hp0 := (gammaDensity_pos hα hθ hz).ne'
      simp [gammaMSqrt, e0, Matrix.toLpLin_apply, EuclideanSpace.single]; field_simp [hp0]
    dsimp only; rw [hu_z, e0_inner_e0]; field_simp [hz.ne']; ring_nf; rw [Real.sq_sqrt hz.le]; ring
  · change Integrable (fun z ↦ pθ z * ⟪V z, df z⟫_ℝ) μ; rw [hV_all]
    have hae : (fun z : E 1 ↦ gammaModel α (e0 θ) z *
        (0 + -(θ⁻¹) ^ 2 * z 0 + 0 * (z 0) ^ 2 + 0 * (z 0) ^ 3 + 0 * (z 0) ^ 4)) =ᵐ[μ]
        fun z ↦ pθ z * ⟪e0 (θ⁻¹ * Real.sqrt (z 0)), df z⟫_ℝ := hX.mono fun z (hz : 0 < z 0) ↦ by
        dsimp only [pθ, θVec]
        rw [hdf_on z hz, e0_inner_e0, show (EuclideanSpace.single (0 : Fin 1) θ) = e0 θ from rfl]
        ring_nf; rw [Real.sq_sqrt hz.le]
    exact (gamma_integrable_poly hα hθ 0 (-(θ⁻¹) ^ 2) 0 0 0).congr hae
  · change steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH
      (gammaModel α) (e0 θ) ψ z = -partialDeriv 0 (fun ϑ ↦ Real.log (gammaModel α ϑ z)) (e0 θ)
    rw [gamma_steinOp_affine_eq hα hθ (α / θ ^ 2) (-θ⁻¹) hz
        (Filter.eventually_of_mem (isOpen_gammaSet.mem_nhds hz) fun w hw ↦ by
          rw [hψ_on w hw]; ring), partialDeriv_log_gammaModel hα hθ hz]; field_simp [hθ.ne']
  · rw [densityExpect_def]; change ∫ z in gammaSet, pθ z * ψ z = 0
    have hcong : ∫ z in gammaSet, pθ z * ψ z = ∫ z in gammaSet,
        ((α / θ ^ 2) * gammaDensity α θ (gammaEquiv z) -
          θ⁻¹ * (gammaDensity α θ (gammaEquiv z) * gammaEquiv z)) :=
      setIntegral_congr_fun isOpen_gammaSet.measurableSet fun z hz ↦ by
        dsimp only [pθ, gammaModel, θVec]; rw [hψ_on z hz, show z 0 = gammaEquiv z from rfl]
        simp [EuclideanSpace.single]; ring
    rw [hcong, show gammaSet = gammaEquiv ⁻¹' Set.Ioi (0 : ℝ) from rfl,
      gammaEquiv_mp.setIntegral_preimage_emb gammaEquiv.measurableEmbedding
        (fun t : ℝ ↦ (α / θ ^ 2) * gammaDensity α θ t - θ⁻¹ * (gammaDensity α θ t * t))
        (Set.Ioi (0 : ℝ)),
      integral_sub (((integrableOn_gamma_moment hα hθ 0).const_mul (α / θ ^ 2)).congr
        (Eventually.of_forall fun t ↦ by simp))
        (((integrableOn_gamma_moment hα hθ 1).const_mul θ⁻¹).congr
        (Eventually.of_forall fun t ↦ by simp)), integral_const_mul, integral_const_mul,
      gammaDensity_integral_eq_one hα hθ, gamma_moment_one hα hθ]; ring

private lemma gamma_moment_two {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∫ t in Set.Ioi (0 : ℝ), gammaDensity α θ t * t ^ 2 = α * (α + 1) / θ ^ 2 := by
  have hα1 : 0 < α + 1 := by positivity
  have hcong : Set.EqOn (fun t ↦ gammaDensity α θ t * t ^ 2)
      (fun t ↦ (θ ^ α / Real.Gamma α) * (t ^ (α + 2 - 1) * Real.exp (-(θ * t))))
      (Set.Ioi (0 : ℝ)) := fun t (ht : 0 < t) ↦ by
    dsimp only; rw [gammaDensity_def, show α + 2 - 1 = (α - 1) + (2 : ℕ) by ring,
      Real.rpow_add ht, Real.rpow_natCast]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcong, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < α + 2) hθ,
    show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1.ne', Real.Gamma_add_one hα.ne',
    one_div, Real.inv_rpow hθ.le, Real.rpow_add hθ, Real.rpow_add hθ, Real.rpow_one]
  field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.rpow_pos_of_pos hθ α).ne', hθ.ne']

/-- Concrete scalar domain on `gammaSet` for the Gamma diffusion score matching operator,
consisting of functions differentiable on `(0, ∞)` such that `t ↦ q(e_0 t) * t` vanishes at `0⁺`
and `+∞`. -/
def gammaDomL : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
  {q | (∀ t > 0, DifferentiableAt ℝ (fun u ↦ q (EuclideanSpace.single (0 : Fin 1) u)) t) ∧
    ContinuousWithinAt
      (fun t ↦ if 0 < t then q (EuclideanSpace.single (0 : Fin 1) t) * t else 0)
      (Set.Ici 0) 0 ∧
    Tendsto
      (fun t ↦ if 0 < t then q (EuclideanSpace.single (0 : Fin 1) t) * t else 0)
      atTop (𝓝 0)}

/-- Concrete vector-field domain `span {z ↦ e_0 (√(z_0))}` for `weightedDivLStar gammaMSqrt`. -/
def gammaDomLStar : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :=
  {V | ∃ c : ℝ, V = fun z ↦ EuclideanSpace.single (0 : Fin 1) (c * Real.sqrt (z 0))}

/-- Linearity of `weightedGradL gammaMSqrt` on `gammaDomL`. -/
theorem gamma_isLinearOp : IsLinearOp gammaDomL (weightedGradL gammaMSqrt) := by
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hdiff : ∀ {q}, q ∈ gammaDomL → ∀ z : E 1, 0 < z 0 → DifferentiableAt ℝ q z :=
    fun {q} hq z hz ↦ by
      have hq_eq : q = (fun u ↦ q (e0 u)) ∘ proj0 :=
        funext fun w ↦ congrArg q (fin1_ext (by simp [e0, proj0, EuclideanSpace.single]))
      rw [hq_eq]; exact (hq.1 (z 0) hz).comp z proj0.differentiableAt
  refine ⟨⟨fun _ _ ↦ differentiableAt_const 0, by simp [continuousWithinAt_const], by simp⟩,
    fun {q₁ q₂} h₁ h₂ ↦ ⟨fun t ht ↦ (h₁.1 t ht).add (h₂.1 t ht), ?_, ?_⟩,
    fun c {q} hq ↦ ⟨fun t ht ↦ (hq.1 t ht).const_smul c, ?_, ?_⟩,
    fun {q₁ q₂} h₁ h₂ ↦ ?_, fun c {q} _ ↦ ?_⟩
  · exact (h₁.2.1.add h₂.2.1).congr
      (fun t _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring) (by simp)
  · have hadd : Tendsto
        (fun t ↦ (if 0 < t then q₁ (EuclideanSpace.single (0 : Fin 1) t) * t else 0) +
          (if 0 < t then q₂ (EuclideanSpace.single (0 : Fin 1) t) * t else 0)) atTop (𝓝 0) := by
      simpa using h₁.2.2.add h₂.2.2
    exact hadd.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ by
      have ht0 : 0 < t := by linarith
      dsimp only [Pi.add_apply]; split_ifs; ring⟩)
  · exact (hq.2.1.const_mul c).congr
      (fun t _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring) (by simp)
  · have hmul : Tendsto
        (fun t ↦ c * (if 0 < t then q (EuclideanSpace.single (0 : Fin 1) t) * t else 0))
        atTop (𝓝 0) := by
      simpa using hq.2.2.const_mul c
    exact hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ by
      have ht0 : 0 < t := by linarith
      dsimp only [Pi.smul_apply, smul_eq_mul]; split_ifs; ring⟩)
  · ext z i; obtain rfl : i = 0 := Fin.eq_zero i
    by_cases hz : 0 < z 0
    · simp only [weightedGradL_def, Pi.add_apply,
        TauCeti.gradient_add (hdiff h₁ z hz) (hdiff h₂ z hz), map_add, PiLp.add_apply]
    · simp [weightedGradL_def, gammaMSqrt, Real.sqrt_eq_zero_of_nonpos (not_lt.mp hz),
        Matrix.mulVec, dotProduct]
  · ext z i; obtain rfl : i = 0 := Fin.eq_zero i
    have hsmul : gradient (c • q) z = c • gradient q z := by
      apply (InnerProductSpace.toDual ℝ (E 1)).injective
      rw [toDual_gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul, toDual_gradient]
    simp only [weightedGradL_def, hsmul, map_smul, Pi.smul_apply]

/-- Linearity of `weightedDivLStar gammaMSqrt` on `gammaDomLStar`. -/
theorem gammaLStar_isLinearOp : IsLinearOp gammaDomLStar (weightedDivLStar gammaMSqrt) := by
  let V₀ : E 1 → E 1 := fun z ↦ e0 (Real.sqrt (z 0))
  have hsmul_div : ∀ c : ℝ, ∀ z : E 1,
      weightedDivLStar gammaMSqrt (fun w ↦ e0 (c * Real.sqrt (w 0))) z =
        c * weightedDivLStar gammaMSqrt V₀ z := fun c z ↦ by
    simp only [weightedDivLStar_def, euclidDiv_def, Fin.sum_univ_one]
    have hfun : (fun w : E 1 ↦ (Matrix.toEuclideanLin (gammaMSqrt w)
          (e0 (c * Real.sqrt (w 0)))) 0) =
        c • fun w : E 1 ↦ (Matrix.toEuclideanLin (gammaMSqrt w) (V₀ w)) 0 := by
      ext w; simp [gammaMSqrt, V₀, e0, EuclideanSpace.single, Matrix.toLpLin_apply]; ring
    simp only [partialDeriv_def, hfun, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
      smul_eq_mul]
    ring
  refine ⟨⟨0, by ext z i; obtain rfl : i = 0 := Fin.eq_zero i; simp [EuclideanSpace.single]⟩,
    fun {_ _} h₁ h₂ ↦ ?_, fun a {_} h ↦ ?_, fun {_ _} h₁ h₂ ↦ ?_, fun a {_} h ↦ ?_⟩
  · rcases h₁ with ⟨c₁, rfl⟩; rcases h₂ with ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by
      ext z i; obtain rfl : i = 0 := Fin.eq_zero i
      simp [EuclideanSpace.single, add_mul]⟩
  · rcases h with ⟨c, rfl⟩
    exact ⟨a * c, by
      ext z i; obtain rfl : i = 0 := Fin.eq_zero i
      simp [EuclideanSpace.single, mul_assoc]⟩
  · rcases h₁ with ⟨c₁, rfl⟩; rcases h₂ with ⟨c₂, rfl⟩
    ext z
    have h12 : ((fun w : E 1 ↦ EuclideanSpace.single (0 : Fin 1) (c₁ * Real.sqrt (w 0))) +
        fun w : E 1 ↦ EuclideanSpace.single (0 : Fin 1) (c₂ * Real.sqrt (w 0))) =
        fun w : E 1 ↦ e0 ((c₁ + c₂) * Real.sqrt (w 0)) := by
      ext w i; obtain rfl : i = 0 := Fin.eq_zero i
      simp [e0, EuclideanSpace.single, add_mul]
    rw [Pi.add_apply, h12]; dsimp only [e0] at hsmul_div ⊢
    rw [hsmul_div (c₁ + c₂) z, hsmul_div c₁ z, hsmul_div c₂ z]; ring
  · rcases h with ⟨c, rfl⟩
    ext z
    have ha : (a • fun w : E 1 ↦ EuclideanSpace.single (0 : Fin 1) (c * Real.sqrt (w 0))) =
        fun w : E 1 ↦ e0 ((a * c) * Real.sqrt (w 0)) := by
      ext w i; obtain rfl : i = 0 := Fin.eq_zero i
      simp [e0, EuclideanSpace.single, mul_assoc]
    rw [Pi.smul_apply, smul_eq_mul, ha]; dsimp only [e0] at hsmul_div ⊢
    rw [hsmul_div (a * c) z, hsmul_div c z]; ring

/-- Integration-by-parts adjointness `(weightedGradL gammaMSqrt, weightedDivLStar gammaMSqrt)`
on `(gammaSet, volume.restrict gammaSet)` for `gammaDomL` and `gammaDomLStar`. -/
theorem gamma_isAdjointPair :
    IsAdjointPair (volume.restrict gammaSet) gammaDomL (weightedGradL gammaMSqrt)
      gammaDomLStar (weightedDivLStar gammaMSqrt) := by
  rintro q hq V ⟨c, rfl⟩ hInt1 hInt2
  let q1 : ℝ → ℝ := fun u ↦ q (EuclideanSpace.single (0 : Fin 1) u)
  let g : ℝ → ℝ := fun t ↦ if 0 < t then q1 t * t else 0
  let g' : ℝ → ℝ := fun t ↦ c * (q1 t + t * deriv q1 t)
  have hpt : ∀ z ∈ gammaSet,
      q z * weightedDivLStar gammaMSqrt
          (fun w ↦ EuclideanSpace.single (0 : Fin 1) (c * Real.sqrt (w 0))) z -
        ⟪EuclideanSpace.single (0 : Fin 1) (c * Real.sqrt (z 0)),
          weightedGradL gammaMSqrt q z⟫_ℝ = -g' (gammaEquiv z) := fun z (hz : 0 < z 0) ↦ by
    have hnhds : (fun w : E 1 ↦ (gammaMSqrt w).toEuclideanLin
          (EuclideanSpace.single (0 : Fin 1) (c * Real.sqrt (w 0)))) =ᶠ[𝓝 z]
        fun w ↦ e0 (c * w 0) :=
      Filter.eventually_of_mem (isOpen_gammaSet.mem_nhds hz) fun w (hw : 0 < w 0) ↦ by
        apply fin1_ext
        simp only [gammaMSqrt, e0, Fin.isValue, Matrix.ofLp_toLpLin, PiLp.ofLp_single,
          Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_mul, Pi.smul_apply,
          Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_mul,
          MulOpposite.unop_op, Matrix.of_apply, PiLp.single_eq_same, EuclideanSpace.single]
        rw [mul_left_comm, Real.mul_self_sqrt hw.le, mul_comm]
    have hdiv : weightedDivLStar gammaMSqrt
        (fun w ↦ EuclideanSpace.single (0 : Fin 1) (c * Real.sqrt (w 0))) z = -c := by
      rw [weightedDivLStar_def, euclidDiv_congr_nhds hnhds, euclidDiv_def, Fin.sum_univ_one,
        show (fun w : E 1 ↦ (e0 (c * w 0)) 0) = fun w ↦ c * w 0 from
          funext fun w ↦ by simp [e0, EuclideanSpace.single],
        fin1_ext (by simp [e0, EuclideanSpace.single] : z 0 = (e0 (z 0)) 0),
        partialDeriv_fin1_eq (by simpa using (hasDerivAt_id (z 0)).const_mul c)]
    have hq_eq : q = fun w : E 1 ↦ q1 (w 0) :=
      funext fun w ↦ congrArg q (fin1_ext (by simp [EuclideanSpace.single]))
    have hgrad : weightedGradL gammaMSqrt q z = e0 (Real.sqrt (z 0) * deriv q1 (z 0)) := by
      rw [weightedGradL_def, hq_eq, gradient_fin1_comp (hq.1 (z 0) hz)]
      apply fin1_ext
      simp [q1, gammaMSqrt, e0, EuclideanSpace.single, Matrix.toLpLin_apply, mul_comm]
    have hqz : q z = q1 (z 0) := by rw [hq_eq]
    rw [hdiv, hgrad, hqz]
    change q1 (z 0) * (-c) - ⟪e0 (c * Real.sqrt (z 0)), e0 (Real.sqrt (z 0) * deriv q1 (z 0))⟫_ℝ =
      -(c * (q1 (z 0) + z 0 * deriv q1 (z 0)))
    rw [e0_inner_e0, show c * Real.sqrt (z 0) * (Real.sqrt (z 0) * deriv q1 (z 0)) =
      c * (Real.sqrt (z 0) * Real.sqrt (z 0)) * deriv q1 (z 0) by ring, Real.mul_self_sqrt hz.le]
    ring
  have hIntDiff := hInt1.sub hInt2
  have hInt_g' : IntegrableOn (fun t ↦ -g' t) (Set.Ioi (0 : ℝ)) volume := by
    have h1 : Integrable (fun z ↦ -g' (gammaEquiv z)) (volume.restrict gammaSet) :=
      hIntDiff.congr ((ae_restrict_mem isOpen_gammaSet.measurableSet).mono fun z hz ↦ hpt z hz)
    rw [show gammaSet = gammaEquiv ⁻¹' Set.Ioi (0 : ℝ) from rfl] at h1
    exact (gammaEquiv_mp.integrableOn_comp_preimage gammaEquiv.measurableEmbedding).mp h1
  have hInt_pos : IntegrableOn g' (Set.Ioi (0 : ℝ)) volume :=
    hInt_g'.neg.congr (Eventually.of_forall fun _ ↦ neg_neg _)
  have hderiv_cg : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u ↦ c * g u) (g' t) t :=
    fun t (ht : 0 < t) ↦ by
      have hev : (fun u ↦ c * g u) =ᶠ[𝓝 t] fun u ↦ c * (q1 u * u) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u (hu : 0 < u) ↦ by
          dsimp only [g]; split_ifs; rfl
      exact (((hq.1 t ht).hasDerivAt.mul (hasDerivAt_id t)).const_mul c).congr_of_eventuallyEq
        hev |>.congr_deriv (by dsimp only [g', q1, id]; ring)
  have hcont_cg : ContinuousWithinAt (fun u ↦ c * g u) (Set.Ici 0) 0 := by
    simpa [g, q1] using hq.2.1.const_mul c
  have htend_cg : Tendsto (fun u ↦ c * g u) atTop (𝓝 0) := by
    simpa [g, q1] using hq.2.2.const_mul c
  have hIoi_zero : ∫ t in Set.Ioi (0 : ℝ), -g' t = 0 := by
    rw [integral_neg, integral_Ioi_of_hasDerivAt_of_tendsto hcont_cg hderiv_cg hInt_pos htend_cg]
    simp [g]
  rw [← sub_eq_zero, ← integral_sub hInt1 hInt2]
  change ∫ z in gammaSet, _ = 0
  rw [setIntegral_congr_fun isOpen_gammaSet.measurableSet hpt,
    show gammaSet = gammaEquiv ⁻¹' Set.Ioi (0 : ℝ) from rfl,
    gammaEquiv_mp.setIntegral_preimage_emb gammaEquiv.measurableEmbedding
      (fun t : ℝ ↦ -g' t) (Set.Ioi (0 : ℝ)), hIoi_zero]

private lemma affine_mul_gammaModel_mem_gammaDomL {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (c₀ c₁ : ℝ) {q : E 1 → ℝ}
    (hq : ∀ t > 0, q (EuclideanSpace.single (0 : Fin 1) t) = (c₀ + c₁ * t) * gammaDensity α θ t) :
    q ∈ gammaDomL := by
  refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
  · have hev : (fun u ↦ q (EuclideanSpace.single (0 : Fin 1) u)) =ᶠ[𝓝 t]
        fun u ↦ (c₀ + c₁ * u) * gammaDensity α θ u :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦ hq u hu
    exact (((differentiableAt_const c₀).add (differentiableAt_id.const_mul c₁)).mul
      (hasDerivAt_gammaDensity ht).differentiableAt).congr_of_eventuallyEq hev
  · let F : ℝ → ℝ := fun t ↦
      (c₀ + c₁ * t) * (θ ^ α / Real.Gamma α) * t ^ α * Real.exp (-t * θ)
    have hF_cont : ContinuousAt F 0 :=
      (((continuousAt_const.add (continuousAt_id.const_mul c₁)).mul continuousAt_const).mul
        (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))).mul
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t * θ)).continuousAt
    have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow hα.ne']
    refine hF_cont.continuousWithinAt.congr (fun t ht ↦ ?_) (by simp [hF0])
    by_cases ht0 : 0 < t
    · have ht_eq : t ^ α = t ^ (α - 1) * t := by
        rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
      simp only [ht0, ↓reduceIte, hq t ht0, gammaDensity_def, F]
      rw [ht_eq]; ring
    · have rfl_t : t = 0 := le_antisymm (not_lt.mp ht0) ht
      subst rfl_t; simp [hF0]
  · have ht0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α θ hθ).const_mul
      (c₀ * (θ ^ α / Real.Gamma α))
    have ht1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α + 1) θ hθ).const_mul
      (c₁ * (θ ^ α / Real.Gamma α))
    have ht01 : Tendsto
        (fun x ↦ c₀ * (θ ^ α / Real.Gamma α) * (x ^ α * Real.exp (-θ * x)) +
          c₁ * (θ ^ α / Real.Gamma α) * (x ^ (α + 1) * Real.exp (-θ * x))) atTop (𝓝 0) := by
      simpa using ht0.add ht1
    refine ht01.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    have ht_pos : 0 < t := by linarith
    have ht_eq0 : t ^ α = t ^ (α - 1) * t := by
      rw [← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
    have ht_eq1 : t ^ (α + 1) = t ^ (α - 1) * t * t := by
      rw [Real.rpow_add_one ht_pos.ne', ht_eq0]
    simp only [ht_pos, ↓reduceIte, hq t ht_pos, gammaDensity_def, show -t * θ = -θ * t by ring]
    rw [ht_eq1, ht_eq0]; ring

/-- **Concrete Gamma asymptotic efficiency witness
(Section 6.1 & Theorem `thm:AsymptoticEfficiency`).**
On `(gammaSet, volume.restrict gammaSet)` with concrete domains `(gammaDomL, gammaDomLStar)`,
`ψ_{θ*}(x) = θ*⁻¹ ∂_θ log p_{θ*}(x)` is a Stein score function,
`AVar[θ̂] = AVar[θ̂_MLE] = [[θ*² / α]]`, and `∂_θ log p_{θ*} = θ* ψ_{θ*}` (`Λ = [[θ*]]`
nonsingular). -/
theorem gamma_asymptoticEfficiency {α θStar : ℝ} (hα : 0 < α) (hθStar : 0 < θStar) :
    let μ := volume.restrict gammaSet
    let θVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) θStar
    let p := gammaModel α
    let ψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ z ↦ θStar⁻¹ * partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ z)) θVec
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ θStar
    (∀ k : Fin 1, IsSteinScore μ p gammaDomL (weightedGradL gammaMSqrt)
      gammaDomLStar (weightedDivLStar gammaMSqrt) scoreMatchingH θVec k (ψ k)) ∧
    estimatorAVar μ (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt)
      scoreMatchingH p θVec = mleAVar μ p θVec ∧
    estimatorAVar μ (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt)
      scoreMatchingH p θVec 0 0 = θStar ^ 2 / α ∧
    IsUnit Λ ∧
    ∀ j : Fin 1, (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θVec) =ᵐ[μ]
      fun z ↦ ∑ k : Fin 1, Λ j k * ψ k z := by
  intro μ θVec p ψ Λ
  have hmat : ∀ A B : Matrix (Fin 1) (Fin 1) ℝ, A 0 0 = B 0 0 → A = B := fun A B h ↦ by
    ext j k; obtain rfl : j = 0 := Fin.eq_zero j; obtain rfl : k = 0 := Fin.eq_zero k; exact h
  have hquad_expect : ∀ a₀ a₁ a₂ : ℝ,
      ∫ z in gammaSet, p θVec z * (a₀ + a₁ * z 0 + a₂ * (z 0) ^ 2) =
        a₀ + a₁ * (α / θStar) + a₂ * (α * (α + 1) / θStar ^ 2) := fun a₀ a₁ a₂ ↦ by
    have hcong : ∫ z in gammaSet, p θVec z * (a₀ + a₁ * z 0 + a₂ * (z 0) ^ 2) =
        ∫ z in gammaSet, (a₀ * gammaDensity α θStar (gammaEquiv z) +
          a₁ * (gammaDensity α θStar (gammaEquiv z) * gammaEquiv z) +
          a₂ * (gammaDensity α θStar (gammaEquiv z) * (gammaEquiv z) ^ 2)) :=
      setIntegral_congr_fun isOpen_gammaSet.measurableSet fun z _ ↦ by
        dsimp only [p, gammaModel, θVec]; rw [show z 0 = gammaEquiv z from rfl]
        simp [EuclideanSpace.single]; ring
    have hi0 : IntegrableOn (fun t ↦ a₀ * gammaDensity α θStar t) (Set.Ioi (0 : ℝ)) volume :=
      ((integrableOn_gamma_moment hα hθStar 0).const_mul a₀).congr
        (Eventually.of_forall fun t ↦ by simp)
    have hi1 : IntegrableOn (fun t ↦ a₁ * (gammaDensity α θStar t * t)) (Set.Ioi (0 : ℝ)) volume :=
      ((integrableOn_gamma_moment hα hθStar 1).const_mul a₁).congr
        (Eventually.of_forall fun t ↦ by simp)
    have hi01 : IntegrableOn
        (fun t ↦ a₀ * gammaDensity α θStar t + a₁ * (gammaDensity α θStar t * t))
        (Set.Ioi (0 : ℝ)) volume := hi0.add hi1
    have hi2 : IntegrableOn (fun t ↦ a₂ * (gammaDensity α θStar t * t ^ 2))
        (Set.Ioi (0 : ℝ)) volume :=
      ((integrableOn_gamma_moment hα hθStar 2).const_mul a₂).congr
        (Eventually.of_forall fun t ↦ by simp)
    rw [hcong, show gammaSet = gammaEquiv ⁻¹' Set.Ioi (0 : ℝ) from rfl,
      gammaEquiv_mp.setIntegral_preimage_emb gammaEquiv.measurableEmbedding
        (fun t : ℝ ↦ a₀ * gammaDensity α θStar t + a₁ * (gammaDensity α θStar t * t) +
          a₂ * (gammaDensity α θStar t * t ^ 2)) (Set.Ioi (0 : ℝ)),
      integral_add hi01 hi2, integral_add hi0 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      gammaDensity_integral_eq_one hα hθStar, gamma_moment_one hα hθStar,
      gamma_moment_two hα hθStar]
    ring
  have hI : fisherInfoMatrix μ p θVec = Matrix.of fun _ _ : Fin 1 ↦ α / θStar ^ 2 := by
    refine hmat _ _ ?_; rw [fisherInfoMatrix_apply, Matrix.of_apply, densityExpect_def]
    change ∫ z in gammaSet, _ = α / θStar ^ 2
    have hc : ∫ z in gammaSet, p θVec z *
          (partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ z)) θVec *
            partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ z)) θVec) =
        ∫ z in gammaSet, p θVec z *
          ((α / θStar) ^ 2 + (-2 * α / θStar) * z 0 + 1 * (z 0) ^ 2) :=
      setIntegral_congr_fun isOpen_gammaSet.measurableSet fun z hz ↦ by
        dsimp only [p, θVec]
        rw [show (EuclideanSpace.single (0 : Fin 1) θStar) = e0 θStar from rfl,
          partialDeriv_log_gammaModel hα hθStar hz]
        ring
    rw [hc, hquad_expect ((α / θStar) ^ 2) (-2 * α / θStar) 1]
    field_simp [hθStar.ne']; ring
  have hSigma : scoreOpCovMatrix μ (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt)
      scoreMatchingH p θVec = Matrix.of fun _ _ : Fin 1 ↦ α := by
    refine hmat _ _ ?_; rw [scoreOpCovMatrix_apply, Matrix.of_apply, densityExpect_def]
    change ∫ z in gammaSet, _ = α
    have hc : ∫ z in gammaSet, p θVec z *
          (steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH p θVec
              (fun w ↦ partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ w)) θVec) z *
            steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH p θVec
              (fun w ↦ partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ w)) θVec) z) =
        ∫ z in gammaSet, p θVec z * (α ^ 2 + (-2 * α * θStar) * z 0 + θStar ^ 2 * (z 0) ^ 2) :=
      setIntegral_congr_fun isOpen_gammaSet.measurableSet fun z hz ↦ by
        have hA : steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH
            p θVec (fun w ↦ partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ w)) θVec) z =
            -α + θStar * z 0 := by
          have h1 := gamma_steinOp_fisherScore_eq hα hθStar (hz : 0 < z 0)
          dsimp only [p, θVec] at h1 ⊢
          rw [fin1_ext (by simp [EuclideanSpace.single] : z 0 =
            (EuclideanSpace.single (0 : Fin 1) (z 0)) 0)]
          rw [h1, show (EuclideanSpace.single (0 : Fin 1) θStar) = e0 θStar from rfl,
            partialDeriv_log_gammaModel hα hθStar
              (by simpa [gammaSet, EuclideanSpace.single] using hz)]
          simp [EuclideanSpace.single]; field_simp [hθStar.ne']; ring
        dsimp only; rw [hA]; ring
    rw [hc, hquad_expect (α ^ 2) (-2 * α * θStar) (θStar ^ 2)]
    field_simp [hθStar.ne']; ring
  have hG : GMatrix μ (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt)
      scoreMatchingH p θVec = Matrix.of fun _ _ : Fin 1 ↦ α / θStar := by
    refine hmat _ _ ?_; rw [GMatrix_apply, Matrix.of_apply, densityExpect_def]
    have hderiv : ∀ z ∈ gammaSet, partialDeriv 0 (fun ϑ : E 1 ↦
        steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH p ϑ
          (fun w ↦ partialDeriv 0 (fun η ↦ Real.log (p η w)) ϑ) z) θVec = z 0 := fun z hz ↦ by
      let g : ℝ → ℝ := fun r ↦ -α + r * z 0
      have hg' : HasDerivAt g (z 0) θStar :=
        (((hasDerivAt_id θStar).mul_const (z 0)).const_add (-α)).congr_deriv (by ring)
      have hev : (fun ϑ : E 1 ↦
          steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH p ϑ
            (fun w ↦ partialDeriv 0 (fun η ↦ Real.log (p η w)) ϑ) z) =ᶠ[𝓝 (e0 θStar)]
          fun ϑ ↦ g (ϑ 0) := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).mem_nhds
          (by simpa [e0, EuclideanSpace.single] using hθStar)] with ϑ (hϑ : 0 < ϑ 0)
        have hϑ_eq : ϑ = EuclideanSpace.single (0 : Fin 1) (ϑ 0) :=
          fin1_ext (by simp [EuclideanSpace.single])
        have hz_eq : z = EuclideanSpace.single (0 : Fin 1) (z 0) :=
          fin1_ext (by simp [EuclideanSpace.single])
        nth_rw 1 [hϑ_eq]; nth_rw 2 [hϑ_eq]; rw [hz_eq]
        have h1 := gamma_steinOp_fisherScore_eq hα hϑ (hz : 0 < z 0)
        dsimp only at h1
        rw [h1, show (EuclideanSpace.single (0 : Fin 1) (ϑ 0)) = e0 (ϑ 0) from rfl,
          partialDeriv_log_gammaModel hα hϑ (by simpa [gammaSet, EuclideanSpace.single] using hz)]
        dsimp only [g]; simp [EuclideanSpace.single]; field_simp [hϑ.ne']; ring
      change partialDeriv 0 _ (e0 θStar) = z 0
      rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def, partialDeriv_fin1_eq hg']
    change ∫ z in gammaSet, _ = α / θStar
    have hc : ∫ z in gammaSet, p θVec z * partialDeriv 0 (fun ϑ : E 1 ↦
          steinOp (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt) scoreMatchingH p ϑ
            (fun w ↦ partialDeriv 0 (fun η ↦ Real.log (p η w)) ϑ) z) θVec =
        ∫ z in gammaSet, p θVec z * (0 + 1 * z 0 + 0 * (z 0) ^ 2) :=
      setIntegral_congr_fun isOpen_gammaSet.measurableSet fun z hz ↦ by
        dsimp only; rw [hderiv z hz]; ring
    rw [hc, hquad_expect 0 1 0]
    ring
  have hinv_fin1 : ∀ c : ℝ,
      (Matrix.of fun _ _ : Fin 1 ↦ c)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ c⁻¹ := fun c ↦
    hmat _ _ (by
      rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]; simp [smul_eq_mul])
  have hAVar : estimatorAVar μ (weightedGradL gammaMSqrt) (weightedDivLStar gammaMSqrt)
      scoreMatchingH p θVec = Matrix.of fun _ _ : Fin 1 ↦ θStar ^ 2 / α :=
    hmat _ _ (by
      rw [estimatorAVar_def, hG, hinv_fin1, hSigma]
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.of_apply, inv_div]
      field_simp [hα.ne', hθStar.ne'])
  have hMLE : mleAVar μ p θVec = Matrix.of fun _ _ : Fin 1 ↦ θStar ^ 2 / α :=
    hmat _ _ (by rw [mleAVar_def, hI, hinv_fin1]; simp [inv_div])
  have hUnit : Λ * (Matrix.of fun _ _ : Fin 1 ↦ θStar⁻¹) = 1 ∧
      (Matrix.of fun _ _ : Fin 1 ↦ θStar⁻¹) * Λ = 1 := by
    constructor <;>
    · refine hmat _ _ ?_
      simp [Matrix.mul_apply, Finset.univ_unique, Λ, hθStar.ne']
  have hDomL_ψ : (fun z : E 1 ↦ (θStar⁻¹ * partialDeriv 0
      (fun ϑ ↦ Real.log (gammaModel α ϑ z)) θVec) * gammaModel α θVec z) ∈ gammaDomL :=
    affine_mul_gammaModel_mem_gammaDomL hα hθStar (α / θStar ^ 2) (-θStar⁻¹) fun t ht ↦ by
      have ht_mem : EuclideanSpace.single (0 : Fin 1) t ∈ gammaSet := by
        simpa [gammaSet, EuclideanSpace.single] using ht
      dsimp only [θVec]
      rw [show (EuclideanSpace.single (0 : Fin 1) θStar) = e0 θStar from rfl,
        partialDeriv_log_gammaModel hα hθStar ht_mem]
      dsimp only [gammaModel, e0]
      rw [show (EuclideanSpace.single (0 : Fin 1) t : E 1) 0 = t by simp [EuclideanSpace.single],
        show (EuclideanSpace.single (0 : Fin 1) θStar : E 1) 0 = θStar by
          simp [EuclideanSpace.single]]
      ring
  refine ⟨fun k ↦ by
      obtain rfl : k = 0 := Fin.eq_zero k
      exact gamma_isSteinScore hα hθStar hDomL_ψ ⟨θStar⁻¹, rfl⟩,
    hAVar.trans hMLE.symm, by rw [hAVar]; simp,
    ⟨⟨Λ, Matrix.of fun _ _ : Fin 1 ↦ θStar⁻¹, hUnit.1, hUnit.2⟩, rfl⟩,
    fun j ↦ ?_⟩
  obtain rfl : j = 0 := Fin.eq_zero j
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Λ, ψ, Matrix.of_apply]
  field_simp [hθStar.ne']

end GammaExample

end Papers.arxiv_2610_29510

end
