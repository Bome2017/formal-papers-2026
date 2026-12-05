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
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator
public import Papers.arxiv_2610_29510.WeightedGradientExamples
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Analysis.Convex.LegendreDuality
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Probability.Density

/-!
# Gradient Operator, Hyvärinen Score Matching, and Location-Model Efficiency

Formalization of the Euclidean gradient operator, Hyvärinen score matching, and the location-family
asymptotic efficiency example from Section 5.1 and Appendix C.1 of Nagai and Yano (2026),
"A unified approach for estimation of unnormalized models via Stein operators"
(`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.unifiedScoringRule_scoreMatching_eq`,
  `Papers.arxiv_2610_29510.steinOp_scoreMatching_eq`,
  `Papers.arxiv_2610_29510.scoringDivergence_scoreMatching_eq`,
  `Papers.arxiv_2610_29510.dirichletForm_scoreMatching_eq`: Hyvärinen score matching formulas.
- `Papers.arxiv_2610_29510.hasDKernel_euclidGrad`,
  `Papers.arxiv_2610_29510.isSteinPair_euclidGrad_of_comp_mem`,
  `Papers.arxiv_2610_29510.phiEntropy`,
  `Papers.arxiv_2610_29510.phiEntropy_dissipation_eq_zero_iff`: kernel, Stein-pair, and
  `Φ`-entropy dissipation results.
- `Papers.arxiv_2610_29510.euclidDomL`, `Papers.arxiv_2610_29510.euclidDomLStar`,
  `Papers.arxiv_2610_29510.euclidGrad_isLinearOp`,
  `Papers.arxiv_2610_29510.euclidDiv_isLinearOp`,
  `Papers.arxiv_2610_29510.euclidGrad_isAdjointPair`: concrete Euclidean domains and
  integration-by-parts adjointness.
- `Papers.arxiv_2610_29510.yHess_neg_fenchelConjugate_neg_log`,
  `Papers.arxiv_2610_29510.locationModel_steinOp_fisherScore_eq`,
  `Papers.arxiv_2610_29510.locationModel_isSteinScore`,
  `Papers.arxiv_2610_29510.locationModel_fisherScore_span_eq`,
  `Papers.arxiv_2610_29510.locationModel_steinOp_wassersteinScore_eq`,
  `Papers.arxiv_2610_29510.locationModel_wassersteinScore_isSteinScore`: location-family
  efficiency and Wasserstein score comparison.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`): Section 5.1 and Appendix C.1.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped InnerProductSpace Topology Gradient Matrix

namespace Papers.arxiv_2610_29510

private abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)

section Helpers

private lemma gradient_eq_partialDeriv {p : ℕ} (f : E p → ℝ) (x : E p) (j : Fin p) :
    gradient f x j = partialDeriv j f x := by
  rw [← show ⟪gradient f x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = gradient f x j by
      rw [EuclideanSpace.inner_single_right]; simp,
    ← InnerProductSpace.toDual_apply_apply, toDual_gradient, partialDeriv_def]

private lemma euclidDiv_const {p : ℕ} (c : E p) (x : E p) : euclidDiv (fun _ ↦ c) x = 0 := by
  simp only [euclidDiv_def, partialDeriv_const, Finset.sum_const_zero]

private lemma gradient_log_eq {p : ℕ} {f : E p → ℝ} {x : E p}
    (hf : DifferentiableAt ℝ f x) (hf0 : f x ≠ 0) :
    gradient (fun z ↦ Real.log (f z)) x = (f x)⁻¹ • gradient f x := by
  rw [((hf.hasFDerivAt.log hf0).hasGradientAt).gradient, map_smul, gradient]

private lemma gradient_mul_eq {p : ℕ} {f g : E p → ℝ} {x : E p}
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

private lemma yHess_scoreMatchingH_apply {X : Type*} {m : ℕ} (x : X) (u v : E m) :
    yHess scoreMatchingH x u v = -v := yHess_neg_norm_sq_apply x u v

private lemma scoreMatchingH_bregman {X : Type*} {m : ℕ} (x : X) (u₁ u₂ : E m) :
    scoreMatchingH x u₁ - scoreMatchingH x u₂ -
      ⟪yGrad scoreMatchingH x u₁, u₁ - u₂⟫_ℝ = (1 / 2 : ℝ) * ‖u₂ - u₁‖ ^ 2 := by
  rw [yGrad_scoreMatchingH, scoreMatchingH_def, scoreMatchingH_def, inner_neg_left,
    inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm u₁ u₂]; ring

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


/-! ### Euclidean Score Matching Formulas, Kernel, and Stein Pair (Section 5.1 & Appendix C.1) -/

section ScoreMatching

variable {d p : ℕ}

@[simp] private lemma weightedGradL_one :
    weightedGradL (fun _ : E p ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) = euclidGradL := by
  ext f x i; simp [weightedGradL_def, euclidGradL_def]

@[simp] private lemma weightedDivLStar_one :
    weightedDivLStar (fun _ : E p ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) = euclidDivLStar := by
  ext V x; simp [weightedDivLStar_def, euclidDivLStar_def]

/-- **Scoring rule formula for score matching (Section 5.1).**
`S(x, q_θ) = Δ_x log q_θ(x) + (1 / 2) * ‖∇_x log q_θ(x)‖²`. -/
theorem unifiedScoringRule_scoreMatching_eq
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin p))
    (hq_pos : ∀ z, 0 < q θ z) (hq_diff : ∀ z, DifferentiableAt ℝ (q θ) z) :
    unifiedScoringRule euclidGradL euclidDivLStar scoreMatchingH x (q θ) =
      euclidLaplacian (fun z ↦ Real.log (q θ z)) x +
        (1 / 2 : ℝ) * ‖gradient (fun z ↦ Real.log (q θ z)) x‖ ^ 2 := by
  simpa [euclidLaplacian_def] using unifiedScoringRule_weightedGrad_eq isOpen_univ
    (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℝ))
    (fun _ _ ↦ (mul_one 1).symm) q θ (Set.mem_univ x) (fun z _ ↦ hq_pos z) (fun z _ ↦ hq_diff z)

/-- **Stein operator formula for score matching (Section 5.1).**
`A_θ f(x) = Δ_x f(x) + ⟪∇_x f(x), ∇_x log q_θ(x)⟫`. -/
theorem steinOp_scoreMatching_eq (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (hq_pos : ∀ z, 0 < q θ z)
    (hq_diff : ∀ z, DifferentiableAt ℝ (q θ) z) (hf_diff : ∀ z, DifferentiableAt ℝ f z) :
    steinOp euclidGradL euclidDivLStar scoreMatchingH q θ f x =
      euclidLaplacian f x + ⟪gradient f x, gradient (fun z ↦ Real.log (q θ z)) x⟫_ℝ := by
  simpa [euclidLaplacian_def] using steinOp_weightedGrad_eq isOpen_univ
    (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℝ))
    (fun _ _ ↦ (mul_one 1).symm) q θ f (Set.mem_univ x) Matrix.isSymm_one
    (fun z _ ↦ hq_pos z) (fun z _ ↦ hq_diff z) (fun z _ ↦ hf_diff z)

/-- **Divergence formula for score matching (Section 5.1).**
`D(q_{θ*} ‖ q_θ) = (1 / 2) * E_{θ*}[‖∇_x log (q_{θ*}(X) / q_θ(X))‖²]`. -/
theorem scoringDivergence_scoreMatching_eq {μ : Measure (EuclideanSpace ℝ (Fin p))}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ}
    {domL : Set (EuclideanSpace ℝ (Fin p) → ℝ)}
    {domLStar : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))}
    (hq : IsParametricDensityModel μ Θ q)
    (hAdj : IsAdjointPair μ domL euclidGradL domLStar euclidDivLStar)
    (hReg : HasScoringRuleRegularity μ Θ q Set.univ domL euclidGradL
      domLStar euclidDivLStar scoreMatchingH)
    {θStar θ : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) (hθ : θ ∈ Θ)
    (hqStar_diff : ∀ x, DifferentiableAt ℝ (q θStar) x)
    (hq_diff : ∀ x, DifferentiableAt ℝ (q θ) x) :
    scoringDivergence μ (unifiedScoringRule euclidGradL euclidDivLStar scoreMatchingH)
      (q θStar) (q θ) = (1 / 2 : ℝ) * densityExpect μ (q θStar) fun x ↦
        ‖gradient (fun z ↦ Real.log (q θStar z / q θ z)) x‖ ^ 2 := by
  rw [scoringDivergence_unifiedScoringRule_eq hq hAdj hReg hθStar hθ, ← densityExpect_const_mul]
  refine densityExpect_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [scoreMatchingH_bregman, euclidGradL_def, euclidGradL_def,
    show (fun z ↦ Real.log (q θStar z / q θ z)) =
      (fun z ↦ Real.log (q θStar z)) - (fun z ↦ Real.log (q θ z)) from
      funext fun z ↦ Real.log_div (hq.pos hθStar z).ne' (hq.pos hθ z).ne',
    TauCeti.gradient_sub ((hqStar_diff x).log (hq.pos hθStar x).ne')
      ((hq_diff x).log (hq.pos hθ x).ne'),
    gradient_log_eq (hq_diff x) (hq.pos hθ x).ne',
    gradient_log_eq (hqStar_diff x) (hq.pos hθStar x).ne']

/-- **Dirichlet form formula for score matching (Section 5.1).**
`E_θ(f, g) = E_θ[⟪∇_x f(X), ∇_x g(X)⟫]`. -/
theorem dirichletForm_scoreMatching_eq (μ : Measure (EuclideanSpace ℝ (Fin p)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (f g : EuclideanSpace ℝ (Fin p) → ℝ)
    (hq_pos : ∀ z, 0 < q θ z) (hq_diff : ∀ z, DifferentiableAt ℝ (q θ) z)
    (hf_diff : ∀ z, DifferentiableAt ℝ f z) (hg_diff : ∀ z, DifferentiableAt ℝ g z) :
    dirichletForm μ euclidGradL scoreMatchingH q θ f g =
      densityExpect μ (q θ) fun x ↦ ⟪gradient f x, gradient g x⟫_ℝ := by
  rw [dirichletForm_def, ← densityExpect_neg]
  refine densityExpect_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsd : ∀ u : EuclideanSpace ℝ (Fin p) → ℝ, DifferentiableAt ℝ u x →
      steinDiff euclidGradL q θ u x = gradient u x := fun u hu ↦ by
    rw [steinDiff_def, euclidGradL_def, euclidGradL_def, gradient_mul_eq hu (hq_diff x),
      add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hq_pos x).ne', one_smul]
  rw [yHess_scoreMatchingH_apply, hsd f (hf_diff x), hsd g (hg_diff x), inner_neg_left, neg_neg]

private lemma posDef_one_real {p : ℕ} : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef :=
  ⟨Matrix.isHermitian_one, fun x hx ↦ by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hx
    have hi' : x i ≠ 0 := hi
    simp only [star_trivial, Finsupp.sum, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finsupp.mem_support_iff, ne_eq]
    exact Finset.sum_pos' (fun j hj ↦ by
        rw [ite_eq_left_iff.mpr fun h0 ↦ absurd (Finsupp.mem_support_iff.mp hj) h0]
        exact mul_self_nonneg (x j))
      ⟨i, Finsupp.mem_support_iff.mpr hi', by simp [hi']⟩⟩

/-- **Proposition (`\label{prp:DKernelGradient}`, Appendix C.1).**
The Euclidean gradient operator `L = ∇_x` satisfies `HasDKernel` on `(ℝ^p, volume)`. -/
theorem hasDKernel_euclidGrad {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ}
    {domL : Set (EuclideanSpace ℝ (Fin p) → ℝ)} (hq_pos : ∀ θ ∈ Θ, ∀ x, 0 < q θ x)
    (hq_cd : ∀ θ ∈ Θ, ContDiff ℝ 1 (q θ)) (hDom_cd : ∀ f ∈ domL, ContDiff ℝ 1 f) :
    HasDKernel volume Θ q domL euclidGradL := by
  simpa [Measure.restrict_univ] using hasDKernel_weightedGrad (p := p) isOpen_univ
    isPreconnected_univ (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ _ ↦ posDef_one_real)
    (fun θ hθ x _ ↦ hq_pos θ hθ x) (fun θ hθ ↦ (hq_cd θ hθ).contDiffOn)
    (fun f hf ↦ (hDom_cd f hf).contDiffOn)

/-- **Proposition (`\label{prp:SteinFormContractionScoreMatching}`, Appendix C.1).**
`(A_θ, F_θ)` is a Stein pair whenever `Ψ(q_{θ*} / q_θ) ∈ F_θ` for some `Ψ` with `Ψ' > 0`. -/
theorem isSteinPair_euclidGrad_of_comp_mem {Y : Set (EuclideanSpace ℝ (Fin p))}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ}
    {domL : Set (EuclideanSpace ℝ (Fin p) → ℝ)}
    {domLStar : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))}
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ}
    (hq : IsParametricDensityModel volume Θ q) (hq_cd : ∀ ϑ ∈ Θ, ContDiff ℝ 1 (q ϑ))
    (hAdj : IsAdjointPair volume domL euclidGradL domLStar euclidDivLStar)
    (hqDom : ∀ ϑ ∈ Θ, q ϑ ∈ domL) (huY : ∀ ϑ ∈ Θ, ∀ x, (q ϑ x)⁻¹ • euclidGradL (q ϑ) x ∈ Y)
    (hNegDef : IsNegDef h Y) (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin p) → ℝ))
    (hClass : ∀ ϑ ∈ Θ, IsSteinClass volume Θ q domL euclidGradL domLStar euclidDivLStar h ϑ (F ϑ))
    {Ψ : ℝ → ℝ} (hΨ_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ Ψ t)
    (hΨ_pos : ∀ t : ℝ, 0 < t → 0 < deriv Ψ t)
    (hCompMem : ∀ θStar ∈ Θ, ∀ ϑ ∈ Θ, (fun x ↦ Ψ (q θStar x / q ϑ x)) ∈ F ϑ)
    (hIntCross : ∀ θStar ∈ Θ, ∀ ϑ ∈ Θ, Integrable (fun x ↦
      ⟪yHess h x ((q ϑ x)⁻¹ • euclidGradL (q ϑ) x)
        (steinDiff euclidGradL q ϑ (fun z ↦ Ψ (q θStar z / q ϑ z)) x),
        euclidGradL (q θStar) x⟫_ℝ) volume)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    IsSteinPair volume Θ euclidGradL euclidDivLStar h q θ (F θ) := by
  simpa [Measure.restrict_univ] using isSteinPair_weightedGrad_of_comp_mem isOpen_univ
    isPreconnected_univ (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ _ ↦ posDef_one_real)
    (fun ϑ hϑ ↦ (hq.measurable hϑ).aemeasurable) (fun ϑ hϑ x _ ↦ hq.pos hϑ x)
    (fun ϑ hϑ ↦ by simpa using hq.integral_eq_one hϑ)
    (fun ϑ hϑ ϑ' hϑ' ↦ by simpa using hq.ae_eq_iff hϑ hϑ')
    (fun ϑ hϑ ↦ (hq_cd ϑ hϑ).contDiffOn) (by simpa using hAdj) hqDom
    (fun ϑ hϑ x _ ↦ by simpa using huY ϑ hϑ x) hNegDef F
    (fun ϑ hϑ ↦ by simpa using hClass ϑ hϑ) hΨ_diff hΨ_pos hCompMem
    (fun θStar hθStar ϑ hϑ ↦ by simpa using hIntCross θStar hθStar ϑ hϑ) hθ

/-- The `Φ`-entropy `Ent_θ^Φ(f) = E_θ[Φ(f(X))] - Φ(E_θ[f(X)])` under density `q`
(Section 5.1, Remark on entropy dissipation). -/
noncomputable def phiEntropy {X' : Type*} [MeasurableSpace X'] (μ : Measure X') (q : X' → ℝ)
    (Φ : ℝ → ℝ) (f : X' → ℝ) : ℝ :=
  densityExpect μ q (fun x ↦ Φ (f x)) - Φ (densityExpect μ q f)

theorem phiEntropy_def {X' : Type*} [MeasurableSpace X'] (μ : Measure X') (q : X' → ℝ)
    (Φ : ℝ → ℝ) (f : X' → ℝ) :
    phiEntropy μ q Φ f = densityExpect μ q (fun x ↦ Φ (f x)) - Φ (densityExpect μ q f) := rfl

/-- **Initial `Φ`-entropy dissipation characterization (Section 5.1, Remark after
`\label{prp:SteinFormContractionScoreMatching}`).**
For `Φ` with `Φ' = deriv Φ` smooth and strictly increasing on `(0, ∞)` (`deriv (deriv Φ) > 0`),
the initial `Φ`-entropy dissipation rate `E_{θ*}[A_θ Φ'(q_{θ*} / q_θ)(X)]` vanishes if and only if
`θ = θ*`. -/
theorem phiEntropy_dissipation_eq_zero_iff {Y : Set (EuclideanSpace ℝ (Fin p))}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ}
    {domL : Set (EuclideanSpace ℝ (Fin p) → ℝ)}
    {domLStar : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))}
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ}
    (hq : IsParametricDensityModel volume Θ q) (hq_cd : ∀ ϑ ∈ Θ, ContDiff ℝ 1 (q ϑ))
    (hL : IsLinearOp domL euclidGradL)
    (hAdj : IsAdjointPair volume domL euclidGradL domLStar euclidDivLStar)
    (hqDom : ∀ ϑ ∈ Θ, q ϑ ∈ domL) (huY : ∀ ϑ ∈ Θ, ∀ x, (q ϑ x)⁻¹ • euclidGradL (q ϑ) x ∈ Y)
    (hNegDef : IsNegDef h Y) (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin p) → ℝ))
    (hClass : ∀ ϑ ∈ Θ, IsSteinClass volume Θ q domL euclidGradL domLStar euclidDivLStar h ϑ (F ϑ))
    {Φ : ℝ → ℝ} (hΦ'_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv Φ) t)
    (hΦ''_pos : ∀ t : ℝ, 0 < t → 0 < deriv (deriv Φ) t)
    (hCompMem : ∀ θStar ∈ Θ, ∀ ϑ ∈ Θ, (fun x ↦ deriv Φ (q θStar x / q ϑ x)) ∈ F ϑ)
    (hIntCross : ∀ θStar ∈ Θ, ∀ ϑ ∈ Θ, Integrable (fun x ↦
      ⟪yHess h x ((q ϑ x)⁻¹ • euclidGradL (q ϑ) x)
        (steinDiff euclidGradL q ϑ (fun z ↦ deriv Φ (q θStar z / q ϑ z)) x),
        euclidGradL (q θStar) x⟫_ℝ) volume)
    {θ θStar : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθStar : θStar ∈ Θ) :
    densityExpect volume (q θStar)
      (steinOp euclidGradL euclidDivLStar h q θ (fun x ↦ deriv Φ (q θStar x / q θ x))) = 0 ↔
      θ = θStar := by
  let Θ' : Set (E d) := {θ, θStar}
  have hsub : Θ' ⊆ Θ := fun ϑ hϑ ↦ by
    rcases hϑ with rfl | rfl
    · exact hθ
    · exact hθStar
  let F' : E d → Set (E p → ℝ) :=
    fun ϑ ↦ {f | ∃ θ₁ ∈ Θ', f = fun x ↦ deriv Φ (q θ₁ x / q ϑ x)}
  have hq' : IsParametricDensityModel volume Θ' q :=
    ⟨fun ϑ hϑ ↦ hq.1 ϑ (hsub hϑ), fun ϑ hϑ ↦ hq.2.1 ϑ (hsub hϑ),
      fun ϑ hϑ ↦ hq.2.2.1 ϑ (hsub hϑ), fun ϑ hϑ ϑ' hϑ' ↦ hq.2.2.2 ϑ (hsub hϑ) ϑ' (hsub hϑ')⟩
  have hClass' : ∀ ϑ ∈ Θ',
      IsSteinClass volume Θ' q domL euclidGradL domLStar euclidDivLStar h ϑ (F' ϑ) :=
    fun ϑ hϑ ↦ by
      have hc := hClass ϑ (hsub hϑ)
      have hFsub : F' ϑ ⊆ F ϑ := by
        rintro f ⟨θ₁, hθ₁, rfl⟩
        exact hCompMem θ₁ (hsub hθ₁) ϑ (hsub hϑ)
      exact ⟨hFsub.trans hc.1, fun f hf θ₁ hθ₁ ↦ hc.2.1 f (hFsub hf) θ₁ (hsub hθ₁),
        fun f hf θ₁ hθ₁ ↦ hc.2.2 f (hFsub hf) θ₁ (hsub hθ₁)⟩
  have hPair := isSteinPair_euclidGrad_of_comp_mem hq' (fun ϑ hϑ ↦ hq_cd ϑ (hsub hϑ))
    hAdj (fun ϑ hϑ ↦ hqDom ϑ (hsub hϑ)) (fun ϑ hϑ ↦ huY ϑ (hsub hϑ)) hNegDef F' hClass'
    hΦ'_diff hΦ''_pos (fun θ₁ hθ₁ ϑ _ ↦ ⟨θ₁, hθ₁, rfl⟩)
    (fun θ₁ hθ₁ ϑ hϑ ↦ hIntCross θ₁ (hsub hθ₁) ϑ (hsub hϑ))
    (Set.mem_insert θ {θStar}) θStar (Set.mem_insert_of_mem θ rfl)
  have hSelfZero : densityExpect volume (q θStar)
      (steinOp euclidGradL euclidDivLStar h q θ (fun x ↦ deriv Φ (q θ x / q θ x))) = 0 := by
    have hconst : (fun x ↦ deriv Φ (q θ x / q θ x)) = fun _ ↦ deriv Φ 1 :=
      funext fun x ↦ by rw [div_self (hq.pos hθ x).ne']
    have hOp0 : steinOp euclidGradL euclidDivLStar h q θ (fun _ ↦ deriv Φ 1) = 0 := by
      ext x
      have hV0 : (fun z ↦ yHess h z ((q θ z)⁻¹ • euclidGradL (q θ) z)
          (steinDiff euclidGradL q θ (fun _ ↦ deriv Φ 1) z)) = fun _ ↦ 0 :=
        funext fun z ↦ by rw [steinDiff_const hL (hqDom θ hθ) (deriv Φ 1) z, map_zero]
      rw [steinOp_def, euclidDivLStar_def, hV0, congrFun hV0 x, euclidDiv_const]
      simp
    rw [hconst, hOp0, densityExpect_zero]
  refine ⟨fun hZero ↦ hPair.mp fun f hf ↦ ?_, fun hEq ↦ ?_⟩
  · rcases hf with ⟨θ₁, rfl | rfl, rfl⟩
    · exact hSelfZero
    · exact hZero
  · subst hEq; exact hSelfZero

end ScoreMatching

/-! ### Location Model Asymptotic Efficiency (`prp:AsymptoticEfficiencyExampleScoreMatching`) -/

section LocationModelEfficiency

variable {p : ℕ}

private noncomputable def ej (j : Fin p) : E p := EuclideanSpace.single j (1 : ℝ)

private lemma strictConvexOn_of_pos_hessian {f : E p → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf_pos : ∀ z (v : E p), v ≠ 0 → 0 < ⟪fderiv ℝ (gradient f) z v, v⟫_ℝ) :
    StrictConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let v := y - x; have hv : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  let g := fun t : ℝ ↦ f (x + t • v); let g' := fun t : ℝ ↦ ⟪gradient f (x + t • v), v⟫_ℝ
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
    ((hf_cd.differentiable (by decide) (x + t • v)).hasGradientAt.hasFDerivAt.comp_hasDerivAt
      t (hline t)).congr_deriv (by simp [g'])
  have hg'_mono : StrictMono g' := strictMono_of_deriv_pos fun t ↦ by
    have hg'_d : HasDerivAt g' (⟪fderiv ℝ (gradient f) (x + t • v) v, v⟫_ℝ) t :=
      (((InnerProductSpace.toDual ℝ (E p) v).hasFDerivAt.comp_hasDerivAt t
        (((hf_cd.gradient_right (m := 1) (by decide)).differentiable one_ne_zero
          (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t))).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply]
          exact real_inner_comm _ _)).congr_deriv (by
        simp only [InnerProductSpace.toDual_apply_apply]; exact real_inner_comm _ _)
    rw [hg'_d.deriv]; exact hf_pos (x + t • v) v hv
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_hasDerivAt_eq_slope g g' hb
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  obtain ⟨c₂, hc₂, hmv₂⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : b < 1)
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  have hslope_lt : (g b - g 0) / (b - 0) < (g 1 - g b) / (1 - b) := by
    rw [← hmv₁, ← hmv₂]; exact hg'_mono (hc₁.2.trans hc₂.1)
  rw [sub_zero, show 1 - b = a by linarith] at hslope_lt
  have hmul : (g b - g 0) * a < (g 1 - g b) * b := (div_lt_div_iff₀ hb ha).mp hslope_lt
  have hcomb : a • x + b • y = x + b • v := by
    simp only [v]; rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  rw [hcomb]
  have hg0 : g 0 = f x := by simp [g]
  have hg1 : g 1 = f y := by dsimp only [g, v]; rw [one_smul, add_sub_cancel]
  have hlin1 : a * g b - a * f x < b * f y - b * g b := by
    rw [← hg0, ← hg1]; linarith [hmul]
  have hlin2 : (a + b) * g b = g b := by rw [hab, one_mul]
  simp only [smul_eq_mul]; linarith [hlin1, hlin2]

private lemma neg_clm_inverse {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E' ≃L[ℝ] E') : (-(e : E' →L[ℝ] E')).inverse = -((e : E' →L[ℝ] E').inverse) :=
  ContinuousLinearMap.inverse_eq (by ext v; simp) (by ext v; simp)

private lemma neg_clm_isInvertible {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E' ≃L[ℝ] E') : (-(e : E' →L[ℝ] E')).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (g := -((e : E' →L[ℝ] E').inverse))
    (by ext v; simp) (by ext v; simp)

private lemma neg_hess_equiv {g : E p → ℝ}
    (hg_negDef : ∀ w (v : E p), v ≠ 0 → ⟪fderiv ℝ (gradient g) w v, v⟫_ℝ < 0) (w : E p) :
    ∃ e : E p ≃L[ℝ] E p, (e : E p →L[ℝ] E p) = -fderiv ℝ (gradient g) w := by
  let H := -fderiv ℝ (gradient g) w
  have hH_inj : Function.Injective (H : E p →ₗ[ℝ] E p) := by
    rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
    have hpos : 0 < ⟪H v, v⟫_ℝ := by
      change 0 < ⟪-(fderiv ℝ (gradient g) w v), v⟫_ℝ
      rw [inner_neg_left]; linarith [hg_negDef w v hv0]
    have hzero : ⟪H v, v⟫_ℝ = 0 := by
      change ⟪(H : E p →ₗ[ℝ] E p) v, v⟫_ℝ = 0; rw [hv, inner_zero_left]
    linarith
  exact ⟨(LinearEquiv.ofBijective (H : E p →ₗ[ℝ] E p)
    ⟨hH_inj, LinearMap.surjective_of_injective hH_inj⟩).toContinuousLinearEquiv, rfl⟩

/-- **Hessian of Legendre-conjugate generator (`prp:AsymptoticEfficiencyExampleScoreMatching`).**
For `h(x, y) = -(-log q)*(-y)`, `yHess h x (∇ log q(z)) = (∇² log q(z))⁻¹`. -/
theorem yHess_neg_fenchelConjugate_neg_log {q : EuclideanSpace ℝ (Fin p) → ℝ}
    (hq_cd : ContDiff ℝ 3 q) (hq_pos : ∀ x, 0 < q x)
    (hq_negDef : ∀ x (v : EuclideanSpace ℝ (Fin p)), v ≠ 0 →
      ⟪fderiv ℝ (gradient (Real.log ∘ q)) x v, v⟫_ℝ < 0)
    (x z : EuclideanSpace ℝ (Fin p)) :
    let h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ :=
      fun _ y ↦ -(fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin p)))
        (fun w ↦ (-Real.log (q w) : EReal)) (-y)).toReal
    yHess h x (gradient (Real.log ∘ q) z) = (fderiv ℝ (gradient (Real.log ∘ q)) z).inverse := by
  intro h; let f := fun w ↦ -Real.log (q w)
  let φ := fun u ↦ (fenchelConjugate (innerₗ (E p)) (fun w ↦ (f w : EReal)) u).toReal
  have hf_cd := (hq_cd.log fun w ↦ (hq_pos w).ne').neg
  have hgf_cd := hf_cd.gradient_right (m := 2) (by decide)
  have hgrad_f : ∀ w, gradient f w = -gradient (Real.log ∘ q) w := fun _ ↦ TauCeti.gradient_neg
  have hfderiv_f : ∀ w, fderiv ℝ (gradient f) w = -fderiv ℝ (gradient (Real.log ∘ q)) w :=
    fun w ↦ by rw [show gradient f = fun u ↦ -gradient (Real.log ∘ q) u from funext hgrad_f,
      fderiv_fun_neg]
  have hf_sconv : StrictConvexOn ℝ Set.univ f :=
    strictConvexOn_of_pos_hessian (hf_cd.of_le (by decide)) fun w v hv ↦ by
      rw [hfderiv_f w, neg_apply, inner_neg_left]; linarith [hq_negDef w v hv]
  have hyGrad_eq : ∀ u, yGrad h x u = gradient φ (-u) := fun u ↦ by
    change gradient (fun w : E p ↦ -φ (-w)) u = gradient φ (-u)
    apply (InnerProductSpace.toDual ℝ (E p)).injective; rw [toDual_gradient, toDual_gradient]
    by_cases hdiff : DifferentiableAt ℝ φ (-u)
    · change fderiv ℝ ((-φ) ∘ Neg.neg) u = _
      rw [((hdiff.hasFDerivAt.neg).comp u (hasFDerivAt_id u).neg).fderiv]; ext v; simp
    · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ -φ (-w)) u := fun hd ↦ by
        have h1 : DifferentiableAt ℝ (fun w : E p ↦ -φ (-w)) (-(-u)) := by simpa [neg_neg] using hd
        have h2 : DifferentiableAt ℝ (fun w : E p ↦ -(-φ (-(-w)))) (-u) :=
          (h1.hasFDerivAt.comp (-u) (hasFDerivAt_id (-u)).neg).differentiableAt.neg
        simp only [neg_neg] at h2
        exact hdiff h2
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hdiff]
  obtain ⟨e, he_coe⟩ := neg_hess_equiv hq_negDef z
  have he_f : (e : E p →L[ℝ] E p) = fderiv ℝ (gradient f) z := by rw [he_coe, hfderiv_f z]
  have hInv : HasStrictFDerivAt (gradient φ) (e.symm : E p →L[ℝ] E p) (gradient f z) :=
    (hgf_cd.contDiffAt.hasStrictFDerivAt ((hgf_cd.differentiable (by decide) z).hasFDerivAt
      |>.congr_fderiv he_f.symm) (by decide)).to_local_left_inverse
      (Eventually.of_forall (hf_sconv.gradient_fenchelConjugate_gradient
        (hf_cd.differentiable (by decide))))
  have hyHess_eq : yHess h x (gradient (Real.log ∘ q) z) =
      -fderiv ℝ (gradient φ) (gradient f z) := by
    rw [yHess_def, show yGrad h x = fun u ↦ gradient φ (-u) from funext hyGrad_eq]
    have hinv_at : HasFDerivAt (gradient φ) (e.symm : E p →L[ℝ] E p)
        (-gradient (Real.log ∘ q) z) := by rw [← hgrad_f z]; exact hInv.hasFDerivAt
    change fderiv ℝ (gradient φ ∘ Neg.neg) (gradient (Real.log ∘ q) z) = _
    rw [(hinv_at.comp (gradient (Real.log ∘ q) z) (hasFDerivAt_id _).neg).fderiv,
      hInv.hasFDerivAt.fderiv]; ext v; simp
  have hH_neg : fderiv ℝ (gradient (Real.log ∘ q)) z = -(e : E p →L[ℝ] E p) := by
    rw [he_coe, neg_neg]
  rw [hyHess_eq, hInv.hasFDerivAt.fderiv, hH_neg, neg_clm_inverse e,
    ContinuousLinearMap.inverse_equiv]

private lemma gradient_sub_const_eq {f : E p → ℝ} {θ x : E p} (hf : DifferentiableAt ℝ f (x - θ)) :
    gradient (fun z ↦ f (z - θ)) x = gradient f (x - θ) :=
  ((hf.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const θ)).congr_fderiv
    (by ext v; simp)).hasGradientAt.gradient

private lemma partialDeriv_const_sub_eq {f : E p → ℝ} {θ x : E p}
    (hf : DifferentiableAt ℝ f (x - θ)) (j : Fin p) :
    partialDeriv j (fun ϑ ↦ f (x - ϑ)) θ = -partialDeriv j f (x - θ) := by
  have hsub : HasFDerivAt (fun ϑ : E p ↦ x - ϑ) (-ContinuousLinearMap.id ℝ (E p)) θ :=
    ((hasFDerivAt_const x θ).sub (hasFDerivAt_id θ)).congr_fderiv (by ext v; simp)
  rw [partialDeriv_def]
  change (fderiv ℝ (f ∘ fun ϑ : E p ↦ x - ϑ) θ) (EuclideanSpace.single j (1 : ℝ)) = _
  rw [(hf.hasFDerivAt.comp θ hsub).fderiv, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply, map_neg, ← partialDeriv_def]

private lemma gradient_inner_gradient_eq {g : E p → ℝ} (hg_cd : ContDiff ℝ 2 g) (v x : E p) :
    gradient (fun z ↦ ⟪gradient g z, v⟫_ℝ) x = fderiv ℝ (gradient g) x v := by
  have hgg1 := (hg_cd.gradient_right (m := 1) (by decide)).differentiable one_ne_zero
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Eventually.of_forall (hg_cd.differentiable (by decide))) (hgg1 x).hasFDerivAt
  have h1 := (InnerProductSpace.toDual ℝ (E p) v).hasFDerivAt.comp x (hgg1 x).hasFDerivAt
  have hlin : (InnerProductSpace.toDual ℝ (E p) v).comp (fderiv ℝ (gradient g) x) =
      InnerProductSpace.toDual ℝ (E p) (fderiv ℝ (gradient g) x v) := by
    ext w; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    exact (hsymm v w).symm
  rw [hlin] at h1
  have h2 := (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply]
    exact real_inner_comm _ _)).hasGradientAt
  simpa using h2.gradient

private lemma locationModel_fisherScore_grad {q : E p → ℝ} (hq_cd : ContDiff ℝ 3 q)
    (hq_pos : ∀ x, 0 < q x) (θ z : E p) (j : Fin p) :
    DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun ϑ ↦ Real.log (q (w - ϑ))) θ) z ∧
      gradient (fun w ↦ partialDeriv j (fun ϑ ↦ Real.log (q (w - ϑ))) θ) z =
        -fderiv ℝ (gradient (Real.log ∘ q)) (z - θ) (ej j) := by
  have hlog_cd : ContDiff ℝ 3 (Real.log ∘ q) := hq_cd.log fun w ↦ (hq_pos w).ne'
  have hlog_diff := hlog_cd.differentiable (by decide)
  have hcd2 : ContDiff ℝ 2 (Real.log ∘ q) := hlog_cd.of_le (by decide)
  have hψ_eq : (fun w ↦ partialDeriv j (fun ϑ ↦ Real.log (q (w - ϑ))) θ) =
      fun w ↦ -⟪gradient (Real.log ∘ q) (w - θ), ej j⟫_ℝ := by
    ext w; change partialDeriv j (fun ϑ ↦ (Real.log ∘ q) (w - ϑ)) θ = _
    rw [partialDeriv_const_sub_eq (hlog_diff (w - θ)) j,
      ← gradient_eq_partialDeriv (Real.log ∘ q) (w - θ) j, ej, EuclideanSpace.inner_single_right]
    simp
  have hdiff_inner : DifferentiableAt ℝ
      (fun u ↦ ⟪gradient (Real.log ∘ q) u, ej j⟫_ℝ) (z - θ) :=
    ((InnerProductSpace.toDual ℝ (E p) (ej j)).differentiableAt.comp (z - θ)
      ((hcd2.gradient_right (m := 1) (by decide)).differentiable (by decide)
        (z - θ))).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp only; exact real_inner_comm _ _)
  refine ⟨?_, ?_⟩
  · rw [hψ_eq]; exact (hdiff_inner.comp z ((hasFDerivAt_id z).sub_const θ).differentiableAt).neg
  · rw [hψ_eq, show (fun w ↦ -⟪gradient (Real.log ∘ q) (w - θ), ej j⟫_ℝ) =
        -(fun w ↦ ⟪gradient (Real.log ∘ q) (w - θ), ej j⟫_ℝ) from rfl, TauCeti.gradient_neg]
    change -gradient (fun w ↦ ⟪gradient (Real.log ∘ q) (w - θ), ej j⟫_ℝ) z = _
    rw [gradient_sub_const_eq hdiff_inner, gradient_inner_gradient_eq hcd2 (ej j) (z - θ)]

private lemma grad_log_loc {q : E p → ℝ} (hq_cd : ContDiff ℝ 3 q) (hq_pos : ∀ x, 0 < q x)
    (θ z : E p) :
    (q (z - θ))⁻¹ • euclidGradL (fun w ↦ q (w - θ)) z = gradient (Real.log ∘ q) (z - θ) := by
  have hqLoc : DifferentiableAt ℝ (fun w ↦ q (w - θ)) z :=
    ((hq_cd.differentiable (by decide)) (z - θ)).comp z
      ((hasFDerivAt_id z).sub_const θ).differentiableAt
  rw [euclidGradL_def, ← gradient_log_eq hqLoc (hq_pos (z - θ)).ne']; exact gradient_sub_const_eq
    ((hq_cd.log fun w ↦ (hq_pos w).ne').differentiable (by decide) (z - θ))

private lemma steinDiff_loc_fisherScore {q : E p → ℝ} (hq_cd : ContDiff ℝ 3 q)
    (hq_pos : ∀ x, 0 < q x) (θ z : E p) (j : Fin p) : steinDiff euclidGradL (fun ϑ w ↦ q (w - ϑ)) θ
      (fun w ↦ partialDeriv j (fun ϑ ↦ Real.log (q (w - ϑ))) θ) z =
      -fderiv ℝ (gradient (Real.log ∘ q)) (z - θ) (ej j) := by
  obtain ⟨hψ_diff, hgrad_ψ⟩ := locationModel_fisherScore_grad hq_cd hq_pos θ z j
  have hqLoc : DifferentiableAt ℝ (fun w ↦ q (w - θ)) z :=
    ((hq_cd.differentiable (by decide)) (z - θ)).comp z
      ((hasFDerivAt_id z).sub_const θ).differentiableAt
  rw [steinDiff_def, euclidGradL_def, euclidGradL_def, gradient_mul_eq hψ_diff hqLoc,
    add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hq_pos (z - θ)).ne', one_smul]
  exact hgrad_ψ

private lemma locationModel_yHess_fisherScore_eq {q : E p → ℝ} (hq_cd : ContDiff ℝ 3 q)
    (hq_pos : ∀ x, 0 < q x)
    (hq_negDef : ∀ x (v : E p), v ≠ 0 → ⟪fderiv ℝ (gradient (Real.log ∘ q)) x v, v⟫_ℝ < 0)
    (θ z : E p) (j : Fin p) : let h : E p → E p → ℝ := fun _ y ↦ -(fenchelConjugate (innerₗ (E p))
      (fun w ↦ (-Real.log (q w) : EReal)) (-y)).toReal
    let qLoc : E p → E p → ℝ := fun ϑ w ↦ q (w - ϑ)
    yHess h z ((qLoc θ z)⁻¹ • euclidGradL (qLoc θ) z) (steinDiff euclidGradL qLoc θ
        (fun w ↦ partialDeriv j (fun ϑ ↦ Real.log (qLoc ϑ w)) θ) z) = -ej j := by
  intro h qLoc
  rw [steinDiff_loc_fisherScore hq_cd hq_pos θ z j, grad_log_loc hq_cd hq_pos θ z, map_neg,
    yHess_neg_fenchelConjugate_neg_log hq_cd hq_pos hq_negDef]
  obtain ⟨e, he_coe⟩ := neg_hess_equiv hq_negDef (z - θ)
  have hH : fderiv ℝ (gradient (Real.log ∘ q)) (z - θ) = -(e : E p →L[ℝ] E p) := by
    rw [he_coe, neg_neg]
  rw [hH, (neg_clm_isInvertible e).inverse_apply_self]

/-- **Stein operator on Fisher scores for location families
(`prp:AsymptoticEfficiencyExampleScoreMatching`).**
`A_θ (∂_{θ_j} log q_θ)(x) = -∂_{θ_j} log q_θ(x)`. -/
theorem locationModel_steinOp_fisherScore_eq {q : EuclideanSpace ℝ (Fin p) → ℝ}
    (hq_cd : ContDiff ℝ 3 q) (hq_pos : ∀ x, 0 < q x)
    (hq_negDef : ∀ x (v : EuclideanSpace ℝ (Fin p)), v ≠ 0 →
      ⟪fderiv ℝ (gradient (Real.log ∘ q)) x v, v⟫_ℝ < 0)
    (θ x : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    let h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ :=
      fun _ y ↦ -(fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin p)))
        (fun w ↦ (-Real.log (q w) : EReal)) (-y)).toReal
    let qLoc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ := fun ϑ z ↦ q (z - ϑ)
    steinOp euclidGradL euclidDivLStar h qLoc θ
      (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (qLoc ϑ z)) θ) x =
      -partialDeriv j (fun ϑ ↦ Real.log (qLoc ϑ x)) θ := by
  intro h qLoc; have hlog_diff := (hq_cd.log fun w ↦ (hq_pos w).ne').differentiable (by decide)
  have hV : (fun z ↦ yHess h z ((qLoc θ z)⁻¹ • euclidGradL (qLoc θ) z) (steinDiff euclidGradL qLoc θ
        (fun w ↦ partialDeriv j (fun ϑ ↦ Real.log (qLoc ϑ w)) θ) z)) = fun _ ↦ -ej j :=
    funext fun z ↦ locationModel_yHess_fisherScore_eq hq_cd hq_pos hq_negDef θ z j
  rw [steinOp_def, euclidDivLStar_def, hV, euclidDiv_const, neg_zero, zero_sub, congrFun hV x,
    grad_log_loc hq_cd hq_pos θ x, inner_neg_left, neg_neg, ej, EuclideanSpace.inner_single_left,
    gradient_eq_partialDeriv]
  change (starRingEnd ℝ) 1 * partialDeriv j (fun w ↦ Real.log (q w)) (x - θ) =
    -partialDeriv j (fun ϑ ↦ Real.log (q (x - ϑ))) θ
  rw [partialDeriv_const_sub_eq (hlog_diff (x - θ)) j, conj_trivial, one_mul, neg_neg]

private lemma integral_partialDeriv_eq_zero_of_integrable {f : E p → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_int : Integrable f volume) (j : Fin p)
    (hf'_int : Integrable (partialDeriv j f) volume) : ∫ x : E p, partialDeriv j f x = 0 := by
  cases p with
  | zero => exact j.elim0
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
    have he : MeasurePreserving e :=
      ((PiLp.volume_preserving_ofLp (Fin (n + 1))).symm
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm).comp
        ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm _)
    have he_apply : ∀ (t : ℝ) (y : Fin n → ℝ),
        e (t, y) = WithLp.toLp 2 (j.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) 0 y) +
          t • ej j := fun t y ↦ by
      ext k; simp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        MeasurableEquiv.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ej,
        EuclideanSpace.single, PiLp.single_apply]
      change Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ ℝ) j (t, y) k =
        j.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) 0 y k + t * if k = j then 1 else 0
      rw [Fin.insertNthEquiv_apply]
      refine Fin.succAboveCases j (by simp) (fun m ↦ by simp [Fin.succAbove_ne]) k
    have hF_int : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ f (e z)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact (he.integrable_comp_emb e.measurableEmbedding).mpr hf_int
    have hF'_int :
        Integrable (fun z : ℝ × (Fin n → ℝ) ↦ partialDeriv j f (e z)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (he.integrable_comp_emb e.measurableEmbedding).mpr hf'_int
    have hLine : ∀ (y : Fin n → ℝ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ f (e (s, y))) (partialDeriv j f (e (t, y))) t := fun y t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦
          WithLp.toLp 2 (j.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) 0 y) + s • ej j) (ej j) t := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (ej j)).const_add
          (WithLp.toLp 2 (j.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) 0 y))
      have hcomp := (hf_diff _).hasFDerivAt.comp_hasDerivAt t hlin
      dsimp only [ej] at he_apply hcomp
      rw [← he_apply t y, ← partialDeriv_def] at hcomp
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_apply]; rw [he_apply s y])
    rw [← he.integral_comp' (partialDeriv j f), Measure.volume_eq_prod,
      integral_prod_symm _ hF'_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF_int.prod_left_ae, hF'_int.prod_left_ae] with y hyf hyf'
    exact integral_eq_zero_of_hasDerivAt_of_integrable (hLine y) hyf' hyf

/-- **Stein score property for location families (`prp:AsymptoticEfficiencyExampleScoreMatching`).**
For `h(x, y) = -(-log q)*(-y)` and `q_θ(x) = q(x - θ)`, the Fisher score
`ψ_{θ, j}(x) = ∂_{θ_j} log q_θ(x)` is a Stein score function (`IsSteinScore`). -/
theorem locationModel_isSteinScore {q : EuclideanSpace ℝ (Fin p) → ℝ}
    (hq_cd : ContDiff ℝ 3 q) (hq_pos : ∀ x, 0 < q x) (hq_int : Integrable q volume)
    (hq_negDef : ∀ x (v : EuclideanSpace ℝ (Fin p)), v ≠ 0 →
      ⟪fderiv ℝ (gradient (Real.log ∘ q)) x v, v⟫_ℝ < 0)
    {domL : Set (EuclideanSpace ℝ (Fin p) → ℝ)}
    {domLStar : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))}
    (θ : EuclideanSpace ℝ (Fin p)) (j : Fin p) (hq_deriv_int : Integrable (partialDeriv j q) volume)
    (hq_fisher_Lp : MemLp (fun z ↦ partialDeriv j (Real.log ∘ q) z) 2 (modelMeasure volume q))
    (hq_hess_int : Integrable (fun z ↦
      q z * ⟪fderiv ℝ (gradient (Real.log ∘ q)) z (EuclideanSpace.single j (1 : ℝ)),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ) volume)
    (hDomL : (fun z ↦ -partialDeriv j q (z - θ)) ∈ domL)
    (hDomLStar : (fun _ : EuclideanSpace ℝ (Fin p) ↦ -EuclideanSpace.single j (1 : ℝ)) ∈ domLStar) :
    let h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ :=
      fun _ y ↦ -(fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin p)))
        (fun w ↦ (-Real.log (q w) : EReal)) (-y)).toReal
    let qLoc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ := fun ϑ z ↦ q (z - ϑ)
    IsSteinScore volume qLoc domL euclidGradL domLStar euclidDivLStar h θ j
      (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (qLoc ϑ z)) θ) := by
  intro h qLoc; let ψ := fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (qLoc ϑ z)) θ
  let V := fun z ↦ yHess h z ((qLoc θ z)⁻¹ • euclidGradL (qLoc θ) z)
    (steinDiff euclidGradL qLoc θ ψ z)
  have hlog_cd := hq_cd.log fun w ↦ (hq_pos w).ne'
  have hlog_diff := hlog_cd.differentiable (by decide)
  have hq_diff := hq_cd.differentiable (by decide)
  have hψ_eq : ∀ z, ψ z = -partialDeriv j (Real.log ∘ q) (z - θ) := fun z ↦ by
    change partialDeriv j (fun ϑ ↦ (Real.log ∘ q) (z - ϑ)) θ = _
    exact partialDeriv_const_sub_eq (hlog_diff (z - θ)) j
  have hψ_mul_q : (fun z ↦ ψ z * qLoc θ z) = fun z ↦ -partialDeriv j q (z - θ) := by
    ext z; rw [hψ_eq z]
    change -partialDeriv j (Real.log ∘ q) (z - θ) * q (z - θ) = -partialDeriv j q (z - θ)
    have hfd := (hq_diff (z - θ)).hasFDerivAt.log (hq_pos (z - θ)).ne'; rw [partialDeriv_def]
    change -(fderiv ℝ (fun w ↦ Real.log (q w)) (z - θ)) (ej j) * q (z - θ) =
      -partialDeriv j q (z - θ)
    rw [hfd.fderiv, smul_apply, smul_eq_mul]; dsimp only [ej]; rw [← partialDeriv_def]
    field_simp [(hq_pos (z - θ)).ne']
  have hψ_inner_eq : ∀ z, ψ z = -⟪gradient (Real.log ∘ q) (z - θ), ej j⟫_ℝ := fun z ↦ by
    rw [hψ_eq z, ← gradient_eq_partialDeriv, ej, EuclideanSpace.inner_single_right]; simp
  have hψ_Lp : MemLp ψ 2 (modelMeasure volume (qLoc θ)) := by
    have hψ_cont : Continuous ψ := by
      rw [show ψ = fun z ↦ -⟪gradient (Real.log ∘ q) (z - θ), ej j⟫_ℝ from funext hψ_inner_eq]
      exact (((hlog_cd.of_le (m := 2) (by decide)).gradient_right (m := 1)
        (by decide)).continuous.comp (continuous_id.sub continuous_const)).inner
        continuous_const |>.neg
    have hqLoc_meas : AEMeasurable (qLoc θ) volume :=
      ((hq_cd.continuous.comp (continuous_id.sub continuous_const)).measurable).aemeasurable
    rw [memLp_two_iff_integrable_sq hψ_cont.aestronglyMeasurable, modelMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hqLoc_meas
        (Eventually.of_forall fun z ↦ (hq_pos (z - θ)).le)]
    have hsq : Integrable (fun z ↦ q z * partialDeriv j (Real.log ∘ q) z ^ 2) volume := by
      have h1 := hq_fisher_Lp.integrable_sq
      rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
        hq_cd.continuous.measurable.aemeasurable (Eventually.of_forall fun z ↦ (hq_pos z).le)] at h1
      exact h1.congr (Eventually.of_forall fun z ↦ by simp only [smul_eq_mul])
    exact (hsq.comp_sub_right θ).congr (Eventually.of_forall fun z ↦ by
      dsimp only [qLoc]; rw [hψ_eq z, neg_sq, smul_eq_mul])
  have hV_eq : V = fun _ ↦ -ej j :=
    funext fun z ↦ locationModel_yHess_fisherScore_eq hq_cd hq_pos hq_negDef θ z j
  refine ⟨⟨hψ_Lp, ?_, ?_, ?_, ?_, ?_⟩, Eventually.of_forall fun x ↦ ?_, ?_⟩
  · rw [hψ_mul_q]; exact hDomL
  · change V ∈ domLStar; rw [hV_eq]; exact hDomLStar
  · change MemLp (euclidDivLStar V) 2 (modelMeasure volume (qLoc θ)); rw [hV_eq]
    exact (MemLp.zero : MemLp (0 : E p → ℝ) 2 (modelMeasure volume (qLoc θ))).ae_eq
      (Eventually.of_forall fun z ↦ by simp [euclidDivLStar_def, euclidDiv_const])
  · change MemLp (fun z ↦ ⟪V z, (qLoc θ z)⁻¹ • euclidGradL (qLoc θ) z⟫_ℝ) 2
      (modelMeasure volume (qLoc θ))
    rw [hV_eq, show (fun z ↦ ⟪-ej j, (qLoc θ z)⁻¹ • euclidGradL (qLoc θ) z⟫_ℝ) = ψ from
      funext fun z ↦ by
        rw [grad_log_loc hq_cd hq_pos θ z, inner_neg_left,
          real_inner_comm, hψ_inner_eq z]]
    exact hψ_Lp
  · change Integrable (fun z ↦ qLoc θ z * ⟪V z, steinDiff euclidGradL qLoc θ ψ z⟫_ℝ) volume
    rw [show (fun z ↦ qLoc θ z * ⟪V z, steinDiff euclidGradL qLoc θ ψ z⟫_ℝ) =
        fun z ↦ q (z - θ) *
          ⟪fderiv ℝ (gradient (Real.log ∘ q)) (z - θ) (ej j), ej j⟫_ℝ from
      funext fun z ↦ by
        dsimp only [qLoc]
        rw [congrFun hV_eq z, steinDiff_loc_fisherScore hq_cd hq_pos θ z j, inner_neg_left,
          inner_neg_right, neg_neg, real_inner_comm]]
    exact hq_hess_int.comp_sub_right θ
  · exact locationModel_steinOp_fisherScore_eq hq_cd hq_pos hq_negDef θ x j
  · rw [densityExpect_def, show (fun z ↦ qLoc θ z * ψ z) = fun z ↦ ψ z * qLoc θ z from
        funext fun z ↦ mul_comm _ _, hψ_mul_q, integral_neg,
      integral_sub_right_eq_self (partialDeriv j q) θ,
      integral_partialDeriv_eq_zero_of_integrable hq_diff hq_int j hq_deriv_int, neg_zero]

/-- **Nonsingular span matrix `Λ = 1` for location families
(`prp:AsymptoticEfficiencyExampleScoreMatching`).** -/
theorem locationModel_fisherScore_span_eq
    (q : EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    let qLoc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ := fun ϑ z ↦ q (z - ϑ)
    let ψ : Fin p → EuclideanSpace ℝ (Fin p) → ℝ :=
      fun k z ↦ partialDeriv k (fun ϑ ↦ Real.log (qLoc ϑ z)) θ
    IsUnit (1 : Matrix (Fin p) (Fin p) ℝ) ∧
      ∀ j : Fin p, (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (qLoc ϑ z)) θ) =ᵐ[volume]
        fun z ↦ ∑ k : Fin p, (1 : Matrix (Fin p) (Fin p) ℝ) j k * ψ k z :=
  ⟨isUnit_one, fun j ↦ Eventually.of_forall fun z ↦ by simp [Matrix.one_apply]⟩

/-- Concrete scalar domain `W^{1, 1}(ℝ^p) ∩ C^1` of differentiable integrable functions with
integrable partial derivatives on `ℝ^p` (Section 5.1). -/
def euclidDomL (p : ℕ) : Set (EuclideanSpace ℝ (Fin p) → ℝ) :=
  {q | Differentiable ℝ q ∧ Integrable q volume ∧
    ∀ j : Fin p, Integrable (partialDeriv j q) volume}

/-- Concrete `C^1_b` vector-field domain of continuously differentiable vector fields with bounded
values and bounded Fréchet derivatives on `ℝ^p` (Section 5.1). -/
def euclidDomLStar (p : ℕ) :
    Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
  {V | ContDiff ℝ 1 V ∧ (∃ C : ℝ, ∀ x, ‖V x‖ ≤ C) ∧
    ∃ C' : ℝ, ∀ x, ‖fderiv ℝ V x‖ ≤ C'}

theorem const_mem_euclidDomLStar (c : EuclideanSpace ℝ (Fin p)) :
    (fun _ : EuclideanSpace ℝ (Fin p) ↦ c) ∈ euclidDomLStar p :=
  ⟨contDiff_const, ⟨‖c‖, fun _ ↦ le_rfl⟩, ⟨0, fun _ ↦ by simp⟩⟩

/-- Linearity of `euclidGradL` on `euclidDomL p`. -/
theorem euclidGrad_isLinearOp : IsLinearOp (euclidDomL p) euclidGradL := by
  refine ⟨⟨differentiable_const 0, integrable_zero _ _ _,
      fun j ↦ by
        rw [show partialDeriv j (0 : E p → ℝ) = 0 from funext fun x ↦ partialDeriv_const j 0 x]
        exact integrable_zero (E p) ℝ volume⟩,
    fun {q₁ q₂} h₁ h₂ ↦ ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun j ↦ ?_⟩,
    fun c {q} hq ↦ ⟨hq.1.const_smul c, hq.2.1.smul c, fun j ↦ ?_⟩,
    fun {q₁ q₂} h₁ h₂ ↦ ?_,
    fun c {q} _ ↦ ?_⟩
  · refine ((h₁.2.2 j).add (h₂.2.2 j)).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, partialDeriv_def]
    rw [((h₁.1 x).hasFDerivAt.add (h₂.1 x).hasFDerivAt).fderiv, add_apply]
  · refine ((hq.2.2 j).smul c).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [partialDeriv_def, fderiv_const_smul_field, Pi.smul_apply, smul_apply]
  · ext x j
    simp only [euclidGradL_def, Pi.add_apply, TauCeti.gradient_add (h₁.1 x) (h₂.1 x),
      PiLp.add_apply]
  · ext x j
    have hsmul : gradient (c • q) x = c • gradient q x := by
      apply (InnerProductSpace.toDual ℝ (E p)).injective
      rw [toDual_gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul, toDual_gradient]
    simp only [euclidGradL_def, hsmul, Pi.smul_apply]

/-- Linearity of `euclidDivLStar` on `euclidDomLStar p`. -/
theorem euclidDiv_isLinearOp : IsLinearOp (euclidDomLStar p) euclidDivLStar := by
  refine ⟨const_mem_euclidDomLStar 0,
    fun {V₁ V₂} h₁ h₂ ↦ ?_,
    fun c {V} h ↦ ?_,
    fun {V₁ V₂} h₁ h₂ ↦ ?_,
    fun c {V} _ ↦ ?_⟩
  · rcases h₁.2.1 with ⟨C₁, hC₁⟩; rcases h₂.2.1 with ⟨C₂, hC₂⟩
    rcases h₁.2.2 with ⟨C₁', hC₁'⟩; rcases h₂.2.2 with ⟨C₂', hC₂'⟩
    refine ⟨h₁.1.add h₂.1,
      ⟨C₁ + C₂, fun x ↦ (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩,
      ⟨C₁' + C₂', fun x ↦ ?_⟩⟩
    have hd1 := h₁.1.differentiable one_ne_zero x
    have hd2 := h₂.1.differentiable one_ne_zero x
    rw [(hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv]
    exact (norm_add_le _ _).trans (add_le_add (hC₁' x) (hC₂' x))
  · rcases h.2.1 with ⟨C, hC⟩; rcases h.2.2 with ⟨C', hC'⟩
    refine ⟨h.1.const_smul c,
      ⟨|c| * C, fun x ↦ by
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩,
      ⟨|c| * C', fun x ↦ by
        rw [fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC' x) (abs_nonneg c)⟩⟩
  · ext x
    simp only [euclidDivLStar_def, euclidDiv_def, Pi.add_apply]
    have hsum : ∑ j : Fin p, partialDeriv j (fun w ↦ (V₁ w + V₂ w) j) x =
        ∑ j : Fin p, partialDeriv j (fun w ↦ V₁ w j) x +
          ∑ j : Fin p, partialDeriv j (fun w ↦ V₂ w j) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let proj_j := EuclideanSpace.proj (𝕜 := ℝ) j
      have hd1 : DifferentiableAt ℝ (fun w ↦ V₁ w j) x :=
        proj_j.differentiableAt.comp x (h₁.1.differentiable one_ne_zero x)
      have hd2 : DifferentiableAt ℝ (fun w ↦ V₂ w j) x :=
        proj_j.differentiableAt.comp x (h₂.1.differentiable one_ne_zero x)
      change partialDeriv j ((fun w ↦ V₁ w j) + (fun w ↦ V₂ w j)) x =
        partialDeriv j (fun w ↦ V₁ w j) x + partialDeriv j (fun w ↦ V₂ w j) x
      simp only [partialDeriv_def]
      rw [(hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv, add_apply]
    rw [hsum]; ring
  · ext x
    simp only [euclidDivLStar_def, euclidDiv_def, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin p, partialDeriv j (fun w ↦ (c • V w) j) x =
        c * ∑ j : Fin p, partialDeriv j (fun w ↦ V w j) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change partialDeriv j (c • fun w ↦ V w j) x = c * partialDeriv j (fun w ↦ V w j) x
      simp only [partialDeriv_def, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [hsum]; ring

/-- **Integration-by-parts adjointness `(∇_x, -div_x)` on `(ℝ^p, volume)` (Section 5.1).** -/
theorem euclidGrad_isAdjointPair :
    IsAdjointPair volume (euclidDomL p) euclidGradL (euclidDomLStar p) euclidDivLStar := by
  intro q hq V hV hInt1 hInt2
  rcases hV.2.1 with ⟨C, hC⟩
  rcases hV.2.2 with ⟨C', hC'⟩
  have hV_diff := hV.1.differentiable one_ne_zero
  let M : ℝ := max C 0
  let M' : ℝ := max C' 0
  have hM_nn : 0 ≤ M := le_max_right C 0
  have hM'_nn : 0 ≤ M' := le_max_right C' 0
  have hV_le : ∀ x, ‖V x‖ ≤ M := fun x ↦ (hC x).trans (le_max_left C 0)
  have hfV_le : ∀ x, ‖fderiv ℝ V x‖ ≤ M' := fun x ↦ (hC' x).trans (le_max_left C' 0)
  have hpt_prod : ∀ (j : Fin p) (x : E p),
      partialDeriv j (fun w ↦ q w * V w j) x =
        q x * partialDeriv j (fun w ↦ V w j) x + V x j * partialDeriv j q x := fun j x ↦ by
    let proj_j := EuclideanSpace.proj (𝕜 := ℝ) j
    have hVj : DifferentiableAt ℝ (fun w ↦ V w j) x := proj_j.differentiableAt.comp x (hV_diff x)
    rw [partialDeriv_def, show (fun w ↦ q w * V w j) = q * (fun w ↦ V w j) from rfl,
      ((hq.1 x).hasFDerivAt.mul hVj.hasFDerivAt).fderiv, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← partialDeriv_def, ← partialDeriv_def]
  have hInt_term : ∀ j : Fin p, Integrable (partialDeriv j (fun w ↦ q w * V w j)) volume :=
    fun j ↦ by
      let proj_j := EuclideanSpace.proj (𝕜 := ℝ) j
      have hpV_eq : ∀ x, partialDeriv j (fun w ↦ V w j) x = proj_j (fderiv ℝ V x (ej j)) :=
        fun x ↦ by
          rw [partialDeriv_def, show (fun w ↦ V w j) = proj_j ∘ V from rfl,
            (proj_j.hasFDerivAt.comp x (hV_diff x).hasFDerivAt).fderiv,
            ContinuousLinearMap.comp_apply]
          rfl
      have hpV_cont : Continuous (fun x ↦ partialDeriv j (fun w ↦ V w j) x) := by
        rw [funext hpV_eq]
        exact proj_j.continuous.comp
          ((ContinuousLinearMap.apply ℝ (E p) (ej j)).continuous.comp
            (hV.1.continuous_fderiv one_ne_zero))
      have hi1 : Integrable (fun x ↦ q x * partialDeriv j (fun w ↦ V w j) x) volume := by
        refine (hq.2.1.norm.const_mul (‖proj_j‖ * (M' * ‖ej j‖))).mono'
          (hq.1.continuous.mul hpV_cont).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul, hpV_eq x, mul_comm ‖q x‖]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (proj_j.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (((fderiv ℝ V x).le_opNorm (ej j)).trans
            (mul_le_mul_of_nonneg_right (hfV_le x) (norm_nonneg _))) (norm_nonneg _))
      have hi2 : Integrable (fun x ↦ V x j * partialDeriv j q x) volume := by
        refine ((hq.2.2 j).norm.const_mul (‖proj_j‖ * M)).mono'
          ((proj_j.continuous.comp hV.1.continuous).aestronglyMeasurable.mul
            (hq.2.2 j).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul ((proj_j.le_opNorm (V x)).trans
          (mul_le_mul_of_nonneg_left (hV_le x) (norm_nonneg _))) le_rfl
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM_nn)
      exact (hi1.add hi2).congr (Eventually.of_forall fun x ↦ (hpt_prod j x).symm)
  have hZero_j : ∀ j : Fin p, ∫ x : E p, partialDeriv j (fun w ↦ q w * V w j) x = 0 := fun j ↦ by
    let proj_j := EuclideanSpace.proj (𝕜 := ℝ) j
    have hg_diff : Differentiable ℝ (fun w ↦ q w * V w j) :=
      hq.1.mul (proj_j.differentiable.comp hV_diff)
    have hg_int : Integrable (fun w ↦ q w * V w j) volume := by
      refine (hq.2.1.norm.const_mul (‖proj_j‖ * M)).mono'
        hg_diff.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [norm_mul, mul_comm ‖q x‖]
      exact mul_le_mul_of_nonneg_right
        ((proj_j.le_opNorm (V x)).trans (mul_le_mul_of_nonneg_left (hV_le x) (norm_nonneg _)))
        (norm_nonneg _)
    exact integral_partialDeriv_eq_zero_of_integrable hg_diff hg_int j (hInt_term j)
  have hpt : ∀ x : E p,
      q x * euclidDivLStar V x - ⟪V x, euclidGradL q x⟫_ℝ =
        -∑ j : Fin p, partialDeriv j (fun w ↦ q w * V w j) x := fun x ↦ by
    have hinner : ⟪V x, euclidGradL q x⟫_ℝ = ∑ j : Fin p, V x j * partialDeriv j q x := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [euclidGradL_def, gradient_eq_partialDeriv]
      simp [mul_comm]
    rw [euclidDivLStar_def, euclidDiv_def, mul_neg, Finset.mul_sum, hinner,
      show ∑ j : Fin p, partialDeriv j (fun w ↦ q w * V w j) x =
        ∑ j : Fin p, q x * partialDeriv j (fun w ↦ V w j) x +
          ∑ j : Fin p, V x j * partialDeriv j q x by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ hpt_prod j x]
    ring
  rw [← sub_eq_zero, ← integral_sub hInt1 hInt2, show (fun x ↦ q x * euclidDivLStar V x -
      ⟪V x, euclidGradL q x⟫_ℝ) = fun x ↦ -∑ j : Fin p, partialDeriv j (fun w ↦ q w * V w j) x
      from funext hpt, integral_neg, integral_finsetSum _ fun j _ ↦ hInt_term j]
  simp [hZero_j]

private lemma steinDiff_loc_wassersteinScore {q : E p → ℝ} (hq_cd : ContDiff ℝ 1 q)
    (hq_pos : ∀ x, 0 < q x) (θ z : E p) (j : Fin p) :
    steinDiff euclidGradL (fun ϑ w ↦ q (w - ϑ)) θ (fun w ↦ w j - θ j) z = ej j := by
  let proj_j := EuclideanSpace.proj (𝕜 := ℝ) j
  have hfd : HasFDerivAt (fun w : E p ↦ w j - θ j) proj_j z :=
    proj_j.hasFDerivAt.sub_const (θ j)
  have hgrad : gradient (fun w : E p ↦ w j - θ j) z = ej j := by
    apply (InnerProductSpace.toDual ℝ (E p)).injective
    rw [toDual_gradient]
    rw [hfd.fderiv]
    ext v; simp [proj_j, ej, EuclideanSpace.single, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left]
  have hqLoc : DifferentiableAt ℝ (fun w ↦ q (w - θ)) z :=
    ((hq_cd.differentiable one_ne_zero) (z - θ)).comp z
      ((hasFDerivAt_id z).sub_const θ).differentiableAt
  rw [steinDiff_def, euclidGradL_def, euclidGradL_def,
    gradient_mul_eq hfd.differentiableAt hqLoc, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (hq_pos (z - θ)).ne', one_smul, hgrad]

/-- **Wasserstein score operator equation for location families
(Section 5.1, Remark on Wasserstein geometry).**
Under standard Hyvärinen score matching (`h(x, y) = -1/2 ‖y‖^2`), the shape-independent
Wasserstein score `ψ_{θ, j}(x) = x_j - θ_j` satisfies `A_θ ψ_{θ, j}(x) = -∂_{θ_j} log q_θ(x)` for
any smooth positive base density `q`. -/
theorem locationModel_steinOp_wassersteinScore_eq {q : EuclideanSpace ℝ (Fin p) → ℝ}
    (hq_cd : ContDiff ℝ 1 q) (hq_pos : ∀ x, 0 < q x)
    (θ x : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    let qLoc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ := fun ϑ z ↦ q (z - ϑ)
    steinOp euclidGradL euclidDivLStar scoreMatchingH qLoc θ (fun z ↦ z j - θ j) x =
      -partialDeriv j (fun ϑ ↦ Real.log (qLoc ϑ x)) θ := by
  intro qLoc
  have hlog_diff := (hq_cd.log fun w ↦ (hq_pos w).ne').differentiable one_ne_zero
  have hqLoc_diff : DifferentiableAt ℝ (fun w ↦ q (w - θ)) x :=
    ((hq_cd.differentiable one_ne_zero) (x - θ)).comp x
      ((hasFDerivAt_id x).sub_const θ).differentiableAt
  have hgrad_log : (qLoc θ x)⁻¹ • euclidGradL (qLoc θ) x = gradient (Real.log ∘ q) (x - θ) := by
    rw [euclidGradL_def, ← gradient_log_eq hqLoc_diff (hq_pos (x - θ)).ne']
    exact gradient_sub_const_eq (hlog_diff (x - θ))
  have hV : (fun z ↦ yHess scoreMatchingH z ((qLoc θ z)⁻¹ • euclidGradL (qLoc θ) z)
        (steinDiff euclidGradL qLoc θ (fun w ↦ w j - θ j) z)) = fun _ ↦ -ej j :=
    funext fun z ↦ by
      rw [yHess_scoreMatchingH_apply, steinDiff_loc_wassersteinScore hq_cd hq_pos θ z j]
  rw [steinOp_def, euclidDivLStar_def, hV, euclidDiv_const, neg_zero, zero_sub, congrFun hV x,
    hgrad_log, inner_neg_left, neg_neg, ej, EuclideanSpace.inner_single_left,
    gradient_eq_partialDeriv]
  change (starRingEnd ℝ) 1 * partialDeriv j (fun w ↦ Real.log (q w)) (x - θ) =
    -partialDeriv j (fun ϑ ↦ Real.log (q (x - ϑ))) θ
  rw [partialDeriv_const_sub_eq (hlog_diff (x - θ)) j, conj_trivial, one_mul, neg_neg]

/-- **Stein score property of the Wasserstein score `ψ_{θ, j}(x) = x_j - θ_j` for zero-mean
location families (Section 5.1, Remark on Wasserstein geometry).** -/
theorem locationModel_wassersteinScore_isSteinScore {q : EuclideanSpace ℝ (Fin p) → ℝ}
    (hq_cd : ContDiff ℝ 1 q) (hq_pos : ∀ x, 0 < q x) (hq_int : Integrable q volume)
    (j : Fin p)
    (hq_mean : ∫ w : EuclideanSpace ℝ (Fin p), q w * w j = 0)
    (hq_var : MemLp (fun w : EuclideanSpace ℝ (Fin p) ↦ w j) 2 (modelMeasure volume q))
    (hq_fisher_Lp : MemLp (fun z ↦ partialDeriv j (Real.log ∘ q) z) 2 (modelMeasure volume q))
    {domL : Set (EuclideanSpace ℝ (Fin p) → ℝ)}
    {domLStar : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))}
    (θ : EuclideanSpace ℝ (Fin p))
    (hDomL : (fun z ↦ (z j - θ j) * q (z - θ)) ∈ domL)
    (hDomLStar : (fun _ : EuclideanSpace ℝ (Fin p) ↦ -EuclideanSpace.single j (1 : ℝ)) ∈ domLStar) :
    let qLoc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ := fun ϑ z ↦ q (z - ϑ)
    IsSteinScore volume qLoc domL euclidGradL domLStar euclidDivLStar scoreMatchingH θ j
      (fun z ↦ z j - θ j) := by
  intro qLoc
  let ψ : E p → ℝ := fun z ↦ z j - θ j
  let V : E p → E p := fun z ↦ yHess scoreMatchingH z ((qLoc θ z)⁻¹ • euclidGradL (qLoc θ) z)
    (steinDiff euclidGradL qLoc θ ψ z)
  have hlog_cd := hq_cd.log fun w ↦ (hq_pos w).ne'
  have hlog_diff := hlog_cd.differentiable one_ne_zero
  have hqLoc_meas : AEMeasurable (qLoc θ) volume :=
    ((hq_cd.continuous.comp (continuous_id.sub continuous_const)).measurable).aemeasurable
  have hψ_Lp : MemLp ψ 2 (modelMeasure volume (qLoc θ)) := by
    have hψ_cont : Continuous ψ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).sub continuous_const
    rw [memLp_two_iff_integrable_sq hψ_cont.aestronglyMeasurable, modelMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hqLoc_meas
        (Eventually.of_forall fun z ↦ (hq_pos (z - θ)).le)]
    have hsq : Integrable (fun w : E p ↦ q w * (w j) ^ 2) volume := by
      have h1 := hq_var.integrable_sq
      rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
        hq_cd.continuous.measurable.aemeasurable (Eventually.of_forall fun w ↦ (hq_pos w).le)] at h1
      exact h1.congr (Eventually.of_forall fun w ↦ by simp only [smul_eq_mul])
    exact (hsq.comp_sub_right θ).congr (Eventually.of_forall fun z ↦ by
      dsimp only [qLoc, ψ]; simp [PiLp.sub_apply, smul_eq_mul])
  have hfisher_Lp_θ : MemLp (fun z ↦ -partialDeriv j (Real.log ∘ q) (z - θ)) 2
      (modelMeasure volume (qLoc θ)) := by
    have hf_cont : Continuous (fun z : E p ↦ -partialDeriv j (Real.log ∘ q) (z - θ)) := by
      have heq : (fun z : E p ↦ -partialDeriv j (Real.log ∘ q) (z - θ)) =
          fun z ↦ -⟪gradient (Real.log ∘ q) (z - θ), ej j⟫_ℝ :=
        funext fun z ↦ by
          rw [← gradient_eq_partialDeriv, ej, EuclideanSpace.inner_single_right]; simp
      rw [heq]
      exact (((hlog_cd.gradient_right (m := 0) (by decide)).continuous.comp
        (continuous_id.sub continuous_const)).inner continuous_const).neg
    rw [memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable, modelMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hqLoc_meas
        (Eventually.of_forall fun z ↦ (hq_pos (z - θ)).le)]
    have hsq : Integrable (fun w ↦ q w * partialDeriv j (Real.log ∘ q) w ^ 2) volume := by
      have h1 := hq_fisher_Lp.integrable_sq
      rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
        hq_cd.continuous.measurable.aemeasurable (Eventually.of_forall fun w ↦ (hq_pos w).le)] at h1
      exact h1.congr (Eventually.of_forall fun w ↦ by simp only [smul_eq_mul])
    exact (hsq.comp_sub_right θ).congr (Eventually.of_forall fun z ↦ by
      dsimp only [qLoc]; rw [neg_sq, smul_eq_mul])
  have hV_eq : V = fun _ ↦ -ej j :=
    funext fun z ↦ by
      dsimp only [V, ψ]
      rw [yHess_scoreMatchingH_apply, steinDiff_loc_wassersteinScore hq_cd hq_pos θ z j]
  refine ⟨⟨hψ_Lp, hDomL, ?_, ?_, ?_, ?_⟩, Eventually.of_forall fun x ↦ ?_, ?_⟩
  · change V ∈ domLStar; rw [hV_eq]; exact hDomLStar
  · change MemLp (euclidDivLStar V) 2 (modelMeasure volume (qLoc θ)); rw [hV_eq]
    exact (MemLp.zero : MemLp (0 : E p → ℝ) 2 (modelMeasure volume (qLoc θ))).ae_eq
      (Eventually.of_forall fun z ↦ by simp [euclidDivLStar_def, euclidDiv_const])
  · change MemLp (fun z ↦ ⟪V z, (qLoc θ z)⁻¹ • euclidGradL (qLoc θ) z⟫_ℝ) 2
      (modelMeasure volume (qLoc θ))
    refine hfisher_Lp_θ.ae_eq (Eventually.of_forall fun z ↦ ?_)
    have hqLoc_diff : DifferentiableAt ℝ (fun w ↦ q (w - θ)) z :=
      ((hq_cd.differentiable one_ne_zero) (z - θ)).comp z
        ((hasFDerivAt_id z).sub_const θ).differentiableAt
    have hgl : (qLoc θ z)⁻¹ • euclidGradL (qLoc θ) z = gradient (Real.log ∘ q) (z - θ) := by
      rw [euclidGradL_def, ← gradient_log_eq hqLoc_diff (hq_pos (z - θ)).ne']
      exact gradient_sub_const_eq (hlog_diff (z - θ))
    dsimp only
    rw [congrFun hV_eq z, hgl, inner_neg_left, ej, EuclideanSpace.inner_single_left,
      gradient_eq_partialDeriv]
    simp
  · change Integrable (fun z ↦ qLoc θ z * ⟪V z, steinDiff euclidGradL qLoc θ ψ z⟫_ℝ) volume
    refine (hq_int.comp_sub_right θ).neg.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [qLoc, ψ]
    rw [congrFun hV_eq z, steinDiff_loc_wassersteinScore hq_cd hq_pos θ z j, inner_neg_left,
      ej, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]
    simp
  · exact locationModel_steinOp_wassersteinScore_eq hq_cd hq_pos θ x j
  · rw [densityExpect_def]
    change ∫ z : E p, q (z - θ) * (z j - θ j) = 0
    have hsub_eq : (fun z : E p ↦ q (z - θ) * (z j - θ j)) =
        fun z ↦ (fun w : E p ↦ q w * w j) (z - θ) :=
      funext fun z ↦ by simp [PiLp.sub_apply]
    rw [hsub_eq, integral_sub_right_eq_self (fun w : E p ↦ q w * w j) θ, hq_mean]

end LocationModelEfficiency


end Papers.arxiv_2610_29510

end
