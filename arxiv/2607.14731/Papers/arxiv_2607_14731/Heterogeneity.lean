module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Machine Co-coercivity and the Hierarchy of Data Heterogeneity Assumptions

This module formalizes machine-wise co-coercivity and gradient-step nonexpansiveness, the
hierarchy of first- and second-order data heterogeneity classes (`\mathcal{P}_{\mathrm{hom}}`,
`\mathcal{P}_{\zeta_\star}`, `\mathcal{P}_{\zeta}`, `\mathcal{P}_{\zeta_\star, \tau}`), the
Hessian heterogeneity criterion, class interpolation theorems, local-ball heterogeneity bounds and
counterexample, and a non-degenerate stochastic witness from `arXiv:2607.14731v1`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14731.norm_grad_sub_sq_le_two_mul_bregman`,
  `Papers.arxiv_2607_14731.norm_grad_sub_sq_le_mul_inner`,
  `Papers.arxiv_2607_14731.InProblemClassAt.norm_gradF_sub_sq_le_two_mul_bregmanDiv`,
  `Papers.arxiv_2607_14731.InProblemClassAt.norm_gradF_sub_sq_le_mul_inner`,
  `Papers.arxiv_2607_14731.InProblemClassAt.norm_sub_smul_gradF_sq_le`: one-sided and two-sided
  Baillon-Haddad co-coercivity and gradient-step nonexpansiveness on each machine.
* `Papers.arxiv_2607_14731.IsHomogeneous`, `Papers.arxiv_2607_14731.InHomogeneousClassAt`,
  `Papers.arxiv_2607_14731.InHomogeneousClass`,
  `Papers.arxiv_2607_14731.HasOptHeterogeneity`, `Papers.arxiv_2607_14731.InZetaStarClassAt`,
  `Papers.arxiv_2607_14731.InZetaStarClass`,
  `Papers.arxiv_2607_14731.HasUniformHeterogeneity`, `Papers.arxiv_2607_14731.InZetaClassAt`,
  `Papers.arxiv_2607_14731.InZetaClass`,
  `Papers.arxiv_2607_14731.HasSecondOrderHeterogeneity`,
  `Papers.arxiv_2607_14731.InZetaStarTauClassAt`, `Papers.arxiv_2607_14731.InZetaStarTauClass`:
  data heterogeneity predicates and problem classes.
* `Papers.arxiv_2607_14731.hasSecondOrderHeterogeneity_of_hessian_bound`,
  `Papers.arxiv_2607_14731.inZetaStarTauClassAt_two_mul_H_iff`,
  `Papers.arxiv_2607_14731.InZetaStarTauClassAt.inZetaClassAt_of_tau_eq_zero`: Hessian
  heterogeneity criterion and problem-class interpolation theorems.
* `Papers.arxiv_2607_14731.finAvg_norm_gradF_sub_globalGrad_sq_le_on_ball`,
  `Papers.arxiv_2607_14731.exists_counterexample_sup_ball_heterogeneity`,
  `Papers.arxiv_2607_14731.exists_counterexample_sup_ball_center_shift`,
  `Papers.arxiv_2607_14731.exists_stochastic_inZetaStarTauClass_witness`: repaired local-ball
  heterogeneity bound, positive-radius `C^2` counterexamples to the literal Appendix B.1
  restatement, and a non-degenerate stochastic intended-domain witness.

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):

* Section 2.2 (`\label{ass:zeta_optimal}`,
  lines 513–649): `IsHomogeneous`, `InHomogeneousClassAt`, `InHomogeneousClass`,
  `HasOptHeterogeneity`, `InZetaStarClassAt`, `InZetaStarClass`, `HasUniformHeterogeneity`,
  `InZetaClassAt`, `InZetaClass`, `HasSecondOrderHeterogeneity`, `InZetaStarTauClassAt`,
  `InZetaStarTauClass`, `hasSecondOrderHeterogeneity_of_hessian_bound`,
  `inZetaStarTauClassAt_two_mul_H_iff`, `InZetaStarTauClassAt.inZetaClassAt_of_tau_eq_zero`.
* Appendix B.1 (unnumbered contextual lemma, lines 1113–1118):
  `finAvg_norm_gradF_sub_globalGrad_sq_le_on_ball`,
  `exists_counterexample_sup_ball_heterogeneity`, `exists_counterexample_sup_ball_center_shift`.
* Appendix B.3 (`\label{lem:cocoercive_machine}`, lines 1142–1234):
  `InProblemClassAt.norm_gradF_sub_sq_le_two_mul_bregmanDiv`,
  `InProblemClassAt.one_div_two_mul_norm_gradF_sub_sq_le_bregmanDiv`,
  `InProblemClassAt.norm_gradF_sub_sq_le_mul_inner`,
  `InProblemClassAt.one_div_mul_norm_gradF_sub_sq_le_inner`,
  `InProblemClassAt.norm_sub_smul_gradF_sq_le`,
  `InProblemClassAt.norm_sub_smul_gradF_sq_le_of_le_two_div`.

## Formalization Notes

In the unnumbered contextual restatement in Appendix B.1 (`neurips_2026.tex`, lines 1113–1118),
the left-hand side takes `\sup_{x \in \mathbb{B}_2(D), m \in [M]}` around the origin while
`\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}` bounds only the client average and allows
`‖x^\star‖ ≤ B`. See `exists_counterexample_sup_ball_heterogeneity` (`M = 5, D = 1 > 0`, refuting
`\sup_m` even centered at `x^\star`), `exists_counterexample_sup_ball_center_shift`
(`M = 2, D = 1 / 2 > 0`, refuting the origin-centered ball even for the client average), and
`finAvg_norm_gradF_sub_globalGrad_sq_le_on_ball`.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_14731

/-! ### 1. Co-coercivity on Each Machine -/

section Cocoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General one-sided co-coercivity for any convex `H`-smooth potential `(f, g)`:
`‖g x - g y‖ ^ 2 ≤ 2 * H * (f x - f y - ⟪g y, x - y⟫)`. -/
theorem norm_grad_sub_sq_le_two_mul_bregman {H : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad H f g) (x y : E) :
    ‖g x - g y‖ ^ 2 ≤ 2 * H * (f x - f y - ⟪g y, x - y⟫) := by
  let φ : E → ℝ := fun z ↦ f z - f y - ⟪g y, z - y⟫
  have hφ_smooth : TauCeti.HasLipschitzGrad H φ (fun z ↦ g z - g y) := by
    refine ⟨hsmooth.nonneg, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · have hlin : HasFDerivAt (fun w : E ↦ ⟪g y, w - y⟫) (innerSL ℝ (g y)) z := by
        have heq : (fun w : E ↦ ⟪g y, w - y⟫) = fun w : E ↦ innerSL ℝ (g y) w - ⟪g y, y⟫ := by
          ext w; simp [inner_sub_right]
        rw [heq]; exact (innerSL ℝ (g y)).hasFDerivAt.sub_const _
      refine (((hsmooth.hasFDerivAt z).sub_const (f y)).sub hlin).congr_fderiv ?_
      ext v; simp
    · rw [sub_sub_sub_cancel_right]; exact hsmooth.lipschitz z₁ z₂
  have hφ_min : IsMinOn φ univ y := fun z _ ↦ by
    change φ y ≤ φ z
    have hle := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) z
    have hφy : φ y = 0 := by simp [φ]
    rw [hφy]; dsimp only [φ]; linarith
  have hbound := hφ_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min x
  have hφy : φ y = 0 := by simp [φ]
  rw [hφy, sub_zero] at hbound; exact hbound

/-- General two-sided Baillon-Haddad co-coercivity for any convex `H`-smooth potential `(f, g)`:
`‖g x - g y‖ ^ 2 ≤ H * ⟪g x - g y, x - y⟫`. -/
theorem norm_grad_sub_sq_le_mul_inner {H : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad H f g) (x y : E) :
    ‖g x - g y‖ ^ 2 ≤ H * ⟪g x - g y, x - y⟫ := by
  have h1 := norm_grad_sub_sq_le_two_mul_bregman hf hsmooth x y
  have h2 := norm_grad_sub_sq_le_two_mul_bregman hf hsmooth y x
  rw [norm_sub_rev (g y) (g x)] at h2
  have hsum : (f x - f y - ⟪g y, x - y⟫) + (f y - f x - ⟪g x, y - x⟫) = ⟪g x - g y, x - y⟫ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
  have hadd : 2 * H * (f x - f y - ⟪g y, x - y⟫) + 2 * H * (f y - f x - ⟪g x, y - x⟫) =
      2 * H * ⟪g x - g y, x - y⟫ := by rw [← mul_add, hsum]
  linarith

namespace InProblemClassAt

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- **One-sided co-coercivity on machine `m`** (`‖\nabla F_m(x) - \nabla F_m(y)‖^2 ≤ 2 H
\mathcal{D}_{F_m}(x, y)`). -/
theorem norm_gradF_sub_sq_le_two_mul_bregmanDiv (h : InProblemClassAt P H B σ xStar)
    (m : Fin M) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖P.gradF m x - P.gradF m y‖ ^ 2 ≤ 2 * H * P.bregmanDiv m x y := by
  rw [ProblemInstance.bregmanDiv_def]
  exact norm_grad_sub_sq_le_two_mul_bregman (h.convexOn m) (h.hasLipschitzGrad m) x y

/-- Division-form one-sided co-coercivity on machine `m` (`0 < H`). -/
theorem one_div_two_mul_norm_gradF_sub_sq_le_bregmanDiv (h : InProblemClassAt P H B σ xStar)
    (hH : 0 < H) (m : Fin M) (x y : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 * H)) * ‖P.gradF m x - P.gradF m y‖ ^ 2 ≤ P.bregmanDiv m x y := by
  have hle := h.norm_gradF_sub_sq_le_two_mul_bregmanDiv m x y
  exact (div_le_iff₀' (by positivity : 0 < 2 * H)).mpr hle |>.trans_eq' (by ring)

/-- **Two-sided co-coercivity on machine `m`** (`‖\nabla F_m(x) - \nabla F_m(y)‖^2 ≤ H ⟪\nabla
F_m(x) - \nabla F_m(y), x - y⟫`). -/
theorem norm_gradF_sub_sq_le_mul_inner (h : InProblemClassAt P H B σ xStar)
    (m : Fin M) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖P.gradF m x - P.gradF m y‖ ^ 2 ≤ H * ⟪P.gradF m x - P.gradF m y, x - y⟫ :=
  norm_grad_sub_sq_le_mul_inner (h.convexOn m) (h.hasLipschitzGrad m) x y

/-- Division-form two-sided co-coercivity on machine `m` (`0 < H`). -/
theorem one_div_mul_norm_gradF_sub_sq_le_inner (h : InProblemClassAt P H B σ xStar)
    (hH : 0 < H) (m : Fin M) (x y : EuclideanSpace ℝ (Fin d)) :
    (1 / H) * ‖P.gradF m x - P.gradF m y‖ ^ 2 ≤ ⟪P.gradF m x - P.gradF m y, x - y⟫ := by
  have hle := h.norm_gradF_sub_sq_le_mul_inner m x y
  exact (div_le_iff₀' hH).mpr hle |>.trans_eq' (by ring)

/-- **Nonexpansiveness of local gradient descent step on machine `m`** (`0 ≤ η`, `η * H ≤ 2`). -/
theorem norm_sub_smul_gradF_sq_le (h : InProblemClassAt P H B σ xStar)
    {η : ℝ} (hη0 : 0 ≤ η) (hηH : η * H ≤ 2) (m : Fin M) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖(x - η • P.gradF m x) - (y - η • P.gradF m y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hrew : (x - η • P.gradF m x) - (y - η • P.gradF m y) =
      (x - y) - η • (P.gradF m x - P.gradF m y) := by rw [smul_sub]; abel
  rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη0, mul_pow,
    real_inner_smul_right, real_inner_comm (P.gradF m x - P.gradF m y) (x - y)]
  have hcoco := h.norm_gradF_sub_sq_le_mul_inner m x y
  have hinn := h.inner_gradF_sub_nonneg m x y
  have h1 : η ^ 2 * ‖P.gradF m x - P.gradF m y‖ ^ 2 ≤
      (η * H) * (η * ⟪P.gradF m x - P.gradF m y, x - y⟫) :=
    (mul_le_mul_of_nonneg_left hcoco (sq_nonneg η)).trans_eq (by ring)
  have h2 : (η * H) * (η * ⟪P.gradF m x - P.gradF m y, x - y⟫) ≤
      2 * (η * ⟪P.gradF m x - P.gradF m y, x - y⟫) :=
    mul_le_mul_of_nonneg_right hηH (mul_nonneg hη0 hinn)
  linarith

/-- Division-bound variant of `norm_sub_smul_gradF_sq_le` under `0 < H`, `0 ≤ η`, `η ≤ 2 / H`. -/
theorem norm_sub_smul_gradF_sq_le_of_le_two_div (h : InProblemClassAt P H B σ xStar)
    (hH : 0 < H) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / H) (m : Fin M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖(x - η • P.gradF m x) - (y - η • P.gradF m y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  h.norm_sub_smul_gradF_sq_le hη0 ((le_div_iff₀ hH).mp hη) m x y

end InProblemClassAt

end Cocoercivity

/-! ### 2. Hierarchy of Data Heterogeneity Assumptions, Remarks 1 & 2, and Ball Bounds -/

section HeterogeneityHierarchy

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Homogeneous client setting `\mathcal{D}_1 = \cdots = \mathcal{D}_M`. -/
def IsHomogeneous (P : ProblemInstance M d 𝒵) : Prop :=
  ∀ m n : Fin M, P.dist m = P.dist n

/-- Definitional formula for `IsHomogeneous`. -/
theorem isHomogeneous_def (P : ProblemInstance M d 𝒵) :
    IsHomogeneous P = ∀ m n : Fin M, P.dist m = P.dist n := by rfl

/-- Equivalence characterization of `IsHomogeneous`. -/
@[simp]
theorem isHomogeneous_iff {P : ProblemInstance M d 𝒵} :
    IsHomogeneous P ↔ ∀ m n : Fin M, P.dist m = P.dist n := by rfl

/-- Homogeneous problem class `\mathcal{P}^{H, B, \sigma}_{\mathrm{hom}}` witnessed at `xStar`. -/
def InHomogeneousClassAt (P : ProblemInstance M d 𝒵) (H B σ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  InProblemClassAt P H B σ xStar ∧ IsHomogeneous P

/-- Equivalence characterization of `InHomogeneousClassAt`. -/
@[simp]
theorem inHomogeneousClassAt_iff {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    InHomogeneousClassAt P H B σ xStar ↔ InProblemClassAt P H B σ xStar ∧ IsHomogeneous P := by rfl

/-- Existential homogeneous problem class `\mathcal{P}^{H, B, \sigma}_{\mathrm{hom}}`. -/
def InHomogeneousClass (P : ProblemInstance M d 𝒵) (H B σ : ℝ) : Prop :=
  ∃ xStar, InHomogeneousClassAt P H B σ xStar

/-- Equivalence characterization of `InHomogeneousClass`. -/
@[simp]
theorem inHomogeneousClass_iff {P : ProblemInstance M d 𝒵} {H B σ : ℝ} :
    InHomogeneousClass P H B σ ↔ ∃ xStar, InHomogeneousClassAt P H B σ xStar := by rfl

/-- First-order heterogeneity `\zeta_\star` at a global minimizer `xStar`. -/
def HasOptHeterogeneity (P : ProblemInstance M d 𝒵)
    (xStar : EuclideanSpace ℝ (Fin d)) (ζStar : ℝ) : Prop :=
  0 ≤ ζStar ∧ finAvg (fun m : Fin M ↦ ‖P.gradF m xStar‖ ^ 2) ≤ ζStar ^ 2

/-- Equivalence characterization of `HasOptHeterogeneity`. -/
@[simp]
theorem hasOptHeterogeneity_iff {P : ProblemInstance M d 𝒵}
    {xStar : EuclideanSpace ℝ (Fin d)} {ζStar : ℝ} :
    HasOptHeterogeneity P xStar ζStar ↔
      0 ≤ ζStar ∧ finAvg (fun m : Fin M ↦ ‖P.gradF m xStar‖ ^ 2) ≤ ζStar ^ 2 := by rfl

/-- Problem class `\mathcal{P}^{H, B, \sigma}_{\zeta_\star}` witnessed at `xStar`. -/
def InZetaStarClassAt (P : ProblemInstance M d 𝒵) (H B σ ζStar : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  InProblemClassAt P H B σ xStar ∧ HasOptHeterogeneity P xStar ζStar

/-- Equivalence characterization of `InZetaStarClassAt`. -/
@[simp]
theorem inZetaStarClassAt_iff {P : ProblemInstance M d 𝒵} {H B σ ζStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    InZetaStarClassAt P H B σ ζStar xStar ↔
      InProblemClassAt P H B σ xStar ∧ HasOptHeterogeneity P xStar ζStar := by rfl

/-- Existential problem class `\mathcal{P}^{H, B, \sigma}_{\zeta_\star}`. -/
def InZetaStarClass (P : ProblemInstance M d 𝒵) (H B σ ζStar : ℝ) : Prop :=
  ∃ xStar, InZetaStarClassAt P H B σ ζStar xStar

/-- Equivalence characterization of `InZetaStarClass`. -/
@[simp]
theorem inZetaStarClass_iff {P : ProblemInstance M d 𝒵} {H B σ ζStar : ℝ} :
    InZetaStarClass P H B σ ζStar ↔ ∃ xStar, InZetaStarClassAt P H B σ ζStar xStar := by rfl

/-- Uniformly bounded first-order heterogeneity (`\zeta`-heterogeneity). -/
def HasUniformHeterogeneity (P : ProblemInstance M d 𝒵) (ζ : ℝ) : Prop :=
  0 ≤ ζ ∧ ∀ x : EuclideanSpace ℝ (Fin d),
    finAvg (fun m : Fin M ↦ ‖P.gradF m x - P.globalGrad x‖ ^ 2) ≤ ζ ^ 2

/-- Equivalence characterization of `HasUniformHeterogeneity`. -/
@[simp]
theorem hasUniformHeterogeneity_iff {P : ProblemInstance M d 𝒵} {ζ : ℝ} :
    HasUniformHeterogeneity P ζ ↔
      0 ≤ ζ ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        finAvg (fun m : Fin M ↦ ‖P.gradF m x - P.globalGrad x‖ ^ 2) ≤ ζ ^ 2 := by rfl

/-- Problem class `\mathcal{P}^{H, B, \sigma}_{\zeta}` witnessed at `xStar`. -/
def InZetaClassAt (P : ProblemInstance M d 𝒵) (H B σ ζ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  InProblemClassAt P H B σ xStar ∧ HasUniformHeterogeneity P ζ

/-- Equivalence characterization of `InZetaClassAt`. -/
@[simp]
theorem inZetaClassAt_iff {P : ProblemInstance M d 𝒵} {H B σ ζ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    InZetaClassAt P H B σ ζ xStar ↔
      InProblemClassAt P H B σ xStar ∧ HasUniformHeterogeneity P ζ := by rfl

/-- Existential problem class `\mathcal{P}^{H, B, \sigma}_{\zeta}`. -/
def InZetaClass (P : ProblemInstance M d 𝒵) (H B σ ζ : ℝ) : Prop :=
  ∃ xStar, InZetaClassAt P H B σ ζ xStar

/-- Equivalence characterization of `InZetaClass`. -/
@[simp]
theorem inZetaClass_iff {P : ProblemInstance M d 𝒵} {H B σ ζ : ℝ} :
    InZetaClass P H B σ ζ ↔ ∃ xStar, InZetaClassAt P H B σ ζ xStar := by rfl

/-- Bounded second-order heterogeneity (`\tau`-heterogeneity). -/
def HasSecondOrderHeterogeneity (P : ProblemInstance M d 𝒵) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    finAvg (fun m : Fin M ↦
      ‖(P.gradF m x - P.gradF m y) - (P.globalGrad x - P.globalGrad y)‖ ^ 2) ≤
      τ ^ 2 * ‖x - y‖ ^ 2

/-- Equivalence characterization of `HasSecondOrderHeterogeneity`. -/
@[simp]
theorem hasSecondOrderHeterogeneity_iff {P : ProblemInstance M d 𝒵} {τ : ℝ} :
    HasSecondOrderHeterogeneity P τ ↔
      0 ≤ τ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        finAvg (fun m : Fin M ↦
          ‖(P.gradF m x - P.gradF m y) - (P.globalGrad x - P.globalGrad y)‖ ^ 2) ≤
          τ ^ 2 * ‖x - y‖ ^ 2 := by rfl

/-- Problem class `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}` witnessed at `xStar`. -/
def InZetaStarTauClassAt (P : ProblemInstance M d 𝒵) (H B σ ζStar τ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  InProblemClassAt P H B σ xStar ∧ HasOptHeterogeneity P xStar ζStar ∧
    HasSecondOrderHeterogeneity P τ

/-- Equivalence characterization of `InZetaStarTauClassAt`. -/
@[simp]
theorem inZetaStarTauClassAt_iff {P : ProblemInstance M d 𝒵} {H B σ ζStar τ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    InZetaStarTauClassAt P H B σ ζStar τ xStar ↔
      InProblemClassAt P H B σ xStar ∧ HasOptHeterogeneity P xStar ζStar ∧
        HasSecondOrderHeterogeneity P τ := by rfl

/-- Existential problem class `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}`. -/
def InZetaStarTauClass (P : ProblemInstance M d 𝒵) (H B σ ζStar τ : ℝ) : Prop :=
  ∃ xStar, InZetaStarTauClassAt P H B σ ζStar τ xStar

/-- Equivalence characterization of `InZetaStarTauClass`. -/
@[simp]
theorem inZetaStarTauClass_iff {P : ProblemInstance M d 𝒵} {H B σ ζStar τ : ℝ} :
    InZetaStarTauClass P H B σ ζStar τ ↔
      ∃ xStar, InZetaStarTauClassAt P H B σ ζStar τ xStar := by rfl

/-- Global average Hessian `\nabla^2 F(z) = \frac{1}{M} \sum_{m=1}^M \nabla^2 F_m(z)`. -/
def globalHess (hessF : Fin M → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  finAvgVec (fun m : Fin M ↦ hessF m z)

/-- Definitional formula for `globalHess`. -/
theorem globalHess_def (hessF : Fin M → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    globalHess hessF z = finAvgVec (fun m : Fin M ↦ hessF m z) := by rfl

/-- **Bounded Hessian heterogeneity implies second-order heterogeneity**: if each `P.gradF m` has
Fréchet derivative `hessF m z` everywhere and `\frac{1}{M} \sum_{m=1}^M ‖hessF m z - globalHess
hessF z‖^2 ≤ τ^2`, then `HasSecondOrderHeterogeneity P τ` holds. -/
theorem hasSecondOrderHeterogeneity_of_hessian_bound (P : ProblemInstance M d 𝒵)
    (hessF : Fin M → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hderiv : ∀ m : Fin M, ∀ z : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (P.gradF m) (hessF m z) z)
    (hhess : ∀ z : EuclideanSpace ℝ (Fin d),
      finAvg (fun m : Fin M ↦ ‖hessF m z - globalHess hessF z‖ ^ 2) ≤ τ ^ 2) :
    HasSecondOrderHeterogeneity P τ := by
  refine ⟨hτ, fun x y ↦ ?_⟩
  let Δ : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun m z ↦ P.gradF m z - P.globalGrad z
  let u : Fin M → EuclideanSpace ℝ (Fin d) := fun m ↦ Δ m x - Δ m y
  let S : ℝ := finAvg (fun m : Fin M ↦ ‖u m‖ ^ 2)
  have hS_nonneg : 0 ≤ S := finAvg_nonneg fun m ↦ sq_nonneg ‖u m‖
  have hglobal_deriv : ∀ z, HasFDerivAt P.globalGrad (globalHess hessF z) z := fun z ↦ by
    have hsum := (HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ hderiv m z).const_smul
      (Fintype.card (Fin M) : ℝ)⁻¹
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
    · simp [ProblemInstance.globalGrad_def, finAvgVec_def]
    · simp [globalHess_def, finAvgVec_def]
  have hΔ_deriv : ∀ m z, HasFDerivAt (Δ m) (hessF m z - globalHess hessF z) z :=
    fun m z ↦ (hderiv m z).sub (hglobal_deriv z)
  let φ : ℝ → ℝ := fun t ↦ finAvg (fun m : Fin M ↦ ⟪u m, Δ m (y + t • (x - y)) - Δ m y⟫)
  let φ' : ℝ → ℝ := fun t ↦ finAvg (fun m : Fin M ↦
    ⟪u m, (hessF m (y + t • (x - y)) - globalHess hessF (y + t • (x - y))) (x - y)⟫)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = S := by
    simp only [φ, one_smul, add_sub_cancel, real_inner_self_eq_norm_sq, u, S]
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have hterm : ∀ m : Fin M,
        HasDerivAt (fun s : ℝ ↦ ⟪u m, Δ m (y + s • (x - y)) - Δ m y⟫)
          ⟪u m, (hessF m (y + t • (x - y)) - globalHess hessF (y + t • (x - y))) (x - y)⟫ t :=
      fun m ↦ by
        have hcomp : HasDerivAt (fun s : ℝ ↦ Δ m (y + s • (x - y)) - Δ m y)
            ((hessF m (y + t • (x - y)) - globalHess hessF (y + t • (x - y))) (x - y)) t := by
          simpa [Function.comp_def] using
            (HasFDerivAt.comp_hasDerivAt t (hΔ_deriv m (y + t • (x - y))) hpath).sub_const (Δ m y)
        simpa [Function.comp_def] using
          HasFDerivAt.comp_hasDerivAt t (innerSL ℝ (u m)).hasFDerivAt hcomp
    have hsum := HasDerivAt.sum fun m (_ : m ∈ (Finset.univ : Finset (Fin M))) ↦ hterm m
    simpa [φ, φ', finAvg_def] using hsum.const_mul (Fintype.card (Fin M) : ℝ)⁻¹
  have hφ'_bound : ∀ t : ℝ, ‖φ' t‖ ≤ Real.sqrt S * (τ * ‖x - y‖) := fun t ↦ by
    rw [Real.norm_eq_abs]
    have hcs := abs_finAvg_inner_le u
      (fun m ↦ (hessF m (y + t • (x - y)) - globalHess hessF (y + t • (x - y))) (x - y))
    have hvec_le :
        finAvg (fun m : Fin M ↦
          ‖(hessF m (y + t • (x - y)) - globalHess hessF (y + t • (x - y))) (x - y)‖ ^ 2) ≤
          τ ^ 2 * ‖x - y‖ ^ 2 := by
      calc
        finAvg (fun m : Fin M ↦
            ‖(hessF m (y + t • (x - y)) - globalHess hessF (y + t • (x - y))) (x - y)‖ ^ 2)
          ≤ finAvg (fun m : Fin M ↦
              ‖hessF m (y + t • (x - y)) - globalHess hessF (y + t • (x - y))‖ ^ 2 *
                ‖x - y‖ ^ 2) := finAvg_mono fun m ↦ by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
        _ = finAvg (fun m : Fin M ↦
              ‖hessF m (y + t • (x - y)) - globalHess hessF (y + t • (x - y))‖ ^ 2) *
              ‖x - y‖ ^ 2 := finAvg_mul_const _ _
        _ ≤ τ ^ 2 * ‖x - y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hhess (y + t • (x - y))) (sq_nonneg _)
    have hsqrt_le :
        Real.sqrt (finAvg (fun m : Fin M ↦
          ‖(hessF m (y + t • (x - y)) - globalHess hessF (y + t • (x - y))) (x - y)‖ ^ 2)) ≤
          τ * ‖x - y‖ := by
      refine (Real.sqrt_le_sqrt hvec_le).trans_eq ?_
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hτ (norm_nonneg _))]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg S))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := φ') (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) (fun t _ ↦ hφ'_bound t)
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hφ1, hφ0, sub_zero, sub_zero, Real.norm_of_nonneg hS_nonneg,
    Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
  have hsq : (Real.sqrt S) ^ 2 ≤ (τ * ‖x - y‖) ^ 2 := by
    by_cases hS0 : Real.sqrt S = 0
    · rw [hS0, zero_pow two_ne_zero]; exact sq_nonneg _
    · have hpos : 0 < Real.sqrt S := lt_of_le_of_ne (Real.sqrt_nonneg S) (Ne.symm hS0)
      have hle : Real.sqrt S ≤ τ * ‖x - y‖ :=
        le_of_mul_le_mul_left (by rwa [Real.mul_self_sqrt hS_nonneg]) hpos
      exact pow_le_pow_left₀ (Real.sqrt_nonneg S) hle 2
  rw [Real.sq_sqrt hS_nonneg, mul_pow] at hsq
  have hrew : (fun m : Fin M ↦
      ‖(P.gradF m x - P.gradF m y) - (P.globalGrad x - P.globalGrad y)‖ ^ 2) =
      fun m : Fin M ↦ ‖u m‖ ^ 2 := by ext m; dsimp only [u, Δ]; rw [sub_sub_sub_comm]
  rw [hrew]; exact hsq

/-- Smoothness upper bound `‖(\nabla F_m(x) - \nabla F_m(y)) - (\nabla F(x) - \nabla F(y))‖ ≤
2 * H * ‖x - y‖` for every client in `\mathcal{P}^{H, B, \sigma}`. -/
theorem InProblemClassAt.norm_gradF_sub_globalGrad_sub_le
    {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InProblemClassAt P H B σ xStar) (m : Fin M) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖(P.gradF m x - P.gradF m y) - (P.globalGrad x - P.globalGrad y)‖ ≤ 2 * H * ‖x - y‖ := by
  calc
    ‖(P.gradF m x - P.gradF m y) - (P.globalGrad x - P.globalGrad y)‖
      ≤ ‖P.gradF m x - P.gradF m y‖ + ‖P.globalGrad x - P.globalGrad y‖ := norm_sub_le _ _
    _ ≤ H * ‖x - y‖ + H * ‖x - y‖ :=
        add_le_add ((h.hasLipschitzGrad m).lipschitz x y)
          (h.hasLipschitzGrad_globalObj.lipschitz x y)
    _ = 2 * H * ‖x - y‖ := by ring

/-- Every problem in `\mathcal{P}^{H, B, \sigma}` satisfies `(2 * H)`-second-order heterogeneity. -/
theorem InProblemClassAt.hasSecondOrderHeterogeneity_two_mul_H
    {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InProblemClassAt P H B σ xStar) : HasSecondOrderHeterogeneity P (2 * H) := by
  have : Nonempty (Fin M) := h.nonempty_finM
  refine ⟨by linarith [h.H_nonneg], fun x y ↦ finAvg_le_of_forall_le fun m ↦ ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (h.norm_gradF_sub_globalGrad_sub_le m x y) 2).trans_eq
    (by ring)

/-- **Interpolation at `\tau = 2H`**: `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, 2H} =
\mathcal{P}^{H, B, \sigma}_{\zeta_\star}`. -/
theorem inZetaStarTauClassAt_two_mul_H_iff
    {P : ProblemInstance M d 𝒵} {H B σ ζStar : ℝ} {xStar : EuclideanSpace ℝ (Fin d)} :
    InZetaStarTauClassAt P H B σ ζStar (2 * H) xStar ↔ InZetaStarClassAt P H B σ ζStar xStar :=
  ⟨fun ⟨hP, hζ, _⟩ ↦ ⟨hP, hζ⟩, fun ⟨hP, hζ⟩ ↦ ⟨hP, hζ, hP.hasSecondOrderHeterogeneity_two_mul_H⟩⟩

/-- Existential form of `inZetaStarTauClassAt_two_mul_H_iff`. -/
theorem inZetaStarTauClass_two_mul_H_iff {P : ProblemInstance M d 𝒵} {H B σ ζStar : ℝ} :
    InZetaStarTauClass P H B σ ζStar (2 * H) ↔ InZetaStarClass P H B σ ζStar :=
  exists_congr fun _ ↦ inZetaStarTauClassAt_two_mul_H_iff

/-- When `\tau = 0`, the gradient gap `\nabla F_m(x) - \nabla F(x)` is constant and equals
`\nabla F_m(xStar)`. -/
theorem InProblemClassAt.gradF_sub_globalGrad_eq_gradF_xStar_of_tau_eq_zero
    {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InProblemClassAt P H B σ xStar) (hτ : HasSecondOrderHeterogeneity P 0)
    (m : Fin M) (x : EuclideanSpace ℝ (Fin d)) :
    P.gradF m x - P.globalGrad x = P.gradF m xStar := by
  have : Nonempty (Fin M) := h.nonempty_finM
  have hle := hτ.2 x xStar
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hle
  have hzero := eq_zero_of_finAvg_le_zero
    (fun n : Fin M ↦ sq_nonneg ‖(P.gradF n x - P.gradF n xStar) -
      (P.globalGrad x - P.globalGrad xStar)‖) hle m
  have hvec : (P.gradF m x - P.gradF m xStar) - (P.globalGrad x - P.globalGrad xStar) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  rw [h.globalGrad_xStar, sub_zero] at hvec
  have hrew : P.gradF m x - P.globalGrad x - P.gradF m xStar =
      P.gradF m x - P.gradF m xStar - P.globalGrad x := by abel
  exact sub_eq_zero.mp (hrew.trans hvec)

/-- **Interpolation at `\tau = 0`**: `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, 0} \subseteq
\mathcal{P}^{H, B, \sigma}_{\zeta = \zeta_\star}`. -/
theorem InZetaStarTauClassAt.inZetaClassAt_of_tau_eq_zero
    {P : ProblemInstance M d 𝒵} {H B σ ζStar : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InZetaStarTauClassAt P H B σ ζStar 0 xStar) : InZetaClassAt P H B σ ζStar xStar := by
  rcases h with ⟨hP, ⟨hζ0, hζ⟩, hτ⟩
  refine ⟨hP, hζ0, fun x ↦ ?_⟩
  have hcongr : (fun m : Fin M ↦ ‖P.gradF m x - P.globalGrad x‖ ^ 2) =
      fun m : Fin M ↦ ‖P.gradF m xStar‖ ^ 2 := by
    ext m; rw [hP.gradF_sub_globalGrad_eq_gradF_xStar_of_tau_eq_zero hτ m x]
  rwa [hcongr]

/-- Existential form of `InZetaStarTauClassAt.inZetaClassAt_of_tau_eq_zero`. -/
theorem InZetaStarTauClass.inZetaClass_of_tau_eq_zero
    {P : ProblemInstance M d 𝒵} {H B σ ζStar : ℝ}
    (h : InZetaStarTauClass P H B σ ζStar 0) : InZetaClass P H B σ ζStar := by
  rcases h with ⟨xStar, hx⟩; exact ⟨xStar, hx.inZetaClassAt_of_tau_eq_zero⟩

/-- Uniform `\zeta`-heterogeneity implies optimal `\zeta_\star = \zeta` heterogeneity. -/
theorem InZetaClassAt.inZetaStarClassAt {P : ProblemInstance M d 𝒵} {H B σ ζ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InZetaClassAt P H B σ ζ xStar) :
    InZetaStarClassAt P H B σ ζ xStar := by
  rcases h with ⟨hP, hζ0, hζ⟩
  exact ⟨hP, hζ0, by simpa only [hP.globalGrad_xStar, sub_zero] using hζ xStar⟩

/-- Under homogeneity (`P.dist m = P.dist n`), population objectives `P.F m` coincide across all
clients. -/
theorem InHomogeneousClassAt.F_eq {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InHomogeneousClassAt P H B σ xStar)
    (m n : Fin M) : P.F m = P.F n := by
  ext x; rw [← h.1.integral_loss m x, ← h.1.integral_loss n x, h.2 m n]

/-- Under homogeneity (`P.dist m = P.dist n`), population gradients `P.gradF m` coincide across all
clients. -/
theorem InHomogeneousClassAt.gradF_eq {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InHomogeneousClassAt P H B σ xStar)
    (m n : Fin M) : P.gradF m = P.gradF n := by
  ext x i; rw [← h.1.unbiased m x, ← h.1.unbiased n x, h.2 m n]

/-- Under homogeneity, every client gradient coincides with `P.globalGrad`. -/
theorem InHomogeneousClassAt.gradF_eq_globalGrad {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InHomogeneousClassAt P H B σ xStar)
    (m : Fin M) (x : EuclideanSpace ℝ (Fin d)) : P.gradF m x = P.globalGrad x := by
  have : Nonempty (Fin M) := h.1.nonempty_finM
  rw [ProblemInstance.globalGrad_def]
  have hconst : (fun n : Fin M ↦ P.gradF n x) = fun _ : Fin M ↦ P.gradF m x := by
    ext n i; exact congr_arg (fun v ↦ v i) (congr_fun (h.gradF_eq n m) x)
  rw [hconst, finAvgVec_const]

/-- Homogeneous problems lie in `\mathcal{P}^{H, B, \sigma}_{\zeta = 0}`. -/
theorem InHomogeneousClassAt.inZetaClassAt_zero {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InHomogeneousClassAt P H B σ xStar) :
    InZetaClassAt P H B σ 0 xStar :=
  ⟨h.1, le_rfl, fun x ↦ by simp [h.gradF_eq_globalGrad]⟩

/-- Homogeneous problems lie in `\mathcal{P}^{H, B, \sigma}_{\zeta_\star = 0, \tau = 0}`. -/
theorem InHomogeneousClassAt.inZetaStarTauClassAt_zero {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InHomogeneousClassAt P H B σ xStar) :
    InZetaStarTauClassAt P H B σ 0 0 xStar :=
  ⟨h.1, ⟨le_rfl, by simp [h.gradF_eq_globalGrad, h.1.globalGrad_xStar]⟩,
    ⟨le_rfl, fun _ _ ↦ by simp [h.gradF_eq_globalGrad]⟩⟩

/-- **Ball average gradient heterogeneity bound** (repaired form of Appendix B.1 contextual
lemma): on any ball `Metric.closedBall xStar D` (`0 ≤ D`), the client-averaged squared gradient
disagreement is at most `(ζStar + τ * D) ^ 2`. -/
theorem finAvg_norm_gradF_sub_globalGrad_sq_le_on_ball
    {P : ProblemInstance M d 𝒵} {H B σ ζStar τ D : ℝ} {xStar x : EuclideanSpace ℝ (Fin d)}
    (h : InZetaStarTauClassAt P H B σ ζStar τ xStar) (hD : 0 ≤ D)
    (hx : x ∈ Metric.closedBall xStar D) :
    finAvg (fun m : Fin M ↦ ‖P.gradF m x - P.globalGrad x‖ ^ 2) ≤ (ζStar + τ * D) ^ 2 := by
  rcases h with ⟨hP, ⟨hζ0, hζ⟩, ⟨hτ0, hτ⟩⟩
  let u : Fin M → ℝ := fun m ↦
    ‖(P.gradF m x - P.gradF m xStar) - (P.globalGrad x - P.globalGrad xStar)‖
  let v : Fin M → ℝ := fun m ↦ ‖P.gradF m xStar‖
  have hpoint : ∀ m : Fin M, ‖P.gradF m x - P.globalGrad x‖ ^ 2 ≤ (u m + v m) ^ 2 := fun m ↦ by
    have htri : ‖P.gradF m x - P.globalGrad x‖ ≤ u m + v m := by
      have hid : P.gradF m x - P.globalGrad x =
          ((P.gradF m x - P.gradF m xStar) - (P.globalGrad x - P.globalGrad xStar)) +
            P.gradF m xStar := by
        rw [hP.globalGrad_xStar, sub_zero]; abel
      rw [hid]; exact norm_add_le _ _
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hu_le : finAvg (fun m ↦ u m ^ 2) ≤ (τ * D) ^ 2 := by
    have hdist : ‖x - xStar‖ ≤ D := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
    calc
      finAvg (fun m ↦ u m ^ 2) ≤ τ ^ 2 * ‖x - xStar‖ ^ 2 := hτ x xStar
      _ ≤ τ ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
            (sq_nonneg τ)
      _ = (τ * D) ^ 2 := by ring
  have hcs := sq_finAvg_mul_le u v
  have hprod : finAvg (fun m ↦ u m * v m) ≤ (τ * D) * ζStar := by
    have hsq : (finAvg fun m ↦ u m * v m) ^ 2 ≤ ((τ * D) * ζStar) ^ 2 := by
      calc
        (finAvg fun m ↦ u m * v m) ^ 2
          ≤ finAvg (fun m ↦ u m ^ 2) * finAvg (fun m ↦ v m ^ 2) := hcs
        _ ≤ (τ * D) ^ 2 * ζStar ^ 2 :=
            mul_le_mul hu_le hζ (finAvg_nonneg fun m ↦ sq_nonneg (v m)) (sq_nonneg _)
        _ = ((τ * D) * ζStar) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hτ0 hD) hζ0)
  calc
    finAvg (fun m ↦ ‖P.gradF m x - P.globalGrad x‖ ^ 2)
      ≤ finAvg (fun m ↦ (u m + v m) ^ 2) := finAvg_mono hpoint
    _ = (finAvg (fun m ↦ u m ^ 2) + 2 * finAvg (fun m ↦ u m * v m)) +
          finAvg (fun m ↦ v m ^ 2) := by
        have hexp : (fun m ↦ (u m + v m) ^ 2) = fun m ↦ (u m ^ 2 + 2 * (u m * v m)) + v m ^ 2 := by
          ext m; ring
        rw [hexp, finAvg_add, finAvg_add, finAvg_const_mul]
    _ ≤ ((τ * D) ^ 2 + 2 * ((τ * D) * ζStar)) + ζStar ^ 2 := by linarith
    _ = (ζStar + τ * D) ^ 2 := by ring

private lemma convexOn_norm_sub_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc
      a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖a • (x - c) + b • (y - c)‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
    calc
      ‖a • (x - c) + b • (y - c)‖ ≤ ‖a • (x - c)‖ + ‖b • (y - c)‖ := norm_add_le _ _
      _ = a * ‖x - c‖ + b * ‖y - c‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [hcomb]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb' : b = 1 - a := by linarith
  have hid : a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 =
      a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by rw [hb']; ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (‖x - c‖ - ‖y - c‖)]

private lemma hasLipschitzGrad_norm_sub_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ 2)
      (fun x ↦ (2 : ℝ) • (x - c)) := by
  refine ⟨zero_le_two, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)).comp x
      ((hasFDerivAt_id x).sub_const c)).const_smul (2 : ℝ)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · dsimp; ring
    · ext v; simp
  · rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg zero_le_two]

/-- **Counterexample to the literal Appendix B.1 contextual bound (`\sup_m`, positive radius
`D = 1 > 0`)**: there exists a smooth convex twice-differentiable deterministic problem in
`\mathcal{P}^{5, 1, 0}_{0, 2}` on `ℝ^1` (`M = 5`, `xStar = 0`) and a point `x` in both the
origin-centered and `xStar`-centered unit closed balls (`D = 1`) such that
`‖\nabla F_0(x) - \nabla F(x)‖^2 = 16 > 4 = (0 + 2 * 1)^2`. -/
theorem exists_counterexample_sup_ball_heterogeneity :
    ∃ (P : ProblemInstance 5 1 (Fin 5)) (xStar x : EuclideanSpace ℝ (Fin 1)),
      InZetaStarTauClassAt P 5 1 0 0 2 xStar ∧
        (∀ m : Fin 5, ContDiff ℝ (2 : ℕ) (P.F m)) ∧
        x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
        x ∈ Metric.closedBall xStar 1 ∧
        (0 + 2 * (1 : ℝ)) ^ 2 < ‖P.gradF 0 x - P.globalGrad x‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let F : Fin 5 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun m x ↦ if m = 0 then (5 / 2 : ℝ) * ‖x‖ ^ 2 else 0
  let gradF : Fin 5 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun m x ↦ if m = 0 then (5 : ℝ) • x else 0
  let P := ProblemInstance.ofDeterministic F gradF
  have h5_nonneg : (0 : ℝ) ≤ 5 := by norm_num
  have h5_2_nonneg : (0 : ℝ) ≤ 5 / 2 := by norm_num
  have h0_smooth :
      TauCeti.HasLipschitzGrad 5 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (5 / 2 : ℝ) * ‖x‖ ^ 2)
        (fun x ↦ (5 : ℝ) • x) := by
    refine ⟨h5_nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd := ((hasLipschitzGrad_norm_sub_sq (0 : EuclideanSpace ℝ (Fin 1))).hasFDerivAt x
        ).const_smul (5 / 2 : ℝ)
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
      · simp
      · ext v
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
        have hinner : ⟪(5 : ℝ) • x, v⟫ = (5 / 2 : ℝ) * ⟪(2 : ℝ) • (x - 0), v⟫ := by
          rw [sub_zero, real_inner_smul_left, real_inner_smul_left]; ring
        exact hinner.symm
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg h5_nonneg]
  refine ⟨P, 0, e₀, ?_, ?_, ?_, ?_, ?_⟩
  · have hconv : ∀ m : Fin 5, ConvexOn ℝ univ (F m) := fun m ↦ by
      by_cases hm : m = 0
      · have heq : F m = fun x ↦ (5 / 2 : ℝ) • ‖x - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 := by
          ext x; simp [F, hm]
        rw [heq]
        exact (convexOn_norm_sub_sq 0).smul h5_2_nonneg
      · have heq : F m = fun _ ↦ (0 : ℝ) := by ext x; simp [F, hm]
        rw [heq]
        exact convexOn_const 0 convex_univ
    have hsmooth : ∀ m : Fin 5, TauCeti.HasLipschitzGrad 5 (F m) (gradF m) := fun m ↦ by
      by_cases hm : m = 0
      · simpa [F, gradF, hm] using h0_smooth
      · refine ⟨h5_nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
        · simpa [F, gradF, hm] using hasFDerivAt_const (0 : ℝ) x
        · simp [gradF, hm]
    have hmin : IsMinOn P.globalObj univ 0 := fun x _ ↦ by
      change P.globalObj 0 ≤ P.globalObj x
      rw [ProblemInstance.globalObj_def, ProblemInstance.globalObj_def, finAvg_def, finAvg_def,
        Fintype.card_fin, Fin.sum_univ_five, Fin.sum_univ_five]
      simp only [P, ProblemInstance.ofDeterministic_F, F, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, ↓reduceIte]
      have hne1 : (1 : Fin 5) ≠ 0 := by decide
      have hne2 : (2 : Fin 5) ≠ 0 := by decide
      have hne3 : (3 : Fin 5) ≠ 0 := by decide
      have hne4 : (4 : Fin 5) ≠ 0 := by decide
      simp only [hne1, hne2, hne3, hne4, ↓reduceIte, add_zero]
      nlinarith [sq_nonneg ‖x‖]
    have hP : InProblemClassAt P 5 1 0 0 :=
      inProblemClassAt_ofDeterministic (by decide) zero_le_one le_rfl hconv hsmooth hmin
        (by simp)
    refine ⟨hP, ⟨le_rfl, ?_⟩, ⟨zero_le_two, fun x y ↦ ?_⟩⟩
    · rw [finAvg_def, Fintype.card_fin, Fin.sum_univ_five]
      simp [P, gradF]
    · have hg : ∀ z, P.globalGrad z = z := fun z ↦ by
        ext i
        rw [ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin, Fin.sum_univ_five]
        simp [P, gradF]
      simp only [hg]
      have h0 : ‖(P.gradF 0 x - P.gradF 0 y) - (x - y)‖ ^ 2 = 16 * ‖x - y‖ ^ 2 := by
        have hv : (P.gradF 0 x - P.gradF 0 y) - (x - y) = (4 : ℝ) • (x - y) := by
          ext i; simp [P, gradF]; ring
        rw [hv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_pow]
        norm_num
      have h1 : ∀ m : Fin 5, m ≠ 0 →
          ‖(P.gradF m x - P.gradF m y) - (x - y)‖ ^ 2 = ‖x - y‖ ^ 2 := fun m hm ↦ by
        simp [P, gradF, hm, norm_sub_rev]
      rw [finAvg_def, Fintype.card_fin, Fin.sum_univ_five, h0,
        h1 1 (by decide), h1 2 (by decide), h1 3 (by decide), h1 4 (by decide)]
      norm_num; ring_nf; exact le_rfl
  · intro m
    by_cases hm : m = 0
    · simp only [P, ProblemInstance.ofDeterministic_F, F, hm, ↓reduceIte]
      exact contDiff_const.mul (contDiff_norm_sq ℝ)
    · simp only [P, ProblemInstance.ofDeterministic_F, F, hm, ↓reduceIte]
      exact contDiff_const
  · have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [Metric.mem_closedBall, dist_zero_right, he₀]
  · have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [Metric.mem_closedBall, dist_zero_right, he₀]
  · have hg : P.globalGrad e₀ = e₀ := by
      ext i
      rw [ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin, Fin.sum_univ_five]
      simp [P, gradF]
    have hd : P.gradF 0 e₀ - P.globalGrad e₀ = (4 : ℝ) • e₀ := by
      ext i; simp [P, hg, gradF]; ring
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [hd, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), he₀]
    norm_num

/-- **Center-shift counterexample to the literal Appendix B.1 contextual bound (`D = 1 / 2 > 0`)**:
there exists a `C^2` deterministic problem in `\mathcal{P}^{2, 1, 0}_{0, 1}` on `ℝ^1` (`M = 2`,
`xStar = e₀` with `‖xStar‖ = 1 ≤ B`) where at `x = 0 ∈ Metric.closedBall 0 (1 / 2)`, both the
client average and client `0` satisfy `(0 + 1 * (1 / 2))^2 = 1 / 4 < 1`. -/
theorem exists_counterexample_sup_ball_center_shift :
    ∃ (P : ProblemInstance 2 1 (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 1)),
      InZetaStarTauClassAt P 2 1 0 0 1 xStar ∧
        (∀ m : Fin 2, ContDiff ℝ (2 : ℕ) (P.F m)) ∧
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ∧
        (0 + 1 * (1 / 2 : ℝ)) ^ 2 < finAvg (fun m ↦ ‖P.gradF m 0 - P.globalGrad 0‖ ^ 2) ∧
        (0 + 1 * (1 / 2 : ℝ)) ^ 2 < ‖P.gradF 0 0 - P.globalGrad 0‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun m x ↦ if m = 0 then ‖x - e₀‖ ^ 2 else 0
  let gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun m x ↦ if m = 0 then (2 : ℝ) • (x - e₀) else 0
  let P := ProblemInstance.ofDeterministic F gradF
  have h1_ne : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨P, e₀, ?_, ?_, ?_, ?_, ?_⟩
  · have hconv : ∀ m : Fin 2, ConvexOn ℝ univ (F m) := fun m ↦ by
      match m with
      | 0 => exact convexOn_norm_sub_sq e₀
      | 1 => exact convexOn_const 0 convex_univ
    have hsmooth : ∀ m : Fin 2, TauCeti.HasLipschitzGrad 2 (F m) (gradF m) := fun m ↦ by
      match m with
      | 0 => exact hasLipschitzGrad_norm_sub_sq e₀
      | 1 =>
        refine ⟨zero_le_two, fun x ↦ ?_, fun x y ↦ ?_⟩
        · simpa [F, gradF, h1_ne] using hasFDerivAt_const (0 : ℝ) x
        · simp [gradF, h1_ne]
    have hmin : IsMinOn P.globalObj univ e₀ := fun x _ ↦ by
      change P.globalObj e₀ ≤ P.globalObj x
      rw [ProblemInstance.globalObj_def, ProblemInstance.globalObj_def, finAvg_def, finAvg_def,
        Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [P, ProblemInstance.ofDeterministic_F, F, h1_ne, ↓reduceIte, sub_self, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      nlinarith [sq_nonneg ‖x - e₀‖]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hP : InProblemClassAt P 2 1 0 e₀ :=
      inProblemClassAt_ofDeterministic (by decide) zero_le_one le_rfl hconv hsmooth hmin he₀.le
    refine ⟨hP, ⟨le_rfl, ?_⟩, ⟨zero_le_one, fun x y ↦ ?_⟩⟩
    · rw [finAvg_def, Fintype.card_fin, Fin.sum_univ_two]
      simp [P, gradF]
    · have hg : ∀ z, P.globalGrad z = z - e₀ := fun z ↦ by
        ext i
        rw [ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin, Fin.sum_univ_two]
        simp [P, gradF]
      simp only [hg]
      rw [finAvg_def, Fintype.card_fin, Fin.sum_univ_two]
      have h0 : ‖(P.gradF 0 x - P.gradF 0 y) - ((x - e₀) - (y - e₀))‖ ^ 2 = ‖x - y‖ ^ 2 := by
        congr 1
        have hv : (P.gradF 0 x - P.gradF 0 y) - ((x - e₀) - (y - e₀)) = x - y := by
          ext i; simp [P, gradF]; ring
        rw [hv]
      have h1 : ‖(P.gradF 1 x - P.gradF 1 y) - ((x - e₀) - (y - e₀))‖ ^ 2 = ‖x - y‖ ^ 2 := by
        have hv : (P.gradF 1 x - P.gradF 1 y) - ((x - e₀) - (y - e₀)) = -(x - y) := by
          ext i; simp [P, gradF]
        rw [hv, norm_neg]
      rw [h0, h1]; linarith
  · intro m
    match m with
    | 0 =>
      simp only [P, ProblemInstance.ofDeterministic_F, F, ↓reduceIte]
      exact (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    | 1 =>
      simp only [P, ProblemInstance.ofDeterministic_F, F, h1_ne, ↓reduceIte]
      exact contDiff_const
  · rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; norm_num
  · have hg0 : P.globalGrad 0 = -e₀ := by
      ext i
      rw [ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin, Fin.sum_univ_two]
      simp [P, gradF]
    have hd0 : P.gradF 0 0 - P.globalGrad 0 = -e₀ := by
      ext i; simp [P, hg0, gradF]; ring
    have hd1 : P.gradF 1 0 - P.globalGrad 0 = e₀ := by
      ext i; simp [P, hg0, gradF, h1_ne]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [finAvg_def, Fintype.card_fin, Fin.sum_univ_two, hd0, hd1, norm_neg, he₀]
    norm_num
  · have hg0 : P.globalGrad 0 = -e₀ := by
      ext i
      rw [ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin, Fin.sum_univ_two]
      simp [P, gradF]
    have hd0 : P.gradF 0 0 - P.globalGrad 0 = -e₀ := by
      ext i; simp [P, hg0, gradF]; ring
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [hd0, norm_neg, he₀]; norm_num

/-- **Intended-domain joint non-vacuity witness**: there exists a non-degenerate `2`-client
stochastic optimization instance on `EuclideanSpace ℝ (Fin 2)` with positive smoothness `H = 2`,
positive radius `B = 1`, positive stochastic gradient noise `σ = 1`, positive optimal first-order
heterogeneity `ζStar = 1`, and positive second-order heterogeneity `τ = 1` simultaneously
inhabiting `InZetaStarTauClassAt`. -/
theorem exists_stochastic_inZetaStarTauClass_witness :
    ∃ (P : ProblemInstance 2 2 (Fin 2 × Bool)) (xStar : EuclideanSpace ℝ (Fin 2)),
      xStar ≠ 0 ∧ InZetaStarTauClassAt P 2 1 1 1 1 xStar := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let μ : Fin 2 → Measure (Fin 2 × Bool) := fun m ↦
    (2⁻¹ : ENNReal) • (Measure.dirac (m, true) + Measure.dirac (m, false))
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun m x ↦
    if m = 0 then ‖x - e₀‖ ^ 2 + ⟪e₁, x - e₀⟫ else 0 - ⟪e₁, x - e₀⟫
  let gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun m x ↦
    if m = 0 then (2 : ℝ) • (x - e₀) + e₁ else -e₁
  let P : ProblemInstance 2 2 (Fin 2 × Bool) := {
    dist := μ
    loss := fun x z ↦ F z.1 x + sgn z.2 * ⟪e₀, x⟫
    gradLoss := fun x z ↦ gradF z.1 x + sgn z.2 • e₀
    F := F
    gradF := gradF
  }
  have h1_ne : (1 : Fin 2) ≠ 0 := by decide
  have he₀_ne : e₀ ≠ 0 := by
    intro h; have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀] at this
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  refine ⟨P, e₀, he₀_ne, ?_⟩
  have hprob : ∀ m : Fin 2, IsProbabilityMeasure (μ m) := fun m ↦ by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hlin_smooth : ∀ v : EuclideanSpace ℝ (Fin 2),
      TauCeti.HasLipschitzGrad 0 (fun x ↦ ⟪v, x - e₀⟫) (fun _ ↦ v) := fun v ↦ by
    refine ⟨le_rfl, fun x ↦ ?_, fun _ _ ↦ by simp⟩
    have heq : (fun w ↦ ⟪v, w - e₀⟫) = fun w ↦ innerSL ℝ v w - ⟪v, e₀⟫ := by
      ext w; simp [inner_sub_right]
    rw [heq]; exact (innerSL ℝ v).hasFDerivAt.sub_const _
  have hsmooth : ∀ m : Fin 2, TauCeti.HasLipschitzGrad 2 (F m) (gradF m) := fun m ↦ by
    match m with
    | 0 =>
      refine ⟨zero_le_two, fun x ↦ ?_, fun x y ↦ ?_⟩
      · exact (((hasLipschitzGrad_norm_sub_sq e₀).hasFDerivAt x).add
          ((hlin_smooth e₁).hasFDerivAt x)).congr_fderiv (by ext w; simp [gradF])
      · simp only [gradF, ↓reduceIte, add_sub_add_right_eq_sub]
        exact (hasLipschitzGrad_norm_sub_sq e₀).lipschitz x y
    | 1 =>
      refine ⟨zero_le_two, fun x ↦ ?_, fun _ _ ↦ by simp [gradF, h1_ne]⟩
      have hd := ((hlin_smooth e₁).hasFDerivAt x).neg
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
      · simp [F, h1_ne]
      · ext w; simp [gradF, h1_ne]
  have hconv : ∀ m : Fin 2, ConvexOn ℝ univ (F m) := fun m ↦ by
    have hlin_conv : ∀ v : EuclideanSpace ℝ (Fin 2), ConvexOn ℝ univ (fun x ↦ ⟪v, x - e₀⟫) :=
      fun v ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
        change ⟪v, a • x + b • y - e₀⟫ ≤ a • ⟪v, x - e₀⟫ + b • ⟪v, y - e₀⟫
        have hc : a • x + b • y - e₀ = a • (x - e₀) + b • (y - e₀) := by
          calc
            a • x + b • y - e₀ = a • x + b • y - (a + b) • e₀ := by rw [hab, one_smul]
            _ = a • (x - e₀) + b • (y - e₀) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hc, inner_add_right, real_inner_smul_right, real_inner_smul_right]; simp⟩
    match m with
    | 0 => exact (convexOn_norm_sub_sq e₀).add (hlin_conv e₁)
    | 1 =>
      have hneg : F 1 = fun x ↦ ⟪-e₁, x - e₀⟫ := by ext x; simp [F, h1_ne]
      rw [hneg]; exact hlin_conv (-e₁)
  have hmeas_loss : Measurable (Function.uncurry P.loss) := by
    refine measurable_from_prod_countable_left fun z ↦ ?_
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ F z.1 x + sgn z.2 * ⟪e₀, x⟫ :=
      (hsmooth z.1).continuous.add (continuous_const.mul (innerSL ℝ e₀).continuous)
    exact hc.measurable
  have hmeas_grad : Measurable (Function.uncurry P.gradLoss) := by
    refine measurable_from_prod_countable_left fun z ↦ ?_
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ gradF z.1 x + sgn z.2 • e₀ :=
      (hsmooth z.1).continuous_grad.add continuous_const
    exact hc.measurable
  have hint_eval : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (m : Fin 2) (g : Fin 2 × Bool → E),
      Integrable g (μ m) ∧ ∫ z, g z ∂(μ m) = (2⁻¹ : ℝ) • (g (m, true) + g (m, false)) := by
    intro E _ _ _ m g
    have hi_t : Integrable g (Measure.dirac (m, true)) := integrable_dirac (by simp)
    have hi_f : Integrable g (Measure.dirac (m, false)) := integrable_dirac (by simp)
    refine ⟨(hi_t.add_measure hi_f).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero), ?_⟩
    rw [integral_smul_measure, integral_add_measure hi_t hi_f, integral_dirac, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hmin : IsMinOn P.globalObj univ e₀ := fun x _ ↦ by
    change P.globalObj e₀ ≤ P.globalObj x
    rw [ProblemInstance.globalObj_def, ProblemInstance.globalObj_def, finAvg_def, finAvg_def,
      Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [P, F, h1_ne, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, inner_zero_right, add_zero]
    nlinarith [sq_nonneg ‖x - e₀‖]
  have hP : InProblemClassAt P 2 1 1 e₀ := by
    refine InProblemClassAt.mk (by decide) zero_le_two zero_le_one zero_le_one hprob hmeas_loss
      hmeas_grad (fun x z ↦ ?_) (fun m x ↦ ?_) hconv hsmooth (fun m x ↦ ?_) (fun m x ↦ ?_)
      hmin he₀_norm.le
    · have hd1 := (hsmooth z.1).hasFDerivAt x
      have hd2 := ((innerSL ℝ e₀).hasFDerivAt (x := x)).const_mul (sgn z.2)
      exact (hd1.add hd2).congr_fderiv (by ext w; simp [P, mul_comm (sgn z.2)])
    · refine ⟨(hint_eval m (P.loss x)).1, ?_⟩
      rw [(hint_eval m (P.loss x)).2]; simp [P, sgn]; ring
    · refine ⟨(hint_eval m (P.gradLoss x)).1, ?_⟩
      rw [(hint_eval m (P.gradLoss x)).2]; ext i; simp [P, sgn]; ring
    · refine ⟨(hint_eval m _).1, ?_⟩
      rw [(hint_eval m _).2]; simp [P, sgn, he₀_norm]; norm_num
  refine ⟨hP, ⟨zero_le_one, ?_⟩, ⟨zero_le_one, fun x y ↦ ?_⟩⟩
  · rw [finAvg_def, Fintype.card_fin, Fin.sum_univ_two]
    simp [P, gradF, he₁_norm]; norm_num
  · have hg : ∀ z, P.globalGrad z = z - e₀ := fun z ↦ by
      ext i
      rw [ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin, Fin.sum_univ_two]
      simp [P, gradF]
    simp only [hg]
    rw [finAvg_def, Fintype.card_fin, Fin.sum_univ_two]
    have h0 : ‖(P.gradF 0 x - P.gradF 0 y) - ((x - e₀) - (y - e₀))‖ ^ 2 = ‖x - y‖ ^ 2 := by
      have hv : (P.gradF 0 x - P.gradF 0 y) - ((x - e₀) - (y - e₀)) = x - y := by
        ext i; simp [P, gradF]; ring
      rw [hv]
    have h1 : ‖(P.gradF 1 x - P.gradF 1 y) - ((x - e₀) - (y - e₀))‖ ^ 2 = ‖x - y‖ ^ 2 := by
      have hv : (P.gradF 1 x - P.gradF 1 y) - ((x - e₀) - (y - e₀)) = -(x - y) := by
        ext i; simp [P, gradF]
      rw [hv, norm_neg]
    rw [h0, h1]; linarith

end HeterogeneityHierarchy

end Papers.arxiv_2607_14731

end
