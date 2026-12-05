module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Laurent Condat, Peter
   Richtárik, "A Unified Primal-Dual Recipe for Accelerating Three-Operator Splitting Methods",
   arXiv:2605.26985 (arXiv:2605.26985v1), https://arxiv.org/abs/2605.26985v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Problem Setup, Conjugate Duality, and Auxiliary Bregman Lemmas

Foundational definitions, conjugate-smoothness and inverse-gradient lemmas, primal-dual
optimality conditions, proximal and Bregman-proximal characterizations, and the four auxiliary
Bregman and strong-convexity lemmas for `arXiv:2605.26985v1`.

## Main declarations

- `Papers.arxiv_2605_26985.proxReal`: Hilbert proximal map with positive real stepsize `η`.
- `Papers.arxiv_2605_26985.compositeObj`, `Papers.arxiv_2605_26985.blockOp`,
  `Papers.arxiv_2605_26985.saddlePointObj`: three-operator composite objective `f + g + h ∘ K`
  and its saddle-point reformulation.
- `Papers.arxiv_2605_26985.IsSaddleTripleSolution`,
  `Papers.arxiv_2605_26985.IsPrimalDualSolution`,
  `Papers.arxiv_2605_26985.IsAPGDSaddleSolution`, `Papers.arxiv_2605_26985.IsAPGDSolution`:
  first-order optimality characterizations and primal optimality.
- `Papers.arxiv_2605_26985.stronglyConvex_conjugate_of_smooth`,
  `Papers.arxiv_2605_26985.inverse_subdifferential_of_conjugate`,
  `Papers.arxiv_2605_26985.inverse_gradient_of_conjugate_function`: conjugate strong convexity
  and gradient inversion.
- `Papers.arxiv_2605_26985.bregman_three_point_within`,
  `Papers.arxiv_2605_26985.bregman_three_point_inner`,
  `Papers.arxiv_2605_26985.smoothness_bregman`,
  `Papers.arxiv_2605_26985.strong_convexity_subdifferential_mono`,
  `Papers.arxiv_2605_26985.strong_convexity_bregman`: Appendix A auxiliary Bregman lemmas.

## Source correspondence

Read against `main.tex` (`arXiv:2605.26985v1`):

- Section 3:
  - `\label{eq:mu_strongly_convex_def}`: `isStrongConvexEReal_subdifferential_ineq`.
  - `\label{eq:L_smooth_def}`: `TauCeti.HasLipschitzGrad`.
  - `\label{lem:strongly_convex_conjugate_smoothness}`: `stronglyConvex_conjugate_of_smooth`.
  - `\label{eq:main_opt_prob}`, `\label{eq:main_optimality_condition}`:
    `compositeObj`, `blockOp`, `saddlePointObj`, `IsSaddleTripleSolution`,
    `IsPrimalDualSolution`, `exists_saddleTriple_iff_exists_primalDual`,
    `isMinOn_of_isPrimalDualSolution`.
  - `\label{eq:prox_def}`, `\label{eq:Bregman_def}`:
    `proxReal`, `eq_proxReal_iff_mem_subdifferential`, `eq_proxReal_iff_isMinOn`,
    `isMinOn_bregmanProxGrad_iff`.
- Section 4:
  - `\label{eq:main_prob_apgd_optimality_condition}`: `IsAPGDSaddleSolution`, `IsAPGDSolution`,
    `exists_apgdSaddle_iff_exists_apgdSolution`.
  - `\label{lem:inverse_gradient_of_conjugate_function}`:
    `inverse_subdifferential_of_conjugate`, `inverse_gradient_of_conjugate_function`.
- Appendix A:
  - `\label{lem:magic_identity}`: `bregman_three_point_within`, `bregman_three_point_inner`.
  - `\label{lem:smoothness_bregman}`: `smoothness_bregman`.
  - `\label{lem:strong_convexity_bregman_non_diff}`: `strong_convexity_subdifferential_mono`.
  - `\label{lem:strong_convexity_bregman}`: `strong_convexity_bregman_lower`,
    `strong_convexity_bregman`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_26985

/-! ### Strong convexity, conjugate smoothness, and gradient inversion -/

section SetupAndDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Subdifferential inequality for a `μ`-strongly convex
proper extended-real function `φ : H → EReal`. -/
theorem isStrongConvexEReal_subdifferential_ineq {μ : ℝ} {φ : H → EReal}
    (hφ : TauCeti.IsStrongConvexEReal μ φ) {x y p : H} (hx : φ x ≠ ⊤)
    (hp : p ∈ TauCeti.subdifferential (innerₗ H) φ y) :
    (φ y).toReal + ⟪p, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 ≤ (φ x).toReal := by
  have h := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hφ hp hx
  rw [real_inner_comm] at h
  exact h

/-- **Conjugate strong convexity**: if
`φ : H → ℝ` is convex and `L`-smooth with `0 < L`, then its Fenchel conjugate `φ*` is
`(1 / L)`-strongly convex (`TauCeti.IsStrongConvexEReal (1 / L)`). -/
theorem stronglyConvex_conjugate_of_smooth {L : ℝ} {φ : H → ℝ} {gradφ : H → H} (hL : 0 < L)
    (hconv : ConvexOn ℝ univ φ) (hLip : TauCeti.HasLipschitzGrad L φ gradφ) :
    TauCeti.IsStrongConvexEReal (1 / L)
      (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal))) :=
  ⟨TauCeti.fenchelConjugate_coe_ne_bot φ,
    TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hL hconv hLip⟩

/-- **Subdifferential inversion (`\label{lem:inverse_gradient_of_conjugate_function}`, part 1)**:
for a proper, lower semicontinuous, convex function `φ : H → EReal`,
`u ∈ ∂φ(x) ↔ x ∈ ∂φ*(u)`. -/
theorem inverse_subdifferential_of_conjugate [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {x u : H} :
    u ∈ TauCeti.subdifferential (innerₗ H) φ x ↔
      x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) φ) u :=
  TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hφ hconv hlsc

/-- **Gradient inversion (`\label{lem:inverse_gradient_of_conjugate_function}`, part 2)**: if
`φ : H → ℝ` is convex and everywhere differentiable with gradient `gradφ`, and its Fenchel
conjugate `φ*` is finite-valued and everywhere differentiable with gradient `gradConj`, then
`gradConj` and `gradφ` are two-sided inverses. -/
theorem inverse_gradient_of_conjugate_function {φ : H → ℝ} {gradφ gradConj : H → H}
    (hconv : ConvexOn ℝ univ φ)
    (hφ : ∀ x : H, HasFDerivAt φ (innerSL ℝ (gradφ x)) x)
    (hdom : ∀ y : H, TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) y ≠ ⊤)
    (hConj : ∀ y : H,
      HasFDerivAt
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) z).toReal)
        (innerSL ℝ (gradConj y)) y) :
    (∀ x : H, gradConj (gradφ x) = x) ∧ (∀ y : H, gradφ (gradConj y) = y) := by
  let φConj : H → EReal := TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal))
  have hdom_eq : {z : H | φConj z ≠ ⊤} = univ := eq_univ_iff_forall.mpr hdom
  have hConj_conv : ConvexOn ℝ univ (fun z ↦ (φConj z).toReal) := by
    have hraw := TauCeti.convexOn_toReal_fenchelConjugate_coe φ
    change ConvexOn ℝ {z : H | φConj z ≠ ⊤} (fun z ↦ (φConj z).toReal) at hraw
    rwa [hdom_eq] at hraw
  have hsub_eq : ∀ u y : H,
      u ∈ TauCeti.subdifferential (innerₗ H) φConj y ↔
        u ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ ((φConj z).toReal : EReal)) y := by
    intro u y
    have hfn : φConj = fun z ↦ ((φConj z).toReal : EReal) := by
      ext z; exact (TauCeti.coe_toReal_fenchelConjugate_coe (hdom z)).symm
    nth_rw 1 [hfn]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx_sub : x ∈ TauCeti.subdifferential (innerₗ H) φConj (gradφ x) :=
      (TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hconv (hφ x)).mpr rfl
    rw [hsub_eq, TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hConj_conv
      (hConj (gradφ x))] at hx_sub
    exact hx_sub.symm
  · have hy_sub : gradConj y ∈ TauCeti.subdifferential (innerₗ H) φConj y := by
      rw [hsub_eq,
        TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hConj_conv (hConj y)]
    exact (TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hconv (hφ (gradConj y))).mp hy_sub

end SetupAndDuality

/-! ### Appendix A: Auxiliary Bregman and strong-convexity lemmas -/

section AuxiliaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real-space form of `bregmanDivergence` when `φ` has inner-product gradient `gradφ y` at `y`. -/
theorem bregmanDivergence_eq_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {gradφ : H → H} {y : H} (hφ : HasFDerivAt φ (innerSL ℝ (gradφ y)) y)
    (x : H) :
    bregmanDivergence φ x y = φ x - φ y - ⟪gradφ y, x - y⟫_ℝ := by
  rw [hφ.bregmanDivergence_eq, innerSL_apply_apply]

/-- **Three-point identity / Magic identity** using `fderivWithin`
on a set `𝒳`:
`D_φ(zPlus; zStar) = D_φ(z; zStar) + (Dφ(zPlus) - Dφ(zStar))(zPlus - z) - D_φ(z; zPlus)`,
where `D_φ(u; v) = φ u - φ v - fderivWithin ℝ φ 𝒳 v (u - v)`. -/
theorem bregman_three_point_within (𝒳 : Set E) (φ : E → ℝ) (zPlus z zStar : E) :
    (φ zPlus - φ zStar - fderivWithin ℝ φ 𝒳 zStar (zPlus - zStar)) =
      (φ z - φ zStar - fderivWithin ℝ φ 𝒳 zStar (z - zStar)) +
        (fderivWithin ℝ φ 𝒳 zPlus - fderivWithin ℝ φ 𝒳 zStar) (zPlus - z) -
        (φ z - φ zPlus - fderivWithin ℝ φ 𝒳 zPlus (z - zPlus)) := by
  have h1 : zPlus - zStar = (zPlus - z) + (z - zStar) := by abel
  have h2 : z - zPlus = -(zPlus - z) := by abel
  rw [h1, h2, map_add, map_neg, sub_apply]
  ring

/-- Global `HasFDerivAt` form of the three-point identity. -/
theorem bregman_three_point_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {gradφ : H → H} (hφ : ∀ w : H, HasFDerivAt φ (innerSL ℝ (gradφ w)) w)
    (zPlus z zStar : H) :
    bregmanDivergence φ zPlus zStar =
      bregmanDivergence φ z zStar + ⟪gradφ zPlus - gradφ zStar, zPlus - z⟫_ℝ -
        bregmanDivergence φ z zPlus := by
  have h3 := (hφ zPlus).bregmanDivergence_three_point (hφ zStar) z
  have hsub : z - zPlus = -(zPlus - z) := by abel
  have heq : (innerSL ℝ (gradφ zPlus) - innerSL ℝ (gradφ zStar)) (zPlus - z) =
      ⟪gradφ zPlus - gradφ zStar, zPlus - z⟫_ℝ := by
    simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
  rw [hsub, map_neg, heq] at h3
  linarith

/-- **Bregman sandwich for convex `L`-smooth functions**:
`1 / (2 * L) * ‖∇φ(x) - ∇φ(y)‖ ^ 2 ≤ D_φ(x; y) ≤ (L / 2) * ‖x - y‖ ^ 2`. -/
theorem smoothness_bregman {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ℝ} {φ : H → ℝ} {gradφ : H → H} (hL : 0 < L) (hconv : ConvexOn ℝ univ φ)
    (hLip : TauCeti.HasLipschitzGrad L φ gradφ) (x y : H) :
    1 / (2 * L) * ‖gradφ x - gradφ y‖ ^ 2 ≤ bregmanDivergence φ x y ∧
      bregmanDivergence φ x y ≤ L / 2 * ‖x - y‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hcoco := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hconv hLip.hasFDerivAt
      hLip.apply_le_add_inner_add_div_norm_sq y x
    rw [bregmanDivergence_eq_inner (hLip.hasFDerivAt y) x]
    exact hcoco
  · have hub := hLip.apply_le_add_inner_add_div_norm_sq y x
    rw [bregmanDivergence_eq_inner (hLip.hasFDerivAt y) x]
    linarith

/-- **Subdifferential monotonicity for `μ`-strongly convex functions**: valid for any `μ : ℝ`
(including `μ = 0`). -/
theorem strong_convexity_subdifferential_mono {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} {φ : H → EReal} (hφ : TauCeti.IsStrongConvexEReal μ φ)
    {x y p q : H} (hp : p ∈ TauCeti.subdifferential (innerₗ H) φ x)
    (hq : q ∈ TauCeti.subdifferential (innerₗ H) φ y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪p - q, x - y⟫_ℝ := by
  have hx := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hp
  have hy := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hq
  have h1 := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hφ hp hy
  have h2 := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hφ hq hx
  rw [show y - x = -(x - y) by abel, inner_neg_left, norm_neg] at h1
  rw [real_inner_comm] at h1 h2
  rw [inner_sub_left]
  linarith

/-- Bregman quadratic lower bound `(μ / 2) * ‖x - y‖ ^ 2 ≤ D_φ(x; y)` for differentiable
`μ`-strongly convex functions (valid for every `μ : ℝ`, including `μ = 0`). -/
theorem strong_convexity_bregman_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} {φ : H → ℝ} {gradφ : H → H} (hφ : StrongConvexOn univ μ φ)
    (hgrad : ∀ z : H, HasFDerivAt φ (innerSL ℝ (gradφ z)) z) (x y : H) :
    (μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence φ x y := by
  have hle := hφ.add_inner_add_half_le_of_hasFDerivAt (hgrad y) x
  rw [bregmanDivergence_eq_inner (hgrad y) x]
  linarith

/-- **Bregman sandwich for differentiable `μ`-strongly convex functions (`0 < μ`)**:
`(μ / 2) * ‖x - y‖ ^ 2 ≤ D_φ(x; y) ≤ 1 / (2 * μ) * ‖∇φ(x) - ∇φ(y)‖ ^ 2`. -/
theorem strong_convexity_bregman {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : ℝ} {φ : H → ℝ} {gradφ : H → H} (hμ : 0 < μ) (hφ : StrongConvexOn univ μ φ)
    (hgrad : ∀ z : H, HasFDerivAt φ (innerSL ℝ (gradφ z)) z) (x y : H) :
    (μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence φ x y ∧
      bregmanDivergence φ x y ≤ 1 / (2 * μ) * ‖gradφ x - gradφ y‖ ^ 2 := by
  refine ⟨strong_convexity_bregman_lower hφ hgrad x y, ?_⟩
  have hlow_yx := strong_convexity_bregman_lower hφ hgrad y x
  rw [norm_sub_rev y x] at hlow_yx
  have hsym := (hgrad x).bregmanDivergence_add_symm (hgrad y)
  have heq : (innerSL ℝ (gradφ x) - innerSL ℝ (gradφ y)) (x - y) =
      ⟪gradφ x - gradφ y, x - y⟫_ℝ := by
    simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
  rw [heq] at hsym
  have hsq : 0 ≤ (μ / 2) * ‖(x - y) - (1 / μ) • (gradφ x - gradφ y)‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hμ.le), mul_pow,
    real_inner_smul_right] at hsq
  rw [real_inner_comm (gradφ x - gradφ y) (x - y)] at hsq
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hexp : (μ / 2) * (‖x - y‖ ^ 2 - 2 * ((1 / μ) * ⟪gradφ x - gradφ y, x - y⟫_ℝ) +
      (1 / μ) ^ 2 * ‖gradφ x - gradφ y‖ ^ 2) =
      (μ / 2) * ‖x - y‖ ^ 2 - ⟪gradφ x - gradφ y, x - y⟫_ℝ +
        1 / (2 * μ) * ‖gradφ x - gradφ y‖ ^ 2 := by
    field_simp
  rw [hexp] at hsq
  linarith

end AuxiliaryLemmas

/-! ### Proximal operator and Bregman proximal gradient characterizations -/

section ProximalSteps

variable {H₁ : Type*} [NormedAddCommGroup H₁]

/-- Real-stepsize Hilbert proximal operator `prox_{η φ}(v)` wrapping `TauCeti.proximalMap`. -/
@[expose] noncomputable def proxReal (φ : H₁ → EReal) (η : ℝ) (v : H₁) : H₁ :=
  TauCeti.proximalMap φ (Real.toNNReal η) v

/-- Definitional formula for `proxReal`. -/
theorem proxReal_def (φ : H₁ → EReal) (η : ℝ) (v : H₁) :
    proxReal φ η v = TauCeti.proximalMap φ (Real.toNNReal η) v := rfl

section InnerProduct

variable [InnerProductSpace ℝ H₁]

/-- Subdifferential inclusion (`x = prox_{η φ}(v) ↔ η⁻¹ • (v - x) ∈ ∂φ(x)`) for `0 < η`. -/
theorem eq_proxReal_iff_mem_subdifferential [CompleteSpace H₁] {φ : H₁ → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H₁ × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {η : ℝ} (hη : 0 < η) {v w : H₁} :
    w = proxReal φ η v ↔ (η⁻¹ • (v - w)) ∈ TauCeti.subdifferential (innerₗ H₁) φ w := by
  have hη_nn : (0 : ℝ≥0) < Real.toNNReal η := Real.toNNReal_pos.mpr hη
  rw [proxReal_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hη_nn,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hη_nn,
    Real.coe_toNNReal η hη.le]

/-- Subgradient form of the proximal update `w = proxReal φ η v`. -/
theorem smul_sub_proxReal_mem_subdifferential [CompleteSpace H₁] {φ : H₁ → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H₁ × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {η : ℝ} (hη : 0 < η) (v : H₁) :
    (η⁻¹ • (v - proxReal φ η v)) ∈ TauCeti.subdifferential (innerₗ H₁) φ (proxReal φ η v) :=
  (eq_proxReal_iff_mem_subdifferential hφ hconv hlsc hη).mp rfl

/-- Variational argmin characterization of `proxReal φ η v`. -/
theorem eq_proxReal_iff_isMinOn [CompleteSpace H₁] {φ : H₁ → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H₁ × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {η : ℝ} (hη : 0 < η) {v w : H₁} :
    w = proxReal φ η v ↔
      ∀ u : H₁,
        φ w + ((1 / (2 * η) * ‖w - v‖ ^ 2 : ℝ) : EReal) ≤
          φ u + ((1 / (2 * η) * ‖u - v‖ ^ 2 : ℝ) : EReal) := by
  have hη_nn : (0 : ℝ≥0) < Real.toNNReal η := Real.toNNReal_pos.mpr hη
  rw [proxReal_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hη_nn,
    TauCeti.mem_moreauYosidaResolvent_iff]
  have hcoe (u : H₁) :
      ((edist v u ^ 2 / (2 * ((Real.toNNReal η : ℝ≥0) : ENNReal)) : ENNReal) : EReal) =
        ((1 / (2 * η) * ‖u - v‖ ^ 2 : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hη_nn, Real.coe_toNNReal η hη.le,
      dist_eq_norm']
    congr 1; ring
  simp only [edist_ne_top, ne_eq, not_false_eq_true, true_and, hcoe, forall_true_left]

/-- First-order variational characterization of the unconstrained Bregman proximal gradient step
minimization (`\label{def:bregman_divergence}` and Section 3.1): `w` minimizes
`u ↦ γ * (F u + ⟪gVec, u⟫_ℝ) + D_φ(u; v)` iff `∇φ(w) - ∇φ(v) + γ (∇F(w) + gVec) = 0`. -/
theorem isMinOn_bregmanProxGrad_iff {φ : H₁ → ℝ} {gradφ : H₁ → H₁} (hφ_conv : ConvexOn ℝ univ φ)
    (hφ_diff : ∀ z : H₁, HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    {F : H₁ → ℝ} {gradF : H₁ → H₁} (hF_conv : ConvexOn ℝ univ F)
    (hF_diff : ∀ z : H₁, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    {γ : ℝ} (hγ : 0 < γ) (gVec v w : H₁) :
    IsMinOn (fun u ↦ γ * (F u + ⟪gVec, u⟫_ℝ) + bregmanDivergence φ u v) univ w ↔
      gradφ w - gradφ v + γ • (gradF w + gVec) = 0 := by
  let obj : H₁ → ℝ := fun u ↦ γ * (F u + ⟪gVec, u⟫_ℝ) + bregmanDivergence φ u v
  have hobj_conv : ConvexOn ℝ univ obj := by
    refine ConvexOn.add ?_ ?_
    · refine ConvexOn.smul hγ.le (ConvexOn.add hF_conv ?_)
      exact (innerSL ℝ gVec).toLinearMap.convexOn convex_univ
    · rw [show (fun u ↦ bregmanDivergence φ u v) = Optimization.bregmanProxObj φ 0 1 v from by
        ext u; simp [Optimization.bregmanProxObj_def]]
      exact Optimization.convexOn_bregmanProxObj 0 v hφ_conv zero_le_one
  have hobj_diff : HasFDerivAt obj (innerSL ℝ (gradφ w - gradφ v + γ • (gradF w + gVec))) w := by
    have h1 : HasFDerivAt (fun u ↦ γ * (F u + ⟪gVec, u⟫_ℝ))
        (γ • (innerSL ℝ (gradF w) + innerSL ℝ gVec)) w :=
      ((hF_diff w).add (innerSL ℝ gVec).hasFDerivAt).const_mul γ
    have h2 : HasFDerivAt (fun u ↦ bregmanDivergence φ u v)
        (innerSL ℝ (gradφ w) - fderiv ℝ φ v) w := by
      have hb := Optimization.hasFDerivAt_bregmanProxObj (0 : StrongDual ℝ H₁) 1 v (hφ_diff w)
      have hb' : HasFDerivAt (Optimization.bregmanProxObj φ 0 1 v)
          (innerSL ℝ (gradφ w) - fderiv ℝ φ v) w := by
        simpa only [zero_add, one_smul] using hb
      refine hb'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [Optimization.bregmanProxObj_def]
    have hfderiv_v : fderiv ℝ φ v = innerSL ℝ (gradφ v) := (hφ_diff v).fderiv
    refine (h1.add h2).congr_fderiv ?_
    ext z
    simp only [hfderiv_v, add_apply, smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  constructor
  · intro hmin
    have h0 : ∀ u : H₁, 0 ≤ ⟪gradφ w - gradφ v + γ • (gradF w + gVec), u - w⟫_ℝ := fun u ↦ by
      let p : ℝ → ℝ := fun t ↦ obj (w + t • (u - w))
      have hloc : IsLocalMin p 0 :=
        Filter.Eventually.of_forall fun t ↦ by
          simpa [p] using hmin (mem_univ (w + t • (u - w)))
      have hpath : HasDerivAt (fun t : ℝ ↦ w + t • (u - w)) (u - w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u - w)).const_add w
      have h0' : HasFDerivAt obj (innerSL ℝ (gradφ w - gradφ v + γ • (gradF w + gVec)))
          (w + (0 : ℝ) • (u - w)) := by simpa using hobj_diff
      have hp : HasDerivAt p ⟪gradφ w - gradφ v + γ • (gradF w + gVec), u - w⟫_ℝ 0 := by
        simpa only [Function.comp_def, innerSL_apply_apply] using h0'.comp_hasDerivAt 0 hpath
      exact le_of_eq (IsLocalMin.hasDerivAt_eq_zero hloc hp).symm
    have hself := h0 (w - (gradφ w - gradφ v + γ • (gradF w + gVec)))
    rw [show w - (gradφ w - gradφ v + γ • (gradF w + gVec)) - w =
        -(gradφ w - gradφ v + γ • (gradF w + gVec)) by abel,
      inner_neg_right, neg_nonneg] at hself
    exact inner_self_eq_zero.mp (le_antisymm hself (real_inner_self_nonneg))
  · intro heq u _
    have htan := hobj_conv.add_inner_le_of_hasFDerivAt
      (g := fun _ ↦ gradφ w - gradφ v + γ • (gradF w + gVec)) hobj_diff u
    rw [heq, inner_zero_left, add_zero] at htan
    exact htan

end InnerProduct

end ProximalSteps

/-! ### Composite optimization problem, saddle-point reformulation, and optimality conditions -/

section ProblemAndOptimality

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Three-operator composite objective `f(x) + g(x) + h(K x)`. -/
@[expose] def compositeObj (f : H₁ → ℝ) (g : H₁ → EReal) (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂)
    (x : H₁) : EReal :=
  (f x : EReal) + g x + h (K x)

/-- Definitional formula for `compositeObj`. -/
theorem compositeObj_def (f : H₁ → ℝ) (g : H₁ → EReal) (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂)
    (x : H₁) :
    compositeObj f g h K x = (f x : EReal) + g x + h (K x) := rfl

/-- Block linear operator `L x = (x, K x)`. -/
@[expose] noncomputable def blockOp (K : H₁ →L[ℝ] H₂) : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ H₁).prod K)

/-- Application formula for `blockOp`. -/
@[simp]
theorem blockOp_apply (K : H₁ →L[ℝ] H₂) (x : H₁) :
    blockOp K x = WithLp.toLp 2 (x, K x) := rfl

/-- Adjoint identity `⟪blockOp K x, (u, y)⟫ = ⟪x, u + K† y⟫`. -/
theorem inner_blockOp [CompleteSpace H₁] [CompleteSpace H₂] (K : H₁ →L[ℝ] H₂) (x u : H₁)
    (y : H₂) :
    ⟪blockOp K x, WithLp.toLp 2 (u, y)⟫_ℝ = ⟪x, u + ContinuousLinearMap.adjoint K y⟫_ℝ := by
  simp only [blockOp_apply, WithLp.prod_inner_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- Adjoint action `(blockOp K)† (u, y) = u + K† y`. -/
@[simp]
theorem blockOp_adjoint_apply [CompleteSpace H₁] [CompleteSpace H₂] (K : H₁ →L[ℝ] H₂)
    (v : WithLp 2 (H₁ × H₂)) :
    ContinuousLinearMap.adjoint (blockOp K) v =
      v.ofLp.1 + ContinuousLinearMap.adjoint K v.ofLp.2 := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,
    show v = WithLp.toLp 2 (v.ofLp.1, v.ofLp.2) from rfl, inner_blockOp]

/-- Saddle-point objective `g(x) + ⟪y, K x⟫ + ⟪u, x⟫ - h*(y) - f*(u)`. -/
@[expose] noncomputable def saddlePointObj (f : H₁ → ℝ) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (x : H₁) (y : H₂) (u : H₁) : EReal :=
  g x + ((⟪y, K x⟫_ℝ + ⟪u, x⟫_ℝ : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ H₂) h y -
    TauCeti.fenchelConjugate (innerₗ H₁) (fun z ↦ (f z : EReal)) u

/-- Definitional formula for `saddlePointObj`. -/
theorem saddlePointObj_def (f : H₁ → ℝ) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (x : H₁) (y : H₂) (u : H₁) :
    saddlePointObj f g h K x y u =
      g x + ((⟪y, K x⟫_ℝ + ⟪u, x⟫_ℝ : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ H₂) h y -
        TauCeti.fenchelConjugate (innerₗ H₁) (fun z ↦ (f z : EReal)) u := rfl

section CompleteProblem

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- Three-variable saddle-point optimality condition (left-hand side of
`\label{eq:main_optimality_condition}`). -/
@[expose] def IsSaddleTripleSolution (f : H₁ → ℝ) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (xStar uStar : H₁) (yStar : H₂) : Prop :=
  -(ContinuousLinearMap.adjoint K yStar + uStar) ∈ TauCeti.subdifferential (innerₗ H₁) g xStar ∧
    K xStar ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) yStar ∧
    xStar ∈ TauCeti.subdifferential (innerₗ H₁)
      (TauCeti.fenchelConjugate (innerₗ H₁) (fun z ↦ (f z : EReal))) uStar

@[simp]
theorem isSaddleTripleSolution_iff (f : H₁ → ℝ) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (xStar uStar : H₁) (yStar : H₂) :
    IsSaddleTripleSolution f g h K xStar uStar yStar ↔
      -(ContinuousLinearMap.adjoint K yStar + uStar) ∈ TauCeti.subdifferential (innerₗ H₁) g xStar ∧
        K xStar ∈
          TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) yStar ∧
        xStar ∈ TauCeti.subdifferential (innerₗ H₁)
          (TauCeti.fenchelConjugate (innerₗ H₁) (fun z ↦ (f z : EReal))) uStar := Iff.rfl

/-- Primal-dual optimality condition in `(x★, y★, z★)` (right-hand side of
`\label{eq:main_optimality_condition}`). -/
@[expose] def IsPrimalDualSolution (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (xStar : H₁) (yStar : H₂) (zStar : H₁) : Prop :=
  -(ContinuousLinearMap.adjoint K yStar + gradf zStar) ∈
      TauCeti.subdifferential (innerₗ H₁) g xStar ∧
    K xStar ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) yStar ∧
    xStar = zStar

@[simp]
theorem isPrimalDualSolution_iff (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (xStar : H₁) (yStar : H₂) (zStar : H₁) :
    IsPrimalDualSolution gradf g h K xStar yStar zStar ↔
      -(ContinuousLinearMap.adjoint K yStar + gradf zStar) ∈
          TauCeti.subdifferential (innerₗ H₁) g xStar ∧
        K xStar ∈
          TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) yStar ∧
        xStar = zStar := Iff.rfl

/-- Equivalence of the two forms of `\label{eq:main_optimality_condition}`. -/
theorem isSaddleTriple_iff_primalDual_and_eq {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (g : H₁ → EReal) (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂) (xStar uStar : H₁) (yStar : H₂) :
    IsSaddleTripleSolution f g h K xStar uStar yStar ↔
      uStar = gradf xStar ∧ IsPrimalDualSolution gradf g h K xStar yStar xStar := by
  simp only [isSaddleTripleSolution_iff, isPrimalDualSolution_iff,
    TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hf_conv (hf_diff xStar), eq_comm]
  constructor
  · rintro ⟨hg, hh, rfl⟩
    exact ⟨rfl, hg, hh, trivial⟩
  · rintro ⟨rfl, hg, hh, _⟩
    exact ⟨hg, hh, rfl⟩

/-- Existence equivalence between `\label{eq:main_optimality_condition}` formulations. -/
theorem exists_saddleTriple_iff_exists_primalDual {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (g : H₁ → EReal) (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂) (xStar : H₁) (yStar : H₂) :
    (∃ uStar : H₁, IsSaddleTripleSolution f g h K xStar uStar yStar) ↔
      ∃ zStar : H₁, IsPrimalDualSolution gradf g h K xStar yStar zStar := by
  constructor
  · rintro ⟨uStar, hsol⟩
    rw [isSaddleTriple_iff_primalDual_and_eq hf_conv hf_diff] at hsol
    exact ⟨xStar, hsol.2⟩
  · rintro ⟨zStar, hsol⟩
    obtain ⟨hg, hh, rfl⟩ := hsol
    exact ⟨gradf xStar, (isSaddleTriple_iff_primalDual_and_eq hf_conv hf_diff _ _ _ _ _ _).mpr
      ⟨rfl, hg, hh, rfl⟩⟩

/-- Every solution of `\label{eq:main_optimality_condition}` minimizes `compositeObj f g h K`
globally over `H₁`. -/
theorem isMinOn_of_isPrimalDualSolution {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    {g : H₁ → EReal} {h : H₂ → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {K : H₁ →L[ℝ] H₂} {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar) :
    IsMinOn (compositeObj f g h K) univ xStar := by
  obtain ⟨hg_mem, hh_mem, hxz⟩ := hsol
  subst hxz
  have hy_mem : yStar ∈ TauCeti.subdifferential (innerₗ H₂) h (K xStar) :=
    (TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hh_prop hh_conv
      hh_lsc).mpr hh_mem
  have hg_bot : ∀ x' : H₁, g x' ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (B := innerₗ H₁) hg_mem
  have hg_star_top : g xStar ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (B := innerₗ H₁) hg_mem
  have hh_bot : ∀ y' : H₂, h y' ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (B := innerₗ H₂) hy_mem
  have hh_star_top : h (K xStar) ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (B := innerₗ H₂) hy_mem
  intro x _
  change compositeObj f g h K xStar ≤ compositeObj f g h K x
  by_cases hgx : g x = ⊤
  · simp [compositeObj, hgx, EReal.coe_ne_bot, EReal.add_top_of_ne_bot, hh_bot (K x)]
  · by_cases hhx : h (K x) = ⊤
    · have hne_bot : ((f x : EReal) + g x) ≠ ⊥ :=
        EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot (f x), hg_bot x⟩
      simp [compositeObj, hhx, EReal.add_top_of_ne_bot hne_bot]
    · have h1 := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff xStar) x
      have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (B := innerₗ H₁) hg_mem hgx
      have h3 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (B := innerₗ H₂) hy_mem hhx
      rw [innerₗ_apply_apply, inner_neg_right, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right, real_inner_comm yStar (K (x - xStar)),
        real_inner_comm (gradf xStar) (x - xStar)] at h2
      rw [innerₗ_apply_apply, real_inner_comm, ← map_sub K x xStar] at h3
      have hreal : f xStar + (g xStar).toReal + (h (K xStar)).toReal ≤
          f x + (g x).toReal + (h (K x)).toReal := by linarith
      have hg_coe : g xStar = ((g xStar).toReal : EReal) :=
        (EReal.coe_toReal hg_star_top (hg_bot xStar)).symm
      have hh_coe : h (K xStar) = ((h (K xStar)).toReal : EReal) :=
        (EReal.coe_toReal hh_star_top (hh_bot (K xStar))).symm
      have hgx_coe : g x = ((g x).toReal : EReal) := (EReal.coe_toReal hgx (hg_bot x)).symm
      have hhx_coe : h (K x) = ((h (K x)).toReal : EReal) :=
        (EReal.coe_toReal hhx (hh_bot (K x))).symm
      simp only [compositeObj_def]
      rw [hg_coe, hh_coe, hgx_coe, hhx_coe]
      exact_mod_cast hreal

end CompleteProblem

section APGDProblem

/-- Two-variable saddle-point optimality condition for `h = 0` (left-hand side of
`\label{eq:main_prob_apgd_optimality_condition}`). -/
@[expose] def IsAPGDSaddleSolution (f : H₁ → ℝ) (g : H₁ → EReal) (xStar uStar : H₁) : Prop :=
  -uStar ∈ TauCeti.subdifferential (innerₗ H₁) g xStar ∧
    xStar ∈ TauCeti.subdifferential (innerₗ H₁)
      (TauCeti.fenchelConjugate (innerₗ H₁) (fun z ↦ (f z : EReal))) uStar

@[simp]
theorem isAPGDSaddleSolution_iff (f : H₁ → ℝ) (g : H₁ → EReal) (xStar uStar : H₁) :
    IsAPGDSaddleSolution f g xStar uStar ↔
      -uStar ∈ TauCeti.subdifferential (innerₗ H₁) g xStar ∧
        xStar ∈ TauCeti.subdifferential (innerₗ H₁)
          (TauCeti.fenchelConjugate (innerₗ H₁) (fun z ↦ (f z : EReal))) uStar := Iff.rfl

/-- Primal-dual optimality condition for `h = 0` in `(x★, z★)` (right-hand side of
`\label{eq:main_prob_apgd_optimality_condition}`). -/
@[expose] def IsAPGDSolution (gradf : H₁ → H₁) (g : H₁ → EReal) (xStar zStar : H₁) : Prop :=
  -gradf zStar ∈ TauCeti.subdifferential (innerₗ H₁) g xStar ∧ xStar = zStar

@[simp]
theorem isAPGDSolution_iff (gradf : H₁ → H₁) (g : H₁ → EReal) (xStar zStar : H₁) :
    IsAPGDSolution gradf g xStar zStar ↔
      -gradf zStar ∈ TauCeti.subdifferential (innerₗ H₁) g xStar ∧ xStar = zStar := Iff.rfl

/-- Equivalence between `\label{eq:main_prob_apgd_optimality_condition}` formulations. -/
theorem isAPGDSaddle_iff_apgdSolution_and_eq {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (g : H₁ → EReal) (xStar uStar : H₁) :
    IsAPGDSaddleSolution f g xStar uStar ↔
      uStar = gradf xStar ∧ IsAPGDSolution gradf g xStar xStar := by
  simp only [isAPGDSaddleSolution_iff, isAPGDSolution_iff,
    TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hf_conv (hf_diff xStar), eq_comm]
  constructor
  · rintro ⟨hg, rfl⟩; exact ⟨rfl, hg, trivial⟩
  · rintro ⟨rfl, hg, _⟩; exact ⟨hg, rfl⟩

/-- Existence equivalence between `\label{eq:main_prob_apgd_optimality_condition}` formulations. -/
theorem exists_apgdSaddle_iff_exists_apgdSolution {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (g : H₁ → EReal) (xStar : H₁) :
    (∃ uStar : H₁, IsAPGDSaddleSolution f g xStar uStar) ↔
      ∃ zStar : H₁, IsAPGDSolution gradf g xStar zStar := by
  constructor
  · rintro ⟨uStar, hsol⟩
    rw [isAPGDSaddle_iff_apgdSolution_and_eq hf_conv hf_diff] at hsol
    exact ⟨xStar, hsol.2⟩
  · rintro ⟨zStar, hsol⟩
    obtain ⟨hg, rfl⟩ := hsol
    exact ⟨gradf xStar, (isAPGDSaddle_iff_apgdSolution_and_eq hf_conv hf_diff _ _ _).mpr
      ⟨rfl, hg, rfl⟩⟩

/-- A solution of `\label{eq:main_prob_apgd_optimality_condition}` minimizes `f + g`. -/
theorem isMinOn_of_isAPGDSolution [CompleteSpace H₁] {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    {g : H₁ → EReal} {xStar zStar : H₁} (hsol : IsAPGDSolution gradf g xStar zStar) :
    IsMinOn (fun x ↦ (f x : EReal) + g x) univ xStar := by
  have hh_prop : TauCeti.IsProper (0 : H₁ → EReal) := TauCeti.isProper_coe (0 : H₁ → ℝ)
  have hh_conv : Convex ℝ {p : H₁ × ℝ | (0 : H₁ → EReal) p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb _
    simp only [mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hh_lsc : LowerSemicontinuous (0 : H₁ → EReal) := continuous_const.lowerSemicontinuous
  have h0 : 0 ∈ TauCeti.subdifferential (innerₗ H₁)
      (TauCeti.fenchelConjugate (innerₗ H₁) (0 : H₁ → EReal)) (0 : H₁) := by
    rw [← TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hh_prop hh_conv
        hh_lsc, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H₁) hh_prop]
    intro _; exact le_rfl
  have hpd : IsPrimalDualSolution gradf g (0 : H₁ → EReal) (0 : H₁ →L[ℝ] H₁) xStar 0 zStar := by
    refine ⟨?_, ?_, hsol.2⟩
    · simpa using hsol.1
    · simpa using h0
  intro x _
  have hm := isMinOn_of_isPrimalDualSolution hf_conv hf_diff hh_prop hh_conv hh_lsc hpd (mem_univ x)
  simpa [compositeObj_def] using hm

end APGDProblem

end ProblemAndOptimality

end Papers.arxiv_2605_26985
