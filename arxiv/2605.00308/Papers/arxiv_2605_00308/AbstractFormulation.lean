module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint

/-!
# Abstract Residual Minimisation Formulation

Formalization of Section 2 (`\label{sec:abstract-formulation}`, lines 32–75) of
`analysis.tex` (`arXiv:2605.00308`).

We define the residual loss functional `residualLoss`, formalize the well-posedness assumption
via `IsWellPosedResidualOp` together with the bounded-linear-map
constructor `clmOfLinearBound`, prove the Banach-space well-posedness lemma (injectivity, closed
range, bijectivity via the closed-range theorem and open mapping theorem, unique global
minimisation of the residual loss, and a priori stability `α * ‖u‖ ≤ ‖ℓ‖`), establish the Hilbert
least-squares equivalence (`⟪T u, T v⟫_ℝ = ⟪ℓ, T v⟫_ℝ`), Fréchet differentiability, and strict
convexity of `v ↦ ‖T v - ℓ‖ ^ 2`, and instantiate the theory on a nontrivial sheared linear
operator on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_00308`:

* `residualLoss`, `residualLoss_def`, `residualLoss_apply`, `residualLoss_nonneg`,
  `residualLoss_eq_zero_iff`, `residualLoss_pow_two_div`: residual loss functional
  $\mathscr{J}(v) = \|T v - \ell\|^p$ and power-rescaling identities.
* `IsWellPosedResidualOp`, `isWellPosedResidualOp_iff`, `clmOfLinearBound`,
  `norm_clmOfLinearBound_le`, `injective_precomp_iff`,
  `isWellPosedResidualOp_clmOfLinearBound`,
  `isWellPosedResidualOp_clmOfLinearBound_of_forall_dual`:
  abstract well-posedness assumption and linear-bound constructor.
* `antilipschitz_of_isWellPosedResidualOp`, `injective_of_isWellPosedResidualOp`,
  `ker_eq_bot_of_isWellPosedResidualOp`, `isClosed_range_of_isWellPosedResidualOp`,
  `bijective_of_isWellPosedResidualOp`, `existsUnique_eq_of_isWellPosedResidualOp`,
  `residualLoss_isGlobalMin_iff_eq`, `existsUnique_min_residualLoss`, `mul_norm_le_of_eq`,
  `norm_le_div_of_eq`: Banach-space well-posedness lemma and stability estimate.
* `isGlobalMin_residualLoss_iff_leastSquares`, `leastSquares_iff_inner_eq`,
  `strictConvexOn_sq_norm_residual`, `strictConvexOn_sq_norm_residual_of_isWellPosedResidualOp`,
  `hasFDerivAt_sq_norm_residual`, `residualLoss_isGlobalMin_iff_inner_eq`,
  `eq_iff_inner_eq_of_isWellPosedResidualOp`, `existsUnique_inner_eq_of_isWellPosedResidualOp`:
  Hilbert least-squares variational formulation, first-order optimality, and strict convexity.
* `shearResidualLinearMap`, `shearResidualOp`, `instIsWellPosedResidualOpShearResidualOp`,
  `shearResidualOp_constants_lt`, `shearResidualOp_eq_witness`,
  `shearResidualOp_normal_eq_witness`: concrete nontrivial instantiation on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `analysis.tex`, Section 2 (`\label{sec:abstract-formulation}`,
  lines 32–75):
  - Residual loss functional (`\label{eq:abstract_problem}`, lines 41–47): `residualLoss` and API.
  - Assumption 1 (`\label{assumption:well-posed}`, lines 49–59): `IsWellPosedResidualOp`,
    `clmOfLinearBound`,
    `isWellPosedResidualOp_clmOfLinearBound`.
  - Well-posedness Lemma (lines 60–68): `bijective_of_isWellPosedResidualOp`,
    `existsUnique_eq_of_isWellPosedResidualOp`, `existsUnique_min_residualLoss`,
    `mul_norm_le_of_eq`, `norm_le_div_of_eq`.
  - Hilbert least-squares formulation (lines 70–74):
    `isGlobalMin_residualLoss_iff_leastSquares`, `leastSquares_iff_inner_eq`,
    `strictConvexOn_sq_norm_residual`, `hasFDerivAt_sq_norm_residual`,
    `eq_iff_inner_eq_of_isWellPosedResidualOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00308

open scoped InnerProductSpace

/-! ### Residual loss functional -/

section ResidualLoss

/-- Residual loss functional `J(v) = ‖T v - ℓ‖ ^ p` for an operator `T : X → Y`, right-hand side
`ℓ : Y`, and exponent `p : ℝ`. -/
noncomputable def residualLoss {X Y : Type*} [SeminormedAddCommGroup Y] (T : X → Y) (ℓ : Y)
    (p : ℝ) (v : X) : ℝ :=
  ‖T v - ℓ‖ ^ p

/-- Definitional formula for `residualLoss`. -/
theorem residualLoss_def {X Y : Type*} [SeminormedAddCommGroup Y] (T : X → Y) (ℓ : Y) (p : ℝ) :
    residualLoss T ℓ p = fun v : X ↦ ‖T v - ℓ‖ ^ p := rfl

/-- Evaluation of `residualLoss` at `v : X`. -/
@[simp, grind =]
theorem residualLoss_apply {X Y : Type*} [SeminormedAddCommGroup Y] (T : X → Y) (ℓ : Y) (p : ℝ)
    (v : X) : residualLoss T ℓ p v = ‖T v - ℓ‖ ^ p := rfl

/-- The residual loss functional is nonnegative for every exponent `p : ℝ`. -/
theorem residualLoss_nonneg {X Y : Type*} [SeminormedAddCommGroup Y] (T : X → Y) (ℓ : Y) (p : ℝ)
    (v : X) : 0 ≤ residualLoss T ℓ p v := by
  rw [residualLoss_apply]
  exact Real.rpow_nonneg (norm_nonneg _) p

/-- For `0 < p` and a normed codomain `Y`, `residualLoss T ℓ p v = 0` iff `T v = ℓ`. -/
theorem residualLoss_eq_zero_iff {X Y : Type*} [NormedAddCommGroup Y] {T : X → Y} {ℓ : Y}
    {p : ℝ} (hp : 0 < p) {v : X} :
    residualLoss T ℓ p v = 0 ↔ T v = ℓ := by
  rw [residualLoss_apply, Real.rpow_eq_zero (norm_nonneg _) hp.ne', norm_eq_zero, sub_eq_zero]

/-- For `0 < p`, raising `residualLoss T ℓ p v` to the power `2 / p` recovers `‖T v - ℓ‖ ^ 2`. -/
theorem residualLoss_pow_two_div {X Y : Type*} [SeminormedAddCommGroup Y] (T : X → Y) (ℓ : Y)
    {p : ℝ} (hp : 0 < p) (v : X) :
    residualLoss T ℓ p v ^ (2 / p) = ‖T v - ℓ‖ ^ 2 := by
  rw [residualLoss_apply, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp.ne',
    Real.rpow_two]

end ResidualLoss

/-! ### Well-posedness assumption on linear residual operators -/

section WellPosedAssumption

/-- Well-posedness assumption for a continuous linear operator `T : X →L[ℝ] Y`:
boundedness above with `C_T > 0`, coercivity below with `α > 0`, and injectivity of the
Banach adjoint `ContinuousLinearMap.precomp ℝ T`. -/
class IsWellPosedResidualOp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (C_T α : ℝ) : Prop where
  /-- Positivity of the upper bound constant `C_T`. -/
  upper_pos : 0 < C_T
  /-- Boundedness above: `‖T u‖ ≤ C_T * ‖u‖` for every `u : X`. -/
  norm_apply_le : ∀ u : X, ‖T u‖ ≤ C_T * ‖u‖
  /-- Positivity of the lower bound constant `α`. -/
  lower_pos : 0 < α
  /-- Boundedness below (coercivity): `α * ‖u‖ ≤ ‖T u‖` for every `u : X`. -/
  le_norm_apply : ∀ u : X, α * ‖u‖ ≤ ‖T u‖
  /-- Injectivity of the Banach transpose `T' : Y' → X'`. -/
  injective_adjoint : Function.Injective
    (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X)

/-- Equivalence characterization of `IsWellPosedResidualOp`. -/
@[simp, grind =]
theorem isWellPosedResidualOp_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (C_T α : ℝ) :
    IsWellPosedResidualOp T C_T α ↔
      0 < C_T ∧ (∀ u : X, ‖T u‖ ≤ C_T * ‖u‖) ∧
        0 < α ∧ (∀ u : X, α * ‖u‖ ≤ ‖T u‖) ∧
        Function.Injective
          (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) :=
  ⟨fun h ↦ ⟨h.upper_pos, h.norm_apply_le, h.lower_pos, h.le_norm_apply, h.injective_adjoint⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Construct a continuous linear operator `X →L[ℝ] Y` from an arbitrary linear map
`T : X →ₗ[ℝ] Y` satisfying `∀ u : X, ‖T u‖ ≤ C_T * ‖u‖`. -/
def clmOfLinearBound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) (C_T : ℝ)
    (hbound : ∀ u : X, ‖T u‖ ≤ C_T * ‖u‖) : X →L[ℝ] Y :=
  T.mkContinuous C_T hbound

/-- Definitional formula for `clmOfLinearBound`. -/
theorem clmOfLinearBound_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) (C_T : ℝ)
    (hbound : ∀ u : X, ‖T u‖ ≤ C_T * ‖u‖) :
    clmOfLinearBound T C_T hbound = T.mkContinuous C_T hbound := rfl

/-- Pointwise evaluation of `clmOfLinearBound`. -/
@[simp, grind =]
theorem clmOfLinearBound_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) (C_T : ℝ)
    (hbound : ∀ u : X, ‖T u‖ ≤ C_T * ‖u‖) (u : X) :
    clmOfLinearBound T C_T hbound u = T u := rfl

/-- For `0 < C_T`, the operator norm of `clmOfLinearBound T C_T hbound` is at most `C_T`. -/
theorem norm_clmOfLinearBound_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) {C_T : ℝ} (hC : 0 < C_T)
    (hbound : ∀ u : X, ‖T u‖ ≤ C_T * ‖u‖) :
    ‖clmOfLinearBound T C_T hbound‖ ≤ C_T :=
  T.mkContinuous_norm_le hC.le hbound

/-- Characterization of injectivity of the Banach transpose `ContinuousLinearMap.precomp ℝ T`
via vanishing of dual pairings on the range of `T`. -/
theorem injective_precomp_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    Function.Injective
        (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) ↔
      ∀ g : StrongDual ℝ Y, (∀ u : X, g (T u) = 0) → g = 0 := by
  constructor
  · intro hinj g hg
    apply hinj
    ext u
    simp [hg u]
  · intro hvanish g₁ g₂ hfg
    have hsub : g₁ - g₂ = 0 := hvanish (g₁ - g₂) fun u ↦ by
      have hu := DFunLike.congr_fun hfg u
      simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] at hu
      simp [hu]
    exact sub_eq_zero.mp hsub

/-- Construct a `IsWellPosedResidualOp` witness for `clmOfLinearBound T C_T hbound` from
upper boundedness (`0 < C_T`), coercivity (`0 < α`), and injectivity of the Banach transpose. -/
theorem isWellPosedResidualOp_clmOfLinearBound {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) {C_T α : ℝ}
    (hC : 0 < C_T) (hbound : ∀ u : X, ‖T u‖ ≤ C_T * ‖u‖)
    (hα : 0 < α) (hcoer : ∀ u : X, α * ‖u‖ ≤ ‖T u‖)
    (hadj : Function.Injective (ContinuousLinearMap.precomp ℝ
      (clmOfLinearBound T C_T hbound) : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X)) :
    IsWellPosedResidualOp (clmOfLinearBound T C_T hbound) C_T α :=
  ⟨hC, hbound, hα, hcoer, hadj⟩

/-- Variant of `isWellPosedResidualOp_clmOfLinearBound` phrasing transpose injectivity directly
in terms of continuous linear functionals vanishing on the range of `T`. -/
theorem isWellPosedResidualOp_clmOfLinearBound_of_forall_dual {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →ₗ[ℝ] Y) {C_T α : ℝ} (hC : 0 < C_T) (hbound : ∀ u : X, ‖T u‖ ≤ C_T * ‖u‖)
    (hα : 0 < α) (hcoer : ∀ u : X, α * ‖u‖ ≤ ‖T u‖)
    (hdual : ∀ g : StrongDual ℝ Y, (∀ u : X, g (T u) = 0) → g = 0) :
    IsWellPosedResidualOp (clmOfLinearBound T C_T hbound) C_T α :=
  isWellPosedResidualOp_clmOfLinearBound T hC hbound hα hcoer
    ((injective_precomp_iff (clmOfLinearBound T C_T hbound)).mpr hdual)

end WellPosedAssumption

/-! ### Banach-space well-posedness and a priori stability -/

section WellPosedNormed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A coercive residual operator is antilipschitz with constant `α⁻¹`. -/
theorem antilipschitz_of_isWellPosedResidualOp (T : X →L[ℝ] Y) (C_T α : ℝ)
    [IsWellPosedResidualOp T C_T α] :
    AntilipschitzWith
      ⟨α⁻¹, inv_nonneg.mpr (IsWellPosedResidualOp.lower_pos (T := T) (C_T := C_T)).le⟩ T := by
  refine T.antilipschitz_of_bound fun u ↦ ?_
  have hα : 0 < α := IsWellPosedResidualOp.lower_pos (T := T) (C_T := C_T)
  have hcoer := IsWellPosedResidualOp.le_norm_apply (T := T) (C_T := C_T) (α := α) u
  have hle : ‖u‖ ≤ α⁻¹ * ‖T u‖ := (le_inv_mul_iff₀ hα).mpr hcoer
  exact hle

/-- A well-posed residual operator is injective. -/
theorem injective_of_isWellPosedResidualOp (T : X →L[ℝ] Y) (C_T α : ℝ)
    [IsWellPosedResidualOp T C_T α] : Function.Injective T :=
  (antilipschitz_of_isWellPosedResidualOp T C_T α).injective

/-- The kernel of a well-posed residual operator is trivial (`T.ker = ⊥`). -/
theorem ker_eq_bot_of_isWellPosedResidualOp (T : X →L[ℝ] Y) (C_T α : ℝ)
    [IsWellPosedResidualOp T C_T α] : T.ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_of_isWellPosedResidualOp T C_T α)

/-- A priori coercivity estimate `α * ‖u‖ ≤ ‖ℓ‖` for a solution `T u = ℓ`. -/
theorem mul_norm_le_of_eq (T : X →L[ℝ] Y) (C_T α : ℝ) [IsWellPosedResidualOp T C_T α]
    {u : X} {ℓ : Y} (hu : T u = ℓ) : α * ‖u‖ ≤ ‖ℓ‖ := by
  rw [← hu]
  exact IsWellPosedResidualOp.le_norm_apply (T := T) (C_T := C_T) (α := α) u

/-- A priori norm bound `‖u‖ ≤ ‖ℓ‖ / α` for a solution `T u = ℓ`. -/
theorem norm_le_div_of_eq (T : X →L[ℝ] Y) (C_T α : ℝ) [IsWellPosedResidualOp T C_T α]
    {u : X} {ℓ : Y} (hu : T u = ℓ) : ‖u‖ ≤ ‖ℓ‖ / α := by
  have hα : 0 < α := IsWellPosedResidualOp.lower_pos (T := T) (C_T := C_T)
  exact (le_div_iff₀' hα).mpr (mul_norm_le_of_eq T C_T α hu)

end WellPosedNormed

section WellPosedCompleteDomain

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A coercive operator on a Banach space `X` has closed range in `Y`. -/
theorem isClosed_range_of_isWellPosedResidualOp (T : X →L[ℝ] Y) (C_T α : ℝ)
    [IsWellPosedResidualOp T C_T α] : IsClosed (T.range : Set Y) := by
  have hclosed :=
    (antilipschitz_of_isWellPosedResidualOp T C_T α).isClosed_range T.uniformContinuous
  simpa only [ContinuousLinearMap.coe_coe, LinearMap.coe_range] using hclosed

end WellPosedCompleteDomain

section WellPosedBanach

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Well-posedness lemma (bijectivity): under `IsWellPosedResidualOp` between Banach spaces `X`
and `Y`, `T` is bijective via the closed-range theorem and open mapping theorem. -/
theorem bijective_of_isWellPosedResidualOp (T : X →L[ℝ] Y) (C_T α : ℝ)
    [IsWellPosedResidualOp T C_T α] : Function.Bijective T := by
  have hclosed := isClosed_range_of_isWellPosedResidualOp T C_T α
  have hrange : (ContinuousLinearMap.precomp ℝ T :
      StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).range = ⊤ := by
    rw [ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker T hclosed,
      ker_eq_bot_of_isWellPosedResidualOp T C_T α, eq_top_iff]
    intro f _ x hx
    simp only [Submodule.mem_bot] at hx
    rw [hx, LinearMap.flip_apply, topDualPairing_apply, map_zero]
  have hsurj : Function.Surjective
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) :=
    LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) :=
    IsWellPosedResidualOp.injective_adjoint (T := T) (C_T := C_T) (α := α)
  exact (ContinuousLinearMap.bijective_precomp_iff T).mp ⟨hinj, hsurj⟩

/-- Existence and uniqueness of the exact equation solution `T u = ℓ` for every `ℓ : Y`. -/
theorem existsUnique_eq_of_isWellPosedResidualOp (T : X →L[ℝ] Y) (C_T α : ℝ)
    [IsWellPosedResidualOp T C_T α] (ℓ : Y) : ∃! u : X, T u = ℓ :=
  (bijective_of_isWellPosedResidualOp T C_T α).existsUnique ℓ

/-- For `0 < p`, global minimizers of `residualLoss T ℓ p` coincide with exact solutions
`T u = ℓ`. -/
theorem residualLoss_isGlobalMin_iff_eq (T : X →L[ℝ] Y) (C_T α : ℝ)
    [IsWellPosedResidualOp T C_T α] {ℓ : Y} {p : ℝ} (hp : 0 < p) {u : X} :
    (∀ v : X, residualLoss T ℓ p u ≤ residualLoss T ℓ p v) ↔ T u = ℓ := by
  constructor
  · intro hmin
    obtain ⟨w, hw⟩ := (bijective_of_isWellPosedResidualOp T C_T α).2 ℓ
    have hle : residualLoss T ℓ p u ≤ 0 := by
      calc
        residualLoss T ℓ p u ≤ residualLoss T ℓ p w := hmin w
        _ = 0 := (residualLoss_eq_zero_iff hp).mpr hw
    have heq : residualLoss T ℓ p u = 0 :=
      le_antisymm hle (residualLoss_nonneg T ℓ p u)
    exact (residualLoss_eq_zero_iff hp).mp heq
  · intro hu v
    rw [(residualLoss_eq_zero_iff hp).mpr hu]
    exact residualLoss_nonneg T ℓ p v

/-- For `1 ≤ p` and every `ℓ : Y`, `residualLoss T ℓ p` admits a unique global minimizer. -/
theorem existsUnique_min_residualLoss (T : X →L[ℝ] Y) (C_T α : ℝ)
    [IsWellPosedResidualOp T C_T α] {p : ℝ} (hp : 1 ≤ p) (ℓ : Y) :
    ∃! u : X, ∀ v : X, residualLoss T ℓ p u ≤ residualLoss T ℓ p v := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨u, hu, huniq⟩ := existsUnique_eq_of_isWellPosedResidualOp T C_T α ℓ
  refine ⟨u, (residualLoss_isGlobalMin_iff_eq T C_T α hp_pos).mpr hu, fun v hv ↦ ?_⟩
  exact huniq v ((residualLoss_isGlobalMin_iff_eq T C_T α hp_pos).mp hv)

end WellPosedBanach

/-! ### Hilbert least-squares formulation, first-order optimality, and strict convexity -/

section LeastSquares

/-- Equivalence between minimizing `residualLoss T ℓ p` (`0 < p`) and minimizing the squared
residual norm `‖T v - ℓ‖ ^ 2`. -/
theorem isGlobalMin_residualLoss_iff_leastSquares {X Y : Type*} [SeminormedAddCommGroup Y]
    (T : X → Y) (ℓ : Y) {p : ℝ} (hp : 0 < p) (u : X) :
    (∀ v : X, residualLoss T ℓ p u ≤ residualLoss T ℓ p v) ↔
      ∀ v : X, ‖T u - ℓ‖ ^ 2 ≤ ‖T v - ℓ‖ ^ 2 := by
  refine forall_congr' fun v ↦ ?_
  rw [residualLoss_apply, residualLoss_apply,
    Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- First-order variational characterization in a real inner product space: for any linear map
`T : X →ₗ[ℝ] Y`, `u` minimizes `v ↦ ‖T v - ℓ‖ ^ 2` iff the normal equation
`⟪T u, T v⟫_ℝ = ⟪ℓ, T v⟫_ℝ` holds for all `v : X`. -/
theorem leastSquares_iff_inner_eq {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (T : X →ₗ[ℝ] Y) (ℓ : Y) (u : X) :
    (∀ v : X, ‖T u - ℓ‖ ^ 2 ≤ ‖T v - ℓ‖ ^ 2) ↔ ∀ v : X, ⟪T u, T v⟫_ℝ = ⟪ℓ, T v⟫_ℝ := by
  constructor
  · intro hmin v
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ⟪T u - ℓ, T v⟫_ℝ + t ^ 2 * ‖T v‖ ^ 2 := by
      intro t
      have hle := hmin (u + t • v)
      have hexp : T (u + t • v) - ℓ = (T u - ℓ) + t • T v := by
        simp [map_add, map_smul, sub_add_eq_add_sub]
      rw [hexp, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at hle
      linarith
    set c : ℝ := ⟪T u - ℓ, T v⟫_ℝ
    set d : ℝ := ‖T v‖ ^ 2
    have hd : 0 ≤ d := sq_nonneg _
    have hspec := hquad (-(c / (d + 1)))
    have hneg : 2 * (-(c / (d + 1))) * c + (-(c / (d + 1))) ^ 2 * d =
        -(c ^ 2 * (d + 2)) / (d + 1) ^ 2 := by
      have hd1 : d + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hneg] at hspec
    have hnum : 0 ≤ -(c ^ 2 * (d + 2)) := by
      have hd1 : (d + 1) ^ 2 ≠ 0 := by positivity
      have hmul := mul_nonneg hspec (sq_nonneg (d + 1))
      rwa [div_mul_cancel₀ _ hd1] at hmul
    have hc2 : c ^ 2 ≤ 0 := by nlinarith
    have hc : c = 0 := sq_eq_zero_iff.mp (le_antisymm hc2 (sq_nonneg c))
    simpa [c, inner_sub_left, sub_eq_zero] using hc
  · intro hnorm v
    have hsub : T v - ℓ = (T u - ℓ) + T (v - u) := by
      rw [map_sub]
      abel
    have horth : ⟪T u - ℓ, T (v - u)⟫_ℝ = 0 := by
      rw [inner_sub_left, hnorm (v - u), sub_self]
    rw [hsub, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖T (v - u)‖]

/-- Strict convexity of the squared residual functional `v ↦ ‖T v - ℓ‖ ^ 2` on `Set.univ`
whenever `T : X →ₗ[ℝ] Y` is injective and `Y` is a real inner product space. -/
theorem strictConvexOn_sq_norm_residual {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (T : X →ₗ[ℝ] Y)
    (hT : Function.Injective T) (ℓ : Y) :
    StrictConvexOn ℝ Set.univ (fun v : X ↦ ‖T v - ℓ‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set u := T x - ℓ
  set v := T y - ℓ
  have huv_ne : u ≠ v := by
    intro heq
    apply hxy
    apply hT
    exact sub_left_inj.mp heq
  have huv_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv_ne))
  have hcomb : T (a • x + b • y) - ℓ = a • u + b • v := by
    have hℓ : (a + b) • ℓ = ℓ := by rw [hab, one_smul]
    calc
      T (a • x + b • y) - ℓ = a • T x + b • T y - (a + b) • ℓ := by
        rw [map_add, map_smul, map_smul, hℓ]
      _ = a • (T x - ℓ) + b • (T y - ℓ) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  have hgap : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    have ha' : a * ‖u‖ ^ 2 = (a + b) * (a * ‖u‖ ^ 2) := by rw [hab, one_mul]
    have hb' : b * ‖v‖ ^ 2 = (a + b) * (b * ‖v‖ ^ 2) := by rw [hab, one_mul]
    rw [norm_add_sq_real (a • u) (b • v), norm_sub_sq_real u v, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    nlinarith
  have hpos : 0 < a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 := by
    rw [hgap]
    exact mul_pos (mul_pos ha hb) huv_pos
  simp only [smul_eq_mul]
  rw [hcomb]
  linarith

/-- Strict convexity of `v ↦ ‖T v - ℓ‖ ^ 2` for a continuous linear operator `T` satisfying
`IsWellPosedResidualOp T C_T α`. -/
theorem strictConvexOn_sq_norm_residual_of_isWellPosedResidualOp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : X →L[ℝ] Y) (C_T α : ℝ) [IsWellPosedResidualOp T C_T α] (ℓ : Y) :
    StrictConvexOn ℝ Set.univ (fun v : X ↦ ‖T v - ℓ‖ ^ 2) :=
  strictConvexOn_sq_norm_residual (T : X →ₗ[ℝ] Y) (injective_of_isWellPosedResidualOp T C_T α) ℓ

/-- Fréchet differentiability of the squared residual functional `v ↦ ‖T v - ℓ‖ ^ 2` for a
continuous linear operator `T : X →L[ℝ] Y` into a real inner product space. -/
theorem hasFDerivAt_sq_norm_residual {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (T : X →L[ℝ] Y) (ℓ : Y) (u : X) :
    HasFDerivAt (fun v : X ↦ ‖T v - ℓ‖ ^ 2)
      (2 • (innerSL ℝ (T u - ℓ)).comp T) u :=
  (T.hasFDerivAt.sub_const ℓ).norm_sq

/-- Equivalence between minimizing `residualLoss T ℓ p` (`0 < p`) and the Hilbert normal
equations for any linear operator `T : X →ₗ[ℝ] Y`. -/
theorem residualLoss_isGlobalMin_iff_inner_eq {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (T : X →ₗ[ℝ] Y) (ℓ : Y) {p : ℝ}
    (hp : 0 < p) (u : X) :
    (∀ v : X, residualLoss T ℓ p u ≤ residualLoss T ℓ p v) ↔
      ∀ v : X, ⟪T u, T v⟫_ℝ = ⟪ℓ, T v⟫_ℝ :=
  (isGlobalMin_residualLoss_iff_leastSquares T ℓ hp u).trans
    (leastSquares_iff_inner_eq T ℓ u)

/-- Under `IsWellPosedResidualOp` between a Banach space `X` and a real Hilbert space `Y`,
`T u = ℓ` is equivalent to the least-squares normal equation `∀ v, ⟪T u, T v⟫_ℝ = ⟪ℓ, T v⟫_ℝ`. -/
theorem eq_iff_inner_eq_of_isWellPosedResidualOp {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (T : X →L[ℝ] Y) (C_T α : ℝ) [IsWellPosedResidualOp T C_T α]
    (ℓ : Y) (u : X) :
    T u = ℓ ↔ ∀ v : X, ⟪T u, T v⟫_ℝ = ⟪ℓ, T v⟫_ℝ := by
  rw [← residualLoss_isGlobalMin_iff_eq T C_T α zero_lt_one (u := u)]
  exact residualLoss_isGlobalMin_iff_inner_eq (T : X →ₗ[ℝ] Y) ℓ zero_lt_one u

/-- Under `IsWellPosedResidualOp` between a Banach space `X` and a real Hilbert space `Y`,
the least-squares normal equation has a unique solution for every `ℓ : Y`. -/
theorem existsUnique_inner_eq_of_isWellPosedResidualOp {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (T : X →L[ℝ] Y) (C_T α : ℝ) [IsWellPosedResidualOp T C_T α]
    (ℓ : Y) :
    ∃! u : X, ∀ v : X, ⟪T u, T v⟫_ℝ = ⟪ℓ, T v⟫_ℝ := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_eq_of_isWellPosedResidualOp T C_T α ℓ
  refine ⟨u, (eq_iff_inner_eq_of_isWellPosedResidualOp T C_T α ℓ u).mp hu, fun w hw ↦ ?_⟩
  exact huniq w ((eq_iff_inner_eq_of_isWellPosedResidualOp T C_T α ℓ w).mpr hw)

end LeastSquares

/-! ### Concrete nontrivial instantiation on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteExample

/-- Invertible sheared linear operator `(x₀, x₁) ↦ (2 x₀ + x₁, 3 x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def shearResidualLinearMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 * x 0 + x 1 else 3 * x 1
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Coordinatewise evaluation of `shearResidualLinearMap`. -/
@[simp, grind =]
theorem shearResidualLinearMap_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    shearResidualLinearMap x i = if i = 0 then 2 * x 0 + x 1 else 3 * x 1 := rfl

/-- Boundedness above of `shearResidualLinearMap` with constant `C_T = 4`. -/
theorem shearResidualLinearMap_norm_le (u : EuclideanSpace ℝ (Fin 2)) :
    ‖shearResidualLinearMap u‖ ≤ 4 * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [shearResidualLinearMap_apply, Fin.isValue, Real.norm_eq_abs, sq_abs]
  norm_num
  nlinarith [sq_nonneg (2 * u 0 - u 1), sq_nonneg (u 0), sq_nonneg (u 1)]

/-- Coercivity lower bound of `shearResidualLinearMap` with constant `α = 1`. -/
theorem shearResidualLinearMap_coercive (u : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖u‖ ≤ ‖shearResidualLinearMap u‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [shearResidualLinearMap_apply, Fin.isValue, Real.norm_eq_abs, sq_abs]
  norm_num
  nlinarith [sq_nonneg (u 0 + 2 * u 1), sq_nonneg (u 0), sq_nonneg (u 1)]

/-- Continuous linear operator version of `shearResidualLinearMap` via `clmOfLinearBound` with
upper bound `C_T = 4`. -/
noncomputable def shearResidualOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  clmOfLinearBound shearResidualLinearMap 4 shearResidualLinearMap_norm_le

/-- Definitional formula for `shearResidualOp`. -/
theorem shearResidualOp_def :
    shearResidualOp = clmOfLinearBound shearResidualLinearMap 4 shearResidualLinearMap_norm_le :=
  rfl

/-- Coordinatewise evaluation of `shearResidualOp`. -/
@[simp, grind =]
theorem shearResidualOp_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    shearResidualOp x i = if i = 0 then 2 * x 0 + x 1 else 3 * x 1 := rfl

/-- `shearResidualOp` satisfies `IsWellPosedResidualOp shearResidualOp 4 1` with `0 < α < C_T`. -/
instance instIsWellPosedResidualOpShearResidualOp :
    IsWellPosedResidualOp shearResidualOp 4 1 := by
  refine isWellPosedResidualOp_clmOfLinearBound_of_forall_dual shearResidualLinearMap
    (by norm_num) shearResidualLinearMap_norm_le (by norm_num) shearResidualLinearMap_coercive
    fun g hg ↦ ?_
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1
  have he₀_apply : shearResidualLinearMap e₀ = (2 : ℝ) • e₀ := by
    ext i
    fin_cases i <;> simp [e₀]
  have he₁_apply : shearResidualLinearMap e₁ = e₀ + (3 : ℝ) • e₁ := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hg₀ : g e₀ = 0 := by
    have h0 := hg e₀
    rw [he₀_apply, map_smul, smul_eq_mul] at h0
    linarith
  have hg₁ : g e₁ = 0 := by
    have h1 := hg e₁
    rw [he₁_apply, map_add, map_smul, smul_eq_mul, hg₀, zero_add] at h1
    linarith
  ext y
  have hy : y = y 0 • e₀ + y 1 • e₁ := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  rw [hy, map_add, map_smul, map_smul, hg₀, hg₁, smul_zero, smul_zero, add_zero, zero_apply]

/-- Explicit constant separation `0 < 1 < 4` for the `shearResidualOp` well-posedness witness. -/
theorem shearResidualOp_constants_lt : (0 : ℝ) < 1 ∧ (1 : ℝ) < 4 := by norm_num

/-- Explicit solution and stability check: for `u = (2, 1)` and `ℓ = (5, 3)`,
`shearResidualOp u = ℓ`, `1 * ‖u‖ ≤ ‖ℓ‖`, and `u` is the unique global minimizer of
`residualLoss shearResidualOp ℓ p` for all `1 ≤ p`. -/
theorem shearResidualOp_eq_witness :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 else 1
    let ℓ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 5 else 3
    shearResidualOp u = ℓ ∧ 1 * ‖u‖ ≤ ‖ℓ‖ ∧
      ∀ {p : ℝ}, 1 ≤ p →
        (∀ v : EuclideanSpace ℝ (Fin 2),
          residualLoss shearResidualOp ℓ p u ≤ residualLoss shearResidualOp ℓ p v) := by
  intro u ℓ
  have hu : shearResidualOp u = ℓ := by
    ext i
    fin_cases i
    · simp [u, ℓ]
      norm_num
    · simp [u, ℓ]
  refine ⟨hu, mul_norm_le_of_eq shearResidualOp 4 1 hu, fun {p} hp ↦ ?_⟩
  exact (residualLoss_isGlobalMin_iff_eq shearResidualOp 4 1
    (lt_of_lt_of_le zero_lt_one hp)).mpr hu

/-- Hilbert normal equation witness: `u = (2, 1)` satisfies
`⟪shearResidualOp u, shearResidualOp v⟫_ℝ = ⟪ℓ, shearResidualOp v⟫_ℝ` for all `v`, while `0` fails
the normal equation at `v₀ = (1, 0)`. -/
theorem shearResidualOp_normal_eq_witness :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 else 1
    let ℓ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 5 else 3
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
    (∀ v : EuclideanSpace ℝ (Fin 2),
        ⟪shearResidualOp u, shearResidualOp v⟫_ℝ = ⟪ℓ, shearResidualOp v⟫_ℝ) ∧
      ⟪shearResidualOp 0, shearResidualOp v₀⟫_ℝ ≠ ⟪ℓ, shearResidualOp v₀⟫_ℝ := by
  intro u ℓ v₀
  have hu : shearResidualOp u = ℓ := by
    ext i
    fin_cases i
    · simp [u, ℓ]
      norm_num
    · simp [u, ℓ]
  refine ⟨(eq_iff_inner_eq_of_isWellPosedResidualOp shearResidualOp 4 1 ℓ u).mp hu, ?_⟩
  rw [map_zero, inner_zero_left, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, shearResidualOp_apply, Fin.isValue, ℓ, v₀]
  norm_num

end ConcreteExample

end Papers.arxiv_2605_00308
