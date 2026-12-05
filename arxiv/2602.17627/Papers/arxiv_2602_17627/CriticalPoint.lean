module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph D. Lakey, "Towards direct
   $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial
   sums", arXiv:2602.17627, https://arxiv.org/abs/2602.17627. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Critical-Point Calculus and First-Octant Sphere Optimization for the Two-Branch Objective

This module formalizes in Lean with standard axioms the generic two-branch objective function
`F(α, β, x, y) = α² A² + β² B² + γ² C² + 2 γ C (α x + β y)` with `γ = √(1 - α² - β²)`, its
decomposition into diagonal quadratic and cross-bilinear components, its partial and Fréchet
derivatives on the open unit disk `{ (α, β) | α² + β² < 1 }`, the critical-point identities, and
existence and strict interiority of global unit-sphere maximizers in the positive octant.

## Main declarations

* `Papers.arxiv_2602_17627.twoBranchSphereForm`: the three-variable quadratic form
  `α² A² + β² B² + γ² C² + 2 γ C (α x + β y)` prior to eliminating `γ`.
* `Papers.arxiv_2602_17627.twoBranchGamma`: the positive vertical coordinate
  `γ(α, β) = √(1 - α² - β²)` on the upper unit hemisphere.
* `Papers.arxiv_2602_17627.twoBranchObjective`, `Papers.arxiv_2602_17627.twoBranchF2`,
  `Papers.arxiv_2602_17627.twoBranchF1`: the reduced objective `F(α, β, x, y)` and its
  quadratic and bilinear parts.
* `Papers.arxiv_2602_17627.hasDerivAt_twoBranchObjective_left`,
  `Papers.arxiv_2602_17627.hasDerivAt_twoBranchObjective_right`,
  `Papers.arxiv_2602_17627.differentiableAt_twoBranchObjective`,
  `Papers.arxiv_2602_17627.fderiv_twoBranchObjective_eq_zero_iff`: partial derivatives and joint
  Fréchet differentiability of `F` on `{ (α, β) | α² + β² < 1 }`.
* `Papers.arxiv_2602_17627.critical_alpha_eq`, `Papers.arxiv_2602_17627.critical_beta_eq`,
  `Papers.arxiv_2602_17627.critical_c_beta_y_eq`, `Papers.arxiv_2602_17627.critical_b_sq_eq`,
  `Papers.arxiv_2602_17627.twoBranchObjective_eq_at_criticalPoint`: the critical-point
  identities `F(α, β) = A² + C x (γ / α) = B² + C y (γ / β)`.
* `Papers.arxiv_2602_17627.positiveOctantSphere`,
  `Papers.arxiv_2602_17627.interior_critical_of_isMaxOn_positiveOctantSphere`,
  `Papers.arxiv_2602_17627.exists_positive_maximizer_twoBranchSphereForm`: compactness of the
  closed first-octant unit sphere, boundary repulsion for positive parameters, and existence of a
  global unit-sphere maximizer strictly inside the positive octant satisfying the critical-point
  equations.

## Source correspondence

* Generic two-branch objective: `\label{eq:falphabeta}` (`twoBranchObjective`,
  `twoBranchSphereForm`).
* Decomposition into quadratic and bilinear components: `\label{eq:F_2}` (`twoBranchF2`) and
  `\label{eq:F_1}` (`twoBranchF1`, `twoBranchObjective_eq_add`).
* Critical-point value identity: `\label{prop:Fcritical}` and `\label{eq:Fcritical}`
  (`twoBranchObjective_eq_at_criticalPoint`, `twoBranchObjective_eq_at_criticalPoint_of_ne_zero`).
* Critical-point derivation and intermediate identities: `\label{appendix:proof_Fcritical}`,
  `\label{eq:dfdalpha=0}` (`critical_alpha_eq`), `\label{eq:dfdbeta=0}` (`critical_beta_eq`),
  `\label{eq:cbetay}` (`critical_c_beta_y_eq`), and `\label{eq:bsquared}` (`critical_b_sq_eq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17627

/-! ### Generic two-branch objective and three-variable homogeneous sphere form -/

/-- Three-variable quadratic form `α² A² + β² B² + γ² C² + 2 γ C (α x + β y)` representing the
two-branch norm-squared model prior to substituting `γ = √(1 - α² - β²)`. -/
def twoBranchSphereForm (A B C x y α β γ : ℝ) : ℝ :=
  α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 + γ ^ 2 * C ^ 2 + 2 * γ * C * (α * x + β * y)

/-- Explicit formula for `twoBranchSphereForm`. -/
theorem twoBranchSphereForm_def (A B C x y α β γ : ℝ) :
    twoBranchSphereForm A B C x y α β γ =
      α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 + γ ^ 2 * C ^ 2 + 2 * γ * C * (α * x + β * y) := by rfl

/-- Symmetry of `twoBranchSphereForm` under swapping `(A, x, α)` and `(B, y, β)`. -/
theorem twoBranchSphereForm_swap (A B C x y α β γ : ℝ) :
    twoBranchSphereForm B A C y x β α γ = twoBranchSphereForm A B C x y α β γ := by
  rw [twoBranchSphereForm_def, twoBranchSphereForm_def]; ring

/-- Replacing `(α, β, γ)` by `(|α|, |β|, |γ|)` does not decrease `twoBranchSphereForm` when
`C, x, y` are nonnegative. -/
theorem twoBranchSphereForm_le_abs {A B C x y : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (α β γ : ℝ) :
    twoBranchSphereForm A B C x y α β γ ≤ twoBranchSphereForm A B C x y |α| |β| |γ| := by
  rw [twoBranchSphereForm_def, twoBranchSphereForm_def, sq_abs, sq_abs, sq_abs]
  have h1 : γ * (α * x + β * y) ≤ |γ| * |α * x + β * y| := abs_mul γ _ ▸ le_abs_self _
  have h2 : |α * x + β * y| ≤ |α| * x + |β| * y :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy])
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg γ))
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * C by positivity)
  linarith

/-- Positive upper-hemisphere coordinate `γ(α, β) = √(1 - α² - β²)`. -/
noncomputable def twoBranchGamma (α β : ℝ) : ℝ := Real.sqrt (1 - α ^ 2 - β ^ 2)

/-- Explicit formula for `twoBranchGamma`. -/
theorem twoBranchGamma_def (α β : ℝ) :
    twoBranchGamma α β = Real.sqrt (1 - α ^ 2 - β ^ 2) := by rfl

/-- `twoBranchGamma α β` is always nonnegative. -/
theorem twoBranchGamma_nonneg (α β : ℝ) : 0 ≤ twoBranchGamma α β := Real.sqrt_nonneg _

/-- Symmetry of `twoBranchGamma` in its two arguments. -/
theorem twoBranchGamma_swap (α β : ℝ) : twoBranchGamma β α = twoBranchGamma α β := by
  rw [twoBranchGamma_def, twoBranchGamma_def]; congr 1; ring

/-- On the closed unit disk `α² + β² ≤ 1`, `(twoBranchGamma α β)² = 1 - α² - β²`. -/
theorem sq_twoBranchGamma {α β : ℝ} (h : α ^ 2 + β ^ 2 ≤ 1) :
    (twoBranchGamma α β) ^ 2 = 1 - α ^ 2 - β ^ 2 :=
  Real.sq_sqrt (by linarith)

/-- On the open unit disk `α² + β² < 1`, `twoBranchGamma α β` is strictly positive. -/
theorem twoBranchGamma_pos {α β : ℝ} (h : α ^ 2 + β ^ 2 < 1) : 0 < twoBranchGamma α β :=
  Real.sqrt_pos.mpr (by linarith)

/-- On the closed unit disk `α² + β² ≤ 1`, the sphere constraint `α² + β² + γ² = 1` holds. -/
theorem add_sq_twoBranchGamma {α β : ℝ} (h : α ^ 2 + β ^ 2 ≤ 1) :
    α ^ 2 + β ^ 2 + (twoBranchGamma α β) ^ 2 = 1 := by
  rw [sq_twoBranchGamma h]; ring

/-- Any nonnegative `γ` satisfying `α² + β² + γ² = 1` agrees with `twoBranchGamma α β`. -/
theorem eq_twoBranchGamma_of_nonneg_of_add_sq_eq_one {α β γ : ℝ} (hγ : 0 ≤ γ)
    (hs : α ^ 2 + β ^ 2 + γ ^ 2 = 1) : γ = twoBranchGamma α β := by
  have hsq : γ ^ 2 = 1 - α ^ 2 - β ^ 2 := by linarith
  rw [twoBranchGamma_def, ← hsq, Real.sqrt_sq hγ]

/-- Positive coordinates inside the open unit disk lie in `Set.Ioo 0 1`. -/
theorem mem_Ioo_of_pos_of_add_sq_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : α ^ 2 + β ^ 2 < 1) : α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 := by
  refine ⟨⟨hα, ?_⟩, ⟨hβ, ?_⟩⟩ <;> nlinarith

/-- Reduced two-branch objective `F(α, β, x, y) = α² A² + β² B² + γ² C² + 2 γ C (α x + β y)`
with `γ = twoBranchGamma α β`. -/
noncomputable def twoBranchObjective (A B C x y α β : ℝ) : ℝ :=
  α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 + (twoBranchGamma α β) ^ 2 * C ^ 2 +
    2 * twoBranchGamma α β * C * (α * x + β * y)

/-- Explicit formula for `twoBranchObjective`. -/
theorem twoBranchObjective_def (A B C x y α β : ℝ) :
    twoBranchObjective A B C x y α β =
      α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 + (twoBranchGamma α β) ^ 2 * C ^ 2 +
        2 * twoBranchGamma α β * C * (α * x + β * y) := by rfl

/-- Symmetry of `twoBranchObjective` under swapping `(A, x, α)` and `(B, y, β)`. -/
theorem twoBranchObjective_swap (A B C x y α β : ℝ) :
    twoBranchObjective B A C y x β α = twoBranchObjective A B C x y α β := by
  rw [twoBranchObjective_def, twoBranchObjective_def, twoBranchGamma_swap]; ring

/-- Diagonal quadratic component `F₂(α, β) = α² A² + β² B² + γ² C²` of `twoBranchObjective`. -/
noncomputable def twoBranchF2 (A B C α β : ℝ) : ℝ :=
  α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 + (twoBranchGamma α β) ^ 2 * C ^ 2

/-- Explicit formula for `twoBranchF2`. -/
theorem twoBranchF2_def (A B C α β : ℝ) :
    twoBranchF2 A B C α β =
      α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 + (twoBranchGamma α β) ^ 2 * C ^ 2 := by rfl

/-- Bilinear cross component `F₁(α, β, x, y) = γ C (α x + β y)` of `twoBranchObjective`. -/
noncomputable def twoBranchF1 (C x y α β : ℝ) : ℝ :=
  twoBranchGamma α β * C * (α * x + β * y)

/-- Explicit formula for `twoBranchF1`. -/
theorem twoBranchF1_def (C x y α β : ℝ) :
    twoBranchF1 C x y α β = twoBranchGamma α β * C * (α * x + β * y) := by rfl

/-- Decomposition of `twoBranchObjective` into `twoBranchF2` and `2 * twoBranchF1`. -/
theorem twoBranchObjective_eq_add (A B C x y α β : ℝ) :
    twoBranchObjective A B C x y α β =
      twoBranchF2 A B C α β + 2 * twoBranchF1 C x y α β := by
  rw [twoBranchObjective_def, twoBranchF2_def, twoBranchF1_def]; ring

/-- `twoBranchObjective` agrees with `twoBranchSphereForm` evaluated at `γ = twoBranchGamma α β`. -/
theorem twoBranchObjective_eq_sphereForm (A B C x y α β : ℝ) :
    twoBranchObjective A B C x y α β =
      twoBranchSphereForm A B C x y α β (twoBranchGamma α β) := by rfl

/-! ### Partial and Fréchet derivatives on the open unit disk -/

/-- Partial derivative of `twoBranchGamma` with respect to its first variable on the open disk
`α² + β² < 1`. -/
theorem hasDerivAt_twoBranchGamma_left {α β : ℝ} (h : α ^ 2 + β ^ 2 < 1) :
    HasDerivAt (fun α' ↦ twoBranchGamma α' β) (-α / twoBranchGamma α β) α := by
  have hpos : 1 - α ^ 2 - β ^ 2 ≠ 0 := by linarith
  have hpow : HasDerivAt (fun α' : ℝ ↦ α' ^ 2) ((2 : ℕ) * α ^ (2 - 1) * 1) α :=
    HasDerivAt.pow (hasDerivAt_id' α) 2
  have hsub1 : HasDerivAt (fun α' : ℝ ↦ 1 - α' ^ 2) (0 - (2 : ℕ) * α ^ (2 - 1) * 1) α :=
    HasDerivAt.sub (hasDerivAt_const α (1 : ℝ)) hpow
  have hsub2 : HasDerivAt (fun α' : ℝ ↦ 1 - α' ^ 2 - β ^ 2)
      (0 - (2 : ℕ) * α ^ (2 - 1) * 1 - 0) α :=
    HasDerivAt.sub hsub1 (hasDerivAt_const α (β ^ 2))
  have hsqrt : HasDerivAt (fun α' : ℝ ↦ twoBranchGamma α' β)
      ((0 - (2 : ℕ) * α ^ (2 - 1) * 1 - 0) / (2 * Real.sqrt (1 - α ^ 2 - β ^ 2))) α :=
    HasDerivAt.sqrt hsub2 hpos
  refine hsqrt.congr_deriv ?_
  rw [← twoBranchGamma_def]
  have hγ : twoBranchGamma α β ≠ 0 := (twoBranchGamma_pos h).ne'
  field_simp
  norm_num

/-- Partial derivative of `twoBranchGamma` with respect to its second variable on the open disk
`α² + β² < 1`. -/
theorem hasDerivAt_twoBranchGamma_right {α β : ℝ} (h : α ^ 2 + β ^ 2 < 1) :
    HasDerivAt (fun β' ↦ twoBranchGamma α β') (-β / twoBranchGamma α β) β := by
  have hswap : β ^ 2 + α ^ 2 < 1 := by linarith
  simpa only [twoBranchGamma_swap] using hasDerivAt_twoBranchGamma_left hswap

/-- Partial derivative of `twoBranchObjective` with respect to `α` on `α² + β² < 1`. -/
theorem hasDerivAt_twoBranchObjective_left (A B C x y : ℝ) {α β : ℝ}
    (h : α ^ 2 + β ^ 2 < 1) :
    HasDerivAt (fun α' ↦ twoBranchObjective A B C x y α' β)
      (2 * α * (A ^ 2 - C ^ 2) + 2 * twoBranchGamma α β * C * x -
        2 * C * (α / twoBranchGamma α β) * (α * x + β * y)) α := by
  have hγ_ne : twoBranchGamma α β ≠ 0 := (twoBranchGamma_pos h).ne'
  have hγ := hasDerivAt_twoBranchGamma_left h
  have ht1 : HasDerivAt (fun α' : ℝ ↦ α' ^ 2 * A ^ 2) (((2 : ℕ) * α ^ (2 - 1) * 1) * A ^ 2) α :=
    HasDerivAt.mul_const (HasDerivAt.pow (hasDerivAt_id' α) 2) (A ^ 2)
  have ht2 : HasDerivAt (fun _ : ℝ ↦ β ^ 2 * B ^ 2) 0 α :=
    hasDerivAt_const α (β ^ 2 * B ^ 2)
  have ht3 : HasDerivAt (fun α' : ℝ ↦ (twoBranchGamma α' β) ^ 2 * C ^ 2)
      (((2 : ℕ) * (twoBranchGamma α β) ^ (2 - 1) * (-α / twoBranchGamma α β)) * C ^ 2) α :=
    HasDerivAt.mul_const (HasDerivAt.pow hγ 2) (C ^ 2)
  have hlin : HasDerivAt (fun α' : ℝ ↦ α' * x + β * y) (1 * x + 0) α :=
    HasDerivAt.add (HasDerivAt.mul_const (hasDerivAt_id' α) x) (hasDerivAt_const α (β * y))
  have h2γC : HasDerivAt (fun α' : ℝ ↦ 2 * twoBranchGamma α' β * C)
      ((2 * (-α / twoBranchGamma α β)) * C) α :=
    HasDerivAt.mul_const (HasDerivAt.const_mul 2 hγ) C
  have ht4 : HasDerivAt (fun α' : ℝ ↦ 2 * twoBranchGamma α' β * C * (α' * x + β * y))
      (((2 * (-α / twoBranchGamma α β)) * C) * (α * x + β * y) +
        (2 * twoBranchGamma α β * C) * (1 * x + 0)) α :=
    HasDerivAt.mul h2γC hlin
  have hsum : HasDerivAt (fun α' : ℝ ↦ twoBranchObjective A B C x y α' β)
      ((((2 : ℕ) * α ^ (2 - 1) * 1) * A ^ 2 + 0 +
        ((2 : ℕ) * (twoBranchGamma α β) ^ (2 - 1) * (-α / twoBranchGamma α β)) * C ^ 2) +
        (((2 * (-α / twoBranchGamma α β)) * C) * (α * x + β * y) +
          (2 * twoBranchGamma α β * C) * (1 * x + 0))) α :=
    HasDerivAt.add (HasDerivAt.add (HasDerivAt.add ht1 ht2) ht3) ht4
  refine hsum.congr_deriv ?_
  field_simp
  norm_num
  ring

/-- Value of `deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α` on `α² + β² < 1`. -/
theorem deriv_twoBranchObjective_left (A B C x y : ℝ) {α β : ℝ} (h : α ^ 2 + β ^ 2 < 1) :
    deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α =
      2 * α * (A ^ 2 - C ^ 2) + 2 * twoBranchGamma α β * C * x -
        2 * C * (α / twoBranchGamma α β) * (α * x + β * y) :=
  (hasDerivAt_twoBranchObjective_left A B C x y h).deriv

/-- Partial derivative of `twoBranchObjective` with respect to `β` on `α² + β² < 1`. -/
theorem hasDerivAt_twoBranchObjective_right (A B C x y : ℝ) {α β : ℝ}
    (h : α ^ 2 + β ^ 2 < 1) :
    HasDerivAt (fun β' ↦ twoBranchObjective A B C x y α β')
      (2 * β * (B ^ 2 - C ^ 2) + 2 * twoBranchGamma α β * C * y -
        2 * C * (β / twoBranchGamma α β) * (α * x + β * y)) β := by
  have hswap : β ^ 2 + α ^ 2 < 1 := by linarith
  have heq : (fun β' ↦ twoBranchObjective A B C x y α β') =
      (fun β' ↦ twoBranchObjective B A C y x β' α) :=
    funext fun β' ↦ (twoBranchObjective_swap A B C x y α β').symm
  rw [heq]
  refine (hasDerivAt_twoBranchObjective_left B A C y x hswap).congr_deriv ?_
  rw [twoBranchGamma_swap]; ring

/-- Value of `deriv (fun β' ↦ twoBranchObjective A B C x y α β') β` on `α² + β² < 1`. -/
theorem deriv_twoBranchObjective_right (A B C x y : ℝ) {α β : ℝ} (h : α ^ 2 + β ^ 2 < 1) :
    deriv (fun β' ↦ twoBranchObjective A B C x y α β') β =
      2 * β * (B ^ 2 - C ^ 2) + 2 * twoBranchGamma α β * C * y -
        2 * C * (β / twoBranchGamma α β) * (α * x + β * y) :=
  (hasDerivAt_twoBranchObjective_right A B C x y h).deriv

/-- Joint Fréchet differentiability of `twoBranchGamma` on the open unit disk `α² + β² < 1`. -/
theorem differentiableAt_twoBranchGamma {α β : ℝ} (h : α ^ 2 + β ^ 2 < 1) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ twoBranchGamma p.1 p.2) (α, β) := by
  have hpos : (1 : ℝ) - α ^ 2 - β ^ 2 ≠ 0 := by linarith
  have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (α, β) := differentiableAt_fst
  have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (α, β) := differentiableAt_snd
  have hinner : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (1 : ℝ) - p.1 ^ 2 - p.2 ^ 2) (α, β) :=
    DifferentiableAt.sub (DifferentiableAt.sub (differentiableAt_const (1 : ℝ)) (hfst.pow 2))
      (hsnd.pow 2)
  exact DifferentiableAt.sqrt hinner hpos

/-- Joint Fréchet differentiability of `twoBranchObjective` on the open unit disk `α² + β² < 1`. -/
theorem differentiableAt_twoBranchObjective (A B C x y : ℝ) {α β : ℝ}
    (h : α ^ 2 + β ^ 2 < 1) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ twoBranchObjective A B C x y p.1 p.2) (α, β) := by
  have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (α, β) := differentiableAt_fst
  have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (α, β) := differentiableAt_snd
  have hγ := differentiableAt_twoBranchGamma h
  have ht1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 ^ 2 * A ^ 2) (α, β) :=
    DifferentiableAt.mul_const (hfst.pow 2) (A ^ 2)
  have ht2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 ^ 2 * B ^ 2) (α, β) :=
    DifferentiableAt.mul_const (hsnd.pow 2) (B ^ 2)
  have ht3 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (twoBranchGamma p.1 p.2) ^ 2 * C ^ 2) (α, β) :=
    DifferentiableAt.mul_const (hγ.pow 2) (C ^ 2)
  have hlin : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 * x + p.2 * y) (α, β) :=
    DifferentiableAt.add (DifferentiableAt.mul_const hfst x) (DifferentiableAt.mul_const hsnd y)
  have ht4 : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ 2 * twoBranchGamma p.1 p.2 * C * (p.1 * x + p.2 * y)) (α, β) :=
    DifferentiableAt.mul (DifferentiableAt.mul_const (DifferentiableAt.const_mul hγ 2) C) hlin
  exact DifferentiableAt.add (DifferentiableAt.add (DifferentiableAt.add ht1 ht2) ht3) ht4

/-- On the open unit disk `α² + β² < 1`, the Fréchet derivative of `twoBranchObjective` vanishes
if and only if both partial derivatives vanish. -/
theorem fderiv_twoBranchObjective_eq_zero_iff (A B C x y : ℝ) {α β : ℝ}
    (h : α ^ 2 + β ^ 2 < 1) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ twoBranchObjective A B C x y p.1 p.2) (α, β) = 0 ↔
      deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α = 0 ∧
        deriv (fun β' ↦ twoBranchObjective A B C x y α β') β = 0 := by
  set g : ℝ × ℝ → ℝ := fun p ↦ twoBranchObjective A B C x y p.1 p.2
  have hg : HasFDerivAt g (fderiv ℝ g (α, β)) (α, β) :=
    (differentiableAt_twoBranchObjective A B C x y h).hasFDerivAt
  have hinj1 : HasDerivAt (fun α' : ℝ ↦ (α', β)) (1, 0) α :=
    HasDerivAt.prodMk (hasDerivAt_id' α) (hasDerivAt_const α β)
  have hinj2 : HasDerivAt (fun β' : ℝ ↦ (α, β')) (0, 1) β :=
    HasDerivAt.prodMk (hasDerivAt_const β α) (hasDerivAt_id' β)
  have hd1 : deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α = fderiv ℝ g (α, β) (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt_of_eq α hg hinj1 rfl).deriv
  have hd2 : deriv (fun β' ↦ twoBranchObjective A B C x y α β') β = fderiv ℝ g (α, β) (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt_of_eq β hg hinj2 rfl).deriv
  rw [hd1, hd2]
  refine ⟨fun h0 ↦ by simp [h0], ?_⟩
  rintro ⟨h10, h01⟩
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rcases p with ⟨u, v⟩
  have huv : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [huv, map_add, map_smul, map_smul, h10, h01]; simp

/-! ### Critical-point equations and critical value of `twoBranchObjective` -/

/-- Vanishing of the `α`-partial derivative of `twoBranchObjective` at `α ≠ 0` inside the open
unit disk yields `A² + (γ / α) C x = C² + (C / γ) (α x + β y)`. -/
theorem critical_alpha_eq {A B C x y α β : ℝ} (hα : α ≠ 0) (h : α ^ 2 + β ^ 2 < 1)
    (hdα : deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α = 0) :
    A ^ 2 + (twoBranchGamma α β / α) * C * x =
      C ^ 2 + (C / twoBranchGamma α β) * (α * x + β * y) := by
  rw [deriv_twoBranchObjective_left A B C x y h] at hdα
  have hγ : twoBranchGamma α β ≠ 0 := (twoBranchGamma_pos h).ne'
  have hmul : 2 * α * ((A ^ 2 + (twoBranchGamma α β / α) * C * x) -
      (C ^ 2 + (C / twoBranchGamma α β) * (α * x + β * y))) = 0 := by
    have hcalc : 2 * α * ((A ^ 2 + (twoBranchGamma α β / α) * C * x) -
        (C ^ 2 + (C / twoBranchGamma α β) * (α * x + β * y))) =
        2 * α * (A ^ 2 - C ^ 2) + 2 * twoBranchGamma α β * C * x -
          2 * C * (α / twoBranchGamma α β) * (α * x + β * y) := by
      field_simp; ring
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hα))

/-- Vanishing of the `β`-partial derivative of `twoBranchObjective` at `β ≠ 0` inside the open
unit disk yields `B² + (γ / β) C y = C² + (C / γ) (α x + β y)`. -/
theorem critical_beta_eq {A B C x y α β : ℝ} (hβ : β ≠ 0) (h : α ^ 2 + β ^ 2 < 1)
    (hdβ : deriv (fun β' ↦ twoBranchObjective A B C x y α β') β = 0) :
    B ^ 2 + (twoBranchGamma α β / β) * C * y =
      C ^ 2 + (C / twoBranchGamma α β) * (α * x + β * y) := by
  have hswap : β ^ 2 + α ^ 2 < 1 := by linarith
  have hdβ' : deriv (fun β' ↦ twoBranchObjective B A C y x β' α) β = 0 := by
    rwa [show (fun β' ↦ twoBranchObjective B A C y x β' α) =
      (fun β' ↦ twoBranchObjective A B C x y α β') from
      funext fun β' ↦ twoBranchObjective_swap A B C x y α β']
  simpa only [twoBranchGamma_swap, add_comm (β * y) (α * x)] using critical_alpha_eq hβ hswap hdβ'

/-- Rearranged `α`-critical-point equation isolating `(C / γ) (β y)`. -/
theorem critical_c_beta_y_eq {A B C x y α β : ℝ} (hα : α ≠ 0) (h : α ^ 2 + β ^ 2 < 1)
    (hdα : deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α = 0) :
    (C / twoBranchGamma α β) * (β * y) =
      A ^ 2 - C ^ 2 + C * x * (twoBranchGamma α β / α - α / twoBranchGamma α β) := by
  have hcrit := critical_alpha_eq hα h hdα
  have hγ : twoBranchGamma α β ≠ 0 := (twoBranchGamma_pos h).ne'
  have hident :
      (C / twoBranchGamma α β) * (β * y) -
        (A ^ 2 - C ^ 2 + C * x * (twoBranchGamma α β / α - α / twoBranchGamma α β)) =
      -((A ^ 2 + (twoBranchGamma α β / α) * C * x) -
        (C ^ 2 + (C / twoBranchGamma α β) * (α * x + β * y))) := by
    field_simp; ring
  linarith

/-- Rearranged `β`-critical-point equation isolating `B²`. -/
theorem critical_b_sq_eq {A B C x y α β : ℝ} (hβ : β ≠ 0) (h : α ^ 2 + β ^ 2 < 1)
    (hdβ : deriv (fun β' ↦ twoBranchObjective A B C x y α β') β = 0) :
    B ^ 2 = C ^ 2 + C * ((α / twoBranchGamma α β) * x +
      (β / twoBranchGamma α β - twoBranchGamma α β / β) * y) := by
  have hcrit := critical_beta_eq hβ h hdβ
  have hγ : twoBranchGamma α β ≠ 0 := (twoBranchGamma_pos h).ne'
  have hident :
      B ^ 2 - (C ^ 2 + C * ((α / twoBranchGamma α β) * x +
        (β / twoBranchGamma α β - twoBranchGamma α β / β) * y)) =
      (B ^ 2 + (twoBranchGamma α β / β) * C * y) -
        (C ^ 2 + (C / twoBranchGamma α β) * (α * x + β * y)) := by
    field_simp; ring
  linarith

/-- At any critical point `(α, β)` of `twoBranchObjective` inside the open unit disk `α² + β² < 1`
with `α ≠ 0` and `β ≠ 0`, the objective equals `A² + C x (γ / α) = B² + C y (γ / β)` without
requiring sign assumptions on `A, B, C, x, y, α, β`. -/
theorem twoBranchObjective_eq_at_criticalPoint_of_ne_zero {A B C x y α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (h : α ^ 2 + β ^ 2 < 1)
    (hdα : deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α = 0)
    (hdβ : deriv (fun β' ↦ twoBranchObjective A B C x y α β') β = 0) :
    twoBranchObjective A B C x y α β = A ^ 2 + C * x * (twoBranchGamma α β / α) ∧
      A ^ 2 + C * x * (twoBranchGamma α β / α) = B ^ 2 + C * y * (twoBranchGamma α β / β) := by
  have hγ : twoBranchGamma α β ≠ 0 := (twoBranchGamma_pos h).ne'
  have hsq : α ^ 2 + β ^ 2 + (twoBranchGamma α β) ^ 2 = 1 := add_sq_twoBranchGamma h.le
  have hcα := critical_alpha_eq hα h hdα
  have hcβ := critical_beta_eq hβ h hdβ
  refine ⟨?_, by linear_combination hcα - hcβ⟩
  rw [twoBranchObjective_def, critical_b_sq_eq hβ h hdβ]
  set γ := twoBranchGamma α β
  have hstep :
      α ^ 2 * A ^ 2 + β ^ 2 * (C ^ 2 + C * (α / γ * x + (β / γ - γ / β) * y)) +
          γ ^ 2 * C ^ 2 + 2 * γ * C * (α * x + β * y) =
        (α ^ 2 + β ^ 2 + γ ^ 2) * A ^ 2 +
          (β ^ 2 + γ ^ 2) * ((C / γ) * (β * y) - (A ^ 2 - C ^ 2 + C * x * (γ / α - α / γ))) +
          (α ^ 2 + β ^ 2 + γ ^ 2) * (C * x * (γ / α)) := by
    field_simp; ring
  rw [hstep, critical_c_beta_y_eq hα h hdα, sub_self, mul_zero, add_zero, hsq, one_mul, one_mul]

/-- For positive parameters `A, B, C, x, y` and positive coordinates `(α, β)` inside the open unit
disk `α² + β² < 1`, at any critical point of `twoBranchObjective` the coordinates lie in
`Set.Ioo 0 1`, the critical value is strictly positive, and
`twoBranchObjective A B C x y α β = A² + C x (γ / α) = B² + C y (γ / β)`. -/
theorem twoBranchObjective_eq_at_criticalPoint {A B C x y α β : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hx : 0 < x) (hy : 0 < y)
    (hα : 0 < α) (hβ : 0 < β) (h : α ^ 2 + β ^ 2 < 1)
    (hdα : deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α = 0)
    (hdβ : deriv (fun β' ↦ twoBranchObjective A B C x y α β') β = 0) :
    twoBranchObjective A B C x y α β = A ^ 2 + C * x * (twoBranchGamma α β / α) ∧
      A ^ 2 + C * x * (twoBranchGamma α β / α) = B ^ 2 + C * y * (twoBranchGamma α β / β) ∧
      α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ 0 < twoBranchGamma α β ∧
      0 < twoBranchObjective A B C x y α β := by
  have hIoo := mem_Ioo_of_pos_of_add_sq_lt_one hα hβ h
  have hγ := twoBranchGamma_pos h
  have hcrit := twoBranchObjective_eq_at_criticalPoint_of_ne_zero hα.ne' hβ.ne' h hdα hdβ
  have hposA : 0 < A ^ 2 + C * x * (twoBranchGamma α β / α) := by positivity
  have hposB : 0 < B ^ 2 + C * y * (twoBranchGamma α β / β) := by positivity
  exact ⟨hcrit.1, hcrit.2, hIoo.1, hIoo.2, hγ, by linarith [hcrit.1, hcrit.2]⟩

/-! ### Closed first-octant unit sphere, boundary repulsion, and global interior maximizers -/

/-- Closed positive-octant unit sphere
`{ (α, β, γ) ∈ ℝ³ | 0 ≤ α, 0 ≤ β, 0 ≤ γ, α² + β² + γ² = 1 }`. -/
def positiveOctantSphere : Set (ℝ × ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 }

/-- Explicit set definition of `positiveOctantSphere`. -/
theorem positiveOctantSphere_def :
    positiveOctantSphere =
      { p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 } := by rfl

/-- Membership characterization for `positiveOctantSphere`. -/
@[simp, grind =]
theorem mem_positiveOctantSphere_iff {p : ℝ × ℝ × ℝ} :
    p ∈ positiveOctantSphere ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := Iff.rfl

/-- Symmetry of `positiveOctantSphere` under swapping the first two coordinates. -/
theorem swap_mem_positiveOctantSphere {α β γ : ℝ} (hp : (α, β, γ) ∈ positiveOctantSphere) :
    (β, α, γ) ∈ positiveOctantSphere :=
  ⟨hp.2.1, hp.1, hp.2.2.1, by linarith [hp.2.2.2]⟩

/-- `positiveOctantSphere` is nonempty. -/
theorem positiveOctantSphere_nonempty : positiveOctantSphere.Nonempty := ⟨(1, 0, 0), by simp⟩

/-- `positiveOctantSphere` is compact in `ℝ × ℝ × ℝ`. -/
theorem isCompact_positiveOctantSphere : IsCompact positiveOctantSphere := by
  have hbox : IsCompact
      ((Set.Icc (0 : ℝ) 1) ×ˢ ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hclosed : IsClosed positiveOctantSphere :=
    (isClosed_le continuous_const continuous_fst).inter <|
      (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter <|
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter <|
          isClosed_eq (((continuous_fst.pow 2).add
            ((continuous_fst.comp continuous_snd).pow 2)).add
            ((continuous_snd.comp continuous_snd).pow 2)) continuous_const
  refine hbox.of_isClosed_subset hclosed ?_
  rintro ⟨α, β, γ⟩ ⟨hα, hβ, hγ, hs⟩
  refine ⟨⟨hα, ?_⟩, ⟨hβ, ?_⟩, ⟨hγ, ?_⟩⟩ <;> nlinarith

/-- Any maximizer of `twoBranchSphereForm` on `positiveOctantSphere` also maximizes
`twoBranchSphereForm` over the entire unit sphere `α'² + β'² + γ'² = 1` when `C, x, y ≥ 0`. -/
theorem le_of_isMaxOn_positiveOctantSphere {A B C x y α β γ : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmax : IsMaxOn (fun p : ℝ × ℝ × ℝ ↦ twoBranchSphereForm A B C x y p.1 p.2.1 p.2.2)
      positiveOctantSphere (α, β, γ))
    {α' β' γ' : ℝ} (hs : α' ^ 2 + β' ^ 2 + γ' ^ 2 = 1) :
    twoBranchSphereForm A B C x y α' β' γ' ≤ twoBranchSphereForm A B C x y α β γ := by
  have habs_mem : (|α'|, |β'|, |γ'|) ∈ positiveOctantSphere := by
    rw [mem_positiveOctantSphere_iff]
    exact ⟨abs_nonneg α', abs_nonneg β', abs_nonneg γ', by simpa only [sq_abs] using hs⟩
  have hle : twoBranchSphereForm A B C x y |α'| |β'| |γ'| ≤
      twoBranchSphereForm A B C x y α β γ := hmax habs_mem
  exact (twoBranchSphereForm_le_abs hC hx hy α' β' γ').trans hle

private noncomputable def rcos (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)

private noncomputable def rsin (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

private theorem rcos_sq_add_rsin_sq (t : ℝ) : (rcos t) ^ 2 + (rsin t) ^ 2 = 1 := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  rw [rcos, rsin]; field_simp; ring

private theorem one_sub_rcos (t : ℝ) : 1 - rcos t = t * rsin t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  rw [rcos, rsin]; field_simp; ring

private theorem rcos_rsin_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    0 < rcos t ∧ 1 ≤ 2 * rcos t ∧ 0 < rsin t ∧ rsin t ≤ 2 * t := by
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  refine ⟨div_pos (by nlinarith) hden_pos, ?_, div_pos (by positivity) hden_pos, ?_⟩
  · rw [rcos, mul_div_assoc', le_div_iff₀ hden_pos]; nlinarith
  · rw [rsin, div_le_iff₀ hden_pos]; nlinarith

private theorem gamma_pos_of_isMaxOn_positiveOctantSphere {A B C x y α β γ : ℝ}
    (hC : 0 < C) (hx : 0 < x) (hy : 0 < y)
    (hp : (α, β, γ) ∈ positiveOctantSphere)
    (hmax : IsMaxOn (fun p : ℝ × ℝ × ℝ ↦ twoBranchSphereForm A B C x y p.1 p.2.1 p.2.2)
      positiveOctantSphere (α, β, γ)) : 0 < γ := by
  rw [mem_positiveOctantSphere_iff] at hp
  rcases hp with ⟨hα, hβ, hγ, hs⟩
  dsimp only at hα hβ hγ hs
  by_contra hnot
  have hγ0 : γ = 0 := le_antisymm (not_lt.mp hnot) hγ
  subst hγ0
  have hs' : α ^ 2 + β ^ 2 = 1 := by linarith
  have hlin_pos : 0 < α * x + β * y := by
    by_contra hle
    have hα0 : α = 0 := by nlinarith
    have hβ0 : β = 0 := by nlinarith
    nlinarith
  set K : ℝ := α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 + 1
  have hK : 1 ≤ K := by
    have : 0 ≤ α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 := by positivity
    linarith
  set t : ℝ := min (1 / 2) (C * (α * x + β * y) / (4 * K))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_bound : t ≤ C * (α * x + β * y) / (4 * K) := min_le_right _ _
  obtain ⟨hrcos_pos, h2rcos, hrsin_pos, hrsin_le⟩ := rcos_rsin_bounds ht0 ht_half
  have hcirc := rcos_sq_add_rsin_sq t
  have hpt : (rcos t * α, rcos t * β, rsin t) ∈ positiveOctantSphere := by
    rw [mem_positiveOctantSphere_iff]
    refine ⟨by positivity, by positivity, hrsin_pos.le, ?_⟩
    dsimp only
    linear_combination (rcos t) ^ 2 * hs' + hcirc
  have hle_max : twoBranchSphereForm A B C x y (rcos t * α) (rcos t * β) (rsin t) ≤
      twoBranchSphereForm A B C x y α β 0 := hmax hpt
  have hdiff :
      twoBranchSphereForm A B C x y (rcos t * α) (rcos t * β) (rsin t) -
        twoBranchSphereForm A B C x y α β 0 =
      rsin t * (2 * rcos t * C * (α * x + β * y) -
        rsin t * (α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 - C ^ 2)) := by
    rw [twoBranchSphereForm_def, twoBranchSphereForm_def]
    linear_combination (α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2) * hcirc
  have hterm1 : C * (α * x + β * y) ≤ 2 * rcos t * C * (α * x + β * y) := by
    have : 0 ≤ C * (α * x + β * y) := by positivity
    nlinarith
  have hterm2 : rsin t * (α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 - C ^ 2) ≤ C * (α * x + β * y) / 2 := by
    have hsub_le : α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 - C ^ 2 ≤ K := by
      have : 0 ≤ C ^ 2 := sq_nonneg C
      linarith [show K = α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 + 1 from rfl]
    have hmul1 := mul_le_mul_of_nonneg_left hsub_le hrsin_pos.le
    have hmul2 := mul_le_mul_of_nonneg_right hrsin_le (show 0 ≤ K by linarith)
    have htK := (le_div_iff₀ (show (0 : ℝ) < 4 * K by linarith)).mp ht_bound
    linarith
  have hbr_pos : 0 < 2 * rcos t * C * (α * x + β * y) -
      rsin t * (α ^ 2 * A ^ 2 + β ^ 2 * B ^ 2 - C ^ 2) := by
    have : 0 < C * (α * x + β * y) := by positivity
    linarith
  have hgt : 0 < twoBranchSphereForm A B C x y (rcos t * α) (rcos t * β) (rsin t) -
      twoBranchSphereForm A B C x y α β 0 := by
    rw [hdiff]
    exact mul_pos hrsin_pos hbr_pos
  linarith

private theorem alpha_pos_of_isMaxOn_positiveOctantSphere {A B C x y α β γ : ℝ}
    (hC : 0 < C) (hx : 0 < x) (hy : 0 < y) (hγ : 0 < γ)
    (hp : (α, β, γ) ∈ positiveOctantSphere)
    (hmax : IsMaxOn (fun p : ℝ × ℝ × ℝ ↦ twoBranchSphereForm A B C x y p.1 p.2.1 p.2.2)
      positiveOctantSphere (α, β, γ)) : 0 < α := by
  rw [mem_positiveOctantSphere_iff] at hp
  rcases hp with ⟨hα, hβ, -, hs⟩
  dsimp only at hα hβ hs
  by_contra hnot
  have hα0 : α = 0 := le_antisymm (not_lt.mp hnot) hα
  subst hα0
  set M : ℝ := γ ^ 2 * C ^ 2 + γ * C * β * y + 1
  have hM : 1 ≤ M := by
    have : 0 ≤ γ ^ 2 * C ^ 2 + γ * C * β * y := by positivity
    linarith
  set t : ℝ := min (1 / 2) (γ ^ 2 * C * x / (4 * M))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_bound : t ≤ γ ^ 2 * C * x / (4 * M) := min_le_right _ _
  obtain ⟨hrcos_pos, h2rcos, hrsin_pos, hrsin_le⟩ := rcos_rsin_bounds ht0 ht_half
  have hcirc := rcos_sq_add_rsin_sq t
  have h1rcos := one_sub_rcos t
  have hqt : (rsin t * γ, β, rcos t * γ) ∈ positiveOctantSphere := by
    rw [mem_positiveOctantSphere_iff]
    refine ⟨by positivity, hβ, by positivity, ?_⟩
    dsimp only
    linear_combination γ ^ 2 * hcirc + hs
  have hle_max : twoBranchSphereForm A B C x y (rsin t * γ) β (rcos t * γ) ≤
      twoBranchSphereForm A B C x y 0 β γ := hmax hqt
  have hdiff :
      twoBranchSphereForm A B C x y (rsin t * γ) β (rcos t * γ) -
        twoBranchSphereForm A B C x y 0 β γ =
      rsin t * (rsin t * γ ^ 2 * A ^ 2 + 2 * rcos t * γ ^ 2 * C * x -
        rsin t * γ ^ 2 * C ^ 2 - 2 * t * γ * C * β * y) := by
    rw [twoBranchSphereForm_def, twoBranchSphereForm_def]
    linear_combination γ ^ 2 * C ^ 2 * hcirc - 2 * γ * C * β * y * h1rcos
  have hnonnegA : 0 ≤ rsin t * γ ^ 2 * A ^ 2 := by positivity
  have hpos_lead : γ ^ 2 * C * x ≤ 2 * rcos t * γ ^ 2 * C * x := by
    have : 0 ≤ γ ^ 2 * C * x := by positivity
    nlinarith
  have hloss : rsin t * γ ^ 2 * C ^ 2 + 2 * t * γ * C * β * y ≤ γ ^ 2 * C * x / 2 := by
    have h1 : rsin t * γ ^ 2 * C ^ 2 ≤ 2 * t * (γ ^ 2 * C ^ 2) := by
      have : 0 ≤ γ ^ 2 * C ^ 2 := by positivity
      nlinarith
    have h2 : 2 * t * (γ ^ 2 * C ^ 2) + 2 * t * γ * C * β * y ≤ 2 * t * M := by
      have : M = γ ^ 2 * C ^ 2 + γ * C * β * y + 1 := rfl
      nlinarith
    have htM := (le_div_iff₀ (show (0 : ℝ) < 4 * M by linarith)).mp ht_bound
    linarith
  have hbr_pos : 0 < rsin t * γ ^ 2 * A ^ 2 + 2 * rcos t * γ ^ 2 * C * x -
      rsin t * γ ^ 2 * C ^ 2 - 2 * t * γ * C * β * y := by
    have : 0 < γ ^ 2 * C * x := by positivity
    linarith
  have hgt : 0 < twoBranchSphereForm A B C x y (rsin t * γ) β (rcos t * γ) -
      twoBranchSphereForm A B C x y 0 β γ := by
    rw [hdiff]
    exact mul_pos hrsin_pos hbr_pos
  linarith

private theorem deriv_slice_eq_zero_of_isMaxOn {A B C x y α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hdisk : α ^ 2 + β ^ 2 < 1) (hγ_eq : γ = twoBranchGamma α β)
    (hmax : IsMaxOn (fun p : ℝ × ℝ × ℝ ↦ twoBranchSphereForm A B C x y p.1 p.2.1 p.2.2)
      positiveOctantSphere (α, β, γ)) :
    deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α = 0 := by
  set Uα : Set ℝ := { α' | 0 < α' ∧ α' ^ 2 + β ^ 2 < 1 }
  have hUα_open : IsOpen Uα :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt ((continuous_id.pow 2).add continuous_const) continuous_const)
  have hmax_slice : IsMaxOn (fun α' ↦ twoBranchObjective A B C x y α' β) Uα α := by
    intro α' hα'
    change twoBranchObjective A B C x y α' β ≤ twoBranchObjective A B C x y α β
    have hmem' : (α', β, twoBranchGamma α' β) ∈ positiveOctantSphere :=
      ⟨hα'.1.le, hβ.le, twoBranchGamma_nonneg α' β, add_sq_twoBranchGamma hα'.2.le⟩
    have hle : twoBranchSphereForm A B C x y α' β (twoBranchGamma α' β) ≤
        twoBranchSphereForm A B C x y α β γ := hmax hmem'
    rwa [twoBranchObjective_eq_sphereForm, twoBranchObjective_eq_sphereForm, ← hγ_eq]
  exact (hmax_slice.isLocalMax (hUα_open.mem_nhds ⟨hα, hdisk⟩)).deriv_eq_zero

/-- For positive parameters `C, x, y`, every maximizer `(α, β, γ)` of `twoBranchSphereForm` on
`positiveOctantSphere` lies strictly in the interior `0 < α, 0 < β, 0 < γ`, satisfies
`α, β ∈ Set.Ioo 0 1`, `α² + β² < 1`, `γ = twoBranchGamma α β`, has vanishing first-order partial
derivatives of `twoBranchObjective`, and satisfies the critical-value identities
`twoBranchSphereForm A B C x y α β γ = A² + C x (γ / α) = B² + C y (γ / β)`. -/
theorem interior_critical_of_isMaxOn_positiveOctantSphere {A B C x y α β γ : ℝ}
    (hC : 0 < C) (hx : 0 < x) (hy : 0 < y)
    (hp : (α, β, γ) ∈ positiveOctantSphere)
    (hmax : IsMaxOn (fun p : ℝ × ℝ × ℝ ↦ twoBranchSphereForm A B C x y p.1 p.2.1 p.2.2)
      positiveOctantSphere (α, β, γ)) :
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ α ^ 2 + β ^ 2 < 1 ∧
      γ = twoBranchGamma α β ∧
      deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α = 0 ∧
      deriv (fun β' ↦ twoBranchObjective A B C x y α β') β = 0 ∧
      twoBranchSphereForm A B C x y α β γ = A ^ 2 + C * x * (γ / α) ∧
      A ^ 2 + C * x * (γ / α) = B ^ 2 + C * y * (γ / β) := by
  have hγ : 0 < γ := gamma_pos_of_isMaxOn_positiveOctantSphere hC hx hy hp hmax
  have hα : 0 < α := alpha_pos_of_isMaxOn_positiveOctantSphere hC hx hy hγ hp hmax
  have hmax_swap : IsMaxOn (fun p : ℝ × ℝ × ℝ ↦ twoBranchSphereForm B A C y x p.1 p.2.1 p.2.2)
      positiveOctantSphere (β, α, γ) := by
    rintro ⟨q1, q2, q3⟩ hq
    change twoBranchSphereForm B A C y x q1 q2 q3 ≤ twoBranchSphereForm B A C y x β α γ
    have hle_q : twoBranchSphereForm A B C x y q2 q1 q3 ≤ twoBranchSphereForm A B C x y α β γ :=
      hmax (swap_mem_positiveOctantSphere hq)
    rwa [twoBranchSphereForm_swap A B C x y q2 q1 q3, twoBranchSphereForm_swap A B C x y α β γ]
  have hβ : 0 < β :=
    alpha_pos_of_isMaxOn_positiveOctantSphere hC hy hx hγ
      (swap_mem_positiveOctantSphere hp) hmax_swap
  have hdisk : α ^ 2 + β ^ 2 < 1 := by nlinarith [hp.2.2.2, sq_pos_of_pos hγ]
  have hIoo := mem_Ioo_of_pos_of_add_sq_lt_one hα hβ hdisk
  have hγ_eq : γ = twoBranchGamma α β :=
    eq_twoBranchGamma_of_nonneg_of_add_sq_eq_one hp.2.2.1 hp.2.2.2
  have hdα := deriv_slice_eq_zero_of_isMaxOn hα hβ hdisk hγ_eq hmax
  have hdβ' := deriv_slice_eq_zero_of_isMaxOn hβ hα (by linarith)
    (hγ_eq.trans (twoBranchGamma_swap α β).symm) hmax_swap
  have hdβ : deriv (fun β' ↦ twoBranchObjective A B C x y α β') β = 0 := by
    rwa [show (fun β' ↦ twoBranchObjective A B C x y α β') =
      (fun β' ↦ twoBranchObjective B A C y x β' α) from
      funext fun β' ↦ (twoBranchObjective_swap A B C x y α β').symm]
  have hcrit := twoBranchObjective_eq_at_criticalPoint_of_ne_zero hα.ne' hβ.ne' hdisk hdα hdβ
  refine ⟨hα, hβ, hγ, hIoo.1, hIoo.2, hdisk, hγ_eq, hdα, hdβ, ?_, ?_⟩
  · rw [hγ_eq, ← twoBranchObjective_eq_sphereForm, hcrit.1]
  · simpa only [← hγ_eq] using hcrit.2

/-- For every choice of positive parameters `A, B, C, x, y`, there exists `(α, β, γ)` in
`positiveOctantSphere` maximizing `twoBranchSphereForm` globally over the unit sphere
`α'² + β'² + γ'² = 1`, and every maximizer on `positiveOctantSphere` lies strictly in the open
first octant (`0 < α, 0 < β, 0 < γ`, `α, β ∈ Set.Ioo 0 1`, `α² + β² < 1`,
`γ = twoBranchGamma α β`), has vanishing partial derivatives of `twoBranchObjective`, and
satisfies `twoBranchSphereForm A B C x y α β γ = A² + C x (γ / α) = B² + C y (γ / β)` with
strictly positive optimal value. -/
theorem exists_positive_maximizer_twoBranchSphereForm {A B C x y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hx : 0 < x) (hy : 0 < y) :
    ∃ α β γ : ℝ,
      (α, β, γ) ∈ positiveOctantSphere ∧
      IsMaxOn (fun p : ℝ × ℝ × ℝ ↦ twoBranchSphereForm A B C x y p.1 p.2.1 p.2.2)
        positiveOctantSphere (α, β, γ) ∧
      (∀ α' β' γ' : ℝ, α' ^ 2 + β' ^ 2 + γ' ^ 2 = 1 →
        twoBranchSphereForm A B C x y α' β' γ' ≤ twoBranchSphereForm A B C x y α β γ) ∧
      0 < α ∧ 0 < β ∧ 0 < γ ∧
      α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ α ^ 2 + β ^ 2 < 1 ∧
      γ = twoBranchGamma α β ∧
      deriv (fun α' ↦ twoBranchObjective A B C x y α' β) α = 0 ∧
      deriv (fun β' ↦ twoBranchObjective A B C x y α β') β = 0 ∧
      0 < twoBranchSphereForm A B C x y α β γ ∧
      twoBranchSphereForm A B C x y α β γ = A ^ 2 + C * x * (γ / α) ∧
      A ^ 2 + C * x * (γ / α) = B ^ 2 + C * y * (γ / β) := by
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ twoBranchSphereForm A B C x y p.1 p.2.1 p.2.2) := by
    have hc1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
    have hc2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
    have hc3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
    exact (((hc1.pow 2).mul continuous_const).add ((hc2.pow 2).mul continuous_const)).add
      ((hc3.pow 2).mul continuous_const) |>.add
      (((continuous_const.mul hc3).mul continuous_const).mul
        ((hc1.mul continuous_const).add (hc2.mul continuous_const)))
  obtain ⟨⟨α, β, γ⟩, hp, hmax⟩ :=
    isCompact_positiveOctantSphere.exists_isMaxOn positiveOctantSphere_nonempty hcont.continuousOn
  obtain ⟨hα, hβ, hγ, hαI, hβI, hdisk, hγ_eq, hdα, hdβ, hval1, hval2⟩ :=
    interior_critical_of_isMaxOn_positiveOctantSphere hC hx hy hp hmax
  have hposA : 0 < A ^ 2 + C * x * (γ / α) := by positivity
  have hposB : 0 < B ^ 2 + C * y * (γ / β) := by positivity
  exact ⟨α, β, γ, hp, hmax,
    fun α' β' γ' hs ↦ le_of_isMaxOn_positiveOctantSphere hC.le hx.le hy.le hmax hs,
    hα, hβ, hγ, hαI, hβI, hdisk, hγ_eq, hdα, hdβ, by linarith, hval1, hval2⟩

end Papers.arxiv_2602_17627
