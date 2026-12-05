module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Coordinate Curvature ODE and Fold-Curve Bounds

This module formalizes the two-coordinate differential system, two-point moment identities,
stationary-point strict concavity, mixed-sign cap factorization, superlevel-set order-connectedness,
and three-piece fold-curve root bounds for Rintaro Okahara and Kei Kobayashi,
*Three Homoscedastic Gaussian Components Have at Most Four Modes* (`arXiv:2610.15369`).

## Main declarations

* `Papers.arxiv_2610_15369.lowerPairJ`, `Papers.arxiv_2610_15369.lowerPairJPrime`,
  `Papers.arxiv_2610_15369.lowerPairR`, `Papers.arxiv_2610_15369.lowerPairK`,
  `Papers.arxiv_2610_15369.lowerPairDelta`, `Papers.arxiv_2610_15369.lowerPairZ`,
  `Papers.arxiv_2610_15369.IsLowerPairOdeOn`: auxiliary functions `J, J', r, K, δ, Z` and the
  common ODE.
* `Papers.arxiv_2610_15369.lowerPair_fourth_moment_sub_sq`,
  `Papers.arxiv_2610_15369.lowerPair_third_moment_add_cube`,
  `Papers.arxiv_2610_15369.lowerPair_factor_Z`,
  `Papers.arxiv_2610_15369.hasDerivAt_lowerPairR`,
  `Papers.arxiv_2610_15369.hasDerivAt_lowerPairK`: two-point
  moment factorizations and ODE derivatives on `{δ > 1}`.
* `Papers.arxiv_2610_15369.exists_hasDerivAt_lowerPairZ_gt_two`,
  `Papers.arxiv_2610_15369.exists_hasDerivAt_deriv_lowerPairK_neg`,
  `Papers.arxiv_2610_15369.isStrictLocalMax_lowerPairK_of_deriv_eq_zero`,
  `Papers.arxiv_2610_15369.not_isLocalMin_lowerPairK`: stationary-point strict concavity of `K`.
* `Papers.arxiv_2610_15369.one_lt_lowerPairDelta_of_one_lt_v`,
  `Papers.arxiv_2610_15369.mixed_cap_sub_lowerPairK`,
  `Papers.arxiv_2610_15369.lowerPairK_lt_sub_iff_one_lt_lowerPairDelta`: coordinate-regime cap
  bounds.
* `Papers.arxiv_2610_15369.ordConnected_superlevel_lowerPairK`,
  `Papers.arxiv_2610_15369.strictAntiOn_of_lowerPairK_le`,
  `Papers.arxiv_2610_15369.strictMonoOn_of_lt_lowerPairK_interior`,
  `Papers.arxiv_2610_15369.finite_and_ncard_le_three_eq`,
  `Papers.arxiv_2610_15369.mem_right_piece_of_three_solutions`,
  `Papers.arxiv_2610_15369.existsUnique_mem_Ioo_eq_of_terminal_superlevel`: superlevel-interval
  and
  fold-curve root bounds.

## Source correspondence

* Section 3.
* Section 4 and Section 5.
* Appendix D.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2610_15369

/-! ### 1. Definitions and unpacked API -/

/-- Sum `J(x) = ρPos(x) + ρNeg(x)` of the two lower-coordinate slopes. -/
def lowerPairJ (ρPos ρNeg : ℝ → ℝ) (x : ℝ) : ℝ := ρPos x + ρNeg x

/-- Weighted second-moment sum `J'(x) = ρPos(x) u(x)^2 + ρNeg(x) v(x)^2`. -/
def lowerPairJPrime (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) : ℝ := ρPos x * u x ^ 2 + ρNeg x * v x ^ 2

/-- Root-mean-square coordinate `r(x) = √(J'(x) / J(x))` of the two-point slope distribution. -/
noncomputable def lowerPairR (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) : ℝ :=
  √(lowerPairJPrime u v ρPos ρNeg x / lowerPairJ ρPos ρNeg x)

/-- Auxiliary curvature ratio `K(x) = J(x) / (1 + r(x))`. -/
noncomputable def lowerPairK (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) : ℝ :=
  lowerPairJ ρPos ρNeg x / (1 + lowerPairR u v ρPos ρNeg x)

/-- Shifted coordinate sum `δ(x) = u(x) + v(x) - r(x)`. -/
noncomputable def lowerPairDelta (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x + v x - lowerPairR u v ρPos ρNeg x

/-- Normalized logarithmic-derivative factor `Z(x) = u⁻¹ + v⁻¹ - r⁻¹ - 3 / (3 δ - 2)`. -/
noncomputable def lowerPairZ (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u x)⁻¹ + (v x)⁻¹ - (lowerPairR u v ρPos ρNeg x)⁻¹ -
    3 / (3 * lowerPairDelta u v ρPos ρNeg x - 2)

/-- Common scalar differential system on `U ⊆ ℝ` for two ordered lower coordinates `0 < v < u`
with positive slopes `ρPos, ρNeg > 0`. -/
def IsLowerPairOdeOn (U : Set ℝ) (u v ρPos ρNeg : ℝ → ℝ) : Prop :=
  ∀ x ∈ U, 0 < v x ∧ v x < u x ∧ 0 < ρPos x ∧ 0 < ρNeg x ∧
    HasDerivAt u (u x ^ 2 * (u x - 1)) x ∧ HasDerivAt v (v x ^ 2 * (v x - 1)) x ∧
    HasDerivAt ρPos (ρPos x * u x ^ 2) x ∧ HasDerivAt ρNeg (ρNeg x * v x ^ 2) x

section DefsApi
variable {U V : Set ℝ} {u v ρPos ρNeg : ℝ → ℝ} {x : ℝ}

lemma lowerPairJ_def (ρPos ρNeg : ℝ → ℝ) (x : ℝ) : lowerPairJ ρPos ρNeg x = ρPos x + ρNeg x := rfl
lemma lowerPairJPrime_def (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) :
    lowerPairJPrime u v ρPos ρNeg x = ρPos x * u x ^ 2 + ρNeg x * v x ^ 2 := rfl
lemma lowerPairR_def (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) :
    lowerPairR u v ρPos ρNeg x = √(lowerPairJPrime u v ρPos ρNeg x / lowerPairJ ρPos ρNeg x) := rfl
lemma lowerPairK_def (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) :
    lowerPairK u v ρPos ρNeg x = lowerPairJ ρPos ρNeg x / (1 + lowerPairR u v ρPos ρNeg x) := rfl
lemma lowerPairDelta_def (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) :
    lowerPairDelta u v ρPos ρNeg x = u x + v x - lowerPairR u v ρPos ρNeg x := rfl
lemma lowerPairZ_def (u v ρPos ρNeg : ℝ → ℝ) (x : ℝ) :
    lowerPairZ u v ρPos ρNeg x = (u x)⁻¹ + (v x)⁻¹ - (lowerPairR u v ρPos ρNeg x)⁻¹ -
      3 / (3 * lowerPairDelta u v ρPos ρNeg x - 2) := rfl

lemma isLowerPairOdeOn_iff : IsLowerPairOdeOn U u v ρPos ρNeg ↔
    ∀ x ∈ U, 0 < v x ∧ v x < u x ∧ 0 < ρPos x ∧ 0 < ρNeg x ∧
      HasDerivAt u (u x ^ 2 * (u x - 1)) x ∧ HasDerivAt v (v x ^ 2 * (v x - 1)) x ∧
      HasDerivAt ρPos (ρPos x * u x ^ 2) x ∧ HasDerivAt ρNeg (ρNeg x * v x ^ 2) x := Iff.rfl

@[simp] lemma isLowerPairOdeOn_empty (u v ρPos ρNeg : ℝ → ℝ) :
    IsLowerPairOdeOn ∅ u v ρPos ρNeg := by simp [IsLowerPairOdeOn]

/-- Monotonicity of `IsLowerPairOdeOn` under shrinking the domain. -/
lemma IsLowerPairOdeOn.mono (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hVU : V ⊆ U) :
    IsLowerPairOdeOn V u v ρPos ρNeg := fun x hx ↦ h x (hVU hx)

private lemma IsLowerPairOdeOn.v_pos (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    0 < v x := (h x hx).1
private lemma IsLowerPairOdeOn.v_lt_u (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    v x < u x := (h x hx).2.1
private lemma IsLowerPairOdeOn.u_pos (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    0 < u x := (h.v_pos hx).trans (h.v_lt_u hx)
private lemma IsLowerPairOdeOn.ρPos_pos (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    0 < ρPos x := (h x hx).2.2.1
private lemma IsLowerPairOdeOn.ρNeg_pos (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    0 < ρNeg x := (h x hx).2.2.2.1
private lemma IsLowerPairOdeOn.hasDerivAt_u (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    HasDerivAt u (u x ^ 2 * (u x - 1)) x := (h x hx).2.2.2.2.1
private lemma IsLowerPairOdeOn.hasDerivAt_v (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    HasDerivAt v (v x ^ 2 * (v x - 1)) x := (h x hx).2.2.2.2.2.1
private lemma IsLowerPairOdeOn.hasDerivAt_ρPos (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    HasDerivAt ρPos (ρPos x * u x ^ 2) x := (h x hx).2.2.2.2.2.2.1
private lemma IsLowerPairOdeOn.hasDerivAt_ρNeg (h : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    HasDerivAt ρNeg (ρNeg x * v x ^ 2) x := (h x hx).2.2.2.2.2.2.2

/-- When `G'` has value `J(x)` and derivative `J'(x)` at `x`, `lowerPairK` equals
`G' x / (1 + √(deriv G' x / G' x))`. -/
theorem lowerPairK_eq_of_hasDerivAt {G' : ℝ → ℝ}
    (hG'' : HasDerivAt G' (lowerPairJPrime u v ρPos ρNeg x) x)
    (hG' : G' x = lowerPairJ ρPos ρNeg x) :
    lowerPairK u v ρPos ρNeg x = G' x / (1 + √(deriv G' x / G' x)) := by
  rw [hG''.deriv, hG', lowerPairK_def, lowerPairR_def]

/-- When `G` has derivative `G'` on an open neighborhood `U` of `x` with `G' x = J(x)` and
`HasDerivAt G' (J'(x)) x`, `lowerPairK` equals `G' / (1 + √(G'' / G'))` in `deriv` form. -/
theorem lowerPairK_eq_deriv_of_open {G G' : ℝ → ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hG : ∀ y ∈ U, HasDerivAt G (G' y) y)
    (hG'' : HasDerivAt G' (lowerPairJPrime u v ρPos ρNeg x) x)
    (hG' : G' x = lowerPairJ ρPos ρNeg x) :
    lowerPairK u v ρPos ρNeg x = deriv G x / (1 + √(deriv (deriv G) x / deriv G x)) := by
  have heq : deriv G =ᶠ[𝓝 x] G' := by
    filter_upwards [hU.mem_nhds hx] with y hy using (hG y hy).deriv
  rw [(hG x hx).deriv, (hG''.congr_of_eventuallyEq heq).deriv, hG', lowerPairK_def, lowerPairR_def]

end DefsApi

/-! ### 2. Pointwise bounds, two-point moments, and ODE derivatives -/

section PointwiseAlgebra
variable {u v ρPos ρNeg : ℝ → ℝ} {x : ℝ}

/-- Positivity of `J(x) = ρPos(x) + ρNeg(x)` for positive slopes. -/
theorem lowerPairJ_pos (hρP : 0 < ρPos x) (hρN : 0 < ρNeg x) : 0 < lowerPairJ ρPos ρNeg x :=
  add_pos hρP hρN

private lemma lowerPairJPrime_pos (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x)
    (hρN : 0 < ρNeg x) : 0 < lowerPairJPrime u v ρPos ρNeg x := by
  have hu : 0 < u x := hv.trans hvu; rw [lowerPairJPrime_def]; positivity

/-- Positivity of `r(x) = √(J'(x) / J(x))`. -/
theorem lowerPairR_pos (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x) (hρN : 0 < ρNeg x) :
    0 < lowerPairR u v ρPos ρNeg x :=
  Real.sqrt_pos.mpr (div_pos (lowerPairJPrime_pos hv hvu hρP hρN) (lowerPairJ_pos hρP hρN))

/-- Squared root-mean-square identity `r(x)^2 = J'(x) / J(x)`. -/
theorem sq_lowerPairR (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x) (hρN : 0 < ρNeg x) :
    lowerPairR u v ρPos ρNeg x ^ 2 = lowerPairJPrime u v ρPos ρNeg x / lowerPairJ ρPos ρNeg x :=
  Real.sq_sqrt (div_nonneg (lowerPairJPrime_pos hv hvu hρP hρN).le (lowerPairJ_pos hρP hρN).le)

private lemma mul_sq_lowerPairR (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x)
    (hρN : 0 < ρNeg x) :
    lowerPairJ ρPos ρNeg x * lowerPairR u v ρPos ρNeg x ^ 2 = lowerPairJPrime u v ρPos ρNeg x := by
  rw [sq_lowerPairR hv hvu hρP hρN]; exact mul_div_cancel₀ _ (lowerPairJ_pos hρP hρN).ne'

/-- Strict lower bound `v(x) < r(x)` when `0 < v(x) < u(x)` and `ρPos(x), ρNeg(x) > 0`. -/
theorem lt_lowerPairR (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x) (hρN : 0 < ρNeg x) :
    v x < lowerPairR u v ρPos ρNeg x := by
  have hr := lowerPairR_pos hv hvu hρP hρN; have hJ := lowerPairJ_pos hρP hρN
  have hmul := mul_sq_lowerPairR hv hvu hρP hρN
  rw [lowerPairJ_def] at hJ; rw [lowerPairJ_def, lowerPairJPrime_def] at hmul
  have hv2u2 : v x ^ 2 < u x ^ 2 := by nlinarith
  have hsq := lt_of_mul_lt_mul_left (a := ρPos x + ρNeg x)
    (b := v x ^ 2) (c := lowerPairR u v ρPos ρNeg x ^ 2) (by nlinarith) hJ.le
  nlinarith

/-- Strict upper bound `r(x) < u(x)` when `0 < v(x) < u(x)` and `ρPos(x), ρNeg(x) > 0`. -/
theorem lowerPairR_lt (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x) (hρN : 0 < ρNeg x) :
    lowerPairR u v ρPos ρNeg x < u x := by
  have hu : 0 < u x := hv.trans hvu; have hr := lowerPairR_pos hv hvu hρP hρN
  have hJ := lowerPairJ_pos hρP hρN; have hmul := mul_sq_lowerPairR hv hvu hρP hρN
  rw [lowerPairJ_def] at hJ; rw [lowerPairJ_def, lowerPairJPrime_def] at hmul
  have hv2u2 : v x ^ 2 < u x ^ 2 := by nlinarith
  have hsq := lt_of_mul_lt_mul_left (a := ρPos x + ρNeg x)
    (b := lowerPairR u v ρPos ρNeg x ^ 2) (c := u x ^ 2) (by nlinarith) hJ.le
  nlinarith

/-- Positivity of `K(x) = J(x) / (1 + r(x))`. -/
theorem lowerPairK_pos (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x) (hρN : 0 < ρNeg x) :
    0 < lowerPairK u v ρPos ρNeg x := by
  have hr := lowerPairR_pos hv hvu hρP hρN; exact div_pos (lowerPairJ_pos hρP hρN) (by linarith)

/-- Two-point fourth-moment variance identity `E[X^4] - r^4 = (r + u)(r + v)(r δ - u v)`. -/
theorem lowerPair_fourth_moment_sub_sq (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x)
    (hρN : 0 < ρNeg x) :
    (ρPos x * u x ^ 4 + ρNeg x * v x ^ 4) / lowerPairJ ρPos ρNeg x -
        lowerPairR u v ρPos ρNeg x ^ 4 =
      (lowerPairR u v ρPos ρNeg x + u x) * (lowerPairR u v ρPos ρNeg x + v x) *
        (lowerPairR u v ρPos ρNeg x * lowerPairDelta u v ρPos ρNeg x - u x * v x) := by
  have hJ : lowerPairJ ρPos ρNeg x ≠ 0 := (lowerPairJ_pos hρP hρN).ne'
  rw [lowerPairDelta_def, sub_eq_iff_eq_add, div_eq_iff hJ,
    show ρPos x * u x ^ 4 + ρNeg x * v x ^ 4 =
      (u x ^ 2 + v x ^ 2) * lowerPairJPrime u v ρPos ρNeg x -
        u x ^ 2 * v x ^ 2 * lowerPairJ ρPos ρNeg x by
      rw [lowerPairJPrime_def, lowerPairJ_def]; ring,
    ← mul_sq_lowerPairR hv hvu hρP hρN]
  ring

/-- Two-point third-moment identity `E[X^3] + r^3 = (r + u)(r + v)((u + v) r - u v) / (u + v)`. -/
theorem lowerPair_third_moment_add_cube (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x)
    (hρN : 0 < ρNeg x) :
    (ρPos x * u x ^ 3 + ρNeg x * v x ^ 3) / lowerPairJ ρPos ρNeg x +
        lowerPairR u v ρPos ρNeg x ^ 3 =
      (lowerPairR u v ρPos ρNeg x + u x) * (lowerPairR u v ρPos ρNeg x + v x) *
        ((u x + v x) * lowerPairR u v ρPos ρNeg x - u x * v x) / (u x + v x) := by
  have hs : u x + v x ≠ 0 := (add_pos (hv.trans hvu) hv).ne'
  have hJ : lowerPairJ ρPos ρNeg x ≠ 0 := (lowerPairJ_pos hρP hρN).ne'
  rw [div_add' _ _ _ hJ, div_eq_div_iff hJ hs, show
    (ρPos x * u x ^ 3 + ρNeg x * v x ^ 3 +
      lowerPairR u v ρPos ρNeg x ^ 3 * lowerPairJ ρPos ρNeg x) * (u x + v x) =
      ((u x + v x) ^ 2 - u x * v x) * lowerPairJPrime u v ρPos ρNeg x -
        (u x * v x) ^ 2 * lowerPairJ ρPos ρNeg x +
        (u x + v x) * lowerPairR u v ρPos ρNeg x ^ 3 * lowerPairJ ρPos ρNeg x by
      rw [lowerPairJPrime_def, lowerPairJ_def]; ring,
    ← mul_sq_lowerPairR hv hvu hρP hρN]
  ring

/-- Algebraic factorization of `r (u v) (3 δ - 2) Z` whenever `3 δ - 2 ≠ 0`. -/
theorem lowerPair_factor_Z (hv : 0 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x)
    (hρN : 0 < ρNeg x) (hδ : 3 * lowerPairDelta u v ρPos ρNeg x - 2 ≠ 0) :
    lowerPairR u v ρPos ρNeg x * (u x * v x) * (3 * lowerPairDelta u v ρPos ρNeg x - 2) *
        lowerPairZ u v ρPos ρNeg x =
      lowerPairR u v ρPos ρNeg x * (u x + v x) * (3 * lowerPairDelta u v ρPos ρNeg x - 2) -
        u x * v x * (3 * (u x + v x) - 2) := by
  have hu : u x ≠ 0 := (hv.trans hvu).ne'; have hv0 : v x ≠ 0 := hv.ne'
  have hr : lowerPairR u v ρPos ρNeg x ≠ 0 := (lowerPairR_pos hv hvu hρP hρN).ne'
  rw [lowerPairZ_def]
  set r := lowerPairR u v ρPos ρNeg x; set δ := lowerPairDelta u v ρPos ρNeg x
  have hδ_eq : δ = u x + v x - r := rfl
  field_simp [hu, hv0, hr, hδ]; rw [hδ_eq]; ring

end PointwiseAlgebra

section OdeDerivatives
variable {U : Set ℝ} {u v ρPos ρNeg : ℝ → ℝ} {x : ℝ}

/-- Derivative `J' = ρPos u^2 + ρNeg v^2` of `lowerPairJ` on a lower-pair ODE domain. -/
theorem hasDerivAt_lowerPairJ (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    HasDerivAt (lowerPairJ ρPos ρNeg) (lowerPairJPrime u v ρPos ρNeg x) x :=
  (hode.hasDerivAt_ρPos hx).add (hode.hasDerivAt_ρNeg hx)

/-- Explicit derivative `J'' = ρPos (3 u^4 - 2 u^3) + ρNeg (3 v^4 - 2 v^3)` of `lowerPairJPrime`. -/
theorem hasDerivAt_lowerPairJPrime (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    HasDerivAt (lowerPairJPrime u v ρPos ρNeg)
      (ρPos x * (3 * u x ^ 4 - 2 * u x ^ 3) + ρNeg x * (3 * v x ^ 4 - 2 * v x ^ 3)) x := by
  have hu := hode.hasDerivAt_u hx; have hv := hode.hasDerivAt_v hx
  have hraw := ((hode.hasDerivAt_ρPos hx).mul (hu.mul hu)).add
    ((hode.hasDerivAt_ρNeg hx).mul (hv.mul hv))
  have heq : lowerPairJPrime u v ρPos ρNeg =ᶠ[𝓝 x] (ρPos * (u * u) + ρNeg * (v * v)) :=
    EventuallyEq.of_eq (by ext y; simp [lowerPairJPrime_def, sq])
  exact (hraw.congr_of_eventuallyEq heq).congr_deriv (by simp only [Pi.mul_apply]; ring)

private lemma hasDerivAt_div_lowerPairJ (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    HasDerivAt (fun y ↦ lowerPairJPrime u v ρPos ρNeg y / lowerPairJ ρPos ρNeg y)
      ((ρPos x * (3 * u x ^ 4 - 2 * u x ^ 3) + ρNeg x * (3 * v x ^ 4 - 2 * v x ^ 3)) /
          lowerPairJ ρPos ρNeg x - lowerPairR u v ρPos ρNeg x ^ 4) x := by
  have hJ_pos := lowerPairJ_pos (hode.ρPos_pos hx) (hode.ρNeg_pos hx)
  have hdiv : HasDerivAt (fun y ↦ lowerPairJPrime u v ρPos ρNeg y / lowerPairJ ρPos ρNeg y) _ x :=
    (hasDerivAt_lowerPairJPrime hode hx).div (hasDerivAt_lowerPairJ hode hx) hJ_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq := sq_lowerPairR (hode.v_pos hx) (hode.v_lt_u hx) (hode.ρPos_pos hx) (hode.ρNeg_pos hx)
  have hJ_ne : lowerPairJ ρPos ρNeg x ≠ 0 := hJ_pos.ne'
  rw [show lowerPairR u v ρPos ρNeg x ^ 4 = (lowerPairR u v ρPos ρNeg x ^ 2) ^ 2 by ring, hsq]
  field_simp [hJ_ne]

private lemma differentiableAt_lowerPairR (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    DifferentiableAt ℝ (lowerPairR u v ρPos ρNeg) x :=
  ((hasDerivAt_div_lowerPairJ hode hx).sqrt
    (div_pos (lowerPairJPrime_pos (hode.v_pos hx) (hode.v_lt_u hx)
      (hode.ρPos_pos hx) (hode.ρNeg_pos hx))
      (lowerPairJ_pos (hode.ρPos_pos hx) (hode.ρNeg_pos hx))).ne').differentiableAt

/-- Differentiability of `lowerPairK` at every point of `U`. -/
lemma differentiableAt_lowerPairK (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U) :
    DifferentiableAt ℝ (lowerPairK u v ρPos ρNeg) x := by
  have hr := lowerPairR_pos (hode.v_pos hx) (hode.v_lt_u hx) (hode.ρPos_pos hx) (hode.ρNeg_pos hx)
  exact (hasDerivAt_lowerPairJ hode hx).differentiableAt.div
    ((differentiableAt_const 1).add (differentiableAt_lowerPairR hode hx)) (by linarith)

private lemma continuousOn_lowerPairK (hode : IsLowerPairOdeOn U u v ρPos ρNeg) :
    ContinuousOn (lowerPairK u v ρPos ρNeg) U :=
  fun _ hx ↦ (differentiableAt_lowerPairK hode hx).continuousAt.continuousWithinAt

/-- Factored derivative formula for `r = √(J' / J)` in terms of `Z` when `1 < δ(x)`. -/
theorem hasDerivAt_lowerPairR (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U)
    (hδ : 1 < lowerPairDelta u v ρPos ρNeg x) :
    HasDerivAt (lowerPairR u v ρPos ρNeg)
      (lowerPairR u v ρPos ρNeg x ^ 2 * (1 + lowerPairR u v ρPos ρNeg x) +
        u x * v x * (lowerPairR u v ρPos ρNeg x + u x) * (lowerPairR u v ρPos ρNeg x + v x) *
          (3 * lowerPairDelta u v ρPos ρNeg x - 2) / (2 * (u x + v x)) *
          lowerPairZ u v ρPos ρNeg x) x := by
  have hv := hode.v_pos hx; have hvu := hode.v_lt_u hx
  have hJ_pos := lowerPairJ_pos (hode.ρPos_pos hx) (hode.ρNeg_pos hx)
  have hr_pos := lowerPairR_pos hv hvu (hode.ρPos_pos hx) (hode.ρNeg_pos hx)
  have hquot_pos :=
    div_pos (lowerPairJPrime_pos hv hvu (hode.ρPos_pos hx) (hode.ρNeg_pos hx)) hJ_pos
  have hsqrt : HasDerivAt (lowerPairR u v ρPos ρNeg) _ x :=
    (hasDerivAt_div_lowerPairJ hode hx).sqrt hquot_pos.ne'
  refine hsqrt.congr_deriv ?_
  have hvar := lowerPair_fourth_moment_sub_sq hv hvu (hode.ρPos_pos hx) (hode.ρNeg_pos hx)
  have h3rd := lowerPair_third_moment_add_cube hv hvu (hode.ρPos_pos hx) (hode.ρNeg_pos hx)
  have hfac := lowerPair_factor_Z hv hvu (hode.ρPos_pos hx) (hode.ρNeg_pos hx) (by linarith)
  set J := lowerPairJ ρPos ρNeg x; set r := lowerPairR u v ρPos ρNeg x
  set δ := lowerPairDelta u v ρPos ρNeg x; set Z := lowerPairZ u v ρPos ρNeg x
  have hr_def : √(lowerPairJPrime u v ρPos ρNeg x / J) = r := rfl
  have hJ_ne : J ≠ 0 := hJ_pos.ne'; have hr_ne : r ≠ 0 := hr_pos.ne'
  have hs_ne : u x + v x ≠ 0 := (add_pos (hode.u_pos hx) hv).ne'
  rw [hr_def, show (ρPos x * (3 * u x ^ 4 - 2 * u x ^ 3) +
      ρNeg x * (3 * v x ^ 4 - 2 * v x ^ 3)) / J - r ^ 4 =
      2 * r ^ 3 * (1 + r) + 3 * ((ρPos x * u x ^ 4 + ρNeg x * v x ^ 4) / J - r ^ 4) -
        2 * ((ρPos x * u x ^ 3 + ρNeg x * v x ^ 3) / J + r ^ 3) by field_simp [hJ_ne]; ring,
    hvar, h3rd, show 2 * r ^ 3 * (1 + r) + 3 * ((r + u x) * (r + v x) * (r * δ - u x * v x)) -
        2 * ((r + u x) * (r + v x) * ((u x + v x) * r - u x * v x) / (u x + v x)) =
      2 * r ^ 3 * (1 + r) + (r + u x) * (r + v x) *
        (r * (u x + v x) * (3 * δ - 2) - u x * v x * (3 * (u x + v x) - 2)) / (u x + v x) by
      field_simp [hs_ne]; ring, ← hfac]
  field_simp [hr_ne, hs_ne]

/-- Factored derivative formula for `K = J / (1 + r)` in terms of `Z` when `1 < δ(x)`. -/
theorem hasDerivAt_lowerPairK (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx : x ∈ U)
    (hδ : 1 < lowerPairDelta u v ρPos ρNeg x) :
    HasDerivAt (lowerPairK u v ρPos ρNeg)
      (-lowerPairK u v ρPos ρNeg x *
        (u x * v x * (lowerPairR u v ρPos ρNeg x + u x) * (lowerPairR u v ρPos ρNeg x + v x) *
          (3 * lowerPairDelta u v ρPos ρNeg x - 2) /
          (2 * (u x + v x) * (1 + lowerPairR u v ρPos ρNeg x))) *
        lowerPairZ u v ρPos ρNeg x) x := by
  have hv := hode.v_pos hx
  have hr_pos := lowerPairR_pos hv (hode.v_lt_u hx) (hode.ρPos_pos hx) (hode.ρNeg_pos hx)
  have h1r_ne : 1 + lowerPairR u v ρPos ρNeg x ≠ 0 := by linarith
  have hs_ne : u x + v x ≠ 0 := (add_pos (hode.u_pos hx) hv).ne'
  have hK_deriv : HasDerivAt (lowerPairK u v ρPos ρNeg) _ x :=
    (hasDerivAt_lowerPairJ hode hx).div
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_lowerPairR hode hx hδ)) h1r_ne
  refine hK_deriv.congr_deriv ?_
  rw [lowerPairK_def,
    ← mul_sq_lowerPairR hv (hode.v_lt_u hx) (hode.ρPos_pos hx) (hode.ρNeg_pos hx)]
  field_simp [h1r_ne, hs_ne]; ring

end OdeDerivatives

/-! ### 3. Strict concavity at every stationary point in `δ > 1` -/

section StationaryConcavity
variable {U : Set ℝ} {u v ρPos ρNeg : ℝ → ℝ} {x₀ : ℝ}

section StationaryPoint
variable (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx₀ : x₀ ∈ U)
  (hδ : 1 < lowerPairDelta u v ρPos ρNeg x₀) (hk' : deriv (lowerPairK u v ρPos ρNeg) x₀ = 0)
include hode hx₀ hδ hk'

/-- At any stationary point of `lowerPairK` with `1 < δ(x₀)`, the factor `Z(x₀)` vanishes. -/
theorem lowerPairZ_eq_zero_of_deriv_lowerPairK_eq_zero : lowerPairZ u v ρPos ρNeg x₀ = 0 := by
  have hKd := (hasDerivAt_lowerPairK hode hx₀ hδ).deriv; rw [hk'] at hKd
  have hv := hode.v_pos hx₀; have hu := hode.u_pos hx₀
  have hr := lowerPairR_pos hv (hode.v_lt_u hx₀) (hode.ρPos_pos hx₀) (hode.ρNeg_pos hx₀)
  have hK := lowerPairK_pos hv (hode.v_lt_u hx₀) (hode.ρPos_pos hx₀) (hode.ρNeg_pos hx₀)
  have h3δ : 0 < 3 * lowerPairDelta u v ρPos ρNeg x₀ - 2 := by linarith
  have hpref : 0 < u x₀ * v x₀ * (lowerPairR u v ρPos ρNeg x₀ + u x₀) *
      (lowerPairR u v ρPos ρNeg x₀ + v x₀) * (3 * lowerPairDelta u v ρPos ρNeg x₀ - 2) /
      (2 * (u x₀ + v x₀) * (1 + lowerPairR u v ρPos ρNeg x₀)) := by positivity
  exact (mul_eq_zero.mp hKd.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr hK.ne') hpref.ne')

private lemma hasDerivAt_lowerPairR_crit :
    HasDerivAt (lowerPairR u v ρPos ρNeg)
      (lowerPairR u v ρPos ρNeg x₀ ^ 2 * (1 + lowerPairR u v ρPos ρNeg x₀)) x₀ := by
  simpa [lowerPairZ_eq_zero_of_deriv_lowerPairK_eq_zero hode hx₀ hδ hk'] using
    hasDerivAt_lowerPairR hode hx₀ hδ

/-- At a stationary point of `lowerPairK` with `1 < δ(x₀)`, `deriv r x₀ = r^2 (1 + r)`. -/
theorem deriv_lowerPairR_of_deriv_lowerPairK_eq_zero :
    deriv (lowerPairR u v ρPos ρNeg) x₀ =
      lowerPairR u v ρPos ρNeg x₀ ^ 2 * (1 + lowerPairR u v ρPos ρNeg x₀) :=
  (hasDerivAt_lowerPairR_crit hode hx₀ hδ hk').deriv

/-- At a stationary point of `lowerPairK` with `1 < δ(x₀)`, `δ` satisfies `δ' = δ^2 (δ - 1)`. -/
theorem hasDerivAt_lowerPairDelta_of_deriv_lowerPairK_eq_zero :
    HasDerivAt (lowerPairDelta u v ρPos ρNeg)
      (lowerPairDelta u v ρPos ρNeg x₀ ^ 2 * (lowerPairDelta u v ρPos ρNeg x₀ - 1)) x₀ := by
  have hZ0 := lowerPairZ_eq_zero_of_deriv_lowerPairK_eq_zero hode hx₀ hδ hk'
  have hδ_raw : HasDerivAt (lowerPairDelta u v ρPos ρNeg) _ x₀ :=
    ((hode.hasDerivAt_u hx₀).add (hode.hasDerivAt_v hx₀)).sub
      (hasDerivAt_lowerPairR_crit hode hx₀ hδ hk')
  refine hδ_raw.congr_deriv ?_
  have hfac := lowerPair_factor_Z (hode.v_pos hx₀) (hode.v_lt_u hx₀)
    (hode.ρPos_pos hx₀) (hode.ρNeg_pos hx₀) (by linarith)
  rw [hZ0, mul_zero, lowerPairDelta_def] at hfac; rw [lowerPairDelta_def]; linear_combination -hfac

/-- At any stationary point of `lowerPairK` with `1 < δ(x₀)`, `Z` has derivative `z' > 2`. -/
theorem exists_hasDerivAt_lowerPairZ_gt_two :
    ∃ z' : ℝ, HasDerivAt (lowerPairZ u v ρPos ρNeg) z' x₀ ∧ 2 < z' := by
  have hu_ne : u x₀ ≠ 0 := (hode.u_pos hx₀).ne'; have hv_ne : v x₀ ≠ 0 := (hode.v_pos hx₀).ne'
  have hr_ne : lowerPairR u v ρPos ρNeg x₀ ≠ 0 := (lowerPairR_pos (hode.v_pos hx₀)
    (hode.v_lt_u hx₀) (hode.ρPos_pos hx₀) (hode.ρNeg_pos hx₀)).ne'
  have h3δ_pos : 0 < 3 * lowerPairDelta u v ρPos ρNeg x₀ - 2 := by linarith
  have hδ' := hasDerivAt_lowerPairDelta_of_deriv_lowerPairK_eq_zero hode hx₀ hδ hk'
  have h3δ' : HasDerivAt (fun y ↦ 3 * lowerPairDelta u v ρPos ρNeg y - 2)
      (3 * (lowerPairDelta u v ρPos ρNeg x₀ ^ 2 * (lowerPairDelta u v ρPos ρNeg x₀ - 1))) x₀ := by
    simpa using (hδ'.const_mul 3).sub_const 2
  have hZ : HasDerivAt (lowerPairZ u v ρPos ρNeg) _ x₀ :=
    (((hode.hasDerivAt_u hx₀).inv hu_ne).add ((hode.hasDerivAt_v hx₀).inv hv_ne) |>.sub
      ((hasDerivAt_lowerPairR_crit hode hx₀ hδ hk').inv hr_ne)).sub
      ((hasDerivAt_const x₀ (3 : ℝ)).div h3δ' h3δ_pos.ne')
  set r := lowerPairR u v ρPos ρNeg x₀; set δ := lowerPairDelta u v ρPos ρNeg x₀
  refine ⟨3 - δ + 9 * δ ^ 2 * (δ - 1) / (3 * δ - 2) ^ 2, hZ.congr_deriv ?_, ?_⟩
  · have hδ_eq : δ = u x₀ + v x₀ - r := rfl
    field_simp [hu_ne, hv_ne, hr_ne, h3δ_pos.ne']; rw [hδ_eq]; ring
  · have hdiff : 3 - δ + 9 * δ ^ 2 * (δ - 1) / (3 * δ - 2) ^ 2 - 2 =
        4 * (δ - 1) * (3 * δ - 1) / (3 * δ - 2) ^ 2 := by field_simp [h3δ_pos.ne']; ring
    have h1 : 0 < δ - 1 := by linarith
    have h2 : 0 < 3 * δ - 1 := by linarith
    have hpos : 0 < 4 * (δ - 1) * (3 * δ - 1) / (3 * δ - 2) ^ 2 := by positivity
    linarith

end StationaryPoint

private lemma hasDerivAt_mul_of_eq_zero {P Z : ℝ → ℝ} {z' : ℝ}
    (hP : ContinuousAt P x₀) (hZ₀ : Z x₀ = 0) (hZ : HasDerivAt Z z' x₀) :
    HasDerivAt (fun y ↦ P y * Z y) (P x₀ * z') x₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hsl : slope (fun y ↦ P y * Z y) x₀ = fun y ↦ P y * slope Z x₀ y := by
    ext y; simp [slope_def_field, hZ₀, mul_div_assoc]
  rw [hsl]; exact (hP.mono_left nhdsWithin_le_nhds).mul hZ.tendsto_slope

/-- At every stationary point of `lowerPairK` in an open domain `U` with `1 < δ(x₀)`,
`deriv (lowerPairK u v ρPos ρNeg)` has strictly negative derivative `k'' < 0`. -/
theorem exists_hasDerivAt_deriv_lowerPairK_neg (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx₀ : x₀ ∈ U)
    (hδ : 1 < lowerPairDelta u v ρPos ρNeg x₀)
    (hk' : deriv (lowerPairK u v ρPos ρNeg) x₀ = 0) :
    ∃ k'' : ℝ, HasDerivAt (deriv (lowerPairK u v ρPos ρNeg)) k'' x₀ ∧ k'' < 0 := by
  obtain ⟨z', hZz', hz'⟩ := exists_hasDerivAt_lowerPairZ_gt_two hode hx₀ hδ hk'
  have hZ0 := lowerPairZ_eq_zero_of_deriv_lowerPairK_eq_zero hode hx₀ hδ hk'
  let P : ℝ → ℝ := fun y ↦ -lowerPairK u v ρPos ρNeg y *
    (u y * v y * (lowerPairR u v ρPos ρNeg y + u y) * (lowerPairR u v ρPos ρNeg y + v y) *
      (3 * lowerPairDelta u v ρPos ρNeg y - 2) /
      (2 * (u y + v y) * (1 + lowerPairR u v ρPos ρNeg y)))
  have hu_c := (hode.hasDerivAt_u hx₀).continuousAt
  have hv_c := (hode.hasDerivAt_v hx₀).continuousAt
  have hr_c := (differentiableAt_lowerPairR hode hx₀).continuousAt
  have hδ_c : ContinuousAt (lowerPairDelta u v ρPos ρNeg) x₀ := (hu_c.add hv_c).sub hr_c
  have hv_pos := hode.v_pos hx₀; have hu_pos := hode.u_pos hx₀
  have hr_pos := lowerPairR_pos hv_pos (hode.v_lt_u hx₀) (hode.ρPos_pos hx₀) (hode.ρNeg_pos hx₀)
  have hden_ne : 2 * (u x₀ + v x₀) * (1 + lowerPairR u v ρPos ρNeg x₀) ≠ 0 := by positivity
  have hP_cont : ContinuousAt P x₀ :=
    (differentiableAt_lowerPairK hode hx₀).continuousAt.neg.mul
      (ContinuousAt.div ((((hu_c.mul hv_c).mul (hr_c.add hu_c)).mul (hr_c.add hv_c)).mul
        ((continuousAt_const.mul hδ_c).sub continuousAt_const))
        ((continuousAt_const.mul (hu_c.add hv_c)).mul (continuousAt_const.add hr_c)) hden_ne)
  have heq : deriv (lowerPairK u v ρPos ρNeg) =ᶠ[𝓝 x₀]
      fun y ↦ P y * lowerPairZ u v ρPos ρNeg y := by
    filter_upwards [Filter.inter_mem (hU.mem_nhds hx₀)
      (hδ_c.preimage_mem_nhds (Ioi_mem_nhds hδ))] with y hy using
      (hasDerivAt_lowerPairK hode hy.1 hy.2).deriv
  refine ⟨P x₀ * z', (hasDerivAt_mul_of_eq_zero hP_cont hZ0 hZz').congr_of_eventuallyEq heq, ?_⟩
  have hK_pos := lowerPairK_pos hv_pos (hode.v_lt_u hx₀) (hode.ρPos_pos hx₀) (hode.ρNeg_pos hx₀)
  have h3δ_pos : 0 < 3 * lowerPairDelta u v ρPos ρNeg x₀ - 2 := by linarith
  have hfrac_pos : 0 < u x₀ * v x₀ * (lowerPairR u v ρPos ρNeg x₀ + u x₀) *
      (lowerPairR u v ρPos ρNeg x₀ + v x₀) * (3 * lowerPairDelta u v ρPos ρNeg x₀ - 2) /
      (2 * (u x₀ + v x₀) * (1 + lowerPairR u v ρPos ρNeg x₀)) := by positivity
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hK_pos) hfrac_pos)
    (by linarith)

/-- Every stationary point of `lowerPairK` in an open domain `U` with `1 < δ(x₀)` is a strict local
maximum: `K(x) < K(x₀)` on a punctured neighborhood of `x₀` (and hence `IsLocalMax K x₀`). -/
theorem isStrictLocalMax_lowerPairK_of_deriv_eq_zero (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx₀ : x₀ ∈ U)
    (hδ : 1 < lowerPairDelta u v ρPos ρNeg x₀)
    (hk' : deriv (lowerPairK u v ρPos ρNeg) x₀ = 0) :
    IsLocalMax (lowerPairK u v ρPos ρNeg) x₀ ∧
      ∀ᶠ x in 𝓝[≠] x₀, lowerPairK u v ρPos ρNeg x < lowerPairK u v ρPos ρNeg x₀ := by
  obtain ⟨k'', hk'', hk''_neg⟩ := exists_hasDerivAt_deriv_lowerPairK_neg hU hode hx₀ hδ hk'
  have hneg_ev : ∀ᶠ y in 𝓝[≠] x₀, slope (deriv (lowerPairK u v ρPos ρNeg)) x₀ y < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hk'').eventually (Iio_mem_nhds hk''_neg)
  rw [eventually_nhdsWithin_iff] at hneg_ev
  obtain ⟨a, b, hx₀_ab, hab_sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (Filter.inter_mem (hU.mem_nhds hx₀) hneg_ev)
  have hstrict : ∀ x ∈ Ioo a b, x ≠ x₀ →
      lowerPairK u v ρPos ρNeg x < lowerPairK u v ρPos ρNeg x₀ := fun x hx hne ↦ by
    have hsign : ∀ y ∈ Ioo a b, y ≠ x₀ → deriv (lowerPairK u v ρPos ρNeg) y / (y - x₀) < 0 :=
      fun y hy hy_ne ↦ by
        have hsl_y : slope (deriv (lowerPairK u v ρPos ρNeg)) x₀ y < 0 := (hab_sub hy).2 hy_ne
        simpa [slope_def_field, hk'] using hsl_y
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hIcc_U : Icc x x₀ ⊆ U := fun y hy ↦
        (hab_sub ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hx₀_ab.2⟩).1
      refine strictMonoOn_of_deriv_pos (convex_Icc x x₀)
        ((continuousOn_lowerPairK hode).mono hIcc_U) (fun y hy ↦ ?_)
        (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
      rw [interior_Icc] at hy; by_contra! hnp
      exact not_lt_of_ge (div_nonneg_of_nonpos hnp (sub_neg.mpr hy.2).le)
        (hsign y ⟨lt_trans hx.1 hy.1, lt_trans hy.2 hx₀_ab.2⟩ hy.2.ne)
    · have hIcc_U : Icc x₀ x ⊆ U := fun y hy ↦
        (hab_sub ⟨lt_of_lt_of_le hx₀_ab.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩).1
      refine strictAntiOn_of_deriv_neg (convex_Icc x₀ x)
        ((continuousOn_lowerPairK hode).mono hIcc_U) (fun y hy ↦ ?_)
        (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
      rw [interior_Icc] at hy; by_contra! hnn
      exact not_lt_of_ge (div_nonneg hnn (sub_pos.mpr hy.1).le)
        (hsign y ⟨lt_trans hx₀_ab.1 hy.1, lt_trans hy.2 hx.2⟩ hy.1.ne')
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds hx₀_ab.1 hx₀_ab.2] with x hx
    rcases eq_or_ne x x₀ with h_eq | hne
    · rw [h_eq]
    · exact (hstrict x hx hne).le
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds hx₀_ab.1 hx₀_ab.2] with x hx hne using hstrict x hx hne

/-- No point of an open lower-pair ODE domain `U` with `1 < δ(x₀)` can be a local minimum of
`lowerPairK`. -/
theorem not_isLocalMin_lowerPairK (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hx₀ : x₀ ∈ U)
    (hδ : 1 < lowerPairDelta u v ρPos ρNeg x₀) :
    ¬ IsLocalMin (lowerPairK u v ρPos ρNeg) x₀ := by
  intro hmin
  have hmax := (isStrictLocalMax_lowerPairK_of_deriv_eq_zero hU hode hx₀ hδ hmin.deriv_eq_zero).2
  rw [eventually_nhdsWithin_iff] at hmax
  obtain ⟨a, b, hx₀_ab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (Filter.inter_mem hmin hmax)
  have hmid : (x₀ + b) / 2 ∈ Ioo a b := ⟨by linarith [hx₀_ab.1, hx₀_ab.2], by linarith [hx₀_ab.2]⟩
  have hle : lowerPairK u v ρPos ρNeg x₀ ≤ lowerPairK u v ρPos ρNeg ((x₀ + b) / 2) := (hab hmid).1
  have hlt : lowerPairK u v ρPos ρNeg ((x₀ + b) / 2) < lowerPairK u v ρPos ρNeg x₀ :=
    (hab hmid).2 (show (x₀ + b) / 2 ≠ x₀ by linarith [hx₀_ab.2])
  linarith

end StationaryConcavity

/-! ### 4. Coordinate regimes and mixed-sign cap factorization -/

section Regimes
variable {U : Set ℝ} {u v ρPos ρNeg : ℝ → ℝ} {x α γ β : ℝ}

/-- In the all-positive coordinate regime `1 < v(x) < u(x)` with positive slopes, `1 < δ(x)`. -/
theorem one_lt_lowerPairDelta_of_one_lt_v (hv : 1 < v x) (hvu : v x < u x) (hρP : 0 < ρPos x)
    (hρN : 0 < ρNeg x) : 1 < lowerPairDelta u v ρPos ρNeg x := by
  rw [lowerPairDelta_def]; linarith [lowerPairR_lt (zero_lt_one.trans hv) hvu hρP hρN]

/-- In the mixed-sign regime `0 < v(x) < 1 < u(x)` with `ρPos = α (u - 1)` and `ρNeg = γ (1 - v)`,
the cap gap `γ - α - K(x)` factors as a positive multiple of `δ(x) - 1`. -/
theorem mixed_cap_sub_lowerPairK (hv0 : 0 < v x) (hv1 : v x < 1) (hu1 : 1 < u x)
    (hα : 0 < α) (hγ : 0 < γ)
    (hρP : ρPos x = α * (u x - 1)) (hρN : ρNeg x = γ * (1 - v x)) :
    γ - α - lowerPairK u v ρPos ρNeg x =
      α * (lowerPairR u v ρPos ρNeg x + u x) * (u x - v x) /
        ((1 + lowerPairR u v ρPos ρNeg x) * (lowerPairR u v ρPos ρNeg x - v x) * (1 - v x)) *
        (lowerPairDelta u v ρPos ρNeg x - 1) := by
  have hvu : v x < u x := hv1.trans hu1
  have hρP_pos : 0 < ρPos x := by rw [hρP]; exact mul_pos hα (sub_pos.mpr hu1)
  have hρN_pos : 0 < ρNeg x := by rw [hρN]; exact mul_pos hγ (sub_pos.mpr hv1)
  have hr_pos := lowerPairR_pos hv0 hvu hρP_pos hρN_pos
  have hv_lt_r := lt_lowerPairR hv0 hvu hρP_pos hρN_pos
  have hmul := mul_sq_lowerPairR hv0 hvu hρP_pos hρN_pos
  rw [lowerPairJ_def, lowerPairJPrime_def, hρP, hρN] at hmul
  rw [lowerPairK_def, lowerPairJ_def, hρP, hρN, lowerPairDelta_def]
  set r := lowerPairR u v ρPos ρNeg x
  have h1r_ne : 1 + r ≠ 0 := by linarith
  have hden_ne : (1 + r) * (r - v x) * (1 - v x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1r_ne (sub_pos.mpr hv_lt_r).ne') (sub_pos.mpr hv1).ne'
  have hrel : γ * (1 - v x) * (r - v x) * (r + v x) = α * (u x - 1) * (u x - r) * (u x + r) := by
    linear_combination hmul
  rw [div_mul_eq_mul_div, eq_div_iff hden_ne, show
    (γ - α - (α * (u x - 1) + γ * (1 - v x)) / (1 + r)) * ((1 + r) * (r - v x) * (1 - v x)) =
      γ * (1 - v x) * (r - v x) * (r + v x) - α * (r + u x) * (r - v x) * (1 - v x) by
    field_simp [h1r_ne]; ring, hrel]; ring

/-- In the mixed-sign coordinate regime, `K(x) < γ - α` holds if and only if `1 < δ(x)`. -/
theorem lowerPairK_lt_sub_iff_one_lt_lowerPairDelta (hv0 : 0 < v x) (hv1 : v x < 1)
    (hu1 : 1 < u x) (hα : 0 < α) (hγ : 0 < γ)
    (hρP : ρPos x = α * (u x - 1)) (hρN : ρNeg x = γ * (1 - v x)) :
    lowerPairK u v ρPos ρNeg x < γ - α ↔ 1 < lowerPairDelta u v ρPos ρNeg x := by
  have hfac := mixed_cap_sub_lowerPairK hv0 hv1 hu1 hα hγ hρP hρN
  have hvu : v x < u x := hv1.trans hu1
  have hρP_pos : 0 < ρPos x := by rw [hρP]; exact mul_pos hα (sub_pos.mpr hu1)
  have hρN_pos : 0 < ρNeg x := by rw [hρN]; exact mul_pos hγ (sub_pos.mpr hv1)
  have hr_pos := lowerPairR_pos hv0 hvu hρP_pos hρN_pos
  have hv_lt_r := lt_lowerPairR hv0 hvu hρP_pos hρN_pos
  have hpref : 0 < α * (lowerPairR u v ρPos ρNeg x + u x) * (u x - v x) /
      ((1 + lowerPairR u v ρPos ρNeg x) * (lowerPairR u v ρPos ρNeg x - v x) * (1 - v x)) := by
    have h1 : 0 < u x - v x := sub_pos.mpr hvu
    have h2 : 0 < lowerPairR u v ρPos ρNeg x - v x := sub_pos.mpr hv_lt_r
    have h3 : 0 < 1 - v x := sub_pos.mpr hv1
    have h4 : 0 < u x := zero_lt_one.trans hu1
    positivity
  rw [← sub_pos (a := γ - α), hfac, mul_pos_iff_of_pos_left hpref, sub_pos]

/-- Pointwise bound `1 < δ(x)` across `U` in the all-positive coordinate regime `1 < v`. -/
theorem one_lt_lowerPairDelta_on_of_one_lt_v (hode : IsLowerPairOdeOn U u v ρPos ρNeg)
    (hv1 : ∀ x ∈ U, 1 < v x) : ∀ x ∈ U, 1 < lowerPairDelta u v ρPos ρNeg x :=
  fun x hx ↦ one_lt_lowerPairDelta_of_one_lt_v (hv1 x hx) (hode.v_lt_u hx)
    (hode.ρPos_pos hx) (hode.ρNeg_pos hx)

/-- Sublevel cap implication `K(x) ≤ β → 1 < δ(x)` for the mixed-sign regime when `β < γ - α`. -/
theorem one_lt_lowerPairDelta_of_le_mixed_cap (hode : IsLowerPairOdeOn U u v ρPos ρNeg)
    (hα : 0 < α) (hγ : 0 < γ) (hβ : β < γ - α)
    (hmix : ∀ x ∈ U, v x < 1 ∧ 1 < u x ∧ ρPos x = α * (u x - 1) ∧ ρNeg x = γ * (1 - v x)) :
    ∀ x ∈ U, lowerPairK u v ρPos ρNeg x ≤ β → 1 < lowerPairDelta u v ρPos ρNeg x := by
  intro x hx hKx; obtain ⟨hv1, hu1, hρP, hρN⟩ := hmix x hx
  exact (lowerPairK_lt_sub_iff_one_lt_lowerPairDelta (hode.v_pos hx) hv1 hu1 hα hγ hρP hρN).mp
    (hKx.trans_lt hβ)

end Regimes

/-! ### 5. Superlevel order-connectedness and three-piece fold bounds -/

section SubintervalMonotonicity
variable {U : Set ℝ} {u v ρPos ρNeg B : ℝ → ℝ} {β : ℝ}

private lemma isOpen_superlevel_lowerPairK (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg) :
    IsOpen { x ∈ U | β < lowerPairK u v ρPos ρNeg x } :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨hxU, hxK⟩ ↦ Filter.inter_mem (hU.mem_nhds hxU)
    ((differentiableAt_lowerPairK hode hxU).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hxK))

private lemma no_interior_min_lowerPairK (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg)
    (hβ : ∀ x ∈ U, lowerPairK u v ρPos ρNeg x ≤ β → 1 < lowerPairDelta u v ρPos ρNeg x)
    {a b z : ℝ} (habU : Icc a b ⊆ U) (hz : z ∈ Icc a b) (hzβ : lowerPairK u v ρPos ρNeg z ≤ β)
    (hza : lowerPairK u v ρPos ρNeg z < lowerPairK u v ρPos ρNeg a)
    (hzb : lowerPairK u v ρPos ρNeg z < lowerPairK u v ρPos ρNeg b) : False := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨z, hz⟩
    ((continuousOn_lowerPairK hode).mono habU)
  have hx₀_z : lowerPairK u v ρPos ρNeg x₀ ≤ lowerPairK u v ρPos ρNeg z := hx₀_min hz
  have hx₀_ne_a : x₀ ≠ a := fun h ↦ by subst h; linarith
  have hx₀_ne_b : x₀ ≠ b := fun h ↦ by subst h; linarith
  have hx₀_Ioo : x₀ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne_a.symm, lt_of_le_of_ne hx₀_mem.2 hx₀_ne_b⟩
  have hx₀_U : x₀ ∈ U := habU hx₀_mem
  exact not_isLocalMin_lowerPairK hU hode hx₀_U (hβ x₀ hx₀_U (hx₀_z.trans hzβ))
    (hx₀_min.isLocalMin (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2))

private lemma lowerPairK_le_on_leftPiece (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg) {x : ℝ}
    (hx : x ∈ { z ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → z ≤ y }) :
    lowerPairK u v ρPos ρNeg x ≤ β := by
  by_contra! hgt
  obtain ⟨a, b, hx_ab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_superlevel_lowerPairK (β := β) hU hode).mem_nhds ⟨hx.1, hgt⟩)
  obtain ⟨hyU, hyK⟩ := hab (show (a + x) / 2 ∈ Ioo a b from
    ⟨by linarith [hx_ab.1], by linarith [hx_ab.1, hx_ab.2]⟩)
  linarith [hx.2 ((a + x) / 2) hyU hyK, hx_ab.1]

private lemma lowerPairK_le_on_rightPiece (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg) {x : ℝ}
    (hx : x ∈ { z ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → y ≤ z }) :
    lowerPairK u v ρPos ρNeg x ≤ β := by
  by_contra! hgt
  obtain ⟨a, b, hx_ab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_superlevel_lowerPairK (β := β) hU hode).mem_nhds ⟨hx.1, hgt⟩)
  obtain ⟨hyU, hyK⟩ := hab (show (x + b) / 2 ∈ Ioo a b from
    ⟨by linarith [hx_ab.1, hx_ab.2], by linarith [hx_ab.2]⟩)
  linarith [hx.2 ((x + b) / 2) hyU hyK, hx_ab.2]

/-- On any order-connected subset `J ⊆ U` where `K(x) ≤ β`, a differentiable fold curve `B` whose
derivative sign matches `K - β` is strictly decreasing. -/
theorem strictAntiOn_of_lowerPairK_le (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg)
    (hβ : ∀ x ∈ U, lowerPairK u v ρPos ρNeg x ≤ β → 1 < lowerPairDelta u v ρPos ρNeg x)
    (hB : ∀ x ∈ U, DifferentiableAt ℝ B x ∧
      (0 < deriv B x ↔ β < lowerPairK u v ρPos ρNeg x) ∧
      (deriv B x = 0 ↔ lowerPairK u v ρPos ρNeg x = β) ∧
      (deriv B x < 0 ↔ lowerPairK u v ρPos ρNeg x < β))
    {J : Set ℝ} [J.OrdConnected] (hJU : J ⊆ U)
    (hJK : ∀ x ∈ J, lowerPairK u v ρPos ρNeg x ≤ β) :
    StrictAntiOn B J := by
  have hanti : AntitoneOn B J := antitoneOn_of_deriv_nonpos
    (convex_iff_ordConnected.mpr ‹J.OrdConnected›)
    (fun x hx ↦ (hB x (hJU hx)).1.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hB x (hJU (interior_subset hx))).1.differentiableWithinAt) fun x hx ↦ by
      have hxJ : x ∈ J := interior_subset hx
      rcases lt_or_eq_of_le (hJK x hxJ) with hlt | heq
      · exact ((hB x (hJU hxJ)).2.2.2.mpr hlt).le
      · exact ((hB x (hJU hxJ)).2.2.1.mpr heq).le
  intro c hc d hd hcd
  refine lt_of_le_of_ne (hanti hc hd hcd.le) fun h_eq ↦ ?_
  have hIcc_J : Icc c d ⊆ J := OrdConnected.out ‹J.OrdConnected› hc hd
  have hconst_B : ∀ x ∈ Ioo c d, B x = B c := fun x hx ↦ by
    have hxJ : x ∈ J := hIcc_J ⟨hx.1.le, hx.2.le⟩
    linarith [hanti hc hxJ hx.1.le, hanti hxJ hd hx.2.le]
  have hconst_K : ∀ x ∈ Ioo c d, lowerPairK u v ρPos ρNeg x = β := fun x hx ↦ by
    have hBeq : B =ᶠ[𝓝 x] fun _ ↦ B c := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hconst_B y hy
    exact (hB x (hJU (hIcc_J ⟨hx.1.le, hx.2.le⟩))).2.2.1.mp
      (((hasDerivAt_const x (B c)).congr_of_eventuallyEq hBeq).deriv)
  let m : ℝ := (c + d) / 2
  have hm_Ioo : m ∈ Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_U : m ∈ U := hJU (hIcc_J ⟨hm_Ioo.1.le, hm_Ioo.2.le⟩)
  have hm_K : lowerPairK u v ρPos ρNeg m = β := hconst_K m hm_Ioo
  have hm_min : IsLocalMin (lowerPairK u v ρPos ρNeg) m := by
    filter_upwards [Ioo_mem_nhds hm_Ioo.1 hm_Ioo.2] with y hy; rw [hm_K, hconst_K y hy]
  exact not_isLocalMin_lowerPairK hU hode hm_U (hβ m hm_U hm_K.le) hm_min

/-- On any order-connected subset `J ⊆ U` whose interior lies in `{β < K}`, `B` is strictly
increasing. -/
theorem strictMonoOn_of_lt_lowerPairK_interior
    (hB : ∀ x ∈ U, DifferentiableAt ℝ B x ∧
      (0 < deriv B x ↔ β < lowerPairK u v ρPos ρNeg x) ∧
      (deriv B x = 0 ↔ lowerPairK u v ρPos ρNeg x = β) ∧
      (deriv B x < 0 ↔ lowerPairK u v ρPos ρNeg x < β))
    {J : Set ℝ} [J.OrdConnected] (hJU : J ⊆ U)
    (hJK : ∀ x ∈ interior J, β < lowerPairK u v ρPos ρNeg x) :
    StrictMonoOn B J :=
  strictMonoOn_of_deriv_pos (convex_iff_ordConnected.mpr ‹J.OrdConnected›)
    (fun x hx ↦ (hB x (hJU hx)).1.continuousAt.continuousWithinAt)
    fun x hx ↦ (hB x (hJU (interior_subset hx))).2.1.mpr (hJK x hx)

/-- On any closed interval `[a, b] ⊆ U` with `(a, b) ⊆ {β < K}`, `B` is strictly increasing. -/
theorem strictMonoOn_Icc_of_lt_lowerPairK {a b : ℝ}
    (hB : ∀ x ∈ U, DifferentiableAt ℝ B x ∧
      (0 < deriv B x ↔ β < lowerPairK u v ρPos ρNeg x) ∧
      (deriv B x = 0 ↔ lowerPairK u v ρPos ρNeg x = β) ∧
      (deriv B x < 0 ↔ lowerPairK u v ρPos ρNeg x < β))
    (habU : Icc a b ⊆ U) (habK : ∀ x ∈ Ioo a b, β < lowerPairK u v ρPos ρNeg x) :
    StrictMonoOn B (Icc a b) := by
  refine strictMonoOn_of_lt_lowerPairK_interior hB habU fun x hx ↦ ?_
  rw [interior_Icc] at hx; exact habK x hx

end SubintervalMonotonicity

section SuperlevelAndFoldBounds
variable {U : Set ℝ} [U.OrdConnected] {u v ρPos ρNeg B : ℝ → ℝ} {β α γ : ℝ}

/-- On an open order-connected domain `U`, if `K(x) ≤ β` forces `1 < δ(x)` throughout `U`, then the
strict superlevel set `{x ∈ U | β < K(x)}` is order-connected (an interval). -/
theorem ordConnected_superlevel_lowerPairK (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg)
    (hβ : ∀ x ∈ U, lowerPairK u v ρPos ρNeg x ≤ β → 1 < lowerPairDelta u v ρPos ρNeg x) :
    Set.OrdConnected { x ∈ U | β < lowerPairK u v ρPos ρNeg x } := by
  rw [ordConnected_iff]; intro a ha b hb _ z hz
  have hIcc_U : Icc a b ⊆ U := OrdConnected.out ‹U.OrdConnected› ha.1 hb.1
  refine ⟨hIcc_U hz, ?_⟩; by_contra! hle
  exact no_interior_min_lowerPairK hU hode hβ hIcc_U hz hle (hle.trans_lt ha.2) (hle.trans_lt hb.2)

/-- In the all-positive coordinate regime `1 < v` on an open order-connected `U`, every strict
superlevel set `{x ∈ U | β < K(x)}` is order-connected. -/
theorem ordConnected_superlevel_lowerPairK_of_one_lt_v (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hv1 : ∀ x ∈ U, 1 < v x) :
    Set.OrdConnected { x ∈ U | β < lowerPairK u v ρPos ρNeg x } :=
  ordConnected_superlevel_lowerPairK hU hode fun x hx _ ↦
    one_lt_lowerPairDelta_on_of_one_lt_v hode hv1 x hx

/-- In the mixed-sign coordinate regime on an open order-connected `U`, every strict superlevel set
`{x ∈ U | β < K(x)}` with `β < γ - α` is order-connected. -/
theorem ordConnected_superlevel_lowerPairK_of_mixed_sign (hU : IsOpen U)
    (hode : IsLowerPairOdeOn U u v ρPos ρNeg) (hα : 0 < α) (hγ : 0 < γ) (hβ : β < γ - α)
    (hmix : ∀ x ∈ U, v x < 1 ∧ 1 < u x ∧ ρPos x = α * (u x - 1) ∧ ρNeg x = γ * (1 - v x)) :
    Set.OrdConnected { x ∈ U | β < lowerPairK u v ρPos ρNeg x } :=
  ordConnected_superlevel_lowerPairK hU hode
    (one_lt_lowerPairDelta_of_le_mixed_cap hode hα hγ hβ hmix)

private lemma mem_three_pieces (hU : IsOpen U) (hode : IsLowerPairOdeOn U u v ρPos ρNeg)
    (hβ : ∀ x ∈ U, lowerPairK u v ρPos ρNeg x ≤ β → 1 < lowerPairDelta u v ρPos ρNeg x)
    {x : ℝ} (hx : x ∈ U) :
    x ∈ { z ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → z ≤ y } ∨
      x ∈ { z ∈ U | β < lowerPairK u v ρPos ρNeg z } ∨
      x ∈ { z ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → y ≤ z } := by
  by_cases hL : ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → x ≤ y
  · exact Or.inl ⟨hx, hL⟩
  · by_cases hR : ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → y ≤ x
    · exact Or.inr (Or.inr ⟨hx, hR⟩)
    · push Not at hL hR
      obtain ⟨y₁, hy₁U, hy₁K, hy₁x⟩ := hL; obtain ⟨y₂, hy₂U, hy₂K, hxy₂⟩ := hR
      exact Or.inr (Or.inl (OrdConnected.out (ordConnected_superlevel_lowerPairK hU hode hβ)
        ⟨hy₁U, hy₁K⟩ ⟨hy₂U, hy₂K⟩ ⟨hy₁x.le, hxy₂.le⟩))

section FoldCurvePieces
variable (hU : IsOpen U) (hode : IsLowerPairOdeOn U u v ρPos ρNeg)
  (hβ : ∀ x ∈ U, lowerPairK u v ρPos ρNeg x ≤ β → 1 < lowerPairDelta u v ρPos ρNeg x)
  (hB : ∀ x ∈ U, DifferentiableAt ℝ B x ∧
    (0 < deriv B x ↔ β < lowerPairK u v ρPos ρNeg x) ∧
    (deriv B x = 0 ↔ lowerPairK u v ρPos ρNeg x = β) ∧
    (deriv B x < 0 ↔ lowerPairK u v ρPos ρNeg x < β))
include hU hode hβ hB

/-- On the superlevel interval `{x ∈ U | β < K(x)}`, the fold curve `B` is strictly increasing. -/
theorem strictMonoOn_superlevel_lowerPairK :
    StrictMonoOn B { x ∈ U | β < lowerPairK u v ρPos ρNeg x } := by
  have hord := ordConnected_superlevel_lowerPairK hU hode hβ
  exact strictMonoOn_of_lt_lowerPairK_interior hB (fun _ hx ↦ hx.1)
    fun _ hx ↦ (interior_subset hx).2

private lemma strictAntiOn_leftPiece :
    StrictAntiOn B { x ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → x ≤ y } := by
  have hord : Set.OrdConnected { x ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → x ≤ y } :=
    ordConnected_iff.mpr fun _ ha _ hb _ _ hz ↦
      ⟨OrdConnected.out ‹U.OrdConnected› ha.1 hb.1 hz, fun y hyU hyK ↦ hz.2.trans (hb.2 y hyU hyK)⟩
  exact strictAntiOn_of_lowerPairK_le hU hode hβ hB (fun _ hx ↦ hx.1)
    fun _ hx ↦ lowerPairK_le_on_leftPiece hU hode hx

private lemma strictAntiOn_rightPiece :
    StrictAntiOn B { x ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → y ≤ x } := by
  have hord : Set.OrdConnected { x ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → y ≤ x } :=
    ordConnected_iff.mpr fun _ ha _ hb _ _ hz ↦
      ⟨OrdConnected.out ‹U.OrdConnected› ha.1 hb.1 hz, fun y hyU hyK ↦ (ha.2 y hyU hyK).trans hz.1⟩
  exact strictAntiOn_of_lowerPairK_le hU hode hβ hB (fun _ hx ↦ hx.1)
    fun _ hx ↦ lowerPairK_le_on_rightPiece hU hode hx

/-- Every horizontal level `η : ℝ` meets the fold curve `B` at most three times in `U`. -/
theorem finite_and_ncard_le_three_eq (η : ℝ) :
    { x ∈ U | B x = η }.Finite ∧ { x ∈ U | B x = η }.ncard ≤ 3 := by
  let L := { x ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → x ≤ y }
  let S := { x ∈ U | β < lowerPairK u v ρPos ρNeg x }
  let R := { x ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → y ≤ x }
  have hL_sub : { x ∈ L | B x = η }.Subsingleton := fun _ hx₁ _ hx₂ ↦
    (strictAntiOn_leftPiece hU hode hβ hB).injOn hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)
  have hS_sub : { x ∈ S | B x = η }.Subsingleton := fun _ hx₁ _ hx₂ ↦
    (strictMonoOn_superlevel_lowerPairK hU hode hβ hB).injOn hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)
  have hR_sub : { x ∈ R | B x = η }.Subsingleton := fun _ hx₁ _ hx₂ ↦
    (strictAntiOn_rightPiece hU hode hβ hB).injOn hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)
  have hcov : { x ∈ U | B x = η } ⊆
      ({ x ∈ L | B x = η } ∪ { x ∈ S | B x = η }) ∪ { x ∈ R | B x = η } := fun x ⟨hxU, hxB⟩ ↦ by
    rcases mem_three_pieces hU hode hβ hxU with hxL | hxS | hxR
    · exact Or.inl (Or.inl ⟨hxL, hxB⟩)
    · exact Or.inl (Or.inr ⟨hxS, hxB⟩)
    · exact Or.inr ⟨hxR, hxB⟩
  have hL_fin := hL_sub.finite; have hS_fin := hS_sub.finite; have hR_fin := hR_sub.finite
  have hunion_fin := (hL_fin.union hS_fin).union hR_fin
  refine ⟨hunion_fin.subset hcov, ?_⟩
  have h1 := ncard_le_ncard hcov hunion_fin
  have h2 := ncard_union_le ({ x ∈ L | B x = η } ∪ { x ∈ S | B x = η }) { x ∈ R | B x = η }
  have h3 := ncard_union_le { x ∈ L | B x = η } { x ∈ S | B x = η }
  have hcL := (ncard_le_one hL_fin).mpr hL_sub
  have hcS := (ncard_le_one hS_fin).mpr hS_sub
  have hcR := (ncard_le_one hR_fin).mpr hR_sub
  omega

/-- If `B x = η` has three solutions `z₁ < z₂ < z₃` in `U`, then `z₃` lies strictly to the right of
`{x ∈ U | β < K(x)}`, and every `x ∈ U` with `z₃ ≤ x` satisfies `K(x) < β` and `deriv B x < 0`. -/
theorem lowerPairK_lt_and_deriv_neg_of_three_solutions {η z₁ z₂ z₃ : ℝ}
    (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) (hz₃ : z₃ ∈ U) (h₁₂ : z₁ < z₂) (h₂₃ : z₂ < z₃)
    (hBz₁ : B z₁ = η) (hBz₂ : B z₂ = η) (hBz₃ : B z₃ = η) :
    (∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → y < z₃) ∧
      ∀ x ∈ U, z₃ ≤ x → lowerPairK u v ρPos ρNeg x < β ∧ deriv B x < 0 := by
  let L := { x ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → x ≤ y }
  let S := { x ∈ U | β < lowerPairK u v ρPos ρNeg x }
  let R := { x ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → y ≤ x }
  have hL_anti := strictAntiOn_leftPiece hU hode hβ hB
  have hS_mono := strictMonoOn_superlevel_lowerPairK hU hode hβ hB
  have hR_anti := strictAntiOn_rightPiece hU hode hβ hB
  have hLS_lt : ∀ a ∈ L, ∀ b ∈ S, a < b := fun a ha b hb ↦
    lt_of_le_of_ne (ha.2 b hb.1 hb.2) fun h ↦ by
      subst h; linarith [lowerPairK_le_on_leftPiece hU hode ha, hb.2]
  have hSR_lt : ∀ b ∈ S, ∀ c ∈ R, b < c := fun b hb c hc ↦
    lt_of_le_of_ne (hc.2 b hb.1 hb.2) fun h ↦ by
      subst h; linarith [lowerPairK_le_on_rightPiece hU hode hc, hb.2]
  have hS_ne : S.Nonempty := by
    by_contra hS_emp
    have hUL : ∀ x ∈ U, x ∈ L := fun x hxU ↦ ⟨hxU, fun y hyU hyK ↦ (hS_emp ⟨y, hyU, hyK⟩).elim⟩
    exact h₁₂.ne (hL_anti.injOn (hUL z₁ hz₁) (hUL z₂ hz₂) (hBz₁.trans hBz₂.symm))
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hz₂_not_L : z₂ ∉ L := fun hz₂L ↦ by
    rcases mem_three_pieces hU hode hβ hz₁ with hz₁L | hz₁S | hz₁R
    · exact h₁₂.ne (hL_anti.injOn hz₁L hz₂L (hBz₁.trans hBz₂.symm))
    · linarith [hLS_lt z₂ hz₂L z₁ hz₁S]
    · linarith [hLS_lt z₂ hz₂L s₀ hs₀, hSR_lt s₀ hs₀ z₁ hz₁R]
  have hz₂_not_R : z₂ ∉ R := fun hz₂R ↦ by
    rcases mem_three_pieces hU hode hβ hz₃ with hz₃L | hz₃S | hz₃R
    · linarith [hLS_lt z₃ hz₃L s₀ hs₀, hSR_lt s₀ hs₀ z₂ hz₂R]
    · linarith [hSR_lt z₃ hz₃S z₂ hz₂R]
    · exact h₂₃.ne (hR_anti.injOn hz₂R hz₃R (hBz₂.trans hBz₃.symm))
  have hz₂S : z₂ ∈ S := (mem_three_pieces hU hode hβ hz₂).elim
    (fun h ↦ (hz₂_not_L h).elim) (fun h ↦ h.elim id fun hR ↦ (hz₂_not_R hR).elim)
  have hz₃R : z₃ ∈ R := by
    rcases mem_three_pieces hU hode hβ hz₃ with hz₃L | hz₃S | hz₃R
    · linarith [hLS_lt z₃ hz₃L z₂ hz₂S]
    · exact absurd (hS_mono.injOn hz₂S hz₃S (hBz₂.trans hBz₃.symm)) h₂₃.ne
    · exact hz₃R
  refine ⟨fun y hyU hyK ↦ hSR_lt y ⟨hyU, hyK⟩ z₃ hz₃R, fun x hxU hzx ↦ ?_⟩
  obtain ⟨a, b, hz₂_ab, hab_S⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_superlevel_lowerPairK (β := β) hU hode).mem_nhds hz₂S)
  let w : ℝ := (z₂ + min b z₃) / 2
  have hm_gt : z₂ < min b z₃ := lt_min hz₂_ab.2 h₂₃
  have hw_gt : z₂ < w := by dsimp [w]; linarith
  have hwz₃ : w < z₃ := by have := min_le_right b z₃; dsimp [w]; linarith
  have hw_lt_b : w < b := by have := min_le_left b z₃; dsimp [w]; linarith
  have hwS : w ∈ S := hab_S ⟨hz₂_ab.1.trans hw_gt, hw_lt_b⟩
  have hBw : η < B w := hBz₂ ▸ hS_mono hz₂S hwS hw_gt
  have hex_m : ∃ m ∈ Ioo w z₃, lowerPairK u v ρPos ρNeg m < β := by
    by_contra! hall_ge
    have hIcc_U : Icc w z₃ ⊆ U := OrdConnected.out ‹U.OrdConnected› hwS.1 hz₃
    have hmono : MonotoneOn B (Icc w z₃) := monotoneOn_of_deriv_nonneg (convex_Icc w z₃)
      (fun y hy ↦ (hB y (hIcc_U hy)).1.continuousAt.continuousWithinAt)
      (fun y hy ↦ (hB y (hIcc_U (interior_subset hy))).1.differentiableWithinAt) fun y hy ↦ by
        rw [interior_Icc] at hy; have hyU : y ∈ U := hIcc_U ⟨hy.1.le, hy.2.le⟩
        rcases lt_or_eq_of_le (hall_ge y hy) with hgt | heq
        · exact ((hB y hyU).2.1.mpr hgt).le
        · exact ((hB y hyU).2.2.1.mpr heq.symm).ge
    linarith [hmono (left_mem_Icc.mpr hwz₃.le) (right_mem_Icc.mpr hwz₃.le) hwz₃.le]
  obtain ⟨m, hm_Ioo, hmK⟩ := hex_m
  have hKx_lt : lowerPairK u v ρPos ρNeg x < β := by
    by_contra! hKx_ge
    exact no_interior_min_lowerPairK hU hode hβ (OrdConnected.out ‹U.OrdConnected› hwS.1 hxU)
      ⟨hm_Ioo.1.le, hm_Ioo.2.le.trans hzx⟩ hmK.le (hmK.trans hwS.2) (hmK.trans_le hKx_ge)
  exact ⟨hKx_lt, (hB x hxU).2.2.2.mpr hKx_lt⟩

/-- Three-solution placement lemma: if `B` takes the value `η` at three points `z₁ < z₂ < z₃` in
`U`, then `z₃` satisfies `K(z₃) < β` and lies strictly to the right of `{y ∈ U | β < K(y)}`. -/
theorem mem_right_piece_of_three_solutions {η z₁ z₂ z₃ : ℝ}
    (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) (hz₃ : z₃ ∈ U) (h₁₂ : z₁ < z₂) (h₂₃ : z₂ < z₃)
    (hBz₁ : B z₁ = η) (hBz₂ : B z₂ = η) (hBz₃ : B z₃ = η) :
    z₃ ∈ { x ∈ U | lowerPairK u v ρPos ρNeg x < β ∧
      ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → y < x } := by
  obtain ⟨hleft, hright⟩ := lowerPairK_lt_and_deriv_neg_of_three_solutions hU hode hβ hB
    hz₁ hz₂ hz₃ h₁₂ h₂₃ hBz₁ hBz₂ hBz₃
  exact ⟨hz₃, (hright z₃ hz₃ le_rfl).1, hleft⟩

end FoldCurvePieces
end SuperlevelAndFoldBounds

section TerminalUniqueness
variable {lamMin β η : ℝ} {u v ρPos ρNeg B : ℝ → ℝ}

/-- Terminal superlevel uniqueness: on `U = (lamMin, 0)`, if `B(x) → +∞` as `x ↓ lamMin`,
`B(x) → 0` as `x ↑ 0`, `K < β` somewhere in `U`, and `K > β` near `0⁻`, then every nonnegative
horizontal level `η ≥ 0` meets `B` at a unique point of `(lamMin, 0)`. -/
theorem existsUnique_mem_Ioo_eq_of_terminal_superlevel
    (hode : IsLowerPairOdeOn (Ioo lamMin 0) u v ρPos ρNeg)
    (hβ : ∀ x ∈ Ioo lamMin 0,
      lowerPairK u v ρPos ρNeg x ≤ β → 1 < lowerPairDelta u v ρPos ρNeg x)
    (hB : ∀ x ∈ Ioo lamMin 0, DifferentiableAt ℝ B x ∧
      (0 < deriv B x ↔ β < lowerPairK u v ρPos ρNeg x) ∧
      (deriv B x = 0 ↔ lowerPairK u v ρPos ρNeg x = β) ∧
      (deriv B x < 0 ↔ lowerPairK u v ρPos ρNeg x < β))
    (hB_left : Tendsto B (𝓝[>] lamMin) atTop)
    (hB_right : Tendsto B (𝓝[<] (0 : ℝ)) (𝓝 0))
    (hK_lt : ∃ x ∈ Ioo lamMin 0, lowerPairK u v ρPos ρNeg x < β)
    (hK_gt : ∃ δ > 0, ∀ x ∈ Ioo (-δ) 0 ∩ Ioo lamMin 0, β < lowerPairK u v ρPos ρNeg x)
    (hη : 0 ≤ η) :
    ∃! x ∈ Ioo lamMin 0, B x = η := by
  let U : Set ℝ := Ioo lamMin 0
  have hU_open : IsOpen U := isOpen_Ioo
  let S : Set ℝ := { x ∈ U | β < lowerPairK u v ρPos ρNeg x }
  let L : Set ℝ := { x ∈ U | ∀ y ∈ U, β < lowerPairK u v ρPos ρNeg y → x ≤ y }
  have hS_ord : S.OrdConnected := ordConnected_superlevel_lowerPairK hU_open hode hβ
  have hS_mono : StrictMonoOn B S := strictMonoOn_superlevel_lowerPairK hU_open hode hβ hB
  have hL_anti : StrictAntiOn B L := strictAntiOn_leftPiece hU_open hode hβ hB
  obtain ⟨x₀, hx₀U, hx₀K⟩ := hK_lt; obtain ⟨δ, hδ_pos, hδK⟩ := hK_gt
  let d : ℝ := max lamMin (-δ)
  have hd_neg : d < 0 := max_lt (hx₀U.1.trans hx₀U.2) (by linarith)
  have hIoo_S : Ioo d 0 ⊆ S := fun x hx ↦
    ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩,
      hδK x ⟨⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩,
        ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩⟩⟩
  have hS_ne : S.Nonempty := ⟨d / 2, hIoo_S ⟨by linarith, by linarith⟩⟩
  have hU_LS : ∀ x ∈ U, x ∈ L ∨ x ∈ S := fun x hxU ↦ by
    rcases mem_three_pieces hU_open hode hβ hxU with hxL | hxS | hxR
    · exact Or.inl hxL
    · exact Or.inr hxS
    · exfalso
      have hm : max d x < 0 := max_lt hd_neg hxU.2
      have h1 := le_max_left d x; have h2 := le_max_right d x
      have hyS : max d x / 2 ∈ S := hIoo_S ⟨by linarith, by linarith⟩
      linarith [hxR.2 (max d x / 2) hyS.1 hyS.2]
  have hBS_neg : ∀ y ∈ S, B y < 0 := fun y hyS ↦ by
    have hy_neg : y < 0 := hyS.1.2
    have hIco_S : Ico y 0 ⊆ S := fun z hz ↦ by
      have hm : max z d < 0 := max_lt hz.2 hd_neg
      have h1 := le_max_left z d; have h2 := le_max_right z d
      have hwS : max z d / 2 ∈ S := hIoo_S ⟨by linarith, by linarith⟩
      exact OrdConnected.out hS_ord hyS hwS ⟨hz.1, by linarith⟩
    let y₁ : ℝ := y / 2
    have hy₁_gt : y < y₁ := by dsimp [y₁]; linarith
    have hy₁_neg : y₁ < 0 := by dsimp [y₁]; linarith
    have hy₁S : y₁ ∈ S := hIco_S ⟨hy₁_gt.le, hy₁_neg⟩
    have hBy_lt : B y < B y₁ := hS_mono hyS hy₁S hy₁_gt
    by_contra! hBy_nonneg
    have hmem : {z | B z < B y₁} ∩ Ioo y₁ 0 ∈ 𝓝[<] (0 : ℝ) :=
      Filter.inter_mem (hB_right.eventually (Iio_mem_nhds (lt_of_le_of_lt hBy_nonneg hBy_lt)))
        (Ioo_mem_nhdsLT hy₁_neg)
    obtain ⟨z, hz_lt, hz_Ioo⟩ := (nhdsLT_neBot (0 : ℝ)).nonempty_of_mem hmem
    exact absurd (hS_mono hy₁S (hIco_S ⟨(hy₁_gt.trans hz_Ioo.1).le, hz_Ioo.2⟩) hz_Ioo.1)
      (not_lt_of_ge (le_of_lt hz_lt))
  have hx₀L : x₀ ∈ L := (hU_LS x₀ hx₀U).resolve_right fun hx₀S ↦ by linarith [hx₀S.2]
  have hS_bdd : BddBelow S := ⟨x₀, fun y hy ↦ hx₀L.2 y hy.1 hy.2⟩
  let c : ℝ := sInf S
  obtain ⟨y₀, hy₀S⟩ := hS_ne
  have hcU : c ∈ U := ⟨lt_of_lt_of_le hx₀U.1 (le_csInf ⟨y₀, hy₀S⟩ fun y hy ↦ hx₀L.2 y hy.1 hy.2),
    lt_of_le_of_lt (csInf_le hS_bdd hy₀S) hy₀S.1.2⟩
  have hBc_nonpos : B c ≤ 0 := by
    by_contra! hBc_pos
    obtain ⟨a, b, hc_ab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hB c hcU).1.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hBc_pos))
    obtain ⟨y, hyS, hy_lt⟩ := (csInf_lt_iff hS_bdd ⟨y₀, hy₀S⟩).mp hc_ab.2
    have hBy_pos : 0 < B y := hab ⟨lt_of_lt_of_le hc_ab.1 (csInf_le hS_bdd hyS), hy_lt⟩
    linarith [hBS_neg y hyS]
  obtain ⟨a, ha_ge, ha_Ioo⟩ := (nhdsGT_neBot lamMin).nonempty_of_mem
    (Filter.inter_mem (hB_left.eventually (eventually_ge_atTop η)) (Ioo_mem_nhdsGT hcU.1))
  have hIcc_U : Icc a c ⊆ U := fun z hz ↦ ⟨lt_of_lt_of_le ha_Ioo.1 hz.1, lt_of_le_of_lt hz.2 hcU.2⟩
  obtain ⟨x_sol, hx_Icc, hx_eq⟩ := intermediate_value_Icc' ha_Ioo.2.le
    (fun z hz ↦ (hB z (hIcc_U hz)).1.continuousAt.continuousWithinAt) ⟨hBc_nonpos.trans hη, ha_ge⟩
  refine ⟨x_sol, ⟨hIcc_U hx_Icc, hx_eq⟩, fun z ⟨hzU, hz_eq⟩ ↦ ?_⟩
  have hxL : x_sol ∈ L := (hU_LS x_sol (hIcc_U hx_Icc)).resolve_right fun h ↦ by
    linarith [hBS_neg x_sol h]
  have hzL : z ∈ L := (hU_LS z hzU).resolve_right fun h ↦ by linarith [hBS_neg z h]
  exact hL_anti.injOn hzL hxL (hz_eq.trans hx_eq.symm)

end TerminalUniqueness

end Papers.arxiv_2610_15369
