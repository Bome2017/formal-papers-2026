module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "One-Parameter
   Family of Elliptic Sine-Gordon Equations", arXiv:2604.01663 (v1),
   https://arxiv.org/abs/2604.01663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2604_01663.Potential
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic (Power-Law) Kink Solution at Modulus `m = 1/2`

Formalizes Section III.B (`m = 1/2`) of Khare and Saxena (`arXiv:2604.01663v1`), establishing:

* the quadrature primitive `G(u) = -√((2 - u) / u)` for `∫ du / (u √(2u - u²)) = x` on `(0, 2)`
  and its algebraic inversion `u = 2 / (1 + x²)` (Eqs. (30)–(31));
* the smooth algebraic kink `φ_K(x) = F(2 arctan x, √(1/2))` and antikink `-φ_K(x)` satisfying
  `cn(φ_K(x), √(1/2)) = (1 - x²) / (1 + x²)` (Eq. (32)), connecting `-2 K(√(1/2))` at
  `x → -∞` to `+2 K(√(1/2))` at `x → +∞` with the power-law tail `2 K(√(1/2)) - φ_K(x) ≤ 2 / x`
  and `x (2 K(√(1/2)) - φ_K(x)) → 2` as `x → +∞`;
* the exact derivative `φ_K'(x) = 2 / √(1 + x⁴)`, the self-dual Bogomol'nyi equation
  `φ_K'(x) = √(2 (1 + V(φ_K(x), 1/2)))`, and the static elliptic sine-Gordon field equation
  `φ_K''(x) = V'(φ_K(x), 1/2)` for both `φ_K` and `-φ_K`;
* the linear stability potential `V(x) = V''(φ_K(x), 1/2) = -6 x² (1 - x⁴) / (1 + x⁴)²`
  (repaired Eq. (33)) and the nodeless translational zero mode
  `η₀(x) = 1 / √(1 + x⁴) = φ_K'(x) / 2` (Eq. (34)) solving `-η₀''(x) + V(x) η₀(x) = 0`
  (Eq. (26)).

## Main declarations

* `Papers.arxiv_2604_01663.quadratureHalfPrimitive`: primitive `-√((2 - u) / u)` for
  Eq. (30).
* `Papers.arxiv_2604_01663.kinkHalf` and `Papers.arxiv_2604_01663.antikinkHalf`: smooth
  power-law kink and antikink at `m = 1/2`.
* `Papers.arxiv_2604_01663.jacobiCn_kinkHalf`: identity
  `cn(φ_K(x), √(1/2)) = (1 - x²) / (1 + x²)` (Eq. (32)).
* `Papers.arxiv_2604_01663.hasDerivAt_kinkHalf`,
  `Papers.arxiv_2604_01663.deriv_kinkHalf_eq_sqrt`, and
  `Papers.arxiv_2604_01663.deriv_deriv_kinkHalf_eq_ellipticPotentialDeriv`: derivative,
  self-dual equation, and static field equation at `m = 1/2`.
* `Papers.arxiv_2604_01663.kinkHalfStabPotential`, `Papers.arxiv_2604_01663.kinkHalfZeroMode`,
  `Papers.arxiv_2604_01663.kinkHalfStabPotential_eq`, and
  `Papers.arxiv_2604_01663.kinkHalfZeroMode_stability_eq`: stability potential and zero mode.

## Source correspondence

* Section III.B, Equations (26) and (30)–(34) in `sghg4.tex` (`arXiv:2604.01663v1`). See
  `README.md#formalization-notes` for details on the repaired Eq. (33).
-/

public section

namespace Papers.arxiv_2604_01663

open Filter Real Set TauCeti.Real
open scoped Topology

private theorem half_modulus_sq : (√(1 / 2 : ℝ)) ^ 2 = 1 / 2 :=
  sq_sqrt (by norm_num)

private theorem half_modulus_sq_lt_one : (√(1 / 2 : ℝ)) ^ 2 < 1 := by
  rw [half_modulus_sq]
  norm_num

/-! ### Quadrature Integral and Algebraic Inversion (Eqs. (30)–(31)) -/

/-- Quadrature primitive `G(u) = -√((2 - u) / u)` for `∫ du / (u √(2u - u²))` on `(0, 2)`
(Eq. (30)). -/
@[expose] noncomputable def quadratureHalfPrimitive (u : ℝ) : ℝ :=
  -√((2 - u) / u)

theorem quadratureHalfPrimitive_def (u : ℝ) :
    quadratureHalfPrimitive u = -√((2 - u) / u) :=
  rfl

/-- Derivative `G'(u) = 1 / (u √(2u - u²))` for `0 < u < 2` (Eq. (30)). -/
theorem hasDerivAt_quadratureHalfPrimitive {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    HasDerivAt quadratureHalfPrimitive (1 / (u * √(2 * u - u ^ 2))) u := by
  have hq_pos : 0 < (2 - u) / u := div_pos (by linarith) hu0
  have hq : HasDerivAt (fun v ↦ (2 - v) / v) (-2 / u ^ 2) u := by
    refine (((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).div (hasDerivAt_id u)
      hu0.ne').congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    field_simp
    ring
  have hsqrt : HasDerivAt quadratureHalfPrimitive (-((-2 / u ^ 2) / (2 * √((2 - u) / u)))) u :=
    (hq.sqrt hq_pos.ne').neg
  refine hsqrt.congr_deriv ?_
  have hsq : u * √((2 - u) / u) = √(2 * u - u ^ 2) := by
    calc u * √((2 - u) / u) = √(u ^ 2) * √((2 - u) / u) := by rw [sqrt_sq hu0.le]
      _ = √(u ^ 2 * ((2 - u) / u)) := (sqrt_mul (sq_nonneg u) _).symm
      _ = √(2 * u - u ^ 2) := by
        congr 1
        field_simp
  have hsq_pos : 0 < √((2 - u) / u) := sqrt_pos.2 hq_pos
  calc -((-2 / u ^ 2) / (2 * √((2 - u) / u)))
      = 1 / (u * (u * √((2 - u) / u))) := by field_simp
    _ = 1 / (u * √(2 * u - u ^ 2)) := by rw [hsq]

/-- On `(0, 2)`, `G(u) = x` holds if and only if `x < 0` and `u = 2 / (1 + x²)` (Eq. (31)). -/
theorem quadratureHalfPrimitive_eq_iff {u x : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    quadratureHalfPrimitive u = x ↔ x < 0 ∧ u = 2 / (1 + x ^ 2) := by
  have hq_pos : 0 < (2 - u) / u := div_pos (by linarith) hu0
  constructor
  · rintro rfl
    rw [quadratureHalfPrimitive_def]
    refine ⟨neg_lt_zero.2 (sqrt_pos.2 hq_pos), ?_⟩
    rw [neg_sq, sq_sqrt hq_pos.le]
    field_simp
    ring
  · rintro ⟨hx, rfl⟩
    rw [quadratureHalfPrimitive_def]
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have hquot : (2 - 2 / (1 + x ^ 2)) / (2 / (1 + x ^ 2)) = x ^ 2 := by
      field_simp
      ring
    rw [hquot, sqrt_sq_eq_abs, abs_of_neg hx, neg_neg]

/-- Solving `G(u) = x` on `(0, 2)` yields `u = 2 / (1 + x²)` (Eq. (31)). -/
theorem eq_two_div_one_add_sq_of_quadratureHalfPrimitive_eq {u x : ℝ}
    (hu0 : 0 < u) (hu2 : u < 2) (hx : quadratureHalfPrimitive u = x) :
    u = 2 / (1 + x ^ 2) :=
  ((quadratureHalfPrimitive_eq_iff hu0 hu2).1 hx).2

/-- Direct evaluation `G(2 / (1 + x²)) = -|x|` for all `x : ℝ`. -/
theorem quadratureHalfPrimitive_two_div_one_add_sq (x : ℝ) :
    quadratureHalfPrimitive (2 / (1 + x ^ 2)) = -|x| := by
  rw [quadratureHalfPrimitive_def]
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hquot : (2 - 2 / (1 + x ^ 2)) / (2 / (1 + x ^ 2)) = x ^ 2 := by
    field_simp
    ring
  rw [hquot, sqrt_sq_eq_abs]

/-! ### Power-Law Kink and Antikink at `m = 1/2` (Eq. (32)) -/

/-- Smooth algebraic (power-law) kink profile `φ_K(x) = F(2 arctan x, √(1/2))` at `m = 1/2`. -/
@[expose] noncomputable def kinkHalf (x : ℝ) : ℝ :=
  legendreF (2 * arctan x) (√(1 / 2))

/-- Smooth algebraic antikink profile `-φ_K(x)` at `m = 1/2`. -/
@[expose] noncomputable def antikinkHalf (x : ℝ) : ℝ :=
  -kinkHalf x

theorem kinkHalf_def (x : ℝ) :
    kinkHalf x = legendreF (2 * arctan x) (√(1 / 2)) :=
  rfl

theorem antikinkHalf_def (x : ℝ) :
    antikinkHalf x = -kinkHalf x :=
  rfl

/-- Exact Jacobi `cn` profile `cn(φ_K(x), √(1/2)) = (1 - x²) / (1 + x²)` (Eq. (32)). -/
theorem jacobiCn_kinkHalf (x : ℝ) :
    jacobiCn (√(1 / 2)) (kinkHalf x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  rw [kinkHalf_def, jacobiCn_def, jacobiAm_legendreF half_modulus_sq_lt_one,
    cos_two_mul', cos_sq_arctan, sin_sq_arctan]
  ring

/-- Relation `1 + cn(φ_K(x), √(1/2)) = 2 / (1 + x²)` (Eq. (31)). -/
theorem one_add_jacobiCn_kinkHalf (x : ℝ) :
    1 + jacobiCn (√(1 / 2)) (kinkHalf x) = 2 / (1 + x ^ 2) := by
  rw [jacobiCn_kinkHalf]
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Exact Jacobi `sn` profile `sn(φ_K(x), √(1/2)) = 2 x / (1 + x²)`. -/
theorem jacobiSn_kinkHalf (x : ℝ) :
    jacobiSn (√(1 / 2)) (kinkHalf x) = 2 * x / (1 + x ^ 2) := by
  rw [kinkHalf_def, jacobiSn_def, jacobiAm_legendreF half_modulus_sq_lt_one,
    sin_two_mul, sin_arctan, cos_arctan]
  have h1x : 0 < 1 + x ^ 2 := by positivity
  calc 2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2))
      = 2 * x / (√(1 + x ^ 2) * √(1 + x ^ 2)) := by ring
    _ = 2 * x / (1 + x ^ 2) := by rw [mul_self_sqrt h1x.le]

/-- Exact Jacobi `dn` profile `dn(φ_K(x), √(1/2)) = √(1 + x⁴) / (1 + x²)`. -/
theorem jacobiDn_kinkHalf (x : ℝ) :
    jacobiDn (√(1 / 2)) (kinkHalf x) = √(1 + x ^ 4) / (1 + x ^ 2) := by
  have hpos1 : 0 < jacobiDn (√(1 / 2)) (kinkHalf x) :=
    jacobiDn_pos half_modulus_sq_lt_one _
  have hpos2 : 0 < √(1 + x ^ 4) / (1 + x ^ 2) := by positivity
  refine (sq_eq_sq₀ hpos1.le hpos2.le).1 ?_
  rw [jacobiDn_sq half_modulus_sq_lt_one.le, half_modulus_sq, jacobiSn_kinkHalf, div_pow, div_pow,
    sq_sqrt (by positivity)]
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Exact Jacobi `cn` profile of the antikink: `cn(-φ_K(x), √(1/2)) = (1 - x²) / (1 + x²)`. -/
theorem jacobiCn_antikinkHalf (x : ℝ) :
    jacobiCn (√(1 / 2)) (antikinkHalf x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  rw [antikinkHalf_def, jacobiCn_neg, jacobiCn_kinkHalf]

/-- Exact Jacobi `sn` profile of the antikink: `sn(-φ_K(x), √(1/2)) = -2 x / (1 + x²)`. -/
theorem jacobiSn_antikinkHalf (x : ℝ) :
    jacobiSn (√(1 / 2)) (antikinkHalf x) = -(2 * x / (1 + x ^ 2)) := by
  rw [antikinkHalf_def, jacobiSn_neg, jacobiSn_kinkHalf]

/-- Exact Jacobi `dn` profile of the antikink: `dn(-φ_K(x), √(1/2)) = √(1 + x⁴) / (1 + x²)`. -/
theorem jacobiDn_antikinkHalf (x : ℝ) :
    jacobiDn (√(1 / 2)) (antikinkHalf x) = √(1 + x ^ 4) / (1 + x ^ 2) := by
  rw [antikinkHalf_def, jacobiDn_neg, jacobiDn_kinkHalf]

/-! ### Symmetry, Bounds, and Power-Law Asymptotics -/

@[simp]
theorem kinkHalf_zero : kinkHalf 0 = 0 := by
  simp [kinkHalf_def]

@[simp]
theorem kinkHalf_neg (x : ℝ) : kinkHalf (-x) = -kinkHalf x := by
  simp [kinkHalf_def]

@[simp]
theorem antikinkHalf_zero : antikinkHalf 0 = 0 := by
  simp [antikinkHalf_def]

@[simp]
theorem antikinkHalf_neg (x : ℝ) : antikinkHalf (-x) = -antikinkHalf x := by
  simp [antikinkHalf_def]

theorem strictMono_kinkHalf : StrictMono kinkHalf := fun _ _ hxy ↦
  strictMono_legendreF half_modulus_sq_lt_one
    (mul_lt_mul_of_pos_left (arctan_strictMono hxy) two_pos)

private theorem legendreF_pi_half_modulus :
    legendreF π (√(1 / 2)) = 2 * legendreK (√(1 / 2)) := by
  have h := legendreF_add_pi half_modulus_sq_lt_one 0
  simpa using h

/-- Lower vacuum bound `-2 K(√(1/2)) < φ_K(x)`. -/
theorem neg_two_mul_legendreK_lt_kinkHalf (x : ℝ) :
    -(2 * legendreK (√(1 / 2))) < kinkHalf x := by
  rw [← legendreF_pi_half_modulus, ← legendreF_neg, kinkHalf_def]
  refine strictMono_legendreF half_modulus_sq_lt_one ?_
  linarith [neg_pi_div_two_lt_arctan x]

/-- Upper vacuum bound `φ_K(x) < 2 K(√(1/2))`. -/
theorem kinkHalf_lt_two_mul_legendreK (x : ℝ) :
    kinkHalf x < 2 * legendreK (√(1 / 2)) := by
  rw [← legendreF_pi_half_modulus, kinkHalf_def]
  refine strictMono_legendreF half_modulus_sq_lt_one ?_
  linarith [arctan_lt_pi_div_two x]

/-- Forward spatial limit `φ_K(x) → 2 K(√(1/2))` as `x → +∞`. -/
theorem tendsto_kinkHalf_atTop :
    Tendsto kinkHalf atTop (𝓝 (2 * legendreK (√(1 / 2)))) := by
  rw [← legendreF_pi_half_modulus]
  have h2atan : Tendsto (fun x : ℝ ↦ 2 * arctan x) atTop (𝓝 π) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (2 : ℝ)
  exact (continuous_legendreF half_modulus_sq_lt_one).continuousAt.tendsto.comp h2atan

/-- Backward spatial limit `φ_K(x) → -2 K(√(1/2))` as `x → -∞`. -/
theorem tendsto_kinkHalf_atBot :
    Tendsto kinkHalf atBot (𝓝 (-(2 * legendreK (√(1 / 2))))) := by
  have h : kinkHalf = fun x ↦ -kinkHalf (-x) := funext fun x ↦ by simp
  rw [h]
  exact (tendsto_kinkHalf_atTop.comp tendsto_neg_atBot_atTop).neg

/-- Forward spatial limit `-φ_K(x) → -2 K(√(1/2))` as `x → +∞`. -/
theorem tendsto_antikinkHalf_atTop :
    Tendsto antikinkHalf atTop (𝓝 (-(2 * legendreK (√(1 / 2))))) :=
  tendsto_kinkHalf_atTop.neg

/-- Backward spatial limit `-φ_K(x) → 2 K(√(1/2))` as `x → -∞`. -/
theorem tendsto_antikinkHalf_atBot :
    Tendsto antikinkHalf atBot (𝓝 (2 * legendreK (√(1 / 2)))) := by
  have hfun : antikinkHalf = fun x ↦ -kinkHalf x := rfl
  rw [hfun]
  simpa using tendsto_kinkHalf_atBot.neg

/-- Exact remainder formula `2 K(√(1/2)) - φ_K(x) = F(2 arctan(x⁻¹), √(1/2))` for `x > 0`. -/
theorem two_mul_legendreK_sub_kinkHalf_eq_legendreF {x : ℝ} (hx : 0 < x) :
    2 * legendreK (√(1 / 2)) - kinkHalf x = legendreF (2 * arctan x⁻¹) (√(1 / 2)) := by
  have hper := legendreF_add_pi half_modulus_sq_lt_one (-(2 * arctan x⁻¹))
  rw [legendreF_neg] at hper
  have hang : -(2 * arctan x⁻¹) + π = 2 * arctan x := by
    rw [arctan_inv_of_pos hx]
    ring
  rw [hang] at hper
  rw [kinkHalf_def]
  linarith

/-! ### Exact Derivatives, Self-Dual Equation, and Static Field Equation -/

/-- Exact first derivative `φ_K'(x) = 2 / √(1 + x⁴)`. -/
theorem hasDerivAt_kinkHalf (x : ℝ) :
    HasDerivAt kinkHalf (2 / √(1 + x ^ 4)) x := by
  have h2atan : HasDerivAt (fun y : ℝ ↦ 2 * arctan y) (2 * (1 / (1 + x ^ 2))) x :=
    (hasDerivAt_arctan x).const_mul 2
  have hF := (hasDerivAt_legendreF half_modulus_sq_lt_one (2 * arctan x)).comp x h2atan
  refine hF.congr_deriv ?_
  rw [legendreF_integrand_eq_inv_sqrt, half_modulus_sq, sin_two_mul, sin_arctan, cos_arctan]
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hsin_sq : (2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2))) ^ 2 =
      4 * x ^ 2 / (1 + x ^ 2) ^ 2 := by
    calc (2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2))) ^ 2
        = 4 * x ^ 2 / ((√(1 + x ^ 2) * √(1 + x ^ 2)) ^ 2) := by ring
      _ = 4 * x ^ 2 / (1 + x ^ 2) ^ 2 := by rw [mul_self_sqrt h1x.le]
  have hrad : 1 - (1 / 2 : ℝ) * (2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2))) ^ 2 =
      (1 + x ^ 4) / (1 + x ^ 2) ^ 2 := by
    rw [hsin_sq]
    field_simp
    ring
  rw [hrad, sqrt_div (by positivity), sqrt_sq h1x.le]
  have h4_pos : 0 < √(1 + x ^ 4) := by positivity
  field_simp

@[simp]
theorem deriv_kinkHalf (x : ℝ) : deriv kinkHalf x = 2 / √(1 + x ^ 4) :=
  (hasDerivAt_kinkHalf x).deriv

theorem differentiable_kinkHalf : Differentiable ℝ kinkHalf := fun x ↦
  (hasDerivAt_kinkHalf x).differentiableAt

/-- Algebraic (power-law) tail bound `2 K(√(1/2)) - φ_K(x) ≤ 2 / x` for all `x > 0`. -/
theorem two_mul_legendreK_sub_kinkHalf_le_two_div {x : ℝ} (hx : 0 < x) :
    2 * legendreK (√(1 / 2)) - kinkHalf x ≤ 2 / x := by
  let diff : ℝ → ℝ := fun y ↦ 2 / y - (2 * legendreK (√(1 / 2)) - kinkHalf y)
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt diff (-2 / y ^ 2 + 2 / √(1 + y ^ 4)) y := by
    intro y hy
    have hy0 : (y : ℝ) ≠ 0 := ne_of_gt hy
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 / z) (-2 / y ^ 2) y := by
      refine ((hasDerivAt_inv hy0).const_mul (2 : ℝ)).congr_deriv ?_
      field_simp
    have h2 : HasDerivAt (fun z : ℝ ↦ 2 * legendreK (√(1 / 2)) - kinkHalf z)
        (-(2 / √(1 + y ^ 4))) y :=
      (hasDerivAt_kinkHalf y).const_sub _
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hanti : AntitoneOn diff (Ioi (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
      (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : y ∈ Ioi (0 : ℝ) := interior_subset hy
    have hy_pos : 0 < y := hy'
    rw [(hderiv y hy').deriv, neg_div]
    have hlt : y ^ 2 < √(1 + y ^ 4) := by
      calc y ^ 2 = √((y ^ 2) ^ 2) := (sqrt_sq (sq_nonneg y)).symm
        _ = √(y ^ 4) := by ring_nf
        _ < √(1 + y ^ 4) := sqrt_lt_sqrt (by positivity) (by linarith)
    have hdiv : 2 / √(1 + y ^ 4) ≤ 2 / y ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hy_pos) hlt.le
    linarith
  have htend : Tendsto diff atTop (𝓝 0) := by
    have h2y : Tendsto (fun y : ℝ ↦ 2 / y) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    have hrem : Tendsto (fun y : ℝ ↦ 2 * legendreK (√(1 / 2)) - kinkHalf y) atTop (𝓝 0) := by
      simpa using tendsto_kinkHalf_atTop.const_sub (2 * legendreK (√(1 / 2)))
    simpa [diff] using h2y.sub hrem
  have hnonneg : 0 ≤ diff x := by
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop x] with y hyx
    exact hanti hx (lt_of_lt_of_le hx hyx) hyx
  dsimp [diff] at hnonneg
  linarith

/-- Exact power-law tail coefficient `lim_{x → +∞} x (2 K(√(1/2)) - φ_K(x)) = 2`. -/
theorem tendsto_mul_two_mul_legendreK_sub_kinkHalf_atTop :
    Tendsto (fun x ↦ x * (2 * legendreK (√(1 / 2)) - kinkHalf x)) atTop (𝓝 2) := by
  have hF0 : HasDerivAt (legendreF · (√(1 / 2))) 1 0 := by
    simpa using hasDerivAt_legendreF half_modulus_sq_lt_one 0
  have hF_slope : Tendsto (fun y : ℝ ↦ legendreF y (√(1 / 2)) / y) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp hF0).congr fun _ ↦ by simp [slope_def_field]
  have hatan0 : HasDerivAt arctan 1 0 := by
    simpa using hasDerivAt_arctan 0
  have hatan_slope : Tendsto (fun y : ℝ ↦ arctan y / y) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp hatan0).congr fun _ ↦ by simp [slope_def_field]
  have hinv_ne : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_ne_zero hx.ne'
  have h2atan_ne : Tendsto (fun x : ℝ ↦ 2 * arctan x⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun x : ℝ ↦ 2 * arctan x⁻¹) atTop (𝓝 (2 * arctan 0)) :=
        ((continuous_arctan.tendsto 0).comp tendsto_inv_atTop_zero).const_mul (2 : ℝ)
      simpa using h0
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_ne_zero two_ne_zero (arctan_pos.mpr (inv_pos.mpr hx)).ne'
  have hprod : Tendsto (fun x : ℝ ↦
      2 * (arctan x⁻¹ / x⁻¹) * (legendreF (2 * arctan x⁻¹) (√(1 / 2)) / (2 * arctan x⁻¹)))
      atTop (𝓝 2) := by
    have h1 := (hatan_slope.comp hinv_ne).const_mul (2 : ℝ)
    have h2 := hF_slope.comp h2atan_ne
    simpa using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [two_mul_legendreK_sub_kinkHalf_eq_legendreF hx]
  have hx0 : x ≠ 0 := hx.ne'
  have ha0 : arctan x⁻¹ ≠ 0 := (arctan_pos.mpr (inv_pos.mpr hx)).ne'
  field_simp

/-- Exact second derivative `φ_K''(x) = -4 x³ / ((1 + x⁴) √(1 + x⁴))`. -/
theorem hasDerivAt_deriv_kinkHalf (x : ℝ) :
    HasDerivAt (deriv kinkHalf) (-(4 * x ^ 3 / ((1 + x ^ 4) * √(1 + x ^ 4)))) x := by
  have hfun : deriv kinkHalf = fun y : ℝ ↦ 2 * (√(1 + y ^ 4))⁻¹ :=
    funext fun y ↦ by rw [deriv_kinkHalf, div_eq_mul_inv]
  rw [hfun]
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 4) (4 * x ^ 3) x := by
    simpa using ((hasDerivAt_pow 4 x).const_add (1 : ℝ))
  have hsq_pos : 0 < 1 + x ^ 4 := by positivity
  have hsqrt : HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 4)) (4 * x ^ 3 / (2 * √(1 + x ^ 4))) x :=
    hpoly.sqrt hsq_pos.ne'
  have hinv := (hsqrt.inv (sqrt_pos.2 hsq_pos).ne').const_mul (2 : ℝ)
  refine hinv.congr_deriv ?_
  have hsq : √(1 + x ^ 4) ^ 2 = 1 + x ^ 4 := sq_sqrt hsq_pos.le
  have hr_pos : 0 < √(1 + x ^ 4) := sqrt_pos.2 hsq_pos
  calc 2 * (-(4 * x ^ 3 / (2 * √(1 + x ^ 4))) / √(1 + x ^ 4) ^ 2)
      = -(4 * x ^ 3 / (√(1 + x ^ 4) ^ 2 * √(1 + x ^ 4))) := by field_simp
    _ = -(4 * x ^ 3 / ((1 + x ^ 4) * √(1 + x ^ 4))) := by rw [hsq]

theorem differentiable_deriv_kinkHalf : Differentiable ℝ (deriv kinkHalf) := fun x ↦
  (hasDerivAt_deriv_kinkHalf x).differentiableAt

/-- Potential evaluated along the `m = 1/2` kink: `V(φ_K(x), 1/2) = (1 - x⁴) / (1 + x⁴)`. -/
theorem ellipticPotential_half_kinkHalf (x : ℝ) :
    ellipticPotential (1 / 2) (kinkHalf x) = (1 - x ^ 4) / (1 + x ^ 4) := by
  rw [ellipticPotential_of_ne_one (by norm_num), jacobiCn_kinkHalf, jacobiDn_kinkHalf,
    div_pow, sq_sqrt (by positivity)]
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  have h1x4 : 1 + x ^ 4 ≠ 0 := by positivity
  field_simp
  ring

/-- First-order self-dual equation `φ_K'(x) = √(2 (1 + V(φ_K(x), 1/2)))` (Eq. (16)). -/
theorem deriv_kinkHalf_eq_sqrt (x : ℝ) :
    deriv kinkHalf x = √(2 * (1 + ellipticPotential (1 / 2) (kinkHalf x))) := by
  rw [deriv_kinkHalf, ellipticPotential_half_kinkHalf]
  have h1x4 : 1 + x ^ 4 ≠ 0 := by positivity
  have hval : 2 * (1 + (1 - x ^ 4) / (1 + x ^ 4)) = 4 / (1 + x ^ 4) := by
    field_simp
    ring
  rw [hval, sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- Static elliptic sine-Gordon field equation `φ_K''(x) = V'(φ_K(x), 1/2)` at `m = 1/2`. -/
theorem deriv_deriv_kinkHalf_eq_ellipticPotentialDeriv (x : ℝ) :
    deriv (deriv kinkHalf) x = ellipticPotentialDeriv (1 / 2) (kinkHalf x) := by
  rw [(hasDerivAt_deriv_kinkHalf x).deriv, ellipticPotentialDeriv_of_ne_one (by norm_num),
    jacobiSn_kinkHalf, jacobiDn_kinkHalf]
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have h1x4 : 0 < 1 + x ^ 4 := by positivity
  have hdn2 : (√(1 + x ^ 4) / (1 + x ^ 2)) ^ 2 = (1 + x ^ 4) / (1 + x ^ 2) ^ 2 := by
    rw [div_pow, sq_sqrt h1x4.le]
  have hdn3 : (√(1 + x ^ 4) / (1 + x ^ 2)) ^ 3 =
      ((1 + x ^ 4) * √(1 + x ^ 4)) / (1 + x ^ 2) ^ 3 := by
    rw [div_pow]
    have hnum3 : √(1 + x ^ 4) ^ 3 = (1 + x ^ 4) * √(1 + x ^ 4) := by
      calc √(1 + x ^ 4) ^ 3 = √(1 + x ^ 4) ^ 2 * √(1 + x ^ 4) := by ring
        _ = (1 + x ^ 4) * √(1 + x ^ 4) := by rw [sq_sqrt h1x4.le]
    rw [hnum3]
  rw [hdn2, hdn3]
  have hr_pos : 0 < √(1 + x ^ 4) := sqrt_pos.2 h1x4
  field_simp
  ring

theorem differentiable_antikinkHalf : Differentiable ℝ antikinkHalf :=
  differentiable_kinkHalf.neg

theorem differentiable_deriv_antikinkHalf : Differentiable ℝ (deriv antikinkHalf) := by
  have hd1 : deriv antikinkHalf = fun x ↦ -deriv kinkHalf x := by
    ext x
    exact ((differentiable_kinkHalf x).hasDerivAt.neg).deriv
  rw [hd1]
  exact differentiable_deriv_kinkHalf.neg

/-- Static elliptic sine-Gordon field equation `(-φ_K)''(x) = V'(-φ_K(x), 1/2)` at `m = 1/2`. -/
theorem deriv_deriv_antikinkHalf_eq_ellipticPotentialDeriv (x : ℝ) :
    deriv (deriv antikinkHalf) x = ellipticPotentialDeriv (1 / 2) (antikinkHalf x) := by
  have hd1 : deriv antikinkHalf = fun y ↦ -deriv kinkHalf y := by
    ext y
    exact ((differentiable_kinkHalf y).hasDerivAt.neg).deriv
  have hd2 : deriv (deriv antikinkHalf) x = -deriv (deriv kinkHalf) x := by
    rw [hd1]
    exact ((differentiable_deriv_kinkHalf x).hasDerivAt.neg).deriv
  rw [hd2, deriv_deriv_kinkHalf_eq_ellipticPotentialDeriv x,
    ellipticPotentialDeriv_of_ne_one (by norm_num),
    ellipticPotentialDeriv_of_ne_one (by norm_num), antikinkHalf_def,
    jacobiSn_neg, jacobiDn_neg]
  ring

/-! ### Stability Potential and Nodeless Zero Mode (Eq. (26), Eqs. (33)–(34)) -/

/-- Stability potential `V(x) = V''(φ_K(x), 1/2)` in the linear stability equation
`-η''(x) + V(x) η(x) = ω² η(x)` (Eqs. (26)–(27)). -/
@[expose] noncomputable def kinkHalfStabPotential (x : ℝ) : ℝ :=
  ellipticPotentialSecondDeriv (1 / 2) (kinkHalf x)

theorem kinkHalfStabPotential_def (x : ℝ) :
    kinkHalfStabPotential x = ellipticPotentialSecondDeriv (1 / 2) (kinkHalf x) :=
  rfl

/-- Exact closed form of the stability potential at `m = 1/2` (repaired Eq. (33)):
`V(x) = -6 x² (1 - x⁴) / (1 + x⁴)²`. -/
theorem kinkHalfStabPotential_eq (x : ℝ) :
    kinkHalfStabPotential x = -(6 * x ^ 2 * (1 - x ^ 4) / (1 + x ^ 4) ^ 2) := by
  rw [kinkHalfStabPotential_def, ellipticPotentialSecondDeriv_of_ne_one (by norm_num),
    jacobiCn_kinkHalf, jacobiDn_kinkHalf]
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have h1x4 : 0 < 1 + x ^ 4 := by positivity
  have hdn2 : (√(1 + x ^ 4) / (1 + x ^ 2)) ^ 2 = (1 + x ^ 4) / (1 + x ^ 2) ^ 2 := by
    rw [div_pow, sq_sqrt h1x4.le]
  have hdn4 : (√(1 + x ^ 4) / (1 + x ^ 2)) ^ 4 = (1 + x ^ 4) ^ 2 / (1 + x ^ 2) ^ 4 := by
    rw [div_pow]
    have hnum4 : √(1 + x ^ 4) ^ 4 = (1 + x ^ 4) ^ 2 := by
      calc √(1 + x ^ 4) ^ 4 = (√(1 + x ^ 4) ^ 2) ^ 2 := by ring
        _ = (1 + x ^ 4) ^ 2 := by rw [sq_sqrt h1x4.le]
    rw [hnum4]
  rw [hdn2, hdn4]
  field_simp
  ring

/-- Nodeless translational zero mode `η₀(x) = 1 / √(1 + x⁴) = φ_K'(x) / 2` (Eq. (34)). -/
@[expose] noncomputable def kinkHalfZeroMode (x : ℝ) : ℝ :=
  1 / √(1 + x ^ 4)

theorem kinkHalfZeroMode_def (x : ℝ) :
    kinkHalfZeroMode x = 1 / √(1 + x ^ 4) :=
  rfl

/-- Proportionality `η₀(x) = φ_K'(x) / 2` (Eq. (34)). -/
theorem kinkHalfZeroMode_eq_deriv_div_two (x : ℝ) :
    kinkHalfZeroMode x = deriv kinkHalf x / 2 := by
  rw [kinkHalfZeroMode_def, deriv_kinkHalf]
  ring

/-- The zero mode `η₀(x) = 1 / √(1 + x⁴)` is strictly positive everywhere (nodeless). -/
theorem kinkHalfZeroMode_pos (x : ℝ) : 0 < kinkHalfZeroMode x := by
  rw [kinkHalfZeroMode_def]
  positivity

/-- The zero mode vanishes as `x → +∞`. -/
theorem tendsto_kinkHalfZeroMode_atTop :
    Tendsto kinkHalfZeroMode atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ 4) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 4 ≠ 0)
  have h1x4 : Tendsto (fun x : ℝ ↦ 1 + x ^ 4) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 hpow
  have hsqrt : Tendsto (fun x : ℝ ↦ √(1 + x ^ 4)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 + x ^ 4) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1x4
    exact h1.congr fun x ↦ (sqrt_eq_rpow (1 + x ^ 4)).symm
  have hinv : Tendsto (fun x : ℝ ↦ (√(1 + x ^ 4))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  exact hinv.congr fun x ↦ (one_div _).symm

/-- The zero mode vanishes as `x → -∞`. -/
theorem tendsto_kinkHalfZeroMode_atBot :
    Tendsto kinkHalfZeroMode atBot (𝓝 0) := by
  have hfun : kinkHalfZeroMode = fun x ↦ kinkHalfZeroMode (-x) := funext fun x ↦ by
    simp only [kinkHalfZeroMode_def, show (-x) ^ 4 = x ^ 4 by ring]
  rw [hfun]
  exact tendsto_kinkHalfZeroMode_atTop.comp tendsto_neg_atBot_atTop

/-- Exact first derivative `η₀'(x) = -2 x³ / ((1 + x⁴) √(1 + x⁴))`. -/
theorem hasDerivAt_kinkHalfZeroMode (x : ℝ) :
    HasDerivAt kinkHalfZeroMode (-(2 * x ^ 3 / ((1 + x ^ 4) * √(1 + x ^ 4)))) x := by
  have hfun : kinkHalfZeroMode = fun y ↦ deriv kinkHalf y / 2 :=
    funext kinkHalfZeroMode_eq_deriv_div_two
  rw [hfun]
  refine ((hasDerivAt_deriv_kinkHalf x).div_const 2).congr_deriv ?_
  ring

theorem differentiable_kinkHalfZeroMode : Differentiable ℝ kinkHalfZeroMode := fun x ↦
  (hasDerivAt_kinkHalfZeroMode x).differentiableAt

/-- Exact second derivative `η₀''(x) = -6 x² (1 - x⁴) / ((1 + x⁴)² √(1 + x⁴))`. -/
theorem hasDerivAt_deriv_kinkHalfZeroMode (x : ℝ) :
    HasDerivAt (deriv kinkHalfZeroMode)
      (-(6 * x ^ 2 * (1 - x ^ 4) / ((1 + x ^ 4) ^ 2 * √(1 + x ^ 4)))) x := by
  have hfun : deriv kinkHalfZeroMode =
      fun y : ℝ ↦ -(2 * y ^ 3) / ((1 + y ^ 4) * √(1 + y ^ 4)) :=
    funext fun y ↦ by rw [(hasDerivAt_kinkHalfZeroMode y).deriv]; ring
  rw [hfun]
  have hnum : HasDerivAt (fun y : ℝ ↦ -(2 * y ^ 3)) (-(6 * x ^ 2)) x := by
    refine (((hasDerivAt_pow 3 x).const_mul (2 : ℝ)).neg).congr_deriv ?_
    ring
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 4) (4 * x ^ 3) x := by
    simpa using ((hasDerivAt_pow 4 x).const_add (1 : ℝ))
  have hsq_pos : 0 < 1 + x ^ 4 := by positivity
  have hr_pos : 0 < √(1 + x ^ 4) := sqrt_pos.2 hsq_pos
  have hden : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 4) * √(1 + y ^ 4))
      (4 * x ^ 3 * √(1 + x ^ 4) + (1 + x ^ 4) * (4 * x ^ 3 / (2 * √(1 + x ^ 4)))) x :=
    hpoly.mul (hpoly.sqrt hsq_pos.ne')
  refine (hnum.div hden (mul_ne_zero hsq_pos.ne' hr_pos.ne')).congr_deriv ?_
  have hsq : √(1 + x ^ 4) ^ 2 = 1 + x ^ 4 := sq_sqrt hsq_pos.le
  have hnum_id : -(6 * x ^ 2) * ((1 + x ^ 4) * √(1 + x ^ 4)) -
      -(2 * x ^ 3) *
        (4 * x ^ 3 * √(1 + x ^ 4) + (1 + x ^ 4) * (4 * x ^ 3 / (2 * √(1 + x ^ 4)))) =
      -(6 * x ^ 2 * (1 - x ^ 4)) * √(1 + x ^ 4) := by
    field_simp
    rw [hsq]
    ring
  rw [hnum_id, mul_pow, hsq]
  field_simp
  rw [hsq]

theorem differentiable_deriv_kinkHalfZeroMode :
    Differentiable ℝ (deriv kinkHalfZeroMode) := fun x ↦
  (hasDerivAt_deriv_kinkHalfZeroMode x).differentiableAt

/-- Zero-mode stability equation `-η₀''(x) + V(x) η₀(x) = 0` (`ω₀ = 0` in Eq. (26),
Eq. (34)). -/
theorem kinkHalfZeroMode_stability_eq (x : ℝ) :
    -deriv (deriv kinkHalfZeroMode) x + kinkHalfStabPotential x * kinkHalfZeroMode x = 0 := by
  rw [(hasDerivAt_deriv_kinkHalfZeroMode x).deriv, kinkHalfStabPotential_eq, kinkHalfZeroMode_def]
  have h1x4 : 0 < 1 + x ^ 4 := by positivity
  have hr_pos : 0 < √(1 + x ^ 4) := sqrt_pos.2 h1x4
  field_simp
  ring

end Papers.arxiv_2604_01663
