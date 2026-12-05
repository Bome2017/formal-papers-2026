module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "${}_5F_4$
   evaluations and a family of $\pi^2+\log^2$ identities", arXiv:2608.19276v1,
   https://arxiv.org/abs/2608.19276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Algebraic.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions and Algebraic Matching Identities

This module defines the basic integrals, hypergeometric series, fiber polynomials, matching
parameters, admissibility predicate, purity predicate, and root-parity counts for
`arXiv:2608.19276v1`.

## Main declarations

* `baseIntegral`, `quarticIntegral`, `criticalThreshold`, `baseSeriesTerm`, `hypergeom5F4`
* `fiberPoly`, `generalFiberPoly`, `fiberPolyC`, `generalFiberPolyC`
* `kappa`, `matchingCubic`, `cofactorSum`, `cofactorProd`, `matchingZ`, `cofactorDisc`,
  `cofactorRootLarge`, `cofactorRootSmall`, `quadForm`, `AdmissibleMember`
* `IsPureValue`, `oddParityCount`, `leftoverPairs`

## Source correspondence

* Section 1: equations `eq:base-integral`, `eq:series`, `eq:5F4` (`main.tex:49-74`)
* Section 2 (`sec:setup`): equations `eq:fiber`, `eq:matching`, `eq:z`, and Definition
  `def:admissible` (`main.tex:121-149`)
* Section 3 (`sec:proof`): equations `eq:Qdef`, `eq:Q` (`main.tex:299-308`)
* Section 5 (`sec:boundary`): Definition `def:pure`, equation `eq:leftover` (`main.tex:591-627`)

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_19276

open Polynomial

section IntegralsAndSeries

/-- Convergence threshold $z_c = (p + q)^{p + q} / (p^p q^q)$ of the Beta-type series
for the base $x^p (1 - x)^q$. -/
noncomputable def criticalThreshold (p q : ℕ) : ℝ :=
  ((p + q : ℝ) ^ (p + q)) / ((p : ℝ) ^ p * (q : ℝ) ^ q)

/-- Definitional expansion of `criticalThreshold`. -/
theorem criticalThreshold_def (p q : ℕ) :
    criticalThreshold p q = ((p + q : ℝ) ^ (p + q)) / ((p : ℝ) ^ p * (q : ℝ) ^ q) := by
  rfl

/-- The critical convergence threshold for $(p, q) = (1, 3)$ is $256 / 27$. -/
@[simp, grind =]
theorem criticalThreshold_one_three : criticalThreshold 1 3 = 256 / 27 := by
  rw [criticalThreshold_def]
  norm_num

/-- Positivity of `criticalThreshold p q` for positive integers `p` and `q`. -/
theorem criticalThreshold_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    0 < criticalThreshold p q := by
  rw [criticalThreshold_def]
  positivity

/-- The logarithmic Beta-type base integral $\int_0^1 \frac{\ln(1 - z x^p (1 - x)^q)}{x}\,dx$. -/
noncomputable def baseIntegral (p q : ℕ) (z : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.log (1 - z * x ^ p * (1 - x) ^ q) / x

/-- Definitional expansion of `baseIntegral`. -/
theorem baseIntegral_def (p q : ℕ) (z : ℝ) :
    baseIntegral p q z = ∫ x in (0 : ℝ)..1, Real.log (1 - z * x ^ p * (1 - x) ^ q) / x := by
  rfl

/-- The quartic specialization $\mathcal{I}(z) = \mathcal{I}_{1,3}(z)$. -/
noncomputable def quarticIntegral (z : ℝ) : ℝ :=
  baseIntegral 1 3 z

/-- Definitional expansion of `quarticIntegral`. -/
theorem quarticIntegral_def (z : ℝ) :
    quarticIntegral z = baseIntegral 1 3 z := by
  rfl

/-- Vanishing of `baseIntegral` at `z = 0`. -/
@[simp, grind =]
theorem baseIntegral_zero (p q : ℕ) : baseIntegral p q 0 = 0 := by
  simp [baseIntegral_def]

/-- Vanishing of `quarticIntegral` at `z = 0`. -/
@[simp, grind =]
theorem quarticIntegral_zero : quarticIntegral 0 = 0 := by
  simp [quarticIntegral_def]

/-- The $n$-th term $-\frac{(pn - 1)!(qn)!}{(sn)!}\frac{z^n}{n}$ (with $0$ at $n = 0$) of the
power-series expansion of `baseIntegral`. -/
noncomputable def baseSeriesTerm (p q : ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else -((((p * n - 1).factorial : ℝ) * ((q * n).factorial : ℝ)) /
    (((p + q) * n).factorial : ℝ)) * (z ^ n / (n : ℝ))

/-- Definitional expansion of `baseSeriesTerm`. -/
theorem baseSeriesTerm_def (p q : ℕ) (z : ℝ) (n : ℕ) :
    baseSeriesTerm p q z n =
      if n = 0 then 0
      else -((((p * n - 1).factorial : ℝ) * ((q * n).factorial : ℝ)) /
        (((p + q) * n).factorial : ℝ)) * (z ^ n / (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem baseSeriesTerm_zero (p q : ℕ) (z : ℝ) : baseSeriesTerm p q z 0 = 0 := by
  simp [baseSeriesTerm_def]

/-- Evaluation of `baseSeriesTerm` at positive index `n + 1`. -/
@[simp, grind =]
theorem baseSeriesTerm_succ (p q : ℕ) (z : ℝ) (n : ℕ) :
    baseSeriesTerm p q z (n + 1) =
      -((((p * (n + 1) - 1).factorial : ℝ) * ((q * (n + 1)).factorial : ℝ)) /
        (((p + q) * (n + 1)).factorial : ℝ)) * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  simp [baseSeriesTerm_def]

/-- The hypergeometric expression $-\frac{z}{4}\,{}_5F_4(1,1,1,\tfrac43,\tfrac53;
\tfrac54,\tfrac32,\tfrac74,2 \mid \tfrac{27z}{256})$. -/
noncomputable def hypergeom5F4 (z : ℝ) : ℝ :=
  -(z / 4) * Hypergeometric.generalized
    ![(1 : ℝ), 1, 1, 4 / 3, 5 / 3] ![5 / 4, 3 / 2, 7 / 4, 2] (27 * z / 256)

/-- Definitional expansion of `hypergeom5F4`. -/
theorem hypergeom5F4_def (z : ℝ) :
    hypergeom5F4 z = -(z / 4) * Hypergeometric.generalized
      ![(1 : ℝ), 1, 1, 4 / 3, 5 / 3] ![5 / 4, 3 / 2, 7 / 4, 2] (27 * z / 256) := by
  rfl

@[simp, grind =]
theorem hypergeom5F4_zero : hypergeom5F4 0 = 0 := by
  simp [hypergeom5F4_def]

end IntegralsAndSeries

section FiberPolynomials

/-- The monic quartic fiber polynomial $x^4 - 3x^3 + 3x^2 - x + z^{-1}$ over $\mathbb{R}$. -/
noncomputable def fiberPoly (z : ℝ) : ℝ[X] :=
  X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - X + C z⁻¹

/-- Definitional expansion of `fiberPoly`. -/
theorem fiberPoly_def (z : ℝ) :
    fiberPoly z = X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - X + C z⁻¹ := by
  rfl

/-- Evaluation of `fiberPoly`. -/
@[simp, grind =]
theorem fiberPoly_eval (z x : ℝ) :
    (fiberPoly z).eval x = x ^ 4 - 3 * x ^ 3 + 3 * x ^ 2 - x + z⁻¹ := by
  simp [fiberPoly_def]

/-- Root characterization `eq:fiber` (`main.tex:122`):
`(fiberPoly z).IsRoot x ↔ x * (1 - x) ^ 3 = z⁻¹`. -/
theorem fiberPoly_isRoot_iff (z x : ℝ) :
    (fiberPoly z).IsRoot x ↔ x * (1 - x) ^ 3 = z⁻¹ := by
  rw [IsRoot.def, fiberPoly_eval]
  constructor <;> intro h <;> linear_combination -h

/-- The general fiber polynomial $x^p (1 - x)^q - z^{-1}$ over $\mathbb{R}$. -/
noncomputable def generalFiberPoly (p q : ℕ) (z : ℝ) : ℝ[X] :=
  X ^ p * (1 - X) ^ q - C z⁻¹

/-- Definitional expansion of `generalFiberPoly`. -/
theorem generalFiberPoly_def (p q : ℕ) (z : ℝ) :
    generalFiberPoly p q z = X ^ p * (1 - X) ^ q - C z⁻¹ := by
  rfl

/-- Evaluation of `generalFiberPoly`. -/
@[simp, grind =]
theorem generalFiberPoly_eval (p q : ℕ) (z x : ℝ) :
    (generalFiberPoly p q z).eval x = x ^ p * (1 - x) ^ q - z⁻¹ := by
  simp [generalFiberPoly_def]

/-- Relation between `generalFiberPoly 1 3 z` and `fiberPoly z`. -/
theorem generalFiberPoly_one_three (z : ℝ) :
    generalFiberPoly 1 3 z = -fiberPoly z := by
  rw [generalFiberPoly_def, fiberPoly_def]
  ring

/-- The monic quartic fiber polynomial over $\mathbb{C}$. -/
noncomputable def fiberPolyC (z : ℂ) : ℂ[X] :=
  X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - X + C z⁻¹

/-- Definitional expansion of `fiberPolyC`. -/
theorem fiberPolyC_def (z : ℂ) :
    fiberPolyC z = X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - X + C z⁻¹ := by
  rfl

/-- Evaluation of `fiberPolyC`. -/
@[simp, grind =]
theorem fiberPolyC_eval (z x : ℂ) :
    (fiberPolyC z).eval x = x ^ 4 - 3 * x ^ 3 + 3 * x ^ 2 - x + z⁻¹ := by
  simp [fiberPolyC_def]

/-- The general fiber polynomial $x^p (1 - x)^q - z^{-1}$ over $\mathbb{C}$. -/
noncomputable def generalFiberPolyC (p q : ℕ) (z : ℂ) : ℂ[X] :=
  X ^ p * (1 - X) ^ q - C z⁻¹

/-- Definitional expansion of `generalFiberPolyC`. -/
theorem generalFiberPolyC_def (p q : ℕ) (z : ℂ) :
    generalFiberPolyC p q z = X ^ p * (1 - X) ^ q - C z⁻¹ := by
  rfl

/-- Evaluation of `generalFiberPolyC`. -/
@[simp, grind =]
theorem generalFiberPolyC_eval (p q : ℕ) (z x : ℂ) :
    (generalFiberPolyC p q z).eval x = x ^ p * (1 - x) ^ q - z⁻¹ := by
  simp [generalFiberPolyC_def]

/-- Mapping `fiberPoly z` from `ℝ[X]` to `ℂ[X]` yields `fiberPolyC (z : ℂ)`. -/
@[simp, grind =]
theorem fiberPoly_map_ofReal (z : ℝ) :
    (fiberPoly z).map Complex.ofRealHom = fiberPolyC (z : ℂ) := by
  simp [fiberPoly_def, fiberPolyC_def]

/-- Mapping `generalFiberPoly p q z` from `ℝ[X]` to `ℂ[X]` yields
`generalFiberPolyC p q (z : ℂ)`. -/
@[simp, grind =]
theorem generalFiberPoly_map_ofReal (p q : ℕ) (z : ℝ) :
    (generalFiberPoly p q z).map Complex.ofRealHom = generalFiberPolyC p q (z : ℂ) := by
  simp [generalFiberPoly_def, generalFiberPolyC_def]

end FiberPolynomials

section MatchingAndAdmissibility

/-- The trace coefficient $\kappa(\theta) = 2 \cos\theta$. -/
noncomputable def kappa (θ : ℝ) : ℝ := 2 * Real.cos θ

/-- Definitional expansion of `kappa`. -/
theorem kappa_def (θ : ℝ) : kappa θ = 2 * Real.cos θ := by
  rfl

/-- The matching cubic polynomial
$(\kappa^3 - 2\kappa) r^3 + 3(1 - \kappa^2) r^2 + 3\kappa r - 1$. -/
noncomputable def matchingCubic (κ : ℝ) : ℝ[X] :=
  C (κ ^ 3 - 2 * κ) * X ^ 3 + C (3 * (1 - κ ^ 2)) * X ^ 2 + C (3 * κ) * X - 1

/-- Definitional expansion of `matchingCubic`. -/
theorem matchingCubic_def (κ : ℝ) :
    matchingCubic κ =
      C (κ ^ 3 - 2 * κ) * X ^ 3 + C (3 * (1 - κ ^ 2)) * X ^ 2 + C (3 * κ) * X - 1 := by
  rfl

/-- Evaluation of `matchingCubic`. -/
@[simp, grind =]
theorem matchingCubic_eval (κ r : ℝ) :
    (matchingCubic κ).eval r =
      (κ ^ 3 - 2 * κ) * r ^ 3 + 3 * (1 - κ ^ 2) * r ^ 2 + 3 * κ * r - 1 := by
  simp [matchingCubic_def]

/-- The matching cubic never vanishes identically, since its constant term is `-1`. -/
theorem matchingCubic_ne_zero (κ : ℝ) : matchingCubic κ ≠ 0 := by
  intro h
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) h
  simp at hev

/-- The real cofactor sum $S = 3 - \kappa r$. -/
noncomputable def cofactorSum (θ r : ℝ) : ℝ := 3 - kappa θ * r

/-- Definitional expansion of `cofactorSum`. -/
theorem cofactorSum_def (θ r : ℝ) : cofactorSum θ r = 3 - kappa θ * r := by
  rfl

/-- The real cofactor product $P = 3 - r^2 - 3\kappa r + \kappa^2 r^2$. -/
noncomputable def cofactorProd (θ r : ℝ) : ℝ :=
  3 - r ^ 2 - 3 * kappa θ * r + (kappa θ) ^ 2 * r ^ 2

/-- Definitional expansion of `cofactorProd`. -/
theorem cofactorProd_def (θ r : ℝ) :
    cofactorProd θ r = 3 - r ^ 2 - 3 * kappa θ * r + (kappa θ) ^ 2 * r ^ 2 := by
  rfl

/-- The forced quadratic factor $x^2 - \kappa r x + r^2$. -/
noncomputable def forcedFactorPoly (θ r : ℝ) : ℝ[X] :=
  X ^ 2 - C (kappa θ * r) * X + C (r ^ 2)

/-- Definitional expansion of `forcedFactorPoly`. -/
theorem forcedFactorPoly_def (θ r : ℝ) :
    forcedFactorPoly θ r = X ^ 2 - C (kappa θ * r) * X + C (r ^ 2) := by
  rfl

/-- The real quadratic cofactor $x^2 - S x + P$. -/
noncomputable def cofactorPoly (θ r : ℝ) : ℝ[X] :=
  X ^ 2 - C (cofactorSum θ r) * X + C (cofactorProd θ r)

/-- Definitional expansion of `cofactorPoly`. -/
theorem cofactorPoly_def (θ r : ℝ) :
    cofactorPoly θ r = X ^ 2 - C (cofactorSum θ r) * X + C (cofactorProd θ r) := by
  rfl

/-- The matched parameter $z = 1 / (P r^2)$. -/
noncomputable def matchingZ (θ r : ℝ) : ℝ := (cofactorProd θ r * r ^ 2)⁻¹

/-- Definitional expansion of `matchingZ`. -/
theorem matchingZ_def (θ r : ℝ) : matchingZ θ r = (cofactorProd θ r * r ^ 2)⁻¹ := by
  rfl

/-- Discriminant $S^2 - 4P$ of the quadratic cofactor. -/
noncomputable def cofactorDisc (θ r : ℝ) : ℝ := (cofactorSum θ r) ^ 2 - 4 * cofactorProd θ r

/-- Definitional expansion of `cofactorDisc`. -/
theorem cofactorDisc_def (θ r : ℝ) :
    cofactorDisc θ r = (cofactorSum θ r) ^ 2 - 4 * cofactorProd θ r := by
  rfl

/-- The larger real root $a = \tfrac{1}{2}(S + \sqrt{S^2 - 4P})$ of the quadratic cofactor. -/
noncomputable def cofactorRootLarge (θ r : ℝ) : ℝ :=
  (cofactorSum θ r + Real.sqrt (cofactorDisc θ r)) / 2

/-- Definitional expansion of `cofactorRootLarge`. -/
theorem cofactorRootLarge_def (θ r : ℝ) :
    cofactorRootLarge θ r = (cofactorSum θ r + Real.sqrt (cofactorDisc θ r)) / 2 := by
  rfl

/-- The smaller real root $b = \tfrac{1}{2}(S - \sqrt{S^2 - 4P})$ of the quadratic cofactor. -/
noncomputable def cofactorRootSmall (θ r : ℝ) : ℝ :=
  (cofactorSum θ r - Real.sqrt (cofactorDisc θ r)) / 2

/-- Definitional expansion of `cofactorRootSmall`. -/
theorem cofactorRootSmall_def (θ r : ℝ) :
    cofactorRootSmall θ r = (cofactorSum θ r - Real.sqrt (cofactorDisc θ r)) / 2 := by
  rfl

/-- The universal rational quadratic form
$Q(L_a, L_b, L_r) = \tfrac12 L_a^2 + \tfrac12 L_b^2 + \tfrac23 L_r^2
- \tfrac13 L_a L_b - \tfrac23 L_a L_r - \tfrac23 L_b L_r$. -/
noncomputable def quadForm (La Lb Lr : ℝ) : ℝ :=
  (1 / 2 : ℝ) * La ^ 2 + (1 / 2 : ℝ) * Lb ^ 2 + (2 / 3 : ℝ) * Lr ^ 2 -
    (1 / 3 : ℝ) * La * Lb - (2 / 3 : ℝ) * La * Lr - (2 / 3 : ℝ) * Lb * Lr

/-- Definitional expansion of `quadForm`. -/
theorem quadForm_def (La Lb Lr : ℝ) :
    quadForm La Lb Lr =
      (1 / 2 : ℝ) * La ^ 2 + (1 / 2 : ℝ) * Lb ^ 2 + (2 / 3 : ℝ) * Lr ^ 2 -
        (1 / 3 : ℝ) * La * Lb - (2 / 3 : ℝ) * La * Lr - (2 / 3 : ℝ) * Lb * Lr := by
  rfl

/-- Polynomial collapse identity connecting the squared logarithmic terms to `quadForm`. -/
theorem quadForm_eq_collapse_sum (La Lb Lr : ℝ) :
    (3 / 8 : ℝ) * (((-3 * La + Lb + 2 * Lr) / 3) ^ 2 +
      ((La - 3 * Lb + 2 * Lr) / 3) ^ 2 + 2 * ((La + Lb - 2 * Lr) / 3) ^ 2) =
      quadForm La Lb Lr := by
  rw [quadForm_def]
  ring

/-- Factored display of `quadForm` matching the main evaluation theorem. -/
theorem quadForm_eq_main_rhs (La Lb Lr : ℝ) :
    quadForm La Lb Lr =
      (1 / 2 : ℝ) * La ^ 2 + (1 / 2 : ℝ) * Lb ^ 2 + (2 / 3 : ℝ) * Lr ^ 2 -
        (1 / 3 : ℝ) * La * Lb - (2 / 3 : ℝ) * Lr * (La + Lb) := by
  rw [quadForm_def]
  ring

/-- Vieta sum of the two cofactor roots. -/
theorem cofactorRootLarge_add_cofactorRootSmall (θ r : ℝ) :
    cofactorRootLarge θ r + cofactorRootSmall θ r = cofactorSum θ r := by
  rw [cofactorRootLarge_def, cofactorRootSmall_def]
  ring

/-- Vieta product of the two cofactor roots when the discriminant is nonnegative. -/
theorem cofactorRootLarge_mul_cofactorRootSmall {θ r : ℝ} (hd : 0 ≤ cofactorDisc θ r) :
    cofactorRootLarge θ r * cofactorRootSmall θ r = cofactorProd θ r := by
  rw [cofactorRootLarge_def, cofactorRootSmall_def]
  have hsq : Real.sqrt (cofactorDisc θ r) ^ 2 = cofactorDisc θ r := Real.sq_sqrt hd
  rw [cofactorDisc_def] at hsq ⊢
  linear_combination -(1 / 4 : ℝ) * hsq

/-- Strict ordering $b < a$ whenever the cofactor discriminant is strictly positive. -/
theorem cofactorRootSmall_lt_cofactorRootLarge {θ r : ℝ} (hd : 0 < cofactorDisc θ r) :
    cofactorRootSmall θ r < cofactorRootLarge θ r := by
  rw [cofactorRootSmall_def, cofactorRootLarge_def]
  have hsqrt : 0 < Real.sqrt (cofactorDisc θ r) := Real.sqrt_pos.mpr hd
  linarith

/-- Factorization of `cofactorPoly θ r` over $\mathbb{R}$ when `0 ≤ cofactorDisc θ r`. -/
theorem cofactorPoly_eq_mul_of_nonneg {θ r : ℝ} (hd : 0 ≤ cofactorDisc θ r) :
    cofactorPoly θ r =
      (X - C (cofactorRootLarge θ r)) * (X - C (cofactorRootSmall θ r)) := by
  rw [cofactorPoly_def]
  have hsum := cofactorRootLarge_add_cofactorRootSmall θ r
  have hmul := cofactorRootLarge_mul_cofactorRootSmall hd
  have hX : (X - C (cofactorRootLarge θ r)) * (X - C (cofactorRootSmall θ r)) =
      X ^ 2 - C (cofactorRootLarge θ r + cofactorRootSmall θ r) * X +
        C (cofactorRootLarge θ r * cofactorRootSmall θ r) := by
    simp only [map_add, map_mul]
    ring
  rw [hX, hsum, hmul]

/-- The matching cubic relation equals $\kappa r P + r^2 S - 1$. -/
theorem matchingCubic_eval_eq (θ r : ℝ) :
    (matchingCubic (kappa θ)).eval r =
      kappa θ * r * cofactorProd θ r + r ^ 2 * cofactorSum θ r - 1 := by
  rw [matchingCubic_eval, cofactorProd_def, cofactorSum_def]
  ring

/-- For an angle $\theta \in (0, \pi)$ and positive root $r$ of the matching cubic,
the cofactor product $P$ is automatically nonzero. -/
theorem cofactorProd_ne_zero_of_isRoot {θ r : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hr : 0 < r) (hroot : (matchingCubic (kappa θ)).IsRoot r) :
    cofactorProd θ r ≠ 0 := by
  intro hP
  have hm : kappa θ * r * cofactorProd θ r + r ^ 2 * cofactorSum θ r - 1 = 0 := by
    rw [← matchingCubic_eval_eq]
    exact hroot
  rw [hP, mul_zero, zero_add, cofactorSum_def] at hm
  have hkr : kappa θ * r = 3 - (r ^ 2)⁻¹ := by
    have h1 : r ^ 2 * (3 - kappa θ * r) = 1 := by linarith
    have h2 : 3 - kappa θ * r = (r ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right h1
    linarith
  have hP' : 3 - r ^ 2 - 3 * (kappa θ * r) + (kappa θ * r) ^ 2 = 0 := by
    have hP0 := hP
    rw [cofactorProd_def] at hP0
    linarith
  rw [hkr] at hP'
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hfac : (r ^ 2 - 1) ^ 3 = 0 := by
    have hmul : r ^ 4 * (3 - r ^ 2 - 3 * (3 - (r ^ 2)⁻¹) + (3 - (r ^ 2)⁻¹) ^ 2) = 0 := by
      rw [hP', mul_zero]
    field_simp [hr2] at hmul
    linarith
  have hr2_eq : r ^ 2 = 1 := by
    have h := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp hfac
    linarith
  have hr_eq : r = 1 := by nlinarith
  subst hr_eq
  norm_num at hkr
  have hcos : Real.cos θ = 1 := by
    rw [kappa_def] at hkr
    linarith
  have hcos_lt : Real.cos θ < 1 := by
    have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hθ0.le, hθπ.le⟩ hθ0
    simpa [Real.cos_zero] using h
  linarith

/-- Product of `forcedFactorPoly θ r` and `cofactorPoly θ r` under the matching equations. -/
theorem forcedFactorPoly_mul_cofactorPoly {θ r z : ℝ}
    (hroot : (matchingCubic (kappa θ)).IsRoot r) (hz : z = matchingZ θ r) :
    forcedFactorPoly θ r * cofactorPoly θ r = fiberPoly z := by
  have hm : kappa θ * r * cofactorProd θ r + r ^ 2 * cofactorSum θ r = 1 := by
    have h := matchingCubic_eval_eq θ r
    rw [hroot.eq_zero] at h
    linarith
  have hadd : cofactorSum θ r + kappa θ * r = 3 := by rw [cofactorSum_def]; ring
  have hmid : cofactorProd θ r + kappa θ * r * cofactorSum θ r + r ^ 2 = 3 := by
    rw [cofactorProd_def, cofactorSum_def]; ring
  have hzinv : r ^ 2 * cofactorProd θ r = z⁻¹ := by
    rw [hz, matchingZ_def, inv_inv, mul_comm]
  rw [forcedFactorPoly_def, cofactorPoly_def, fiberPoly_def]
  have hexp :
      (X ^ 2 - C (kappa θ * r) * X + C (r ^ 2)) *
          (X ^ 2 - C (cofactorSum θ r) * X + C (cofactorProd θ r)) =
        X ^ 4 - C (cofactorSum θ r + kappa θ * r) * X ^ 3 +
          C (cofactorProd θ r + kappa θ * r * cofactorSum θ r + r ^ 2) * X ^ 2 -
          C (kappa θ * r * cofactorProd θ r + r ^ 2 * cofactorSum θ r) * X +
          C (r ^ 2 * cofactorProd θ r) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp, hadd, hmid, hm, hzinv]
  simp only [map_ofNat, map_one, one_mul]

/-- Exact coefficient-matching characterization `eq:matching`--`eq:z` (`main.tex:134-141`):
`forcedFactorPoly θ r * (X ^ 2 - C S * X + C P) = fiberPoly z` if and only if
`S = cofactorSum θ r`, `P = cofactorProd θ r`, `r` is a root of `matchingCubic (kappa θ)`, and
`z⁻¹ = P * r ^ 2`. -/
theorem matching_equations_iff (θ r z S P : ℝ) :
    forcedFactorPoly θ r * (X ^ 2 - C S * X + C P) = fiberPoly z ↔
      S = cofactorSum θ r ∧ P = cofactorProd θ r ∧
        (matchingCubic (kappa θ)).IsRoot r ∧ z⁻¹ = P * r ^ 2 := by
  constructor
  · intro h
    have hexp :
        (X ^ 2 - C (kappa θ * r) * X + C (r ^ 2)) * (X ^ 2 - C S * X + C P) =
          X ^ 4 - C (S + kappa θ * r) * X ^ 3 +
            C (P + kappa θ * r * S + r ^ 2) * X ^ 2 -
            C (kappa θ * r * P + r ^ 2 * S) * X +
            C (r ^ 2 * P) := by
      simp only [map_add, map_mul]
      ring
    rw [forcedFactorPoly_def, hexp, fiberPoly_def] at h
    have h' :
        X ^ 4 - C (S + kappa θ * r) * X ^ 3 + C (P + kappa θ * r * S + r ^ 2) * X ^ 2 -
            C (kappa θ * r * P + r ^ 2 * S) * X + C (r ^ 2 * P) =
          X ^ 4 - C 3 * X ^ 3 + C 3 * X ^ 2 - X + C z⁻¹ := by
      simpa only [map_ofNat] using h
    have hc3 := congrArg (fun p : ℝ[X] ↦ p.coeff 3) h'
    have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h'
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h'
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h'
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X,
      coeff_C] at hc3 hc2 hc1 hc0
    norm_num at hc3 hc2 hc1 hc0
    have hS' : S = 3 - kappa θ * r := by linarith
    have hS : S = cofactorSum θ r := by rw [cofactorSum_def, hS']
    have hP : P = cofactorProd θ r := by
      rw [cofactorProd_def]
      linear_combination hc2 - kappa θ * r * hS'
    have hroot : (matchingCubic (kappa θ)).IsRoot r := by
      rw [IsRoot.def, matchingCubic_eval_eq, ← hS, ← hP]
      linarith
    exact ⟨hS, hP, hroot, by linarith⟩
  · rintro ⟨rfl, rfl, hroot, hzinv⟩
    have hz : z = matchingZ θ r := by
      rw [matchingZ_def, ← hzinv, inv_inv]
    simpa [cofactorPoly_def] using forcedFactorPoly_mul_cofactorPoly hroot hz

/-- Factorization of `(forcedFactorPoly θ r).map Complex.ofRealHom` over $\mathbb{C}$ into
linear factors at $r e^{\pm i\theta}$. -/
theorem forcedFactorPoly_map_ofReal (θ r : ℝ) :
    (forcedFactorPoly θ r).map Complex.ofRealHom =
      (X - C ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        (X - C ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))) := by
  rw [forcedFactorPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C]
  have hof : ∀ x : ℝ, Complex.ofRealHom x = (x : ℂ) := fun _ ↦ rfl
  simp only [hof]
  have hsum : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) = ((kappa θ * r : ℝ) : ℂ) := by
    rw [← mul_add, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, kappa_def]
    push_cast
    ring
  have hprod : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) = ((r ^ 2 : ℝ) : ℂ) := by
    calc
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))
        = (r : ℂ) ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp (-(θ : ℂ) * Complex.I)) := by ring
      _ = (r : ℂ) ^ 2 * Complex.exp ((θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
      _ = ((r ^ 2 : ℝ) : ℂ) := by simp
  calc
    X ^ 2 - C (((kappa θ * r : ℝ) : ℂ)) * X + C (((r ^ 2 : ℝ) : ℂ))
      = X ^ 2 - C ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
          (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) * X +
          C (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))) := by rw [hsum, hprod]
    _ = (X - C ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (X - C ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))) := by
        simp only [map_add, map_mul]
        ring

/-- An admissible triple $(\theta, r, z)$ with forced angle $\theta \in (0, \pi)$, positive
matching cubic root $r$, $S^2 - 4P > 0$, and $|z| < 256/27$. -/
def AdmissibleMember (θ r z : ℝ) : Prop :=
  0 < θ ∧ θ < Real.pi ∧ 0 < r ∧ (matchingCubic (kappa θ)).IsRoot r ∧
    z = matchingZ θ r ∧ 0 < cofactorDisc θ r ∧ |z| < 256 / 27

/-- Equivalence characterizing `AdmissibleMember`. -/
@[simp, grind =]
theorem admissibleMember_iff (θ r z : ℝ) :
    AdmissibleMember θ r z ↔
      0 < θ ∧ θ < Real.pi ∧ 0 < r ∧ (matchingCubic (kappa θ)).IsRoot r ∧
        z = matchingZ θ r ∧ 0 < cofactorDisc θ r ∧ |z| < 256 / 27 := by
  rfl

end MatchingAndAdmissibility

section PurityAndBoundary

/-- An evaluation $v \in \mathbb{R}$ is *pure* if it is of the form
$c\pi^2 + \sum_{i \le j} c_{ij} \ln \alpha_i \ln \alpha_j$ with rational $c, c_{ij}$ and finitely
many positive real algebraic numbers $\alpha_i$. -/
def IsPureValue (v : ℝ) : Prop :=
  ∃ (c : ℚ) (n : ℕ) (α : Fin n → ℝ) (coeff : Fin n → Fin n → ℚ),
    (∀ i : Fin n, 0 < α i ∧ IsAlgebraic ℚ (α i)) ∧
      v = (c : ℝ) * Real.pi ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≤ j then (coeff i j : ℝ) * Real.log (α i) * Real.log (α j) else 0

/-- Equivalence characterizing `IsPureValue`. -/
theorem isPureValue_iff (v : ℝ) :
    IsPureValue v ↔
      ∃ (c : ℚ) (n : ℕ) (α : Fin n → ℝ) (coeff : Fin n → Fin n → ℚ),
        (∀ i : Fin n, 0 < α i ∧ IsAlgebraic ℚ (α i)) ∧
          v = (c : ℝ) * Real.pi ^ 2 +
            ∑ i : Fin n, ∑ j : Fin n,
              if i ≤ j then (coeff i j : ℝ) * Real.log (α i) * Real.log (α j) else 0 := by
  rfl

/-- Number $\nu(p, q) \in \{0, 1, 2\}$ of odd entries in the pair $(p, q)$. -/
def oddParityCount (p q : ℕ) : ℕ :=
  (if Odd p then 1 else 0) + (if Odd q then 1 else 0)

/-- Definitional formula for `oddParityCount`. -/
theorem oddParityCount_def (p q : ℕ) :
    oddParityCount p q = (if Odd p then 1 else 0) + (if Odd q then 1 else 0) := by
  rfl

/-- Upper bound `oddParityCount p q ≤ 2`. -/
theorem oddParityCount_le_two (p q : ℕ) : oddParityCount p q ≤ 2 := by
  rw [oddParityCount_def]
  split_ifs <;> omega

/-- Bound `oddParityCount p q ≤ p + q` ensuring `p + q - oddParityCount p q` never underflows. -/
theorem oddParityCount_le_add (p q : ℕ) : oddParityCount p q ≤ p + q := by
  rw [oddParityCount_def]
  have hp : (if Odd p then 1 else 0) ≤ p := by
    split_ifs with h
    · exact h.pos
    · exact Nat.zero_le p
  have hq : (if Odd q then 1 else 0) ≤ q := by
    split_ifs with h
    · exact h.pos
    · exact Nat.zero_le q
  exact Nat.add_le_add hp hq

/-- Evenness of $p + q - \nu(p, q)$. -/
theorem even_add_sub_oddParityCount (p q : ℕ) :
    Even (p + q - oddParityCount p q) := by
  rw [oddParityCount_def]
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hp : ¬ Odd (k + k) := by rw [← two_mul]; exact Nat.not_odd_iff_even.mpr (even_two_mul k)
    have hq : ¬ Odd (m + m) := by rw [← two_mul]; exact Nat.not_odd_iff_even.mpr (even_two_mul m)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
    exact ⟨k + m, by omega⟩
  · have hp : ¬ Odd (k + k) := by rw [← two_mul]; exact Nat.not_odd_iff_even.mpr (even_two_mul k)
    have hq : Odd (2 * m + 1) := odd_two_mul_add_one m
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
    exact ⟨k + m, by omega⟩
  · have hp : Odd (2 * k + 1) := odd_two_mul_add_one k
    have hq : ¬ Odd (m + m) := by rw [← two_mul]; exact Nat.not_odd_iff_even.mpr (even_two_mul m)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
    exact ⟨k + m, by omega⟩
  · have hp : Odd (2 * k + 1) := odd_two_mul_add_one k
    have hq : Odd (2 * m + 1) := odd_two_mul_add_one m
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
    exact ⟨k + m, by omega⟩

/-- The number of unforced conjugate pairs $\ell(p, q) = (s - \nu(p, q)) / 2 - 1$. -/
def leftoverPairs (p q : ℕ) : ℤ :=
  ((p + q - oddParityCount p q : ℕ) : ℤ) / 2 - 1

/-- Definitional formula for `leftoverPairs`. -/
theorem leftoverPairs_def (p q : ℕ) :
    leftoverPairs p q = ((p + q - oddParityCount p q : ℕ) : ℤ) / 2 - 1 := by
  rfl

end PurityAndBoundary

end Papers.arxiv_2608_19276
