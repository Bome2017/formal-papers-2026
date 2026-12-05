module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.MeanComparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Obtuse Regime Reciprocal Inequality and Lambert-$W$ Level-Set Correspondence

This module formalizes Appendix A.1 and the accompanying
Lambert-$W$ branch remark from `arXiv:2606.14698v1` (*Resolving the Edge of a Quantum Pyramid* by
Alvan Arulandu), proved under standard Lean axioms.

Specifically, for any $0 < \alpha < x < 1 < \beta$ satisfying
$\alpha e^\alpha = x e^{-x} = \beta e^{-\beta}$, we prove
$$\frac{1}{x(1 - x)} < \frac{1}{\alpha(1 + \alpha)} + \frac{1}{\beta(\beta - 1)}$$
by combining the Leach--Sholander upper bound $\beta < B(x) = (-x + \sqrt{x^2 + 8/x}) / 2$ from
`PaperLib.Analysis.Real.MeanComparison` with the rational-logarithmic upper bound
$\alpha < A(x) = x / (1 + 2x + x^3/2)$, reducing to a single-variable algebraic inequality on
$(0, 1)$, and establishing existence and uniqueness of the principal and lower real Lambert-$W$
branches on $(0, e^{-1})$.

## Main declarations

- `Papers.arxiv_2606_14698.obtuseRecipBetaUB`,
  `Papers.arxiv_2606_14698.obtuseRecipAlphaUB`: explicit algebraic upper bounds $B(x)$ and $A(x)$
  on $\beta$ and $\alpha$.
- `Papers.arxiv_2606_14698.obtuseRecipPolyP`,
  `Papers.arxiv_2606_14698.obtuseRecipPolyQ`,
  `Papers.arxiv_2606_14698.obtuseRecipPolyT`: auxiliary polynomials $P(x), Q(x), T(x)$ in the
  rational reduction and squared-difference factorization.
- `Papers.arxiv_2606_14698.lt_obtuseRecipBetaUB`,
  `Papers.arxiv_2606_14698.lt_obtuseRecipAlphaUB`: strict upper bounds $\beta < B(x)$ and
  $\alpha < A(x)$.
- `Papers.arxiv_2606_14698.obtuse_reciprocal_ub_diff_eq`,
  `Papers.arxiv_2606_14698.obtuse_reciprocal_ub_ineq`: exact rational decomposition and strict
  upper-bound inequality on $(0, 1)$.
- `Papers.arxiv_2606_14698.obtuse_reciprocal_ineq`: main obtuse reciprocal inequality.
- `Papers.arxiv_2606_14698.mul_exp_neg_mem_Ioo`,
  `Papers.arxiv_2606_14698.existsUnique_neg_lower_branch_level`,
  `Papers.arxiv_2606_14698.existsUnique_obtuse_reciprocal_partners`,
  `Papers.arxiv_2606_14698.obtuse_reciprocal_ineq_witness`: real Lambert-$W$ branch
  correspondence and concrete level-set witness.

## Source correspondence

- `obtuse-x.tex`:
  - Lemma `\label{lemma:obtuse-reciprocal}` (lines 2–7): `obtuse_reciprocal_ineq`
  - Equation `\eqref{lemma:obtuse-alg-beta-ub}` (lines 11–14): `obtuseRecipBetaUB`,
    `lt_obtuseRecipBetaUB`, `one_lt_obtuseRecipBetaUB`
  - Equation `\eqref{lemma:obtuse-alg-alpha-ub}` (lines 15–27): `obtuseRecipAlphaUB`,
    `lt_obtuseRecipAlphaUB`
  - Equations `\eqref{eq:obtuse-alg-ratx}`–`\eqref{eq:obtuse-alg-PQ-ineq2}` (lines 28–58):
    `obtuseRecipPolyP`, `obtuseRecipPolyQ`, `obtuseRecipPolyT`, `obtuse_reciprocal_ub_diff_eq`,
    `obtuseRecipPoly_sq_sub_eq`, `obtuseRecipPolyQ_lt_mul_polyP`, `obtuse_reciprocal_ub_ineq`
  - Lambert-$W$ branch remark (line 60): `mul_exp_neg_mem_Ioo`,
    `existsUnique_neg_lower_branch_level`, `existsUnique_obtuse_reciprocal_partners`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped Topology

/-! ### 1. Algebraic Upper Bounds and Auxiliary Polynomials -/

/-- Upper bound $B(x) = (-x + \sqrt{x^2 + 8/x}) / 2$ on $\beta$ from the Leach--Sholander
logarithmic-mean inequality. -/
def obtuseRecipBetaUB (x : ℝ) : ℝ :=
  (-x + Real.sqrt (x ^ 2 + 8 / x)) / 2

/-- Unapplied definitional expansion of `obtuseRecipBetaUB`. -/
theorem obtuseRecipBetaUB_def :
    obtuseRecipBetaUB = fun x ↦ (-x + Real.sqrt (x ^ 2 + 8 / x)) / 2 := by
  rfl

/-- Pointwise definitional expansion of `obtuseRecipBetaUB`. -/
@[simp]
theorem obtuseRecipBetaUB_apply (x : ℝ) :
    obtuseRecipBetaUB x = (-x + Real.sqrt (x ^ 2 + 8 / x)) / 2 := by
  rfl

/-- Upper bound $A(x) = x / (1 + 2x + x^3/2)$ on $\alpha$ in the obtuse reciprocal lemma. -/
def obtuseRecipAlphaUB (x : ℝ) : ℝ :=
  x / (1 + 2 * x + x ^ 3 / 2)

/-- Unapplied definitional expansion of `obtuseRecipAlphaUB`. -/
theorem obtuseRecipAlphaUB_def :
    obtuseRecipAlphaUB = fun x ↦ x / (1 + 2 * x + x ^ 3 / 2) := by
  rfl

/-- Pointwise definitional expansion of `obtuseRecipAlphaUB`. -/
@[simp]
theorem obtuseRecipAlphaUB_apply (x : ℝ) :
    obtuseRecipAlphaUB x = x / (1 + 2 * x + x ^ 3 / 2) := by
  rfl

/-- Auxiliary polynomial $P(x) = x^5 + 7x^3 + 4x^2 + 10x + 14$ in the rational reduction. -/
def obtuseRecipPolyP (x : ℝ) : ℝ :=
  x ^ 5 + 7 * x ^ 3 + 4 * x ^ 2 + 10 * x + 14

/-- Unapplied definitional expansion of `obtuseRecipPolyP`. -/
theorem obtuseRecipPolyP_def :
    obtuseRecipPolyP = fun x ↦ x ^ 5 + 7 * x ^ 3 + 4 * x ^ 2 + 10 * x + 14 := by
  rfl

/-- Pointwise definitional expansion of `obtuseRecipPolyP`. -/
@[simp]
theorem obtuseRecipPolyP_apply (x : ℝ) :
    obtuseRecipPolyP x = x ^ 5 + 7 * x ^ 3 + 4 * x ^ 2 + 10 * x + 14 := by
  rfl

/-- Auxiliary polynomial $Q(x) = x^8 + 7x^6 + 8x^5 + 10x^4 + 42x^3 + 8x^2 + 40x - 8$ in the
rational reduction. -/
def obtuseRecipPolyQ (x : ℝ) : ℝ :=
  x ^ 8 + 7 * x ^ 6 + 8 * x ^ 5 + 10 * x ^ 4 + 42 * x ^ 3 + 8 * x ^ 2 + 40 * x - 8

/-- Unapplied definitional expansion of `obtuseRecipPolyQ`. -/
theorem obtuseRecipPolyQ_def :
    obtuseRecipPolyQ = fun x ↦
      x ^ 8 + 7 * x ^ 6 + 8 * x ^ 5 + 10 * x ^ 4 + 42 * x ^ 3 + 8 * x ^ 2 + 40 * x - 8 := by
  rfl

/-- Pointwise definitional expansion of `obtuseRecipPolyQ`. -/
@[simp]
theorem obtuseRecipPolyQ_apply (x : ℝ) :
    obtuseRecipPolyQ x =
      x ^ 8 + 7 * x ^ 6 + 8 * x ^ 5 + 10 * x ^ 4 + 42 * x ^ 3 + 8 * x ^ 2 + 40 * x - 8 := by
  rfl

/-- Auxiliary polynomial $T(x) = x^6 + 2x^5 + 20x^3 - 24x^2 + 32x - 4$ in the squared-difference
factorization $x^3(x^3 + 8)P(x)^2 - Q(x)^2 = 16(1 - x)^2 T(x)$. -/
def obtuseRecipPolyT (x : ℝ) : ℝ :=
  x ^ 6 + 2 * x ^ 5 + 20 * x ^ 3 - 24 * x ^ 2 + 32 * x - 4

/-- Unapplied definitional expansion of `obtuseRecipPolyT`. -/
theorem obtuseRecipPolyT_def :
    obtuseRecipPolyT = fun x ↦ x ^ 6 + 2 * x ^ 5 + 20 * x ^ 3 - 24 * x ^ 2 + 32 * x - 4 := by
  rfl

/-- Pointwise definitional expansion of `obtuseRecipPolyT`. -/
@[simp]
theorem obtuseRecipPolyT_apply (x : ℝ) :
    obtuseRecipPolyT x = x ^ 6 + 2 * x ^ 5 + 20 * x ^ 3 - 24 * x ^ 2 + 32 * x - 4 := by
  rfl

/-! ### 2. Upper Bounds on $\beta$ and $\alpha$ -/

/-- Leach--Sholander quadratic upper bound $\beta < B(x)$ for $0 < x < \beta$ satisfying
$x e^{-x} = \beta e^{-\beta}$. -/
theorem lt_obtuseRecipBetaUB {x β : ℝ} (hx0 : 0 < x) (hxβ : x < β)
    (heq : x * Real.exp (-x) = β * Real.exp (-β)) :
    β < obtuseRecipBetaUB x :=
  (Real.mul_exp_neg_eq_imp_quadratic_lt hx0 hxβ heq).2.2.2

/-- For every $x \in (0, 1)$, the upper bound $B(x)$ satisfies $1 < B(x)$. -/
theorem one_lt_obtuseRecipBetaUB {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 < obtuseRecipBetaUB x := by
  rw [obtuseRecipBetaUB_apply]
  have hdiff : x ^ 2 + 8 / x - (x + 2) ^ 2 = 4 * (1 - x) * (x + 2) / x := by
    field_simp [hx0.ne']
    ring
  have hpos : 0 < 4 * (1 - x) * (x + 2) / x := by
    have : 0 < 1 - x := sub_pos.mpr hx1
    positivity
  have hsq : (x + 2) ^ 2 < x ^ 2 + 8 / x := by linarith
  have hsqrt : x + 2 < Real.sqrt (x ^ 2 + 8 / x) := Real.lt_sqrt_of_sq_lt hsq
  linarith

/-- For every $x > 0$, $0 < A(x)$. -/
theorem obtuseRecipAlphaUB_pos {x : ℝ} (hx0 : 0 < x) : 0 < obtuseRecipAlphaUB x := by
  rw [obtuseRecipAlphaUB_apply]
  positivity

/-- For every $x > 0$, $A(x) < x$. -/
theorem obtuseRecipAlphaUB_lt {x : ℝ} (hx0 : 0 < x) : obtuseRecipAlphaUB x < x := by
  rw [obtuseRecipAlphaUB_apply]
  have hgt : 1 < 1 + 2 * x + x ^ 3 / 2 := by linarith [pow_pos hx0 3]
  exact div_lt_self hx0 hgt

private def alphaAuxDen (x : ℝ) : ℝ :=
  1 + 2 * x + x ^ 3 / 2

private def alphaAuxPoly (x : ℝ) : ℝ :=
  x ^ 3 - 2 * x ^ 2 + 6 * x - 10

private def alphaAuxG (x : ℝ) : ℝ :=
  x + obtuseRecipAlphaUB x - Real.log (alphaAuxDen x)

private lemma alphaAuxDen_pos {x : ℝ} (hx : 0 ≤ x) : 0 < alphaAuxDen x := by
  dsimp [alphaAuxDen]
  positivity

private lemma strictMonoOn_of_hasDerivAt_pos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 < f' x) :
    StrictMonoOn f D :=
  strictMonoOn_of_deriv_pos hD (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ (hf x (interior_subset hx)).deriv.symm ▸ hf' x hx

private lemma strictAntiOn_of_hasDerivAt_neg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, f' x < 0) :
    StrictAntiOn f D :=
  strictAntiOn_of_deriv_neg hD (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ (hf x (interior_subset hx)).deriv.symm ▸ hf' x hx

private lemma hasDerivAt_monom (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ n) (c * ((n : ℝ) * x ^ (n - 1))) x := by
  have h : HasDerivAt (fun t : ℝ ↦ c * t ^ n) (c * ((n : ℝ) * x ^ (n - 1) * 1)) x :=
    ((hasDerivAt_id x).pow n).const_mul c
  convert h using 1
  ring

private lemma hasDerivAt_alphaAuxDen (x : ℝ) :
    HasDerivAt alphaAuxDen (2 + 3 * x ^ 2 / 2) x := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    have h : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    convert h using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 2) (3 * x ^ 2 / 2) x := by
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 2) (((3 : ℕ) * x ^ (3 - 1) * 1) / 2) x :=
      ((hasDerivAt_id x).pow 3).div_const 2
    convert h using 1
    norm_num
  have h : HasDerivAt alphaAuxDen (0 + 2 + 3 * x ^ 2 / 2) x := (h0.add h1).add h3
  convert h using 1
  ring

private lemma hasDerivAt_alphaAuxPoly (x : ℝ) :
    HasDerivAt alphaAuxPoly (3 * x ^ 2 - 4 * x + 6) x := by
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 3) ((3 : ℕ) * x ^ (3 - 1) * 1) x :=
      (hasDerivAt_id x).pow 3
    convert h using 1
    norm_num
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
    convert hasDerivAt_monom 2 2 x using 1
    norm_num; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 x := by
    have h : HasDerivAt (fun t : ℝ ↦ 6 * t) (6 * 1) x := (hasDerivAt_id x).const_mul 6
    convert h using 1
    ring
  have h0 : HasDerivAt (fun _ : ℝ ↦ (10 : ℝ)) 0 x := hasDerivAt_const x 10
  have h : HasDerivAt alphaAuxPoly (3 * x ^ 2 - 4 * x + 6 - 0) x :=
    ((h3.sub h2).add h1).sub h0
  convert h using 1
  ring

private lemma alphaAuxPoly_neg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    alphaAuxPoly x < 0 := by
  have hmono : StrictMonoOn alphaAuxPoly (Icc 0 1) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Icc 0 1)
      (fun t _ ↦ hasDerivAt_alphaAuxPoly t)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hpos : 0 < 3 * t ^ 2 + 4 * (1 - t) + 2 := by positivity
        linarith
  have hlt : alphaAuxPoly x < alphaAuxPoly 1 :=
    hmono ⟨hx0.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1
  have h1 : alphaAuxPoly 1 = -5 := by
    dsimp [alphaAuxPoly]
    norm_num
  linarith

private lemma hasDerivAt_alphaAuxG {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt alphaAuxG (x ^ 2 * (x - 1) * alphaAuxPoly x / (x ^ 3 + 4 * x + 2) ^ 2) x := by
  have hden_pos : 0 < alphaAuxDen x := alphaAuxDen_pos hx
  have hden_ne : alphaAuxDen x ≠ 0 := hden_pos.ne'
  have hden_ne' : 1 + 2 * x + x ^ 3 / 2 ≠ 0 := hden_ne
  have hpoly_ne : x ^ 3 + 4 * x + 2 ≠ 0 := by positivity
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hden : HasDerivAt alphaAuxDen (2 + 3 * x ^ 2 / 2) x := hasDerivAt_alphaAuxDen x
  have hA : HasDerivAt obtuseRecipAlphaUB
      ((1 * alphaAuxDen x - x * (2 + 3 * x ^ 2 / 2)) / alphaAuxDen x ^ 2) x :=
    hid.div hden hden_ne
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (alphaAuxDen t))
      ((2 + 3 * x ^ 2 / 2) / alphaAuxDen x) x := hden.log hden_ne
  have h : HasDerivAt alphaAuxG
      (1 + (1 * alphaAuxDen x - x * (2 + 3 * x ^ 2 / 2)) / alphaAuxDen x ^ 2 -
        (2 + 3 * x ^ 2 / 2) / alphaAuxDen x) x :=
    (hid.add hA).sub hlog
  convert h using 1
  dsimp [alphaAuxDen, alphaAuxPoly]
  field_simp [hden_ne', hpoly_ne]
  ring

private lemma alphaAuxG_pos_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < alphaAuxG x := by
  have hmono : StrictMonoOn alphaAuxG (Icc 0 1) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Icc 0 1)
      (fun t ht ↦ hasDerivAt_alphaAuxG ht.1)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht0 : 0 < t := ht.1
        have hp_neg : alphaAuxPoly t < 0 := alphaAuxPoly_neg_of_Ioo ht0 ht.2
        have htm1_neg : t - 1 < 0 := sub_neg.mpr ht.2
        have hnum_pos : 0 < t ^ 2 * (t - 1) * alphaAuxPoly t :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (pow_pos ht0 2) htm1_neg) hp_neg
        have hden_pos : 0 < (t ^ 3 + 4 * t + 2) ^ 2 := by positivity
        exact div_pos hnum_pos hden_pos
  have h0 : alphaAuxG 0 = 0 := by
    dsimp [alphaAuxG, alphaAuxDen]
    simp
  rw [← h0]
  exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1.le⟩ hx0

/-- Rational-logarithmic upper bound $\alpha < A(x)$ for $0 < \alpha$ and $x \in (0, 1)$
satisfying $\alpha e^\alpha = x e^{-x}$. -/
theorem lt_obtuseRecipAlphaUB {α x : ℝ} (hα : 0 < α) (hx0 : 0 < x) (hx1 : x < 1)
    (heq : α * Real.exp α = x * Real.exp (-x)) :
    α < obtuseRecipAlphaUB x := by
  have hG : 0 < alphaAuxG x := alphaAuxG_pos_of_Ioo hx0 hx1
  have hden_pos : 0 < alphaAuxDen x := alphaAuxDen_pos hx0.le
  have hlog_lt : Real.log (alphaAuxDen x) < x + obtuseRecipAlphaUB x := by
    dsimp [alphaAuxG] at hG
    linarith
  have hexp_lt : alphaAuxDen x < Real.exp (x + obtuseRecipAlphaUB x) := by
    rw [← Real.exp_log hden_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hA_pos : 0 < obtuseRecipAlphaUB x := obtuseRecipAlphaUB_pos hx0
  have hA_mul : alphaAuxDen x * obtuseRecipAlphaUB x = x := by
    rw [obtuseRecipAlphaUB_apply]
    change alphaAuxDen x * (x / alphaAuxDen x) = x
    exact mul_div_cancel₀ x hden_pos.ne'
  have hmul_pos : 0 < obtuseRecipAlphaUB x * Real.exp (-x) := by positivity
  have hsep : x * Real.exp (-x) < obtuseRecipAlphaUB x * Real.exp (obtuseRecipAlphaUB x) := by
    have hmul := mul_lt_mul_of_pos_right hexp_lt hmul_pos
    have hlhs : alphaAuxDen x * (obtuseRecipAlphaUB x * Real.exp (-x)) = x * Real.exp (-x) := by
      calc
        alphaAuxDen x * (obtuseRecipAlphaUB x * Real.exp (-x))
            = (alphaAuxDen x * obtuseRecipAlphaUB x) * Real.exp (-x) := by ring
        _ = x * Real.exp (-x) := by rw [hA_mul]
    have hrhs : Real.exp (x + obtuseRecipAlphaUB x) * (obtuseRecipAlphaUB x * Real.exp (-x)) =
        obtuseRecipAlphaUB x * Real.exp (obtuseRecipAlphaUB x) := by
      rw [Real.exp_add]
      have hexp1 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        Real.exp x * Real.exp (obtuseRecipAlphaUB x) * (obtuseRecipAlphaUB x * Real.exp (-x))
            = obtuseRecipAlphaUB x * Real.exp (obtuseRecipAlphaUB x) *
                (Real.exp x * Real.exp (-x)) := by ring
        _ = obtuseRecipAlphaUB x * Real.exp (obtuseRecipAlphaUB x) := by rw [hexp1, mul_one]
    linarith
  by_contra! hle
  have h1 : obtuseRecipAlphaUB x * Real.exp (obtuseRecipAlphaUB x) ≤
      α * Real.exp (obtuseRecipAlphaUB x) :=
    mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have h2 : α * Real.exp (obtuseRecipAlphaUB x) ≤ α * Real.exp α :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hα.le
  linarith

/-! ### 3. Rational Reduction and Polynomial Positivity on $(0, 1)$ -/

private lemma rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma sqrt_quad_add_eight_div {x : ℝ} (hx : 0 < x) :
    Real.sqrt (x ^ 2 + 8 / x) = Real.sqrt (x ^ 3 + 8) / Real.sqrt x := by
  have heq : x ^ 2 + 8 / x = (x ^ 3 + 8) / x := by
    field_simp [hx.ne']
  rw [heq, Real.sqrt_div (by positivity)]

private lemma obtuse_reciprocal_rat_den_factors_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ (3 / 2 : ℝ) - Real.sqrt (x ^ 3 + 8) < 0 ∧
      x ^ (3 / 2 : ℝ) + 2 * Real.sqrt x - Real.sqrt (x ^ 3 + 8) < 0 := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hx32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := rpow_three_halves hx0
  have hsq : (x * Real.sqrt x + 2 * Real.sqrt x) ^ 2 < x ^ 3 + 8 := by
    have hexp : (x * Real.sqrt x + 2 * Real.sqrt x) ^ 2 = (x + 2) ^ 2 * Real.sqrt x ^ 2 := by
      ring
    rw [hexp, Real.sq_sqrt hx0.le]
    have hdiff : (x ^ 3 + 8) - (x + 2) ^ 2 * x = 4 * (2 - x * (x + 1)) := by ring
    have hxx1 : x * (x + 1) < 2 := by nlinarith
    linarith
  have hlt2 : x * Real.sqrt x + 2 * Real.sqrt x < Real.sqrt (x ^ 3 + 8) :=
    Real.lt_sqrt_of_sq_lt hsq
  have hlt1 : x * Real.sqrt x < Real.sqrt (x ^ 3 + 8) := by linarith
  rw [hx32]
  exact ⟨sub_neg.mpr hlt1, sub_neg.mpr hlt2⟩

/-- Exact rational-radical decomposition (`\eqref{eq:obtuse-alg-ratx}`) of the upper-bound
reciprocal difference on $(0, 1)$. -/
theorem obtuse_reciprocal_ub_diff_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 / (obtuseRecipAlphaUB x * (1 + obtuseRecipAlphaUB x)) +
        1 / (obtuseRecipBetaUB x * (obtuseRecipBetaUB x - 1)) - 1 / (x * (1 - x)) =
      x ^ 2 * (obtuseRecipPolyQ x - x ^ (3 / 2 : ℝ) * Real.sqrt (x ^ 3 + 8) * obtuseRecipPolyP x) /
        (x * (x - 1) * (x ^ (3 / 2 : ℝ) - Real.sqrt (x ^ 3 + 8)) *
          (x ^ (3 / 2 : ℝ) + 2 * Real.sqrt x - Real.sqrt (x ^ 3 + 8)) *
          (x ^ 3 + 6 * x + 2)) := by
  set s : ℝ := Real.sqrt x
  set r : ℝ := Real.sqrt (x ^ 3 + 8)
  set M : ℝ := x ^ 3 + x ^ 2 + 4 - s * (x + 1) * r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx0
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hr_sq : r ^ 2 = x ^ 3 + 8 := Real.sq_sqrt (by positivity)
  have hx32 : x ^ (3 / 2 : ℝ) = x * s := rpow_three_halves hx0
  have hfac_eq : (x * s - r) * (x * s + 2 * s - r) = 2 * M := by
    have h1 : (x * s - r) * (x * s + 2 * s - r) =
        (x ^ 2 + 2 * x) * s ^ 2 - 2 * s * (x + 1) * r + r ^ 2 := by ring
    rw [h1, hs_sq, hr_sq]
    dsimp [M]
    ring
  have hneg := obtuse_reciprocal_rat_den_factors_neg hx0 hx1
  have hf1_neg : x * s - r < 0 := by simpa [hx32, s, r] using hneg.1
  have hf2_neg : x * s + 2 * s - r < 0 := by simpa [hx32, s, r] using hneg.2
  have hM_pos : 0 < M := by
    have hprod_pos : 0 < (x * s - r) * (x * s + 2 * s - r) :=
      mul_pos_of_neg_of_neg hf1_neg hf2_neg
    linarith
  have hdenA_ne : 1 + 2 * x + x ^ 3 / 2 ≠ 0 := by positivity
  have hpolyA_ne : x ^ 3 + 6 * x + 2 ≠ 0 := by positivity
  have htermA : 1 / (obtuseRecipAlphaUB x * (1 + obtuseRecipAlphaUB x)) =
      (x ^ 3 + 4 * x + 2) ^ 2 / (2 * x * (x ^ 3 + 6 * x + 2)) := by
    rw [obtuseRecipAlphaUB_apply]
    field_simp [hx0.ne', hdenA_ne, hpolyA_ne]
    ring
  have hB_eq : obtuseRecipBetaUB x = (r - x * s) / (2 * s) := by
    rw [obtuseRecipBetaUB_apply, sqrt_quad_add_eight_div hx0]
    change (-x + r / s) / 2 = (r - x * s) / (2 * s)
    field_simp [hs_pos.ne']
    ring
  have hB_prod : obtuseRecipBetaUB x * (obtuseRecipBetaUB x - 1) = M / (2 * x) := by
    rw [hB_eq]
    calc
      (r - x * s) / (2 * s) * ((r - x * s) / (2 * s) - 1)
          = ((x * s - r) * (x * s + 2 * s - r)) / (4 * s ^ 2) := by
            field_simp [hs_pos.ne']
            ring
      _ = (2 * M) / (4 * x) := by rw [hfac_eq, hs_sq]
      _ = M / (2 * x) := by ring
  have htermB : 1 / (obtuseRecipBetaUB x * (obtuseRecipBetaUB x - 1)) = 2 * x / M := by
    rw [hB_prod]
    field_simp [hx0.ne', hM_pos.ne']
  have hxm1_ne : x - 1 ≠ 0 := (sub_neg.mpr hx1).ne
  have htermX : -(1 / (x * (1 - x))) = 1 / (x * (x - 1)) := by
    field_simp [hx0.ne', hxm1_ne]
    ring
  rw [htermA, htermB, sub_eq_add_neg, htermX, hx32]
  change (x ^ 3 + 4 * x + 2) ^ 2 / (2 * x * (x ^ 3 + 6 * x + 2)) + 2 * x / M +
      1 / (x * (x - 1)) =
    x ^ 2 * (obtuseRecipPolyQ x - x * s * r * obtuseRecipPolyP x) /
      (x * (x - 1) * (x * s - r) * (x * s + 2 * s - r) * (x ^ 3 + 6 * x + 2))
  have hden_rhs : x * (x - 1) * (x * s - r) * (x * s + 2 * s - r) * (x ^ 3 + 6 * x + 2) =
      2 * x * (x - 1) * M * (x ^ 3 + 6 * x + 2) := by
    calc
      x * (x - 1) * (x * s - r) * (x * s + 2 * s - r) * (x ^ 3 + 6 * x + 2)
          = x * (x - 1) * ((x * s - r) * (x * s + 2 * s - r)) * (x ^ 3 + 6 * x + 2) := by ring
      _ = x * (x - 1) * (2 * M) * (x ^ 3 + 6 * x + 2) := by rw [hfac_eq]
      _ = 2 * x * (x - 1) * M * (x ^ 3 + 6 * x + 2) := by ring
  rw [hden_rhs]
  field_simp [hx0.ne', hxm1_ne, hM_pos.ne', hpolyA_ne]
  simp only [obtuseRecipPolyP_apply, obtuseRecipPolyQ_apply]
  dsimp [M]
  ring

/-- Polynomial squared-difference identity $x^3(x^3 + 8)P(x)^2 - Q(x)^2 = 16(1 - x)^2 T(x)$
(`\eqref{eq:obtuse-alg-PQ-ineq2}`). -/
theorem obtuseRecipPoly_sq_sub_eq (x : ℝ) :
    x ^ 3 * (x ^ 3 + 8) * obtuseRecipPolyP x ^ 2 - obtuseRecipPolyQ x ^ 2 =
      16 * (1 - x) ^ 2 * obtuseRecipPolyT x := by
  simp only [obtuseRecipPolyP_apply, obtuseRecipPolyQ_apply, obtuseRecipPolyT_apply]
  ring

/-- For every $x \ge 0$, $P(x) > 0$. -/
theorem obtuseRecipPolyP_pos {x : ℝ} (hx : 0 ≤ x) : 0 < obtuseRecipPolyP x := by
  rw [obtuseRecipPolyP_apply]
  positivity

private lemma hasDerivAt_obtuseRecipPolyQ (x : ℝ) :
    HasDerivAt obtuseRecipPolyQ
      (8 * x ^ 7 + 42 * x ^ 5 + 40 * x ^ 4 + 40 * x ^ 3 + 126 * x ^ 2 + 16 * x + 40) x := by
  have h8 : HasDerivAt (fun t : ℝ ↦ t ^ 8) (8 * x ^ 7) x := by
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 8) ((8 : ℕ) * x ^ (8 - 1) * 1) x :=
      (hasDerivAt_id x).pow 8
    convert h using 1
    norm_num
  have h6 : HasDerivAt (fun t : ℝ ↦ 7 * t ^ 6) (42 * x ^ 5) x := by
    convert hasDerivAt_monom 7 6 x using 1
    norm_num; ring
  have h5 : HasDerivAt (fun t : ℝ ↦ 8 * t ^ 5) (40 * x ^ 4) x := by
    convert hasDerivAt_monom 8 5 x using 1
    norm_num; ring
  have h4 : HasDerivAt (fun t : ℝ ↦ 10 * t ^ 4) (40 * x ^ 3) x := by
    convert hasDerivAt_monom 10 4 x using 1
    norm_num; ring
  have h3 : HasDerivAt (fun t : ℝ ↦ 42 * t ^ 3) (126 * x ^ 2) x := by
    convert hasDerivAt_monom 42 3 x using 1
    norm_num; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 8 * t ^ 2) (16 * x) x := by
    convert hasDerivAt_monom 8 2 x using 1
    norm_num; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ 40 * t) 40 x := by
    have h : HasDerivAt (fun t : ℝ ↦ 40 * t) (40 * 1) x := (hasDerivAt_id x).const_mul 40
    convert h using 1
    ring
  have h0 : HasDerivAt (fun _ : ℝ ↦ (8 : ℝ)) 0 x := hasDerivAt_const x 8
  have h : HasDerivAt obtuseRecipPolyQ
      (8 * x ^ 7 + 42 * x ^ 5 + 40 * x ^ 4 + 40 * x ^ 3 + 126 * x ^ 2 + 16 * x + 40 - 0) x :=
    ((((((h8.add h6).add h5).add h4).add h3).add h2).add h1).sub h0
  convert h using 1
  ring

private lemma strictMonoOn_obtuseRecipPolyQ :
    StrictMonoOn obtuseRecipPolyQ (Ici 0) :=
  strictMonoOn_of_hasDerivAt_pos (convex_Ici 0)
    (fun t _ ↦ hasDerivAt_obtuseRecipPolyQ t)
    fun t ht ↦ by
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      positivity

private lemma hasDerivAt_obtuseRecipPolyT (x : ℝ) :
    HasDerivAt obtuseRecipPolyT
      (6 * x ^ 5 + 10 * x ^ 4 + 60 * x ^ 2 - 48 * x + 32) x := by
  have h6 : HasDerivAt (fun t : ℝ ↦ t ^ 6) (6 * x ^ 5) x := by
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 6) ((6 : ℕ) * x ^ (6 - 1) * 1) x :=
      (hasDerivAt_id x).pow 6
    convert h using 1
    norm_num
  have h5 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 5) (10 * x ^ 4) x := by
    convert hasDerivAt_monom 2 5 x using 1
    norm_num; ring
  have h3 : HasDerivAt (fun t : ℝ ↦ 20 * t ^ 3) (60 * x ^ 2) x := by
    convert hasDerivAt_monom 20 3 x using 1
    norm_num; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 24 * t ^ 2) (48 * x) x := by
    convert hasDerivAt_monom 24 2 x using 1
    norm_num; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ 32 * t) 32 x := by
    have h : HasDerivAt (fun t : ℝ ↦ 32 * t) (32 * 1) x := (hasDerivAt_id x).const_mul 32
    convert h using 1
    ring
  have h0 : HasDerivAt (fun _ : ℝ ↦ (4 : ℝ)) 0 x := hasDerivAt_const x 4
  have h : HasDerivAt obtuseRecipPolyT
      (6 * x ^ 5 + 10 * x ^ 4 + 60 * x ^ 2 - 48 * x + 32 - 0) x :=
    ((((h6.add h5).add h3).sub h2).add h1).sub h0
  convert h using 1
  ring

private lemma strictMonoOn_obtuseRecipPolyT :
    StrictMonoOn obtuseRecipPolyT (Ici 0) :=
  strictMonoOn_of_hasDerivAt_pos (convex_Ici 0)
    (fun t _ ↦ hasDerivAt_obtuseRecipPolyT t)
    fun t ht ↦ by
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have hdecomp : 6 * t ^ 5 + 10 * t ^ 4 + 60 * t ^ 2 - 48 * t + 32 =
          6 * t ^ 5 + 10 * t ^ 4 + 60 * (t - 2 / 5) ^ 2 + 112 / 5 := by ring
      have hpos : 0 < 6 * t ^ 5 + 10 * t ^ 4 + 60 * (t - 2 / 5) ^ 2 + 112 / 5 := by positivity
      linarith

/-- Numerator positivity inequality $Q(x) < x^{3/2} \sqrt{x^3 + 8}\, P(x)$
(`\eqref{eq:obtuse-alg-PQ-ineq}`) for all $x \in (0, 1)$. -/
theorem obtuseRecipPolyQ_lt_mul_polyP {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    obtuseRecipPolyQ x < x ^ (3 / 2 : ℝ) * Real.sqrt (x ^ 3 + 8) * obtuseRecipPolyP x := by
  have hP_pos : 0 < obtuseRecipPolyP x := obtuseRecipPolyP_pos hx0.le
  have hx32_pos : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsqrt_pos : 0 < Real.sqrt (x ^ 3 + 8) := Real.sqrt_pos.mpr (by positivity)
  have hrhs_pos : 0 < x ^ (3 / 2 : ℝ) * Real.sqrt (x ^ 3 + 8) * obtuseRecipPolyP x := by
    positivity
  rcases lt_or_ge (obtuseRecipPolyQ x) 0 with hQ_neg | hQ_nonneg
  · exact hQ_neg.trans hrhs_pos
  · have hQ_seventh : obtuseRecipPolyQ (1 / 7) < 0 := by
      rw [obtuseRecipPolyQ_apply]
      norm_num
    have hx_gt : 1 / 7 < x := by
      by_contra! hx_le
      have hle : obtuseRecipPolyQ x ≤ obtuseRecipPolyQ (1 / 7) :=
        strictMonoOn_obtuseRecipPolyQ.monotoneOn hx0.le (by norm_num) hx_le
      linarith
    have hT_seventh : 0 < obtuseRecipPolyT (1 / 7) := by
      rw [obtuseRecipPolyT_apply]
      norm_num
    have hT_pos : 0 < obtuseRecipPolyT x :=
      hT_seventh.trans (strictMonoOn_obtuseRecipPolyT (by norm_num) hx0.le hx_gt)
    have hdiff_pos : 0 < x ^ 3 * (x ^ 3 + 8) * obtuseRecipPolyP x ^ 2 - obtuseRecipPolyQ x ^ 2 := by
      rw [obtuseRecipPoly_sq_sub_eq]
      have h1x : 0 < 1 - x := sub_pos.mpr hx1
      positivity
    have hrhs_sq : (x ^ (3 / 2 : ℝ) * Real.sqrt (x ^ 3 + 8) * obtuseRecipPolyP x) ^ 2 =
        x ^ 3 * (x ^ 3 + 8) * obtuseRecipPolyP x ^ 2 := by
      rw [rpow_three_halves hx0]
      have hexp : (x * Real.sqrt x * Real.sqrt (x ^ 3 + 8) * obtuseRecipPolyP x) ^ 2 =
          x ^ 2 * Real.sqrt x ^ 2 * Real.sqrt (x ^ 3 + 8) ^ 2 * obtuseRecipPolyP x ^ 2 := by
        ring
      rw [hexp, Real.sq_sqrt hx0.le, Real.sq_sqrt (by positivity)]
      ring
    have hsq_lt : obtuseRecipPolyQ x ^ 2 <
        (x ^ (3 / 2 : ℝ) * Real.sqrt (x ^ 3 + 8) * obtuseRecipPolyP x) ^ 2 := by
      linarith
    nlinarith

/-- Strict upper-bound reciprocal inequality for $x \in (0, 1)$:
$1 / (x(1 - x)) < 1 / (A(x)(1 + A(x))) + 1 / (B(x)(B(x) - 1))$. -/
theorem obtuse_reciprocal_ub_ineq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 / (x * (1 - x)) <
      1 / (obtuseRecipAlphaUB x * (1 + obtuseRecipAlphaUB x)) +
        1 / (obtuseRecipBetaUB x * (obtuseRecipBetaUB x - 1)) := by
  have heq := obtuse_reciprocal_ub_diff_eq hx0 hx1
  have hnum_neg : x ^ 2 * (obtuseRecipPolyQ x -
      x ^ (3 / 2 : ℝ) * Real.sqrt (x ^ 3 + 8) * obtuseRecipPolyP x) < 0 :=
    mul_neg_of_pos_of_neg (pow_pos hx0 2) (sub_neg.mpr (obtuseRecipPolyQ_lt_mul_polyP hx0 hx1))
  have hneg := obtuse_reciprocal_rat_den_factors_neg hx0 hx1
  have hxm1_neg : x - 1 < 0 := sub_neg.mpr hx1
  have hpoly_pos : 0 < x ^ 3 + 6 * x + 2 := by positivity
  have hden_neg : x * (x - 1) * (x ^ (3 / 2 : ℝ) - Real.sqrt (x ^ 3 + 8)) *
      (x ^ (3 / 2 : ℝ) + 2 * Real.sqrt x - Real.sqrt (x ^ 3 + 8)) *
      (x ^ 3 + 6 * x + 2) < 0 := by
    have h12 : x * (x - 1) < 0 := mul_neg_of_pos_of_neg hx0 hxm1_neg
    have h123 : 0 < x * (x - 1) * (x ^ (3 / 2 : ℝ) - Real.sqrt (x ^ 3 + 8)) :=
      mul_pos_of_neg_of_neg h12 hneg.1
    have h1234 : x * (x - 1) * (x ^ (3 / 2 : ℝ) - Real.sqrt (x ^ 3 + 8)) *
        (x ^ (3 / 2 : ℝ) + 2 * Real.sqrt x - Real.sqrt (x ^ 3 + 8)) < 0 :=
      mul_neg_of_pos_of_neg h123 hneg.2
    exact mul_neg_of_neg_of_pos h1234 hpoly_pos
  have hdiff_pos : 0 < 1 / (obtuseRecipAlphaUB x * (1 + obtuseRecipAlphaUB x)) +
      1 / (obtuseRecipBetaUB x * (obtuseRecipBetaUB x - 1)) - 1 / (x * (1 - x)) := by
    rw [heq]
    exact div_pos_of_neg_of_neg hnum_neg hden_neg
  linarith

/-! ### 4. Main Obtuse Reciprocal Inequality -/

/-- **Obtuse reciprocal inequality** (Appendix A.1):
let $0 < \alpha < x < 1 < \beta$ satisfy $\alpha e^\alpha = x e^{-x} = \beta e^{-\beta}$. Then
$$\frac{1}{x(1 - x)} < \frac{1}{\alpha(1 + \alpha)} + \frac{1}{\beta(\beta - 1)}.$$ -/
theorem obtuse_reciprocal_ineq {α x β : ℝ} (hα : 0 < α) (hαx : α < x) (hx1 : x < 1)
    (h1β : 1 < β) (heq₁ : α * Real.exp α = x * Real.exp (-x))
    (heq₂ : x * Real.exp (-x) = β * Real.exp (-β)) :
    1 / (x * (1 - x)) < 1 / (α * (1 + α)) + 1 / (β * (β - 1)) := by
  have hx0 : 0 < x := hα.trans hαx
  have hxβ : x < β := hx1.trans h1β
  have hα_ub : α < obtuseRecipAlphaUB x := lt_obtuseRecipAlphaUB hα hx0 hx1 heq₁
  have hβ_ub : β < obtuseRecipBetaUB x := lt_obtuseRecipBetaUB hx0 hxβ heq₂
  have htermA : 1 / (obtuseRecipAlphaUB x * (1 + obtuseRecipAlphaUB x)) < 1 / (α * (1 + α)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  have htermB : 1 / (obtuseRecipBetaUB x * (obtuseRecipBetaUB x - 1)) < 1 / (β * (β - 1)) := by
    have hβ_den_pos : 0 < β * (β - 1) := mul_pos (by linarith) (sub_pos.mpr h1β)
    apply one_div_lt_one_div_of_lt hβ_den_pos
    nlinarith
  have hub := obtuse_reciprocal_ub_ineq hx0 hx1
  linarith

/-! ### 5. Lambert-$W$ Real-Branch Correspondence and Concrete Witness -/

private lemma hasDerivAt_mul_exp (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u * Real.exp u) ((t + 1) * Real.exp t) t := by
  have h : HasDerivAt (fun u : ℝ ↦ u * Real.exp u) (1 * Real.exp t + t * Real.exp t) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_exp t)
  convert h using 1
  ring

private lemma hasDerivAt_mul_exp_neg (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u)) ((1 - t) * Real.exp (-t)) t := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    have h : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    convert h using 1
    ring
  have h : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u))
      (1 * Real.exp (-t) + t * (-Real.exp (-t))) t :=
    (hasDerivAt_id t).mul hexp
  convert h using 1
  ring

private lemma strictMonoOn_mul_exp :
    StrictMonoOn (fun u : ℝ ↦ u * Real.exp u) (Ici (-1)) :=
  strictMonoOn_of_hasDerivAt_pos (convex_Ici (-1))
    (fun t _ ↦ hasDerivAt_mul_exp t)
    fun t ht ↦ by
      rw [interior_Ici] at ht
      have ht1 : 0 < t + 1 := by linarith [ht.out]
      positivity

private lemma strictMonoOn_mul_exp_neg :
    StrictMonoOn (fun u : ℝ ↦ u * Real.exp (-u)) (Icc 0 1) :=
  strictMonoOn_of_hasDerivAt_pos (convex_Icc 0 1)
    (fun t _ ↦ hasDerivAt_mul_exp_neg t)
    fun t ht ↦ by
      rw [interior_Icc] at ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      positivity

private lemma strictAntiOn_mul_exp_neg :
    StrictAntiOn (fun u : ℝ ↦ u * Real.exp (-u)) (Ici 1) :=
  strictAntiOn_of_hasDerivAt_neg (convex_Ici 1)
    (fun t _ ↦ hasDerivAt_mul_exp_neg t)
    fun t ht ↦ by
      rw [interior_Ici] at ht
      have h1t : 1 - t < 0 := sub_neg.mpr ht
      exact mul_neg_of_neg_of_pos h1t (Real.exp_pos (-t))

/-- For every $x \in (0, 1)$, the level value $x e^{-x}$ lies strictly in $(0, e^{-1})$. -/
theorem mul_exp_neg_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * Real.exp (-x) ∈ Ioo 0 (Real.exp (-1)) := by
  refine ⟨by positivity, ?_⟩
  have hlt := strictMonoOn_mul_exp_neg ⟨hx0.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1
  simpa using hlt

private lemma existsUnique_principal_branch {c : ℝ} (hc0 : 0 < c) (hc1 : c < Real.exp (-1)) :
    ∃! α : ℝ, 0 < α ∧ α < 1 ∧ α * Real.exp α = c := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u * Real.exp u) (Icc 0 1) :=
    fun t _ ↦ (hasDerivAt_mul_exp t).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) * Real.exp 0 < c := by simpa using hc0
  have h1 : c < (1 : ℝ) * Real.exp 1 := by
    have hexp_lt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    simpa using hc1.trans hexp_lt
  obtain ⟨α, hα_oo, hα_eq⟩ := intermediate_value_Ioo zero_le_one hcont ⟨h0, h1⟩
  refine ⟨α, ⟨hα_oo.1, hα_oo.2, hα_eq⟩, ?_⟩
  rintro α' ⟨hα'0, hα'1, hα'eq⟩
  have hmem : α ∈ Ici (-1 : ℝ) := mem_Ici.mpr (by linarith [hα_oo.1])
  have hmem' : α' ∈ Ici (-1 : ℝ) := mem_Ici.mpr (by linarith)
  exact strictMonoOn_mul_exp.injOn hmem' hmem (hα'eq.trans hα_eq.symm)

private lemma existsUnique_lower_branch {c : ℝ} (hc0 : 0 < c) (hc1 : c < Real.exp (-1)) :
    ∃! β : ℝ, 1 < β ∧ β * Real.exp (-β) = c := by
  set M : ℝ := max 2 (5 / c)
  have hM2 : 2 ≤ M := le_max_left 2 (5 / c)
  have hM5 : 5 / c ≤ M := le_max_right 2 (5 / c)
  have hM_pos : 0 < M := by linarith
  have h1M : (1 : ℝ) ≤ M := by linarith
  have hM_lt : M * Real.exp (-M) < c := by
    have hadd : M / 2 + 1 ≤ Real.exp (M / 2) := Real.add_one_le_exp (M / 2)
    have hpow : (M / 2 + 1) ^ 2 ≤ Real.exp M := by
      calc
        (M / 2 + 1) ^ 2 ≤ Real.exp (M / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hadd 2
        _ = Real.exp M := by
          rw [← Real.exp_nat_mul]
          ring_nf
    have hquad : M ^ 2 / 4 < Real.exp M := by
      have : M ^ 2 / 4 < (M / 2 + 1) ^ 2 := by nlinarith
      linarith
    have hprod_lt : (M ^ 2 / 4) * Real.exp (-M) < 1 := by
      have hexp1 : Real.exp M * Real.exp (-M) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        (M ^ 2 / 4) * Real.exp (-M) < Real.exp M * Real.exp (-M) :=
          mul_lt_mul_of_pos_right hquad (Real.exp_pos (-M))
        _ = 1 := hexp1
    have hcM : 4 / M < c := by
      have h5 : 5 ≤ M * c := (div_le_iff₀ hc0).mp hM5
      have h4 : 4 < c * M := by linarith
      exact (div_lt_iff₀ hM_pos).mpr h4
    calc
      M * Real.exp (-M) = (4 / M) * ((M ^ 2 / 4) * Real.exp (-M)) := by
        field_simp [hM_pos.ne']
      _ < (4 / M) * 1 := mul_lt_mul_of_pos_left hprod_lt (by positivity)
      _ = 4 / M := mul_one _
      _ < c := hcM
  have hf1 : c < (1 : ℝ) * Real.exp (-1) := by simpa using hc1
  have hcont : ContinuousOn (fun u : ℝ ↦ u * Real.exp (-u)) (Icc 1 M) :=
    fun t _ ↦ (hasDerivAt_mul_exp_neg t).continuousAt.continuousWithinAt
  obtain ⟨β, hβ_oo, hβ_eq⟩ := intermediate_value_Ioo' h1M hcont ⟨hM_lt, hf1⟩
  refine ⟨β, ⟨hβ_oo.1, hβ_eq⟩, ?_⟩
  rintro β' ⟨hβ'1, hβ'eq⟩
  exact strictAntiOn_mul_exp_neg.injOn hβ'1.le hβ_oo.1.le (hβ'eq.trans hβ_eq.symm)

/-- Lower real Lambert-$W$ branch level-set correspondence for $x \in (0, 1)$: there exists a
unique $w < -1$ satisfying $w e^w = -x e^{-x}$ (namely $w = W_{-1}(-x e^{-x})$). -/
theorem existsUnique_neg_lower_branch_level {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃! w : ℝ, w < -1 ∧ w * Real.exp w = -(x * Real.exp (-x)) := by
  have hc := mul_exp_neg_mem_Ioo hx0 hx1
  obtain ⟨β, ⟨h1β, hβ_eq⟩, huniq⟩ := existsUnique_lower_branch hc.1 hc.2
  refine ⟨-β, ⟨by linarith, ?_⟩, ?_⟩
  · calc
      (-β) * Real.exp (-β) = -(β * Real.exp (-β)) := by ring
      _ = -(x * Real.exp (-x)) := by rw [hβ_eq]
  · intro w ⟨hw1, hw_eq⟩
    have hneg_w : 1 < -w := by linarith
    have hneg_eq : (-w) * Real.exp (-(-w)) = x * Real.exp (-x) := by
      rw [neg_neg]
      calc
        (-w) * Real.exp w = -(w * Real.exp w) := by ring
        _ = -(-(x * Real.exp (-x))) := by rw [hw_eq]
        _ = x * Real.exp (-x) := neg_neg _
    have heq_neg := huniq (-w) ⟨hneg_w, hneg_eq⟩
    linarith

/-- For every $x \in (0, 1)$, there exist unique partners $(\alpha, \beta)$ with
$0 < \alpha < x < 1 < \beta$ satisfying $\alpha e^\alpha = x e^{-x} = \beta e^{-\beta}$. -/
theorem existsUnique_obtuse_reciprocal_partners {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.1 < x ∧ 1 < p.2 ∧
      p.1 * Real.exp p.1 = x * Real.exp (-x) ∧ x * Real.exp (-x) = p.2 * Real.exp (-p.2) := by
  have hc := mul_exp_neg_mem_Ioo hx0 hx1
  obtain ⟨α, ⟨hα0, hα1, hα_eq⟩, hα_uniq⟩ := existsUnique_principal_branch hc.1 hc.2
  obtain ⟨β, ⟨h1β, hβ_eq⟩, hβ_uniq⟩ := existsUnique_lower_branch hc.1 hc.2
  have hαx : α < x := by
    have hlt_exp : x * Real.exp (-x) < x * Real.exp x :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hx0
    have hmul_lt : α * Real.exp α < x * Real.exp x := by linarith
    by_contra! hxα
    have hle := strictMonoOn_mul_exp.monotoneOn (by linarith : (-1 : ℝ) ≤ x)
      (by linarith : (-1 : ℝ) ≤ α) hxα
    linarith
  refine ⟨(α, β), ⟨hα0, hαx, h1β, hα_eq, hβ_eq.symm⟩, ?_⟩
  rintro ⟨α', β'⟩ ⟨hα'0, hα'x, h1β', hα'eq, hβ'eq⟩
  have h1 : α' = α := hα_uniq α' ⟨hα'0, hα'x.trans hx1, hα'eq⟩
  have h2 : β' = β := hβ_uniq β' ⟨h1β', hβ'eq.symm⟩
  exact Prod.ext h1 h2

/-- Active joint-satisfiability witness for `obtuse_reciprocal_ineq` at $x = 1 / 2$. -/
theorem obtuse_reciprocal_ineq_witness :
    ∃ α x β : ℝ, 0 < α ∧ α < x ∧ x < 1 ∧ 1 < β ∧
      α * Real.exp α = x * Real.exp (-x) ∧ x * Real.exp (-x) = β * Real.exp (-β) ∧
      1 / (x * (1 - x)) < 1 / (α * (1 + α)) + 1 / (β * (β - 1)) := by
  obtain ⟨⟨α, β⟩, ⟨hα0, hαx, h1β, heq₁, heq₂⟩, _⟩ :=
    existsUnique_obtuse_reciprocal_partners (x := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨α, 1 / 2, β, hα0, hαx, by norm_num, h1β, heq₁, heq₂,
    obtuse_reciprocal_ineq hα0 hαx (by norm_num) h1β heq₁ heq₂⟩

end Papers.arxiv_2606_14698

end

end
