module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio Barbosa, Fernando Nogueira, "New
   ideas to the design of algorithms based on derivatives", arXiv:2601.06146 (v1),
   https://arxiv.org/abs/2601.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cardano's Equations and Closest Real Cubic Root Selection

This module formalizes under standard Lean axioms the algebraic reduction of a general real cubic
equation $a x^3 + b x^2 + c x + d = 0$ ($a \neq 0$) to its depressed form $t^3 + p t + q = 0$
(`Real.depressedCubic`), Cardano's closed-form radical and trigonometric root formulas built atop
`PaperLib.Analysis.Real.CardanoCubic` (`Real.signedCbrt`, `Real.depressedCubicRadicand`,
`Real.cardanoRoot`), the complete three-regime root classification governed by the Cardano
discriminant $\Delta = (q / 2)^2 + (p / 3)^3$, and the closest-real-root selector
$\mathrm{RootOf}$ used by the Cubic Newton-Raphson (C-NR) iteration.

## Main declarations

* `Papers.arxiv_2601_06146.depressedCubicP`, `Papers.arxiv_2601_06146.depressedCubicQ`,
  `Papers.arxiv_2601_06146.cardanoBackSub`,
  `Papers.arxiv_2601_06146.evalCubic_cardanoBackSub`,
  `Papers.arxiv_2601_06146.cardanoBackSub_root_iff`: depressed-cubic coefficients $p, q$,
  Tschirnhaus back-substitution $x = t - b / (3 a)$, and equivalence of real roots with
  `Real.depressedCubic`.
* `Papers.arxiv_2601_06146.depressedCubicRadicand_eq_sq_add_cube`,
  `Papers.arxiv_2601_06146.cubicCardanoDisc`, `Papers.arxiv_2601_06146.cubicCardanoDisc_eq`,
  `Papers.arxiv_2601_06146.cubic_discr_eq_neg_mul_cubicCardanoDisc`: Cardano discriminant
  $\Delta = (q / 2)^2 + (p / 3)^3$ via `Real.depressedCubicRadicand` and its exact identity
  $\mathrm{discr} = -108 a^4 \Delta$ with `Cubic.discr`.
* `Papers.arxiv_2601_06146.cardanoGeneralRoot`,
  `Papers.arxiv_2601_06146.evalCubic_cardanoGeneralRoot`: Cardano's closed-form real root for the
  general cubic via `Real.cardanoRoot` when $\Delta \ge 0$.
* `Papers.arxiv_2601_06146.cubic_eq_zero_iff_eq_cardanoGeneralRoot_of_pos`,
  `Papers.arxiv_2601_06146.realCubicRootSet_eq_singleton_of_pos`,
  `Papers.arxiv_2601_06146.existsUnique_realCubicRoot_of_pos`,
  `Papers.arxiv_2601_06146.exists_complex_conj_roots_of_pos`: unique real root and pair of
  non-real complex conjugate roots in the regime $\Delta > 0$.
* `Papers.arxiv_2601_06146.cardanoRepeatedRoot`,
  `Papers.arxiv_2601_06146.cubic_toPoly_eq_mul_sq_of_eq_zero`,
  `Papers.arxiv_2601_06146.evalCubic_cardanoRepeatedRoot_of_eq_zero`,
  `Papers.arxiv_2601_06146.realCubicRootSet_eq_pair_of_eq_zero`: repeated-root factorization and
  real root set in the boundary regime $\Delta = 0$.
* `Papers.arxiv_2601_06146.cardanoTrigDepressedRoot`,
  `Papers.arxiv_2601_06146.cardanoTrigGeneralRoot`,
  `Papers.arxiv_2601_06146.evalDepressedCubic_cardanoTrigDepressedRoot`,
  `Papers.arxiv_2601_06146.evalCubic_cardanoTrigGeneralRoot`,
  `Papers.arxiv_2601_06146.cardanoTrigGeneralRoot_injective`,
  `Papers.arxiv_2601_06146.cubic_toPoly_eq_prod_cardanoTrigGeneralRoot`,
  `Papers.arxiv_2601_06146.cubic_toPoly_eq_finset_prod_cardanoTrigGeneralRoot`,
  `Papers.arxiv_2601_06146.realCubicRootSet_eq_range_cardanoTrigGeneralRoot`: Vieta-Cardano
  trigonometric formula yielding three distinct real roots when $\Delta < 0$.
* `Papers.arxiv_2601_06146.realCubicRootFinset`,
  `Papers.arxiv_2601_06146.mem_realCubicRootFinset_iff`,
  `Papers.arxiv_2601_06146.realCubicRootFinset_nonempty`,
  `Papers.arxiv_2601_06146.closestRealCubicRoot`,
  `Papers.arxiv_2601_06146.evalCubic_closestRealCubicRoot`,
  `Papers.arxiv_2601_06146.abs_closestRealCubicRoot_sub_le`,
  `Papers.arxiv_2601_06146.closestRealCubicRoot_le_of_abs_eq`,
  `Papers.arxiv_2601_06146.closestRealCubicRoot_eq_cardanoGeneralRoot_of_pos`,
  `Papers.arxiv_2601_06146.closestRealCubicRoot_self`: finite set of real cubic roots across all
  regimes and canonical closest-real-root selector $\mathrm{RootOf}$.

## Source correspondence

* `barbosa_et_al.tex` (`arXiv:2601.06146v1`):
  - Appendix "Summary of Cardano's Equations" (lines 629–693): general cubic
    `\label{cubic_general}`, substitution $x = t - b / (3 a)$, depressed cubic
    `\label{depressed_cubic}` with formulas for $p, q$, discriminant $\Delta$, radical solution
    `\label{eq:cardano_t}`, back-substitution, and three-regime root classification ($\Delta > 0$,
    $\Delta = 0$, $\Delta < 0$).
  - Section 4 "Formulation of Cubic NR Method" (lines 360–369): closest-real-root operator
    $\mathrm{RootOf}[a_3(x_n) x^3 + a_2(x_n) x^2 + a_1(x_n) x + a_0(x_n)]$ in `\label{cubica}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_06146

/-! ### General and depressed cubic reduction and Cardano discriminant -/

/-- Linear coefficient $p = (3 a c - b^2) / (3 a^2)$ of the depressed cubic obtained from
$a x^3 + b x^2 + c x + d = 0$ via $x = t - b / (3 a)$. -/
noncomputable def depressedCubicP (a b c : ℝ) : ℝ :=
  (3 * a * c - b ^ 2) / (3 * a ^ 2)

/-- Definitional expansion of `depressedCubicP`. -/
theorem depressedCubicP_def (a b c : ℝ) :
    depressedCubicP a b c = (3 * a * c - b ^ 2) / (3 * a ^ 2) := by rfl

/-- Constant term $q = (2 b^3 - 9 a b c + 27 a^2 d) / (27 a^3)$ of the depressed cubic obtained
from $a x^3 + b x^2 + c x + d = 0$ via $x = t - b / (3 a)$. -/
noncomputable def depressedCubicQ (a b c d : ℝ) : ℝ :=
  (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) / (27 * a ^ 3)

/-- Definitional expansion of `depressedCubicQ`. -/
theorem depressedCubicQ_def (a b c d : ℝ) :
    depressedCubicQ a b c d = (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) / (27 * a ^ 3) := by rfl

/-- Cardano's Tschirnhaus back-substitution $x = t - b / (3 a)$ mapping a depressed-cubic variable
$t$ to the general-cubic variable $x$. -/
noncomputable def cardanoBackSub (a b t : ℝ) : ℝ :=
  t - b / (3 * a)

/-- Definitional expansion of `cardanoBackSub`. -/
theorem cardanoBackSub_def (a b t : ℝ) :
    cardanoBackSub a b t = t - b / (3 * a) := by rfl

/-- Inverse cancellation `cardanoBackSub a b (x + b / (3 * a)) = x`. -/
@[simp, grind =]
theorem cardanoBackSub_add_div (a b x : ℝ) :
    cardanoBackSub a b (x + b / (3 * a)) = x := by
  rw [cardanoBackSub_def]
  ring

/-- Inverse cancellation `cardanoBackSub a b t + b / (3 * a) = t`. -/
@[simp, grind =]
theorem add_div_cardanoBackSub (a b t : ℝ) :
    cardanoBackSub a b t + b / (3 * a) = t := by
  rw [cardanoBackSub_def]
  ring

/-- `cardanoBackSub a b` is injective in the depressed variable `t`. -/
theorem cardanoBackSub_injective (a b : ℝ) : Function.Injective (cardanoBackSub a b) := by
  intro t₁ t₂ h
  rw [cardanoBackSub_def, cardanoBackSub_def] at h
  linarith

/-- Polynomial evaluation bridge for `(_root_.Cubic.mk a b c d).toPoly` over `ℝ`. -/
@[simp, grind =]
theorem eval_cubic_toPoly (a b c d x : ℝ) :
    (_root_.Cubic.mk a b c d).toPoly.eval x = a * x ^ 3 + b * x ^ 2 + c * x + d := by
  simp [_root_.Cubic.toPoly]

/-- Polynomial evaluation bridge between `(_root_.Cubic.mk 1 0 p q).toPoly` and
`Real.depressedCubic p q`. -/
theorem eval_depressed_cubic_toPoly (p q t : ℝ) :
    (_root_.Cubic.mk (1 : ℝ) 0 p q).toPoly.eval t = Real.depressedCubic p q t := by
  rw [eval_cubic_toPoly, Real.depressedCubic_def]
  ring

/-- Depressed-cubic Tschirnhaus reduction identity: for $a \neq 0$, substituting
$x = t - b / (3 a)$ into $a x^3 + b x^2 + c x + d$ eliminates the quadratic term and yields
$a (t^3 + p t + q)$. -/
theorem evalCubic_cardanoBackSub {a : ℝ} (ha : a ≠ 0) (b c d t : ℝ) :
    a * (cardanoBackSub a b t) ^ 3 + b * (cardanoBackSub a b t) ^ 2 +
        c * (cardanoBackSub a b t) + d =
      a * Real.depressedCubic (depressedCubicP a b c) (depressedCubicQ a b c d) t := by
  rw [cardanoBackSub_def, Real.depressedCubic_def, depressedCubicP_def, depressedCubicQ_def]
  field_simp [ha]
  ring

/-- Equivalence between roots of the general cubic $a x^3 + b x^2 + c x + d = 0$ ($a \neq 0$) and
roots of the associated depressed cubic at $t = x + b / (3 a)$. -/
theorem cardanoBackSub_root_iff {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔
      Real.depressedCubic (depressedCubicP a b c) (depressedCubicQ a b c d)
        (x + b / (3 * a)) = 0 := by
  have hsub := evalCubic_cardanoBackSub ha b c d (x + b / (3 * a))
  rw [cardanoBackSub_add_div] at hsub
  rw [hsub, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left ha, Or.inr⟩

/-- Algebraic identity equating `Real.depressedCubicRadicand p q = q^2 / 4 + p^3 / 27` to the
normalized display $(q / 2)^2 + (p / 3)^3$. -/
theorem depressedCubicRadicand_eq_sq_add_cube (p q : ℝ) :
    Real.depressedCubicRadicand p q = (q / 2) ^ 2 + (p / 3) ^ 3 := by
  rw [Real.depressedCubicRadicand_def]
  ring

/-- Cardano discriminant $\Delta = (q / 2)^2 + (p / 3)^3$ of a general real cubic
$a x^3 + b x^2 + c x + d$, defined via `Real.depressedCubicRadicand` on its depressed coefficients
$p$ and $q$. -/
noncomputable def cubicCardanoDisc (a b c d : ℝ) : ℝ :=
  Real.depressedCubicRadicand (depressedCubicP a b c) (depressedCubicQ a b c d)

/-- Definitional expansion of `cubicCardanoDisc`. -/
theorem cubicCardanoDisc_def (a b c d : ℝ) :
    cubicCardanoDisc a b c d =
      Real.depressedCubicRadicand (depressedCubicP a b c) (depressedCubicQ a b c d) := by rfl

/-- Normalized power display $\Delta = (q / 2)^2 + (p / 3)^3$ for `cubicCardanoDisc`. -/
theorem cubicCardanoDisc_eq (a b c d : ℝ) :
    cubicCardanoDisc a b c d =
      (depressedCubicQ a b c d / 2) ^ 2 + (depressedCubicP a b c / 3) ^ 3 := by
  rw [cubicCardanoDisc_def, depressedCubicRadicand_eq_sq_add_cube]

/-- At $a = 0$, the totalized depressed coefficients vanish, so `cubicCardanoDisc 0 b c d = 0`. -/
@[simp, grind =]
theorem cubicCardanoDisc_zero_left (b c d : ℝ) :
    cubicCardanoDisc 0 b c d = 0 := by
  simp [cubicCardanoDisc_def, Real.depressedCubicRadicand_def, depressedCubicP_def,
    depressedCubicQ_def]

/-- Exact algebraic bridge between Mathlib's polynomial discriminant `Cubic.discr` and the Cardano
discriminant `cubicCardanoDisc`: for $a \neq 0$, $\mathrm{discr} = -108 a^4 \Delta$. -/
theorem cubic_discr_eq_neg_mul_cubicCardanoDisc {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (_root_.Cubic.mk a b c d).discr = -108 * a ^ 4 * cubicCardanoDisc a b c d := by
  rw [_root_.Cubic.discr, cubicCardanoDisc_eq, depressedCubicP_def, depressedCubicQ_def]
  field_simp [ha]
  ring

/-! ### Cardano's closed-form solution for the general cubic -/

/-- Cardano's closed-form real solution $x = t - b / (3 a)$ for the general cubic
$a x^3 + b x^2 + c x + d = 0$, built from `Real.cardanoRoot` on the depressed cubic. -/
noncomputable def cardanoGeneralRoot (a b c d : ℝ) : ℝ :=
  cardanoBackSub a b (Real.cardanoRoot (depressedCubicP a b c) (depressedCubicQ a b c d))

/-- Definitional expansion of `cardanoGeneralRoot`. -/
theorem cardanoGeneralRoot_def (a b c d : ℝ) :
    cardanoGeneralRoot a b c d =
      cardanoBackSub a b
        (Real.cardanoRoot (depressedCubicP a b c) (depressedCubicQ a b c d)) := by rfl

/-- Whenever $a \neq 0$ and `0 ≤ cubicCardanoDisc a b c d`, `cardanoGeneralRoot a b c d` is a real
root of $a x^3 + b x^2 + c x + d = 0$. -/
theorem evalCubic_cardanoGeneralRoot {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : 0 ≤ cubicCardanoDisc a b c d) :
    a * (cardanoGeneralRoot a b c d) ^ 3 + b * (cardanoGeneralRoot a b c d) ^ 2 +
      c * (cardanoGeneralRoot a b c d) + d = 0 := by
  have hdisc : Real.depressedCubicDiscriminant (depressedCubicP a b c)
      (depressedCubicQ a b c d) ≤ 0 :=
    (Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos _ _).mp
      (by rwa [cubicCardanoDisc_def] at hDelta)
  rw [cardanoGeneralRoot_def, evalCubic_cardanoBackSub ha,
    Real.depressedCubic_cardanoRoot hdisc, mul_zero]

/-! ### Regime $\Delta > 0$: unique real root and complex conjugate pair -/

/-- When $a \neq 0$ and `0 < cubicCardanoDisc a b c d`, a real number $x$ satisfies
$a x^3 + b x^2 + c x + d = 0$ if and only if $x = \mathrm{cardanoGeneralRoot}\ a\ b\ c\ d$. -/
theorem cubic_eq_zero_iff_eq_cardanoGeneralRoot_of_pos {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : 0 < cubicCardanoDisc a b c d) (x : ℝ) :
    a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔ x = cardanoGeneralRoot a b c d := by
  have hdisc : Real.depressedCubicDiscriminant (depressedCubicP a b c)
      (depressedCubicQ a b c d) < 0 := by
    have hR : 0 < Real.depressedCubicRadicand (depressedCubicP a b c)
        (depressedCubicQ a b c d) := by rwa [cubicCardanoDisc_def] at hDelta
    rw [Real.depressedCubicRadicand_eq_neg_discriminant_div] at hR
    linarith
  rw [cardanoBackSub_root_iff ha,
    Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hdisc,
    cardanoGeneralRoot_def, cardanoBackSub_def]
  constructor <;> intro h <;> linarith

/-- In the regime $\Delta > 0$ with $a \neq 0$, the real root locus of
$a x^3 + b x^2 + c x + d = 0$ is the singleton `{cardanoGeneralRoot a b c d}`. -/
theorem realCubicRootSet_eq_singleton_of_pos {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : 0 < cubicCardanoDisc a b c d) :
    {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} = {cardanoGeneralRoot a b c d} := by
  ext x
  exact cubic_eq_zero_iff_eq_cardanoGeneralRoot_of_pos ha hDelta x

/-- In the regime $\Delta > 0$ with $a \neq 0$, there exists a unique real root of
$a x^3 + b x^2 + c x + d = 0$. -/
theorem existsUnique_realCubicRoot_of_pos {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : 0 < cubicCardanoDisc a b c d) :
    ∃! x : ℝ, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 :=
  ⟨cardanoGeneralRoot a b c d,
    evalCubic_cardanoGeneralRoot ha hDelta.le,
    fun x hx ↦ (cubic_eq_zero_iff_eq_cardanoGeneralRoot_of_pos ha hDelta x).mp hx⟩

/-- Express $c$ and $d$ in terms of $a, b$ and the depressed coefficients $p, q$ for $a \neq 0$. -/
private lemma coeff_c_d_of_depressed {a b c d : ℝ} (ha : a ≠ 0) :
    c = a * depressedCubicP a b c + b ^ 2 / (3 * a) ∧
      d = a * depressedCubicQ a b c d + b * depressedCubicP a b c / 3 +
        b ^ 3 / (27 * a ^ 2) := by
  rw [depressedCubicP_def, depressedCubicQ_def]
  refine ⟨?_, ?_⟩ <;> · field_simp [ha]; ring

private lemma cardano_radicals_relations {p q : ℝ}
    (hDelta : 0 ≤ Real.depressedCubicRadicand p q) :
    let s := √(Real.depressedCubicRadicand p q)
    let u := Real.signedCbrt (-q / 2 + s)
    let v := Real.signedCbrt (-q / 2 - s)
    u ^ 3 + v ^ 3 = -q ∧ u * v = -p / 3 := by
  intro s u v
  have hu3 : u ^ 3 = -q / 2 + s := Real.signedCbrt_pow_three _
  have hv3 : v ^ 3 = -q / 2 - s := Real.signedCbrt_pow_three _
  have hs2 : s ^ 2 = Real.depressedCubicRadicand p q := Real.sq_sqrt hDelta
  refine ⟨by linarith, ?_⟩
  have hprod : (-q / 2 + s) * (-q / 2 - s) = (-p / 3) ^ 3 := by
    calc
      (-q / 2 + s) * (-q / 2 - s) = (q / 2) ^ 2 - s ^ 2 := by ring
      _ = (q / 2) ^ 2 - ((q / 2) ^ 2 + (p / 3) ^ 3) := by
        rw [hs2, depressedCubicRadicand_eq_sq_add_cube]
      _ = (-p / 3) ^ 3 := by ring
  change Real.signedCbrt (-q / 2 + s) * Real.signedCbrt (-q / 2 - s) = -p / 3
  rw [← Real.signedCbrt_mul, hprod, Real.signedCbrt_cube]

/-- In the regime $\Delta > 0$ with $a \neq 0$, the cubic polynomial factors over `ℂ` into the real
root `cardanoGeneralRoot a b c d` and a pair of strictly non-real complex conjugate roots
$z, \bar{z}$ (`z.im ≠ 0`). -/
theorem exists_complex_conj_roots_of_pos {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : 0 < cubicCardanoDisc a b c d) :
    ∃ z : ℂ, z.im ≠ 0 ∧
      Polynomial.map (algebraMap ℝ ℂ) ((_root_.Cubic.mk a b c d).toPoly) =
        Polynomial.C (a : ℂ) *
          (Polynomial.X - Polynomial.C (cardanoGeneralRoot a b c d : ℂ)) *
          (Polynomial.X - Polynomial.C z) *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
  obtain ⟨hc, hd⟩ := coeff_c_d_of_depressed (b := b) (c := c) (d := d) ha
  set p := depressedCubicP a b c
  set q := depressedCubicQ a b c d
  have hR_pos : 0 < Real.depressedCubicRadicand p q := by
    rwa [cubicCardanoDisc_def] at hDelta
  obtain ⟨hsum, hprod⟩ := cardano_radicals_relations hR_pos.le
  set s := √(Real.depressedCubicRadicand p q)
  set u := Real.signedCbrt (-q / 2 + s)
  set v := Real.signedCbrt (-q / 2 - s)
  set α : ℝ := -(u + v) / 2 - b / (3 * a)
  set β : ℝ := Real.sqrt 3 / 2 * (u - v)
  refine ⟨(α : ℂ) + Complex.I * (β : ℂ), ?_, ?_⟩
  · have hs_pos : 0 < s := Real.sqrt_pos.mpr hR_pos
    have hv_lt_u : v < u := Real.strictMono_signedCbrt (by linarith)
    have hβ_pos : 0 < β := mul_pos (by positivity) (sub_pos.mpr hv_lt_u)
    simpa [β] using hβ_pos.ne'
  · rw [← _root_.Cubic.map_toPoly, _root_.Cubic.C_mul_prod_X_sub_C_eq]
    congr 1
    have hconj : starRingEnd ℂ ((α : ℂ) + Complex.I * (β : ℂ)) =
        (α : ℂ) - Complex.I * (β : ℂ) := by
      simp [sub_eq_add_neg]
    rw [hconj]
    have hx₀_eq : cardanoGeneralRoot a b c d = u + v - b / (3 * a) := by
      rw [cardanoGeneralRoot_def, cardanoBackSub_def, Real.cardanoRoot_def]
    set x₀ : ℝ := cardanoGeneralRoot a b c d
    have hβ2 : β ^ 2 = 3 / 4 * (u - v) ^ 2 := by
      calc
        β ^ 2 = (Real.sqrt 3) ^ 2 / 4 * (u - v) ^ 2 := by ring
        _ = 3 / 4 * (u - v) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    have hp : p = -3 * (u * v) := by linarith
    have hq : q = -(u ^ 3 + v ^ 3) := by linarith
    have hb_re : b = a * -(x₀ + 2 * α) := by
      rw [hx₀_eq]
      dsimp only [α]
      field_simp [ha]
      ring
    have hc_re : c = a * (2 * x₀ * α + α ^ 2 + β ^ 2) := by
      rw [hc, hp, hx₀_eq, hβ2]
      dsimp only [α]
      field_simp [ha]
      ring
    have hd_re : d = a * -(x₀ * (α ^ 2 + β ^ 2)) := by
      rw [hd, hp, hq, hx₀_eq, hβ2]
      dsimp only [α]
      field_simp [ha]
      ring
    have hz_sum : (x₀ : ℂ) + ((α : ℂ) + Complex.I * (β : ℂ)) +
        ((α : ℂ) - Complex.I * (β : ℂ)) = ((x₀ + 2 * α : ℝ) : ℂ) := by
      push_cast
      ring
    have hz_quad : (x₀ : ℂ) * ((α : ℂ) + Complex.I * (β : ℂ)) +
        (x₀ : ℂ) * ((α : ℂ) - Complex.I * (β : ℂ)) +
        ((α : ℂ) + Complex.I * (β : ℂ)) * ((α : ℂ) - Complex.I * (β : ℂ)) =
          ((2 * x₀ * α + α ^ 2 + β ^ 2 : ℝ) : ℂ) := by
      calc
        _ = 2 * (x₀ : ℂ) * (α : ℂ) + ((α : ℂ) ^ 2 - Complex.I ^ 2 * (β : ℂ) ^ 2) := by ring
        _ = ((2 * x₀ * α + α ^ 2 + β ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq]
          push_cast
          ring
    have hz_prod : (x₀ : ℂ) * ((α : ℂ) + Complex.I * (β : ℂ)) *
        ((α : ℂ) - Complex.I * (β : ℂ)) = ((x₀ * (α ^ 2 + β ^ 2) : ℝ) : ℂ) := by
      calc
        _ = (x₀ : ℂ) * ((α : ℂ) ^ 2 - Complex.I ^ 2 * (β : ℂ) ^ 2) := by ring
        _ = ((x₀ * (α ^ 2 + β ^ 2) : ℝ) : ℂ) := by
          rw [Complex.I_sq]
          push_cast
          ring
    refine _root_.Cubic.ext rfl ?_ ?_ ?_
    · change (b : ℂ) = (a : ℂ) * -((x₀ : ℂ) + ((α : ℂ) + Complex.I * (β : ℂ)) +
        ((α : ℂ) - Complex.I * (β : ℂ)))
      rw [hz_sum, hb_re]; push_cast; ring
    · change (c : ℂ) = (a : ℂ) * ((x₀ : ℂ) * ((α : ℂ) + Complex.I * (β : ℂ)) +
        (x₀ : ℂ) * ((α : ℂ) - Complex.I * (β : ℂ)) +
        ((α : ℂ) + Complex.I * (β : ℂ)) * ((α : ℂ) - Complex.I * (β : ℂ)))
      rw [hz_quad, hc_re]; push_cast; ring
    · change (d : ℂ) = (a : ℂ) * -((x₀ : ℂ) * ((α : ℂ) + Complex.I * (β : ℂ)) *
        ((α : ℂ) - Complex.I * (β : ℂ)))
      rw [hz_prod, hd_re]; push_cast; ring

/-! ### Regime $\Delta = 0$: repeated real roots -/

/-- Repeated real root $x = -\sqrt[3]{-q / 2} - b / (3 a)$ of $a x^3 + b x^2 + c x + d = 0$ in the
boundary regime $\Delta = 0$. -/
noncomputable def cardanoRepeatedRoot (a b c d : ℝ) : ℝ :=
  cardanoBackSub a b (-Real.signedCbrt (-depressedCubicQ a b c d / 2))

/-- Definitional expansion of `cardanoRepeatedRoot`. -/
theorem cardanoRepeatedRoot_def (a b c d : ℝ) :
    cardanoRepeatedRoot a b c d =
      cardanoBackSub a b (-Real.signedCbrt (-depressedCubicQ a b c d / 2)) := by rfl

/-- In the boundary regime $\Delta = 0$ with $a \neq 0$, the cubic polynomial factors over `ℝ[X]` as
`C a * (X - C (cardanoGeneralRoot a b c d)) * (X - C (cardanoRepeatedRoot a b c d)) ^ 2`, showing
that all roots are real and at least two coincide. -/
theorem cubic_toPoly_eq_mul_sq_of_eq_zero {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : cubicCardanoDisc a b c d = 0) :
    (_root_.Cubic.mk a b c d).toPoly =
      Polynomial.C a *
        (Polynomial.X - Polynomial.C (cardanoGeneralRoot a b c d)) *
        (Polynomial.X - Polynomial.C (cardanoRepeatedRoot a b c d)) ^ 2 := by
  obtain ⟨hc, hd⟩ := coeff_c_d_of_depressed (b := b) (c := c) (d := d) ha
  set p := depressedCubicP a b c
  set q := depressedCubicQ a b c d
  set u := Real.signedCbrt (-q / 2)
  have hu3 : u ^ 3 = -q / 2 := Real.signedCbrt_pow_three _
  have hq : q = -2 * u ^ 3 := by linarith
  have hp3 : (p / 3) ^ 3 = (-u ^ 2) ^ 3 := by
    have hdisc : (q / 2) ^ 2 + (p / 3) ^ 3 = 0 := by
      rwa [cubicCardanoDisc_eq] at hDelta
    rw [hq] at hdisc
    linarith [show ((-2 * u ^ 3) / 2) ^ 2 = -((-u ^ 2) ^ 3) by ring]
  have hp_div : p / 3 = -u ^ 2 := by
    have := congr_arg Real.signedCbrt hp3
    simpa only [Real.signedCbrt_cube] using this
  have hp : p = -3 * u ^ 2 := by linarith
  have hx₁ : cardanoGeneralRoot a b c d = 2 * u - b / (3 * a) := by
    have hrad : Real.depressedCubicRadicand p q = 0 := by
      rwa [cubicCardanoDisc_def] at hDelta
    rw [cardanoGeneralRoot_def, cardanoBackSub_def, Real.cardanoRoot_def, hrad, Real.sqrt_zero,
      add_zero, sub_zero]
    change u + u - b / (3 * a) = 2 * u - b / (3 * a)
    ring
  have hx₂ : cardanoRepeatedRoot a b c d = -u - b / (3 * a) := by
    rw [cardanoRepeatedRoot_def, cardanoBackSub_def]
  rw [sq, ← mul_assoc, _root_.Cubic.C_mul_prod_X_sub_C_eq]
  congr 1
  refine _root_.Cubic.ext rfl ?_ ?_ ?_ <;> dsimp only
  · rw [hx₁, hx₂]; field_simp [ha]; ring
  · rw [hx₁, hx₂, hc, hp]; field_simp [ha]; ring
  · rw [hx₁, hx₂, hd, hp, hq]; field_simp [ha]; ring

/-- In the boundary regime $\Delta = 0$ with $a \neq 0$, `cardanoRepeatedRoot a b c d` is a real
root of $a x^3 + b x^2 + c x + d = 0$. -/
theorem evalCubic_cardanoRepeatedRoot_of_eq_zero {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : cubicCardanoDisc a b c d = 0) :
    a * (cardanoRepeatedRoot a b c d) ^ 3 + b * (cardanoRepeatedRoot a b c d) ^ 2 +
      c * (cardanoRepeatedRoot a b c d) + d = 0 := by
  rw [← eval_cubic_toPoly, cubic_toPoly_eq_mul_sq_of_eq_zero ha hDelta]
  simp

/-- In the boundary regime $\Delta = 0$ with $a \neq 0$, the set of real roots of
$a x^3 + b x^2 + c x + d = 0$ is `{cardanoGeneralRoot a b c d, cardanoRepeatedRoot a b c d}`. -/
theorem realCubicRootSet_eq_pair_of_eq_zero {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : cubicCardanoDisc a b c d = 0) :
    {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} =
      {cardanoGeneralRoot a b c d, cardanoRepeatedRoot a b c d} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← eval_cubic_toPoly, cubic_toPoly_eq_mul_sq_of_eq_zero ha hDelta]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_assoc, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left ha, Or.inr⟩

/-! ### Regime $\Delta < 0$: trigonometric Cardano-Vieta formula -/

/-- When `Real.depressedCubicRadicand p q < 0`, the depressed linear coefficient satisfies
`p < 0`. -/
theorem neg_of_depressedCubicRadicand_neg {p q : ℝ}
    (hDelta : Real.depressedCubicRadicand p q < 0) : p < 0 := by
  rw [depressedCubicRadicand_eq_sq_add_cube] at hDelta
  have hp3 : (p / 3) ^ 3 < 0 := by nlinarith [sq_nonneg (q / 2)]
  have hp_div : p / 3 < 0 := by
    by_contra hge
    push Not at hge
    linarith [pow_nonneg hge 3]
  linarith

/-- When `cubicCardanoDisc a b c d < 0`, the depressed linear coefficient satisfies
`depressedCubicP a b c < 0`. -/
theorem depressedCubicP_neg_of_neg {a b c d : ℝ} (hDelta : cubicCardanoDisc a b c d < 0) :
    depressedCubicP a b c < 0 := by
  rw [cubicCardanoDisc_def] at hDelta
  exact neg_of_depressedCubicRadicand_neg hDelta

/-- When `Real.depressedCubicRadicand p q < 0`, the normalized cosine argument
$-q / (2 \sqrt{-p / 3}^3)$ lies strictly inside $(-1, 1)$. -/
theorem abs_div_lt_one_of_depressedCubicRadicand_neg {p q : ℝ}
    (hDelta : Real.depressedCubicRadicand p q < 0) :
    |-q / (2 * Real.sqrt (-p / 3) ^ 3)| < 1 := by
  have hp : p < 0 := neg_of_depressedCubicRadicand_neg hDelta
  set r := Real.sqrt (-p / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = -p / 3 := Real.sq_sqrt (by linarith)
  have h2r3_pos : 0 < 2 * r ^ 3 := by positivity
  have hsq : (-q) ^ 2 < (2 * r ^ 3) ^ 2 := by
    rw [depressedCubicRadicand_eq_sq_add_cube] at hDelta
    have h4 : (2 * r ^ 3) ^ 2 = -4 * (p / 3) ^ 3 := by
      calc
        (2 * r ^ 3) ^ 2 = 4 * (r ^ 2) ^ 3 := by ring
        _ = 4 * (-p / 3) ^ 3 := by rw [hr2]
        _ = -4 * (p / 3) ^ 3 := by ring
    nlinarith
  have habs : |-q| < 2 * r ^ 3 := abs_lt_of_sq_lt_sq hsq h2r3_pos.le
  rw [abs_div, abs_of_pos h2r3_pos, div_lt_one h2r3_pos]
  exact habs

/-- When `cubicCardanoDisc a b c d < 0`, the arccosine argument for the general cubic satisfies
`|-depressedCubicQ a b c d / (2 * Real.sqrt (-depressedCubicP a b c / 3) ^ 3)| < 1`. -/
theorem abs_depressedCubicQ_div_lt_one_of_neg {a b c d : ℝ}
    (hDelta : cubicCardanoDisc a b c d < 0) :
    |-depressedCubicQ a b c d / (2 * Real.sqrt (-depressedCubicP a b c / 3) ^ 3)| < 1 := by
  rw [cubicCardanoDisc_def] at hDelta
  exact abs_div_lt_one_of_depressedCubicRadicand_neg hDelta

/-- Trigonometric Vieta-Cardano formula for the three real roots ($k \in \{0, 1, 2\}$) of the
depressed cubic $t^3 + p t + q = 0$ in the casus irreducibilis regime $\Delta < 0$. -/
noncomputable def cardanoTrigDepressedRoot (p q : ℝ) (k : Fin 3) : ℝ :=
  2 * Real.sqrt (-p / 3) *
    Real.cos ((Real.arccos (-q / (2 * Real.sqrt (-p / 3) ^ 3)) + 2 * Real.pi * (k : ℝ)) / 3)

/-- Definitional expansion of `cardanoTrigDepressedRoot`. -/
theorem cardanoTrigDepressedRoot_def (p q : ℝ) (k : Fin 3) :
    cardanoTrigDepressedRoot p q k =
      2 * Real.sqrt (-p / 3) *
        Real.cos
          ((Real.arccos (-q / (2 * Real.sqrt (-p / 3) ^ 3)) +
            2 * Real.pi * (k : ℝ)) / 3) := by rfl

/-- Trigonometric Vieta-Cardano formula for the three real roots ($k \in \{0, 1, 2\}$) of the
general cubic $a x^3 + b x^2 + c x + d = 0$ in the regime $\Delta < 0$. -/
noncomputable def cardanoTrigGeneralRoot (a b c d : ℝ) (k : Fin 3) : ℝ :=
  cardanoBackSub a b
    (cardanoTrigDepressedRoot (depressedCubicP a b c) (depressedCubicQ a b c d) k)

/-- Definitional expansion of `cardanoTrigGeneralRoot`. -/
theorem cardanoTrigGeneralRoot_def (a b c d : ℝ) (k : Fin 3) :
    cardanoTrigGeneralRoot a b c d k =
      cardanoBackSub a b
        (cardanoTrigDepressedRoot (depressedCubicP a b c) (depressedCubicQ a b c d) k) := by rfl

/-- When `Real.depressedCubicRadicand p q < 0`, each `cardanoTrigDepressedRoot p q k`
($k \in \mathrm{Fin}\ 3$) is a real root of $t^3 + p t + q = 0$. -/
theorem evalDepressedCubic_cardanoTrigDepressedRoot {p q : ℝ}
    (hDelta : Real.depressedCubicRadicand p q < 0) (k : Fin 3) :
    Real.depressedCubic p q (cardanoTrigDepressedRoot p q k) = 0 := by
  have hp : p < 0 := neg_of_depressedCubicRadicand_neg hDelta
  have habs := abs_lt.mp (abs_div_lt_one_of_depressedCubicRadicand_neg hDelta)
  set r := Real.sqrt (-p / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = -p / 3 := Real.sq_sqrt (by linarith)
  have hp_eq : p = -3 * r ^ 2 := by linarith
  set w := -q / (2 * r ^ 3)
  set θ := Real.arccos w
  have hcosθ : Real.cos θ = w := Real.cos_arccos habs.1.le habs.2.le
  set φ := (θ + 2 * Real.pi * (k : ℝ)) / 3
  have h3φ : 3 * φ = θ + (k : ℕ) * (2 * Real.pi) := by
    dsimp only [φ]
    ring
  have hcos3φ : Real.cos (3 * φ) = w := by
    rw [h3φ, Real.cos_add_nat_mul_two_pi, hcosθ]
  rw [Real.depressedCubic_def, cardanoTrigDepressedRoot_def]
  change (2 * r * Real.cos φ) ^ 3 + p * (2 * r * Real.cos φ) + q = 0
  have h2r3_ne : 2 * r ^ 3 ≠ 0 := by positivity
  calc
    (2 * r * Real.cos φ) ^ 3 + p * (2 * r * Real.cos φ) + q
        = 2 * r ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) + q := by
          rw [hp_eq]
          ring
    _ = 2 * r ^ 3 * Real.cos (3 * φ) + q := by rw [Real.cos_three_mul]
    _ = 2 * r ^ 3 * (-q / (2 * r ^ 3)) + q := by rw [hcos3φ]
    _ = 0 := by field_simp [h2r3_ne]; ring

/-- When $a \neq 0$ and `cubicCardanoDisc a b c d < 0`, each `cardanoTrigGeneralRoot a b c d k`
($k \in \mathrm{Fin}\ 3$) is a real root of $a x^3 + b x^2 + c x + d = 0$. -/
theorem evalCubic_cardanoTrigGeneralRoot {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : cubicCardanoDisc a b c d < 0) (k : Fin 3) :
    a * (cardanoTrigGeneralRoot a b c d k) ^ 3 +
      b * (cardanoTrigGeneralRoot a b c d k) ^ 2 +
      c * (cardanoTrigGeneralRoot a b c d k) + d = 0 := by
  have hR : Real.depressedCubicRadicand (depressedCubicP a b c) (depressedCubicQ a b c d) < 0 := by
    rwa [cubicCardanoDisc_def] at hDelta
  rw [cardanoTrigGeneralRoot_def, evalCubic_cardanoBackSub ha,
    evalDepressedCubic_cardanoTrigDepressedRoot hR, mul_zero]

/-- Strict ordering of the three trigonometric depressed roots when
`Real.depressedCubicRadicand p q < 0`:
`cardanoTrigDepressedRoot p q 1 < cardanoTrigDepressedRoot p q 2` and
`cardanoTrigDepressedRoot p q 2 < cardanoTrigDepressedRoot p q 0`. -/
theorem cardanoTrigDepressedRoot_strict_order {p q : ℝ}
    (hDelta : Real.depressedCubicRadicand p q < 0) :
    cardanoTrigDepressedRoot p q 1 < cardanoTrigDepressedRoot p q 2 ∧
      cardanoTrigDepressedRoot p q 2 < cardanoTrigDepressedRoot p q 0 := by
  have hp : p < 0 := neg_of_depressedCubicRadicand_neg hDelta
  have habs := abs_lt.mp (abs_div_lt_one_of_depressedCubicRadicand_neg hDelta)
  set r := Real.sqrt (-p / 3)
  have h2r_pos : 0 < 2 * r := by
    have : 0 < r := Real.sqrt_pos.mpr (by linarith)
    positivity
  set w := -q / (2 * r ^ 3)
  set θ := Real.arccos w
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr habs.2
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr habs.1
  have hcos2 : Real.cos ((θ + 2 * Real.pi * ((2 : Fin 3) : ℝ)) / 3) =
      Real.cos ((2 * Real.pi - θ) / 3) := by
    have hang : (θ + 2 * Real.pi * ((2 : Fin 3) : ℝ)) / 3 =
        2 * Real.pi - (2 * Real.pi - θ) / 3 := by
      norm_num
      ring
    rw [hang, Real.cos_two_pi_sub]
  have hcos0 : Real.cos ((θ + 2 * Real.pi * ((0 : Fin 3) : ℝ)) / 3) = Real.cos (θ / 3) := by
    congr 1
    norm_num
  have hcos1 : Real.cos ((θ + 2 * Real.pi * ((1 : Fin 3) : ℝ)) / 3) =
      Real.cos ((θ + 2 * Real.pi) / 3) := by
    congr 1
    norm_num
  have hlt12 : Real.cos ((θ + 2 * Real.pi) / 3) < Real.cos ((2 * Real.pi - θ) / 3) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hlt20 : Real.cos ((2 * Real.pi - θ) / 3) < Real.cos (θ / 3) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [cardanoTrigDepressedRoot_def, cardanoTrigDepressedRoot_def, cardanoTrigDepressedRoot_def]
  change 2 * r * Real.cos ((θ + 2 * Real.pi * ((1 : Fin 3) : ℝ)) / 3) <
      2 * r * Real.cos ((θ + 2 * Real.pi * ((2 : Fin 3) : ℝ)) / 3) ∧
    2 * r * Real.cos ((θ + 2 * Real.pi * ((2 : Fin 3) : ℝ)) / 3) <
      2 * r * Real.cos ((θ + 2 * Real.pi * ((0 : Fin 3) : ℝ)) / 3)
  rw [hcos1, hcos2, hcos0]
  exact ⟨mul_lt_mul_of_pos_left hlt12 h2r_pos, mul_lt_mul_of_pos_left hlt20 h2r_pos⟩

/-- When `Real.depressedCubicRadicand p q < 0`, the three trigonometric depressed roots are
pairwise distinct. -/
theorem cardanoTrigDepressedRoot_injective {p q : ℝ}
    (hDelta : Real.depressedCubicRadicand p q < 0) :
    Function.Injective (cardanoTrigDepressedRoot p q) := by
  obtain ⟨h12, h20⟩ := cardanoTrigDepressedRoot_strict_order hDelta
  have h10 : cardanoTrigDepressedRoot p q 1 < cardanoTrigDepressedRoot p q 0 := h12.trans h20
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- When `cubicCardanoDisc a b c d < 0`, the three trigonometric roots
`cardanoTrigGeneralRoot a b c d k` ($k \in \mathrm{Fin}\ 3$) are pairwise distinct. -/
theorem cardanoTrigGeneralRoot_injective {a b c d : ℝ}
    (hDelta : cubicCardanoDisc a b c d < 0) :
    Function.Injective (cardanoTrigGeneralRoot a b c d) := by
  have hR : Real.depressedCubicRadicand (depressedCubicP a b c) (depressedCubicQ a b c d) < 0 := by
    rwa [cubicCardanoDisc_def] at hDelta
  exact (cardanoBackSub_injective a b).comp (cardanoTrigDepressedRoot_injective hR)

/-- Elementary Vandermonde lemma: if a real cubic $a x^3 + b x^2 + c x + d$ vanishes at three
pairwise distinct real numbers $r_0, r_1, r_2$, then it factors as
$C a \cdot (X - C r_0)(X - C r_1)(X - C r_2)$. -/
private lemma cubic_toPoly_eq_of_three_distinct_roots {a b c d r₀ r₁ r₂ : ℝ}
    (h0 : a * r₀ ^ 3 + b * r₀ ^ 2 + c * r₀ + d = 0)
    (h1 : a * r₁ ^ 3 + b * r₁ ^ 2 + c * r₁ + d = 0)
    (h2 : a * r₂ ^ 3 + b * r₂ ^ 2 + c * r₂ + d = 0)
    (hne01 : r₀ ≠ r₁) (hne12 : r₁ ≠ r₂) (hne02 : r₀ ≠ r₂) :
    (_root_.Cubic.mk a b c d).toPoly =
      Polynomial.C a * (Polynomial.X - Polynomial.C r₀) *
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
  set B := b - a * -(r₀ + r₁ + r₂)
  set C₁ := c - a * (r₀ * r₁ + r₀ * r₂ + r₁ * r₂)
  set D := d - a * -(r₀ * r₁ * r₂)
  have q0 : B * r₀ ^ 2 + C₁ * r₀ + D = 0 := by dsimp only [B, C₁, D]; linarith
  have q1 : B * r₁ ^ 2 + C₁ * r₁ + D = 0 := by dsimp only [B, C₁, D]; linarith
  have q2 : B * r₂ ^ 2 + C₁ * r₂ + D = 0 := by dsimp only [B, C₁, D]; linarith
  have hdiff01 : (r₀ - r₁) * (B * (r₀ + r₁) + C₁) = 0 := by
    calc
      (r₀ - r₁) * (B * (r₀ + r₁) + C₁) =
          (B * r₀ ^ 2 + C₁ * r₀ + D) - (B * r₁ ^ 2 + C₁ * r₁ + D) := by ring
      _ = 0 := by rw [q0, q1, sub_self]
  have hlin01 : B * (r₀ + r₁) + C₁ = 0 :=
    (mul_eq_zero.mp hdiff01).resolve_left (sub_ne_zero.mpr hne01)
  have hdiff12 : (r₁ - r₂) * (B * (r₁ + r₂) + C₁) = 0 := by
    calc
      (r₁ - r₂) * (B * (r₁ + r₂) + C₁) =
          (B * r₁ ^ 2 + C₁ * r₁ + D) - (B * r₂ ^ 2 + C₁ * r₂ + D) := by ring
      _ = 0 := by rw [q1, q2, sub_self]
  have hlin12 : B * (r₁ + r₂) + C₁ = 0 :=
    (mul_eq_zero.mp hdiff12).resolve_left (sub_ne_zero.mpr hne12)
  have hB_mul : (r₀ - r₂) * B = 0 := by
    calc
      (r₀ - r₂) * B = (B * (r₀ + r₁) + C₁) - (B * (r₁ + r₂) + C₁) := by ring
      _ = 0 := by rw [hlin01, hlin12, sub_self]
  have hB : B = 0 := (mul_eq_zero.mp hB_mul).resolve_left (sub_ne_zero.mpr hne02)
  have hC₁ : C₁ = 0 := by rw [hB, zero_mul, zero_add] at hlin01; exact hlin01
  have hD : D = 0 := by rw [hB, hC₁] at q0; linarith
  rw [_root_.Cubic.C_mul_prod_X_sub_C_eq]
  congr 1
  refine _root_.Cubic.ext rfl ?_ ?_ ?_ <;> dsimp only
  · dsimp only [B] at hB; linarith
  · dsimp only [C₁] at hC₁; linarith
  · dsimp only [D] at hD; linarith

/-- In the regime $\Delta < 0$ with $a \neq 0$, `(_root_.Cubic.mk a b c d).toPoly` factors over
`ℝ[X]` into the three linear factors `X - C (cardanoTrigGeneralRoot a b c d k)` ($k = 0, 1, 2$). -/
theorem cubic_toPoly_eq_prod_cardanoTrigGeneralRoot {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : cubicCardanoDisc a b c d < 0) :
    (_root_.Cubic.mk a b c d).toPoly =
      Polynomial.C a *
        (Polynomial.X - Polynomial.C (cardanoTrigGeneralRoot a b c d 0)) *
        (Polynomial.X - Polynomial.C (cardanoTrigGeneralRoot a b c d 1)) *
        (Polynomial.X - Polynomial.C (cardanoTrigGeneralRoot a b c d 2)) := by
  have hinj := cardanoTrigGeneralRoot_injective hDelta
  exact cubic_toPoly_eq_of_three_distinct_roots
    (evalCubic_cardanoTrigGeneralRoot ha hDelta 0)
    (evalCubic_cardanoTrigGeneralRoot ha hDelta 1)
    (evalCubic_cardanoTrigGeneralRoot ha hDelta 2)
    (fun h ↦ absurd (hinj h) (by decide))
    (fun h ↦ absurd (hinj h) (by decide))
    (fun h ↦ absurd (hinj h) (by decide))

/-- Finset-product form of the linear factorization over `ℝ[X]` in the regime $\Delta < 0$. -/
theorem cubic_toPoly_eq_finset_prod_cardanoTrigGeneralRoot {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : cubicCardanoDisc a b c d < 0) :
    (_root_.Cubic.mk a b c d).toPoly =
      Polynomial.C a *
        ∏ k : Fin 3, (Polynomial.X - Polynomial.C (cardanoTrigGeneralRoot a b c d k)) := by
  rw [cubic_toPoly_eq_prod_cardanoTrigGeneralRoot ha hDelta, Fin.prod_univ_three]
  ring

/-- In the regime $\Delta < 0$ with $a \neq 0$, the set of real roots of
$a x^3 + b x^2 + c x + d = 0$ is `Set.range (cardanoTrigGeneralRoot a b c d)`. -/
theorem realCubicRootSet_eq_range_cardanoTrigGeneralRoot {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : cubicCardanoDisc a b c d < 0) :
    {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} =
      Set.range (cardanoTrigGeneralRoot a b c d) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  rw [← eval_cubic_toPoly, cubic_toPoly_eq_prod_cardanoTrigGeneralRoot ha hDelta]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_assoc, mul_eq_zero, sub_eq_zero]
  constructor
  · intro h
    rcases h.resolve_left ha with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp

/-! ### Unified closed-form real root `Finset` and closest-root selector (`RootOf`) -/

/-- Closed-form finite set of all real roots of $a x^3 + b x^2 + c x + d = 0$ when $a \neq 0$
(and `∅` when $a = 0$), assembling Cardano's radical and trigonometric formulas across the three
discriminant regimes $\Delta > 0$, $\Delta = 0$, and $\Delta < 0$. -/
noncomputable def realCubicRootFinset (a b c d : ℝ) : Finset ℝ :=
  if a = 0 then ∅
  else if 0 < cubicCardanoDisc a b c d then
    {cardanoGeneralRoot a b c d}
  else if cubicCardanoDisc a b c d = 0 then
    {cardanoGeneralRoot a b c d, cardanoRepeatedRoot a b c d}
  else
    Finset.univ.image (cardanoTrigGeneralRoot a b c d)

/-- Definitional expansion of `realCubicRootFinset`. -/
theorem realCubicRootFinset_def (a b c d : ℝ) :
    realCubicRootFinset a b c d =
      if a = 0 then ∅
      else if 0 < cubicCardanoDisc a b c d then
        {cardanoGeneralRoot a b c d}
      else if cubicCardanoDisc a b c d = 0 then
        {cardanoGeneralRoot a b c d, cardanoRepeatedRoot a b c d}
      else
        Finset.univ.image (cardanoTrigGeneralRoot a b c d) := by rfl

/-- When $a = 0$, `realCubicRootFinset 0 b c d` is empty. -/
@[simp, grind =]
theorem realCubicRootFinset_zero_left (b c d : ℝ) :
    realCubicRootFinset 0 b c d = ∅ := by
  simp [realCubicRootFinset_def]

/-- Evaluation of `realCubicRootFinset` in the positive-discriminant regime $\Delta > 0$. -/
theorem realCubicRootFinset_of_pos {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : 0 < cubicCardanoDisc a b c d) :
    realCubicRootFinset a b c d = {cardanoGeneralRoot a b c d} := by
  rw [realCubicRootFinset_def, ite_eq_right ha, ite_eq_left hDelta]

/-- Evaluation of `realCubicRootFinset` in the zero-discriminant regime $\Delta = 0$. -/
theorem realCubicRootFinset_of_eq_zero {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : cubicCardanoDisc a b c d = 0) :
    realCubicRootFinset a b c d =
      {cardanoGeneralRoot a b c d, cardanoRepeatedRoot a b c d} := by
  rw [realCubicRootFinset_def, ite_eq_right ha, ite_eq_right (by linarith), ite_eq_left hDelta]

/-- Evaluation of `realCubicRootFinset` in the negative-discriminant regime $\Delta < 0$. -/
theorem realCubicRootFinset_of_neg {a b c d : ℝ} (ha : a ≠ 0)
    (hDelta : cubicCardanoDisc a b c d < 0) :
    realCubicRootFinset a b c d = Finset.univ.image (cardanoTrigGeneralRoot a b c d) := by
  rw [realCubicRootFinset_def, ite_eq_right ha, ite_eq_right (by linarith),
    ite_eq_right hDelta.ne]

/-- Exact characterization of membership in `realCubicRootFinset`: for $a \neq 0$, a real number
$r$ belongs to `realCubicRootFinset a b c d` if and only if $a r^3 + b r^2 + c r + d = 0$. -/
theorem mem_realCubicRootFinset_iff {a : ℝ} (ha : a ≠ 0) (b c d r : ℝ) :
    r ∈ realCubicRootFinset a b c d ↔ a * r ^ 3 + b * r ^ 2 + c * r + d = 0 := by
  rcases lt_trichotomy 0 (cubicCardanoDisc a b c d) with hpos | heq | hneg
  · rw [realCubicRootFinset_of_pos ha hpos, Finset.mem_singleton,
      cubic_eq_zero_iff_eq_cardanoGeneralRoot_of_pos ha hpos]
  · rw [realCubicRootFinset_of_eq_zero ha heq.symm]
    have hset := Set.ext_iff.mp (realCubicRootSet_eq_pair_of_eq_zero ha heq.symm) r
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hset.symm
  · rw [realCubicRootFinset_of_neg ha hneg]
    have hset := Set.ext_iff.mp (realCubicRootSet_eq_range_cardanoTrigGeneralRoot ha hneg) r
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.mem_range] using hset.symm

/-- Every genuine real cubic ($a \neq 0$) admits at least one real root, so
`realCubicRootFinset a b c d` is nonempty. -/
theorem realCubicRootFinset_nonempty {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (realCubicRootFinset a b c d).Nonempty := by
  rcases lt_trichotomy 0 (cubicCardanoDisc a b c d) with hpos | heq | hneg
  · rw [realCubicRootFinset_of_pos ha hpos]
    exact Finset.singleton_nonempty _
  · rw [realCubicRootFinset_of_eq_zero ha heq.symm]
    exact Finset.insert_nonempty _ _
  · rw [realCubicRootFinset_of_neg ha hneg]
    exact ⟨cardanoTrigGeneralRoot a b c d 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩

/-- Canonical closest-real-root selector $\mathrm{RootOf}[a x^3 + b x^2 + c x + d]$ relative to a
reference point $x \in \mathbb{R}$: selects the real root $r \in \mathrm{realCubicRootFinset}$
minimizing $|r - x|$, breaking ties deterministically toward the smaller real root when $a \neq 0$,
and returning $x$ when $a = 0$. -/
noncomputable def closestRealCubicRoot (a b c d x : ℝ) : ℝ :=
  let S := realCubicRootFinset a b c d
  ((S.filter (fun r ↦ ∀ y ∈ S, |r - x| ≤ |y - x|)).min).untopD x

/-- Definitional expansion of `closestRealCubicRoot`. -/
theorem closestRealCubicRoot_def (a b c d x : ℝ) :
    closestRealCubicRoot a b c d x =
      let S := realCubicRootFinset a b c d
      ((S.filter (fun r ↦ ∀ y ∈ S, |r - x| ≤ |y - x|)).min).untopD x := by rfl

/-- When $a = 0$, `closestRealCubicRoot 0 b c d x` returns the reference point `x`. -/
@[simp, grind =]
theorem closestRealCubicRoot_zero_left (b c d x : ℝ) :
    closestRealCubicRoot 0 b c d x = x := by
  simp [closestRealCubicRoot_def]

private lemma closestRealCubicRoot_spec {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    let S := realCubicRootFinset a b c d
    let rStar := closestRealCubicRoot a b c d x
    rStar ∈ S ∧ (∀ y ∈ S, |rStar - x| ≤ |y - x|) ∧
      (∀ y ∈ S, |y - x| ≤ |rStar - x| → rStar ≤ y) := by
  set S := realCubicRootFinset a b c d
  set M := S.filter (fun r ↦ ∀ y ∈ S, |r - x| ≤ |y - x|)
  obtain ⟨r₀, hr₀S, hr₀_min⟩ :=
    Finset.exists_min_image S (fun r ↦ |r - x|) (realCubicRootFinset_nonempty ha b c d)
  have hM : M.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀S, hr₀_min⟩⟩
  obtain ⟨rStar, hmin⟩ := Finset.min_of_nonempty hM
  have hrStar_eq : closestRealCubicRoot a b c d x = rStar := by
    rw [closestRealCubicRoot_def]
    change (M.min).untopD x = rStar
    rw [hmin, WithTop.untopD_coe]
  obtain ⟨hrStarS, hrStar_min⟩ := Finset.mem_filter.mp (Finset.mem_of_min hmin)
  refine ⟨hrStar_eq ▸ hrStarS, fun y hy ↦ hrStar_eq ▸ hrStar_min y hy, ?_⟩
  intro y hyS hy_le
  rw [hrStar_eq] at hy_le ⊢
  have hyM : y ∈ M := Finset.mem_filter.mpr ⟨hyS, fun z hz ↦ hy_le.trans (hrStar_min z hz)⟩
  exact Finset.min_le_of_eq hyM hmin

/-- For $a \neq 0$, `closestRealCubicRoot a b c d x` belongs to `realCubicRootFinset a b c d`. -/
theorem closestRealCubicRoot_mem_realCubicRootFinset {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    closestRealCubicRoot a b c d x ∈ realCubicRootFinset a b c d :=
  (closestRealCubicRoot_spec ha b c d x).1

/-- For $a \neq 0$, `closestRealCubicRoot a b c d x` is a real root of
$a r^3 + b r^2 + c r + d = 0$. -/
theorem evalCubic_closestRealCubicRoot {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    a * (closestRealCubicRoot a b c d x) ^ 3 +
      b * (closestRealCubicRoot a b c d x) ^ 2 +
      c * (closestRealCubicRoot a b c d x) + d = 0 :=
  (mem_realCubicRootFinset_iff ha b c d _).mp
    (closestRealCubicRoot_mem_realCubicRootFinset ha b c d x)

/-- Distance-minimality of `closestRealCubicRoot`: for $a \neq 0$, `closestRealCubicRoot a b c d x`
is at least as close to $x$ as every real root $r$ of $a r^3 + b r^2 + c r + d = 0$. -/
theorem abs_closestRealCubicRoot_sub_le {a : ℝ} (ha : a ≠ 0) {b c d x r : ℝ}
    (hr : a * r ^ 3 + b * r ^ 2 + c * r + d = 0) :
    |closestRealCubicRoot a b c d x - x| ≤ |r - x| :=
  (closestRealCubicRoot_spec ha b c d x).2.1 r
    ((mem_realCubicRootFinset_iff ha b c d r).mpr hr)

/-- Canonical tie-breaking of `closestRealCubicRoot`: if $a \neq 0$ and $r$ is a real root at
equal distance from $x$, then `closestRealCubicRoot a b c d x ≤ r`. -/
theorem closestRealCubicRoot_le_of_abs_eq {a : ℝ} (ha : a ≠ 0) {b c d x r : ℝ}
    (hr : a * r ^ 3 + b * r ^ 2 + c * r + d = 0)
    (heq : |r - x| = |closestRealCubicRoot a b c d x - x|) :
    closestRealCubicRoot a b c d x ≤ r :=
  (closestRealCubicRoot_spec ha b c d x).2.2 r
    ((mem_realCubicRootFinset_iff ha b c d r).mpr hr) heq.le

/-- In the unique-real-root regime $\Delta > 0$ with $a \neq 0$, `closestRealCubicRoot a b c d x`
equals `cardanoGeneralRoot a b c d` for every reference point $x$. -/
theorem closestRealCubicRoot_eq_cardanoGeneralRoot_of_pos {a : ℝ} (ha : a ≠ 0) {b c d : ℝ}
    (hDelta : 0 < cubicCardanoDisc a b c d) (x : ℝ) :
    closestRealCubicRoot a b c d x = cardanoGeneralRoot a b c d := by
  have hmem := closestRealCubicRoot_mem_realCubicRootFinset ha b c d x
  rw [realCubicRootFinset_of_pos ha hDelta, Finset.mem_singleton] at hmem
  exact hmem

/-- Fixed-point property at exact roots: if $a \neq 0$ and $x$ is already a real root of
$a x^3 + b x^2 + c x + d = 0$, then `closestRealCubicRoot a b c d x = x`. -/
theorem closestRealCubicRoot_self {a : ℝ} (ha : a ≠ 0) {b c d x : ℝ}
    (hx : a * x ^ 3 + b * x ^ 2 + c * x + d = 0) :
    closestRealCubicRoot a b c d x = x := by
  have hle := abs_closestRealCubicRoot_sub_le ha (x := x) hx
  rw [sub_self, abs_zero] at hle
  have hzero : |closestRealCubicRoot a b c d x - x| = 0 :=
    le_antisymm hle (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-! ### Benchmark evaluations across the three Cardano regimes -/

/-- Benchmark witness in the $\Delta > 0$ regime: for $x^3 + x - 2 = 0$, the Cardano discriminant
is $28 / 27 > 0$ and `closestRealCubicRoot 1 0 1 (-2) x = 1` for every $x \in \mathbb{R}$. -/
theorem benchmark_pos_disc_cubic (x : ℝ) :
    cubicCardanoDisc 1 0 1 (-2) = 28 / 27 ∧
      cardanoGeneralRoot 1 0 1 (-2) = 1 ∧
      closestRealCubicRoot 1 0 1 (-2) x = 1 := by
  have hdisc : cubicCardanoDisc 1 0 1 (-2) = 28 / 27 := by
    rw [cubicCardanoDisc_eq, depressedCubicP_def, depressedCubicQ_def]
    norm_num
  have hpos : 0 < cubicCardanoDisc 1 0 1 (-2) := by linarith
  have hroot : (1 : ℝ) * 1 ^ 3 + 0 * 1 ^ 2 + 1 * 1 + (-2) = 0 := by norm_num
  have hgen : cardanoGeneralRoot 1 0 1 (-2) = 1 :=
    ((cubic_eq_zero_iff_eq_cardanoGeneralRoot_of_pos one_ne_zero hpos 1).mp hroot).symm
  refine ⟨hdisc, hgen, ?_⟩
  rw [closestRealCubicRoot_eq_cardanoGeneralRoot_of_pos one_ne_zero hpos, hgen]

/-- Benchmark witness in the $\Delta = 0$ regime: for $x^3 - 3 x + 2 = (x + 2)(x - 1)^2 = 0$, the
Cardano discriminant vanishes, `realCubicRootFinset 1 0 (-3) 2 = {-2, 1}`, and at the equidistant
midpoint $x = -1 / 2$ the tie-breaker selects `-2`. -/
theorem benchmark_zero_disc_cubic :
    cubicCardanoDisc 1 0 (-3) 2 = 0 ∧
      realCubicRootFinset 1 0 (-3) 2 = {-2, 1} ∧
      closestRealCubicRoot 1 0 (-3) 2 (-1 / 2) = -2 := by
  have hdisc : cubicCardanoDisc 1 0 (-3) 2 = 0 := by
    rw [cubicCardanoDisc_eq, depressedCubicP_def, depressedCubicQ_def]
    norm_num
  have hfinset : realCubicRootFinset 1 0 (-3) 2 = {-2, 1} := by
    ext r
    rw [mem_realCubicRootFinset_iff one_ne_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hfac : (1 : ℝ) * r ^ 3 + 0 * r ^ 2 + (-3) * r + 2 = (r - (-2)) * (r - 1) ^ 2 := by ring
    rw [hfac, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  refine ⟨hdisc, hfinset, ?_⟩
  have hmem := closestRealCubicRoot_mem_realCubicRootFinset one_ne_zero 0 (-3) 2 (-1 / 2)
  rw [hfinset, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact h
  · have htie : |(-2 : ℝ) - (-1 / 2)| =
        |closestRealCubicRoot 1 0 (-3) 2 (-1 / 2) - (-1 / 2)| := by
      rw [h]
      norm_num
    have hle := closestRealCubicRoot_le_of_abs_eq one_ne_zero
      (b := 0) (c := -3) (d := 2) (r := -2) (by norm_num) htie
    linarith

/-- Benchmark witness in the $\Delta < 0$ regime on a non-depressed cubic: for
$x^3 - 6 x^2 + 11 x - 6 = (x - 1)(x - 2)(x - 3) = 0$, the Cardano discriminant is $-1 / 27 < 0$,
`realCubicRootFinset 1 (-6) 11 (-6) = {1, 2, 3}`, and `closestRealCubicRoot` selects `3` from
reference point `13 / 5`. -/
theorem benchmark_neg_disc_cubic :
    cubicCardanoDisc 1 (-6) 11 (-6) = -1 / 27 ∧
      realCubicRootFinset 1 (-6) 11 (-6) = {1, 2, 3} ∧
      closestRealCubicRoot 1 (-6) 11 (-6) (13 / 5) = 3 := by
  have hdisc : cubicCardanoDisc 1 (-6) 11 (-6) = -1 / 27 := by
    rw [cubicCardanoDisc_eq, depressedCubicP_def, depressedCubicQ_def]
    norm_num
  have hfinset : realCubicRootFinset 1 (-6) 11 (-6) = {1, 2, 3} := by
    ext r
    rw [mem_realCubicRootFinset_iff one_ne_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hfac : (1 : ℝ) * r ^ 3 + (-6) * r ^ 2 + 11 * r + (-6) =
        (r - 1) * ((r - 2) * (r - 3)) := by ring
    rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, ← or_assoc]
  refine ⟨hdisc, hfinset, ?_⟩
  have hmem := closestRealCubicRoot_mem_realCubicRootFinset one_ne_zero (-6) 11 (-6) (13 / 5)
  rw [hfinset] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hle := abs_closestRealCubicRoot_sub_le one_ne_zero
    (b := -6) (c := 11) (d := -6) (x := 13 / 5) (r := 3) (by norm_num)
  rcases hmem with h | h | h
  · rw [h] at hle; norm_num at hle
  · rw [h] at hle; norm_num at hle
  · exact h

end Papers.arxiv_2601_06146
