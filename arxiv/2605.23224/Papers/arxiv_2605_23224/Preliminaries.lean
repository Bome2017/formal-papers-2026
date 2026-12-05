module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "On APN Exponents and the Differential and Boomerang Properties of Binomials in
   Characteristic 3", arXiv:2605.23224 (v1), https://arxiv.org/abs/2605.23224v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.NumberTheory.MulChar.Basic
public import Papers.arxiv_2605_23224.Defs

import PaperLib.NumberTheory.ExponentialSum.MulCharPoly
import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Preliminaries on Reduction Properties and Quadratic Character Sums

This module formalizes all results in Sections 2.1 and 2.2 of `arXiv:2605.23224v1` under standard
Lean axioms: the differential and boomerang scaling reductions for power maps and parametric
binomials $F_{r, u}(x) = x^r (1 + u \chi(x))$ over finite fields of cardinality congruent to $3$
modulo $4$, the explicit scaling counterexample over $\mathbb{F}_5$ showing failure when
$|F| \equiv 1 \pmod{4}$, the exact cardinalities of the quadratic-character partition sets
$S_{ij}$ for both $|F| \equiv 1 \pmod{4}$ and $|F| \equiv 3 \pmod{4}$, quadratic character sums
over quadratic polynomials, the Weil character sum inequality together with its real
quadratic-character specializations, and vanishing of quadratic character sums of odd functions
when $|F| \equiv 3 \pmod{4}$.

## Main declarations

* `Papers.arxiv_2605_23224.differentialUniformity_le_iff_of_hasDiffEquivOne`,
  `Papers.arxiv_2605_23224.differentialCount_pow`,
  `Papers.arxiv_2605_23224.hasDiffEquivOne_pow`
* `Papers.arxiv_2605_23224.differentialCount_binomialMap`,
  `Papers.arxiv_2605_23224.boomerangCount_binomialMap`,
  `Papers.arxiv_2605_23224.hasDiffEquivOne_binomialMap`,
  `Papers.arxiv_2605_23224.hasDiffEquivOne_unitBinomialMap`,
  `Papers.arxiv_2605_23224.boomerangUniformity_binomialMap_le_iff`,
  `Papers.arxiv_2605_23224.boomerangUniformity_unitBinomialMap_le_iff`
* `Papers.arxiv_2605_23224.counterexample_scaling_differentialCount_zmod5`,
  `Papers.arxiv_2605_23224.counterexample_scaling_boomerangCount_zmod5`,
  `Papers.arxiv_2605_23224.counterexample_scaling_not_hasDiffEquivOne_zmod5`
* `Papers.arxiv_2605_23224.card_quadPairSet_of_card_mod_four_eq_one`,
  `Papers.arxiv_2605_23224.card_quadPairSet_of_card_mod_four_eq_three`
* `Papers.arxiv_2605_23224.sum_quadraticChar_quadratic`
* `Papers.arxiv_2605_23224.norm_sum_mulChar_eval_le_of_splitting`,
  `Papers.arxiv_2605_23224.abs_sum_quadraticChar_eval_le`,
  `Papers.arxiv_2605_23224.abs_sum_quadraticChar_eval_le_natDegree`
* `Papers.arxiv_2605_23224.sum_quadraticChar_odd_eq_zero`

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 2.1, Eqs. `\eqref{dupower_eqn}` & `\eqref{locallyapn_cordef_eqn}`
  (`OnAPNexponentsArxiv.tex:421-438`): `differentialCount_pow`, `hasDiffEquivOne_pow`,
  `differentialUniformity_le_iff_of_hasDiffEquivOne`.
* Sec 2.1, Lem `\ref{Fruproperty2_lemma}` (`OnAPNexponentsArxiv.tex:452-467`):
  `differentialCount_binomialMap`, `boomerangCount_binomialMap`, `hasDiffEquivOne_binomialMap`,
  `hasDiffEquivOne_unitBinomialMap`.
* Sec 2.2, Lem `\ref{Sset num of elts}` (`OnAPNexponentsArxiv.tex:479-480`):
  `card_quadPairSet_of_card_mod_four_eq_one`, `card_quadPairSet_of_card_mod_four_eq_three`.
* Sec 2.2, Lem `\ref{chi_lemma quad}` (`OnAPNexponentsArxiv.tex:485-494`):
  `sum_quadraticChar_quadratic`.
* Sec 2.2, Lem `\ref{chi_lemma inequal}` (`OnAPNexponentsArxiv.tex:500-505`):
  `norm_sum_mulChar_eval_le_of_splitting`, `abs_sum_quadraticChar_eval_le`,
  `abs_sum_quadraticChar_eval_le_natDegree`.
* Sec 2.2, Lem `\ref{chi_lemma cubic}` (`OnAPNexponentsArxiv.tex:510-512`):
  `sum_quadraticChar_odd_eq_zero`.

## Formalization notes

* Scaling reduction (`OnAPNexponentsArxiv.tex:452-467`, Lem `\ref{Fruproperty2_lemma}`): the source
  statement omits the hypothesis $|F| \equiv 3 \pmod{4}$ ($\chi(-1) = -1$). When
  $|F| \equiv 1 \pmod{4}$, $\chi(-1) = 1$, so $-a$ remains a non-square when $\chi(a) = -1$ and
  both reduction formulas fail: over $F = \mathbb{F}_5$ (`ZMod 5`) with $r = 2$, $u = 1$, $a = 2$,
  we verify $\delta_{F_{2, 1}}(2, 0) = 3 \ne 1 = \delta_{F_{2, 1}}(1, 0)$
  (`counterexample_scaling_differentialCount_zmod5`), $\neg \mathrm{HasDiffEquivOne}(F_{2, 1})$
  (`counterexample_scaling_not_hasDiffEquivOne_zmod5`), and
  $\beta_{F_{2, 1}}(2, 2) = 2 \ne 0 = \beta_{F_{2, 1}}(1, 2 / ((-1)^2 \cdot 2^2))$
  (`counterexample_scaling_boomerangCount_zmod5`). Adding `hcard4 : Fintype.card F % 4 = 3`
  restores the full result; all downstream applications in `arXiv:2605.23224v1` work over
  $\mathbb{F}_{p^n}$ with $p^n \equiv 3 \pmod{4}$ (in particular $\mathbb{F}_{3^n}$ for odd $n$).
-/

public section

open Finset FiniteField Polynomial

namespace Papers.arxiv_2605_23224

/-! ### 1. Differential and Boomerang Scaling Reductions -/

section ScalingReductions

variable {F : Type*} [Field F] [Fintype F]

/-- When a map $f : F \to F$ satisfies `HasDiffEquivOne f`, bounding $\delta_f \le k$ reduces to
bounding $\delta_f(1, b) \le k$ for all $b \in F$. -/
theorem differentialUniformity_le_iff_of_hasDiffEquivOne {f : F → F} (hf : HasDiffEquivOne f)
    {k : ℕ} :
    differentialUniformity f ≤ k ↔ ∀ b : F, differentialCount f 1 b ≤ k := by
  rw [differentialUniformity_le_iff]
  rw [hasDiffEquivOne_def] at hf
  refine ⟨fun h b ↦ h 1 one_ne_zero b, fun h a ha b ↦ ?_⟩
  obtain ⟨g, hg⟩ := hf a ha
  rw [hg b]
  exact h (g b)

/-- Differential scaling reduction $\delta_{x^r}(a, b) = \delta_{x^r}(1, b / a^r)$ for the power
function $x \mapsto x^r$ and $a \in F^\times$. -/
theorem differentialCount_pow {a : F} (ha : a ≠ 0) (r : ℕ) (b : F) :
    differentialCount (fun x : F ↦ x ^ r) a b =
      differentialCount (fun x : F ↦ x ^ r) 1 (b / a ^ r) := by
  classical
  rw [differentialCount_eq_card, differentialCount_eq_card]
  have har : a ^ r ≠ 0 := pow_ne_zero r ha
  refine card_bij (fun x _ ↦ x / a) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [eq_div_iff har]
    calc
      ((x / a + 1) ^ r - (x / a) ^ r) * a ^ r
          = ((x / a + 1) * a) ^ r - (x / a * a) ^ r := by rw [sub_mul, ← mul_pow, ← mul_pow]
      _ = (x + a) ^ r - x ^ r := by rw [add_mul, div_mul_cancel₀ _ ha, one_mul]
      _ = b := hx
  · exact (div_left_inj₀ ha).mp h
  · refine ⟨a * y, ?_, mul_div_cancel_left₀ y ha⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hcalc : (a * y + a) ^ r - (a * y) ^ r = a ^ r * ((y + 1) ^ r - y ^ r) := by
      have h1 : a * y + a = a * (y + 1) := by ring
      rw [h1, mul_pow, mul_pow, ← mul_sub]
    rw [hcalc, hy, mul_div_cancel₀ _ har]

/-- Every power map $x \mapsto x^r$ on $F$ satisfies `HasDiffEquivOne`. -/
theorem hasDiffEquivOne_pow (r : ℕ) : HasDiffEquivOne (fun x : F ↦ x ^ r) := by
  rw [hasDiffEquivOne_def]
  intro a ha
  have har : (a ^ r)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero r ha)
  refine ⟨Equiv.mulRight₀ (a ^ r)⁻¹ har, fun b ↦ ?_⟩
  rw [differentialCount_pow ha r b, div_eq_mul_inv]
  rfl

private lemma binomialMap_mul_of_quadraticChar_eq_one [DecidableEq F] {c : F}
    (hc : quadraticChar F c = 1) (r : ℕ) (u y : F) :
    binomialMap F r u (c * y) = c ^ r * binomialMap F r u y := by
  simp only [binomialMap_apply, mul_pow, map_mul, hc, one_mul, mul_assoc]

/-- Differential scaling reduction for $F_{r, u}$ at a nonzero square $a \in F^\times$
($\chi(a) = 1$). -/
theorem differentialCount_binomialMap_of_quadraticChar_eq_one [DecidableEq F] (r : ℕ)
    (u : F) {a : F} (ha : a ≠ 0) (hχa : quadraticChar F a = 1) (b : F) :
    differentialCount (binomialMap F r u) a b =
      differentialCount (binomialMap F r u) 1 (b / a ^ r) := by
  rw [differentialCount_eq_card, differentialCount_eq_card]
  have har : a ^ r ≠ 0 := pow_ne_zero r ha
  refine card_bij (fun x _ ↦ x / a) (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ h ↦ (div_left_inj₀ ha).mp h) (fun y hy ↦ ⟨a * y, ?_, mul_div_cancel_left₀ y ha⟩)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have hx1 : a * (x / a + 1) = x + a := by
      rw [mul_add, mul_div_cancel₀ _ ha, mul_one]
    have hx0 : a * (x / a) = x := mul_div_cancel₀ _ ha
    have hscale :
        a ^ r * (binomialMap F r u (x / a + 1) - binomialMap F r u (x / a)) = b := by
      rw [mul_sub, ← binomialMap_mul_of_quadraticChar_eq_one hχa,
        ← binomialMap_mul_of_quadraticChar_eq_one hχa, hx1, hx0, hx]
    rw [eq_div_iff har, mul_comm, hscale]
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hay : a * y + a = a * (y + 1) := by ring
    rw [hay, binomialMap_mul_of_quadraticChar_eq_one hχa,
      binomialMap_mul_of_quadraticChar_eq_one hχa, ← mul_sub, hy, mul_div_cancel₀ _ har]

/-- Differential scaling reduction for $F_{r, u}$ at a non-square $a \in F^\times$
($\chi(a) = -1$) when $|F| \equiv 3 \pmod{4}$. -/
theorem differentialCount_binomialMap_of_quadraticChar_eq_neg_one [DecidableEq F]
    (hcard4 : Fintype.card F % 4 = 3) (r : ℕ) (u : F) {a : F} (ha : a ≠ 0)
    (hχa : quadraticChar F a = -1) (b : F) :
    differentialCount (binomialMap F r u) a b =
      differentialCount (binomialMap F r u) 1 (b / ((-1) ^ (r + 1) * a ^ r)) := by
  rw [differentialCount_eq_card, differentialCount_eq_card]
  have hχna : quadraticChar F (-a) = 1 := by
    rw [show (-a : F) = (-1 : F) * a by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, hχa]
    norm_num
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hcoef_eq : -((-a) ^ r) = (-1 : F) ^ (r + 1) * a ^ r := by
    rw [show (-a : F) = (-1 : F) * a by ring, mul_pow, pow_succ']
    ring
  have hcoef_ne : (-1 : F) ^ (r + 1) * a ^ r ≠ 0 := by
    rw [← hcoef_eq]
    exact neg_ne_zero.mpr (pow_ne_zero r hna)
  refine card_bij (fun x _ ↦ (x + a) / (-a)) (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ⟨(-a) * (y + 1), ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    set y := (x + a) / (-a)
    have hy0 : (-a) * y = x + a := mul_div_cancel₀ _ hna
    have hy1 : (-a) * (y + 1) = x := by
      calc
        (-a) * (y + 1) = (-a) * y - a := by ring
        _ = (x + a) - a := by rw [hy0]
        _ = x := add_sub_cancel_right x a
    have hscale :
        ((-1 : F) ^ (r + 1) * a ^ r) *
          (binomialMap F r u (y + 1) - binomialMap F r u y) = b := by
      rw [← hcoef_eq, neg_mul, ← mul_neg, neg_sub, mul_sub,
        ← binomialMap_mul_of_quadraticChar_eq_one hχna,
        ← binomialMap_mul_of_quadraticChar_eq_one hχna, hy0, hy1, hx]
    rw [eq_div_iff hcoef_ne, mul_comm, hscale]
  · have h1 := (div_left_inj₀ hna).mp h
    exact add_right_cancel h1
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hya : (-a) * (y + 1) + a = (-a) * y := by ring
    rw [hya, binomialMap_mul_of_quadraticChar_eq_one hχna,
      binomialMap_mul_of_quadraticChar_eq_one hχna,
      show (-a) ^ r * binomialMap F r u y - (-a) ^ r * binomialMap F r u (y + 1) =
        -((-a) ^ r) * (binomialMap F r u (y + 1) - binomialMap F r u y) by ring,
      hcoef_eq, hy, mul_div_cancel₀ _ hcoef_ne]
  · have hya : (-a) * (y + 1) + a = (-a) * y := by ring
    rw [hya, mul_div_cancel_left₀ y hna]

/-- Differential scaling reduction for $F_{r, u}(x) = x^r (1 + u \chi(x))$ over a finite field
$F$ with $|F| \equiv 3 \pmod{4}$ and $a \in F^\times$:
$$\delta_{F_{r, u}}(a, b) = \begin{cases}
  \delta_{F_{r, u}}(1, b / a^r) & \text{if } \chi(a) = 1,\\
  \delta_{F_{r, u}}(1, b / ((-1)^{r + 1} a^r)) & \text{if } \chi(a) = -1.
\end{cases}$$ -/
theorem differentialCount_binomialMap [DecidableEq F] (hcard4 : Fintype.card F % 4 = 3)
    (r : ℕ) (u a b : F) (ha : a ≠ 0) :
    differentialCount (binomialMap F r u) a b =
      if quadraticChar F a = 1 then
        differentialCount (binomialMap F r u) 1 (b / a ^ r)
      else
        differentialCount (binomialMap F r u) 1 (b / ((-1) ^ (r + 1) * a ^ r)) := by
  split_ifs with h1
  · exact differentialCount_binomialMap_of_quadraticChar_eq_one r u ha h1 b
  · rcases quadraticChar_dichotomy ha with h1' | hm1
    · exact absurd h1' h1
    · exact differentialCount_binomialMap_of_quadraticChar_eq_neg_one hcard4 r u ha hm1 b

/-- Differential scaling reduction for the unit binomial $F_r(x) = x^r (1 + \chi(x))$ when
$|F| \equiv 3 \pmod{4}$ and $a \in F^\times$. -/
theorem differentialCount_unitBinomialMap [DecidableEq F] (hcard4 : Fintype.card F % 4 = 3)
    (r : ℕ) (a b : F) (ha : a ≠ 0) :
    differentialCount (unitBinomialMap F r) a b =
      if quadraticChar F a = 1 then
        differentialCount (unitBinomialMap F r) 1 (b / a ^ r)
      else
        differentialCount (unitBinomialMap F r) 1 (b / ((-1) ^ (r + 1) * a ^ r)) := by
  rw [unitBinomialMap_def]
  exact differentialCount_binomialMap hcard4 r 1 a b ha

/-- Boomerang scaling reduction for $F_{r, u}$ at a nonzero square $a \in F^\times$
($\chi(a) = 1$). -/
theorem boomerangCount_binomialMap_of_quadraticChar_eq_one [DecidableEq F] (r : ℕ)
    (u : F) {a : F} (ha : a ≠ 0) (hχa : quadraticChar F a = 1) (b : F) :
    boomerangCount (binomialMap F r u) a b =
      boomerangCount (binomialMap F r u) 1 (b / a ^ r) := by
  rw [boomerangCount_eq_card, boomerangCount_eq_card]
  have har : a ^ r ≠ 0 := pow_ne_zero r ha
  refine card_bij (fun xy _ ↦ (xy.1 / a, xy.2 / a)) (fun xy hxy ↦ ?_)
    (fun xy₁ _ xy₂ _ h ↦ ?_) (fun uv huv ↦ ⟨(a * uv.1, a * uv.2), ?_, ?_⟩)
  · rcases xy with ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and] at hxy ⊢
    rcases hxy with ⟨h1, h2⟩
    have hx0 : a * (x / a) = x := mul_div_cancel₀ _ ha
    have hy0 : a * (y / a) = y := mul_div_cancel₀ _ ha
    have hx1 : a * (x / a + 1) = x + a := by rw [mul_add, hx0, mul_one]
    have hy1 : a * (y / a + 1) = y + a := by rw [mul_add, hy0, mul_one]
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff har, mul_comm, mul_sub,
        ← binomialMap_mul_of_quadraticChar_eq_one hχa,
        ← binomialMap_mul_of_quadraticChar_eq_one hχa, hx0, hy0, h1]
    · rw [eq_div_iff har, mul_comm, mul_sub,
        ← binomialMap_mul_of_quadraticChar_eq_one hχa,
        ← binomialMap_mul_of_quadraticChar_eq_one hχa, hx1, hy1, h2]
  · rcases xy₁ with ⟨x₁, y₁⟩
    rcases xy₂ with ⟨x₂, y₂⟩
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨(div_left_inj₀ ha).mp h.1, (div_left_inj₀ ha).mp h.2⟩
  · rcases uv with ⟨x', y'⟩
    simp only [mem_filter, mem_univ, true_and] at huv ⊢
    rcases huv with ⟨h1, h2⟩
    have hx1 : a * x' + a = a * (x' + 1) := by ring
    have hy1 : a * y' + a = a * (y' + 1) := by ring
    refine ⟨?_, ?_⟩
    · rw [binomialMap_mul_of_quadraticChar_eq_one hχa,
        binomialMap_mul_of_quadraticChar_eq_one hχa, ← mul_sub, h1, mul_div_cancel₀ _ har]
    · rw [hx1, hy1, binomialMap_mul_of_quadraticChar_eq_one hχa,
        binomialMap_mul_of_quadraticChar_eq_one hχa, ← mul_sub, h2, mul_div_cancel₀ _ har]
  · rcases uv with ⟨x', y'⟩
    simp only [Prod.mk.injEq]
    exact ⟨mul_div_cancel_left₀ x' ha, mul_div_cancel_left₀ y' ha⟩

/-- Boomerang scaling reduction for $F_{r, u}$ at a non-square $a \in F^\times$ ($\chi(a) = -1$)
when $|F| \equiv 3 \pmod{4}$. -/
theorem boomerangCount_binomialMap_of_quadraticChar_eq_neg_one [DecidableEq F]
    (hcard4 : Fintype.card F % 4 = 3) (r : ℕ) (u : F) {a : F} (ha : a ≠ 0)
    (hχa : quadraticChar F a = -1) (b : F) :
    boomerangCount (binomialMap F r u) a b =
      boomerangCount (binomialMap F r u) 1 (b / ((-1) ^ r * a ^ r)) := by
  rw [boomerangCount_eq_card, boomerangCount_eq_card]
  have hχna : quadraticChar F (-a) = 1 := by
    rw [show (-a : F) = (-1 : F) * a by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, hχa]
    norm_num
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hcoef_eq : (-a) ^ r = (-1 : F) ^ r * a ^ r := by
    rw [show (-a : F) = (-1 : F) * a by ring, mul_pow]
  have hcoef_ne : (-1 : F) ^ r * a ^ r ≠ 0 := by
    rw [← hcoef_eq]
    exact pow_ne_zero r hna
  refine card_bij (fun xy _ ↦ ((xy.1 + a) / (-a), (xy.2 + a) / (-a)))
    (fun xy hxy ↦ ?_) (fun xy₁ _ xy₂ _ h ↦ ?_)
    (fun uv huv ↦ ⟨((-a) * (uv.1 + 1), (-a) * (uv.2 + 1)), ?_, ?_⟩)
  · rcases xy with ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and] at hxy ⊢
    rcases hxy with ⟨h1, h2⟩
    set x' := (x + a) / (-a)
    set y' := (y + a) / (-a)
    have hx0 : (-a) * x' = x + a := mul_div_cancel₀ _ hna
    have hy0 : (-a) * y' = y + a := mul_div_cancel₀ _ hna
    have hx1 : (-a) * (x' + 1) = x := by linear_combination hx0
    have hy1 : (-a) * (y' + 1) = y := by linear_combination hy0
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hcoef_ne, mul_comm, ← hcoef_eq, mul_sub,
        ← binomialMap_mul_of_quadraticChar_eq_one hχna,
        ← binomialMap_mul_of_quadraticChar_eq_one hχna, hx0, hy0, h2]
    · rw [eq_div_iff hcoef_ne, mul_comm, ← hcoef_eq, mul_sub,
        ← binomialMap_mul_of_quadraticChar_eq_one hχna,
        ← binomialMap_mul_of_quadraticChar_eq_one hχna, hx1, hy1, h1]
  · rcases xy₁ with ⟨x₁, y₁⟩
    rcases xy₂ with ⟨x₂, y₂⟩
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨add_right_cancel ((div_left_inj₀ hna).mp h.1),
      add_right_cancel ((div_left_inj₀ hna).mp h.2)⟩
  · rcases uv with ⟨x', y'⟩
    simp only [mem_filter, mem_univ, true_and] at huv ⊢
    rcases huv with ⟨h1, h2⟩
    have hx0 : (-a) * (x' + 1) + a = (-a) * x' := by ring
    have hy0 : (-a) * (y' + 1) + a = (-a) * y' := by ring
    refine ⟨?_, ?_⟩
    · rw [binomialMap_mul_of_quadraticChar_eq_one hχna,
        binomialMap_mul_of_quadraticChar_eq_one hχna, ← mul_sub, hcoef_eq, h2,
        mul_div_cancel₀ _ hcoef_ne]
    · rw [hx0, hy0, binomialMap_mul_of_quadraticChar_eq_one hχna,
        binomialMap_mul_of_quadraticChar_eq_one hχna, ← mul_sub, hcoef_eq, h1,
        mul_div_cancel₀ _ hcoef_ne]
  · rcases uv with ⟨x', y'⟩
    simp only [Prod.mk.injEq]
    have hx0 : (-a) * (x' + 1) + a = (-a) * x' := by ring
    have hy0 : (-a) * (y' + 1) + a = (-a) * y' := by ring
    rw [hx0, hy0]
    exact ⟨mul_div_cancel_left₀ x' hna, mul_div_cancel_left₀ y' hna⟩

/-- Boomerang scaling reduction for $F_{r, u}(x) = x^r (1 + u \chi(x))$ over a finite field $F$
with $|F| \equiv 3 \pmod{4}$ and $a \in F^\times$:
$$\beta_{F_{r, u}}(a, b) = \begin{cases}
  \beta_{F_{r, u}}(1, b / a^r) & \text{if } \chi(a) = 1,\\
  \beta_{F_{r, u}}(1, b / ((-1)^r a^r)) & \text{if } \chi(a) = -1.
\end{cases}$$ -/
theorem boomerangCount_binomialMap [DecidableEq F] (hcard4 : Fintype.card F % 4 = 3)
    (r : ℕ) (u a b : F) (ha : a ≠ 0) :
    boomerangCount (binomialMap F r u) a b =
      if quadraticChar F a = 1 then
        boomerangCount (binomialMap F r u) 1 (b / a ^ r)
      else
        boomerangCount (binomialMap F r u) 1 (b / ((-1) ^ r * a ^ r)) := by
  split_ifs with h1
  · exact boomerangCount_binomialMap_of_quadraticChar_eq_one r u ha h1 b
  · rcases quadraticChar_dichotomy ha with h1' | hm1
    · exact absurd h1' h1
    · exact boomerangCount_binomialMap_of_quadraticChar_eq_neg_one hcard4 r u ha hm1 b

/-- Boomerang scaling reduction for the unit binomial $F_r(x) = x^r (1 + \chi(x))$ when
$|F| \equiv 3 \pmod{4}$ and $a \in F^\times$. -/
theorem boomerangCount_unitBinomialMap [DecidableEq F] (hcard4 : Fintype.card F % 4 = 3)
    (r : ℕ) (a b : F) (ha : a ≠ 0) :
    boomerangCount (unitBinomialMap F r) a b =
      if quadraticChar F a = 1 then
        boomerangCount (unitBinomialMap F r) 1 (b / a ^ r)
      else
        boomerangCount (unitBinomialMap F r) 1 (b / ((-1) ^ r * a ^ r)) := by
  rw [unitBinomialMap_def]
  exact boomerangCount_binomialMap hcard4 r 1 a b ha

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$, the parametric binomial $F_{r, u}$
satisfies `HasDiffEquivOne`. -/
theorem hasDiffEquivOne_binomialMap (hcard4 : Fintype.card F % 4 = 3) (r : ℕ) (u : F) :
    HasDiffEquivOne (binomialMap F r u) := by
  classical
  rw [hasDiffEquivOne_def]
  intro a ha
  rcases quadraticChar_dichotomy ha with h1 | hm1
  · have hc : (a ^ r)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero r ha)
    refine ⟨Equiv.mulRight₀ (a ^ r)⁻¹ hc, fun b ↦ ?_⟩
    rw [differentialCount_binomialMap_of_quadraticChar_eq_one r u ha h1 b, div_eq_mul_inv]
    rfl
  · have hcoef : (-1 : F) ^ (r + 1) * a ^ r ≠ 0 :=
      mul_ne_zero (pow_ne_zero (r + 1) (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero r ha)
    refine ⟨Equiv.mulRight₀ ((-1 : F) ^ (r + 1) * a ^ r)⁻¹ (inv_ne_zero hcoef), fun b ↦ ?_⟩
    rw [differentialCount_binomialMap_of_quadraticChar_eq_neg_one hcard4 r u ha hm1 b,
      div_eq_mul_inv]
    rfl

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$, the unit binomial $F_r$ satisfies
`HasDiffEquivOne`. -/
theorem hasDiffEquivOne_unitBinomialMap (hcard4 : Fintype.card F % 4 = 3) (r : ℕ) :
    HasDiffEquivOne (unitBinomialMap F r) := by
  rw [unitBinomialMap_def]
  exact hasDiffEquivOne_binomialMap hcard4 r 1

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$, bounding $\beta_{F_{r, u}} \le k$
reduces to bounding $\beta_{F_{r, u}}(1, b) \le k$ for all $b \in F^\times$. -/
theorem boomerangUniformity_binomialMap_le_iff (hcard4 : Fintype.card F % 4 = 3)
    (r : ℕ) (u : F) {k : ℕ} :
    boomerangUniformity (binomialMap F r u) ≤ k ↔
      ∀ b : F, b ≠ 0 → boomerangCount (binomialMap F r u) 1 b ≤ k := by
  classical
  rw [boomerangUniformity_le_iff]
  refine ⟨fun h b hb ↦ h 1 b one_ne_zero hb, fun h a b ha hb ↦ ?_⟩
  rw [boomerangCount_binomialMap hcard4 r u a b ha]
  split_ifs
  · exact h _ (div_ne_zero hb (pow_ne_zero r ha))
  · have hcoef : (-1 : F) ^ r * a ^ r ≠ 0 :=
      mul_ne_zero (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero r ha)
    exact h _ (div_ne_zero hb hcoef)

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$, bounding $\beta_{F_r} \le k$ reduces to
bounding $\beta_{F_r}(1, b) \le k$ for all $b \in F^\times$. -/
theorem boomerangUniformity_unitBinomialMap_le_iff (hcard4 : Fintype.card F % 4 = 3)
    (r : ℕ) {k : ℕ} :
    boomerangUniformity (unitBinomialMap F r) ≤ k ↔
      ∀ b : F, b ≠ 0 → boomerangCount (unitBinomialMap F r) 1 b ≤ k := by
  rw [unitBinomialMap_def]
  exact boomerangUniformity_binomialMap_le_iff hcard4 r 1

end ScalingReductions

/-! ### 2. Scaling Counterexample over $\mathbb{F}_5$ ($|F| \equiv 1 \pmod{4}$) -/

section ScalingCounterexample

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over $\mathbb{F}_5$ (`Fintype.card (ZMod 5) % 4 = 1`), $a = 2$ is a non-square
($\chi(2) = -1$), and the differential reduction formula for $F_{2, 1}$ fails at $b = 0$:
$\delta_{F_{2, 1}}(2, 0) = 3$ whereas $\delta_{F_{2, 1}}(1, 0 / ((-1)^3 \cdot 2^2)) = 1$. -/
theorem counterexample_scaling_differentialCount_zmod5 :
    quadraticChar (ZMod 5) 2 = -1 ∧
      differentialCount (binomialMap (ZMod 5) 2 1) 2 0 = 3 ∧
      differentialCount (binomialMap (ZMod 5) 2 1) 1
        (0 / ((-1 : ZMod 5) ^ (2 + 1) * (2 : ZMod 5) ^ 2)) = 1 ∧
      differentialCount (binomialMap (ZMod 5) 2 1) 2 0 ≠
        differentialCount (binomialMap (ZMod 5) 2 1) 1
          (0 / ((-1 : ZMod 5) ^ (2 + 1) * (2 : ZMod 5) ^ 2)) := by
  rw [zero_div]
  simp only [differentialCount_eq_card, binomialMap_apply]
  decide

/-- Over $\mathbb{F}_5$, the binomial $F_{2, 1}(x) = x^2 (1 + \chi(x))$ does not even satisfy
`HasDiffEquivOne`, since $\delta_{F_{2, 1}}(2, 0) = 3$ while $\delta_{F_{2, 1}}(1, c) \le 2$ for
every $c \in \mathbb{F}_5$. -/
theorem counterexample_scaling_not_hasDiffEquivOne_zmod5 :
    ¬ HasDiffEquivOne (binomialMap (ZMod 5) 2 1) := by
  rw [hasDiffEquivOne_def]
  intro h
  obtain ⟨g, hg⟩ := h 2 (by decide)
  have h20 : differentialCount (binomialMap (ZMod 5) 2 1) 2 0 = 3 :=
    counterexample_scaling_differentialCount_zmod5.2.1
  have h1le : ∀ c : ZMod 5, differentialCount (binomialMap (ZMod 5) 2 1) 1 c ≤ 2 := by
    simp only [differentialCount_eq_card, binomialMap_apply]
    decide
  have hbad := h1le (g 0)
  rw [← hg 0, h20] at hbad
  omega

/-- Over $\mathbb{F}_5$ (`Fintype.card (ZMod 5) % 4 = 1`), the boomerang reduction formula for
$F_{2, 1}$ at $a = 2$ ($\chi(2) = -1$) and $b = 2$ also fails:
$\beta_{F_{2, 1}}(2, 2) = 2$ whereas $\beta_{F_{2, 1}}(1, 2 / ((-1)^2 \cdot 2^2)) = 0$. -/
theorem counterexample_scaling_boomerangCount_zmod5 :
    boomerangCount (binomialMap (ZMod 5) 2 1) 2 2 = 2 ∧
      boomerangCount (binomialMap (ZMod 5) 2 1) 1
        (2 / ((-1 : ZMod 5) ^ 2 * (2 : ZMod 5) ^ 2)) = 0 ∧
      boomerangCount (binomialMap (ZMod 5) 2 1) 2 2 ≠
        boomerangCount (binomialMap (ZMod 5) 2 1) 1
          (2 / ((-1 : ZMod 5) ^ 2 * (2 : ZMod 5) ^ 2)) := by
  have hdiv : (2 : ZMod 5) / ((-1 : ZMod 5) ^ 2 * (2 : ZMod 5) ^ 2) = 3 := by
    symm
    rw [eq_div_iff (by decide)]
    decide
  rw [hdiv]
  simp only [boomerangCount_eq_card, binomialMap_apply]
  decide

end ScalingCounterexample

/-! ### 3. Cardinalities of the Quadratic-Character Partitions $S_{ij}$ -/

section QuadPairSetCard

variable {F : Type*} [Field F] [Fintype F]

private lemma ringChar_ne_two_of_card_mod_four {r : ℕ}
    (h : Fintype.card F % 4 = r) (hr : r = 1 ∨ r = 3) : ringChar F ≠ 2 := by
  rw [Ne, FiniteField.even_card_iff_char_two]
  omega

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$, the characteristic of $F$ is odd. -/
theorem ringChar_ne_two_of_card_mod_four_eq_three (hcard4 : Fintype.card F % 4 = 3) :
    ringChar F ≠ 2 :=
  ringChar_ne_two_of_card_mod_four hcard4 (Or.inr rfl)

private lemma quadSign_sq (b : Bool) : quadSign b * quadSign b = 1 := by
  cases b <;> rfl

private lemma quadSign_ne_zero (b : Bool) : quadSign b ≠ 0 := by
  cases b <;> decide

private lemma zero_notMem_quadPairSet (i j : Bool) : (0 : F) ∉ quadPairSet F i j := by
  classical
  rw [mem_quadPairSet F, quadraticChar_zero]
  rintro ⟨h, _⟩
  exact quadSign_ne_zero i h.symm

private lemma neg_one_notMem_quadPairSet (i j : Bool) : (-1 : F) ∉ quadPairSet F i j := by
  classical
  rw [mem_quadPairSet F, neg_add_cancel, quadraticChar_zero]
  rintro ⟨_, h⟩
  exact quadSign_ne_zero j h.symm

private lemma four_mul_card_quadPairSet [DecidableEq F] (hF : ringChar F ≠ 2) (i j : Bool) :
    4 * ((quadPairSet F i j).card : ℤ) =
      (Fintype.card F : ℤ) - 2 - quadSign j -
        quadSign i * quadraticChar F (-1) - quadSign i * quadSign j := by
  set w : F → ℤ := fun x ↦
    (1 + quadSign i * quadraticChar F x) * (1 + quadSign j * quadraticChar F (x + 1))
  have h0_ne_neg1 : (0 : F) ≠ -1 := by
    intro h0
    exact one_ne_zero (neg_eq_zero.mp h0.symm)
  have hsum_eval : ∑ x : F, w x = (Fintype.card F : ℤ) - quadSign i * quadSign j := by
    have hexp : ∀ x : F, w x = 1 + quadSign i * quadraticChar F x +
        quadSign j * quadraticChar F (x + 1) +
        (quadSign i * quadSign j) * quadraticChar F (x * (x + 1)) := fun x ↦ by
      dsimp only [w]
      rw [map_mul]
      ring
    simp_rw [hexp, sum_add_distrib, ← mul_sum]
    have hsum1 : ∑ _x : F, (1 : ℤ) = Fintype.card F := by simp
    have hsum_x : ∑ x : F, quadraticChar F x = 0 := quadraticChar_sum_zero hF
    have hsum_x1 : ∑ x : F, quadraticChar F (x + 1) = 0 :=
      (Equiv.sum_comp (Equiv.addRight (1 : F)) (fun y ↦ quadraticChar F y)).trans hsum_x
    have hsum_prod : ∑ x : F, quadraticChar F (x * (x + 1)) = -1 := by
      simpa using sum_quadraticChar_mul_linear_of_ne_zero hF (1 : F) (c := (1 : F)) one_ne_zero
    rw [hsum1, hsum_x, hsum_x1, hsum_prod]
    ring
  have hrest_eq :
      ∑ x ∈ (univ.erase (0 : F)).erase (-1 : F), w x = 4 * ((quadPairSet F i j).card : ℤ) := by
    have hsub : quadPairSet F i j ⊆ (univ.erase (0 : F)).erase (-1 : F) := by
      intro x hx
      rw [mem_erase, mem_erase]
      exact ⟨fun h ↦ neg_one_notMem_quadPairSet i j (h ▸ hx),
        fun h ↦ zero_notMem_quadPairSet i j (h ▸ hx), mem_univ x⟩
    rw [← sum_subset hsub]
    · have hw4 : ∀ x ∈ quadPairSet F i j, w x = 4 := by
        intro x hx
        rw [mem_quadPairSet F] at hx
        dsimp only [w]
        rw [hx.1, hx.2, quadSign_sq, quadSign_sq]
        norm_num
      rw [sum_congr rfl hw4, sum_const, nsmul_eq_mul, mul_comm]
    · intro x hx hnot
      rw [mem_erase, mem_erase] at hx
      rcases hx with ⟨hx_m1, hx_0, _⟩
      have hx1_0 : x + 1 ≠ 0 := fun h ↦ hx_m1 (eq_neg_of_add_eq_zero_left h)
      rw [mem_quadPairSet F, not_and_or] at hnot
      dsimp only [w]
      rcases hnot with hni | hnj
      · rcases quadraticChar_dichotomy hx_0 with h1 | hm1 <;>
          cases i <;> simp_all
      · rcases quadraticChar_dichotomy hx1_0 with h1 | hm1 <;>
          cases j <;> simp_all
  have hsplit :
      ∑ x : F, w x = w 0 + w (-1) + ∑ x ∈ (univ.erase (0 : F)).erase (-1 : F), w x := by
    have hm0 : (0 : F) ∈ (univ : Finset F) := mem_univ 0
    have hm1 : (-1 : F) ∈ (univ : Finset F).erase 0 :=
      mem_erase.mpr ⟨h0_ne_neg1.symm, mem_univ (-1)⟩
    rw [← add_sum_erase _ _ hm0, ← add_sum_erase _ _ hm1, add_assoc]
  have hw0 : w 0 = 1 + quadSign j := by
    dsimp only [w]
    rw [quadraticChar_zero, zero_add, map_one]
    ring
  have hwm1 : w (-1) = 1 + quadSign i * quadraticChar F (-1) := by
    dsimp only [w]
    rw [neg_add_cancel, quadraticChar_zero]
    ring
  rw [hsplit, hw0, hwm1, hrest_eq] at hsum_eval
  linarith

/-- Cardinalities of $S_{00}, S_{01}, S_{10}, S_{11}$ over a finite field $F$ with
$|F| \equiv 1 \pmod{4}$: $\#S_{00} = (|F| - 5) / 4$ and
$\#S_{01} = \#S_{10} = \#S_{11} = (|F| - 1) / 4$. -/
theorem card_quadPairSet_of_card_mod_four_eq_one (hcard4 : Fintype.card F % 4 = 1) :
    (quadPairSet F false false).card = (Fintype.card F - 5) / 4 ∧
      (quadPairSet F false true).card = (Fintype.card F - 1) / 4 ∧
      (quadPairSet F true false).card = (Fintype.card F - 1) / 4 ∧
      (quadPairSet F true true).card = (Fintype.card F - 1) / 4 := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four hcard4 (Or.inl rfl)
  have hχm1 : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff]
    omega
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h00 := four_mul_card_quadPairSet hF false false
  have h01 := four_mul_card_quadPairSet hF false true
  have h10 := four_mul_card_quadPairSet hF true false
  have h11 := four_mul_card_quadPairSet hF true true
  simp only [quadSign_false, quadSign_true, hχm1] at h00 h01 h10 h11
  omega

/-- Cardinalities of $S_{00}, S_{01}, S_{10}, S_{11}$ over a finite field $F$ with
$|F| \equiv 3 \pmod{4}$: $\#S_{00} = \#S_{10} = \#S_{11} = (|F| - 3) / 4$ and
$\#S_{01} = (|F| + 1) / 4$. -/
theorem card_quadPairSet_of_card_mod_four_eq_three (hcard4 : Fintype.card F % 4 = 3) :
    (quadPairSet F false false).card = (Fintype.card F - 3) / 4 ∧
      (quadPairSet F false true).card = (Fintype.card F + 1) / 4 ∧
      (quadPairSet F true false).card = (Fintype.card F - 3) / 4 ∧
      (quadPairSet F true true).card = (Fintype.card F - 3) / 4 := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four hcard4 (Or.inr rfl)
  have hχm1 : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h00 := four_mul_card_quadPairSet hF false false
  have h01 := four_mul_card_quadPairSet hF false true
  have h10 := four_mul_card_quadPairSet hF true false
  have h11 := four_mul_card_quadPairSet hF true true
  simp only [quadSign_false, quadSign_true, hχm1] at h00 h01 h10 h11
  omega

/-- Every element $x \in F$ is either $0$, $-1$, or belongs to a unique partition finset
$S_{ij} = \mathrm{quadPairSet}\, F\, i\, j$. -/
theorem eq_zero_or_eq_neg_one_or_mem_quadPairSet (x : F) :
    x = 0 ∨ x = -1 ∨ ∃ i j : Bool, x ∈ quadPairSet F i j := by
  classical
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  by_cases hxm1 : x = -1
  · exact Or.inr (Or.inl hxm1)
  refine Or.inr (Or.inr ?_)
  have hx1 : x + 1 ≠ 0 := fun h ↦ hxm1 (eq_neg_of_add_eq_zero_left h)
  rcases quadraticChar_dichotomy hx0 with hi | hi <;>
    rcases quadraticChar_dichotomy hx1 with hj | hj
  · exact ⟨false, false, (mem_quadPairSet F).mpr ⟨hi, hj⟩⟩
  · exact ⟨false, true, (mem_quadPairSet F).mpr ⟨hi, hj⟩⟩
  · exact ⟨true, false, (mem_quadPairSet F).mpr ⟨hi, hj⟩⟩
  · exact ⟨true, true, (mem_quadPairSet F).mpr ⟨hi, hj⟩⟩

/-- Distinct index pairs $(i, j) \ne (i', j')$ yield disjoint quadratic-character partition
finsets $S_{ij}$ and $S_{i'j'}$. -/
theorem disjoint_quadPairSet {i j i' j' : Bool} (hne : (i, j) ≠ (i', j')) :
    Disjoint (quadPairSet F i j) (quadPairSet F i' j') := by
  classical
  rw [disjoint_left]
  intro x hx hx'
  rw [mem_quadPairSet F] at hx hx'
  have hsi : quadSign i = quadSign i' := hx.1.symm.trans hx'.1
  have hsj : quadSign j = quadSign j' := hx.2.symm.trans hx'.2
  have hi : i = i' := by cases i <;> cases i' <;> simp_all
  have hj : j = j' := by cases j <;> cases j' <;> simp_all
  exact hne (Prod.ext hi hj)

end QuadPairSetCard

/-! ### 4. Character Sum over a Quadratic Polynomial -/

section QuadraticPolynomialSum

/-- Evaluation of the quadratic character sum $\sum_{x \in F} \chi(a_2 x^2 + a_1 x + a_0)$ over a
finite field $F$ of odd characteristic with $a_2 \ne 0$: writing $d = a_1^2 - 4 a_0 a_2$, the sum
equals $(|F| - 1) \chi(a_2)$ when $d = 0$ and $-\chi(a_2)$ when $d \ne 0$. -/
theorem sum_quadraticChar_quadratic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F) :
    (∑ x : F, quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀)) =
      if a₁ ^ 2 - 4 * a₀ * a₂ = 0 then
        ((Fintype.card F : ℤ) - 1) * quadraticChar F a₂
      else
        -quadraticChar F a₂ := by
  set d : F := a₁ ^ 2 - 4 * a₀ * a₂
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2a₂ : 2 * a₂ ≠ 0 := mul_ne_zero h2 ha₂
  have hterm : ∀ x : F,
      quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀) =
        quadraticChar F a₂ * quadraticChar F ((2 * a₂ * x + a₁) ^ 2 - d) := fun x ↦ by
    have hsq1 : quadraticChar F ((2 * a₂) ^ 2) = 1 := quadraticChar_sq_one' h2a₂
    have halg : (2 * a₂) ^ 2 * (a₂ * x ^ 2 + a₁ * x + a₀) =
        a₂ * ((2 * a₂ * x + a₁) ^ 2 - d) := by
      dsimp only [d]
      ring
    calc
      quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀)
          = quadraticChar F ((2 * a₂) ^ 2) * quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀) := by
            rw [hsq1, one_mul]
      _ = quadraticChar F ((2 * a₂) ^ 2 * (a₂ * x ^ 2 + a₁ * x + a₀)) := (map_mul _ _ _).symm
      _ = quadraticChar F (a₂ * ((2 * a₂ * x + a₁) ^ 2 - d)) := by rw [halg]
      _ = quadraticChar F a₂ * quadraticChar F ((2 * a₂ * x + a₁) ^ 2 - d) := map_mul _ _ _
  simp_rw [hterm, ← mul_sum]
  let e : F ≃ F := (Equiv.mulLeft₀ (2 * a₂) h2a₂).trans (Equiv.addRight a₁)
  have hbij : (∑ x : F, quadraticChar F ((2 * a₂ * x + a₁) ^ 2 - d)) =
      ∑ t : F, quadraticChar F (t ^ 2 - d) :=
    Equiv.sum_comp e (fun t ↦ quadraticChar F (t ^ 2 - d))
  rw [hbij]
  have hsq_sum : (∑ t : F, quadraticChar F (t ^ 2 - d)) =
      ∑ u : F, (1 + quadraticChar F (1 * u)) • quadraticChar F (u - d) := by
    simpa [one_mul] using
      TauCeti.sum_comp_mul_sq hF (a := (1 : F)) one_ne_zero (fun u ↦ quadraticChar F (u - d))
  rw [hsq_sum]
  have hsplit : (∑ u : F, (1 + quadraticChar F (1 * u)) • quadraticChar F (u - d)) =
      (∑ u : F, quadraticChar F (u - d)) + ∑ u : F, quadraticChar F (u * (1 * u + (-d))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [one_mul, smul_eq_mul, add_mul, one_mul, ← map_mul]
    congr 2
    ring
  rw [hsplit]
  have hshift : (∑ u : F, quadraticChar F (u - d)) = 0 :=
    (Equiv.sum_comp (Equiv.subRight d) (fun y ↦ quadraticChar F y)).trans
      (quadraticChar_sum_zero hF)
  rw [hshift, zero_add, sum_quadraticChar_mul_linear hF (1 : F) (-d), map_one]
  by_cases hd0 : d = 0
  · simp only [hd0, neg_zero, ↓reduceIte]
    ring
  · have hnd : -d ≠ 0 := neg_ne_zero.mpr hd0
    simp only [hd0, hnd, ↓reduceIte, add_zero, mul_neg, mul_one]

end QuadraticPolynomialSum

/-! ### 5. Weil Character Sum Bound and Quadratic-Character Specializations -/

section WeilCharacterSumInequality

private lemma mem_normalizedFactors_monic_iff {F : Type*} [Field F] [DecidableEq F] {f q : F[X]}
    (hf : f.Monic) :
    q ∈ UniqueFactorizationMonoid.normalizedFactors f ↔
      q.Monic ∧ Irreducible q ∧ q ∣ f := by
  rw [Polynomial.mem_normalizedFactors_iff hf.ne_zero]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩

private lemma prod_normalizedFactors_eq_of_monic {F : Type*} [Field F] [DecidableEq F] {f : F[X]}
    (hf : f.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
  rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

private lemma prod_normalizedFactors_pow_multiplicity {F : Type*} [Field F] [DecidableEq F]
    {f : F[X]} (hf : f.Monic) :
    (∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
      q ^ multiplicity q f) = f := by
  have hcnt : ∀ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
      multiplicity q f = (UniqueFactorizationMonoid.normalizedFactors f).count q := by
    intro q hq
    obtain ⟨hqm, hqi, _⟩ := (mem_normalizedFactors_monic_iff hf).mp (Multiset.mem_toFinset.mp hq)
    have hfin := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hf.ne_zero
    exact (UniqueFactorizationMonoid.count_normalizedFactors_eq hqi hqm.normalize_eq_self
      (pow_multiplicity_dvd q f) (hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _))).symm
  rw [prod_congr rfl fun q hq ↦ by rw [hcnt q hq], ← Finset.prod_multiset_count,
    prod_normalizedFactors_eq_of_monic hf]

private lemma card_roots_toFinset_splittingField_eq_sum_natDegree {F E : Type*} [Field F]
    [PerfectField F] [Field E] [Algebra F E] [DecidableEq F] [DecidableEq E] {f : F[X]}
    (hf : f.Monic) [IsSplittingField F E f] :
    (f.map (algebraMap F E)).roots.toFinset.card =
      ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree := by
  have hbiUnion :
      (f.map (algebraMap F E)).roots.toFinset =
        (UniqueFactorizationMonoid.normalizedFactors f).toFinset.biUnion
          fun q ↦ (q.map (algebraMap F E)).roots.toFinset := by
    have hprod := prod_normalizedFactors_eq_of_monic hf
    ext α
    simp only [Multiset.mem_toFinset, mem_roots (hf.map _).ne_zero, IsRoot.def, mem_biUnion]
    conv_lhs => rw [← hprod, Polynomial.map_multiset_prod, eval_multiset_prod,
      Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hev⟩
      obtain ⟨hqm, _, _⟩ := (mem_normalizedFactors_monic_iff hf).mp hq
      exact ⟨q, hq, (mem_roots (hqm.map _).ne_zero).mpr hev⟩
    · rintro ⟨q, hq, hroot⟩
      obtain ⟨hqm, _, _⟩ := (mem_normalizedFactors_monic_iff hf).mp hq
      exact ⟨q.map (algebraMap F E), ⟨q, hq, rfl⟩,
        (mem_roots (hqm.map _).ne_zero).mp hroot⟩
  rw [hbiUnion, Finset.card_biUnion]
  · refine sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hqm, hqi, hqd⟩ := (mem_normalizedFactors_monic_iff hf).mp (Multiset.mem_toFinset.mp hq)
    have hsep : (q.map (algebraMap F E)).Separable :=
      (PerfectField.separable_of_irreducible hqi).map
    have hsp : (q.map (algebraMap F E)).Splits :=
      (IsSplittingField.splits E f).of_dvd ((hf.map (algebraMap F E)).ne_zero)
        (Polynomial.map_dvd _ hqd)
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hsp.natDegree_eq_card_roots,
      hqm.natDegree_map]
  · intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨hq₁m, hq₁i, _⟩ := (mem_normalizedFactors_monic_iff hf).mp (Multiset.mem_toFinset.mp hq₁)
    obtain ⟨hq₂m, hq₂i, _⟩ := (mem_normalizedFactors_monic_iff hf).mp (Multiset.mem_toFinset.mp hq₂)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α hα₁ hα₂
    rw [Multiset.mem_toFinset, mem_roots (hq₁m.map _).ne_zero, IsRoot.def, eval_map,
      ← aeval_def] at hα₁
    rw [Multiset.mem_toFinset, mem_roots (hq₂m.map _).ne_zero, IsRoot.def, eval_map,
      ← aeval_def] at hα₂
    have hcop : IsCoprime q₁ q₂ := hq₁i.coprime_iff_not_dvd.mpr fun hdvd ↦
      hne (eq_of_monic_of_associated hq₁m hq₂m (hq₁i.associated_of_dvd hq₂i hdvd))
    obtain ⟨a, b, hab⟩ := hcop
    have h0 := congrArg (aeval α) hab
    rw [map_add, map_mul, map_mul, hα₁, hα₂, mul_zero, mul_zero, add_zero, map_one] at h0
    exact zero_ne_one h0

private lemma norm_mulChar_le_one {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ) (x : F) :
    ‖χ x‖ ≤ 1 := by
  classical
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, norm_zero]; exact zero_le_one
  · have hcard : 0 < Fintype.card Fˣ := Fintype.card_pos
    have hpow : (χ x) ^ Fintype.card Fˣ = 1 := by
      rw [← map_pow]
      have hu : x ^ Fintype.card Fˣ = 1 := by
        rw [← Units.val_mk0 hx, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [hu, map_one]
    have hnorm : ‖χ x‖ ^ Fintype.card Fˣ = 1 := by rw [← norm_pow, hpow, norm_one]
    exact le_of_not_gt fun hgt ↦ ne_of_gt (one_lt_pow₀ hgt hcard.ne') hnorm

/-- Weil character sum bound over a finite field $F$: for a multiplicative character
$\eta : F \to \mathbb{C}$ of order $m > 1$, a monic polynomial $f \in F[X]$ that is not an $m$-th
power in $F[X]$ (automatically of positive degree) with $d$ distinct roots in a splitting field
$E / F$, and any $a \in F$,
$$\left\|\sum_{x \in F} \eta(a f(x))\right\| \le (d - 1)\sqrt{|F|}.$$ -/
theorem norm_sum_mulChar_eval_le_of_splitting {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [DecidableEq E] (η : MulChar F ℂ) {m : ℕ} (hm1 : 1 < m)
    (hord : orderOf η = m) {f : F[X]} (hf_mon : f.Monic)
    (hf_not_pow : ∀ g : F[X], f ≠ g ^ m) [IsSplittingField F E f] {d : ℕ}
    (hd : (f.map (algebraMap F E)).roots.toFinset.card = d) (a : F) :
    ‖∑ x : F, η (a * f.eval x)‖ ≤ ((d : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  have hm_pos : 0 < m := by omega
  set S : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  let mult : F[X] → ℕ := fun π ↦ multiplicity π f
  have hS_mem : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ mult π := fun π hπ ↦ by
    obtain ⟨hmon, hirr, hdvd⟩ := (mem_normalizedFactors_monic_iff hf_mon).mp
      (Multiset.mem_toFinset.mp hπ)
    have hfin := FiniteMultiplicity.of_not_isUnit hirr.not_isUnit hf_mon.ne_zero
    exact ⟨hmon, hirr, hfin.le_multiplicity_of_pow_dvd (by simpa using hdvd)⟩
  have hf_fac : f = ∏ π ∈ S, π ^ mult π := (prod_normalizedFactors_pow_multiplicity hf_mon).symm
  have hd_eq : d = ∑ π ∈ S, π.natDegree := by
    rw [← hd]
    exact card_roots_toFinset_splittingField_eq_sum_natDegree hf_mon
  have hex_ndvd : ∃ π ∈ S, ¬ m ∣ mult π := by
    by_contra hall
    push Not at hall
    refine hf_not_pow (∏ π ∈ S, π ^ (mult π / m)) ?_
    rw [← Finset.prod_pow]
    conv_lhs => rw [hf_fac]
    exact prod_congr rfl fun π hπ ↦ by rw [← pow_mul, Nat.div_mul_cancel (hall π hπ)]
  set S₁ := S.filter (fun π ↦ ¬ m ∣ mult π)
  set S₀ := S.filter (fun π ↦ m ∣ mult π)
  have hS₁_ne : S₁.Nonempty :=
    let ⟨π, hπS, hnd⟩ := hex_ndvd; ⟨π, mem_filter.mpr ⟨hπS, hnd⟩⟩
  have hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π := fun π hπ ↦
    ⟨(hS_mem π (mem_filter.mp hπ).1).1, (hS_mem π (mem_filter.mp hπ).1).2.1⟩
  set g := Nat.gcd m (S₁.gcd mult)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm_pos
  have hg_m : g ∣ m := Nat.gcd_dvd_left _ _
  have hg_mult : ∀ π ∈ S₁, g ∣ mult π := fun π hπ ↦
    (Nat.gcd_dvd_right m (S₁.gcd mult)).trans (Finset.gcd_dvd hπ)
  set k := m / g
  set χ : MulChar F ℂ := η ^ g
  have hχ_ord : orderOf χ = k := by rw [orderOf_pow_of_dvd hg_pos.ne' (hord.symm ▸ hg_m), hord]
  have hk_ge2 : 2 ≤ k := by
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hm_pos hg_m) hg_pos
    have hk_ne1 : k ≠ 1 := fun h1 ↦ by
      obtain ⟨π, hπ⟩ := hS₁_ne
      have hmul := Nat.mul_div_cancel' hg_m
      rw [show m / g = 1 from h1, mul_one] at hmul
      exact (mem_filter.mp hπ).2 (hmul ▸ hg_mult π hπ)
    omega
  let c : F[X] → ℕ := fun π ↦ mult π / g
  have hc_mul : ∀ π ∈ S₁, g * c π = mult π := fun π hπ ↦ Nat.mul_div_cancel' (hg_mult π hπ)
  have hc_pos : ∀ π ∈ S₁, 1 ≤ c π := fun π hπ ↦
    Nat.div_pos (Nat.le_of_dvd (hS_mem π (mem_filter.mp hπ).1).2.2 (hg_mult π hπ)) hg_pos
  have hnot_all : ∀ p : ℕ, p.Prime → p ∣ orderOf χ → ∃ π ∈ S₁, ¬ p ∣ c π := fun p hp hpd ↦ by
    by_contra hall
    push Not at hall
    have hgp_m : g * p ∣ m := by
      rw [hχ_ord] at hpd
      exact (Nat.mul_dvd_mul_left g hpd).trans ⟨1, by rw [mul_one, Nat.mul_div_cancel' hg_m]⟩
    have hgp_g : g * p ∣ g := Nat.dvd_gcd hgp_m (Finset.dvd_gcd fun π hπ ↦ by
      rw [← hc_mul π hπ]; exact Nat.mul_dvd_mul_left g (hall π hπ))
    exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_left hg_pos).mp (by rwa [mul_one]))
  set f₂ : F[X] := ∏ π ∈ S₁, π ^ c π
  set f₁ : F[X] := ∏ π ∈ S₁, π ^ mult π
  set f₀ : F[X] := ∏ π ∈ S₀, π ^ mult π
  set R₁ : F[X] := ∏ π ∈ S₁, π
  set R₀ : F[X] := ∏ π ∈ S₀, π
  have hR₀_mon : R₀.Monic := monic_prod_of_monic S₀ _ fun π hπ ↦ (hS_mem π (mem_filter.mp hπ).1).1
  have hf_split : f = f₁ * f₀ := by
    conv_lhs => rw [hf_fac]
    rw [← prod_filter_mul_prod_filter_not S (fun π ↦ ¬ m ∣ mult π)]
    simp only [not_not]
    rfl
  have hχ_f₂ : ∀ x : F, χ (f₂.eval x) = η (f₁.eval x) := fun x ↦ by
    rw [MulChar.pow_apply' η hg_pos.ne', ← map_pow, ← eval_pow, ← Finset.prod_pow]
    congr 2
    exact prod_congr rfl fun π hπ ↦ by rw [← pow_mul, mul_comm (c π) g, hc_mul π hπ]
  have hcore := ExponentialSum.norm_sum_mulChar_prod_pow_le (hχ_ord ▸ hk_ge2) hS₁_ne hS₁
    hc_pos hnot_all
  have hsum_decomp : (∑ x : F, η (a * f.eval x)) =
      η a * (∑ x : F, χ (f₂.eval x)) +
        ∑ x : F, η a * χ (f₂.eval x) * (η (f₀.eval x) - 1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    conv_lhs => rw [hf_split]
    rw [eval_mul, map_mul, map_mul, ← hχ_f₂ x]
    ring
  have herr_le : ‖∑ x : F, η a * χ (f₂.eval x) * (η (f₀.eval x) - 1)‖ ≤ (R₀.natDegree : ℝ) := by
    have hpt : ∀ x : F, ‖η a * χ (f₂.eval x) * (η (f₀.eval x) - 1)‖ ≤
        if R₀.eval x = 0 then 1 else 0 := fun x ↦ by
      by_cases hx0 : R₀.eval x = 0
      · rw [ite_eq_left hx0]
        rw [eval_prod, prod_eq_zero_iff] at hx0
        obtain ⟨π, hπ, hπx⟩ := hx0
        have hf₀_x : f₀.eval x = 0 := by
          rw [eval_prod]
          exact prod_eq_zero hπ (by
            rw [eval_pow, hπx, zero_pow (by have := (hS_mem π (mem_filter.mp hπ).1).2.2; omega)])
        rw [hf₀_x, MulChar.map_zero, zero_sub, norm_mul, norm_mul, norm_neg, norm_one, mul_one]
        simpa using mul_le_mul (norm_mulChar_le_one η _) (norm_mulChar_le_one χ _)
          (norm_nonneg _) zero_le_one
      · rw [ite_eq_right hx0]
        have hf₀_one : η (f₀.eval x) = 1 := by
          rw [eval_prod, map_prod]
          refine prod_eq_one fun π hπ ↦ ?_
          have hπ_ne : π.eval x ≠ 0 := fun h0 ↦ hx0 (by rw [eval_prod]; exact prod_eq_zero hπ h0)
          obtain ⟨q, hq⟩ := (mem_filter.mp hπ).2
          have hpow1 : η ^ m = 1 := hord ▸ pow_orderOf_eq_one η
          rw [eval_pow, hq, pow_mul, map_pow, map_pow, ← MulChar.pow_apply' η hm_pos.ne',
            hpow1, MulChar.one_apply (isUnit_iff_ne_zero.mpr hπ_ne), one_pow]
        rw [hf₀_one, sub_self, mul_zero, norm_zero]
    calc ‖∑ x : F, η a * χ (f₂.eval x) * (η (f₀.eval x) - 1)‖
        ≤ ∑ x : F, if R₀.eval x = 0 then (1 : ℝ) else 0 :=
          (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ hpt x)
      _ = ((univ.filter fun x : F ↦ R₀.eval x = 0).card : ℝ) := by simp
      _ ≤ (R₀.natDegree : ℝ) := by
          exact_mod_cast (card_le_card fun x hx ↦ by
            rw [Multiset.mem_toFinset, mem_roots hR₀_mon.ne_zero]
            exact (mem_filter.mp hx).2).trans ((Multiset.toFinset_card_le _).trans (card_roots' R₀))
  have hdeg_R₁_pos : 1 ≤ R₁.natDegree := by
    obtain ⟨π₀, hπ₀⟩ := hS₁_ne
    rw [natDegree_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1]
    exact lt_of_lt_of_le
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS₁ π₀ hπ₀).2))
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) hπ₀)
  have hdeg_sum : R₁.natDegree + R₀.natDegree = d := by
    rw [hd_eq, ← sum_filter_add_sum_filter_not S (fun π ↦ ¬ m ∣ mult π)]
    simp only [not_not]
    rw [natDegree_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1,
      natDegree_prod_of_monic S₀ _ fun π hπ ↦ (hS_mem π (mem_filter.mp hπ).1).1]
  have hd_pos : 1 ≤ d := by omega
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  rw [hsum_decomp, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd_pos]; simp]
  calc ‖η a * (∑ x : F, χ (f₂.eval x)) +
          ∑ x : F, η a * χ (f₂.eval x) * (η (f₀.eval x) - 1)‖
      ≤ ‖η a‖ * ‖∑ x : F, χ (f₂.eval x)‖ +
          ‖∑ x : F, η a * χ (f₂.eval x) * (η (f₀.eval x) - 1)‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 1 * (((R₁.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F)) + (R₀.natDegree : ℝ) :=
        add_le_add (mul_le_mul (norm_mulChar_le_one η _) hcore (norm_nonneg _) zero_le_one) herr_le
    _ ≤ ((R₁.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) +
          (R₀.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
        rw [one_mul]; gcongr
        simpa using mul_le_mul_of_nonneg_left hsqrt_ge1 (Nat.cast_nonneg _)
    _ = (((R₁.natDegree - 1) + R₀.natDegree : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
        push_cast; ring
    _ = ((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
        congr 2; exact_mod_cast (by omega : (R₁.natDegree - 1) + R₀.natDegree = d - 1)

private lemma orderOf_quadraticChar_complex {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    orderOf ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) = 2 := by
  rw [MulChar.orderOf_ringHomComp Int.cast_injective]
  exact orderOf_eq_prime
    (MulChar.isQuadratic_iff_sq_eq_one.mp (quadraticChar_isQuadratic F))
    (quadraticChar_ne_one hF)

/-- Real quadratic-character specialization of the Weil character sum bound: over a finite field
$F$ of odd characteristic, if $f \in F[X]$ is monic, not a square in $F[X]$ (hence of positive
degree), and has $d$ distinct roots in a splitting field $E / F$, then for every $a \in F$,
$$\left|\sum_{x \in F} \chi(a f(x))\right| \le (d - 1)\sqrt{|F|}.$$ -/
theorem abs_sum_quadraticChar_eval_le {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] [DecidableEq E] (hF : ringChar F ≠ 2) {f : F[X]} (hf_mon : f.Monic)
    (hf_not_pow : ∀ g : F[X], f ≠ g ^ 2) [IsSplittingField F E f]
    {d : ℕ} (hd : (f.map (algebraMap F E)).roots.toFinset.card = d) (a : F) :
    |((∑ x : F, quadraticChar F (a * f.eval x) : ℤ) : ℝ)| ≤
      ((d : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  let ψ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hord : orderOf ψ = 2 := orderOf_quadraticChar_complex hF
  have hbound := norm_sum_mulChar_eval_le_of_splitting ψ (by decide) hord
    hf_mon hf_not_pow hd a
  have hnorm : ‖∑ x : F, ψ (a * f.eval x)‖ =
      |((∑ x : F, quadraticChar F (a * f.eval x) : ℤ) : ℝ)| := by
    have hsum : (∑ x : F, ψ (a * f.eval x)) =
        ((∑ x : F, quadraticChar F (a * f.eval x) : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      simp [ψ]
    rw [hsum, Complex.norm_intCast]
  rwa [hnorm] at hbound

/-- Degree-bound corollary of the Weil quadratic-character inequality: over a finite field $F$ of
odd characteristic, if $f \in F[X]$ is monic and not a square in $F[X]$, then for every $a \in F$,
$$\left|\sum_{x \in F} \chi(a f(x))\right| \le (\deg(f) - 1)\sqrt{|F|}.$$ -/
theorem abs_sum_quadraticChar_eval_le_natDegree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf_mon : f.Monic)
    (hf_not_pow : ∀ g : F[X], f ≠ g ^ 2) (a : F) :
    |((∑ x : F, quadraticChar F (a * f.eval x) : ℤ) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  let E := f.SplittingField
  set d := (f.map (algebraMap F E)).roots.toFinset.card
  have h1 := abs_sum_quadraticChar_eval_le (E := E) hF hf_mon hf_not_pow rfl a
  have hd_le : d ≤ f.natDegree := by
    calc
      d ≤ (f.map (algebraMap F E)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (f.map (algebraMap F E)).natDegree := Polynomial.card_roots' _
      _ = f.natDegree := hf_mon.natDegree_map (algebraMap F E)
  have hd_cast : (d : ℝ) ≤ (f.natDegree : ℝ) := Nat.cast_le.mpr hd_le
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end WeilCharacterSumInequality

/-! ### 6. Vanishing of Quadratic Character Sums of Odd Functions -/

section OddQuadraticCharSum

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$, any odd function $f : F \to F$
($f(-x) = -f(x)$ for all $x \in F$) has vanishing quadratic character sum
$\sum_{x \in F} \chi(f(x)) = 0$. -/
theorem sum_quadraticChar_odd_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard4 : Fintype.card F % 4 = 3) {f : F → F} (hodd : ∀ x : F, f (-x) = -f x) :
    ∑ x : F, quadraticChar F (f x) = 0 := by
  have hneg : ∑ x : F, quadraticChar F (f x) = ∑ x : F, quadraticChar F (f (-x)) :=
    (Equiv.sum_comp (Equiv.neg F) (fun x ↦ quadraticChar F (f x))).symm
  have hterm : ∀ x : F, quadraticChar F (f (-x)) = -quadraticChar F (f x) := fun x ↦ by
    rw [hodd x, show (-f x : F) = (-1 : F) * f x by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, neg_one_mul]
  simp_rw [hterm, sum_neg_distrib] at hneg
  omega

end OddQuadraticCharSum

end Papers.arxiv_2605_23224
