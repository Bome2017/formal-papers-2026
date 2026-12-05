module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fubin Yan, Kenneth W. Shum, "Formalizing
   Extended Complex Numbers, Mobius Transformations, and Cross Ratio in Lean 4",
   arXiv:2606.20358, https://arxiv.org/abs/2606.20358. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_20358.QuotientAndSubgroups

/-!
# Existence and Uniqueness Determined by Three Points

This module formalizes Section 5 of Yan and Shum (`arXiv:2606.20358`):

* **Section 5.1 (Lemma 5.1)**: `fixes_three_is_id` — a linear fractional transformation fixing
  three distinct points in $\mathbb{C}_\infty$ is functionally equal to the identity, proved by
  separating the case where $\infty$ is fixed ($c = 0$, reducing to an affine map fixing two
  finite points) from the case where all three fixed points are finite (where the fixed-point
  quadratic $c z^2 + (d - a) z - b = 0$ has three distinct roots, forcing $c = 0$).
* **Section 5.2 (Theorem 5.2)**: `lft_uniqueness`, the explicit boundary transformations
  mapping $(z_1, z_2, z_3)$ to $(0, 1, \infty)$ when one of $z_1, z_2, z_3$ is $\infty$
  (`lftInftyFirst`, `lftInftySecond`, `lftInftyThird`) and when all three are finite
  (`lftFiniteToZeroOneInfty`), `exist_LFT_mapping_three_point`, and the combined sharp triple
  transitivity theorems `unique_exist_LFT_mapping_three_point` and
  `existsUnique_quotient_mapping_three_point`.

## Main declarations

* `Papers.arxiv_2606_20358.LinearFracTrans.fixes_three_is_id` — Lemma 5.1.
* `Papers.arxiv_2606_20358.LinearFracTrans.lft_uniqueness` — uniqueness of a Möbius
  transformation determined by three distinct points.
* `Papers.arxiv_2606_20358.LinearFracTrans.lftInftyFirst`, `lftInftySecond`,
  `lftInftyThird`, `lftFiniteToZeroOneInfty` — explicit normalizations to `(0, 1, ∞)`.
* `Papers.arxiv_2606_20358.LinearFracTrans.exist_LFT_mapping_three_point` — existence of a
  Möbius transformation carrying three distinct points to three distinct points.
* `Papers.arxiv_2606_20358.LinearFracTrans.unique_exist_LFT_mapping_three_point` and
  `existsUnique_quotient_mapping_three_point` — Theorem 5.2.

## Source correspondence

* Section 5.1 (`lemma:uniqueness`, `fixes_three_is_id`).
* Section 5.2 (`thm:unique_exist`, `lft_uniqueness`, equations `\eqref{eq:LFT2}`, `\eqref{eq:LFT3}`,
  `\eqref{eq:LFT4}`, and `exist_LFT_mapping_three_point`).
-/

@[expose] public section

namespace Papers.arxiv_2606_20358

open scoped EComplex

namespace LinearFracTrans

/-! ### Section 5.1: Fixing three points implies identity -/

private theorem fixes_two_finite_of_c_eq_zero {f : LinearFracTrans} (hc : f.c = 0)
    {w₁ w₂ : ℂ} (h12 : w₁ ≠ w₂)
    (h1 : f (w₁ : EComplex) = (w₁ : EComplex))
    (h2 : f (w₂ : EComplex) = (w₂ : EComplex)) :
    FunEq f LinearFracTrans.id := by
  have hd := d_ne_zero_of_c_eq_zero hc
  rw [apply_coe_of_c_eq_zero hc, EComplex.coe_inj] at h1 h2
  have heq1 : (f.a - f.d) * w₁ + f.b = 0 := by
    have hmul : ((f.a / f.d) * w₁ + (f.b / f.d)) * f.d = w₁ * f.d := congrArg (· * f.d) h1
    field_simp [hd] at hmul
    linear_combination hmul
  have heq2 : (f.a - f.d) * w₂ + f.b = 0 := by
    have hmul : ((f.a / f.d) * w₂ + (f.b / f.d)) * f.d = w₂ * f.d := congrArg (· * f.d) h2
    field_simp [hd] at hmul
    linear_combination hmul
  have had : f.a = f.d := by
    have hdiff : (f.a - f.d) * (w₁ - w₂) = 0 := by linear_combination heq1 - heq2
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd (sub_eq_zero.mp h0) h12
  have hb : f.b = 0 := by
    linear_combination heq1 - had * w₁
  intro z
  cases z with
  | none =>
    change f ∞ = LinearFracTrans.id ∞
    rw [apply_infty_of_c_eq_zero hc, id_apply]
  | some w =>
    rw [apply_coe_of_c_eq_zero hc, id_apply, had, hb, div_self hd, zero_div, one_mul, add_zero]

private theorem fixed_finite_quad_eq_zero {f : LinearFracTrans} {w : ℂ}
    (hw : f (w : EComplex) = (w : EComplex)) :
    f.c * w ^ 2 + (f.d - f.a) * w - f.b = 0 := by
  have hden : f.c * w + f.d ≠ 0 := by
    intro h0
    rw [(apply_coe_eq_infty_iff f w).mpr h0] at hw
    exact EComplex.infty_ne_coe w hw
  rw [apply_coe_of_ne_zero f hden, EComplex.coe_inj] at hw
  have hmul : ((f.a * w + f.b) / (f.c * w + f.d)) * (f.c * w + f.d) = w * (f.c * w + f.d) :=
    congrArg (· * (f.c * w + f.d)) hw
  rw [div_mul_cancel₀ _ hden] at hmul
  linear_combination -hmul

/-- **Lemma 5.1 (`fixes_three_is_id`)**: If $z_1, z_2, z_3$ are three distinct points in
$\mathbb{C}_\infty$ and $f$ is a linear fractional transformation satisfying $f(z_j) = z_j$ for
$j = 1, 2, 3$, then $f(z) = z$ for all $z \in \mathbb{C}_\infty$. -/
theorem fixes_three_is_id
    (f : LinearFracTrans)
    (z1 z2 z3 : EComplex)
    (hz : z1 ≠ z2 ∧ z2 ≠ z3 ∧ z3 ≠ z1)
    (hfix1 : f z1 = z1)
    (hfix2 : f z2 = z2)
    (hfix3 : f z3 = z3) :
    FunEq f LinearFracTrans.id := by
  rcases hz with ⟨h12, h23, h31⟩
  cases z1 with
  | none =>
    have hc : f.c = 0 := (apply_infty_eq_infty_iff f).mp hfix1
    cases z2 with
    | none => exact absurd rfl h12
    | some w2 =>
      cases z3 with
      | none => exact absurd rfl h31
      | some w3 =>
        have hw23 : w2 ≠ w3 := fun h ↦ h23 (congrArg Option.some h)
        exact fixes_two_finite_of_c_eq_zero hc hw23 hfix2 hfix3
  | some w1 =>
    cases z2 with
    | none =>
      have hc : f.c = 0 := (apply_infty_eq_infty_iff f).mp hfix2
      cases z3 with
      | none => exact absurd rfl h23
      | some w3 =>
        have hw31 : w3 ≠ w1 := fun h ↦ h31 (congrArg Option.some h)
        exact fixes_two_finite_of_c_eq_zero hc hw31 hfix3 hfix1
    | some w2 =>
      cases z3 with
      | none =>
        have hc : f.c = 0 := (apply_infty_eq_infty_iff f).mp hfix3
        have hw12 : w1 ≠ w2 := fun h ↦ h12 (congrArg Option.some h)
        exact fixes_two_finite_of_c_eq_zero hc hw12 hfix1 hfix2
      | some w3 =>
        have hw12 : w1 ≠ w2 := fun h ↦ h12 (congrArg Option.some h)
        have hw23 : w2 ≠ w3 := fun h ↦ h23 (congrArg Option.some h)
        have hw31 : w3 ≠ w1 := fun h ↦ h31 (congrArg Option.some h)
        have hq1 := fixed_finite_quad_eq_zero hfix1
        have hq2 := fixed_finite_quad_eq_zero hfix2
        have hq3 := fixed_finite_quad_eq_zero hfix3
        have hvand : f.c * ((w1 - w2) * (w2 - w3) * (w3 - w1)) = 0 := by
          linear_combination
            -(w2 - w3) * hq1 - (w3 - w1) * hq2 - (w1 - w2) * hq3
        have hc : f.c = 0 := by
          rcases mul_eq_zero.mp hvand with hc0 | hprod0
          · exact hc0
          · exfalso
            rcases mul_eq_zero.mp hprod0 with h123 | h31_0
            · rcases mul_eq_zero.mp h123 with h12_0 | h23_0
              · exact hw12 (sub_eq_zero.mp h12_0)
              · exact hw23 (sub_eq_zero.mp h23_0)
            · exact hw31 (sub_eq_zero.mp h31_0)
        exact fixes_two_finite_of_c_eq_zero hc hw12 hfix1 hfix2

/-! ### Section 5.2: Uniqueness and explicit existence -/

/-- Uniqueness of a linear fractional transformation determined by its values at three distinct
points of $\mathbb{C}_\infty$. -/
theorem lft_uniqueness
    (f g : LinearFracTrans)
    (z1 z2 z3 : EComplex)
    (hdist : z1 ≠ z2 ∧ z2 ≠ z3 ∧ z3 ≠ z1)
    (h1 : f z1 = g z1)
    (h2 : f z2 = g z2)
    (h3 : f z3 = g z3) :
    FunEq f g := by
  have hfix : FunEq (comp (inv g) f) LinearFracTrans.id := by
    refine fixes_three_is_id (comp (inv g) f) z1 z2 z3 hdist ?_ ?_ ?_
    · rw [comp_equivalent, h1]; exact apply_inv_apply g z1
    · rw [comp_equivalent, h2]; exact apply_inv_apply g z2
    · rw [comp_equivalent, h3]; exact apply_inv_apply g z3
  intro z
  have hz := hfix z
  rw [comp_equivalent, id_apply] at hz
  calc f z = g ((inv g) (f z)) := (apply_apply_inv g (f z)).symm
    _ = g z := congrArg g hz

/-- Explicit transformation $f(z) = \frac{z_2 - z_3}{z - z_3}$ sending $(\infty, z_2, z_3)$ to
$(0, 1, \infty)$ when $z_2 \neq z_3$ (equation `(2)` in Section 5.2). -/
def lftInftyFirst (z2 z3 : ℂ) (h23 : z2 ≠ z3) : LinearFracTrans where
  a := 0
  b := z2 - z3
  c := 1
  d := -z3
  determinant_ne_zero := by
    have : (0 : ℂ) * -z3 - (z2 - z3) * 1 = -(z2 - z3) := by ring
    rw [this]
    exact neg_ne_zero.mpr (sub_ne_zero.mpr h23)

@[simp]
theorem lftInftyFirst_apply_infty (z2 z3 : ℂ) (h23 : z2 ≠ z3) :
    lftInftyFirst z2 z3 h23 ∞ = ((0 : ℂ) : EComplex) := by
  rw [apply_infty_of_c_ne_zero (by simp [lftInftyFirst])]
  simp [lftInftyFirst]

@[simp]
theorem lftInftyFirst_apply_second (z2 z3 : ℂ) (h23 : z2 ≠ z3) :
    lftInftyFirst z2 z3 h23 (z2 : EComplex) = ((1 : ℂ) : EComplex) := by
  have hden : (lftInftyFirst z2 z3 h23).c * z2 + (lftInftyFirst z2 z3 h23).d ≠ 0 := by
    simp only [lftInftyFirst, one_mul, ← sub_eq_add_neg, ne_eq, sub_eq_zero]
    exact h23
  rw [apply_coe_of_ne_zero _ hden]
  congr 1
  simp only [lftInftyFirst, zero_mul, zero_add, one_mul, ← sub_eq_add_neg]
  exact div_self (sub_ne_zero.mpr h23)

@[simp]
theorem lftInftyFirst_apply_third (z2 z3 : ℂ) (h23 : z2 ≠ z3) :
    lftInftyFirst z2 z3 h23 (z3 : EComplex) = ∞ := by
  rw [apply_coe_eq_infty_iff]
  simp [lftInftyFirst]

/-- Explicit transformation $f(z) = \frac{z - z_1}{z - z_3}$ sending $(z_1, \infty, z_3)$ to
$(0, 1, \infty)$ when $z_1 \neq z_3$ (equation `(3)` in Section 5.2). -/
def lftInftySecond (z1 z3 : ℂ) (h13 : z1 ≠ z3) : LinearFracTrans where
  a := 1
  b := -z1
  c := 1
  d := -z3
  determinant_ne_zero := by
    have : (1 : ℂ) * -z3 - -z1 * 1 = z1 - z3 := by ring
    rw [this]
    exact sub_ne_zero.mpr h13

@[simp]
theorem lftInftySecond_apply_first (z1 z3 : ℂ) (h13 : z1 ≠ z3) :
    lftInftySecond z1 z3 h13 (z1 : EComplex) = ((0 : ℂ) : EComplex) := by
  have hden : (lftInftySecond z1 z3 h13).c * z1 + (lftInftySecond z1 z3 h13).d ≠ 0 := by
    simp only [lftInftySecond, one_mul, ← sub_eq_add_neg, ne_eq, sub_eq_zero]
    exact h13
  rw [apply_coe_of_ne_zero _ hden]
  simp [lftInftySecond]

@[simp]
theorem lftInftySecond_apply_infty (z1 z3 : ℂ) (h13 : z1 ≠ z3) :
    lftInftySecond z1 z3 h13 ∞ = ((1 : ℂ) : EComplex) := by
  rw [apply_infty_of_c_ne_zero (by simp [lftInftySecond])]
  simp [lftInftySecond]

@[simp]
theorem lftInftySecond_apply_third (z1 z3 : ℂ) (h13 : z1 ≠ z3) :
    lftInftySecond z1 z3 h13 (z3 : EComplex) = ∞ := by
  rw [apply_coe_eq_infty_iff]
  simp [lftInftySecond]

/-- Explicit transformation $f(z) = \frac{z - z_1}{z_2 - z_1}$ sending $(z_1, z_2, \infty)$ to
$(0, 1, \infty)$ when $z_1 \neq z_2$ (equation `(4)` in Section 5.2). -/
def lftInftyThird (z1 z2 : ℂ) (h12 : z1 ≠ z2) : LinearFracTrans where
  a := 1
  b := -z1
  c := 0
  d := z2 - z1
  determinant_ne_zero := by
    have : (1 : ℂ) * (z2 - z1) - -z1 * 0 = z2 - z1 := by ring
    rw [this]
    exact sub_ne_zero.mpr h12.symm

@[simp]
theorem lftInftyThird_apply_first (z1 z2 : ℂ) (h12 : z1 ≠ z2) :
    lftInftyThird z1 z2 h12 (z1 : EComplex) = ((0 : ℂ) : EComplex) := by
  rw [apply_coe_of_c_eq_zero rfl]
  congr 1
  simp only [lftInftyThird, one_div]
  rw [inv_mul_eq_div, ← add_div, add_neg_cancel, zero_div]

@[simp]
theorem lftInftyThird_apply_second (z1 z2 : ℂ) (h12 : z1 ≠ z2) :
    lftInftyThird z1 z2 h12 (z2 : EComplex) = ((1 : ℂ) : EComplex) := by
  rw [apply_coe_of_c_eq_zero rfl]
  congr 1
  simp only [lftInftyThird, one_div]
  rw [inv_mul_eq_div, ← add_div, div_eq_one_iff_eq (sub_ne_zero.mpr h12.symm)]
  ring

@[simp]
theorem lftInftyThird_apply_infty (z1 z2 : ℂ) (h12 : z1 ≠ z2) :
    lftInftyThird z1 z2 h12 ∞ = ∞ :=
  apply_infty_of_c_eq_zero rfl

/-- Evaluation of `lftInftyThird` at any finite complex number $z \in \mathbb{C}$. -/
theorem lftInftyThird_apply_coe (z1 z2 : ℂ) (h12 : z1 ≠ z2) (z : ℂ) :
    lftInftyThird z1 z2 h12 (z : EComplex) = (((z - z1) / (z2 - z1) : ℂ) : EComplex) := by
  rw [apply_coe_of_c_eq_zero rfl]
  congr 1
  simp only [lftInftyThird]
  ring

/-- Explicit transformation $f(z) = \frac{(z - z_1)(z_2 - z_3)}{(z - z_3)(z_2 - z_1)}$ sending
three distinct finite points $(z_1, z_2, z_3)$ to $(0, 1, \infty)$. -/
def lftFiniteToZeroOneInfty (z1 z2 z3 : ℂ)
    (h12 : z1 ≠ z2) (h23 : z2 ≠ z3) (h31 : z3 ≠ z1) : LinearFracTrans where
  a := z2 - z3
  b := -z1 * (z2 - z3)
  c := z2 - z1
  d := -z3 * (z2 - z1)
  determinant_ne_zero := by
    have hdet : (z2 - z3) * (-z3 * (z2 - z1)) - -z1 * (z2 - z3) * (z2 - z1) =
        (z2 - z3) * (z2 - z1) * (z1 - z3) := by ring
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h23) (sub_ne_zero.mpr h12.symm))
      (sub_ne_zero.mpr h31.symm)

@[simp]
theorem lftFiniteToZeroOneInfty_apply_first (z1 z2 z3 : ℂ)
    (h12 : z1 ≠ z2) (h23 : z2 ≠ z3) (h31 : z3 ≠ z1) :
    lftFiniteToZeroOneInfty z1 z2 z3 h12 h23 h31 (z1 : EComplex) = ((0 : ℂ) : EComplex) := by
  have hden : (lftFiniteToZeroOneInfty z1 z2 z3 h12 h23 h31).c * z1 +
      (lftFiniteToZeroOneInfty z1 z2 z3 h12 h23 h31).d ≠ 0 := by
    simp only [lftFiniteToZeroOneInfty]
    have hfac : (z2 - z1) * z1 + -z3 * (z2 - z1) = (z2 - z1) * (z1 - z3) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h31.symm)
  rw [apply_coe_of_ne_zero _ hden]
  congr 1
  simp only [lftFiniteToZeroOneInfty]
  have hnum : (z2 - z3) * z1 + -z1 * (z2 - z3) = 0 := by ring
  rw [hnum, zero_div]

@[simp]
theorem lftFiniteToZeroOneInfty_apply_second (z1 z2 z3 : ℂ)
    (h12 : z1 ≠ z2) (h23 : z2 ≠ z3) (h31 : z3 ≠ z1) :
    lftFiniteToZeroOneInfty z1 z2 z3 h12 h23 h31 (z2 : EComplex) = ((1 : ℂ) : EComplex) := by
  have hden : (lftFiniteToZeroOneInfty z1 z2 z3 h12 h23 h31).c * z2 +
      (lftFiniteToZeroOneInfty z1 z2 z3 h12 h23 h31).d ≠ 0 := by
    simp only [lftFiniteToZeroOneInfty]
    have hfac : (z2 - z1) * z2 + -z3 * (z2 - z1) = (z2 - z1) * (z2 - z3) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h23)
  rw [apply_coe_of_ne_zero _ hden]
  congr 1
  simp only [lftFiniteToZeroOneInfty]
  rw [div_eq_one_iff_eq (by simpa [lftFiniteToZeroOneInfty] using hden)]
  ring

@[simp]
theorem lftFiniteToZeroOneInfty_apply_third (z1 z2 z3 : ℂ)
    (h12 : z1 ≠ z2) (h23 : z2 ≠ z3) (h31 : z3 ≠ z1) :
    lftFiniteToZeroOneInfty z1 z2 z3 h12 h23 h31 (z3 : EComplex) = ∞ := by
  rw [apply_coe_eq_infty_iff]
  simp only [lftFiniteToZeroOneInfty]
  ring

/-- Existence of a linear fractional transformation mapping any three distinct points
$(z_1, z_2, z_3)$ in $\mathbb{C}_\infty$ to $(0, 1, \infty)$. -/
theorem exist_LFT_to_zero_one_infty
    (z1 z2 z3 : EComplex)
    (hz : z1 ≠ z2 ∧ z2 ≠ z3 ∧ z3 ≠ z1) :
    ∃ f : LinearFracTrans,
      f z1 = ((0 : ℂ) : EComplex) ∧ f z2 = ((1 : ℂ) : EComplex) ∧ f z3 = ∞ := by
  rcases hz with ⟨h12, h23, h31⟩
  cases z1 with
  | none =>
    cases z2 with
    | none => exact absurd rfl h12
    | some w2 =>
      cases z3 with
      | none => exact absurd rfl h31
      | some w3 =>
        have hw23 : w2 ≠ w3 := fun h ↦ h23 (congrArg Option.some h)
        exact ⟨lftInftyFirst w2 w3 hw23, lftInftyFirst_apply_infty w2 w3 hw23,
          lftInftyFirst_apply_second w2 w3 hw23, lftInftyFirst_apply_third w2 w3 hw23⟩
  | some w1 =>
    cases z2 with
    | none =>
      cases z3 with
      | none => exact absurd rfl h23
      | some w3 =>
        have hw13 : w1 ≠ w3 := fun h ↦ h31 (congrArg Option.some h.symm)
        exact ⟨lftInftySecond w1 w3 hw13, lftInftySecond_apply_first w1 w3 hw13,
          lftInftySecond_apply_infty w1 w3 hw13, lftInftySecond_apply_third w1 w3 hw13⟩
    | some w2 =>
      cases z3 with
      | none =>
        have hw12 : w1 ≠ w2 := fun h ↦ h12 (congrArg Option.some h)
        exact ⟨lftInftyThird w1 w2 hw12, lftInftyThird_apply_first w1 w2 hw12,
          lftInftyThird_apply_second w1 w2 hw12, lftInftyThird_apply_infty w1 w2 hw12⟩
      | some w3 =>
        have hw12 : w1 ≠ w2 := fun h ↦ h12 (congrArg Option.some h)
        have hw23 : w2 ≠ w3 := fun h ↦ h23 (congrArg Option.some h)
        have hw31 : w3 ≠ w1 := fun h ↦ h31 (congrArg Option.some h)
        exact ⟨lftFiniteToZeroOneInfty w1 w2 w3 hw12 hw23 hw31,
          lftFiniteToZeroOneInfty_apply_first w1 w2 w3 hw12 hw23 hw31,
          lftFiniteToZeroOneInfty_apply_second w1 w2 w3 hw12 hw23 hw31,
          lftFiniteToZeroOneInfty_apply_third w1 w2 w3 hw12 hw23 hw31⟩

/-- Existence of a linear fractional transformation mapping any three distinct points
$(z_1, z_2, z_3)$ to any three distinct points $(w_1, w_2, w_3)$ in $\mathbb{C}_\infty$. -/
theorem exist_LFT_mapping_three_point
    (z1 z2 z3 w1 w2 w3 : EComplex)
    (hz : z1 ≠ z2 ∧ z2 ≠ z3 ∧ z3 ≠ z1)
    (hw : w1 ≠ w2 ∧ w2 ≠ w3 ∧ w3 ≠ w1) :
    ∃ f : LinearFracTrans, f z1 = w1 ∧ f z2 = w2 ∧ f z3 = w3 := by
  obtain ⟨fz, hz1, hz2, hz3⟩ := exist_LFT_to_zero_one_infty z1 z2 z3 hz
  obtain ⟨fw, hw1, hw2, hw3⟩ := exist_LFT_to_zero_one_infty w1 w2 w3 hw
  refine ⟨comp (inv fw) fz, ?_, ?_, ?_⟩
  · rw [comp_equivalent, hz1, ← hw1]; exact apply_inv_apply fw w1
  · rw [comp_equivalent, hz2, ← hw2]; exact apply_inv_apply fw w2
  · rw [comp_equivalent, hz3, ← hw3]; exact apply_inv_apply fw w3

/-- **Theorem 5.2 (`thm:unique_exist`)**: Given any three distinct points $(z_1, z_2, z_3)$ and any
three distinct points $(w_1, w_2, w_3)$ in $\mathbb{C}_\infty$, there exists a linear fractional
transformation mapping $z_j \mapsto w_j$ ($j = 1, 2, 3$), unique up to functional equality
(equivalently, up to scalar proportionality). -/
theorem unique_exist_LFT_mapping_three_point
    (z1 z2 z3 w1 w2 w3 : EComplex)
    (hz : z1 ≠ z2 ∧ z2 ≠ z3 ∧ z3 ≠ z1)
    (hw : w1 ≠ w2 ∧ w2 ≠ w3 ∧ w3 ≠ w1) :
    ∃ f : LinearFracTrans,
      (f z1 = w1 ∧ f z2 = w2 ∧ f z3 = w3) ∧
      ∀ g : LinearFracTrans, g z1 = w1 ∧ g z2 = w2 ∧ g z3 = w3 → FunEq g f := by
  obtain ⟨f, hf1, hf2, hf3⟩ := exist_LFT_mapping_three_point z1 z2 z3 w1 w2 w3 hz hw
  refine ⟨f, ⟨hf1, hf2, hf3⟩, fun g ⟨hg1, hg2, hg3⟩ ↦ ?_⟩
  exact lft_uniqueness g f z1 z2 z3 hz
    (hg1.trans hf1.symm) (hg2.trans hf2.symm) (hg3.trans hf3.symm)

/-- Projective version of Theorem 5.2: there exists a unique element of `Quotient lftsetoid`
sending $(z_1, z_2, z_3)$ to $(w_1, w_2, w_3)$. -/
theorem existsUnique_quotient_mapping_three_point
    (z1 z2 z3 w1 w2 w3 : EComplex)
    (hz : z1 ≠ z2 ∧ z2 ≠ z3 ∧ z3 ≠ z1)
    (hw : w1 ≠ w2 ∧ w2 ≠ w3 ∧ w3 ≠ w1) :
    ∃! q : Quotient lftsetoid, q • z1 = w1 ∧ q • z2 = w2 ∧ q • z3 = w3 := by
  obtain ⟨f, ⟨hf1, hf2, hf3⟩, huniq⟩ := unique_exist_LFT_mapping_three_point z1 z2 z3 w1 w2 w3 hz hw
  refine ⟨Quotient.mk lftsetoid f, ⟨hf1, hf2, hf3⟩, fun q hq ↦ ?_⟩
  induction q using Quotient.inductionOn with | h g =>
  exact Quotient.sound ((funEq_iff_proportional g f).mp (huniq g hq))

end LinearFracTrans

end Papers.arxiv_2606_20358
