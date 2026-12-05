module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Vieta jumping and small norms in quadratic number fields", arXiv:2601.15229
(v1, 2026-01-21, vieta-buq.tex), https://arxiv.org/abs/2601.15229. Original paper copyright (c)
2026 Franz Lemmermeyer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.Pell
public import Papers.arxiv_2601_15229.PellConic

import Mathlib.Tactic

/-!
# Vieta Jumping and Shears on Pell Conics

Formalization under standard Lean axioms of the middle part of Section 3 of Franz Lemmermeyer,
*Vieta jumping and small norms in quadratic number fields* (`arXiv:2601.15229v1`,
`vieta-buq.tex`, lines 607–674).

## Main declarations

- `Papers.arxiv_2601_15229.pellTwoConic`, `Papers.arxiv_2601_15229.pellTwoConicPosEquivPellTwo`,
  `Papers.arxiv_2601_15229.pellTwoFlat`, `Papers.arxiv_2601_15229.pellTwoSharp`,
  `Papers.arxiv_2601_15229.fig_AbbPell_left_chain`,
  `Papers.arxiv_2601_15229.pellTwoConic_neg_one_chain`,
  `Papers.arxiv_2601_15229.fig_AbbPell_right_curve`,
  `Papers.arxiv_2601_15229.fig_AbbPell_right_chain`: Pell conics $x^2 - 2xy - y^2 = \pm 1$ and
  Fig. `\label{AbbPell}` chains.
- `Papers.arxiv_2601_15229.pellTwoParamX`, `Papers.arxiv_2601_15229.pellTwoParamY`,
  `Papers.arxiv_2601_15229.pellTwoParam_text_sign_counterexample`,
  `Papers.arxiv_2601_15229.not_exists_pellTwoParam_one_neg_two`,
  `Papers.arxiv_2601_15229.pellTwoConicRat_iff_existsUnique_param`: rational parameterization of
  $x^2 - 2xy - y^2 = 1$ and sign counterexample.
- `Papers.arxiv_2601_15229.pellTwoFund`, `Papers.arxiv_2601_15229.pellTwoFund_isFundamental`,
  `Papers.arxiv_2601_15229.InPellTwoOrbit`,
  `Papers.arxiv_2601_15229.pellTwoConic_pos_orbit_iff`,
  `Papers.arxiv_2601_15229.pellTwoConic_neg_orbit_iff`: Vieta orbits for
  $x^2 - 2xy - y^2 = \pm 1$.
- `Papers.arxiv_2601_15229.shearThreeEquivPellThree`,
  `Papers.arxiv_2601_15229.shearThree_orbit_iff`,
  `Papers.arxiv_2601_15229.shearSevenEquivPellSeven`, `Papers.arxiv_2601_15229.pellSevenFund`,
  `Papers.arxiv_2601_15229.pellSevenFund_isFundamental`,
  `Papers.arxiv_2601_15229.shearSeven_orbit_iff`: shear Vieta orbits for $d = 3, 7$.
- `Papers.arxiv_2601_15229.pell_y_dvd_of_isFundamental`,
  `Papers.arxiv_2601_15229.pellShearConic`, `Papers.arxiv_2601_15229.pellShearConic_iff_rat`,
  `Papers.arxiv_2601_15229.pellShearConic_iff_expanded`,
  `Papers.arxiv_2601_15229.pellShearEquiv`, `Papers.arxiv_2601_15229.pellShearEquiv_symm_fund`,
  `Papers.arxiv_2601_15229.pellShearEquiv_symm_one`, `Papers.arxiv_2601_15229.pellShearFlat`,
  `Papers.arxiv_2601_15229.pellShearSharp`, `Papers.arxiv_2601_15229.pellShearFlat_preserves`,
  `Papers.arxiv_2601_15229.pellShearSharp_preserves`,
  `Papers.arxiv_2601_15229.InPellShearOrbit`, `Papers.arxiv_2601_15229.pellShear_orbit_iff`:
  general Pell shear Vieta-jumping theorem.

## Source correspondence

- Pell conics $x^2 - 2xy - y^2 = \pm 1$ and Vieta orbits (lines 607–609): `pellTwoConic`,
  `pellTwoConicPosEquivPellTwo`, `pellTwoFlat`, `pellTwoSharp`, `pellTwoFund`,
  `pellTwoFund_isFundamental`, `InPellTwoOrbit`, `pellTwoConic_pos_orbit_iff`,
  `pellTwoConic_neg_orbit_iff`.
- Rational parameterization of $x^2 - 2xy - y^2 = 1$ (lines 611–613): `pellTwoParamX`,
  `pellTwoParamY`, `pellTwoParam_denom_ne_zero`, `pellTwoParam_text_sign_counterexample`,
  `pellTwoConicRat_param`, `not_exists_pellTwoParam_one_neg_two`, `pellTwoParam_injective`,
  `pellTwoConicRat_iff_existsUnique_param`.
- Shear examples for $d = 3, 7$ (lines 615–618): `shearThreeEquivPellThree`, `shearThreeFlat`,
  `shearThreeSharp`, `InShearThreeOrbit`, `shearThree_orbit_iff`, `shearSevenEquivPellSeven`,
  `pellSevenFund`, `pellSevenFund_isFundamental`, `shearSevenFlat`, `shearSevenSharp`,
  `InShearSevenOrbit`, `shearSeven_orbit_iff`.
- General Pell shear Vieta-jumping theorem (lines 619–622): `pell_y_dvd_of_isFundamental`,
  `pellShearConic`, `pellShearConic_iff_rat`, `pellShearConic_iff_expanded`, `pellShearEquiv`,
  `pellShearEquiv_symm_fund`, `pellShearEquiv_symm_one`, `pellShearFlat`, `pellShearSharp`,
  `pellShearFlat_preserves`, `pellShearSharp_preserves`, `InPellShearOrbit`,
  `pellShear_orbit_iff`.
- Figure `\label{AbbPell}` (lines 625–674): `fig_AbbPell_left_chain`,
  `pellTwoConic_neg_one_chain`, `fig_AbbPell_right_curve`, `fig_AbbPell_right_chain`.

## Formalization Notes

- Rational parameterization sign (`vieta-buq.tex`, lines 612–613, `arXiv:2601.15229v1`): prints
  $y = (2t^2 - 2t) / (t^2 + 2t - 1)$ for $y = (-2t^2 + 2t) / (t^2 + 2t - 1)$
  (`pellTwoParam_text_sign_counterexample`, `pellTwoConicRat_iff_existsUnique_param`).
- Figure `\label{AbbPell}` right-hand equation sign (`vieta-buq.tex`, lines 661–673,
  `arXiv:2601.15229v1`): caption states $x^2 - 2xy - y^2 = -1$ whereas the plot and marked points
  lie on $x^2 + 2xy - y^2 = -1$ (`fig_AbbPell_right_curve`, `fig_AbbPell_right_chain`,
  `pellTwoConic_neg_one_chain`).
-/

@[expose] public section

namespace Papers.arxiv_2601_15229

/-! ### Vieta jumping on Pell conics, rational parameterization, and shear examples -/

/-- Integral point predicate for the Pell conic $x^2 - 2 x y - y^2 = s$. -/
def pellTwoConic (s x y : ℤ) : Prop := x ^ 2 - 2 * x * y - y ^ 2 = s

instance instDecidablePellTwoConic (s x y : ℤ) : Decidable (pellTwoConic s x y) :=
  inferInstanceAs (Decidable (_ = _))

theorem pellTwoConic_def (s x y : ℤ) : pellTwoConic s x y = (x ^ 2 - 2 * x * y - y ^ 2 = s) := rfl

@[simp, grind =]
theorem pellTwoConic_iff {s x y : ℤ} : pellTwoConic s x y ↔ x ^ 2 - 2 * x * y - y ^ 2 = s := Iff.rfl

/-- Shear identity $x^2 - 2xy - y^2 = (x - y)^2 - 2 y^2$. -/
theorem pellTwoConic_iff_pell_two (s x y : ℤ) :
    pellTwoConic s x y ↔ (x - y) ^ 2 - 2 * y ^ 2 = s := by
  rw [pellTwoConic_iff]; constructor <;> intro h <;> linarith

/-- Equivalence between integer points on $x^2 - 2xy - y^2 = 1$ and `Pell.Solution₁ 2`. -/
def pellTwoConicPosEquivPellTwo : {z : ℤ × ℤ // pellTwoConic 1 z.1 z.2} ≃ Pell.Solution₁ 2 where
  toFun z := Pell.Solution₁.mk (z.1.1 - z.1.2) z.1.2 ((pellTwoConic_iff_pell_two 1 _ _).mp z.2)
  invFun p := ⟨(p.x + p.y, p.y), (pellTwoConic_iff_pell_two 1 _ _).mpr (by
    simpa [add_sub_cancel_right] using p.prop)⟩
  left_inv z := Subtype.ext (Prod.ext (by simp) rfl)
  right_inv p := Pell.Solution₁.ext (by simp) rfl

@[simp, grind =]
theorem pellTwoConicPosEquivPellTwo_apply_x (z : {z : ℤ × ℤ // pellTwoConic 1 z.1 z.2}) :
    (pellTwoConicPosEquivPellTwo z).x = z.1.1 - z.1.2 := rfl

@[simp, grind =]
theorem pellTwoConicPosEquivPellTwo_apply_y (z : {z : ℤ × ℤ // pellTwoConic 1 z.1 z.2}) :
    (pellTwoConicPosEquivPellTwo z).y = z.1.2 := rfl

@[simp, grind =]
theorem pellTwoConicPosEquivPellTwo_symm_apply (p : Pell.Solution₁ 2) :
    (pellTwoConicPosEquivPellTwo.symm p).1 = (p.x + p.y, p.y) := rfl

/-- Horizontal Vieta jumping involution $(x, y) \mapsto (2y - x, y)$ on $x^2 - 2xy - y^2 = s$. -/
def pellTwoFlat (z : ℤ × ℤ) : ℤ × ℤ := (2 * z.2 - z.1, z.2)

/-- Vertical Vieta jumping involution $(x, y) \mapsto (x, -2x - y)$ on $x^2 - 2xy - y^2 = s$. -/
def pellTwoSharp (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -2 * z.1 - z.2)

theorem pellTwoFlat_def (z : ℤ × ℤ) : pellTwoFlat z = (2 * z.2 - z.1, z.2) := rfl
theorem pellTwoSharp_def (z : ℤ × ℤ) : pellTwoSharp z = (z.1, -2 * z.1 - z.2) := rfl
@[simp, grind =] theorem pellTwoFlat_apply (z : ℤ × ℤ) :
    pellTwoFlat z = (2 * z.2 - z.1, z.2) := rfl
@[simp, grind =] theorem pellTwoSharp_apply (z : ℤ × ℤ) :
    pellTwoSharp z = (z.1, -2 * z.1 - z.2) := rfl

theorem pellTwoConic_pellTwoFlat_iff {s : ℤ} {z : ℤ × ℤ} :
    pellTwoConic s (pellTwoFlat z).1 (pellTwoFlat z).2 ↔ pellTwoConic s z.1 z.2 := by
  simp only [pellTwoFlat_apply, pellTwoConic_iff]; constructor <;> intro h <;> linarith

theorem pellTwoConic_pellTwoSharp_iff {s : ℤ} {z : ℤ × ℤ} :
    pellTwoConic s (pellTwoSharp z).1 (pellTwoSharp z).2 ↔ pellTwoConic s z.1 z.2 := by
  simp only [pellTwoSharp_apply, pellTwoConic_iff]; constructor <;> intro h <;> linarith

/-- Verification of Fig. `\label{AbbPell}` left chain on $x^2 - 2xy - y^2 = 1$. -/
theorem fig_AbbPell_left_chain :
    pellTwoConic 1 5 2 ∧ pellTwoFlat (5, 2) = (-1, 2) ∧
      pellTwoSharp (-1, 2) = (-1, 0) ∧ pellTwoFlat (-1, 0) = (1, 0) ∧
      pellTwoSharp (1, 0) = (1, -2) ∧ pellTwoFlat (1, -2) = (-5, -2) ∧
      pellTwoConic 1 (-5) (-2) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> ext <;> simp

/-- Verification of the true Vieta chain on $x^2 - 2xy - y^2 = -1$. -/
theorem pellTwoConic_neg_one_chain :
    pellTwoConic (-1) 12 5 ∧ pellTwoFlat (12, 5) = (-2, 5) ∧
      pellTwoSharp (-2, 5) = (-2, -1) ∧ pellTwoFlat (-2, -1) = (0, -1) ∧
      pellTwoSharp (0, -1) = (0, 1) ∧ pellTwoFlat (0, 1) = (2, 1) ∧
      pellTwoSharp (2, 1) = (2, -5) ∧ pellTwoFlat (2, -5) = (-12, -5) ∧
      pellTwoConic (-1) (-12) (-5) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> ext <;> simp

/-- For every rational $t \in \mathbb{Q}$, the denominator $t^2 + 2t - 1$ is nonzero. -/
theorem pellTwoParam_denom_ne_zero (t : ℚ) : t ^ 2 + 2 * t - 1 ≠ 0 := by
  intro hzero
  set u : ℤ := t.num
  set v : ℤ := (t.den : ℤ)
  have hv_pos : 0 < v := Int.natCast_pos.mpr t.den_pos
  have hv_ne : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hv_pos)
  have ht : t = (u : ℚ) / (v : ℚ) := (Rat.num_div_den t).symm
  have hq : (u : ℚ) ^ 2 + 2 * (u : ℚ) * (v : ℚ) - (v : ℚ) ^ 2 = 0 := by
    have hmul : (v : ℚ) ^ 2 * (t ^ 2 + 2 * t - 1) = 0 := by rw [hzero, mul_zero]
    rw [ht] at hmul; field_simp at hmul; linarith
  have hz : u ^ 2 + 2 * u * v - v ^ 2 = 0 := by exact_mod_cast hq
  have hsq : (u + v) ^ 2 = 2 * v ^ 2 := by linarith
  have hcop : IsCoprime v u := Int.isCoprime_iff_nat_coprime.mpr t.reduced.symm
  have hcop2 : IsCoprime v (u ^ 2) := hcop.pow_right
  have hv_one : v = 1 := Int.eq_one_of_dvd_one hv_pos.le
    (hcop2.isUnit_of_dvd' (dvd_refl v) ⟨-2 * u + v, by linarith⟩).dvd
  rw [hv_one] at hsq
  have hb : -1 ≤ u + 1 ∧ u + 1 ≤ 1 := ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
  rcases (by omega : u = -2 ∨ u = -1 ∨ u = 0) with hu | hu | hu <;>
    rw [hu] at hsq <;> norm_num at hsq

/-- Verification that Fig. `\label{AbbPell}` right's plotted curve lies on
$x^2 + 2xy - y^2 = -1$ for all $t \in \mathbb{Q}$. -/
theorem fig_AbbPell_right_curve (t : ℚ) :
    let x := (-2 * t ^ 2 + 2 * t) / (t ^ 2 + 2 * t - 1)
    let y := (t ^ 2 + 1) / (t ^ 2 + 2 * t - 1)
    x ^ 2 + 2 * x * y - y ^ 2 = -1 := by
  dsimp only
  obtain ⟨d, hd_eq⟩ : ∃ d, d = t ^ 2 + 2 * t - 1 := ⟨_, rfl⟩
  have hd : d ≠ 0 := hd_eq ▸ pellTwoParam_denom_ne_zero t
  rw [← hd_eq]; field_simp; rw [hd_eq]; ring

/-- Verification that Fig. `\label{AbbPell}` right's marked points lie on $x^2 + 2xy - y^2 = -1$,
while the caption's $x^2 - 2xy - y^2 = -1$ fails at the four non-axis marked points. -/
theorem fig_AbbPell_right_chain :
    let onCurve (z : ℤ × ℤ) : Prop := z.1 ^ 2 + 2 * z.1 * z.2 - z.2 ^ 2 = -1
    onCurve (2, 5) ∧ onCurve (2, -1) ∧ onCurve (0, -1) ∧ onCurve (0, 1) ∧
      onCurve (-2, 1) ∧ onCurve (-2, -5) ∧
      ¬ pellTwoConic (-1) 2 5 ∧ ¬ pellTwoConic (-1) 2 (-1) ∧
      ¬ pellTwoConic (-1) (-2) 1 ∧ ¬ pellTwoConic (-1) (-2) (-5) := by
  decide

/-- Repaired $x$-coordinate $(t^2 + 1) / (t^2 + 2t - 1)$ for $x^2 - 2xy - y^2 = 1$. -/
def pellTwoParamX (t : ℚ) : ℚ := (t ^ 2 + 1) / (t ^ 2 + 2 * t - 1)

/-- Repaired $y$-coordinate $(-2t^2 + 2t) / (t^2 + 2t - 1)$ for $x^2 - 2xy - y^2 = 1$. -/
def pellTwoParamY (t : ℚ) : ℚ := (-2 * t ^ 2 + 2 * t) / (t ^ 2 + 2 * t - 1)

theorem pellTwoParamX_def (t : ℚ) : pellTwoParamX t = (t ^ 2 + 1) / (t ^ 2 + 2 * t - 1) := rfl
theorem pellTwoParamY_def (t : ℚ) :
    pellTwoParamY t = (-2 * t ^ 2 + 2 * t) / (t ^ 2 + 2 * t - 1) := rfl

/-- Counterexample showing the sign written in lines 612–613 fails at $t = 2$. -/
theorem pellTwoParam_text_sign_counterexample :
    let x := ((2 : ℚ) ^ 2 + 1) / ((2 : ℚ) ^ 2 + 2 * 2 - 1)
    let y := (2 * (2 : ℚ) ^ 2 - 2 * 2) / ((2 : ℚ) ^ 2 + 2 * 2 - 1)
    x ^ 2 - 2 * x * y - y ^ 2 ≠ 1 := by norm_num

/-- Every $t \in \mathbb{Q}$ gives a rational point `(pellTwoParamX t, pellTwoParamY t)` on
$x^2 - 2xy - y^2 = 1$. -/
theorem pellTwoConicRat_param (t : ℚ) :
    pellTwoParamX t ^ 2 - 2 * pellTwoParamX t * pellTwoParamY t - pellTwoParamY t ^ 2 = 1 := by
  obtain ⟨d, hd_eq⟩ : ∃ d, d = t ^ 2 + 2 * t - 1 := ⟨_, rfl⟩
  have hd : d ≠ 0 := hd_eq ▸ pellTwoParam_denom_ne_zero t
  rw [pellTwoParamX_def, pellTwoParamY_def, ← hd_eq]; field_simp; rw [hd_eq]; ring

/-- The omitted point $(1, -2)$ is not in the image of `(pellTwoParamX, pellTwoParamY)`. -/
theorem not_exists_pellTwoParam_one_neg_two :
    ¬ ∃ t : ℚ, (1 : ℚ) = pellTwoParamX t ∧ (-2 : ℚ) = pellTwoParamY t := by
  rintro ⟨t, hx, hy⟩
  have hd := pellTwoParam_denom_ne_zero t
  rw [pellTwoParamX_def, eq_div_iff hd] at hx
  have ht1 : t = 1 := by linarith
  rw [ht1, pellTwoParamY_def] at hy; norm_num at hy

/-- Injectivity of `(pellTwoParamX, pellTwoParamY)`. -/
theorem pellTwoParam_injective {t₁ t₂ : ℚ}
    (hx : pellTwoParamX t₁ = pellTwoParamX t₂) (hy : pellTwoParamY t₁ = pellTwoParamY t₂) :
    t₁ = t₂ := by
  have ht : ∀ t : ℚ, t = (pellTwoParamX t + pellTwoParamY t + 1) /
      (3 * pellTwoParamX t + pellTwoParamY t - 1) := by
    intro t
    obtain ⟨d, hd_eq⟩ : ∃ d, d = t ^ 2 + 2 * t - 1 := ⟨_, rfl⟩
    have hd : d ≠ 0 := hd_eq ▸ pellTwoParam_denom_ne_zero t
    have hnum : pellTwoParamX t + pellTwoParamY t + 1 = 4 * t / d := by
      rw [pellTwoParamX_def, pellTwoParamY_def, ← hd_eq]; field_simp; rw [hd_eq]; ring
    have hden : 3 * pellTwoParamX t + pellTwoParamY t - 1 = 4 / d := by
      rw [pellTwoParamX_def, pellTwoParamY_def, ← hd_eq]; field_simp; rw [hd_eq]; ring
    rw [hnum, hden]; field_simp
  rw [ht t₁, ht t₂, hx, hy]

/-- Bijective rational parameterization of all rational points $(x, y) \neq (1, -2)$ on
$x^2 - 2xy - y^2 = 1$. -/
theorem pellTwoConicRat_iff_existsUnique_param {x y : ℚ} :
    x ^ 2 - 2 * x * y - y ^ 2 = 1 ∧ (x, y) ≠ (1, -2) ↔
      ∃! t : ℚ, x = pellTwoParamX t ∧ y = pellTwoParamY t := by
  constructor
  · rintro ⟨hconic, hne⟩
    have hden_ne : 3 * x + y - 1 ≠ 0 := by
      intro h0; have hy_eq : y = 1 - 3 * x := by linarith
      rw [hy_eq] at hconic
      have hx1 : x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (x - 1) ^ 2 = 0))
      exact hne (Prod.ext hx1 (by linarith))
    obtain ⟨s, hs_eq⟩ : ∃ s, s = 3 * x + y - 1 := ⟨_, rfl⟩
    have hs0 : s ≠ 0 := hs_eq ▸ hden_ne
    set t : ℚ := (x + y + 1) / s
    have htd : t ^ 2 + 2 * t - 1 ≠ 0 := pellTwoParam_denom_ne_zero t
    have hqt : t = (x + y + 1) / s := rfl
    have hrel : (t ^ 2 + 2 * t - 1) * s ^ 2 = 4 * s := by
      rw [hqt]; field_simp; rw [hs_eq]; linear_combination -2 * hconic
    have hx_eq : x = pellTwoParamX t := by
      rw [pellTwoParamX_def, eq_div_iff htd]
      have hnum : (t ^ 2 + 1) * s ^ 2 = 4 * x * s := by
        rw [hqt]; field_simp; rw [hs_eq]; linear_combination -2 * hconic
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination x * hrel - hnum :
        (x * (t ^ 2 + 2 * t - 1) - (t ^ 2 + 1)) * s ^ 2 = 0)).resolve_right (pow_ne_zero 2 hs0))
    have hy_eq : y = pellTwoParamY t := by
      rw [pellTwoParamY_def, eq_div_iff htd]
      have hnum : (-2 * t ^ 2 + 2 * t) * s ^ 2 = 4 * y * s := by
        rw [hqt]; field_simp; rw [hs_eq]; linear_combination 4 * hconic
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination y * hrel - hnum :
        (y * (t ^ 2 + 2 * t - 1) - (-2 * t ^ 2 + 2 * t)) * s ^ 2 = 0)).resolve_right
        (pow_ne_zero 2 hs0))
    exact ⟨t, ⟨hx_eq, hy_eq⟩, fun t' ⟨hx', hy'⟩ ↦
      pellTwoParam_injective (hx'.symm.trans hx_eq) (hy'.symm.trans hy_eq)⟩
  · rintro ⟨t, ⟨rfl, rfl⟩, _⟩
    exact ⟨pellTwoConicRat_param t, fun heq ↦ not_exists_pellTwoParam_one_neg_two
      ⟨t, (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩⟩

private lemma shear_orbit_all {d : ℤ} {fund : Pell.Solution₁ d}
    (hfund : Pell.IsFundamental fund) (fromPell : Pell.Solution₁ d → ℤ × ℤ)
    (S : Set (ℤ × ℤ)) (h0 : fromPell 1 ∈ S) (hm0 : fromPell (-1) ∈ S)
    (hpos : ∀ q, fromPell q ∈ S → fromPell (-q) ∈ S →
      fromPell (q * fund) ∈ S ∧ fromPell (-(q * fund)) ∈ S)
    (hneg : ∀ q, fromPell q ∈ S → fromPell (-q) ∈ S →
      fromPell (q * fund⁻¹) ∈ S ∧ fromPell (-(q * fund⁻¹)) ∈ S)
    (p : Pell.Solution₁ d) : fromPell p ∈ S := by
  have hpow : ∀ n : ℤ, fromPell (fund ^ n) ∈ S ∧ fromPell (-fund ^ n) ∈ S := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using ⟨h0, hm0⟩
    | succ i hi => rw [zpow_add, zpow_one]; simpa [neg_mul] using hpos (fund ^ (i : ℤ)) hi.1 hi.2
    | pred i hi =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      simpa [neg_mul] using hneg (fund ^ (-(i : ℤ))) hi.1 hi.2
  obtain ⟨n, hn | hn⟩ := hfund.eq_zpow_or_neg_zpow p <;> rw [hn]
  · exact (hpow n).1
  · exact (hpow n).2

private lemma shear_orbit_steps {d : ℤ} {fund : Pell.Solution₁ d}
    (hfund : Pell.IsFundamental fund) (fromPell : Pell.Solution₁ d → ℤ × ℤ)
    (S : Set (ℤ × ℤ)) (opPos opNeg : ℤ × ℤ → ℤ × ℤ)
    (h0 : fromPell 1 ∈ S) (hm0 : fromPell (-1) ∈ S)
    (hopPos : ∀ z ∈ S, opPos z ∈ S) (hopNeg : ∀ z ∈ S, opNeg z ∈ S)
    (hstepPos : ∀ r, fromPell (r * fund) = opPos (fromPell (-r)))
    (hstepNeg : ∀ r, fromPell (r * fund⁻¹) = opNeg (fromPell (-r)))
    (p : Pell.Solution₁ d) : fromPell p ∈ S := by
  refine shear_orbit_all hfund fromPell S h0 hm0 (fun q hq hnq ↦ ?_) (fun q hq hnq ↦ ?_) p
  · exact ⟨hstepPos q ▸ hopPos _ hnq,
      (by rw [← neg_mul, hstepPos (-q), neg_neg] : fromPell (-(q * fund)) = opPos (fromPell q)) ▸
        hopPos _ hq⟩
  · exact ⟨hstepNeg q ▸ hopNeg _ hnq,
      (by rw [← neg_mul, hstepNeg (-q), neg_neg] :
          fromPell (-(q * fund⁻¹)) = opNeg (fromPell q)) ▸
        hopNeg _ hq⟩

/-- Fundamental solution $(3, 2)$ of $x^2 - 2 y^2 = 1$. -/
def pellTwoFund : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by decide)

@[simp, grind =] theorem pellTwoFund_x : pellTwoFund.x = 3 := rfl
@[simp, grind =] theorem pellTwoFund_y : pellTwoFund.y = 2 := rfl

/-- $(3, 2)$ is the fundamental solution of $x^2 - 2 y^2 = 1$. -/
theorem pellTwoFund_isFundamental : Pell.IsFundamental pellTwoFund := by
  refine ⟨by decide, by decide, fun {b} hb ↦ ?_⟩
  by_contra hlt; rw [pellTwoFund_x] at hlt
  have hxb : b.x = 2 := by omega
  have hprop := b.prop
  rw [hxb] at hprop
  have hy2 : b.y ^ 2 ≤ 2 := by nlinarith only [hprop]
  have hy_lo : -1 ≤ b.y := by nlinarith only [hy2]
  have hy_hi : b.y ≤ 1 := by nlinarith only [hy2]
  interval_cases hy : b.y <;> norm_num at hprop

/-- Membership in the Vieta-jumping orbit of `base` under `pellTwoFlat` and `pellTwoSharp`. -/
def InPellTwoOrbit (base z : ℤ × ℤ) : Prop :=
  ∀ S : Set (ℤ × ℤ), base ∈ S →
    (∀ w ∈ S, pellTwoFlat w ∈ S) → (∀ w ∈ S, pellTwoSharp w ∈ S) → z ∈ S

/-- Integer Vieta jumping from $(1, 0)$ via `pellTwoFlat` and `pellTwoSharp` generates all
integer solutions to $x^2 - 2xy - y^2 = 1$. -/
theorem pellTwoConic_pos_orbit_iff {x y : ℤ} :
    pellTwoConic 1 x y ↔ InPellTwoOrbit (1, 0) (x, y) := by
  constructor
  · intro h S hb hf hs
    set p : Pell.Solution₁ 2 := pellTwoConicPosEquivPellTwo ⟨(x, y), h⟩
    have hxy : (x, y) = (pellTwoConicPosEquivPellTwo.symm p).1 := by simp [p]
    rw [hxy]
    have h1 : (pellTwoConicPosEquivPellTwo.symm 1).1 = (1, 0) := by ext <;> simp
    have hm1 : (pellTwoConicPosEquivPellTwo.symm (-1)).1 = pellTwoFlat (1, 0) := by
      ext <;> simp
    refine shear_orbit_steps pellTwoFund_isFundamental
      (fun q ↦ (pellTwoConicPosEquivPellTwo.symm q).1) S
      (fun z ↦ pellTwoFlat (pellTwoSharp z)) (fun z ↦ pellTwoSharp (pellTwoFlat z))
      (h1 ▸ hb) (hm1 ▸ hf _ hb)
      (fun _ hw ↦ hf _ (hs _ hw)) (fun _ hw ↦ hs _ (hf _ hw)) (fun r ↦ ?_) (fun r ↦ ?_) p
    · ext <;> simp only [pellTwoConicPosEquivPellTwo_symm_apply, Pell.Solution₁.x_mul,
        Pell.Solution₁.y_mul, pellTwoFund_x, pellTwoFund_y, pellTwoFlat_apply,
        pellTwoSharp_apply, Pell.Solution₁.x_neg, Pell.Solution₁.y_neg] <;> ring
    · ext <;> simp only [pellTwoConicPosEquivPellTwo_symm_apply, Pell.Solution₁.x_mul,
        Pell.Solution₁.y_mul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv, pellTwoFund_x,
        pellTwoFund_y, pellTwoFlat_apply, pellTwoSharp_apply, Pell.Solution₁.x_neg,
        Pell.Solution₁.y_neg] <;> ring
  · intro horb
    exact horb {z : ℤ × ℤ | pellTwoConic 1 z.1 z.2} (by decide)
      (fun _ hw ↦ pellTwoConic_pellTwoFlat_iff.mpr hw)
      (fun _ hw ↦ pellTwoConic_pellTwoSharp_iff.mpr hw)

/-- Integer Vieta jumping from $(0, 1)$ via `pellTwoFlat` and `pellTwoSharp` generates all
integer solutions to $x^2 - 2xy - y^2 = -1$. -/
theorem pellTwoConic_neg_orbit_iff {x y : ℤ} :
    pellTwoConic (-1) x y ↔ InPellTwoOrbit (0, 1) (x, y) := by
  constructor
  · intro h S hb hf hs
    let fromPell : Pell.Solution₁ 2 → ℤ × ℤ := fun q ↦ (2 * q.x + 3 * q.y, q.x + q.y)
    set p : Pell.Solution₁ 2 :=
      Pell.Solution₁.mk (3 * y - x) (x - 2 * y) (by rw [pellTwoConic_iff] at h; linarith)
    have hxy : (x, y) = fromPell p := by
      ext <;> simp only [fromPell, p, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk] <;> ring
    rw [hxy]
    have h1 : fromPell 1 = pellTwoFlat (0, 1) := by ext <;> simp [fromPell]
    have hm1 : fromPell (-1) = pellTwoFlat (pellTwoSharp (0, 1)) := by
      ext <;> simp [fromPell]
    refine shear_orbit_steps pellTwoFund_isFundamental fromPell S
      (fun z ↦ pellTwoFlat (pellTwoSharp z)) (fun z ↦ pellTwoSharp (pellTwoFlat z))
      (h1 ▸ hf _ hb) (hm1 ▸ hf _ (hs _ hb))
      (fun _ hw ↦ hf _ (hs _ hw)) (fun _ hw ↦ hs _ (hf _ hw)) (fun r ↦ ?_) (fun r ↦ ?_) p
    · ext <;> simp only [fromPell, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, pellTwoFund_x,
        pellTwoFund_y, pellTwoFlat_apply, pellTwoSharp_apply, Pell.Solution₁.x_neg,
        Pell.Solution₁.y_neg] <;> ring
    · ext <;> simp only [fromPell, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul,
        Pell.Solution₁.x_inv, Pell.Solution₁.y_inv, pellTwoFund_x, pellTwoFund_y,
        pellTwoFlat_apply, pellTwoSharp_apply, Pell.Solution₁.x_neg,
        Pell.Solution₁.y_neg] <;> ring
  · intro horb
    exact horb {z : ℤ × ℤ | pellTwoConic (-1) z.1 z.2} (by decide)
      (fun _ hw ↦ pellTwoConic_pellTwoFlat_iff.mpr hw)
      (fun _ hw ↦ pellTwoConic_pellTwoSharp_iff.mpr hw)

/-- Equivalence between integer solutions of $(x + y)^2 - 3 y^2 = 1$ and `Pell.Solution₁ 3`. -/
def shearThreeEquivPellThree :
    {z : ℤ × ℤ // (z.1 + z.2) ^ 2 - 3 * z.2 ^ 2 = 1} ≃ Pell.Solution₁ 3 where
  toFun z := Pell.Solution₁.mk (z.1.1 + z.1.2) z.1.2 z.2
  invFun p := ⟨(p.x - p.y, p.y), by simpa [sub_add_cancel] using p.prop⟩
  left_inv z := Subtype.ext (Prod.ext (by simp) rfl)
  right_inv p := Pell.Solution₁.ext (by simp) rfl

@[simp, grind =] theorem shearThreeEquivPellThree_symm_apply (p : Pell.Solution₁ 3) :
    (shearThreeEquivPellThree.symm p).1 = (p.x - p.y, p.y) := rfl

/-- Horizontal integer Vieta step $(x, y) \mapsto (-2y - x, y)$ for $(x + y)^2 - 3 y^2 = 1$. -/
def shearThreeFlat (z : ℤ × ℤ) : ℤ × ℤ := (-2 * z.2 - z.1, z.2)

/-- Vertical integer Vieta step $(x, y) \mapsto (x, x - y)$ for $(x + y)^2 - 3 y^2 = 1$. -/
def shearThreeSharp (z : ℤ × ℤ) : ℤ × ℤ := (z.1, z.1 - z.2)

@[simp, grind =] theorem shearThreeFlat_apply (z : ℤ × ℤ) :
    shearThreeFlat z = (-2 * z.2 - z.1, z.2) := rfl
@[simp, grind =] theorem shearThreeSharp_apply (z : ℤ × ℤ) :
    shearThreeSharp z = (z.1, z.1 - z.2) := rfl

theorem shearThreeFlat_preserves {z : ℤ × ℤ} :
    ((shearThreeFlat z).1 + (shearThreeFlat z).2) ^ 2 - 3 * (shearThreeFlat z).2 ^ 2 = 1 ↔
      (z.1 + z.2) ^ 2 - 3 * z.2 ^ 2 = 1 := by
  simp only [shearThreeFlat_apply]; constructor <;> intro h <;> linarith

theorem shearThreeSharp_preserves {z : ℤ × ℤ} :
    ((shearThreeSharp z).1 + (shearThreeSharp z).2) ^ 2 - 3 * (shearThreeSharp z).2 ^ 2 = 1 ↔
      (z.1 + z.2) ^ 2 - 3 * z.2 ^ 2 = 1 := by
  simp only [shearThreeSharp_apply]; constructor <;> intro h <;> linarith

/-- Membership in the Vieta-jumping orbit of $(1, 0)$ under `shearThreeFlat` and
`shearThreeSharp`. -/
def InShearThreeOrbit (z : ℤ × ℤ) : Prop :=
  ∀ S : Set (ℤ × ℤ), (1, 0) ∈ S →
    (∀ w ∈ S, shearThreeFlat w ∈ S) → (∀ w ∈ S, shearThreeSharp w ∈ S) → z ∈ S

/-- Integer Vieta jumping from $(1, 0)$ via `shearThreeFlat` and `shearThreeSharp` generates all
integer solutions to $(x + y)^2 - 3 y^2 = 1$. -/
theorem shearThree_orbit_iff {x y : ℤ} :
    (x + y) ^ 2 - 3 * y ^ 2 = 1 ↔ InShearThreeOrbit (x, y) := by
  constructor
  · intro h S hb hf hs
    set p : Pell.Solution₁ 3 := shearThreeEquivPellThree ⟨(x, y), h⟩
    have hxy : (x, y) = (shearThreeEquivPellThree.symm p).1 := by simp [p]
    rw [hxy]
    have h1 : (shearThreeEquivPellThree.symm 1).1 = (1, 0) := by ext <;> simp
    have hm1 : (shearThreeEquivPellThree.symm (-1)).1 = shearThreeFlat (1, 0) := by
      ext <;> simp
    refine shear_orbit_steps pellThreeFund_isFundamental
      (fun q ↦ (shearThreeEquivPellThree.symm q).1) S
      (fun z ↦ shearThreeSharp (shearThreeFlat z)) (fun z ↦ shearThreeFlat (shearThreeSharp z))
      (h1 ▸ hb) (hm1 ▸ hf _ hb)
      (fun _ hw ↦ hs _ (hf _ hw)) (fun _ hw ↦ hf _ (hs _ hw)) (fun r ↦ ?_) (fun r ↦ ?_) p
    · ext <;> simp only [shearThreeEquivPellThree_symm_apply, Pell.Solution₁.x_mul,
        Pell.Solution₁.y_mul, pellThreeFund_x, pellThreeFund_y, shearThreeFlat_apply,
        shearThreeSharp_apply, Pell.Solution₁.x_neg, Pell.Solution₁.y_neg] <;> ring
    · ext <;> simp only [shearThreeEquivPellThree_symm_apply, Pell.Solution₁.x_mul,
        Pell.Solution₁.y_mul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv, pellThreeFund_x,
        pellThreeFund_y, shearThreeFlat_apply, shearThreeSharp_apply, Pell.Solution₁.x_neg,
        Pell.Solution₁.y_neg] <;> ring
  · intro horb
    exact horb {z : ℤ × ℤ | (z.1 + z.2) ^ 2 - 3 * z.2 ^ 2 = 1} (by decide)
      (fun _ hw ↦ shearThreeFlat_preserves.mpr hw) (fun _ hw ↦ shearThreeSharp_preserves.mpr hw)

/-- Equivalence between integer solutions of $(x + 3y)^2 - 7 y^2 = 1$ and `Pell.Solution₁ 7`. -/
def shearSevenEquivPellSeven :
    {z : ℤ × ℤ // (z.1 + 3 * z.2) ^ 2 - 7 * z.2 ^ 2 = 1} ≃ Pell.Solution₁ 7 where
  toFun z := Pell.Solution₁.mk (z.1.1 + 3 * z.1.2) z.1.2 z.2
  invFun p := ⟨(p.x - 3 * p.y, p.y), by simpa [sub_add_cancel] using p.prop⟩
  left_inv z := Subtype.ext (Prod.ext (by simp) rfl)
  right_inv p := Pell.Solution₁.ext (by simp) rfl

@[simp, grind =] theorem shearSevenEquivPellSeven_symm_apply (p : Pell.Solution₁ 7) :
    (shearSevenEquivPellSeven.symm p).1 = (p.x - 3 * p.y, p.y) := rfl

/-- Fundamental solution $(8, 3)$ of $x^2 - 7 y^2 = 1$. -/
def pellSevenFund : Pell.Solution₁ 7 := Pell.Solution₁.mk 8 3 (by decide)

@[simp, grind =] theorem pellSevenFund_x : pellSevenFund.x = 8 := rfl
@[simp, grind =] theorem pellSevenFund_y : pellSevenFund.y = 3 := rfl

/-- $(8, 3)$ is the fundamental solution of $x^2 - 7 y^2 = 1$. -/
theorem pellSevenFund_isFundamental : Pell.IsFundamental pellSevenFund := by
  refine ⟨by decide, by decide, fun {b} hb ↦ ?_⟩
  by_contra hlt; rw [pellSevenFund_x] at hlt
  have hxb : 2 ≤ b.x ∧ b.x ≤ 7 := by omega
  have hprop := b.prop
  have hy48 : 7 * b.y ^ 2 ≤ 48 := by nlinarith only [hxb.1, hxb.2, hprop]
  have hy_lo : -2 ≤ b.y := by nlinarith only [hy48]
  have hy_hi : b.y ≤ 2 := by nlinarith only [hy48]
  interval_cases hx : b.x <;> interval_cases hy : b.y <;> norm_num at hprop

/-- Horizontal integer Vieta step $(x, y) \mapsto (-6y - x, y)$ for $(x + 3y)^2 - 7 y^2 = 1$. -/
def shearSevenFlat (z : ℤ × ℤ) : ℤ × ℤ := (-6 * z.2 - z.1, z.2)

/-- Vertical integer Vieta step $(x, y) \mapsto (x, -3x - y)$ for $(x + 3y)^2 - 7 y^2 = 1$. -/
def shearSevenSharp (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -3 * z.1 - z.2)

@[simp, grind =] theorem shearSevenFlat_apply (z : ℤ × ℤ) :
    shearSevenFlat z = (-6 * z.2 - z.1, z.2) := rfl
@[simp, grind =] theorem shearSevenSharp_apply (z : ℤ × ℤ) :
    shearSevenSharp z = (z.1, -3 * z.1 - z.2) := rfl

theorem shearSevenFlat_preserves {z : ℤ × ℤ} :
    ((shearSevenFlat z).1 + 3 * (shearSevenFlat z).2) ^ 2 - 7 * (shearSevenFlat z).2 ^ 2 = 1 ↔
      (z.1 + 3 * z.2) ^ 2 - 7 * z.2 ^ 2 = 1 := by
  simp only [shearSevenFlat_apply]; constructor <;> intro h <;> linarith

theorem shearSevenSharp_preserves {z : ℤ × ℤ} :
    ((shearSevenSharp z).1 + 3 * (shearSevenSharp z).2) ^ 2 - 7 * (shearSevenSharp z).2 ^ 2 = 1 ↔
      (z.1 + 3 * z.2) ^ 2 - 7 * z.2 ^ 2 = 1 := by
  simp only [shearSevenSharp_apply]; constructor <;> intro h <;> linarith

/-- Membership in the Vieta-jumping orbit of $(1, 0)$ under `shearSevenFlat` and
`shearSevenSharp`. -/
def InShearSevenOrbit (z : ℤ × ℤ) : Prop :=
  ∀ S : Set (ℤ × ℤ), (1, 0) ∈ S →
    (∀ w ∈ S, shearSevenFlat w ∈ S) → (∀ w ∈ S, shearSevenSharp w ∈ S) → z ∈ S

/-- Integer Vieta jumping from $(1, 0)$ via `shearSevenFlat` and `shearSevenSharp` generates all
integer solutions to $(x + 3y)^2 - 7 y^2 = 1$. -/
theorem shearSeven_orbit_iff {x y : ℤ} :
    (x + 3 * y) ^ 2 - 7 * y ^ 2 = 1 ↔ InShearSevenOrbit (x, y) := by
  constructor
  · intro h S hb hf hs
    set p : Pell.Solution₁ 7 := shearSevenEquivPellSeven ⟨(x, y), h⟩
    have hxy : (x, y) = (shearSevenEquivPellSeven.symm p).1 := by simp [p]
    rw [hxy]
    refine shear_orbit_all pellSevenFund_isFundamental
      (fun q ↦ (shearSevenEquivPellSeven.symm q).1) S ?_ ?_ ?_ ?_ p
    · have h1 : (shearSevenEquivPellSeven.symm 1).1 = (1, 0) := by ext <;> simp
      rw [h1]; exact hb
    · simpa [show (shearSevenEquivPellSeven.symm (-1)).1 = shearSevenFlat (1, 0) by ext <;> simp]
        using hf _ hb
    · intro q hq hnq
      have hm1 : ∀ r : Pell.Solution₁ 7, (shearSevenEquivPellSeven.symm (r * pellSevenFund)).1 =
          shearSevenSharp (shearSevenFlat (shearSevenEquivPellSeven.symm r).1) := fun r ↦ by
        ext <;> simp only [shearSevenEquivPellSeven_symm_apply, Pell.Solution₁.x_mul,
          Pell.Solution₁.y_mul, pellSevenFund_x, pellSevenFund_y, shearSevenFlat_apply,
          shearSevenSharp_apply] <;> ring
      exact ⟨hm1 q ▸ hs _ (hf _ hq),
        (show (shearSevenEquivPellSeven.symm (-(q * pellSevenFund))).1 =
          shearSevenSharp (shearSevenFlat (shearSevenEquivPellSeven.symm (-q)).1) by
          rw [← neg_mul]; exact hm1 (-q)) ▸ hs _ (hf _ hnq)⟩
    · intro q hq hnq
      have hm2 : ∀ r : Pell.Solution₁ 7, (shearSevenEquivPellSeven.symm (r * pellSevenFund⁻¹)).1 =
          shearSevenFlat (shearSevenSharp (shearSevenEquivPellSeven.symm r).1) := fun r ↦ by
        ext <;> simp only [shearSevenEquivPellSeven_symm_apply, Pell.Solution₁.x_mul,
          Pell.Solution₁.y_mul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv, pellSevenFund_x,
          pellSevenFund_y, shearSevenFlat_apply, shearSevenSharp_apply] <;> ring
      exact ⟨hm2 q ▸ hf _ (hs _ hq),
        (show (shearSevenEquivPellSeven.symm (-(q * pellSevenFund⁻¹))).1 =
          shearSevenFlat (shearSevenSharp (shearSevenEquivPellSeven.symm (-q)).1) by
          rw [← neg_mul]; exact hm2 (-q)) ▸ hf _ (hs _ hnq)⟩
  · intro horb
    exact horb {z : ℤ × ℤ | (z.1 + 3 * z.2) ^ 2 - 7 * z.2 ^ 2 = 1} (by decide)
      (fun _ hw ↦ shearSevenFlat_preserves.mpr hw) (fun _ hw ↦ shearSevenSharp_preserves.mpr hw)

/-! ### General Pell shear Vieta-jumping theorem -/

/-- For any fundamental solution `fund` of $x^2 - m y^2 = 1$, `fund.y` divides `p.y` for every
solution `p`. -/
theorem pell_y_dvd_of_isFundamental {m : ℤ} {fund : Pell.Solution₁ m}
    (hfund : Pell.IsFundamental fund) (p : Pell.Solution₁ m) : fund.y ∣ p.y := by
  have hdvd : ∀ n : ℤ, fund.y ∣ (fund ^ n).y := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, Pell.Solution₁.y_one]; exact dvd_zero _
    | succ i ih =>
      rw [zpow_add, zpow_one, Pell.Solution₁.y_mul]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
    | pred i ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Pell.Solution₁.y_mul, Pell.Solution₁.x_inv,
        Pell.Solution₁.y_inv, mul_neg]
      exact dvd_add (dvd_neg.mpr (dvd_mul_left _ _)) (dvd_mul_of_dvd_left ih _)
  obtain ⟨n, rfl | rfl⟩ := hfund.eq_zpow_or_neg_zpow p
  · exact hdvd n
  · rw [Pell.Solution₁.y_neg]; exact dvd_neg.mpr (hdvd n)

/-- Sheared Pell conic predicate $u \mid y \wedge (x + (t - 1)(y / u))^2 - m y^2 = 1$. -/
def pellShearConic (m t u x y : ℤ) : Prop :=
  u ∣ y ∧ (x + (t - 1) * (y / u)) ^ 2 - m * y ^ 2 = 1

theorem pellShearConic_def (m t u x y : ℤ) :
    pellShearConic m t u x y = (u ∣ y ∧ (x + (t - 1) * (y / u)) ^ 2 - m * y ^ 2 = 1) := rfl

@[simp, grind =]
theorem pellShearConic_iff {m t u x y : ℤ} :
    pellShearConic m t u x y ↔ u ∣ y ∧ (x + (t - 1) * (y / u)) ^ 2 - m * y ^ 2 = 1 := Iff.rfl

/-- Rational shear characterization of `pellShearConic m t u x y` for $u \ne 0$. -/
theorem pellShearConic_iff_rat {m t u x y : ℤ} (hu : u ≠ 0) :
    pellShearConic m t u x y ↔
      u ∣ y ∧ ((x : ℚ) + ((t - 1 : ℚ) / u) * y) ^ 2 - (m : ℚ) * (y : ℚ) ^ 2 = 1 := by
  rw [pellShearConic_iff]
  refine and_congr_right fun hy ↦ ?_
  have huQ : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hyQ : (y : ℚ) = (u : ℚ) * ((y / u : ℤ) : ℚ) := by
    exact_mod_cast (Int.mul_ediv_cancel' hy).symm
  have hcast :
      (((x + (t - 1) * (y / u)) ^ 2 - m * y ^ 2 : ℤ) : ℚ) =
        ((x : ℚ) + ((t - 1 : ℚ) / u) * y) ^ 2 - (m : ℚ) * (y : ℚ) ^ 2 := by
    push_cast; simp only [hyQ]; field_simp
  rw [← @Int.cast_inj ℚ _ _ _ 1, hcast, Int.cast_one]

/-- Expanded polynomial form $u^2 x^2 + 2 u (t - 1) x y - 2 (t - 1) y^2 = u^2$ of
`pellShearConic m t u x y` when $u \ne 0$ and $t^2 - m u^2 = 1$. -/
theorem pellShearConic_iff_expanded {m t u x y : ℤ} (hu : u ≠ 0) (ht : t ^ 2 - m * u ^ 2 = 1) :
    pellShearConic m t u x y ↔
      u ∣ y ∧ u ^ 2 * x ^ 2 + 2 * u * (t - 1) * x * y - 2 * (t - 1) * y ^ 2 = u ^ 2 := by
  rw [pellShearConic_iff]
  refine and_congr_right fun hy ↦ ?_
  have hy_eq : u * (y / u) = y := Int.mul_ediv_cancel' hy
  have hid :
      u ^ 2 * ((x + (t - 1) * (y / u)) ^ 2 - m * y ^ 2) =
        u ^ 2 * x ^ 2 + 2 * u * (t - 1) * x * y - 2 * (t - 1) * y ^ 2 := by
    have h1 : u * (x + (t - 1) * (y / u)) = u * x + (t - 1) * y := by
      linear_combination (t - 1) * hy_eq
    linear_combination (u * x + (t - 1) * y + u * (x + (t - 1) * (y / u))) * h1 + y ^ 2 * ht
  constructor
  · intro h; rw [← hid, h, mul_one]
  · intro h; exact mul_left_cancel₀ (pow_ne_zero 2 hu) (by rw [hid, h, mul_one])

/-- Bijection between integer points on `pellShearConic m fund.x fund.y` and `Pell.Solution₁ m`
for a fundamental solution `fund`. -/
def pellShearEquiv {m : ℤ} (fund : Pell.Solution₁ m) (hfund : Pell.IsFundamental fund) :
    {z : ℤ × ℤ // pellShearConic m fund.x fund.y z.1 z.2} ≃ Pell.Solution₁ m where
  toFun z := Pell.Solution₁.mk (z.1.1 + (fund.x - 1) * (z.1.2 / fund.y)) z.1.2 z.2.2
  invFun p :=
    ⟨(p.x - (fund.x - 1) * (p.y / fund.y), p.y),
      ⟨pell_y_dvd_of_isFundamental hfund p, by simpa [sub_add_cancel] using p.prop⟩⟩
  left_inv z := Subtype.ext (Prod.ext (by simp) rfl)
  right_inv p := Pell.Solution₁.ext (by simp) rfl

@[simp, grind =] theorem pellShearEquiv_apply_x {m : ℤ} (fund : Pell.Solution₁ m)
    (hfund : Pell.IsFundamental fund)
    (z : {z : ℤ × ℤ // pellShearConic m fund.x fund.y z.1 z.2}) :
    (pellShearEquiv fund hfund z).x = z.1.1 + (fund.x - 1) * (z.1.2 / fund.y) := rfl

@[simp, grind =] theorem pellShearEquiv_apply_y {m : ℤ} (fund : Pell.Solution₁ m)
    (hfund : Pell.IsFundamental fund)
    (z : {z : ℤ × ℤ // pellShearConic m fund.x fund.y z.1 z.2}) :
    (pellShearEquiv fund hfund z).y = z.1.2 := rfl

@[simp, grind =] theorem pellShearEquiv_symm_apply {m : ℤ} (fund : Pell.Solution₁ m)
    (hfund : Pell.IsFundamental fund) (p : Pell.Solution₁ m) :
    ((pellShearEquiv fund hfund).symm p).1 =
      (p.x - (fund.x - 1) * (p.y / fund.y), p.y) := rfl

/-- The shear equivalence moves the fundamental solution `(t, u)` to `(1, u)`. -/
theorem pellShearEquiv_symm_fund {m : ℤ} (fund : Pell.Solution₁ m)
    (hfund : Pell.IsFundamental fund) :
    ((pellShearEquiv fund hfund).symm fund).1 = (1, fund.y) := by
  simp [Int.ediv_self hfund.2.1.ne']

/-- The shear equivalence fixes `(1, 0)`. -/
theorem pellShearEquiv_symm_one {m : ℤ} (fund : Pell.Solution₁ m)
    (hfund : Pell.IsFundamental fund) :
    ((pellShearEquiv fund hfund).symm 1).1 = (1, 0) := by
  simp

/-- Horizontal integer Vieta step $(x, y) \mapsto (-2(t - 1)(y / u) - x, y)$ for
`pellShearConic m t u`. -/
def pellShearFlat (t u : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (-2 * (t - 1) * (z.2 / u) - z.1, z.2)

/-- Vertical integer Vieta step $(x, y) \mapsto (x, u x - y)$ for `pellShearConic m t u`. -/
def pellShearSharp (u : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1, u * z.1 - z.2)

@[simp, grind =] theorem pellShearFlat_apply (t u : ℤ) (z : ℤ × ℤ) :
    pellShearFlat t u z = (-2 * (t - 1) * (z.2 / u) - z.1, z.2) := rfl

@[simp, grind =] theorem pellShearSharp_apply (u : ℤ) (z : ℤ × ℤ) :
    pellShearSharp u z = (z.1, u * z.1 - z.2) := rfl

theorem pellShearFlat_preserves {m t u : ℤ} {z : ℤ × ℤ} :
    pellShearConic m t u (pellShearFlat t u z).1 (pellShearFlat t u z).2 ↔
      pellShearConic m t u z.1 z.2 := by
  simp only [pellShearFlat_apply, pellShearConic_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

private lemma pellShearSharp_conic_imp {m t u : ℤ} (hu : u ≠ 0) (ht : t ^ 2 - m * u ^ 2 = 1)
    {z : ℤ × ℤ} (h : pellShearConic m t u z.1 z.2) :
    pellShearConic m t u (pellShearSharp u z).1 (pellShearSharp u z).2 := by
  rw [pellShearConic_iff] at h ⊢
  obtain ⟨hy, h2⟩ := h
  refine ⟨(dvd_sub_right (dvd_mul_right u z.1)).mpr hy, ?_⟩
  set k : ℤ := z.2 / u
  have hk : u * k = z.2 := Int.mul_ediv_cancel' hy
  have hsub : (u * z.1 - z.2) / u = z.1 - k := by
    rw [← hk, show u * z.1 - u * k = u * (z.1 - k) by ring]
    exact Int.mul_ediv_cancel_left (z.1 - k) hu
  simp only [pellShearSharp_apply]
  rw [hsub, ← hk]
  rw [← hk] at h2
  linear_combination h2 + (z.1 ^ 2 - 2 * z.1 * k) * ht

theorem pellShearSharp_preserves {m t u : ℤ} (hu : u ≠ 0) (ht : t ^ 2 - m * u ^ 2 = 1)
    {z : ℤ × ℤ} :
    pellShearConic m t u (pellShearSharp u z).1 (pellShearSharp u z).2 ↔
      pellShearConic m t u z.1 z.2 := by
  refine ⟨fun h ↦ ?_, pellShearSharp_conic_imp hu ht⟩
  have hinv : pellShearSharp u (pellShearSharp u z) = z := by ext <;> simp
  simpa [hinv] using pellShearSharp_conic_imp hu ht h

private lemma pellShear_step_mul {m : ℤ} {fund : Pell.Solution₁ m}
    (hfund : Pell.IsFundamental fund) (r : Pell.Solution₁ m) :
    ((pellShearEquiv fund hfund).symm (r * fund)).1 =
      pellShearSharp fund.y (pellShearFlat fund.x fund.y
        ((pellShearEquiv fund hfund).symm (-r)).1) := by
  have hu0 : fund.y ≠ 0 := hfund.2.1.ne'
  set k : ℤ := r.y / fund.y
  have hk : fund.y * k = r.y := Int.mul_ediv_cancel' (pell_y_dvd_of_isFundamental hfund r)
  simp only [pellShearEquiv_symm_apply, pellShearFlat_apply, pellShearSharp_apply,
    Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, Pell.Solution₁.x_neg, Pell.Solution₁.y_neg]
  rw [show -r.y / fund.y = -k by rw [← hk, ← mul_neg]; exact Int.mul_ediv_cancel_left (-k) hu0,
    show (r.x * fund.y + r.y * fund.x) / fund.y = r.x + fund.x * k by
      rw [← hk, show r.x * fund.y + fund.y * k * fund.x = fund.y * (r.x + fund.x * k) by ring]
      exact Int.mul_ediv_cancel_left (r.x + fund.x * k) hu0, ← hk]
  ext <;> [linear_combination -k * fund.prop; ring]

private lemma pellShear_step_mul_inv {m : ℤ} {fund : Pell.Solution₁ m}
    (hfund : Pell.IsFundamental fund) (r : Pell.Solution₁ m) :
    ((pellShearEquiv fund hfund).symm (r * fund⁻¹)).1 =
      pellShearFlat fund.x fund.y (pellShearSharp fund.y
        ((pellShearEquiv fund hfund).symm (-r)).1) := by
  have hu0 : fund.y ≠ 0 := hfund.2.1.ne'
  set k : ℤ := r.y / fund.y
  have hk : fund.y * k = r.y := Int.mul_ediv_cancel' (pell_y_dvd_of_isFundamental hfund r)
  simp only [pellShearEquiv_symm_apply, pellShearFlat_apply, pellShearSharp_apply,
    Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv,
    Pell.Solution₁.x_neg, Pell.Solution₁.y_neg]
  rw [show -r.y / fund.y = -k by rw [← hk, ← mul_neg]; exact Int.mul_ediv_cancel_left (-k) hu0,
    show (r.x * -fund.y + r.y * fund.x) / fund.y = -r.x + fund.x * k by
      rw [← hk, show r.x * -fund.y + fund.y * k * fund.x = fund.y * (-r.x + fund.x * k) by ring]
      exact Int.mul_ediv_cancel_left (-r.x + fund.x * k) hu0, ← hk,
    show (fund.y * (-r.x - (fund.x - 1) * -k) - -(fund.y * k)) / fund.y = -r.x + fund.x * k by
      rw [show fund.y * (-r.x - (fund.x - 1) * -k) - -(fund.y * k) =
        fund.y * (-r.x + fund.x * k) by ring]
      exact Int.mul_ediv_cancel_left (-r.x + fund.x * k) hu0]
  ext <;> [linear_combination k * fund.prop; ring]

/-- Membership in the Vieta-jumping orbit of `(1, 0)` under `pellShearFlat t u` and
`pellShearSharp u`. -/
def InPellShearOrbit (t u : ℤ) (z : ℤ × ℤ) : Prop :=
  ∀ S : Set (ℤ × ℤ), (1, 0) ∈ S →
    (∀ w ∈ S, pellShearFlat t u w ∈ S) → (∀ w ∈ S, pellShearSharp u w ∈ S) → z ∈ S

/-- General Pell shear Vieta-jumping theorem: for any Pell equation $x^2 - m y^2 = 1$ with
fundamental solution `fund = (t, u)`, integer Vieta jumping from `(1, 0)` via `pellShearFlat t u`
and `pellShearSharp u` generates all integer points on `pellShearConic m t u`. -/
theorem pellShear_orbit_iff {m : ℤ} {fund : Pell.Solution₁ m}
    (hfund : Pell.IsFundamental fund) {x y : ℤ} :
    pellShearConic m fund.x fund.y x y ↔ InPellShearOrbit fund.x fund.y (x, y) := by
  constructor
  · intro h S hb hf hs
    set p : Pell.Solution₁ m := pellShearEquiv fund hfund ⟨(x, y), h⟩
    have hxy : (x, y) = ((pellShearEquiv fund hfund).symm p).1 := by simp [p]
    rw [hxy]
    have hm1 : ((pellShearEquiv fund hfund).symm (-1)).1 = pellShearFlat fund.x fund.y (1, 0) := by
      ext <;> simp
    refine shear_orbit_steps hfund (fun q ↦ ((pellShearEquiv fund hfund).symm q).1) S
      (fun z ↦ pellShearSharp fund.y (pellShearFlat fund.x fund.y z))
      (fun z ↦ pellShearFlat fund.x fund.y (pellShearSharp fund.y z))
      (by rw [pellShearEquiv_symm_one fund hfund]; exact hb) (hm1 ▸ hf _ hb)
      (fun _ hw ↦ hs _ (hf _ hw)) (fun _ hw ↦ hf _ (hs _ hw))
      (pellShear_step_mul hfund) (pellShear_step_mul_inv hfund) p
  · intro horb
    exact horb {z : ℤ × ℤ | pellShearConic m fund.x fund.y z.1 z.2}
      ⟨dvd_zero _, by simp⟩
      (fun _ hw ↦ pellShearFlat_preserves.mpr hw)
      (fun _ hw ↦ (pellShearSharp_preserves hfund.2.1.ne' fund.prop).mpr hw)

end Papers.arxiv_2601_15229
