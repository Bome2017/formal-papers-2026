module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Horizontal Kakeya maximal operators in finite Heisenberg groups: Exact
   exponents and applications", arXiv:2603.02111, https://arxiv.org/abs/2603.02111. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02111.PlanarReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rank-1 Horizontal Kakeya Maximal Exponents in $\mathbb{H}_1(\mathbb{F}_q)$

Formalization of Sections 4, 5, and 6 (and Theorem `thm:exact_A`, `\eqref{eq:A-max-formula}`) of
Pham, Pinamonti, Tran, and Xue (`arXiv:2603.02111`) over `SymplecticHeisenberg F 1`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Regionwise mixed-norm upper bounds away from the diagonal (Section 4):
  `thm_upper_left` (`2 ≤ u`, `1 ≤ v ≤ u`), `thm_blue` (`2 ≤ u ≤ v`),
  `thm_lower_right_1` (`1 ≤ u ≤ 2`, `1 ≤ v`, `1/v ≤ 1 - 1/u`) together with its explicit
  `u > 1` conjugate corollaries (`thm_lower_right_1_of_toReal`, `thm_lower_right_1_of_conj`),
  `thm_green` (`1 ≤ v ≤ u ≤ 2`), and `thm_lower_right_2` (`1 ≤ u ≤ 2`, `u ≤ v`, `1 - 1/u ≤ 1/v`).
  All five inequalities hold uniformly over every finite field `F` (including `q = 2`).
* Matching lower bounds via the fan, single-line, and point-mass test functions (Section 5):
  `lem_lb_fan`, `lem_lb_line`, and `lem_lb_point`.
* Exact growth exponent `thm_exact_A` (`\eqref{eq:A-max-formula}`) for all `1 ≤ u, v ≤ ∞`
  (Section 6).

## Source correspondence

* `Submitted_version.tex` (`arXiv:2603.02111v2`): Theorem 1.4 (Eq. (6)), Section 4 (Lemmas
  4.1–4.5), Section 5 (Lemmas 5.1–5.3), and Section 6.
-/

public section

namespace Papers.arxiv_2603_02111

open MeasureTheory
open scoped ENNReal Papers.arxiv_2603_02111

universe u_f

/-! ### 1. Private Helpers for Exponents, Cardinalities, and Line Operators -/

section Helpers

private lemma inv_toReal_nonneg (u : ℝ≥0∞) : 0 ≤ (u⁻¹).toReal :=
  ENNReal.toReal_nonneg

private lemma inv_toReal_le_one {u : ℝ≥0∞} (hu : 1 ≤ u) : (u⁻¹).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hu)

private lemma ofReal_toReal_inv {v : ℝ≥0∞} (hv : 1 ≤ v) :
    ENNReal.ofReal (v⁻¹).toReal = v⁻¹ :=
  ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hv).ne')

private lemma toReal_two_inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
  rw [ENNReal.toReal_inv]; norm_num

private lemma two_inv_eq_ofReal_half : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  rw [← toReal_two_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr two_ne_zero)]

private lemma card_horizDir_one_le_two_mul {F : Type*} [Field F] [Fintype F] :
    (Fintype.card (HorizDir F 1) : ℝ) ≤ 2 * (Fintype.card F : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  rw [card_horizDir_one, Nat.cast_add, Nat.cast_one]
  linarith

private lemma card_horizDir_one_rpow_le {F : Type*} [Field F] [Fintype F] {α : ℝ}
    (hα : 0 ≤ α) :
    (Fintype.card (HorizDir F 1) : ℝ) ^ α ≤ 2 ^ α * (Fintype.card F : ℝ) ^ α := by
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg (Fintype.card (HorizDir F 1)))
    card_horizDir_one_le_two_mul hα
  exact h1.trans_eq (Real.mul_rpow zero_le_two (Nat.cast_nonneg (Fintype.card F)))

private lemma finiteLpNorm_horizLineOp_norm {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (L : HorizDir F n → HorizLine F n) (F_fun : SymplecticHeisenberg F n → ℂ)
    (hLop : ∀ d, horizLineOp L (fun z ↦ (‖F_fun z‖ : ℂ)) d = (horizKakeyaMaximal F_fun d : ℂ))
    (v : ℝ≥0∞) :
    finiteLpNorm v (horizKakeyaMaximal F_fun) =
      finiteLpNorm v (horizLineOp L (fun z ↦ (‖F_fun z‖ : ℂ))) := by
  rw [← finiteLpNorm_norm v (horizKakeyaMaximal F_fun),
    ← finiteLpNorm_norm v (horizLineOp L (fun z ↦ (‖F_fun z‖ : ℂ)))]
  congr 1; ext d
  rw [hLop d, Complex.norm_real, Real.norm_of_nonneg (horizKakeyaMaximal_nonneg F_fun d)]

private lemma finiteLpNorm_complex_norm {α : Type*} [Fintype α] (u : ℝ≥0∞) (f : α → ℂ) :
    finiteLpNorm u (fun z ↦ (‖f z‖ : ℂ)) = finiteLpNorm u f := by
  rw [← finiteLpNorm_norm u (fun z ↦ (‖f z‖ : ℂ)), ← finiteLpNorm_norm u f]
  congr 1; ext z
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

private lemma interp_one_two_hp {u : ℝ≥0∞} (hu : 1 ≤ u) (hu2 : u ≤ 2) :
    let θ : ℝ := 2 * (1 - (u⁻¹).toReal)
    0 ≤ θ ∧ θ ≤ 1 ∧
      u⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
  intro θ
  have hu_inv_top : u⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hu).ne'
  have hx_le1 : (u⁻¹).toReal ≤ 1 := inv_toReal_le_one hu
  have hx_ge_half : 1 / 2 ≤ (u⁻¹).toReal :=
    toReal_two_inv ▸ ENNReal.toReal_mono hu_inv_top (ENNReal.inv_strictAnti.antitone hu2)
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  refine ⟨hθ0, hθ1, ?_⟩
  rw [inv_one, mul_one, two_inv_eq_ofReal_half, ← ENNReal.ofReal_mul hθ0,
    ← ENNReal.ofReal_add h1θ0 (by positivity)]
  have hlin : (1 - θ) + θ * (1 / 2) = (u⁻¹).toReal := by dsimp only [θ]; ring
  rw [hlin, ofReal_toReal_inv hu]

end Helpers

/-! ### 2. Upper Bounds Away from the Diagonal (Section 4) -/

section UpperBounds

/-- **Upper-left region bound** (`\label{thm:upper-left}`): for `2 ≤ u ≤ ∞` and `1 ≤ v ≤ u`,
`‖M_{H_1} F‖_{ℓ^v} ≤ 2 √2 q^{1 + 1/v - 2/u} ‖F‖_{ℓ^u}`. -/
theorem thm_upper_left {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hvu : v ≤ u) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (horizKakeyaMaximal F_fun) ≤
      2 * Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 + (v⁻¹).toReal - 2 * (u⁻¹).toReal) *
        finiteLpNorm u F_fun := by
  have hu1 : 1 ≤ u := one_le_two.trans hu
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hv_top : v⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hv).ne'
  have hdiff_nn : 0 ≤ (v⁻¹).toReal - (u⁻¹).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono hv_top (ENNReal.inv_strictAnti.antitone hvu))
  have hdiff_le1 : (v⁻¹).toReal - (u⁻¹).toReal ≤ 1 := by
    linarith [inv_toReal_le_one hv, inv_toReal_nonneg u]
  have h2_le : (2 : ℝ) ^ ((v⁻¹).toReal - (u⁻¹).toReal) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hdiff_le1).trans_eq (Real.rpow_one 2)
  have hcard_le : (Fintype.card (HorizDir F 1) : ℝ) ^ ((v⁻¹).toReal - (u⁻¹).toReal) ≤
      2 * (Fintype.card F : ℝ) ^ ((v⁻¹).toReal - (u⁻¹).toReal) :=
    (card_horizDir_one_rpow_le hdiff_nn).trans (mul_le_mul_of_nonneg_right h2_le (by positivity))
  have hdiag : finiteLpNorm u (horizKakeyaMaximal F_fun) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 - (u⁻¹).toReal) * finiteLpNorm u F_fun := by
    simpa [planarTau_of_two_le hu] using thm_diag_sqrt2 hu1 (Or.inr hu) F_fun
  have hstep := mul_le_mul hcard_le hdiag (finiteLpNorm_nonneg _ _) (by positivity)
  refine (finiteLpNorm_le_card_rpow_mul hv hvu (horizKakeyaMaximal F_fun)).trans
    (hstep.trans_eq ?_)
  rw [show 1 + (v⁻¹).toReal - 2 * (u⁻¹).toReal =
      ((v⁻¹).toReal - (u⁻¹).toReal) + (1 - (u⁻¹).toReal) by ring, Real.rpow_add hq_pos]
  ring

/-- **Blue upper-right region bound** (`\label{thm:blue}`): for `2 ≤ u ≤ v ≤ ∞`,
`‖M_{H_1} F‖_{ℓ^v} ≤ √2 q^{1 - 1/u} ‖F‖_{ℓ^u}`. -/
theorem thm_blue {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu : 2 ≤ u) (huv : u ≤ v) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (horizKakeyaMaximal F_fun) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 - (u⁻¹).toReal) * finiteLpNorm u F_fun := by
  have hu1 : 1 ≤ u := one_le_two.trans hu
  exact (finiteLpNorm_le_of_le hu1 huv (horizKakeyaMaximal F_fun)).trans
    (planarTau_of_two_le hu ▸ thm_diag_sqrt2 hu1 (Or.inr hu) F_fun)

/-- **Lower-right-1 region bound** (`\label{thm:lower-right-1}`): for `1 ≤ u ≤ 2`, `1 ≤ v`,
and `1/v ≤ 1 - 1/u`, `‖M_{H_1} F‖_{ℓ^v} ≤ √2 q^{1 - 1/u} ‖F‖_{ℓ^u}`. -/
theorem thm_lower_right_1 {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hu2 : u ≤ 2) (hv : 1 ≤ v) (huv : (v⁻¹).toReal ≤ 1 - (u⁻¹).toReal)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (horizKakeyaMaximal F_fun) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 - (u⁻¹).toReal) * finiteLpNorm u F_fun := by
  rcases eq_or_lt_of_le hu with rfl | hu1
  · have hv_inv0 : (v⁻¹).toReal = 0 := by
      simp only [inv_one, ENNReal.toReal_one, sub_self] at huv
      exact le_antisymm huv (inv_toReal_nonneg v)
    have hv_top : v = ∞ := by
      have hv_ne0 : v ≠ 0 := (zero_lt_one.trans_le hv).ne'
      have hv_inv_top : v⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hv_ne0
      have hv_inv0' : v⁻¹ = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hv_inv0).resolve_right hv_inv_top
      exact ENNReal.inv_eq_zero.mp hv_inv0'
    subst hv_top
    have hinf : finiteLpNorm ∞ (horizKakeyaMaximal F_fun) ≤ finiteLpNorm 1 F_fun :=
      (finiteLpNorm_top_le_iff (finiteLpNorm_nonneg 1 F_fun) _).mpr fun d ↦ by
        rw [Real.norm_of_nonneg (horizKakeyaMaximal_nonneg F_fun d)]
        exact (horizKakeyaMaximal_le_sum F_fun d).trans_eq (finiteLpNorm_one F_fun).symm
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    simp only [inv_one, ENNReal.toReal_one, sub_self, Real.rpow_zero, mul_one]
    exact hinf.trans (le_mul_of_one_le_left (finiteLpNorm_nonneg 1 F_fun) hsqrt2)
  · obtain ⟨L, hLdir, hLop⟩ := exists_horizLineFamily_eq_horizKakeyaMaximal F_fun
    let θ : ℝ := 2 * (1 - (u⁻¹).toReal)
    obtain ⟨hθ0, hθ1, hp⟩ := interp_one_two_hp hu hu2
    let inv_r : ℝ := 1 - (u⁻¹).toReal
    have hinv_r_le1 : inv_r ≤ 1 := by dsimp only [inv_r]; linarith [inv_toReal_nonneg u]
    let r : ℝ≥0∞ := (ENNReal.ofReal inv_r)⁻¹
    have hr1 : 1 ≤ r := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hinv_r_le1)
    have hrv : r ≤ v := by
      refine ENNReal.inv_le_inv.mp ?_
      rw [← ofReal_toReal_inv hv, show r⁻¹ = ENNReal.ofReal inv_r by dsimp [r]; rw [inv_inv]]
      exact ENNReal.ofReal_le_ofReal huv
    have hr : r⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_top, mul_zero, zero_add, two_inv_eq_ofReal_half, ← ENNReal.ofReal_mul hθ0,
        show θ * (1 / 2) = inv_r by dsimp only [θ, inv_r]; ring,
        show r⁻¹ = ENNReal.ofReal inv_r by dsimp [r]; rw [inv_inv]]
    have hT0 : ∀ g, finiteLpNorm ∞ (horizLineOp L g) ≤ 1 * finiteLpNorm 1 g := fun g ↦
      (horizLineOp_one_linfty L g).trans_eq (one_mul _).symm
    have hT1 : ∀ g, finiteLpNorm 2 (horizLineOp L g) ≤
        Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 g :=
      horizLineOp_two_two L hLdir
    have hinterp := interpolation_inequality (horizLineOp L) le_top one_le_two ⟨hθ0, hθ1⟩ hp hr
      zero_le_one (by positivity) hT0 hT1 (fun z ↦ (‖F_fun z‖ : ℂ))
    have hmono := finiteLpNorm_le_of_le hr1 hrv (horizLineOp L (fun z ↦ (‖F_fun z‖ : ℂ)))
    rw [finiteLpNorm_horizLineOp_norm L F_fun hLop v]
    rw [finiteLpNorm_complex_norm u F_fun] at hinterp
    refine hmono.trans (hinterp.trans ?_)
    have hC_le : (1 : ℝ) ^ (1 - θ) * (Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ)) ^ θ ≤
        Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 - (u⁻¹).toReal) := by
      rw [Real.one_rpow, one_mul, Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * θ = 1 - (u⁻¹).toReal by
          dsimp only [θ]; ring]
      have hsqrt_le : Real.sqrt 2 ^ θ ≤ Real.sqrt 2 :=
        (Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr (by norm_num)) hθ1).trans_eq
          (Real.rpow_one _)
      exact mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
    exact mul_le_mul_of_nonneg_right hC_le (finiteLpNorm_nonneg u F_fun)

/-- Explicit conjugate-exponent corollary of `thm_lower_right_1` for `1 < u ≤ 2`, `v ≠ ∞`, and
`u.toReal / (u.toReal - 1) ≤ v.toReal`. -/
theorem thm_lower_right_1_of_toReal {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu : 1 < u) (hu2 : u ≤ 2) (hv_top : v ≠ ∞)
    (huv : u.toReal / (u.toReal - 1) ≤ v.toReal) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (horizKakeyaMaximal F_fun) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 - (u⁻¹).toReal) * finiteLpNorm u F_fun := by
  have hu_top : u ≠ ∞ := (hu2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hu_real : 1 < u.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hu_top).mpr hu
  have hu_sub_pos : 0 < u.toReal - 1 := sub_pos.mpr hu_real
  have hconj_ge2 : 2 ≤ u.toReal / (u.toReal - 1) := by
    have hu_le2 : u.toReal ≤ 2 := by
      simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hu2
    rw [le_div_iff₀ hu_sub_pos]; linarith
  have hv1 : 1 ≤ v := by
    rw [← ENNReal.ofReal_toReal hv_top, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_trans (by norm_num) (hconj_ge2.trans huv))
  have hslope : (v⁻¹).toReal ≤ 1 - (u⁻¹).toReal := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv,
      show 1 - u.toReal⁻¹ = (u.toReal / (u.toReal - 1))⁻¹ by
        have : u.toReal ≠ 0 := by linarith
        field_simp]
    exact inv_anti₀ (by linarith) huv
  exact thm_lower_right_1 hu.le hu2 hv1 hslope F_fun

/-- Extended `ℝ≥0∞` conjugate-exponent corollary of `thm_lower_right_1` for `1 ≤ u ≤ 2` and
`u / (u - 1) ≤ v` (covering both `u = 1, v = ∞` and `1 < u ≤ 2`). -/
theorem thm_lower_right_1_of_conj {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hu2 : u ≤ 2) (huv : u / (u - 1) ≤ v)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (horizKakeyaMaximal F_fun) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 - (u⁻¹).toReal) * finiteLpNorm u F_fun := by
  rcases eq_or_lt_of_le hu with rfl | hu1
  · have hv_top : v = ∞ := by
      simpa only [tsub_self, div_eq_mul_inv, ENNReal.inv_zero, one_mul, top_le_iff] using huv
    subst hv_top
    exact thm_lower_right_1 le_rfl hu2 le_top (by simp) F_fun
  · rcases eq_or_ne v ∞ with rfl | hv_top
    · refine thm_lower_right_1 hu hu2 le_top ?_ F_fun
      rw [ENNReal.inv_top, ENNReal.toReal_zero]
      exact sub_nonneg.mpr (inv_toReal_le_one hu)
    · have hu_top : u ≠ ∞ := (hu2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
      have htoReal : u.toReal / (u.toReal - 1) ≤ v.toReal := by
        have h := ENNReal.toReal_mono hv_top huv
        rwa [ENNReal.toReal_div, ENNReal.toReal_sub_of_le hu hu_top, ENNReal.toReal_one] at h
      exact thm_lower_right_1_of_toReal hu1 hu2 hv_top htoReal F_fun

/-- **Green lower-left region bound** (`\label{thm:green}`): for `1 ≤ v ≤ u ≤ 2`,
`‖M_{H_1} F‖_{ℓ^v} ≤ 2 q^{1/v} ‖F‖_{ℓ^u}` (valid for all finite fields `F`). -/
theorem thm_green {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hv : 1 ≤ v) (hvu : v ≤ u) (hu2 : u ≤ 2) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (horizKakeyaMaximal F_fun) ≤
      2 * (Fintype.card F : ℝ) ^ ((v⁻¹).toReal) * finiteLpNorm u F_fun := by
  have hu1 : 1 ≤ u := hv.trans hvu
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hv_top : v⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hv).ne'
  have hdiff_nn : 0 ≤ (v⁻¹).toReal - (u⁻¹).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono hv_top (ENNReal.inv_strictAnti.antitone hvu))
  have hcard_le := card_horizDir_one_rpow_le (F := F) hdiff_nn
  have hdiag : finiteLpNorm u (horizKakeyaMaximal F_fun) ≤
      2 ^ (u⁻¹).toReal * (Fintype.card F : ℝ) ^ (u⁻¹).toReal * finiteLpNorm u F_fun := by
    simpa [planarTau_of_le_two hu2] using thm_diag hu1 F_fun
  have hstep := mul_le_mul hcard_le hdiag (finiteLpNorm_nonneg _ _) (by positivity)
  refine (finiteLpNorm_le_card_rpow_mul hv hvu (horizKakeyaMaximal F_fun)).trans (hstep.trans ?_)
  have h2_le : (2 : ℝ) ^ ((v⁻¹).toReal - (u⁻¹).toReal) * (2 : ℝ) ^ (u⁻¹).toReal ≤ 2 := by
    rw [← Real.rpow_add zero_lt_two, sub_add_cancel]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (inv_toReal_le_one hv)).trans_eq
      (Real.rpow_one 2)
  calc (2 ^ ((v⁻¹).toReal - (u⁻¹).toReal) *
          (Fintype.card F : ℝ) ^ ((v⁻¹).toReal - (u⁻¹).toReal)) *
        (2 ^ (u⁻¹).toReal * (Fintype.card F : ℝ) ^ (u⁻¹).toReal * finiteLpNorm u F_fun)
      = (2 ^ ((v⁻¹).toReal - (u⁻¹).toReal) * 2 ^ (u⁻¹).toReal) *
          ((Fintype.card F : ℝ) ^ ((v⁻¹).toReal - (u⁻¹).toReal) *
            (Fintype.card F : ℝ) ^ (u⁻¹).toReal) * finiteLpNorm u F_fun := by ring
    _ = (2 ^ ((v⁻¹).toReal - (u⁻¹).toReal) * 2 ^ (u⁻¹).toReal) *
          (Fintype.card F : ℝ) ^ ((v⁻¹).toReal) * finiteLpNorm u F_fun := by
        rw [← Real.rpow_add hq_pos, sub_add_cancel]
    _ ≤ 2 * (Fintype.card F : ℝ) ^ ((v⁻¹).toReal) * finiteLpNorm u F_fun := by
        gcongr
        exact finiteLpNorm_nonneg u F_fun

/-- **Lower-right-2 region bound** (`\label{thm:lower-right-2}`): for `1 ≤ u ≤ 2`, `u ≤ v`, and
`1 - 1/u ≤ 1/v`, `‖M_{H_1} F‖_{ℓ^v} ≤ 2 √2 q^{1/v} ‖F‖_{ℓ^u}`. -/
theorem thm_lower_right_2 {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hu2 : u ≤ 2) (huv : u ≤ v) (hslope : 1 - (u⁻¹).toReal ≤ (v⁻¹).toReal)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (horizKakeyaMaximal F_fun) ≤
      2 * Real.sqrt 2 * (Fintype.card F : ℝ) ^ ((v⁻¹).toReal) * finiteLpNorm u F_fun := by
  rcases eq_or_lt_of_le hu2 with rfl | hu_lt2
  · have hv_inv_le : (v⁻¹).toReal ≤ 1 / 2 :=
      toReal_two_inv ▸ ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr two_ne_zero)
        (ENNReal.inv_strictAnti.antitone huv)
    rw [toReal_two_inv] at hslope
    have hv_inv_eq : (v⁻¹).toReal = 1 / 2 := le_antisymm hv_inv_le (by linarith)
    have hv_eq2 : v = 2 := by
      have hv_inv : v⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [← ofReal_toReal_inv (one_le_two.trans huv), hv_inv_eq, two_inv_eq_ofReal_half]
      exact ENNReal.inv_strictAnti.injective hv_inv
    subst hv_eq2
    have hdiag : finiteLpNorm 2 (horizKakeyaMaximal F_fun) ≤
        Real.sqrt 2 * (Fintype.card F : ℝ) ^ ((2⁻¹ : ℝ≥0∞).toReal) * finiteLpNorm 2 F_fun := by
      simpa [planarTau_of_le_two le_rfl] using thm_diag_sqrt2 one_le_two (Or.inr le_rfl) F_fun
    refine hdiag.trans ?_
    have hconst : Real.sqrt 2 ≤ 2 * Real.sqrt 2 :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) one_le_two
    gcongr
    exact finiteLpNorm_nonneg 2 F_fun
  · obtain ⟨L, hLdir, hLop⟩ := exists_horizLineFamily_eq_horizKakeyaMaximal F_fun
    let θ : ℝ := 2 * (1 - (u⁻¹).toReal)
    obtain ⟨hθ0, _, hp⟩ := interp_one_two_hp hu hu2
    have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hu_inv_top : u⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hu).ne'
    have hu_inv_gt : 1 / 2 < (u⁻¹).toReal :=
      toReal_two_inv ▸ (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr two_ne_zero)
        hu_inv_top).mpr (ENNReal.inv_strictAnti hu_lt2)
    have hθ1 : θ < 1 := by dsimp only [θ]; linarith
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
    let inv_r : ℝ := ((v⁻¹).toReal - θ / 2) / (1 - θ)
    have hθ_half : θ / 2 = 1 - (u⁻¹).toReal := by dsimp only [θ]; ring
    have hinv_r_nn : 0 ≤ inv_r := div_nonneg (sub_nonneg.mpr (hθ_half ▸ hslope)) h1θ_pos.le
    have hinv_vu : (v⁻¹).toReal ≤ (u⁻¹).toReal :=
      ENNReal.toReal_mono hu_inv_top (ENNReal.inv_strictAnti.antitone huv)
    have hinv_r_le1 : inv_r ≤ 1 := by
      rw [div_le_one h1θ_pos, sub_le_iff_le_add']
      have hid : 1 - θ + θ / 2 = (u⁻¹).toReal := by dsimp only [θ]; ring
      linarith
    let r : ℝ≥0∞ := (ENNReal.ofReal inv_r)⁻¹
    have hr1 : 1 ≤ r := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hinv_r_le1)
    have hr_inv_toReal : (r⁻¹).toReal = inv_r := by
      dsimp only [r]; rw [inv_inv, ENNReal.toReal_ofReal hinv_r_nn]
    have hv1 : 1 ≤ v := hu.trans huv
    have hv_eq : v⁻¹ = ENNReal.ofReal (1 - θ) * r⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      have hr_alg : (1 - θ) * inv_r + θ * (1 / 2) = (v⁻¹).toReal := by
        dsimp only [inv_r]; field_simp; ring
      rw [show r⁻¹ = ENNReal.ofReal inv_r by dsimp only [r]; rw [inv_inv],
        two_inv_eq_ofReal_half, ← ENNReal.ofReal_mul h1θ_pos.le, ← ENNReal.ofReal_mul hθ0,
        ← ENNReal.ofReal_add (mul_nonneg h1θ_pos.le hinv_r_nn) (mul_nonneg hθ0 (by positivity)),
        hr_alg, ofReal_toReal_inv hv1]
    have hT0 : ∀ g, finiteLpNorm r (horizLineOp L g) ≤
        (2 ^ inv_r * (Fintype.card F : ℝ) ^ inv_r) * finiteLpNorm 1 g := fun g ↦ by
      have hemb := lem_embed_card hr1 le_top (horizLineOp L g)
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, hr_inv_toReal] at hemb
      have hcard := card_horizDir_one_rpow_le (F := F) hinv_r_nn
      have htop := horizLineOp_one_linfty L g
      exact hemb.trans (mul_le_mul hcard htop (finiteLpNorm_nonneg _ _) (by positivity))
    have hT1 : ∀ g, finiteLpNorm 2 (horizLineOp L g) ≤
        Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 g :=
      horizLineOp_two_two L hLdir
    have hinterp := interpolation_inequality (horizLineOp L) hr1 one_le_two ⟨hθ0, hθ1.le⟩ hp hv_eq
      (by positivity) (by positivity) hT0 hT1 (fun z ↦ (‖F_fun z‖ : ℂ))
    rw [finiteLpNorm_horizLineOp_norm L F_fun hLop v]
    rw [finiteLpNorm_complex_norm u F_fun] at hinterp
    refine hinterp.trans ?_
    have h2_le : (2 : ℝ) ^ (inv_r * (1 - θ)) ≤ 2 := by
      have hexp_le : inv_r * (1 - θ) ≤ 1 := by nlinarith
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le).trans_eq (Real.rpow_one 2)
    have hsqrt_le : Real.sqrt 2 ^ θ ≤ Real.sqrt 2 :=
      (Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr (by norm_num)) hθ1.le).trans_eq
        (Real.rpow_one _)
    have hexp_q : inv_r * (1 - θ) + (1 / 2 : ℝ) * θ = (v⁻¹).toReal := by
      dsimp only [inv_r]; field_simp; ring
    have hC_le : (2 ^ inv_r * (Fintype.card F : ℝ) ^ inv_r) ^ (1 - θ) *
        (Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ)) ^ θ ≤
        2 * Real.sqrt 2 * (Fintype.card F : ℝ) ^ ((v⁻¹).toReal) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
      calc 2 ^ (inv_r * (1 - θ)) * (Fintype.card F : ℝ) ^ (inv_r * (1 - θ)) *
            (Real.sqrt 2 ^ θ * (Fintype.card F : ℝ) ^ ((1 / 2 : ℝ) * θ))
          = (2 ^ (inv_r * (1 - θ)) * Real.sqrt 2 ^ θ) *
              ((Fintype.card F : ℝ) ^ (inv_r * (1 - θ)) *
                (Fintype.card F : ℝ) ^ ((1 / 2 : ℝ) * θ)) := by ring
        _ = (2 ^ (inv_r * (1 - θ)) * Real.sqrt 2 ^ θ) *
              (Fintype.card F : ℝ) ^ ((v⁻¹).toReal) := by rw [← Real.rpow_add hq_pos, hexp_q]
        _ ≤ 2 * Real.sqrt 2 * (Fintype.card F : ℝ) ^ ((v⁻¹).toReal) := by
            have hmul : 2 ^ (inv_r * (1 - θ)) * Real.sqrt 2 ^ θ ≤ 2 * Real.sqrt 2 :=
              mul_le_mul h2_le hsqrt_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hmul (by positivity)
    exact mul_le_mul_of_nonneg_right hC_le (finiteLpNorm_nonneg u F_fun)

end UpperBounds

/-! ### 3. Lower Bounds (Section 5) -/

section LowerBounds

private noncomputable def defaultHorizDir1 (F : Type*) [Field F] : HorizDir F 1 :=
  Projectivization.mk F (fun _ ↦ (1 : F), 0) fun h ↦
    one_ne_zero (congrFun (congrArg Prod.fst h) 0)

private lemma card_horizFan_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq (SymplecticHeisenberg F 1)] :
    (Finset.univ.biUnion (fun d : HorizDir F 1 ↦
        horizLineOfDir (1 : SymplecticHeisenberg F 1) d)).card =
      Fintype.card F ^ 2 := by
  let S : Finset (SymplecticHeisenberg F 1) :=
    Finset.univ.biUnion (fun d : HorizDir F 1 ↦ horizLineOfDir 1 d)
  have h1_mem : (1 : SymplecticHeisenberg F 1) ∈ S :=
    Finset.mem_biUnion.mpr ⟨defaultHorizDir1 F, Finset.mem_univ _, mem_horizLineOfDir_self _ _⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (HorizDir F 1))
      (fun d ↦ (horizLineOfDir (1 : SymplecticHeisenberg F 1) d).erase 1) := by
    intro d₁ _ d₂ _ hd
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hd ?_
    obtain ⟨hz1_ne, hz1_mem⟩ := Finset.mem_erase.mp hz₁
    obtain ⟨_, hz2_mem⟩ := Finset.mem_erase.mp hz₂
    obtain ⟨s₁, hs₁⟩ := mem_horizLineOfDir_iff.mp hz1_mem
    obtain ⟨s₂, hs₂⟩ := mem_horizLineOfDir_iff.mp hz2_mem
    have hs1_ne : s₁ ≠ 0 := by
      rintro rfl; exact hz1_ne (by simpa [SymplecticHeisenberg.ext_iff] using hs₁)
    have heq : (⟨s₁ • d₁.rep.1, s₁ • d₁.rep.2, 0⟩ : SymplecticHeisenberg F 1) =
        ⟨s₂ • d₂.rep.1, s₂ • d₂.rep.2, 0⟩ := by simpa using hs₁.symm.trans hs₂
    have hsmul : (s₂ / s₁) • d₂.rep = d₁.rep := by
      ext i
      · have hx := congrFun (congrArg SymplecticHeisenberg.x heq) i
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [div_mul_eq_mul_div, ← hx]; field_simp
      · have hy := congrFun (congrArg SymplecticHeisenberg.y heq) i
        simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at hy ⊢
        rw [div_mul_eq_mul_div, ← hy]; field_simp
    rw [← Projectivization.mk_rep d₁, ← Projectivization.mk_rep d₂,
      Projectivization.mk_eq_mk_iff']
    exact ⟨s₂ / s₁, hsmul⟩
  have hSerase : S.erase 1 =
      Finset.univ.biUnion (fun d : HorizDir F 1 ↦
        (horizLineOfDir (1 : SymplecticHeisenberg F 1) d).erase 1) := by
    ext z; simp only [S, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hz1, d, hd⟩ ↦ ⟨d, hz1, hd⟩, fun ⟨d, hz1, hd⟩ ↦ ⟨hz1, d, hd⟩⟩
  have hcard_erase : (S.erase 1).card = Fintype.card (HorizDir F 1) * (Fintype.card F - 1) := by
    rw [hSerase, Finset.card_biUnion hdisj]
    have hterm : ∀ d : HorizDir F 1,
        ((horizLineOfDir (1 : SymplecticHeisenberg F 1) d).erase 1).card =
          Fintype.card F - 1 := fun d ↦ by
      rw [Finset.card_erase_of_mem (mem_horizLineOfDir_self _ _), card_horizLineOfDir]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc S.card = (S.erase 1).card + 1 := (Finset.card_erase_add_one h1_mem).symm
    _ = Fintype.card (HorizDir F 1) * (Fintype.card F - 1) + 1 := by rw [hcard_erase]
    _ = Fintype.card F ^ 2 - 1 + 1 := by rw [card_horizDir_mul_pred (F := F) 1, mul_one]
    _ = Fintype.card F ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fintype.card_pos (α := F)))

/-- **Fan lower bound** (`\label{lem:lb-fan}`): `1 + 1/v - 2/u ≤ A_1(u, v)` for all
`1 ≤ u, v ≤ ∞`, proved via `le_horizKakeyaExp_of_lower` using the horizontal fan through `1`. -/
theorem lem_lb_fan {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 + (v⁻¹).toReal - 2 * (u⁻¹).toReal ≤ horizKakeyaExp.{u_f} 1 u v := by
  refine le_horizKakeyaExp_of_lower hu hv zero_lt_one fun F _ _ ↦ ?_
  classical
  let S : Finset (SymplecticHeisenberg F 1) :=
    Finset.univ.biUnion (fun d : HorizDir F 1 ↦ horizLineOfDir 1 d)
  let f : SymplecticHeisenberg F 1 → ℂ := fun z ↦ if z ∈ S then 1 else 0
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_biUnion.mpr
    ⟨defaultHorizDir1 F, Finset.mem_univ _, mem_horizLineOfDir_self _ _⟩⟩
  have hfu : finiteLpNorm u f = (Fintype.card F : ℝ) ^ (2 * (u⁻¹).toReal) := by
    rw [finiteLpNorm_indicator_finset_complex hu S (Or.inl hS_ne), card_horizFan_one,
      Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    push_cast; rfl
  have hM : ∀ d : HorizDir F 1, (Fintype.card F : ℝ) ≤ horizKakeyaMaximal f d := fun d ↦ by
    have hsub : horizLineOfDir (1 : SymplecticHeisenberg F 1) d ⊆ S :=
      Finset.subset_biUnion_of_mem _ (Finset.mem_univ d)
    calc (Fintype.card F : ℝ)
        = ∑ _z ∈ horizLineOfDir 1 d, (1 : ℝ) := by
          rw [Finset.sum_const, card_horizLineOfDir, nsmul_eq_mul, mul_one]
      _ = ∑ z ∈ horizLineOfDir 1 d, ‖f z‖ :=
          Finset.sum_congr rfl fun z hz ↦ by simp [f, hsub hz]
      _ ≤ horizKakeyaMaximal f d := sum_horizLineOfDir_le_horizKakeyaMaximal f 1 d
  have hMv : (Fintype.card F : ℝ) ^ (1 + (v⁻¹).toReal) ≤
      finiteLpNorm v (horizKakeyaMaximal f) := by
    have h1 : finiteLpNorm v (fun _ : HorizDir F 1 ↦ (Fintype.card F : ℝ)) =
        (Fintype.card F : ℝ) * (Fintype.card (HorizDir F 1) : ℝ) ^ (v⁻¹).toReal := by
      have hsmul : (fun _ : HorizDir F 1 ↦ (Fintype.card F : ℝ)) = (Fintype.card F : ℝ) •
          fun d ↦ if d ∈ (Finset.univ : Finset (HorizDir F 1)) then 1 else 0 := by ext d; simp
      rw [hsmul, finiteLpNorm_smul, Real.norm_of_nonneg hq_pos.le,
        finiteLpNorm_indicator_finset hv Finset.univ
          (Or.inl ⟨defaultHorizDir1 F, Finset.mem_univ _⟩), Finset.card_univ]
    have hm : finiteLpNorm v (fun _ : HorizDir F 1 ↦ (Fintype.card F : ℝ)) ≤
        finiteLpNorm v (horizKakeyaMaximal f) := finiteLpNorm_mono_of_le fun d ↦ by
      rw [Real.norm_of_nonneg hq_pos.le, Real.norm_of_nonneg (horizKakeyaMaximal_nonneg f d)]
      exact hM d
    have hcard_ge : (Fintype.card F : ℝ) ^ (v⁻¹).toReal ≤
        (Fintype.card (HorizDir F 1) : ℝ) ^ (v⁻¹).toReal := by
      rw [card_horizDir_one, Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow hq_pos.le (by linarith) (inv_toReal_nonneg v)
    calc (Fintype.card F : ℝ) ^ (1 + (v⁻¹).toReal)
        = (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (v⁻¹).toReal := by
          rw [Real.rpow_add hq_pos, Real.rpow_one]
      _ ≤ (Fintype.card F : ℝ) * (Fintype.card (HorizDir F 1) : ℝ) ^ (v⁻¹).toReal :=
          mul_le_mul_of_nonneg_left hcard_ge hq_pos.le
      _ ≤ finiteLpNorm v (horizKakeyaMaximal f) := h1 ▸ hm
  refine ⟨f, by rw [hfu]; positivity, ?_⟩
  rw [one_mul, hfu, ← Real.rpow_add hq_pos,
    show 1 + (v⁻¹).toReal - 2 * (u⁻¹).toReal + 2 * (u⁻¹).toReal = 1 + (v⁻¹).toReal by ring]
  exact hMv

/-- **Single-line lower bound** (`\label{lem:lb-line}`): `1 - 1/u ≤ A_1(u, v)` for all
`1 ≤ u, v ≤ ∞`, proved via `le_horizKakeyaExp_of_lower` using the indicator of one line. -/
theorem lem_lb_line {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 - (u⁻¹).toReal ≤ horizKakeyaExp.{u_f} 1 u v := by
  refine le_horizKakeyaExp_of_lower hu hv zero_lt_one fun F _ _ ↦ ?_
  classical
  let d₀ := defaultHorizDir1 F
  let L := horizLineOfDir (1 : SymplecticHeisenberg F 1) d₀
  let f : SymplecticHeisenberg F 1 → ℂ := fun z ↦ if z ∈ L then 1 else 0
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfu : finiteLpNorm u f = (Fintype.card F : ℝ) ^ (u⁻¹).toReal := by
    rw [finiteLpNorm_indicator_finset_complex hu L (Or.inl ⟨1, mem_horizLineOfDir_self 1 d₀⟩),
      card_horizLineOfDir]
  have hM : (Fintype.card F : ℝ) ≤ horizKakeyaMaximal f d₀ := by
    calc (Fintype.card F : ℝ)
        = ∑ _z ∈ L, (1 : ℝ) := by
          rw [Finset.sum_const, card_horizLineOfDir, nsmul_eq_mul, mul_one]
      _ = ∑ z ∈ L, ‖f z‖ := Finset.sum_congr rfl fun z hz ↦ by simp [f, hz]
      _ ≤ horizKakeyaMaximal f d₀ := sum_horizLineOfDir_le_horizKakeyaMaximal f 1 d₀
  have hMv : (Fintype.card F : ℝ) ≤ finiteLpNorm v (horizKakeyaMaximal f) := by
    have htop : horizKakeyaMaximal f d₀ ≤ finiteLpNorm ∞ (horizKakeyaMaximal f) := by
      simpa [Real.norm_of_nonneg (horizKakeyaMaximal_nonneg f d₀)] using
        norm_apply_le_finiteLpNorm_top (horizKakeyaMaximal f) d₀
    exact (hM.trans htop).trans (finiteLpNorm_le_of_le hv le_top (horizKakeyaMaximal f))
  refine ⟨f, by rw [hfu]; positivity, ?_⟩
  rw [one_mul, hfu, ← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one]
  exact hMv

/-- **Point-mass lower bound** (`\label{lem:lb-point}`): `1/v ≤ A_1(u, v)` for all
`1 ≤ u, v ≤ ∞`, proved via `le_horizKakeyaExp_of_lower` using the Dirac delta `δ_1`. -/
theorem lem_lb_point {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (v⁻¹).toReal ≤ horizKakeyaExp.{u_f} 1 u v := by
  refine le_horizKakeyaExp_of_lower hu hv zero_lt_one fun F _ _ ↦ ?_
  classical
  let f : SymplecticHeisenberg F 1 → ℂ := fun z ↦ if z = 1 then 1 else 0
  have hfu : finiteLpNorm u f = 1 := by
    have hcongr : f = fun z ↦ if z ∈ ({1} : Finset (SymplecticHeisenberg F 1)) then 1 else 0 := by
      ext z; simp [f]
    rw [hcongr,
      finiteLpNorm_indicator_finset_complex hu {1} (Or.inl (Finset.singleton_nonempty 1))]
    simp
  have hM : ∀ d : HorizDir F 1, 1 ≤ horizKakeyaMaximal f d := fun d ↦ by
    have h1 : (1 : ℝ) = ‖f 1‖ := by simp [f]
    exact h1.trans_le ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (mem_horizLineOfDir_self 1 d)).trans (sum_horizLineOfDir_le_horizKakeyaMaximal f 1 d))
  have hMv : (Fintype.card F : ℝ) ^ (v⁻¹).toReal ≤ finiteLpNorm v (horizKakeyaMaximal f) := by
    have h1 : finiteLpNorm v (fun _ : HorizDir F 1 ↦ (1 : ℝ)) =
        (Fintype.card (HorizDir F 1) : ℝ) ^ (v⁻¹).toReal := by
      have hcongr : (fun _ : HorizDir F 1 ↦ (1 : ℝ)) =
          fun d ↦ if d ∈ (Finset.univ : Finset (HorizDir F 1)) then 1 else 0 := by ext d; simp
      rw [hcongr, finiteLpNorm_indicator_finset hv Finset.univ
        (Or.inl ⟨defaultHorizDir1 F, Finset.mem_univ _⟩), Finset.card_univ]
    have hm : finiteLpNorm v (fun _ : HorizDir F 1 ↦ (1 : ℝ)) ≤
        finiteLpNorm v (horizKakeyaMaximal f) := finiteLpNorm_mono_of_le fun d ↦ by
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (horizKakeyaMaximal_nonneg f d)]
      exact hM d
    have hcard_ge : (Fintype.card F : ℝ) ^ (v⁻¹).toReal ≤
        (Fintype.card (HorizDir F 1) : ℝ) ^ (v⁻¹).toReal := by
      rw [card_horizDir_one, Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow (Nat.cast_nonneg (Fintype.card F)) (by linarith)
        (inv_toReal_nonneg v)
    exact hcard_ge.trans (h1 ▸ hm)
  exact ⟨f, by rw [hfu]; exact zero_lt_one, by simpa [hfu] using hMv⟩

end LowerBounds

/-! ### 4. Exact Exponent Formula for $\mathbb{H}_1(\mathbb{F}_q)$ (Section 6) -/

section ExactExponent

/-- **Exact exponent for rank `1`** (`\label{thm:exact_A}`, `\eqref{eq:A-max-formula}`):
for all `1 ≤ u, v ≤ ∞`, `A_1(u, v) = max (1/v, 1 - 1/u, 1 + 1/v - 2/u)`. -/
theorem thm_exact_A {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    horizKakeyaExp.{u_f} 1 u v =
      max ((v⁻¹).toReal) (max (1 - (u⁻¹).toReal) (1 + (v⁻¹).toReal - 2 * (u⁻¹).toReal)) := by
  refine le_antisymm ?_ ?_
  · by_cases hu2 : u ≤ 2
    · by_cases hvu : v ≤ u
      · have hup : horizKakeyaExp.{u_f} 1 u v ≤ (v⁻¹).toReal :=
          horizKakeyaExp_le_of_estimate (inv_toReal_nonneg v) zero_lt_two
            fun F _ _ f ↦ thm_green hv hvu hu2 f
        exact hup.trans (le_max_left _ _)
      · have huv : u ≤ v := le_of_not_ge hvu
        by_cases hslope : (v⁻¹).toReal ≤ 1 - (u⁻¹).toReal
        · have hup : horizKakeyaExp.{u_f} 1 u v ≤ 1 - (u⁻¹).toReal :=
            horizKakeyaExp_le_of_estimate (sub_nonneg.mpr (inv_toReal_le_one hu))
              (Real.sqrt_pos.mpr zero_lt_two) fun F _ _ f ↦ thm_lower_right_1 hu hu2 hv hslope f
          exact hup.trans (le_max_of_le_right (le_max_left _ _))
        · have hslope' : 1 - (u⁻¹).toReal ≤ (v⁻¹).toReal := le_of_not_ge hslope
          have hup : horizKakeyaExp.{u_f} 1 u v ≤ (v⁻¹).toReal :=
            horizKakeyaExp_le_of_estimate (inv_toReal_nonneg v) (by positivity)
              fun F _ _ f ↦ thm_lower_right_2 hu hu2 huv hslope' f
          exact hup.trans (le_max_left _ _)
    · have h2u : 2 ≤ u := le_of_not_ge hu2
      have h2u_inv : 2 * (u⁻¹).toReal ≤ 1 := by
        have hle := toReal_two_inv ▸ ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr two_ne_zero)
          (ENNReal.inv_strictAnti.antitone h2u)
        linarith
      by_cases hvu : v ≤ u
      · have hα : 0 ≤ 1 + (v⁻¹).toReal - 2 * (u⁻¹).toReal := by
          linarith [inv_toReal_nonneg v, h2u_inv]
        have hup : horizKakeyaExp.{u_f} 1 u v ≤ 1 + (v⁻¹).toReal - 2 * (u⁻¹).toReal :=
          horizKakeyaExp_le_of_estimate hα (by positivity)
            fun F _ _ f ↦ thm_upper_left h2u hv hvu f
        exact hup.trans (le_max_of_le_right (le_max_right _ _))
      · have huv : u ≤ v := le_of_not_ge hvu
        have hup : horizKakeyaExp.{u_f} 1 u v ≤ 1 - (u⁻¹).toReal :=
          horizKakeyaExp_le_of_estimate (sub_nonneg.mpr (inv_toReal_le_one hu))
            (Real.sqrt_pos.mpr zero_lt_two) fun F _ _ f ↦ thm_blue h2u huv f
        exact hup.trans (le_max_of_le_right (le_max_left _ _))
  · exact max_le (lem_lb_point hu hv) (max_le (lem_lb_line hu hv) (lem_lb_fan hu hv))

end ExactExponent

end Papers.arxiv_2603_02111
