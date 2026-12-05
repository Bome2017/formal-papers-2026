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

public import Papers.arxiv_2608_19276.BetaSeries
public import Papers.arxiv_2608_19276.Defs
public import Papers.arxiv_2608_19276.DilogarithmReduction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Matching Construction, Collapse, $\pi^2$ Coefficient, Main Evaluation, and Purity

This module formalizes Sections 2 and 3 and the purity corollary of `arXiv:2608.19276v1` under
standard Lean axioms:

* Sign and factorization properties of admissible triples $(\theta, r, z)$ (`rem:signs`,
  `def:admissible`, `eq:z`);
* The squared-logarithm splitting `eq:split` and three-generator collapse `lem:collapse`;
* Angle trisection `eq:trisect`, logarithmic angle `lem:angle`, and the closed-form
  modulus and uniqueness of the admissible branch `lem:modulus`;
* The main closed-form ${}_5F_4$ evaluation `thm:main` and its algebraic purity
  corollary `def:pure`.

## Main declarations

* `fiberPolyC_factorization_of_nonneg`, `admissibleMember_fiberPolyC_factorization`,
  `matchingZ_eq_inv_mul_one_sub_cube_of_isRoot`, `matchingZ_eq_inv_cofactorRootLarge`,
  `admissibleMember_signs`, `admissibleMember_iff_roots`
* `quarticIntegral_eq_three_eighths_sum_log_sq`, `quarticIntegral_eq_split`,
  `collapse_log_identities`
* `arg_one_sub_forced_root`, `arg_one_sub_inv_forced_root`,
  `modulus_formula_of_admissibleMember`, `matchingCubic_isRoot_modulus_formula`,
  `admissibleMember_of_angle_lt`, `unique_admissible_radius`
* `main_evaluation_angle`, `main_evaluation`, `isAlgebraic_admissible_generators`,
  `admissibleMember_isPureValue`

## Source correspondence

* Section 2 (`sec:setup`): equation `eq:z`, Definition `def:admissible` (`main.tex:139-149`)
* Section 3 (`sec:proof`): equations `eq:landen-form`, `eq:split`, `eq:trisect`, Lemmas
  `lem:collapse`, `lem:angle`, `lem:modulus`, Theorem `thm:main`, Remark `rem:signs`
  (`main.tex:249-440`)
* Section 5 (`sec:boundary`): Definition `def:pure` applied to Theorem `thm:main`
  (`main.tex:591-599`)

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_19276

open Polynomial
open scoped Real

section FactorizationAndSigns

private lemma quartic_base_le (x : ℝ) : x * (1 - x) ^ 3 ≤ 27 / 256 := by
  have hsq : 0 ≤ (4 * x - 1) ^ 2 * ((4 * x - 5) ^ 2 + 2) := by positivity
  linarith

private lemma forcedRoot_conj (θ r : ℝ) :
    starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
  have h1 : starRingEnd ℂ ((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, h1]

/-- For any matching triple `(θ, r, z)` with `0 ≤ cofactorDisc θ r`, `fiberPolyC (z : ℂ)` factors
linearly over `ℂ` into `a`, `b`, and `r * exp (± i θ)`. -/
theorem fiberPolyC_factorization_of_nonneg {θ r z : ℝ}
    (hroot : (matchingCubic (kappa θ)).IsRoot r) (hz : z = matchingZ θ r)
    (hd : 0 ≤ cofactorDisc θ r) :
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    let ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    fiberPolyC (z : ℂ) =
      (X - C (a : ℂ)) * (X - C (b : ℂ)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ)) := by
  dsimp only
  have hprod : forcedFactorPoly θ r * cofactorPoly θ r = fiberPoly z :=
    forcedFactorPoly_mul_cofactorPoly hroot hz
  have hmap := congrArg (Polynomial.map Complex.ofRealHom) hprod
  rw [Polynomial.map_mul, fiberPoly_map_ofReal, forcedFactorPoly_map_ofReal,
    cofactorPoly_eq_mul_of_nonneg hd, Polynomial.map_mul] at hmap
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Complex.ofRealHom_eq_coe] at hmap
  rw [← hmap, forcedRoot_conj]
  ring

/-- Factorization of `fiberPolyC (z : ℂ)` for an admissible triple `AdmissibleMember θ r z`. -/
theorem admissibleMember_fiberPolyC_factorization {θ r z : ℝ}
    (h : AdmissibleMember θ r z) :
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    let ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    fiberPolyC (z : ℂ) =
      ∏ k : Fin 4, (X - C (![(a : ℂ), (b : ℂ), ρ, starRingEnd ℂ ρ] k)) := by
  rw [admissibleMember_iff] at h
  have hfac := fiberPolyC_factorization_of_nonneg h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1.le
  dsimp only at hfac ⊢
  rw [hfac, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Every root of `cofactorPoly θ r` is a root of `fiberPoly z` and hence satisfies
$z = (x (1 - x)^3)^{-1}$. -/
theorem matchingZ_eq_inv_mul_one_sub_cube_of_isRoot {θ r z x : ℝ}
    (hroot : (matchingCubic (kappa θ)).IsRoot r) (hz : z = matchingZ θ r)
    (hx : (cofactorPoly θ r).IsRoot x) :
    z = (x * (1 - x) ^ 3)⁻¹ := by
  have hprod := congrArg (fun p : ℝ[X] ↦ p.eval x) (forcedFactorPoly_mul_cofactorPoly hroot hz)
  rw [eval_mul, hx.eq_zero, mul_zero, fiberPoly_eval] at hprod
  have hEq : x * (1 - x) ^ 3 = z⁻¹ := by linear_combination hprod
  have hz' := congrArg Inv.inv hEq
  rw [inv_inv] at hz'
  exact hz'.symm

/-- Equation `eq:z` (`main.tex:139-141`) at `a = cofactorRootLarge θ r` and
`b = cofactorRootSmall θ r`. -/
theorem matchingZ_eq_inv_cofactorRootLarge {θ r z : ℝ}
    (hroot : (matchingCubic (kappa θ)).IsRoot r) (hz : z = matchingZ θ r)
    (hd : 0 ≤ cofactorDisc θ r) :
    z = (cofactorRootLarge θ r * (1 - cofactorRootLarge θ r) ^ 3)⁻¹ ∧
      z = (cofactorRootSmall θ r * (1 - cofactorRootSmall θ r) ^ 3)⁻¹ := by
  have hfac := cofactorPoly_eq_mul_of_nonneg hd
  have ha : (cofactorPoly θ r).IsRoot (cofactorRootLarge θ r) := by
    simp only [IsRoot.def, hfac, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hb : (cofactorPoly θ r).IsRoot (cofactorRootSmall θ r) := by
    simp only [IsRoot.def, hfac, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero]
  exact ⟨matchingZ_eq_inv_mul_one_sub_cube_of_isRoot hroot hz ha,
    matchingZ_eq_inv_mul_one_sub_cube_of_isRoot hroot hz hb⟩

/-- Automatic signs and Vieta relation for an admissible triple (`rem:signs`, `main.tex:418-440`,
and Table 1 caption): $z < 0$, $b < 0 < 1 < a$, $1 - 1/a > 0$, $1 - 1/b > 1$, and
$a |b| r^2 = -1/z$. -/
theorem admissibleMember_signs {θ r z : ℝ} (h : AdmissibleMember θ r z) :
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    z < 0 ∧ b < 0 ∧ 1 < a ∧ 0 < 1 - a⁻¹ ∧ 1 < 1 - b⁻¹ ∧ a * |b| * r ^ 2 = -z⁻¹ := by
  rw [admissibleMember_iff] at h
  rcases h with ⟨hθ0, hθπ, hr, hroot, hz, hd, hzc⟩
  set a := cofactorRootLarge θ r
  set b := cofactorRootSmall θ r
  have hP_ne : cofactorProd θ r ≠ 0 := cofactorProd_ne_zero_of_isRoot hθ0 hθπ hr hroot
  have hz_ne : z ≠ 0 := by
    rw [hz, matchingZ_def]
    exact inv_ne_zero (mul_ne_zero hP_ne (pow_ne_zero 2 hr.ne'))
  have hz_inv : z⁻¹ = a * (1 - a) ^ 3 := by
    have ha_eq := (matchingZ_eq_inv_cofactorRootLarge hroot hz hd.le).1
    have hinv := congrArg Inv.inv ha_eq
    simpa [inv_inv] using hinv
  have hz_lt : z < 0 := by
    by_contra hz_not
    have hz_pos : 0 < z := lt_of_le_of_ne (not_lt.mp hz_not) hz_ne.symm
    have hz_lt_crit : z < 256 / 27 := by rwa [abs_of_pos hz_pos] at hzc
    have h1 : 27 / 256 < z⁻¹ := by
      have hinv := inv_strictAnti₀ hz_pos hz_lt_crit
      norm_num at hinv
      exact hinv
    have h2 : a * (1 - a) ^ 3 ≤ 27 / 256 := quartic_base_le a
    linarith
  have hab : a * b = cofactorProd θ r := cofactorRootLarge_mul_cofactorRootSmall hd.le
  have hzinv_prod : a * b * r ^ 2 = z⁻¹ := by
    rw [hab, hz, matchingZ_def, inv_inv]
  have hab_neg : a * b < 0 := by
    have hzinv_neg : z⁻¹ < 0 := inv_lt_zero.mpr hz_lt
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    nlinarith
  have hba : b < a := cofactorRootSmall_lt_cofactorRootLarge hd
  have hb_neg : b < 0 := by
    by_contra hb_ge
    have hb0 : 0 ≤ b := not_lt.mp hb_ge
    have ha0 : 0 ≤ a := hb0.trans hba.le
    linarith [mul_nonneg ha0 hb0]
  have ha_pos : 0 < a := by nlinarith
  have ha_gt_one : 1 < a := by
    have hzinv_neg : a * (1 - a) ^ 3 < 0 := hz_inv ▸ inv_lt_zero.mpr hz_lt
    have hcube_neg : (1 - a) ^ 3 < 0 := by nlinarith
    have h1a_neg : 1 - a < 0 := by
      by_contra h1a_ge
      have : 0 ≤ (1 - a) ^ 3 := pow_nonneg (not_lt.mp h1a_ge) 3
      linarith
    linarith
  have h1a_inv : 0 < 1 - a⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]
    exact Or.inr ha_gt_one
  have h1b_inv : 1 < 1 - b⁻¹ := by
    have hb_inv_neg : b⁻¹ < 0 := inv_lt_zero.mpr hb_neg
    linarith
  have hvieta : a * |b| * r ^ 2 = -z⁻¹ := by
    rw [abs_of_neg hb_neg]
    linarith
  exact ⟨hz_lt, hb_neg, ha_gt_one, h1a_inv, h1b_inv, hvieta⟩

/-- Equivalence characterizing `AdmissibleMember θ r z` in terms of two distinct real roots of
`cofactorPoly θ r`, exactly two nonreal roots of `fiberPolyC (z : ℂ)`, and $|z| < 256 / 27$
(Definition `def:admissible`, `main.tex:144-149`). -/
theorem admissibleMember_iff_roots {θ r z : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hr : 0 < r) (hroot : (matchingCubic (kappa θ)).IsRoot r) (hz : z = matchingZ θ r) :
    AdmissibleMember θ r z ↔
      (∃ a b : ℝ, a ≠ b ∧ (cofactorPoly θ r).IsRoot a ∧ (cofactorPoly θ r).IsRoot b) ∧
        ((fiberPolyC (z : ℂ)).roots.filter (fun w : ℂ ↦ w.im ≠ 0)).card = 2 ∧
        |z| < 256 / 27 := by
  classical
  constructor
  · intro hadm
    rw [admissibleMember_iff] at hadm
    have hba := cofactorRootSmall_lt_cofactorRootLarge hadm.2.2.2.2.2.1
    have hfac := fiberPolyC_factorization_of_nonneg hroot hz hadm.2.2.2.2.2.1.le
    dsimp only at hfac
    set a := cofactorRootLarge θ r
    set b := cofactorRootSmall θ r
    set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have ha_root : (cofactorPoly θ r).IsRoot a := by
      dsimp [a]
      simp only [IsRoot.def, cofactorPoly_eq_mul_of_nonneg hadm.2.2.2.2.2.1.le, eval_mul,
        eval_sub, eval_X, eval_C, sub_self, zero_mul]
    have hb_root : (cofactorPoly θ r).IsRoot b := by
      dsimp [b]
      simp only [IsRoot.def, cofactorPoly_eq_mul_of_nonneg hadm.2.2.2.2.2.1.le, eval_mul,
        eval_sub, eval_X, eval_C, sub_self, mul_zero]
    have hne4 : (X - C (a : ℂ)) * (X - C (b : ℂ)) * (X - C ρ) *
        (X - C (starRingEnd ℂ ρ)) ≠ 0 := by
      have h1 : (X - C (a : ℂ)) ≠ 0 := X_sub_C_ne_zero _
      have h2 : (X - C (b : ℂ)) ≠ 0 := X_sub_C_ne_zero _
      have h3 : (X - C ρ) ≠ 0 := X_sub_C_ne_zero _
      have h4 : (X - C (starRingEnd ℂ ρ)) ≠ 0 := X_sub_C_ne_zero _
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
    have hroots : (fiberPolyC (z : ℂ)).roots =
        {(a : ℂ), (b : ℂ), ρ, starRingEnd ℂ ρ} := by
      rw [hfac]
      have h12 : (X - C (a : ℂ)) * (X - C (b : ℂ)) ≠ 0 :=
        mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
      have h123 : (X - C (a : ℂ)) * (X - C (b : ℂ)) * (X - C ρ) ≠ 0 :=
        mul_ne_zero h12 (X_sub_C_ne_zero _)
      rw [roots_mul hne4, roots_mul h123, roots_mul h12, roots_X_sub_C, roots_X_sub_C,
        roots_X_sub_C, roots_X_sub_C]
      ext w
      simp only [Multiset.count_add, Multiset.count_singleton, Multiset.insert_eq_cons,
        Multiset.count_cons]
      ring
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hρim : ρ.im = r * Real.sin θ := by
      dsimp [ρ]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    have hρ_ne : ρ.im ≠ 0 := by rw [hρim]; exact (mul_pos hr hsin).ne'
    have hcard : ((fiberPolyC (z : ℂ)).roots.filter (fun w : ℂ ↦ w.im ≠ 0)).card = 2 := by
      rw [hroots]
      have hfilt : ({(a : ℂ), (b : ℂ), ρ, starRingEnd ℂ ρ} : Multiset ℂ).filter
          (fun w : ℂ ↦ w.im ≠ 0) = {ρ, starRingEnd ℂ ρ} := by
        simp [hρ_ne]
      rw [hfilt]
      simp
    exact ⟨⟨a, b, hba.ne', ha_root, hb_root⟩, hcard, hadm.2.2.2.2.2.2⟩
  · rintro ⟨⟨a, b, hab_ne, ha, hb⟩, _, hzc⟩
    have hdisc_pos : 0 < cofactorDisc θ r := by
      rw [IsRoot.def, cofactorPoly_def] at ha hb
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X] at ha hb
      have hsub : (a - b) * (a + b - cofactorSum θ r) = 0 := by linear_combination ha - hb
      have hsum : a + b = cofactorSum θ r := by
        have := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hab_ne)
        linarith
      have hprod : a * b = cofactorProd θ r := by
        linear_combination -ha + a * hsum
      have hsq : cofactorDisc θ r = (a - b) ^ 2 := by
        rw [cofactorDisc_def, ← hsum, ← hprod]
        ring
      rw [hsq]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hab_ne)
    exact (admissibleMember_iff θ r z).mpr ⟨hθ0, hθπ, hr, hroot, hz, hdisc_pos, hzc⟩

end FactorizationAndSigns

section DilogarithmCollapseAndAngles

/-- Unconditional `eq:landen-form` (`main.tex:249-251`): for any nonzero $|z| < 256 / 27$ and
roots $\rho_k$ of `fiberPolyC (z : ℂ)`,
$\mathcal{I}(z) = \frac{3}{8} \sum_{k=0}^3 \log^2(1 - \rho_k^{-1})$. -/
theorem quarticIntegral_eq_three_eighths_sum_log_sq {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 256 / 27)
    {ρ : Fin 4 → ℂ} (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) :
    (quarticIntegral z : ℂ) =
      (3 / 8 : ℂ) * ∑ k : Fin 4, (Complex.log (1 - (ρ k)⁻¹)) ^ 2 :=
  quarticIntegral_eq_three_eighths_sum_log_sq_of_sym hz0 hz hρ
    (symmetric_weight_quarticIntegral hz)

/-- Splitting `eq:split` (`main.tex:274-278`) of `quarticIntegral z` for an admissible triple
$(\theta, r, z)$ into three logarithmic squares and the argument-squared term. -/
theorem quarticIntegral_eq_split {θ r z : ℝ} (h : AdmissibleMember θ r z) :
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    let ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    quarticIntegral z = (3 / 8 : ℝ) * (Real.log |1 - a⁻¹| ^ 2 + Real.log |1 - b⁻¹| ^ 2 +
      2 * Real.log ‖1 - ρ⁻¹‖ ^ 2 - 2 * Complex.arg (1 - ρ⁻¹) ^ 2) := by
  have hsigns := admissibleMember_signs h
  have hfac := admissibleMember_fiberPolyC_factorization h
  rw [admissibleMember_iff] at h
  dsimp only at hsigns hfac ⊢
  rcases hsigns with ⟨hz_lt, _, _, h1a_pos, h1b_gt_one, _⟩
  have h1b_pos : 0 < 1 - (cofactorRootSmall θ r)⁻¹ := by linarith
  have hlanden := quarticIntegral_eq_three_eighths_sum_log_sq hz_lt.ne h.2.2.2.2.2.2 hfac
  set a := cofactorRootLarge θ r
  set b := cofactorRootSmall θ r
  set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hρ_slit : 1 - ρ⁻¹ ∈ Complex.slitPlane := by
    simpa [Matrix.cons_val] using
      fiber_root_one_sub_inv_mem_slitPlane hz_lt.ne h.2.2.2.2.2.2 hfac 2
  have hconj_eq : 1 - (starRingEnd ℂ ρ)⁻¹ = starRingEnd ℂ (1 - ρ⁻¹) := by
    simp only [map_sub, map_one, map_inv₀]
  have hconj_log := log_sq_add_log_conj_sq hρ_slit
  rw [← hconj_eq] at hconj_log
  have ha_log : Complex.log (1 - (a : ℂ)⁻¹) = (Real.log |1 - a⁻¹| : ℂ) := by
    have hcoe : (1 : ℂ) - (a : ℂ)⁻¹ = ((1 - a⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [hcoe, ← Complex.ofReal_log h1a_pos.le, abs_of_pos h1a_pos]
  have hb_log : Complex.log (1 - (b : ℂ)⁻¹) = (Real.log |1 - b⁻¹| : ℂ) := by
    have hcoe : (1 : ℂ) - (b : ℂ)⁻¹ = ((1 - b⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [hcoe, ← Complex.ofReal_log h1b_pos.le, abs_of_pos h1b_pos]
  rw [Fin.sum_univ_four] at hlanden
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlanden
  rw [add_assoc _ _ ((Complex.log (1 - (starRingEnd ℂ ρ)⁻¹)) ^ 2), hconj_log, ha_log,
    hb_log] at hlanden
  have hrhs_coe :
      (3 / 8 : ℂ) * ((Real.log |1 - a⁻¹| : ℂ) ^ 2 + (Real.log |1 - b⁻¹| : ℂ) ^ 2 +
        ((2 * (Real.log ‖1 - ρ⁻¹‖ ^ 2 - Complex.arg (1 - ρ⁻¹) ^ 2) : ℝ) : ℂ)) =
        (((3 / 8 : ℝ) * (Real.log |1 - a⁻¹| ^ 2 + Real.log |1 - b⁻¹| ^ 2 +
          2 * Real.log ‖1 - ρ⁻¹‖ ^ 2 - 2 * Complex.arg (1 - ρ⁻¹) ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hrhs_coe] at hlanden
  exact Complex.ofReal_inj.mp hlanden

private lemma norm_sub_one_div_eq {ξ z : ℂ} (hξ : ξ * (1 - ξ) ^ 3 = z⁻¹)
    (hξ0 : ξ ≠ 0) (h1ξ : 1 - ξ ≠ 0) :
    3 * Real.log ‖1 - ξ⁻¹‖ = Real.log ‖z⁻¹‖ - 4 * Real.log ‖ξ‖ := by
  have hnorm : ‖ξ‖ * ‖1 - ξ‖ ^ 3 = ‖z⁻¹‖ := by
    have := congrArg norm hξ
    simpa only [norm_mul, norm_pow] using this
  have hξnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have h1ξnorm : 0 < ‖1 - ξ‖ := norm_pos_iff.mpr h1ξ
  have hlog_eq : Real.log ‖ξ‖ + 3 * Real.log ‖1 - ξ‖ = Real.log ‖z⁻¹‖ := by
    calc
      Real.log ‖ξ‖ + 3 * Real.log ‖1 - ξ‖
        = Real.log ‖ξ‖ + Real.log (‖1 - ξ‖ ^ 3) := by rw [Real.log_pow]; ring
      _ = Real.log (‖ξ‖ * ‖1 - ξ‖ ^ 3) :=
          (Real.log_mul hξnorm.ne' (pow_ne_zero 3 h1ξnorm.ne')).symm
      _ = Real.log ‖z⁻¹‖ := by rw [hnorm]
  have hdiv_norm : ‖1 - ξ⁻¹‖ = ‖1 - ξ‖ / ‖ξ‖ := by
    have h1 : 1 - ξ⁻¹ = (ξ - 1) / ξ := by field_simp [hξ0]
    rw [h1, norm_div, show ξ - 1 = -(1 - ξ) by ring, norm_neg]
  rw [hdiv_norm, Real.log_div h1ξnorm.ne' hξnorm.ne']
  linarith

/-- Three-generator collapse (Lemma `lem:collapse`, `main.tex:280-287`): expresses
$\ln|1 - a^{-1}|$, $\ln|1 - b^{-1}|$, and $\ln\|1 - \rho^{-1}\|$ linearly in terms of
$L_a = \ln|a|$, $L_b = \ln|b|$, and $L_r = \ln r$. -/
theorem collapse_log_identities {θ r z : ℝ} (h : AdmissibleMember θ r z) :
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    let ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let La := Real.log |a|
    let Lb := Real.log |b|
    let Lr := Real.log r
    Real.log |1 - a⁻¹| = (-3 * La + Lb + 2 * Lr) / 3 ∧
      Real.log |1 - b⁻¹| = (La - 3 * Lb + 2 * Lr) / 3 ∧
      Real.log ‖1 - ρ⁻¹‖ = (La + Lb - 2 * Lr) / 3 := by
  have hsigns := admissibleMember_signs h
  rcases hsigns with ⟨hz_lt, hb_neg, ha_gt_one, _, _, hvieta⟩
  rw [admissibleMember_iff] at h
  rcases h with ⟨_, _, hr_pos, hroot, hz, hd, _⟩
  set a := cofactorRootLarge θ r
  set b := cofactorRootSmall θ r
  set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have ha_pos : 0 < a := by linarith
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_neg.ne
  have h1a0 : (1 : ℂ) - (a : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h1b0 : (1 : ℂ) - (b : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) - (b : ℂ) = ((1 - b : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hρ_norm : ‖ρ‖ = r := by
    dsimp [ρ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      show (θ : ℂ) * Complex.I = ((θ : ℝ) : ℂ) * Complex.I by rfl,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.mp (by rw [hρ_norm]; exact hr_pos.ne')
  have hfac := fiberPolyC_factorization_of_nonneg hroot hz hd.le
  dsimp only at hfac
  have hρ_isRoot : (fiberPolyC (z : ℂ)).IsRoot ρ := by
    simp only [IsRoot.def, hfac, eval_mul, eval_sub, eval_X, eval_C]
    dsimp [ρ]
    ring
  have hρ_fiber : ρ * (1 - ρ) ^ 3 = (z : ℂ)⁻¹ := by
    rw [IsRoot.def, fiberPolyC_eval] at hρ_isRoot
    linear_combination -hρ_isRoot
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_lt.ne
  have h1ρ0 : 1 - ρ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 3 ≠ 0), mul_zero] at hρ_fiber
    exact inv_ne_zero hzC hρ_fiber.symm
  have hza_eq : (a : ℂ) * (1 - (a : ℂ)) ^ 3 = (z : ℂ)⁻¹ := by
    have := (matchingZ_eq_inv_cofactorRootLarge hroot hz hd.le).1
    have hinv := congrArg Inv.inv this
    rw [inv_inv] at hinv
    exact_mod_cast hinv.symm
  have hzb_eq : (b : ℂ) * (1 - (b : ℂ)) ^ 3 = (z : ℂ)⁻¹ := by
    have := (matchingZ_eq_inv_cofactorRootLarge hroot hz hd.le).2
    have hinv := congrArg Inv.inv this
    rw [inv_inv] at hinv
    exact_mod_cast hinv.symm
  have hznorm : ‖(z : ℂ)⁻¹‖ = |a| * |b| * r ^ 2 := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (inv_lt_zero.mpr hz_lt), ← hvieta, abs_of_pos ha_pos]
  have hlogz : Real.log ‖(z : ℂ)⁻¹‖ = Real.log |a| + Real.log |b| + 2 * Real.log r := by
    have haabs : |a| ≠ 0 := (abs_pos.mpr ha_pos.ne').ne'
    have hbabs : |b| ≠ 0 := (abs_pos.mpr hb_neg.ne).ne'
    rw [hznorm, Real.log_mul (mul_ne_zero haabs hbabs) (pow_ne_zero 2 hr_pos.ne'),
      Real.log_mul haabs hbabs, Real.log_pow]
    ring
  have ha_eq := norm_sub_one_div_eq hza_eq ha0 h1a0
  have hb_eq := norm_sub_one_div_eq hzb_eq hb0 h1b0
  have hρ_eq := norm_sub_one_div_eq hρ_fiber hρ0 h1ρ0
  have ha_norm : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hb_norm : ‖(b : ℂ)‖ = |b| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h1a_norm : ‖1 - (a : ℂ)⁻¹‖ = |1 - a⁻¹| := by
    rw [show 1 - (a : ℂ)⁻¹ = ((1 - a⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  have h1b_norm : ‖1 - (b : ℂ)⁻¹‖ = |1 - b⁻¹| := by
    rw [show 1 - (b : ℂ)⁻¹ = ((1 - b⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h1a_norm, hlogz, ha_norm] at ha_eq
  rw [h1b_norm, hlogz, hb_norm] at hb_eq
  rw [hlogz, hρ_norm] at hρ_eq
  dsimp only
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Angle trisection identity `eq:trisect` (`main.tex:332-334`): for an admissible triple
$(\theta, r, z)$, $\arg(1 - r e^{i\theta}) = -(\pi + \theta) / 3$. -/
theorem arg_one_sub_forced_root {θ r z : ℝ} (h : AdmissibleMember θ r z) :
    Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = -(Real.pi + θ) / 3 := by
  have hsigns := admissibleMember_signs h
  rcases hsigns with ⟨hz_lt, _, _, _, _, _⟩
  rw [admissibleMember_iff] at h
  rcases h with ⟨hθ0, hθπ, hr, hroot, hz, hd, _⟩
  set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hρim : ρ.im = r * Real.sin θ := by
    dsimp [ρ]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  have h1ρ_im : (1 - ρ).im < 0 := by
    rw [Complex.sub_im, Complex.one_im, zero_sub, hρim]
    linarith [mul_pos hr hsin]
  have h1ρ_ne : 1 - ρ ≠ 0 := fun h0 ↦ h1ρ_im.ne (by simp [h0])
  set φ : ℝ := Complex.arg (1 - ρ)
  have hφ_neg : φ < 0 := Complex.arg_neg_iff.mpr h1ρ_im
  have hφ_gt : -Real.pi < φ := Complex.neg_pi_lt_arg (1 - ρ)
  have hfac := fiberPolyC_factorization_of_nonneg hroot hz hd.le
  dsimp only at hfac
  have hρ_isRoot : (fiberPolyC (z : ℂ)).IsRoot ρ := by
    simp only [IsRoot.def, hfac, eval_mul, eval_sub, eval_X, eval_C]
    dsimp [ρ]
    ring
  have hρ_fiber : ρ * (1 - ρ) ^ 3 = (z : ℂ)⁻¹ := by
    rw [IsRoot.def, fiberPolyC_eval] at hρ_isRoot
    linear_combination -hρ_isRoot
  have h1ρ_polar : (‖1 - ρ‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = 1 - ρ :=
    Complex.norm_mul_exp_arg_mul_I (1 - ρ)
  have hprod_polar : ((r * ‖1 - ρ‖ ^ 3 : ℝ) : ℂ) *
      Complex.exp (((θ + 3 * φ : ℝ) : ℂ) * Complex.I) = ((z⁻¹ : ℝ) : ℂ) := by
    have hpow : (1 - ρ) ^ 3 =
        ((‖1 - ρ‖ ^ 3 : ℝ) : ℂ) * Complex.exp (((3 * φ : ℝ) : ℂ) * Complex.I) := by
      calc
        (1 - ρ) ^ 3 = ((‖1 - ρ‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ 3 := by
            rw [h1ρ_polar]
        _ = ((‖1 - ρ‖ ^ 3 : ℝ) : ℂ) * Complex.exp (((3 * φ : ℝ) : ℂ) * Complex.I) := by
            rw [mul_pow, ← Complex.exp_nat_mul]
            push_cast
            ring_nf
    calc
      ((r * ‖1 - ρ‖ ^ 3 : ℝ) : ℂ) * Complex.exp (((θ + 3 * φ : ℝ) : ℂ) * Complex.I)
        = ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (((‖1 - ρ‖ ^ 3 : ℝ) : ℂ) * Complex.exp (((3 * φ : ℝ) : ℂ) * Complex.I)) := by
          push_cast
          rw [add_mul, Complex.exp_add]
          ring
      _ = ρ * (1 - ρ) ^ 3 := by rw [← hpow]
      _ = ((z⁻¹ : ℝ) : ℂ) := by rw [hρ_fiber, Complex.ofReal_inv]
  have hs_pos : 0 < r * ‖1 - ρ‖ ^ 3 := mul_pos hr (pow_pos (norm_pos_iff.mpr h1ρ_ne) 3)
  have harg_eq : Complex.arg (Complex.exp (((θ + 3 * φ : ℝ) : ℂ) * Complex.I)) = Real.pi := by
    have h := congrArg Complex.arg hprod_polar
    rw [Complex.arg_real_mul _ hs_pos, Complex.arg_ofReal_of_neg (inv_lt_zero.mpr hz_lt)] at h
    exact h
  have hexp_eq : Complex.exp (((θ + 3 * φ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I
      (Complex.exp (((θ + 3 * φ : ℝ) : ℂ) * Complex.I))
    rw [show (((θ + 3 * φ : ℝ) : ℂ) * Complex.I) = ((θ + 3 * φ : ℝ) : ℂ) * Complex.I by rfl,
      Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul, harg_eq] at hpolar
    exact hpolar.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hk_im := congrArg Complex.im hk
  have htwo_pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I = (((2 * Real.pi : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [htwo_pi] at hk_im
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, zero_mul, add_zero] at hk_im
  have hk_lt : k < 0 := by
    have : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hk_gt : -2 < k := by
    have : (-2 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hk_val : k = -1 := by omega
  subst hk_val
  push_cast at hk_im
  linarith

/-- Logarithmic angle formula and $\pi^2$-term identity (Lemma `lem:angle`, `main.tex:314-321`):
for an admissible triple $(\theta, r, z)$, $\arg(1 - \rho^{-1}) = \tfrac{2}{3}(\pi - 2\theta)$,
and for $\theta = j\pi/N$,
$-\tfrac{3}{4} \arg^2(1 - \rho^{-1}) = -\tfrac{1}{3}(1 - 2j/N)^2 \pi^2$. -/
theorem arg_one_sub_inv_forced_root {θ r z : ℝ} (h : AdmissibleMember θ r z) :
    let ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    Complex.arg (1 - ρ⁻¹) = 2 / 3 * (Real.pi - 2 * θ) ∧
      (∀ (j N : ℕ), θ = (j : ℝ) * Real.pi / (N : ℝ) →
        -(3 / 8 : ℝ) * (2 * Complex.arg (1 - ρ⁻¹) ^ 2) =
          -(1 / 3 : ℝ) * (1 - 2 * (j : ℝ) / (N : ℝ)) ^ 2 * Real.pi ^ 2) := by
  have htrisect := arg_one_sub_forced_root h
  rw [admissibleMember_iff] at h
  rcases h with ⟨hθ0, hθπ, hr, _, _, _, _⟩
  set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hρim : 0 < ρ.im := by
    dsimp [ρ]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    exact mul_pos hr hsin
  have hρ0 : ρ ≠ 0 := fun h0 ↦ hρim.ne' (by simp [h0])
  have h1ρ_im : (1 - ρ).im < 0 := by
    rw [Complex.sub_im, Complex.one_im, zero_sub]
    linarith
  have hneg1ρ_im : 0 < (-(1 - ρ)).im := by
    rw [Complex.neg_im]
    linarith
  have hdiv : 1 - ρ⁻¹ = -(1 - ρ) / ρ := by field_simp [hρ0]; ring
  have harg_ρ : Complex.arg ρ = θ := by
    dsimp [ρ]
    rw [show (θ : ℂ) * Complex.I = ((θ : ℝ) : ℂ) * Complex.I by rfl, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith, hθπ.le⟩
  have harg_inv : Complex.arg (1 - ρ⁻¹) = 2 / 3 * (Real.pi - 2 * θ) := by
    rw [hdiv, Complex.arg_div_of_im_pos hneg1ρ_im hρim,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg h1ρ_im, htrisect, harg_ρ]
    ring
  refine ⟨harg_inv, fun j N hθ ↦ ?_⟩
  rw [harg_inv, hθ]
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hθ
    linarith
  field_simp [hN0]
  ring

/-- Closed-form modulus and half-angle bound (Lemma `lem:modulus` and Remark,
`main.tex:368-396`): any admissible triple satisfies $\theta < \pi / 2$ and
$r = \sin((\pi + \theta) / 3) / \sin((\pi + 4\theta) / 3)$. -/
theorem modulus_formula_of_admissibleMember {θ r z : ℝ} (h : AdmissibleMember θ r z) :
    θ < Real.pi / 2 ∧
      r = Real.sin ((Real.pi + θ) / 3) / Real.sin ((Real.pi + 4 * θ) / 3) := by
  have htrisect := arg_one_sub_forced_root h
  rw [admissibleMember_iff] at h
  rcases h with ⟨hθ0, hθπ, hr, _, _, _, _⟩
  set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  set s : ℝ := ‖1 - ρ‖
  set φ : ℝ := (Real.pi + θ) / 3
  have h1ρ_polar : 1 - ρ = (s : ℂ) * Complex.exp ((-(φ : ℝ) : ℂ) * Complex.I) := by
    have hp := (Complex.norm_mul_exp_arg_mul_I (1 - ρ)).symm
    rw [htrisect] at hp
    refine hp.trans ?_
    congr 2
    dsimp [φ]
    push_cast
    ring
  have hρ_polar : ρ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl
  have hsum : ρ + (1 - ρ) = 1 := by ring
  rw [hρ_polar, h1ρ_polar] at hsum
  have hsum_re := congrArg Complex.re hsum
  have hsum_im := congrArg Complex.im hsum
  have hre : r * Real.cos θ + s * Real.cos φ = 1 := by
    rw [Complex.add_re, Complex.one_re,
      show (-(φ : ℝ) : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring] at hsum_re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg] at hsum_re
    exact hsum_re
  have him : r * Real.sin θ - s * Real.sin φ = 0 := by
    rw [Complex.add_im, Complex.one_im,
      show (-(φ : ℝ) : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring] at hsum_im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg] at hsum_im
    linarith
  have hsin_eq : r * Real.sin ((Real.pi + 4 * θ) / 3) = Real.sin φ := by
    have hmul : (r * Real.cos θ + s * Real.cos φ) * Real.sin φ = Real.sin φ := by
      rw [hre, one_mul]
    have hadd : Real.sin ((Real.pi + 4 * θ) / 3) =
        Real.sin θ * Real.cos φ + Real.cos θ * Real.sin φ := by
      rw [show (Real.pi + 4 * θ) / 3 = θ + φ by dsimp [φ]; ring, Real.sin_add]
    have hs : s * Real.sin φ = r * Real.sin θ := by linarith
    calc
      r * Real.sin ((Real.pi + 4 * θ) / 3)
        = r * Real.cos θ * Real.sin φ + (r * Real.sin θ) * Real.cos φ := by rw [hadd]; ring
      _ = r * Real.cos θ * Real.sin φ + (s * Real.sin φ) * Real.cos φ := by rw [hs]
      _ = (r * Real.cos θ + s * Real.cos φ) * Real.sin φ := by ring
      _ = Real.sin φ := hmul
  have hsinφ_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [φ]; linarith [Real.pi_pos])
      (by dsimp [φ]; linarith)
  have hsinψ_pos : 0 < Real.sin ((Real.pi + 4 * θ) / 3) := by
    by_contra hle
    have : r * Real.sin ((Real.pi + 4 * θ) / 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hle)
    linarith
  have hθ_lt : θ < Real.pi / 2 := by
    by_contra hge
    have hpi_le : Real.pi ≤ (Real.pi + 4 * θ) / 3 := by linarith [not_lt.mp hge]
    have hle_two : (Real.pi + 4 * θ) / 3 ≤ 2 * Real.pi := by linarith
    have hnonneg : 0 ≤ Real.sin ((Real.pi + 4 * θ) / 3 - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hnonneg
    linarith
  have hr_eq : r = Real.sin φ / Real.sin ((Real.pi + 4 * θ) / 3) :=
    eq_div_of_mul_eq hsinψ_pos.ne' hsin_eq
  exact ⟨hθ_lt, hr_eq⟩

/-- Converse construction for Lemma `lem:modulus` (`main.tex:368-373`): for any
$\theta \in (0, \pi / 2)$, the closed-form value
$r = \sin((\pi + \theta)/3) / \sin((\pi + 4\theta)/3)$ is positive, solves the matching cubic,
and satisfies $z < 0$, $P < 0$, and $S^2 - 4P > 0$. -/
theorem matchingCubic_isRoot_modulus_formula {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2) :
    let r := Real.sin ((Real.pi + θ) / 3) / Real.sin ((Real.pi + 4 * θ) / 3)
    0 < r ∧ (matchingCubic (kappa θ)).IsRoot r ∧ matchingZ θ r < 0 ∧
      cofactorProd θ r < 0 ∧ 0 < cofactorDisc θ r := by
  dsimp only
  set φ : ℝ := (Real.pi + θ) / 3
  set ψ : ℝ := (Real.pi + 4 * θ) / 3
  set r : ℝ := Real.sin φ / Real.sin ψ
  set s : ℝ := Real.sin θ / Real.sin ψ
  have hsinφ : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [φ]; linarith [Real.pi_pos])
      (by dsimp [φ]; linarith [Real.pi_pos])
  have hsinψ : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [ψ]; linarith [Real.pi_pos])
      (by dsimp [ψ]; linarith [Real.pi_pos])
  have hsinθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hr : 0 < r := div_pos hsinφ hsinψ
  have hs : 0 < s := div_pos hsinθ hsinψ
  set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have h1ρ : 1 - ρ = (s : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) := by
    rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · dsimp [ρ]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have hadd : Real.sin ψ = Real.sin φ * Real.cos θ + Real.cos φ * Real.sin θ := by
        rw [show ψ = φ + θ by dsimp [φ, ψ]; ring, Real.sin_add]
      dsimp [r, s]
      field_simp [hsinψ.ne']
      linarith
    · dsimp [ρ]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      dsimp [r, s]
      ring
  set z₀ : ℝ := -(r * s ^ 3)⁻¹
  have hz₀_neg : z₀ < 0 := by
    dsimp [z₀]
    have hpos : 0 < r * s ^ 3 := mul_pos hr (pow_pos hs 3)
    linarith [inv_pos.mpr hpos]
  have hρ_fiber : ρ * (1 - ρ) ^ 3 = ((z₀⁻¹ : ℝ) : ℂ) := by
    have hzinv : z₀⁻¹ = -(r * s ^ 3) := by dsimp [z₀]; rw [inv_neg, inv_inv]
    rw [hzinv, h1ρ, mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp ((3 : ℕ) * (-(φ : ℂ) * Complex.I)) = -1 := by
      rw [← Complex.exp_add]
      have harg : (θ : ℂ) * Complex.I + (3 : ℕ) * (-(φ : ℂ) * Complex.I) =
          -((Real.pi : ℂ) * Complex.I) := by
        dsimp [φ]
        push_cast
        ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    calc
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          ((s : ℂ) ^ 3 * Complex.exp ((3 : ℕ) * (-(φ : ℂ) * Complex.I)))
        = (r : ℂ) * (s : ℂ) ^ 3 * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp ((3 : ℕ) * (-(φ : ℂ) * Complex.I))) := by ring
      _ = (r : ℂ) * (s : ℂ) ^ 3 * (-1) := by rw [hexp]
      _ = ((-(r * s ^ 3) : ℝ) : ℂ) := by push_cast; ring
  have hfib_eval : (fiberPolyC (z₀ : ℂ)).eval ρ = 0 := by
    rw [fiberPolyC_eval]
    have h1 : ρ ^ 4 - 3 * ρ ^ 3 + 3 * ρ ^ 2 - ρ + ((z₀ : ℂ))⁻¹ =
        (z₀ : ℂ)⁻¹ - ρ * (1 - ρ) ^ 3 := by ring
    rw [h1, hρ_fiber, ← Complex.ofReal_inv, sub_self]
  have hfor_eval : ((forcedFactorPoly θ r).map Complex.ofRealHom).eval ρ = 0 := by
    rw [forcedFactorPoly_map_ofReal, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hpoly_rem : fiberPoly z₀ - forcedFactorPoly θ r * cofactorPoly θ r =
      C ((matchingCubic (kappa θ)).eval r) * X + C (z₀⁻¹ - r ^ 2 * cofactorProd θ r) := by
    rw [fiberPoly_def, forcedFactorPoly_def, cofactorPoly_def, matchingCubic_eval_eq,
      cofactorSum_def, cofactorProd_def]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hrem_eval := congrArg (fun p : ℝ[X] ↦ (p.map Complex.ofRealHom).eval ρ) hpoly_rem
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_X, eval_sub, eval_mul, eval_add, eval_C, eval_X, fiberPoly_map_ofReal,
    hfib_eval, hfor_eval, zero_mul, sub_zero, Complex.ofRealHom_eq_coe] at hrem_eval
  have hρim : ρ.im = r * Real.sin θ := by
    dsimp [ρ]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  have hρim_pos : 0 < ρ.im := by rw [hρim]; exact mul_pos hr hsinθ
  have him_zero := congrArg Complex.im hrem_eval.symm
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at him_zero
  have hroot : (matchingCubic (kappa θ)).IsRoot r := by
    rw [IsRoot.def]
    exact (mul_eq_zero.mp him_zero).resolve_right hρim_pos.ne'
  have hre_zero := congrArg Complex.re hrem_eval.symm
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re] at hre_zero
  rw [hroot.eq_zero, zero_mul, zero_add] at hre_zero
  have hz_eq : z₀ = matchingZ θ r := by
    have hinv : z₀⁻¹ = cofactorProd θ r * r ^ 2 := by linarith
    have h2 := congrArg Inv.inv hinv
    rw [inv_inv] at h2
    rw [matchingZ_def, ← h2]
  have hz_lt : matchingZ θ r < 0 := hz_eq ▸ hz₀_neg
  have hP_neg : cofactorProd θ r < 0 := by
    have hinv : cofactorProd θ r * r ^ 2 = z₀⁻¹ := by linarith
    have hzinv_neg : z₀⁻¹ < 0 := inv_lt_zero.mpr hz₀_neg
    nlinarith [sq_pos_of_pos hr]
  have hdisc : 0 < cofactorDisc θ r := by
    rw [cofactorDisc_def]
    nlinarith [sq_nonneg (cofactorSum θ r)]
  exact ⟨hr, hroot, hz_lt, hP_neg, hdisc⟩

/-- Sufficient condition for `AdmissibleMember` at $\theta \in (0, \pi / 2)$: using the
closed-form radius of Lemma `lem:modulus` (`main.tex:368-373`), only $|z| < 256 / 27$ remains
to be verified. -/
theorem admissibleMember_of_angle_lt {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2)
    (hzc : |matchingZ θ (Real.sin ((Real.pi + θ) / 3) /
      Real.sin ((Real.pi + 4 * θ) / 3))| < 256 / 27) :
    let r := Real.sin ((Real.pi + θ) / 3) / Real.sin ((Real.pi + 4 * θ) / 3)
    AdmissibleMember θ r (matchingZ θ r) := by
  obtain ⟨hr, hroot, _, _, hdisc⟩ := matchingCubic_isRoot_modulus_formula hθ0 hθ2
  exact (admissibleMember_iff θ _ _).mpr
    ⟨hθ0, by linarith [Real.pi_pos], hr, hroot, rfl, hdisc, hzc⟩

/-- Uniqueness of the admissible branch at any fixed angle $\theta$. -/
theorem unique_admissible_radius {θ r₁ z₁ r₂ z₂ : ℝ}
    (h₁ : AdmissibleMember θ r₁ z₁) (h₂ : AdmissibleMember θ r₂ z₂) :
    r₁ = r₂ ∧ z₁ = z₂ := by
  have hr₁ := (modulus_formula_of_admissibleMember h₁).2
  have hr₂ := (modulus_formula_of_admissibleMember h₂).2
  have hr : r₁ = r₂ := hr₁.trans hr₂.symm
  rw [admissibleMember_iff] at h₁ h₂
  refine ⟨hr, ?_⟩
  rw [h₁.2.2.2.2.1, h₂.2.2.2.2.1, hr]

end DilogarithmCollapseAndAngles

section MainEvaluationAndPurity

/-- General-angle form of Theorem `thm:main` (`main.tex:400-416`): for any admissible triple
$(\theta, r, z)$, both `hypergeom5F4 z` and `quarticIntegral z` equal
$-\tfrac{1}{3}(\pi - 2\theta)^2 + Q(\ln a, \ln|b|, \ln r)$. -/
theorem main_evaluation_angle {θ r z : ℝ} (h : AdmissibleMember θ r z) :
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    hypergeom5F4 z = -(1 / 3 : ℝ) * (Real.pi - 2 * θ) ^ 2 +
      quadForm (Real.log a) (Real.log |b|) (Real.log r) ∧
      quarticIntegral z = hypergeom5F4 z := by
  have hsigns := admissibleMember_signs h
  rcases hsigns with ⟨_, _, ha_gt_one, _, _, _⟩
  have ha_pos : 0 < cofactorRootLarge θ r := by linarith
  have hsplit := quarticIntegral_eq_split h
  have hcol := collapse_log_identities h
  have hang := arg_one_sub_inv_forced_root h
  have hzc : |z| < 256 / 27 := ((admissibleMember_iff θ r z).mp h).2.2.2.2.2.2
  have h5F4 : quarticIntegral z = hypergeom5F4 z := quarticIntegral_eq_hypergeom5F4 hzc
  dsimp only at hsplit hcol hang ⊢
  rw [abs_of_pos ha_pos] at hcol
  rcases hcol with ⟨hLa, hLb, hLρ⟩
  have hQ := quadForm_eq_collapse_sum (Real.log (cofactorRootLarge θ r))
    (Real.log |cofactorRootSmall θ r|) (Real.log r)
  have hlog_sq :
      (3 / 8 : ℝ) * (Real.log |1 - (cofactorRootLarge θ r)⁻¹| ^ 2 +
        Real.log |1 - (cofactorRootSmall θ r)⁻¹| ^ 2 +
        2 * Real.log ‖1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹‖ ^ 2) =
        quadForm (Real.log (cofactorRootLarge θ r)) (Real.log |cofactorRootSmall θ r|)
          (Real.log r) := by
    rw [hLa, hLb, hLρ]
    exact hQ
  have hpi_sq :
      -(3 / 8 : ℝ) * (2 * Complex.arg (1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ 2) =
        -(1 / 3 : ℝ) * (Real.pi - 2 * θ) ^ 2 := by
    rw [hang.1]
    ring
  rw [← h5F4, hsplit]
  refine ⟨by linarith, rfl⟩

/-- Main evaluation theorem (`thm:main`, `main.tex:400-416`): for any rational angle
$\theta = j\pi / N$ with an admissible branch `(θ, r, z)`, necessarily $2j < N$, $z < 0$,
$b < 0 < a$, the four fiber roots are $a, b, r e^{\pm i\theta}$,
$r = \sin((\pi+\theta)/3) / \sin((\pi+4\theta)/3)$, and
$-\tfrac{z}{4}\,{}_5F_4(1,1,1,\tfrac{4}{3},\tfrac{5}{3};
\tfrac{5}{4},\tfrac{3}{2},\tfrac{7}{4},2 \mid \tfrac{27z}{256})$ equals
$-\tfrac{1}{3}(1 - 2j/N)^2 \pi^2 + Q(\ln a, \ln|b|, \ln r)$. -/
theorem main_evaluation {j N : ℕ} {r z : ℝ}
    (h : AdmissibleMember ((j : ℝ) * Real.pi / (N : ℝ)) r z) :
    let θ := (j : ℝ) * Real.pi / (N : ℝ)
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    let ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    r = Real.sin ((Real.pi + θ) / 3) / Real.sin ((Real.pi + 4 * θ) / 3) ∧
      2 * j < N ∧
      z < 0 ∧ b < 0 ∧ 0 < a ∧
      fiberPolyC (z : ℂ) = (X - C (a : ℂ)) * (X - C (b : ℂ)) *
        (X - C ρ) * (X - C (starRingEnd ℂ ρ)) ∧
      hypergeom5F4 z = -(1 / 3 : ℝ) * (1 - 2 * (j : ℝ) / (N : ℝ)) ^ 2 * Real.pi ^ 2 +
        (1 / 2 : ℝ) * Real.log a ^ 2 + (1 / 2 : ℝ) * Real.log |b| ^ 2 +
        (2 / 3 : ℝ) * Real.log r ^ 2 - (1 / 3 : ℝ) * Real.log a * Real.log |b| -
        (2 / 3 : ℝ) * Real.log r * (Real.log a + Real.log |b|) ∧
      quarticIntegral z = hypergeom5F4 z := by
  have hadm := (admissibleMember_iff _ _ _).mp h
  have hθ0 : 0 < (j : ℝ) * Real.pi / (N : ℝ) := hadm.1
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    by_contra hle
    have hNzero : N = 0 := by
      have : (N : ℝ) ≤ 0 := not_lt.mp hle
      have : N ≤ 0 := by exact_mod_cast this
      omega
    rw [hNzero, Nat.cast_zero, div_zero] at hθ0
    exact lt_irrefl 0 hθ0
  have hmod := modulus_formula_of_admissibleMember h
  have hjN : 2 * j < N := by
    have hmul : (j : ℝ) * Real.pi / (N : ℝ) < Real.pi / 2 := hmod.1
    have h2 : 2 * ((j : ℝ) * Real.pi) < Real.pi * (N : ℝ) := by
      rw [div_lt_div_iff₀ hN0 (by norm_num : (0 : ℝ) < 2)] at hmul
      linarith
    have hreal : (2 * j : ℝ) < (N : ℝ) := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hreal
  have hsigns := admissibleMember_signs h
  have hfac := fiberPolyC_factorization_of_nonneg hadm.2.2.2.1 hadm.2.2.2.2.1 hadm.2.2.2.2.2.1.le
  have heval := main_evaluation_angle h
  dsimp only at hsigns hfac heval ⊢
  rcases hsigns with ⟨hz_lt, hb_neg, ha_gt_one, _, _, _⟩
  have hquad := quadForm_eq_main_rhs
    (Real.log (cofactorRootLarge ((j : ℝ) * Real.pi / (N : ℝ)) r))
    (Real.log |cofactorRootSmall ((j : ℝ) * Real.pi / (N : ℝ)) r|) (Real.log r)
  have hpi : -(1 / 3 : ℝ) * (Real.pi - 2 * ((j : ℝ) * Real.pi / (N : ℝ))) ^ 2 =
      -(1 / 3 : ℝ) * (1 - 2 * (j : ℝ) / (N : ℝ)) ^ 2 * Real.pi ^ 2 := by
    field_simp [hN0.ne']
  refine ⟨hmod.2, hjN, hz_lt, hb_neg, by linarith, hfac, ?_, heval.2⟩
  rw [heval.1, hpi, hquad]
  ring

private lemma mem_algebraicClosure_of_isRoot_quadratic {S B : ℝ}
    (hS : S ∈ Subalgebra.algebraicClosure ℚ ℝ) (hB : B ∈ Subalgebra.algebraicClosure ℚ ℝ)
    {x : ℝ} (hx : x ^ 2 - S * x + B = 0) :
    IsAlgebraic ℚ x := by
  let K := Subalgebra.algebraicClosure ℚ ℝ
  let q : K[X] := X ^ 2 - C ⟨S, hS⟩ * X + C ⟨B, hB⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    have hlead : q.coeff 2 = 0 := by rw [h0, coeff_zero]
    have hcoeff : q.coeff 2 = 1 := by
      simp only [q, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    rw [hcoeff] at hlead
    exact one_ne_zero hlead
  have haeval : aeval x q = 0 := by
    simp only [q, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C]
    change x ^ 2 - S * x + B = 0
    exact hx
  exact IsAlgebraic.restrictScalars ℚ ⟨q, hq_ne, haeval⟩

/-- Algebraicity of the parameters `a`, `|b|`, `r`, and `z` for any admissible rational-angle
member (`θ = j * π / N`). -/
theorem isAlgebraic_admissible_generators {j N : ℕ} {r z : ℝ}
    (h : AdmissibleMember ((j : ℝ) * Real.pi / (N : ℝ)) r z) :
    let θ := (j : ℝ) * Real.pi / (N : ℝ)
    IsAlgebraic ℚ (cofactorRootLarge θ r) ∧
      IsAlgebraic ℚ |cofactorRootSmall θ r| ∧
      IsAlgebraic ℚ r ∧
      IsAlgebraic ℚ z := by
  have hadm := (admissibleMember_iff _ _ _).mp h
  dsimp only
  set θ : ℝ := (j : ℝ) * Real.pi / (N : ℝ)
  have hcos_algZ : IsAlgebraic ℤ (Real.cos θ) := by
    have hq : θ = ((j : ℚ) / (N : ℚ) : ℚ) * Real.pi := by
      dsimp [θ]
      push_cast
      ring
    rw [hq]
    exact Real.isAlgebraic_cos_rat_mul_pi ((j : ℚ) / (N : ℚ))
  have hcos_alg : IsAlgebraic ℚ (Real.cos θ) := hcos_algZ.extendScalars Int.cast_injective
  have hκ_alg : IsAlgebraic ℚ (kappa θ) := by
    rw [kappa_def]
    exact (isAlgebraic_ratCast ℚ 2).mul hcos_alg
  let K := Subalgebra.algebraicClosure ℚ ℝ
  have hκK : kappa θ ∈ K := hκ_alg
  have hc3 : kappa θ ^ 3 - 2 * kappa θ ∈ K :=
    K.sub_mem (K.pow_mem hκK 3) (K.mul_mem (K.natCast_mem 2) hκK)
  have hc2 : 3 * (1 - kappa θ ^ 2) ∈ K :=
    K.mul_mem (K.natCast_mem 3) (K.sub_mem (K.one_mem) (K.pow_mem hκK 2))
  have hc1 : 3 * kappa θ ∈ K := K.mul_mem (K.natCast_mem 3) hκK
  let q : K[X] := C ⟨_, hc3⟩ * X ^ 3 + C ⟨_, hc2⟩ * X ^ 2 + C ⟨_, hc1⟩ * X - 1
  have hq_ne : q ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : K[X] ↦ p.eval 0) h0
    simp [q] at hev
  have hr_aeval : aeval r q = 0 := by
    have hev := hadm.2.2.2.1
    rw [IsRoot.def, matchingCubic_eval] at hev
    simp only [q, map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, map_one]
    exact hev
  have hr_alg : IsAlgebraic ℚ r := IsAlgebraic.restrictScalars ℚ ⟨q, hq_ne, hr_aeval⟩
  have hrK : r ∈ K := hr_alg
  have hSK : cofactorSum θ r ∈ K := by
    rw [cofactorSum_def]
    exact K.sub_mem (K.natCast_mem 3) (K.mul_mem hκK hrK)
  have hPK : cofactorProd θ r ∈ K := by
    rw [cofactorProd_def]
    exact K.add_mem (K.sub_mem (K.sub_mem (K.natCast_mem 3) (K.pow_mem hrK 2))
      (K.mul_mem (K.mul_mem (K.natCast_mem 3) hκK) hrK))
      (K.mul_mem (K.pow_mem hκK 2) (K.pow_mem hrK 2))
  have ha_eval : cofactorRootLarge θ r ^ 2 - cofactorSum θ r * cofactorRootLarge θ r +
      cofactorProd θ r = 0 := by
    have hfac := congrArg (fun p : ℝ[X] ↦ p.eval (cofactorRootLarge θ r))
      (cofactorPoly_eq_mul_of_nonneg hadm.2.2.2.2.2.1.le)
    rw [cofactorPoly_def] at hfac
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, sub_self, zero_mul] at hfac
    exact hfac
  have hb_eval : cofactorRootSmall θ r ^ 2 - cofactorSum θ r * cofactorRootSmall θ r +
      cofactorProd θ r = 0 := by
    have hfac := congrArg (fun p : ℝ[X] ↦ p.eval (cofactorRootSmall θ r))
      (cofactorPoly_eq_mul_of_nonneg hadm.2.2.2.2.2.1.le)
    rw [cofactorPoly_def] at hfac
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, sub_self, mul_zero] at hfac
    exact hfac
  have ha_alg : IsAlgebraic ℚ (cofactorRootLarge θ r) :=
    mem_algebraicClosure_of_isRoot_quadratic hSK hPK ha_eval
  have hb_alg : IsAlgebraic ℚ (cofactorRootSmall θ r) :=
    mem_algebraicClosure_of_isRoot_quadratic hSK hPK hb_eval
  have hsigns := admissibleMember_signs h
  have habs_b_alg : IsAlgebraic ℚ |cofactorRootSmall θ r| := by
    rw [abs_of_neg hsigns.2.1]
    exact hb_alg.neg
  have hz_alg : IsAlgebraic ℚ z := by
    rw [hadm.2.2.2.2.1, matchingZ_def]
    exact (hPK.mul (K.pow_mem hrK 2)).inv
  exact ⟨ha_alg, habs_b_alg, hr_alg, hz_alg⟩

/-- Purity corollary (Definition `def:pure`, `main.tex:591-599`, applied to Theorem `thm:main`):
every admissible rational-angle member yields a `IsPureValue` evaluation of `hypergeom5F4 z` and
`quarticIntegral z`, generated by the three positive real algebraic numbers $\{a, |b|, r\}$. -/
theorem admissibleMember_isPureValue {j N : ℕ} {r z : ℝ}
    (h : AdmissibleMember ((j : ℝ) * Real.pi / (N : ℝ)) r z) :
    IsPureValue (hypergeom5F4 z) ∧ IsPureValue (quarticIntegral z) := by
  have hadm := (admissibleMember_iff _ _ _).mp h
  have heval := main_evaluation h
  have halg := isAlgebraic_admissible_generators h
  have hsigns := admissibleMember_signs h
  set θ : ℝ := (j : ℝ) * Real.pi / (N : ℝ)
  set a : ℝ := cofactorRootLarge θ r
  set b : ℝ := cofactorRootSmall θ r
  set c : ℚ := -(1 / 3 : ℚ) * (1 - 2 * (j : ℚ) / (N : ℚ)) ^ 2
  let α : Fin 3 → ℝ := ![a, |b|, r]
  let coeff : Fin 3 → Fin 3 → ℚ :=
    ![![1 / 2, -1 / 3, -2 / 3], ![0, 1 / 2, -2 / 3], ![0, 0, 2 / 3]]
  have hpos_alg : ∀ i : Fin 3, 0 < α i ∧ IsAlgebraic ℚ (α i) := by
    intro i
    fin_cases i
    · refine ⟨?_, by simpa [α] using halg.1⟩
      simpa [α] using (show 0 < a by linarith [hsigns.2.2.1])
    · refine ⟨?_, by simpa [α] using halg.2.1⟩
      simpa [α] using abs_pos.mpr hsigns.2.1.ne
    · refine ⟨?_, by simpa [α] using halg.2.2.1⟩
      simpa [α] using hadm.2.2.1
  have hsum_eq :
      ∑ i : Fin 3, ∑ k : Fin 3,
          (if i ≤ k then (coeff i k : ℝ) * Real.log (α i) * Real.log (α k) else 0) =
        (1 / 2 : ℝ) * Real.log a ^ 2 + (1 / 2 : ℝ) * Real.log |b| ^ 2 +
          (2 / 3 : ℝ) * Real.log r ^ 2 - (1 / 3 : ℝ) * Real.log a * Real.log |b| -
          (2 / 3 : ℝ) * Real.log r * (Real.log a + Real.log |b|) := by
    simp only [Fin.sum_univ_three, α, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num [Fin.le_def]
    ring
  have hpure5F4 : IsPureValue (hypergeom5F4 z) := by
    rw [isPureValue_iff]
    refine ⟨c, 3, α, coeff, hpos_alg, ?_⟩
    rw [heval.2.2.2.2.2.2.1, hsum_eq]
    have hc_cast : (c : ℝ) = -(1 / 3 : ℝ) * (1 - 2 * (j : ℝ) / (N : ℝ)) ^ 2 := by
      dsimp [c]
      push_cast
      ring
    rw [hc_cast]
    ring
  rw [← heval.2.2.2.2.2.2.2] at hpure5F4 ⊢
  exact ⟨hpure5F4, hpure5F4⟩

end MainEvaluationAndPurity

end Papers.arxiv_2608_19276
