module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15827.LinearReversibility
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Affine Reversibility Counterexamples for `arXiv:2601.15827v2`

This module provides `sorry`-free Lean 4 counterexamples and universal refutation witnesses for
Section 6 (`\label{5sr}` and `\label{revtoraut}`) of `main.tex`
(`arXiv:2601.15827v2`), proved with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- For fixed `A = [[1, 2], [0, 1]]`, `R = [[-1, 1], [0, 1]]`, and `a = (0, 1/2)`,
  `(AR + I)a ∈ Im(A - I)` holds yet no involutory lift `(R, r)` reverses `(A, a)`
  (`fixed_tau_strong_rev_counterexample`).
- For `A = matRefl`, `a = (1/4, 0)` is strongly reversible in `AffTorus`, yet `R = 1` violates
  `(AR + I)a ∈ Im(A - I)` (`any_tau_strong_rev_counterexample`, `not_5sr_fixed_tau_literal`,
  `not_5sr_any_tau_literal`).
- `A = [[2, 5], [7, 18]]` (`det = 1`, `tr = 20`, `|c(A)| = 400 > 4`) is determinant-one
  hyperbolic and non-reversible in `GL (Fin 2) ℤ` and `AffTorus`, yet `(AR + I)0 ∈ Im(A - I)`
  holds for `R = 1` and `a = 0` (`nonRev_detOne_hyperbolic_satisfies_cond_c`,
  `not_revtoraut_hyp_disj_literal`, `not_revtoraut_paperHyp_disj_literal`).

## Main declarations

* `Papers.arxiv_2601_15827.fixed_tau_strong_rev_counterexample`,
  `Papers.arxiv_2601_15827.any_tau_strong_rev_counterexample`,
  `Papers.arxiv_2601_15827.not_5sr_fixed_tau_literal`,
  `Papers.arxiv_2601_15827.not_5sr_any_tau_literal`,
  `Papers.arxiv_2601_15827.nonRev_detOne_hyperbolic_satisfies_cond_c`,
  `Papers.arxiv_2601_15827.not_revtoraut_hyp_disj_literal`,
  `Papers.arxiv_2601_15827.not_revtoraut_paperHyp_disj_literal`
-/

public section

noncomputable section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2601_15827

/-! ### Private arithmetic helpers -/

private lemma coe_real_ne_zero_of_not_int {x : ℝ} (h : ∀ k : ℤ, (k : ℝ) ≠ x) :
    (x : UnitAddCircle) ≠ 0 := by
  intro hx
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx
  rw [zsmul_eq_mul, mul_one] at hk
  exact h k hk

private lemma half_unitAddCircle_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 :=
  coe_real_ne_zero_of_not_int fun k hk ↦ by
    have hk2 : 2 * k = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
    omega

private lemma sq_ne_of_between {n k : ℤ} (hk : 0 ≤ k) (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) :
    ∀ u : ℤ, u ^ 2 ≠ n := by
  intro u hu
  rcases le_or_gt |u| k with hle | hgt
  · have hsq : u ^ 2 ≤ k ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    omega
  · have : k + 1 ≤ |u| := by omega
    have hsq : (k + 1) ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    omega

/-! ### Affine strong-reversibility and hyperbolic condition witnesses -/

/-- Witness at a fixed involutive reverser: `A = [[1, 2], [0, 1]]`, `R = [[-1, 1], [0, 1]]`
(`R ^ 2 = 1`, `R * A * R⁻¹ = A⁻¹`), and `a = (0, 1/2)` satisfy `(AR + I)a ∈ Im(A - I)`, yet no
lift `mkAff R r` is an involution reversing `mkAff A a`. -/
theorem fixed_tau_strong_rev_counterexample :
    let A := mkGL2 1 2 0 1 (by decide)
    let R := mkGL2 (-1) 1 0 1 (by decide)
    let a : Torus2 := fun i ↦ if i = 0 then 0 else ((1 / 2 : ℝ) : UnitAddCircle)
    R ^ 2 = 1 ∧
      R * A * R⁻¹ = A⁻¹ ∧
      matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)) ∧
      ¬ ∃ r : Torus2,
        (mkAff R r) ^ 2 = 1 ∧
        (mkAff R r) * mkAff A a * (mkAff R r)⁻¹ = (mkAff A a)⁻¹ := by
  intro A R a
  have hRsq : R ^ 2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hRrev : R * A * R⁻¹ = A⁻¹ := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hARa : matAct (A.val * R.val + 1) a =
      fun i ↦ if i = 0 then ((1 / 2 : ℝ) : UnitAddCircle) else 0 := by
    ext i; fin_cases i
    · have h3 : (3 : ℤ) • ((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
        rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← sub_eq_zero, ← AddCircle.coe_sub,
          AddCircle.coe_eq_zero_iff]
        exact ⟨1, by norm_num⟩
      simpa [A, R, a, matAct_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply,
        Matrix.one_apply] using h3
    · have h2 : (2 : ℤ) • ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
        rw [← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.coe_eq_zero_iff]
        exact ⟨1, by norm_num⟩
      simpa [A, R, a, matAct_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply,
        Matrix.one_apply] using h2
  have him : matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)) := by
    refine ⟨fun i ↦ if i = 0 then 0 else ((1 / 4 : ℝ) : UnitAddCircle), ?_⟩
    rw [hARa]; ext i; fin_cases i
    · have h2 : (2 : ℤ) • ((1 / 4 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
        rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; norm_num
      simpa [A, matAct_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply] using h2
    · simp [A, matAct_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
  refine ⟨hRsq, hRrev, him, ?_⟩
  rintro ⟨r, hr_sq, hr_rev⟩
  have hsqT : matAct R.val r + r = 0 := by simpa [sq, mkAff_mul] using congrArg affTrans hr_sq
  have hr1_two : (2 : ℤ) • r 1 = 0 := by
    simpa [R, matAct_apply, Fin.sum_univ_two, two_zsmul] using congr_fun hsqT 1
  have hconjT : -(matAct (R * A * R⁻¹).val r) + matAct R.val a + r = -matAct A⁻¹.val a := by
    have ht := congrArg affTrans hr_rev; rw [conj_mkAff, mkAff_inv] at ht; simpa using ht
  rw [hRrev] at hconjT
  have hlinT := congrArg (matAct A.val) hconjT
  simp only [matAct_add, matAct_neg, ← matAct_mul, ← Units.val_mul, A.mul_inv,
    matAct_one] at hlinT
  have heq_sum : matAct (A.val - 1) r + matAct (A.val * R.val + 1) a = 0 := by
    rw [matAct_sub_matrix, matAct_one, matAct_add_matrix, matAct_one, ← Units.val_mul]
    calc matAct A.val r - r + (matAct (A * R).val a + a)
        = (-r + matAct (A * R).val a + matAct A.val r) + a := by abel
      _ = -a + a := by rw [hlinT]
      _ = 0 := neg_add_cancel a
  have hlhs : matAct (A.val - 1) r 0 = (2 : ℤ) • r 1 := by
    rw [matAct_apply, Fin.sum_univ_two]
    have h00 : (A.val - 1) 0 0 = 0 := by decide
    have h01 : (A.val - 1) 0 1 = 2 := by decide
    rw [h00, h01, zero_zsmul, zero_add]
  have h0 := congr_fun heq_sum 0
  rw [Pi.add_apply, hlhs, hARa, Pi.zero_apply] at h0
  simp only [↓reduceIte, hr1_two, zero_add] at h0
  exact half_unitAddCircle_ne_zero h0

/-- Witness under universal quantification over involutive reversers: `mkAff matRefl ((1/4, 0))`
is strongly reversible in `AffTorus` (reversed by `mkAff (-1) ((1/4, 0))`), and `R = 1` satisfies
`R ^ 2 = 1` and `R * matRefl * R⁻¹ = matRefl⁻¹`, yet
`(matRefl * R + 1) a ∉ Set.range (matAct (matRefl - 1))`. -/
theorem any_tau_strong_rev_counterexample :
    let A := matRefl
    let R : GL (Fin 2) ℤ := 1
    let a : Torus2 := fun i ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else 0
    Group.IsStronglyRealElem (mkAff A a) ∧
      R ^ 2 = 1 ∧
      R * A * R⁻¹ = A⁻¹ ∧
      matAct (A.val * R.val + 1) a ∉ Set.range (matAct (A.val - 1)) := by
  intro A R a
  have hstrong : Group.IsStronglyRealElem (mkAff A a) := by
    refine ⟨mkAff (-1) a, ?_, ?_⟩
    · apply affTorus_ext
      · simp [sq]
      · simp only [sq, mkAff_mul, affTrans_mkAff, Units.val_neg, Units.val_one]
        rw [matAct_neg_matrix, matAct_one, neg_add_cancel]; rfl
    · rw [conj_mkAff, mkAff_inv]; apply affTorus_ext
      · simp [A]
      · simp only [affTrans_mkAff, Units.val_neg, Units.val_one]
        have hAa : matAct A.val a = a := by ext i; fin_cases i <;> simp [A, matRefl_def, a]
        have hAia : matAct A⁻¹.val a = a := by
          rw [show A⁻¹ = A from matRefl_inv]; exact hAa
        rw [show (-1 : GL (Fin 2) ℤ) * A * (-1 : GL (Fin 2) ℤ)⁻¹ = A by simp, hAa, hAia,
          matAct_neg_matrix, matAct_one]
        abel
  refine ⟨hstrong, one_pow 2, by simp [A, R], ?_⟩
  rintro ⟨r, hr⟩
  have h0 := congr_fun hr 0
  have hlhs : matAct (A.val - 1) r 0 = 0 := by
    simp [A, matRefl_def, matAct_apply, Fin.sum_univ_two]
  have hrhs : matAct (A.val * R.val + 1) a 0 = ((1 / 2 : ℝ) : UnitAddCircle) := by
    have h2 : (2 : ℤ) • ((1 / 4 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; norm_num
    simpa [A, R, matRefl_def, a, matAct_apply, Fin.sum_univ_two, two_zsmul] using h2
  rw [hlhs, hrhs] at h0
  exact half_unitAddCircle_ne_zero h0.symm

/-- Universal refutation of the fixed-reverser strong-reversibility characterization in
`AffTorus`: for `A = matRefl`, `R = 1`, and `a = (1/4, 0)`, `mkAff A a` is strongly reversible
in `AffTorus`, yet `(A * R + 1)a ∉ Set.range (matAct (A - 1))`. -/
theorem not_5sr_fixed_tau_literal :
    ¬ ∀ (A R : GL (Fin 2) ℤ) (a : Torus2),
      R ^ 2 = 1 → R * A * R⁻¹ = A⁻¹ →
      (Group.IsStronglyRealElem (mkAff A a) ↔
        matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1))) := by
  intro h
  obtain ⟨hstrong, hRsq, hRrev, hnotMem⟩ := any_tau_strong_rev_counterexample
  exact hnotMem ((h _ _ _ hRsq hRrev).mp hstrong)

/-- Universal refutation of the universal-reverser strong-reversibility characterization in
`AffTorus`: for `A = matRefl` and `a = (1/4, 0)`, `mkAff A a` is strongly reversible in
`AffTorus`, yet `R = 1` violates `(A * R + 1)a ∈ Set.range (matAct (A - 1))`. -/
theorem not_5sr_any_tau_literal :
    ¬ ∀ (A : GL (Fin 2) ℤ) (a : Torus2),
      Group.IsStronglyRealElem (mkAff A a) ↔
        Group.IsStronglyRealElem A ∧
        ∀ R : GL (Fin 2) ℤ, R ^ 2 = 1 → R * A * R⁻¹ = A⁻¹ →
          matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)) := by
  intro h
  obtain ⟨hstrong, hRsq, hRrev, hnotMem⟩ := any_tau_strong_rev_counterexample
  exact hnotMem (((h _ _).mp hstrong).2 _ hRsq hRrev)

private lemma not_isRealElem_2_5_7_18_inv :
    ((mkGL2 2 5 7 18 (by decide))⁻¹).val = !![(18 : ℤ), -5; -7, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma not_isRealElem_2_5_7_18_rel (R : GL (Fin 2) ℤ)
    (hR : R * mkGL2 2 5 7 18 (by decide) * R⁻¹ = (mkGL2 2 5 7 18 (by decide))⁻¹) :
    R.val 1 1 = -R.val 0 0 ∧ 16 * R.val 0 0 = 7 * R.val 0 1 + 5 * R.val 1 0 ∧
      R.val 0 0 ^ 2 + R.val 0 1 * R.val 1 0 = -R.val.det := by
  let A := mkGL2 2 5 7 18 (by decide)
  have hmul : R.val * A.val = (A⁻¹).val * R.val := by
    have h1 : ((R * A * R⁻¹) * R).val = (A⁻¹ * R).val := by rw [hR]
    simpa [mul_assoc] using h1
  have h01 := congrFun (congrFun hmul 0) 1
  have h00 := congrFun (congrFun hmul 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    not_isRealElem_2_5_7_18_inv] at h01 h00
  simp only [A, mkGL2_val_zero_zero, mkGL2_val_zero_one, mkGL2_val_one_zero,
    mkGL2_val_one_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h00
  have ht : R.val 1 1 = -R.val 0 0 := by linarith
  refine ⟨ht, by linarith, ?_⟩
  rw [Matrix.det_fin_two, ht]
  ring

private lemma not_isRealElem_2_5_7_18_det_one (R₀ : GL (Fin 2) ℤ) (hdet_one : R₀.val.det = 1)
    (hR₀ : R₀ * mkGL2 2 5 7 18 (by decide) * R₀⁻¹ = (mkGL2 2 5 7 18 (by decide))⁻¹) : False := by
  classical
  let A := mkGL2 2 5 7 18 (by decide)
  have hAdet : A.val.det = 1 := by simp [A]
  let P : GL (Fin 2) ℤ → Prop := fun R ↦ R.val.det = 1 ∧ R * A * R⁻¹ = A⁻¹
  have hex : ∃ n : ℕ, ∃ R : GL (Fin 2) ℤ, P R ∧ (R.val 0 0).natAbs = n :=
    ⟨(R₀.val 0 0).natAbs, R₀, ⟨hdet_one, hR₀⟩, rfl⟩
  obtain ⟨R, ⟨hRdet, hRrev⟩, hRabs⟩ := Nat.find_spec hex
  have hmin : ∀ R' : GL (Fin 2) ℤ, P R' → |R.val 0 0| ≤ |R'.val 0 0| := fun R' hPR' ↦ by
    have hle := Nat.find_min' hex ⟨R', hPR', rfl⟩
    rw [← hRabs] at hle
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr hle
  obtain ⟨_, heq, hdet⟩ := not_isRealElem_2_5_7_18_rel R hRrev
  rw [hRdet] at hdet
  set p := R.val 0 0; set q := R.val 0 1; set s := R.val 1 0
  let R' := A * R; let R'' := A⁻¹ * R
  have hR'det : R'.val.det = 1 := by
    rw [Units.val_mul, Matrix.det_mul, hAdet, hRdet, one_mul]
  have hR''det : R''.val.det = 1 := by
    rw [Units.val_mul, Matrix.det_mul, not_isRealElem_2_5_7_18_inv, hRdet]; decide
  have hR'rev : R' * A * R'⁻¹ = A⁻¹ := by
    calc (A * R) * A * (A * R)⁻¹ = A * (R * A * R⁻¹) * A⁻¹ := by group
      _ = A⁻¹ := by rw [hRrev]; group
  have hR''rev : R'' * A * R''⁻¹ = A⁻¹ := by
    calc (A⁻¹ * R) * A * (A⁻¹ * R)⁻¹ = A⁻¹ * (R * A * R⁻¹) * A := by group
      _ = A⁻¹ := by rw [hRrev]; group
  have hp' : R'.val 0 0 = 2 * p + 5 * s := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [A, mkGL2_val_zero_zero, mkGL2_val_zero_one]; rfl
  have hp'' : R''.val 0 0 = 18 * p - 5 * s := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, not_isRealElem_2_5_7_18_inv]
    dsimp [p, s]; ring
  have hprod : (2 * p + 5 * s) * (18 * p - 5 * s) = p ^ 2 - 35 := by
    linear_combination 35 * hdet + 5 * s * heq
  have hle_sq : p ^ 2 ≤ |p ^ 2 - 35| := by
    have h1 := hmin R' ⟨hR'det, hR'rev⟩
    have h2 := hmin R'' ⟨hR''det, hR''rev⟩
    rw [hp'] at h1; rw [hp''] at h2
    calc p ^ 2 = |p| * |p| := by rw [← abs_mul, ← sq, abs_sq]
      _ ≤ |2 * p + 5 * s| * |18 * p - 5 * s| := mul_le_mul h1 h2 (abs_nonneg p) (abs_nonneg _)
      _ = |p ^ 2 - 35| := by rw [← abs_mul, hprod]
  have hp_bound : p ^ 2 ≤ 17 := by
    rcases le_or_gt 35 (p ^ 2) with h35 | h35
    · rw [abs_of_nonneg (by omega)] at hle_sq; omega
    · rw [abs_of_neg (by omega)] at hle_sq; omega
  have hdisc : (7 * q - 8 * p) ^ 2 = 99 * p ^ 2 + 35 := by
    linear_combination -35 * hdet - 7 * q * heq
  have hp_cases : p ^ 2 = 0 ∨ p ^ 2 = 1 ∨ p ^ 2 = 4 ∨ p ^ 2 = 9 ∨ p ^ 2 = 16 := by
    have h4 : |p| ≤ 4 := by nlinarith [sq_abs p, abs_nonneg p]
    rcases abs_cases p with ⟨_, hnn⟩ | ⟨_, hng⟩
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with h | h | h | h | h <;>
        simp [h]
    · rcases (by omega : p = -1 ∨ p = -2 ∨ p = -3 ∨ p = -4) with h | h | h | h <;> simp [h]
  rcases hp_cases with hp0 | hp1 | hp4 | hp9 | hp16
  · rw [hp0] at hdisc
    exact sq_ne_of_between (k := 5) (by norm_num) (by norm_num) (by norm_num) _ hdisc
  · rw [hp1] at hdisc
    exact sq_ne_of_between (k := 11) (by norm_num) (by norm_num) (by norm_num) _ hdisc
  · rw [hp4] at hdisc
    exact sq_ne_of_between (k := 20) (by norm_num) (by norm_num) (by norm_num) _ hdisc
  · rw [hp9] at hdisc
    exact sq_ne_of_between (k := 30) (by norm_num) (by norm_num) (by norm_num) _ hdisc
  · rw [hp16] at hdisc
    exact sq_ne_of_between (k := 40) (by norm_num) (by norm_num) (by norm_num) _ hdisc

private lemma not_isRealElem_2_5_7_18_det_neg (R₀ : GL (Fin 2) ℤ) (hdet_neg : R₀.val.det = -1)
    (hR₀ : R₀ * mkGL2 2 5 7 18 (by decide) * R₀⁻¹ = (mkGL2 2 5 7 18 (by decide))⁻¹) : False := by
  classical
  let A := mkGL2 2 5 7 18 (by decide)
  have hAdet : A.val.det = 1 := by simp [A]
  let P : GL (Fin 2) ℤ → Prop := fun R ↦ R.val.det = -1 ∧ R * A * R⁻¹ = A⁻¹
  have hex : ∃ n : ℕ, ∃ R : GL (Fin 2) ℤ, P R ∧ (R.val 0 1).natAbs = n :=
    ⟨(R₀.val 0 1).natAbs, R₀, ⟨hdet_neg, hR₀⟩, rfl⟩
  obtain ⟨R, ⟨hRdet, hRrev⟩, hRabs⟩ := Nat.find_spec hex
  have hmin : ∀ R' : GL (Fin 2) ℤ, P R' → |R.val 0 1| ≤ |R'.val 0 1| := fun R' hPR' ↦ by
    have hle := Nat.find_min' hex ⟨R', hPR', rfl⟩
    rw [← hRabs] at hle
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr hle
  obtain ⟨ht, heq, hdet⟩ := not_isRealElem_2_5_7_18_rel R hRrev
  rw [hRdet, neg_neg] at hdet
  set p := R.val 0 0; set q := R.val 0 1; set s := R.val 1 0
  let R' := A * R; let R'' := A⁻¹ * R
  have hR'det : R'.val.det = -1 := by
    rw [Units.val_mul, Matrix.det_mul, hAdet, hRdet, one_mul]
  have hR''det : R''.val.det = -1 := by
    rw [Units.val_mul, Matrix.det_mul, not_isRealElem_2_5_7_18_inv, hRdet]; decide
  have hR'rev : R' * A * R'⁻¹ = A⁻¹ := by
    calc (A * R) * A * (A * R)⁻¹ = A * (R * A * R⁻¹) * A⁻¹ := by group
      _ = A⁻¹ := by rw [hRrev]; group
  have hR''rev : R'' * A * R''⁻¹ = A⁻¹ := by
    calc (A⁻¹ * R) * A * (A⁻¹ * R)⁻¹ = A⁻¹ * (R * A * R⁻¹) * A := by group
      _ = A⁻¹ := by rw [hRrev]; group
  have hq' : R'.val 0 1 = 2 * q - 5 * p := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ht]
    simp only [A, mkGL2_val_zero_zero, mkGL2_val_zero_one]; dsimp [p, q]; ring
  have hq'' : R''.val 0 1 = 18 * q + 5 * p := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, not_isRealElem_2_5_7_18_inv, ht]
    dsimp [p, q]; ring
  have hprod : (2 * q - 5 * p) * (18 * q + 5 * p) = q ^ 2 - 25 := by
    linear_combination -25 * hdet - 5 * q * heq
  have hle_sq : q ^ 2 ≤ |q ^ 2 - 25| := by
    have h1 := hmin R' ⟨hR'det, hR'rev⟩
    have h2 := hmin R'' ⟨hR''det, hR''rev⟩
    rw [hq'] at h1; rw [hq''] at h2
    calc q ^ 2 = |q| * |q| := by rw [← abs_mul, ← sq, abs_sq]
      _ ≤ |2 * q - 5 * p| * |18 * q + 5 * p| := mul_le_mul h1 h2 (abs_nonneg q) (abs_nonneg _)
      _ = |q ^ 2 - 25| := by rw [← abs_mul, hprod]
  have hq_bound : q ^ 2 ≤ 12 := by
    rcases le_or_gt 25 (q ^ 2) with h25 | h25
    · rw [abs_of_nonneg (by omega)] at hle_sq; omega
    · rw [abs_of_neg (by omega)] at hle_sq; omega
  have hdisc : (5 * p + 8 * q) ^ 2 = 99 * q ^ 2 + 25 := by
    linear_combination 25 * hdet + 5 * q * heq
  have hq_cases : q ^ 2 = 0 ∨ q ^ 2 = 1 ∨ q ^ 2 = 4 ∨ q ^ 2 = 9 := by
    have h3 : |q| ≤ 3 := by nlinarith [sq_abs q, abs_nonneg q]
    rcases abs_cases q with ⟨_, hnn⟩ | ⟨_, hng⟩
    · rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with h | h | h | h <;> simp [h]
    · rcases (by omega : q = -1 ∨ q = -2 ∨ q = -3) with h | h | h <;> simp [h]
  rcases hq_cases with hq0 | hq1 | hq4 | hq9
  · have hq_zero : q = 0 := sq_eq_zero_iff.mp hq0
    rw [hq_zero] at hdet heq
    have : p ^ 2 = 1 := by linarith
    have : 5 * s = 16 * p := by linarith
    have hp_cases : p = 1 ∨ p = -1 := by
      rcases mul_eq_zero.mp (by linarith : (p - 1) * (p + 1) = 0) with h | h <;> omega
    rcases hp_cases with hp1 | hp1 <;> omega
  · rw [hq1] at hdisc
    exact sq_ne_of_between (k := 11) (by norm_num) (by norm_num) (by norm_num) _ hdisc
  · rw [hq4] at hdisc
    exact sq_ne_of_between (k := 20) (by norm_num) (by norm_num) (by norm_num) _ hdisc
  · rw [hq9] at hdisc
    exact sq_ne_of_between (k := 30) (by norm_num) (by norm_num) (by norm_num) _ hdisc

private lemma not_isRealElem_2_5_7_18 : ¬ Group.IsRealElem (mkGL2 2 5 7 18 (by decide)) := by
  rintro ⟨R₀, hR₀⟩
  rcases gl2_det_eq_one_or_neg_one R₀ with hdet_one | hdet_neg
  · exact not_isRealElem_2_5_7_18_det_one R₀ hdet_one hR₀
  · exact not_isRealElem_2_5_7_18_det_neg R₀ hdet_neg hR₀

/-- `A = mkGL2 2 5 7 18` (`det = 1`, `tr = 20`) is determinant-one hyperbolic and non-reversible
in both `GL (Fin 2) ℤ` and `AffTorus`, yet `matAct (A.val * R.val + 1) 0` lies in
`Set.range (matAct (A.val - 1))` for `R = 1`. -/
theorem nonRev_detOne_hyperbolic_satisfies_cond_c :
    let A := mkGL2 2 5 7 18 (by decide)
    IsDetOneHyperbolic A ∧
      ¬ Group.IsRealElem A ∧
      ¬ Group.IsRealElem (mkAff A 0) ∧
      ∃ R : GL (Fin 2) ℤ,
        matAct (A.val * R.val + 1) 0 ∈ Set.range (matAct (A.val - 1)) := by
  intro A
  have hhyp : IsDetOneHyperbolic A := by
    rw [isDetOneHyperbolic_def]; refine ⟨by simp [A], ?_⟩
    have htr : A.val.trace = 20 := by simp [A, Matrix.trace_fin_two]
    rw [htr]; norm_num
  have hnotAffReal : ¬ Group.IsRealElem (mkAff A 0) := by
    rintro ⟨g, hg⟩; apply not_isRealElem_2_5_7_18; refine ⟨affLinear g, ?_⟩
    simpa [affLinear_mul, affLinear_inv] using congrArg affLinear hg
  exact ⟨hhyp, not_isRealElem_2_5_7_18, hnotAffReal, 1, 0, by simp⟩

/-- Universal refutation of the disjunctive hyperbolic reversibility criterion in `AffTorus`: for
`A = mkGL2 2 5 7 18` (`det = 1`, `tr = 20`) and `a = 0`, `A` is hyperbolic and `(AR + I)0 ∈
Im(A - I)` holds at `R = 1`, yet `mkAff A 0` is not reversible in `AffTorus`. -/
theorem not_revtoraut_hyp_disj_literal :
    ¬ ∀ (A : GL (Fin 2) ℤ) (a : Torus2), IsHyperbolic A →
      (Group.IsRealElem (mkAff A a) ↔
        Group.IsRealElem A ∨
        (∃ B : GL (Fin 2) ℤ,
          IsConj (Matrix.ProjGenLinGroup.mk A : PGL2Z) (Matrix.ProjGenLinGroup.mk B) ∧
          ∃ p1 p2 : OnePoint ℝ, p1 ≠ p2 ∧
            IsMobiusFixedPoint B p1 ∧ IsMobiusFixedPoint B p2 ∧
            (IsReciprocalPair p1 p2 ∨ IsSymmetricPair p1 p2)) ∨
        (∃ R : GL (Fin 2) ℤ,
          matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)))) := by
  intro h
  obtain ⟨hdet1, _, hnotAffReal, hcondC⟩ := nonRev_detOne_hyperbolic_satisfies_cond_c
  exact hnotAffReal ((h _ 0 hdet1.isHyperbolic).mpr (Or.inr (Or.inr hcondC)))

/-- Universal refutation of the disjunctive hyperbolic reversibility criterion in `AffTorus` under
`IsPaperHyperbolic`: for `A = mkGL2 2 5 7 18` (`det = 1`, `tr = 20`, `|c(A)| = 400 > 4`) and
`a = 0`, `A` satisfies `IsPaperHyperbolic` and `(AR + I)0 ∈ Im(A - I)` holds at `R = 1`, yet
`mkAff A 0` is not reversible in `AffTorus`. -/
theorem not_revtoraut_paperHyp_disj_literal :
    ¬ ∀ (A : GL (Fin 2) ℤ) (a : Torus2), IsPaperHyperbolic A →
      (Group.IsRealElem (mkAff A a) ↔
        Group.IsRealElem A ∨
        (∃ B : GL (Fin 2) ℤ,
          IsConj (Matrix.ProjGenLinGroup.mk A : PGL2Z) (Matrix.ProjGenLinGroup.mk B) ∧
          ∃ p1 p2 : OnePoint ℝ, p1 ≠ p2 ∧
            IsMobiusFixedPoint B p1 ∧ IsMobiusFixedPoint B p2 ∧
            (IsReciprocalPair p1 p2 ∨ IsSymmetricPair p1 p2)) ∨
        (∃ R : GL (Fin 2) ℤ,
          matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)))) := by
  intro h
  obtain ⟨hdet1, _, hnotAffReal, hcondC⟩ := nonRev_detOne_hyperbolic_satisfies_cond_c
  exact hnotAffReal ((h _ 0 hdet1.isPaperHyperbolic).mpr (Or.inr (Or.inr hcondC)))

end Papers.arxiv_2601_15827
