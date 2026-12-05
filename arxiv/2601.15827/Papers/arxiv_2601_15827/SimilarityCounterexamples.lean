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

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2601_15827.LiftSimilarity
public import Papers.arxiv_2601_15827.LinearReversibility
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lift-Similarity Counterexamples for `arXiv:2601.15827v2`

This module provides `sorry`-free Lean 4 counterexamples and universal refutation witnesses for
Section 2 and Section 5 (`\label{orbit counting}`(1)) of
`main.tex` (`arXiv:2601.15827v2`), proved with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `GL(2, ℝ)` does not preserve `ℤ²` and does not act on `Torus2`
  (`gl2R_not_well_defined_on_torus2`).
- Under `GL(2, ℝ) ⋊ ℝ²` lift-similarity (`IsLiftSimilar`), `parabNeg 1 = [[-1, 1], [0, -1]]`
  does not have `1` as an eigenvalue (`det(A - I) = 4 ≠ 0`), yet `liftSimilarConjClasses` of
  `mkAff (parabNeg 1) 0` is infinite (`liftSimilar_parabolic_infinitely_many_conjClasses`,
  `not_orbit_counting_part1_literal`).

## Main declarations

* `Papers.arxiv_2601_15827.gl2R_not_well_defined_on_torus2`
* `Papers.arxiv_2601_15827.parabNeg`, `Papers.arxiv_2601_15827.parabNeg_def`,
  `Papers.arxiv_2601_15827.parabNeg_val`, `Papers.arxiv_2601_15827.parabNeg_sub_one_det`
* `Papers.arxiv_2601_15827.liftSimilar_parabolic_infinitely_many_conjClasses`,
  `Papers.arxiv_2601_15827.not_orbit_counting_part1_literal`
-/

public section

noncomputable section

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

/-! ### Real action ill-definedness and lift-similarity conjugacy counts -/

/-- `GL (Fin 2) ℝ` does not preserve `ℤ²` and therefore does not act on `Torus2`: the real matrix
`diag(1/2, 1)` maps `(1, 0)` (which projects to `0 : Torus2`) to a vector whose projection to
`Torus2` is nonzero. -/
theorem gl2R_not_well_defined_on_torus2 :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1]]
    let k : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
    IsUnit C.det ∧
      toTorus2 (fun i ↦ (k i : ℝ)) = 0 ∧
      toTorus2 (C *ᵥ fun i ↦ (k i : ℝ)) ≠ 0 := by
  intro C k
  have hdet : IsUnit C.det := by
    rw [Matrix.det_fin_two]
    have hval : C 0 0 * C 1 1 - C 0 1 * C 1 0 = (1 / 2 : ℝ) := by norm_num [C]
    rw [hval]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨hdet, toTorus2_int k, fun h0 ↦ ?_⟩
  have h00 := congr_fun h0 0
  have hval : (C *ᵥ fun i ↦ (k i : ℝ)) 0 = 1 / 2 := by
    simp [C, k, Matrix.mulVec, dotProduct]
  rw [toTorus2_apply, hval] at h00
  exact half_unitAddCircle_ne_zero h00

/-- Parabolic family `mkGL2 (-1) m 0 (-1)` with `det(A - I) = 4 ≠ 0`. -/
@[expose] def parabNeg (m : ℤ) : GL (Fin 2) ℤ := mkGL2 (-1) m 0 (-1) (by simp)

/-- Definitional unfolding of `parabNeg`. -/
theorem parabNeg_def (m : ℤ) : parabNeg m = mkGL2 (-1) m 0 (-1) (by simp) := rfl

/-- Underlying matrix of `parabNeg m`. -/
@[simp] theorem parabNeg_val (m : ℤ) : (parabNeg m).val = !![(-1 : ℤ), m; 0, -1] := rfl

/-- Determinant of `parabNeg m - 1` equals `4` (`1` is not an eigenvalue). -/
theorem parabNeg_sub_one_det (m : ℤ) : ((parabNeg m).val - 1).det = 4 := by
  rw [det_sub_one_eq, Matrix.trace_fin_two, Matrix.det_fin_two]; simp [parabNeg_def]

/-- `parabNeg 1` does not have `1` as an eigenvalue (`det(A - I) = 4 ≠ 0`), yet all
`(parabNeg m, 0)` (`1 ≤ m`) lie in the `GL(2, ℝ) ⋊ ℝ²` lift-similarity class of `(parabNeg 1, 0)`
and are pairwise non-conjugate in `AffTorus`, so `liftSimilarConjClasses (mkAff (parabNeg 1) 0)`
is infinite. -/
theorem liftSimilar_parabolic_infinitely_many_conjClasses :
    ((parabNeg 1).val - 1).det ≠ 0 ∧
      (∀ m : ℕ, 1 ≤ m →
        IsLiftSimilar (mkAff (parabNeg 1) 0) (mkAff (parabNeg m) 0)) ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n →
        ¬ IsConj (mkAff (parabNeg m) 0) (mkAff (parabNeg n) 0)) ∧
      Set.Infinite (liftSimilarConjClasses (mkAff (parabNeg 1) 0)) := by
  have hdet_ne : ((parabNeg 1).val - 1).det ≠ 0 := by rw [parabNeg_sub_one_det]; decide
  have hsim : ∀ m : ℕ, 1 ≤ m →
      IsLiftSimilar (mkAff (parabNeg 1) 0) (mkAff (parabNeg m) 0) := by
    intro m hm; rw [isLiftSimilar_iff]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let C : GL (Fin 2) ℝ :=
      { val := !![(m : ℝ), 0; 0, 1]
        inv := !![(m : ℝ)⁻¹, 0; 0, 1]
        val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hm_ne]
        inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hm_ne] }
    refine ⟨C, 0, 0, 0, rfl, rfl, ?_, by simp⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hnotconj : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n →
      ¬ IsConj (mkAff (parabNeg m) 0) (mkAff (parabNeg n) 0) := by
    intro m n hm hn hne hconj
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    have hlin := congrArg affLinear hg
    simp only [affLinear_mul, affLinear_inv, affLinear_mkAff] at hlin
    let U : GL (Fin 2) ℤ := affLinear g
    have hU : U.val * (parabNeg m).val = (parabNeg n).val * U.val := by
      have h1 : (U * parabNeg m * U⁻¹ * U).val = (parabNeg n * U).val := by rw [hlin]
      simpa [mul_assoc] using h1
    have hUadd : U.val * ((parabNeg m).val + 1) = ((parabNeg n).val + 1) * U.val := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hU]
    have h11 := congrFun (congrFun hUadd 1) 1
    have h01 := congrFun (congrFun hUadd 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
      parabNeg_val] at h11 h01
    norm_num at h11 h01
    have hU10 : U.val 1 0 = 0 := h11.resolve_right (by omega)
    have hdetU : U.val 0 0 * U.val 1 1 = 1 ∨ U.val 0 0 * U.val 1 1 = -1 := by
      have hd := gl2_det_eq_one_or_neg_one U
      rw [Matrix.det_fin_two, hU10, mul_zero, sub_zero] at hd; exact hd
    have hnat : (U.val 0 0).natAbs * (U.val 1 1).natAbs = 1 := by
      rw [← Int.natAbs_mul]; rcases hdetU with hd | hd <;> rw [hd] <;> decide
    have hp0 : 1 ≤ (U.val 0 0).natAbs := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hnat
    have hp1 : 1 ≤ (U.val 1 1).natAbs := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hnat
    have h00nat : (U.val 0 0).natAbs = 1 := by nlinarith
    have h11nat : (U.val 1 1).natAbs = 1 := by nlinarith
    have h00abs : |U.val 0 0| = 1 := by rw [Int.abs_eq_natAbs, h00nat]; rfl
    have h11abs : |U.val 1 1| = 1 := by rw [Int.abs_eq_natAbs, h11nat]; rfl
    have habs : |(U.val 0 0 * (m : ℤ))| = |(n : ℤ) * U.val 1 1| := congrArg abs h01
    rw [abs_mul, abs_mul, h00abs, h11abs, one_mul, mul_one,
      abs_of_nonneg (by omega : (0 : ℤ) ≤ m), abs_of_nonneg (by omega : (0 : ℤ) ≤ n)] at habs
    exact hne (by exact_mod_cast habs)
  refine ⟨hdet_ne, hsim, hnotconj, ?_⟩
  let φ : {m : ℕ // 1 ≤ m} → liftSimilarConjClasses (mkAff (parabNeg 1) 0) := fun m ↦
    ⟨ConjClasses.mk (mkAff (parabNeg m.1) 0),
      (mem_liftSimilarConjClasses_iff _ _).mpr ⟨mkAff (parabNeg m.1) 0, hsim m.1 m.2, rfl⟩⟩
  have hφ_inj : Function.Injective φ := fun m n hmn ↦ by
    have heq :
        ConjClasses.mk (mkAff (parabNeg m.1) 0) = ConjClasses.mk (mkAff (parabNeg n.1) 0) :=
      congrArg Subtype.val hmn
    rw [ConjClasses.mk_eq_mk_iff_isConj] at heq
    by_contra hne; exact hnotconj m.1 n.1 m.2 n.2 (fun h ↦ hne (Subtype.ext h)) heq
  exact Set.infinite_coe_iff.mp (Infinite.of_injective φ hφ_inj)

/-- Universal refutation of `Theorem \ref{orbit counting}`(1) without excluding parabolic
matrices: `parabNeg 1` does not have `1` as an eigenvalue, yet
`liftSimilarConjClasses (mkAff (parabNeg 1) 0)` is infinite. -/
theorem not_orbit_counting_part1_literal :
    ¬ ∀ (A : GL (Fin 2) ℤ) (a : Torus2),
      (¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (A.val.map Int.cast) *ᵥ v = v) →
        (liftSimilarConjClasses (mkAff A a)).Finite := by
  intro h
  obtain ⟨hdet, _, _, hinf⟩ := liftSimilar_parabolic_infinitely_many_conjClasses
  have hnoeig : ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ((parabNeg 1).val.map Int.cast) *ᵥ v = v := by
    rw [one_eigenvalue_iff_det_sub_one_eq_zero]
    exact hdet
  exact hinf (h (parabNeg 1) 0 hnoeig)

end Papers.arxiv_2601_15827
