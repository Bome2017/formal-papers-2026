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

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2601_15827.LinearReversibility
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_15827.ToralCovering
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Lift-Similarity and Conjugacy Class Counting in `AffTorus`

This module formalizes Section 5 of *Reversibility and symmetry of affine toral automorphisms*
(`arXiv:2601.15827v2`, `Definition \ref{sim}` and `Theorem \ref{orbit counting}`) under
`GL(2, ℝ) ⋊ ℝ²` lift-similarity, proved in Lean with standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2601_15827.IsLiftSimilar`: `GL(2, ℝ) ⋊ ℝ²` lift-similarity on `AffTorus`.
* `Papers.arxiv_2601_15827.liftSimilarConjClasses`: `AffTorus`-conjugacy classes inside a
  lift-similarity class.

## Main results

* `Papers.arxiv_2601_15827.isLiftSimilar_iff`,
  `Papers.arxiv_2601_15827.isLiftSimilar_iff_inv_conj`,
  `Papers.arxiv_2601_15827.isLiftSimilar_equivalence`
* `Papers.arxiv_2601_15827.gl2_trace_det_eq_of_isLiftSimilar`,
  `Papers.arxiv_2601_15827.finite_conjClasses_gl2Z_of_trace_det`
* `Papers.arxiv_2601_15827.liftSimilarConjClasses_finite_of_not_parabolic`,
  `Papers.arxiv_2601_15827.liftSimilarConjClasses_eq_singleton_of_neg_one`,
  `Papers.arxiv_2601_15827.liftSimilarConjClasses_finite_of_det_sub_one_ne_zero`
* `Papers.arxiv_2601_15827.liftSimilarConjClasses_uncountable_of_det_sub_one_eq_zero`,
  `Papers.arxiv_2601_15827.orbit_counting_part2`
-/

public section

noncomputable section

namespace Papers.arxiv_2601_15827

open scoped Matrix

/-! ### Definition and characterizations of `GL(2, ℝ) ⋊ ℝ²` lift-similarity -/

/-- Two elements `g, h : AffTorus` are lift-similar if some `(C, c) ∈ GL(2, ℝ) ⋊ ℝ²`
conjugates a lift `(affLinear g, a')` to a lift `(affLinear h, b')`. -/
@[expose] def IsLiftSimilar (g h : AffTorus) : Prop :=
  ∃ (C : GL (Fin 2) ℝ) (c a' b' : Fin 2 → ℝ),
    toTorus2 a' = affTrans g ∧
    toTorus2 b' = affTrans h ∧
    ∀ x : Fin 2 → ℝ,
      C.val *ᵥ ((affLinear g).val.map Int.cast *ᵥ x + a') + c =
        (affLinear h).val.map Int.cast *ᵥ (C.val *ᵥ x + c) + b'

/-- Definitional unfolding of `IsLiftSimilar`. -/
theorem isLiftSimilar_def (g h : AffTorus) :
    IsLiftSimilar g h ↔
      ∃ (C : GL (Fin 2) ℝ) (c a' b' : Fin 2 → ℝ),
        toTorus2 a' = affTrans g ∧
        toTorus2 b' = affTrans h ∧
        ∀ x : Fin 2 → ℝ,
          C.val *ᵥ ((affLinear g).val.map Int.cast *ᵥ x + a') + c =
            (affLinear h).val.map Int.cast *ᵥ (C.val *ᵥ x + c) + b' :=
  Iff.rfl

/-- Matrix-and-translation characterization of `IsLiftSimilar`. -/
theorem isLiftSimilar_iff (g h : AffTorus) :
    IsLiftSimilar g h ↔
      ∃ (C : GL (Fin 2) ℝ) (c a' b' : Fin 2 → ℝ),
        toTorus2 a' = affTrans g ∧
        toTorus2 b' = affTrans h ∧
        C.val * (affLinear g).val.map (Int.cast : ℤ → ℝ) =
          (affLinear h).val.map (Int.cast : ℤ → ℝ) * C.val ∧
        C.val *ᵥ a' + c = (affLinear h).val.map Int.cast *ᵥ c + b' := by
  constructor
  · rintro ⟨C, c, a', b', ha, hb, hfn⟩
    have h0 : C.val *ᵥ a' + c = (affLinear h).val.map Int.cast *ᵥ c + b' := by
      simpa [Matrix.mulVec_zero, zero_add] using hfn 0
    refine ⟨C, c, a', b', ha, hb, ?_, h0⟩
    have hlin : ∀ x : Fin 2 → ℝ,
        (C.val * (affLinear g).val.map (Int.cast : ℤ → ℝ)) *ᵥ x =
          ((affLinear h).val.map (Int.cast : ℤ → ℝ) * C.val) *ᵥ x := fun x ↦ by
      have hx := hfn x
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hx
      have heq : (C.val * (affLinear g).val.map (Int.cast : ℤ → ℝ)) *ᵥ x +
            (C.val *ᵥ a' + c) =
          ((affLinear h).val.map (Int.cast : ℤ → ℝ) * C.val) *ᵥ x +
            ((affLinear h).val.map Int.cast *ᵥ c + b') := by
        rw [← add_assoc, ← add_assoc]; exact hx
      rw [h0] at heq; exact add_right_cancel heq
    ext i j
    simpa [Matrix.mulVec_single] using congrFun (hlin (Pi.single j 1)) i
  · rintro ⟨C, c, a', b', ha, hb, hmat, htr⟩
    refine ⟨C, c, a', b', ha, hb, fun x ↦ ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
    have hmul : C.val *ᵥ ((affLinear g).val.map Int.cast *ᵥ x) =
        (affLinear h).val.map Int.cast *ᵥ (C.val *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]
    linear_combination hmul + htr

private lemma mul_inv_conj_eq {A B : Matrix (Fin 2) (Fin 2) ℝ} {C : GL (Fin 2) ℝ}
    (h : C.val * A = B * C.val) : C⁻¹.val * B = A * C⁻¹.val := by
  calc C⁻¹.val * B = C⁻¹.val * (B * (C.val * C⁻¹.val)) := by rw [C.mul_inv, Matrix.mul_one]
    _ = (C⁻¹.val * (C.val * A)) * C⁻¹.val := by
        rw [← Matrix.mul_assoc B, ← h, ← Matrix.mul_assoc]
    _ = A * C⁻¹.val := by rw [← Matrix.mul_assoc C⁻¹.val, C.inv_mul, Matrix.one_mul]

/-- Characterization of `IsLiftSimilar` matching `(A', b') = (C, c)⁻¹ (A, a') (C, c)` in
`GL(2, ℝ) ⋊ ℝ²` (`main.tex:741`). -/
theorem isLiftSimilar_iff_inv_conj (g h : AffTorus) :
    IsLiftSimilar g h ↔
      ∃ (C : GL (Fin 2) ℝ) (c a' b' : Fin 2 → ℝ),
        toTorus2 a' = affTrans g ∧
        toTorus2 b' = affTrans h ∧
        (affLinear h).val.map (Int.cast : ℤ → ℝ) =
          C⁻¹.val * (affLinear g).val.map (Int.cast : ℤ → ℝ) * C.val ∧
        b' = C⁻¹.val *ᵥ ((affLinear g).val.map Int.cast *ᵥ c + a') - C⁻¹.val *ᵥ c := by
  rw [isLiftSimilar_iff]
  constructor
  · rintro ⟨C, c, a', b', ha, hb, hmat, htr⟩
    refine ⟨C⁻¹, -C⁻¹.val *ᵥ c, a', b', ha, hb, ?_, ?_⟩
    · rw [inv_inv, hmat, Matrix.mul_assoc, C.mul_inv, Matrix.mul_one]
    · rw [inv_inv]
      have hCinv : C.val *ᵥ (-C⁻¹.val *ᵥ c) = -c := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, C.mul_inv,
          Matrix.one_mulVec]
      have hCA : C.val *ᵥ ((affLinear g).val.map Int.cast *ᵥ (-C⁻¹.val *ᵥ c)) =
          -((affLinear h).val.map Int.cast *ᵥ c) := by
        rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec, hCinv, Matrix.mulVec_neg]
      rw [Matrix.mulVec_add, hCA, hCinv, sub_neg_eq_add]
      linear_combination -htr
  · rintro ⟨C, c, a', b', ha, hb, hmat, htr⟩
    refine ⟨C⁻¹, -C⁻¹.val *ᵥ c, a', b', ha, hb, ?_, ?_⟩
    · rw [hmat, Matrix.mul_assoc, C.mul_inv, Matrix.mul_one]
    · have hB : (affLinear h).val.map Int.cast *ᵥ (-C⁻¹.val *ᵥ c) =
          -(C⁻¹.val *ᵥ ((affLinear g).val.map Int.cast *ᵥ c)) := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmat, Matrix.mul_assoc,
          C.mul_inv, Matrix.mul_one, Matrix.mulVec_mulVec]
      rw [hB, htr, Matrix.mulVec_add, Matrix.neg_mulVec]
      abel

private def scalarGL2 (u : ℝ) (hu : u ≠ 0) : GL (Fin 2) ℝ where
  val := u • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  inv := u⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hu, one_smul]
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hu, one_smul]

private lemma scalarGL2_val (u : ℝ) (hu : u ≠ 0) :
    (scalarGL2 u hu).val = u • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

private def gl2RFromVec (x : Fin 2 → ℝ) (hx : x ≠ 0) : GL (Fin 2) ℝ :=
  have hsq : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := fun h0 ↦ hx (by
    have hx0 : x 0 = 0 := by nlinarith only [h0, sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith only [h0, sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i; fin_cases i <;> simp [hx0, hx1])
  { val := !![x 0, -x 1; x 1, x 0]
    inv := (x 0 ^ 2 + x 1 ^ 2)⁻¹ • !![x 0, x 1; -x 1, x 0]
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hsq] <;> ring
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hsq] <;> ring }

private lemma gl2RFromVec_mulVec (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    (gl2RFromVec x hx).val *ᵥ ![1, 0] = x := by
  ext i; fin_cases i <;> simp [gl2RFromVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma exists_lift_dot_ne_zero (ℓ : Fin 2 → ℝ) (hℓ : ℓ ≠ 0) (t : Torus2) :
    ∃ x : Fin 2 → ℝ, toTorus2 x = t ∧ ℓ 0 * x 0 + ℓ 1 * x 1 ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := toTorus2_surjective t
  by_cases hz : ℓ 0 * x₀ 0 + ℓ 1 * x₀ 1 = 0
  · have h01 : ℓ 0 ≠ 0 ∨ ℓ 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hℓ (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    let i₀ : Fin 2 := if ℓ 0 ≠ 0 then 0 else 1
    have hi₀ : ℓ i₀ ≠ 0 := by
      dsimp only [i₀]
      split_ifs with h0
      · exact h0
      · exact h01.resolve_left h0
    let e : Fin 2 → ℤ := fun i ↦ if i = i₀ then 1 else 0
    refine ⟨x₀ + fun i ↦ (e i : ℝ), by rw [map_add, hx₀, toTorus2_int, add_zero], ?_⟩
    have he : ℓ 0 * (e 0 : ℝ) + ℓ 1 * (e 1 : ℝ) = ℓ i₀ := by
      by_cases h0 : ℓ 0 = 0 <;> simp [i₀, e, h0]
    have hsum : ℓ 0 * (x₀ 0 + (e 0 : ℝ)) + ℓ 1 * (x₀ 1 + (e 1 : ℝ)) = ℓ i₀ := by
      linear_combination hz + he
    rw [Pi.add_apply, Pi.add_apply, hsum]; exact hi₀
  · exact ⟨x₀, hx₀, hz⟩

private lemma span_of_orthog_fin2 {v w y : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : v 0 * w 0 + v 1 * w 1 = 0) (hvy : v 0 * y 0 + v 1 * y 1 = 0) :
    ∃ s : ℝ, y = s • w := by
  have hw01 : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra h; push Not at h; exact hw (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  rcases hw01 with hw0 | hw1
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_mul, add_zero] at hvw
      rcases mul_eq_zero.mp hvw with h0 | hw0'
      · exact hv (by ext i; fin_cases i <;> [exact h0; exact h1])
      · exact hw0 hw0'
    have hy0 : y 0 = (y 0 / w 0) * w 0 := (div_mul_cancel₀ (y 0) hw0).symm
    have hy1 : y 1 = (y 0 / w 0) * w 1 := by
      have hc := div_mul_cancel₀ (y 0) hw0
      have hdiff : v 1 * (y 1 - (y 0 / w 0) * w 1) = 0 := by
        linear_combination hvy - (y 0 / w 0) * hvw + v 0 * hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hv1)
    refine ⟨y 0 / w 0, ?_⟩
    ext i; fin_cases i
    · exact hy0
    · exact hy1
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at hvw
      rcases mul_eq_zero.mp hvw with h1 | hw1'
      · exact hv (by ext i; fin_cases i <;> [exact h0; exact h1])
      · exact hw1 hw1'
    have hy0 : y 0 = (y 1 / w 1) * w 0 := by
      have hc := div_mul_cancel₀ (y 1) hw1
      have hdiff : v 0 * (y 0 - (y 1 / w 1) * w 0) = 0 := by
        linear_combination hvy - (y 1 / w 1) * hvw + v 1 * hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hv0)
    have hy1 : y 1 = (y 1 / w 1) * w 1 := (div_mul_cancel₀ (y 1) hw1).symm
    refine ⟨y 1 / w 1, ?_⟩
    ext i; fin_cases i
    · exact hy0
    · exact hy1

private lemma exists_liftSimilar_of_real_conj {g k : AffTorus} (P : GL (Fin 2) ℝ)
    (hP : P.val * (affLinear g).val.map Int.cast = (affLinear k).val.map Int.cast * P.val) :
    IsLiftSimilar g k := by
  rw [isLiftSimilar_iff]
  let D := affLinear k
  let D_ℝ : Matrix (Fin 2) (Fin 2) ℝ := D.val.map Int.cast
  by_cases hdet : (D.val - 1).det ≠ 0
  · obtain ⟨a', ha'⟩ := toTorus2_surjective (affTrans g)
    obtain ⟨b', hb'⟩ := toTorus2_surjective (affTrans k)
    let M : Matrix (Fin 2) (Fin 2) ℝ := D_ℝ - 1
    have hMdet : M.det ≠ 0 := by
      have hmap : M = (D.val - 1).map (Int.cast : ℤ → ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, D_ℝ]
      rw [hmap]; exact det_map_intCast_ne_zero hdet
    let c := M⁻¹ *ᵥ (P.val *ᵥ a' - b')
    refine ⟨P, c, a', b', ha', hb', hP, ?_⟩
    have hc : M *ᵥ c = P.val *ᵥ a' - b' := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet),
        Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hc
    change P.val *ᵥ a' + c = D_ℝ *ᵥ c + b'; linear_combination -hc
  · push Not at hdet
    by_cases hD1 : D = 1
    · have hD_ℝ : D_ℝ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D_ℝ, hD1]
      obtain ⟨a', ha', ha'_dot⟩ := exists_lift_dot_ne_zero ![1, 1] (by simp) (affTrans g)
      have ha'_ne : a' ≠ 0 := fun h0 ↦ by simp [h0] at ha'_dot
      obtain ⟨b', hb', hb'_dot⟩ := exists_lift_dot_ne_zero ![1, 1] (by simp) (affTrans k)
      have hb'_ne : b' ≠ 0 := fun h0 ↦ by simp [h0] at hb'_dot
      let w := P.val *ᵥ a'
      have hw_ne : w ≠ 0 := fun hw0 ↦ ha'_ne (by
        have h := congrArg (P⁻¹.val *ᵥ ·) hw0
        rw [show w = P.val *ᵥ a' from rfl, Matrix.mulVec_mulVec, P.inv_mul, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h
        exact h)
      let Q := gl2RFromVec b' hb'_ne * (gl2RFromVec w hw_ne)⁻¹
      refine ⟨Q * P, 0, a', b', ha', hb', ?_, ?_⟩
      · have hk_ℝ : (affLinear k).val.map (Int.cast : ℤ → ℝ) = 1 := hD_ℝ
        rw [Units.val_mul, Matrix.mul_assoc, hP, hk_ℝ]
        simp only [Matrix.one_mul]
      · have h1 : (gl2RFromVec w hw_ne)⁻¹.val *ᵥ w = ![1, 0] := by
          calc (gl2RFromVec w hw_ne)⁻¹.val *ᵥ w
              = ((gl2RFromVec w hw_ne)⁻¹.val * (gl2RFromVec w hw_ne).val) *ᵥ ![1, 0] := by
                rw [← Matrix.mulVec_mulVec, gl2RFromVec_mulVec]
            _ = ![1, 0] := by rw [(gl2RFromVec w hw_ne).inv_mul, Matrix.one_mulVec]
        have hQw : Q.val *ᵥ w = b' := by
          change ((gl2RFromVec b' hb'_ne).val *
              (gl2RFromVec w hw_ne)⁻¹.val) *ᵥ w = b'
          rw [← Matrix.mulVec_mulVec, h1, gl2RFromVec_mulVec]
        simp only [add_zero, Matrix.mulVec_zero, zero_add]
        change (Q.val * P.val) *ᵥ a' = b'
        rw [← Matrix.mulVec_mulVec]
        exact hQw
    · have hMdet0 : (D_ℝ - 1).det = 0 := by
        have hmap : D_ℝ - 1 = (Int.castRingHom ℝ).mapMatrix (D.val - 1) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [D_ℝ]
        rw [hmap, ← RingHom.map_det, hdet, map_zero]
      have hMne : D_ℝ - 1 ≠ 0 := fun h0 ↦ hD1 (by
        ext i j
        have hij := congrFun (congrFun h0 i) j
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply, D_ℝ, Matrix.map_apply,
          sub_eq_zero] at hij
        rw [Units.val_one, Matrix.one_apply]
        by_cases h : i = j <;> simp only [h, ↓reduceIte] at hij ⊢ <;> exact_mod_cast hij)
      obtain ⟨v, hv_ne, hv_mul⟩ :=
        Matrix.exists_mulVec_eq_zero_iff.mpr
          (show (D_ℝ - 1)ᵀ.det = 0 by rw [Matrix.det_transpose, hMdet0])
      obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : Fin 2, (D_ℝ - 1) i₀ j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hMne (Matrix.ext h)
      let w : Fin 2 → ℝ := fun i ↦ (D_ℝ - 1) i j₀
      have hw_ne : w ≠ 0 := fun hw0 ↦ hij₀ (congrFun hw0 i₀)
      have hvw : v 0 * w 0 + v 1 * w 1 = 0 := by
        simpa [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hv_mul j₀
      obtain ⟨b', hb', hb'_dot⟩ := exists_lift_dot_ne_zero v hv_ne (affTrans k)
      let ℓ : Fin 2 → ℝ := fun j ↦ v 0 * P.val 0 j + v 1 * P.val 1 j
      have hℓ_ne : ℓ ≠ 0 := fun hℓ0 ↦ hv_ne (by
        have h0 := congrFun hℓ0 0; have h1 := congrFun hℓ0 1
        simp only [ℓ, Pi.zero_apply] at h0 h1
        have hvx : v 0 * (P.val *ᵥ (P⁻¹.val *ᵥ v)) 0 +
            v 1 * (P.val *ᵥ (P⁻¹.val *ᵥ v)) 1 = 0 := by
          have hid : ∀ x : Fin 2 → ℝ, v 0 * (P.val *ᵥ x) 0 + v 1 * (P.val *ᵥ x) 1 =
              (v 0 * P.val 0 0 + v 1 * P.val 1 0) * x 0 +
                (v 0 * P.val 0 1 + v 1 * P.val 1 1) * x 1 := fun x ↦ by
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          rw [hid, h0, h1, zero_mul, zero_mul, add_zero]
        rw [Matrix.mulVec_mulVec, P.mul_inv, Matrix.one_mulVec] at hvx
        have hv0 : v 0 = 0 := by nlinarith only [hvx, mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
        have hv1 : v 1 = 0 := by nlinarith only [hvx, mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
        ext i; fin_cases i <;> simp [hv0, hv1])
      obtain ⟨a', ha', ha'_dot⟩ := exists_lift_dot_ne_zero ℓ hℓ_ne (affTrans g)
      have hPa'_dot : v 0 * (P.val *ᵥ a') 0 + v 1 * (P.val *ᵥ a') 1 ≠ 0 := by
        have hid : v 0 * (P.val *ᵥ a') 0 + v 1 * (P.val *ᵥ a') 1 = ℓ 0 * a' 0 + ℓ 1 * a' 1 := by
          simp only [ℓ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [hid]; exact ha'_dot
      let u := (v 0 * b' 0 + v 1 * b' 1) / (v 0 * (P.val *ᵥ a') 0 + v 1 * (P.val *ᵥ a') 1)
      have hu_ne : u ≠ 0 := div_ne_zero hb'_dot hPa'_dot
      let C := scalarGL2 u hu_ne * P
      let y := C.val *ᵥ a' - b'
      have hvy : v 0 * y 0 + v 1 * y 1 = 0 := by
        have hy01 : ∀ i, y i = u * (P.val *ᵥ a') i - b' i := fun i ↦ by
          have hC : C.val *ᵥ a' = u • (P.val *ᵥ a') := by
            rw [Units.val_mul, scalarGL2_val, Matrix.smul_mul, Matrix.one_mul,
              Matrix.smul_mulVec]
          simp only [y, Pi.sub_apply, hC, Pi.smul_apply, smul_eq_mul]
        rw [hy01 0, hy01 1]
        have hu_mul := div_mul_cancel₀ (v 0 * b' 0 + v 1 * b' 1) hPa'_dot
        linear_combination hu_mul
      obtain ⟨s, hs⟩ := span_of_orthog_fin2 hv_ne hw_ne hvw hvy
      let c := s • (Pi.single j₀ (1 : ℝ))
      refine ⟨C, c, a', b', ha', hb', ?_, ?_⟩
      · change (scalarGL2 u hu_ne * P).val * (affLinear g).val.map Int.cast =
            D_ℝ * (scalarGL2 u hu_ne * P).val
        rw [Units.val_mul, scalarGL2_val, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hP,
          Matrix.mul_smul]
      · have hMc : (D_ℝ - 1) *ᵥ c = y := by
          rw [hs]; ext i; simp [c, w, Matrix.mulVec_smul, Matrix.mulVec_single]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hMc
        change C.val *ᵥ a' + c = D_ℝ *ᵥ c + b'
        have hy_def : C.val *ᵥ a' - b' = y := rfl
        linear_combination -hMc + hy_def

/-- Reflexivity of `IsLiftSimilar`. -/
theorem isLiftSimilar_refl (g : AffTorus) : IsLiftSimilar g g := by
  obtain ⟨a', ha'⟩ := toTorus2_surjective (affTrans g)
  exact ⟨1, 0, a', a', ha', ha', fun x ↦ by simp⟩

/-- Symmetry of `IsLiftSimilar`. -/
theorem isLiftSimilar_symm {g h : AffTorus} (hgh : IsLiftSimilar g h) : IsLiftSimilar h g := by
  rw [isLiftSimilar_iff] at hgh ⊢
  obtain ⟨C, c, a', b', ha, hb, hmat, htr⟩ := hgh
  have hmat' := mul_inv_conj_eq hmat
  refine ⟨C⁻¹, -C⁻¹.val *ᵥ c, b', a', hb, ha, hmat', ?_⟩
  have hC : C⁻¹.val *ᵥ (C.val *ᵥ a') = a' := by
    rw [Matrix.mulVec_mulVec, C.inv_mul, Matrix.one_mulVec]
  have hBC : C⁻¹.val *ᵥ ((affLinear h).val.map Int.cast *ᵥ c) =
      (affLinear g).val.map Int.cast *ᵥ (C⁻¹.val *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat']
  have hinv := congrArg (C⁻¹.val *ᵥ ·) htr
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hC, hBC] at hinv
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg]
  linear_combination -hinv

/-- Transitivity of `IsLiftSimilar`. -/
theorem isLiftSimilar_trans {g h k : AffTorus}
    (hgh : IsLiftSimilar g h) (hhk : IsLiftSimilar h k) : IsLiftSimilar g k := by
  rw [isLiftSimilar_iff] at hgh hhk
  obtain ⟨C₁, _, _, _, _, _, hmat₁, _⟩ := hgh
  obtain ⟨C₂, _, _, _, _, _, hmat₂, _⟩ := hhk
  refine exists_liftSimilar_of_real_conj (C₂ * C₁) ?_
  rw [Units.val_mul, Matrix.mul_assoc, hmat₁, ← Matrix.mul_assoc, hmat₂, Matrix.mul_assoc]

/-- `IsLiftSimilar` is an equivalence relation on `AffTorus`. -/
theorem isLiftSimilar_equivalence : Equivalence IsLiftSimilar where
  refl := isLiftSimilar_refl
  symm := isLiftSimilar_symm
  trans := isLiftSimilar_trans

/-! ### Conjugacy classes inside a lift-similarity class & trace/det invariance -/

/-- The set of `AffTorus`-conjugacy classes contained in the lift-similarity class of
`g : AffTorus`. -/
@[expose] def liftSimilarConjClasses (g : AffTorus) : Set (ConjClasses AffTorus) :=
  { c | ∃ h : AffTorus, IsLiftSimilar g h ∧ c = ConjClasses.mk h }

/-- Definitional unfolding of `liftSimilarConjClasses`. -/
theorem liftSimilarConjClasses_def (g : AffTorus) :
    liftSimilarConjClasses g =
      { c | ∃ h : AffTorus, IsLiftSimilar g h ∧ c = ConjClasses.mk h } :=
  rfl

/-- Membership criterion for `liftSimilarConjClasses`. -/
@[simp, grind =]
theorem mem_liftSimilarConjClasses_iff (g : AffTorus) (c : ConjClasses AffTorus) :
    c ∈ liftSimilarConjClasses g ↔ ∃ h : AffTorus, IsLiftSimilar g h ∧ c = ConjClasses.mk h :=
  Iff.rfl

/-- Lift-similar affine toral automorphisms have equal linear trace and determinant. -/
theorem gl2_trace_det_eq_of_isLiftSimilar {g h : AffTorus} (hsim : IsLiftSimilar g h) :
    (affLinear h).val.trace = (affLinear g).val.trace ∧
      (affLinear h).val.det = (affLinear g).val.det := by
  rw [isLiftSimilar_iff] at hsim
  obtain ⟨C, _, _, _, _, _, hmat, _⟩ := hsim
  have hconj : (affLinear h).val.map (Int.cast : ℤ → ℝ) =
      C.val * (affLinear g).val.map (Int.cast : ℤ → ℝ) * C⁻¹.val := by
    rw [hmat, Matrix.mul_assoc, C.mul_inv, Matrix.mul_one]
  have htrR : ((affLinear h).val.map (Int.cast : ℤ → ℝ)).trace =
      ((affLinear g).val.map (Int.cast : ℤ → ℝ)).trace := by
    rw [hconj, Matrix.trace_mul_cycle, C.inv_mul, Matrix.one_mul]
  have hdetR : ((affLinear h).val.map (Int.cast : ℤ → ℝ)).det =
      ((affLinear g).val.map (Int.cast : ℤ → ℝ)).det := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, C.mul_inv,
      Matrix.det_one, one_mul]
  exact ⟨by exact_mod_cast (by simpa [Matrix.trace_fin_two] using htrR :
      ((affLinear h).val.trace : ℝ) = (affLinear g).val.trace),
    by exact_mod_cast (by simpa [Matrix.det_fin_two] using hdetR :
      ((affLinear h).val.det : ℝ) = (affLinear g).val.det)⟩

/-! ### Finiteness of `GL(2, ℤ)` conjugacy classes of fixed non-parabolic `(tr, det)` -/

private lemma quadForm_eq (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ) :
    quadForm M x y = M 1 0 * x ^ 2 + (M 1 1 - M 0 0) * x * y - M 0 1 * y ^ 2 :=
  rfl

private lemma exists_primitive_basis_matrix_ls (u0 u1 : ℤ) (hu : u0 ≠ 0 ∨ u1 ≠ 0) :
    ∃ (x y : ℤ) (g : ℕ) (C : GL (Fin 2) ℤ),
      0 < g ∧ u0 = x * g ∧ u1 = y * g ∧ C.val 0 0 = x ∧ C.val 1 0 = y ∧ C.val.det = 1 := by
  have hpos : 0 < Int.gcd u0 u1 :=
    hu.elim (Int.gcd_pos_of_ne_zero_left u1) (Int.gcd_pos_of_ne_zero_right u0)
  obtain ⟨x, y, hgcd, hx, hy⟩ := Int.exists_gcd_one hpos
  have hbez := Int.gcd_eq_gcd_ab x y; rw [hgcd, Nat.cast_one] at hbez
  have hdet1 : x * Int.gcdA x y - (-Int.gcdB x y) * y = 1 := by linarith
  refine ⟨x, y, Int.gcd u0 u1, mkGL2 x (-Int.gcdB x y) y (Int.gcdA x y) (by rw [hdet1]; decide),
    hpos, hx, hy, rfl, rfl, by rw [mkGL2_det, hdet1]⟩

private lemma gl2_conj_entry_bound (t d : ℤ) (hne : t ^ 2 ≠ 4 * d) (B : GL (Fin 2) ℤ)
    (htr : B.val.trace = t) (hdet : B.val.det = d) :
    ∃ B'' : GL (Fin 2) ℤ, IsConj B'' B ∧
      ∀ i j : Fin 2, |B''.val i j| ≤
        1 + |t| + |t ^ 2 - 4 * d| + (|t| + |t ^ 2 - 4 * d|) ^ 2 + |d| := by
  let M : ℤ := 1 + |t| + |t ^ 2 - 4 * d| + (|t| + |t ^ 2 - 4 * d|) ^ 2 + |d|
  have hM1 : 1 ≤ M := by
    have := abs_nonneg t; have := abs_nonneg (t ^ 2 - 4 * d)
    have := sq_nonneg (|t| + |t ^ 2 - 4 * d|); have := abs_nonneg d; linarith
  by_cases hiso : ∃ u0 u1 : ℤ, (u0 ≠ 0 ∨ u1 ≠ 0) ∧ quadForm B.val u0 u1 = 0
  · obtain ⟨u0, u1, hu, hq0⟩ := hiso
    obtain ⟨x, y, g, C, hgpos, hx, hy, hC0, hC1, hCdet⟩ :=
      exists_primitive_basis_matrix_ls u0 u1 hu
    let B' := C⁻¹ * B * C
    have hCB' : C.val * B'.val = B.val * C.val := by
      rw [← Units.val_mul, ← Units.val_mul]; congr 1; simp [B', mul_assoc]
    have hq_xy : quadForm B.val x y = 0 := by
      have hgu : quadForm B.val u0 u1 = (g : ℤ) ^ 2 * quadForm B.val x y := by
        rw [quadForm_eq, quadForm_eq, hx, hy]; ring
      rw [hq0] at hgu
      exact (mul_eq_zero.mp hgu.symm).resolve_left (pow_ne_zero 2 (by omega))
    have hB'10 : B'.val 1 0 = 0 := by
      have hq := quadForm_conj B.val C.val B'.val hCB' hCdet 1 0
      rw [hC0, hC1, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, hq_xy,
        quadForm_eq] at hq
      linarith
    have hB'det : B'.val.det = d := by rw [show B' = C⁻¹ * B * C from rfl, gl2_det_inv_conj, hdet]
    have hB'tr : B'.val.trace = t := by
      rw [show B' = C⁻¹ * B * C from rfl, gl2_trace_inv_conj, htr]
    have hdiag := gl2_diag_of_one_zero_eq_zero hB'10
    have hB'det_neg : B'.val.det = -1 := by
      rcases gl2_det_eq_one_or_neg_one B' with hd1 | hd1
      · obtain ⟨h00_11, h00⟩ := hdiag.1 hd1
        exfalso; apply hne
        rw [← hB'tr, ← hB'det, hd1, Matrix.trace_fin_two]
        rcases h00 with h1 | h1 <;> rw [← h00_11, h1] <;> norm_num
      · exact hd1
    obtain ⟨h00_11, h00⟩ := hdiag.2 hB'det_neg
    let k : ℤ := if B'.val 0 0 = 1 then -(B'.val 0 1 / 2) else B'.val 0 1 / 2
    let U := mkGL2 1 k 0 1 (by simp); let B'' := U⁻¹ * B' * U
    obtain ⟨hU00, hU01, hU10, hU11⟩ := conj_shear_upper k B'
    have hB''01 : B''.val 0 1 = B'.val 0 1 % 2 := by
      rw [show B'' = U⁻¹ * B' * U from rfl, hU01, hB'10, mul_zero, sub_zero]
      have hdiv := Int.mul_ediv_add_emod (B'.val 0 1) 2
      rcases h00 with h1 | h1
      · have h11 : B'.val 1 1 = -1 := by linarith only [h00_11, h1]
        simp [k, h1, h11]; linarith only [hdiv]
      · have h11 : B'.val 1 1 = 1 := by linarith only [h00_11, h1]
        simp [k, h1, h11]; linarith only [hdiv]
    have h01_abs : |B''.val 0 1| ≤ 1 := by
      have h0 := Int.emod_nonneg (B'.val 0 1) (by norm_num : (2 : ℤ) ≠ 0)
      rw [hB''01, abs_of_nonneg h0]; omega
    have h00_abs : |B''.val 0 0| ≤ M := by
      rw [show B'' = U⁻¹ * B' * U from rfl, hU00, hB'10, mul_zero, sub_zero]
      rcases h00 with h1 | h1 <;> rw [h1] <;> norm_num <;> exact hM1
    have h10_abs : |B''.val 1 0| ≤ M := by
      rw [show B'' = U⁻¹ * B' * U from rfl, hU10, hB'10, abs_zero]; linarith only [hM1]
    have h11_abs : |B''.val 1 1| ≤ M := by
      rw [show B'' = U⁻¹ * B' * U from rfl, hU11, hB'10, mul_zero, add_zero]
      have h11 : B'.val 1 1 = 1 ∨ B'.val 1 1 = -1 := by
        rcases h00 with h1 | h1 <;> [right; left] <;> linarith only [h00_11, h1]
      rcases h11 with h1 | h1 <;> rw [h1] <;> norm_num <;> exact hM1
    refine ⟨B'', isConj_iff.mpr ⟨C * U, by simp [B'', B', mul_assoc]⟩, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact h00_abs
    · exact h01_abs.trans hM1
    · exact h10_abs
    · exact h11_abs
  · push Not at hiso
    obtain ⟨C, _, hB'10_ne, hmin⟩ := exists_conj_quadForm_min B hiso
    let B' := C⁻¹ * B * C
    obtain ⟨k, hk⟩ := exists_nearest_half_mul (B'.val 1 1 - B'.val 0 0) (B'.val 1 0) hB'10_ne
    let U := mkGL2 1 k 0 1 (by simp); let B'' := U⁻¹ * B' * U
    obtain ⟨hU00, hU01, hU10, hU11⟩ := conj_shear_upper k B'
    let c'' := B''.val 1 0; let b'' := B''.val 0 1; let m := B''.val 1 1 - B''.val 0 0
    let Δ := t ^ 2 - 4 * d
    have hc'' : c'' = B'.val 1 0 := hU10
    have hc''_ne : c'' ≠ 0 := hc'' ▸ hB'10_ne
    have hm_abs : |m| ≤ |c''| := by
      have hm_eq : m = 2 * B'.val 1 0 * k + (B'.val 1 1 - B'.val 0 0) := by
        dsimp [m]; rw [show B'' = U⁻¹ * B' * U from rfl, hU00, hU11]; ring
      rwa [hm_eq, hc'']
    have hb''_abs : |c''| ≤ |b''| := by
      have hb_eq : b'' = -quadForm B'.val k 1 := by
        dsimp [b'']; rw [show B'' = U⁻¹ * B' * U from rfl, hU01, quadForm_eq]; ring
      rw [hb_eq, abs_neg, hc'']; exact hmin k 1 (Or.inr one_ne_zero)
    have hB''tr : B''.val.trace = t := by
      rw [show B'' = U⁻¹ * B' * U from rfl, gl2_trace_inv_conj,
        show B' = C⁻¹ * B * C from rfl, gl2_trace_inv_conj, htr]
    have hB''det : B''.val.det = d := by
      rw [show B'' = U⁻¹ * B' * U from rfl, gl2_det_inv_conj,
        show B' = C⁻¹ * B * C from rfl, gl2_det_inv_conj, hdet]
    have hid : m ^ 2 + 4 * b'' * c'' = Δ := by
      dsimp [m, b'', c'', Δ]; rw [← hB''tr, ← hB''det, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
    have hm2 : m ^ 2 ≤ c'' ^ 2 := by
      nlinarith only [hm_abs, sq_abs m, sq_abs c'', abs_nonneg m, abs_nonneg c'']
    have h4c : 4 * c'' ^ 2 ≤ |Δ - m ^ 2| := by
      have h1 : 4 * c'' ^ 2 ≤ 4 * |c''| * |b''| := by
        nlinarith only [hb''_abs, sq_abs c'', abs_nonneg c'']
      have h2 : 4 * |c''| * |b''| = |4 * b'' * c''| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]; ring
      rwa [h2, show 4 * b'' * c'' = Δ - m ^ 2 by linarith only [hid]] at h1
    have h3c : 3 * c'' ^ 2 ≤ |Δ| := by
      have hΔne : Δ ≠ 0 := sub_ne_zero.mpr hne
      rcases lt_or_gt_of_ne hΔne with hΔneg | hΔpos
      · rw [abs_of_nonpos (by linarith only [hΔneg, sq_nonneg m])] at h4c
        rw [abs_of_neg hΔneg]
        linarith only [h4c, hm2]
      · rw [abs_of_pos hΔpos]
        by_cases hmΔ : m ^ 2 ≤ Δ
        · rw [abs_of_nonneg (by linarith only [hmΔ])] at h4c
          linarith only [h4c, sq_nonneg c'', sq_nonneg m]
        · rw [abs_of_neg (by linarith only [hmΔ])] at h4c
          have h3neg : 3 * c'' ^ 2 ≤ -Δ := by linarith only [h4c, hm2]
          linarith only [h3neg, hΔpos, sq_nonneg c'']
    have hc_le : |c''| ≤ |Δ| := by
      have h1c : (1 : ℤ) ≤ |c''| := abs_pos.mpr hc''_ne
      have hsqc : |c''| ≤ c'' ^ 2 := by rw [← sq_abs c'']; nlinarith only [h1c]
      linarith only [hsqc, h3c, sq_nonneg c'']
    have hdiag_le : |B''.val 0 0| ≤ |t| + |Δ| ∧ |B''.val 1 1| ≤ |t| + |Δ| := by
      have ht' : B''.val 0 0 + B''.val 1 1 = t := by simpa [Matrix.trace_fin_two] using hB''tr
      have hm_def : m = B''.val 1 1 - B''.val 0 0 := rfl
      have h0 : 2 * |B''.val 0 0| ≤ |t| + |m| := by
        rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul,
          show 2 * B''.val 0 0 = t - m by linarith only [ht', hm_def]]
        exact abs_sub t m
      have h1 : 2 * |B''.val 1 1| ≤ |t| + |m| := by
        rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul,
          show 2 * B''.val 1 1 = t + m by linarith only [ht', hm_def]]
        exact abs_add_le t m
      exact ⟨by linarith only [h0, hm_abs, hc_le, abs_nonneg (B''.val 0 0)],
        by linarith only [h1, hm_abs, hc_le, abs_nonneg (B''.val 1 1)]⟩
    have hb_le : |b''| ≤ (|t| + |Δ|) ^ 2 + |d| := by
      have hdet_eq : b'' * c'' = B''.val 0 0 * B''.val 1 1 - d := by
        dsimp [b'', c'']; rw [← hB''det, Matrix.det_fin_two]; ring
      have h1 : |b''| ≤ |b''| * |c''| := by
        nlinarith only [abs_nonneg b'', show (1 : ℤ) ≤ |c''| from abs_pos.mpr hc''_ne]
      have h3 : |B''.val 0 0 * B''.val 1 1 - d| ≤ |B''.val 0 0| * |B''.val 1 1| + |d| := by
        simpa [abs_mul] using abs_sub (B''.val 0 0 * B''.val 1 1) d
      have hprod : |B''.val 0 0| * |B''.val 1 1| ≤ (|t| + |Δ|) ^ 2 := by
        nlinarith only [hdiag_le.1, hdiag_le.2, abs_nonneg (B''.val 0 0),
          abs_nonneg (B''.val 1 1), abs_nonneg t, abs_nonneg Δ]
      rw [← abs_mul, hdet_eq] at h1
      linarith only [h1, h3, hprod]
    have ht_nn := abs_nonneg t
    have hΔ_nn := abs_nonneg (t ^ 2 - 4 * d)
    have hsq_nn := sq_nonneg (|t| + |t ^ 2 - 4 * d|)
    have hd_nn := abs_nonneg d
    have h00_bd : |B''.val 0 0| ≤ M := by
      dsimp only [M]; dsimp only [Δ] at hdiag_le
      linarith only [hdiag_le.1, ht_nn, hΔ_nn, hsq_nn, hd_nn]
    have h01_bd : |B''.val 0 1| ≤ M := by
      change |b''| ≤ M; dsimp only [M]; dsimp only [Δ] at hb_le
      linarith only [hb_le, ht_nn, hΔ_nn]
    have h10_bd : |B''.val 1 0| ≤ M := by
      change |c''| ≤ M; dsimp only [M]; dsimp only [Δ] at hc_le
      linarith only [hc_le, ht_nn, hΔ_nn, hsq_nn, hd_nn]
    have h11_bd : |B''.val 1 1| ≤ M := by
      dsimp only [M]; dsimp only [Δ] at hdiag_le
      linarith only [hdiag_le.2, ht_nn, hΔ_nn, hsq_nn, hd_nn]
    refine ⟨B'', isConj_iff.mpr ⟨C * U, by simp [B'', B', mul_assoc]⟩, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact h00_bd
    · exact h01_bd
    · exact h10_bd
    · exact h11_bd

/-- There are only finitely many conjugacy classes in `GL (Fin 2) ℤ` with a given non-parabolic
trace `t` and determinant `d` (`t ^ 2 ≠ 4 * d`). -/
theorem finite_conjClasses_gl2Z_of_trace_det (t d : ℤ) (hne : t ^ 2 ≠ 4 * d) :
    { c : ConjClasses (GL (Fin 2) ℤ) |
      ∃ B : GL (Fin 2) ℤ, B.val.trace = t ∧ B.val.det = d ∧ c = ConjClasses.mk B }.Finite := by
  let M : ℤ := 1 + |t| + |t ^ 2 - 4 * d| + (|t| + |t ^ 2 - 4 * d|) ^ 2 + |d|
  let S_box : Set (GL (Fin 2) ℤ) := { B | ∀ i j : Fin 2, B.val i j ∈ Set.Icc (-M) M }
  have hS_fin : S_box.Finite := by
    let T_mat : Set (Fin 2 → Fin 2 → ℤ) :=
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-M) M
    have hT_fin : T_mat.Finite :=
      Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M
    exact (hT_fin.subset (by rintro _ ⟨B, hB, rfl⟩ i _ j _; exact hB i j)).of_finite_image
      fun _ _ _ _ h ↦ Units.ext h
  refine (hS_fin.image ConjClasses.mk).subset ?_
  rintro c ⟨B, htr, hdet, rfl⟩
  obtain ⟨B'', hconj, hbd⟩ := gl2_conj_entry_bound t d hne B htr hdet
  exact ⟨B'', fun i j ↦ abs_le.mp (hbd i j), ConjClasses.mk_eq_mk_iff_isConj.mpr hconj⟩

/-! ### Theorem 5.2(1): Sharp repair of finiteness when `det(A - I) ≠ 0` -/

private lemma conj_mkAff_zero_of_det_sub_one_ne_zero {B : GL (Fin 2) ℤ}
    (hdet : (B.val - 1).det ≠ 0) (b : Torus2) : IsConj (mkAff B 0) (mkAff B b) := by
  obtain ⟨r, hr⟩ := matAct_surjective hdet b
  refine isConj_iff.mpr ⟨mkAff 1 (-r), ?_⟩
  rw [conj_mkAff, one_mul, inv_one, mul_one, matAct_map_zero, add_zero, matAct_neg, neg_neg,
    ← hr, matAct_sub_matrix, matAct_one]
  abel

/-- Sharp repair of Theorem 5.2(1) (`main.tex:716-717`): when `1` is not an eigenvalue of `A`
(`(A.val - 1).det ≠ 0`) and `A` is not parabolic, `liftSimilarConjClasses (mkAff A a)` is
finite. -/
theorem liftSimilarConjClasses_finite_of_not_parabolic {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) (hnp : ¬ IsParabolic A) (a : Torus2) :
    (liftSimilarConjClasses (mkAff A a)).Finite := by
  have hne : A.val.trace ^ 2 ≠ 4 * A.val.det := fun h ↦ hnp ((isParabolic_def A).mpr h)
  let inrHom : GL (Fin 2) ℤ →* AffTorus :=
    { toFun := fun B ↦ mkAff B 0, map_one' := rfl, map_mul' := fun _ _ ↦ by simp }
  let f := ConjClasses.map inrHom
  refine ((finite_conjClasses_gl2Z_of_trace_det A.val.trace A.val.det hne).image f).subset ?_
  intro c hc
  rw [mem_liftSimilarConjClasses_iff] at hc
  obtain ⟨h, hsim, rfl⟩ := hc
  obtain ⟨htr, hdet_eq⟩ := gl2_trace_det_eq_of_isLiftSimilar hsim
  have hdet_h : ((affLinear h).val - 1).det ≠ 0 := by
    rw [det_sub_one_eq, hdet_eq, htr, ← det_sub_one_eq]; exact hdet
  have hconj := conj_mkAff_zero_of_det_sub_one_ne_zero hdet_h (affTrans h)
  rw [mkAff_affLinear_affTrans] at hconj
  refine ⟨ConjClasses.mk (affLinear h), ⟨affLinear h, htr, hdet_eq, rfl⟩, ?_⟩
  dsimp only [f]
  rw [ConjClasses.map_mk]
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr hconj

/-- When `A = -1`, `liftSimilarConjClasses (mkAff (-1) a)` is the singleton
`{ConjClasses.mk (mkAff (-1) 0)}`. -/
theorem liftSimilarConjClasses_eq_singleton_of_neg_one (a : Torus2) :
    liftSimilarConjClasses (mkAff (-1) a) = {ConjClasses.mk (mkAff (-1) 0)} := by
  ext c
  rw [mem_liftSimilarConjClasses_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hsim, rfl⟩
    rw [isLiftSimilar_iff] at hsim
    obtain ⟨C, _, _, _, _, _, hmat, _⟩ := hsim
    have hneg1 : ((-1 : GL (Fin 2) ℤ).val.map (Int.cast : ℤ → ℝ)) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hB_R : (affLinear h).val.map (Int.cast : ℤ → ℝ) = -1 := by
      rw [affLinear_mkAff, hneg1, Matrix.mul_neg, Matrix.mul_one] at hmat
      calc (affLinear h).val.map (Int.cast : ℤ → ℝ)
          = ((affLinear h).val.map (Int.cast : ℤ → ℝ) * C.val) * C⁻¹.val := by
            rw [Matrix.mul_assoc, C.mul_inv, Matrix.mul_one]
        _ = (-C.val) * C⁻¹.val := by rw [← hmat]
        _ = -1 := by rw [Matrix.neg_mul, C.mul_inv]
    have hB_eq : affLinear h = -1 := by
      ext i j
      have hij := congrFun (congrFun hB_R i) j
      have hij' : ((affLinear h).val i j : ℝ) = (((-1 : GL (Fin 2) ℤ).val i j : ℤ) : ℝ) := by
        simpa [Matrix.map_apply] using hij.trans (congrFun (congrFun hneg1.symm i) j)
      exact_mod_cast hij'
    have hdet4 : ((-1 : GL (Fin 2) ℤ).val - 1).det ≠ 0 := by
      rw [det_sub_one_eq, Units.val_neg, Units.val_one, Matrix.det_neg, Matrix.trace_neg,
        Matrix.trace_one, Matrix.det_one, Fintype.card_fin]; norm_num
    have hdet_h : ((affLinear h).val - 1).det ≠ 0 := hB_eq ▸ hdet4
    have hconj := conj_mkAff_zero_of_det_sub_one_ne_zero hdet_h (affTrans h)
    rw [mkAff_affLinear_affTrans, hB_eq] at hconj
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj).symm
  · rintro rfl
    obtain ⟨a', ha'⟩ := toTorus2_surjective a
    refine ⟨mkAff (-1) 0, ?_, rfl⟩
    rw [isLiftSimilar_iff]
    refine ⟨1, -(1 / 2 : ℝ) • a', a', 0, ha', rfl, by simp, ?_⟩
    ext i; fin_cases i <;> simp <;> ring

/-- Combined sharp repair of Theorem 5.2(1): whenever `(A.val - 1).det ≠ 0` and either
`¬ IsParabolic A` or `A = -1`, `liftSimilarConjClasses (mkAff A a)` is finite. -/
theorem liftSimilarConjClasses_finite_of_det_sub_one_ne_zero {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) (hcond : ¬ IsParabolic A ∨ A = -1) (a : Torus2) :
    (liftSimilarConjClasses (mkAff A a)).Finite := by
  rcases hcond with hnp | rfl
  · exact liftSimilarConjClasses_finite_of_not_parabolic hdet hnp a
  · rw [liftSimilarConjClasses_eq_singleton_of_neg_one]; exact Set.finite_singleton _

/-! ### Theorem 5.2(2): Uncountability when `1` is an eigenvalue of `A` -/

private lemma unitAddCircle_not_countable_ls : ¬ Countable UnitAddCircle := by
  intro hcount
  let f : Set.Ico (0 : ℝ) 1 → UnitAddCircle := fun x ↦ (x.1 : UnitAddCircle)
  have hf_inj : Function.Injective f := fun x y hxy ↦ Subtype.ext <|
    AddCircle.injOn_coe_Ico (p := 1) 0
      (by rw [zero_add]; exact x.2) (by rw [zero_add]; exact y.2) hxy
  have hIco_count : Countable (Set.Ico (0 : ℝ) 1) := hf_inj.countable
  let g : Set.Ico (0 : ℝ) 1 × ℤ → ℝ := fun p ↦ p.1.1 + (p.2 : ℝ)
  have hg_surj : Function.Surjective g := fun x ↦
    ⟨(⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x⟩, ⌊x⌋), Int.fract_add_floor x⟩
  exact not_countable hg_surj.countable

/-- Theorem 5.2(2) (`main.tex:719`): whenever `1` is an eigenvalue of `affLinear g₀`
(`((affLinear g₀).val - 1).det = 0`), the lift-similarity class of `g₀` contains uncountably many
`AffTorus`-conjugacy classes. -/
theorem liftSimilarConjClasses_uncountable_of_det_sub_one_eq_zero (g₀ : AffTorus)
    (hdet : ((affLinear g₀).val - 1).det = 0) :
    ¬ (liftSimilarConjClasses g₀).Countable := by
  intro hcount
  let A := affLinear g₀; let a := affTrans g₀
  have hMdet : ((1 - A.val)ᵀ).det = 0 := by
    rw [Matrix.det_transpose, show (1 - A.val : Matrix (Fin 2) (Fin 2) ℤ) = -(A.val - 1) by abel,
      Matrix.det_neg, Fintype.card_fin, hdet, mul_zero]
  obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let φ : Torus2 →+ UnitAddCircle :=
    { toFun := fun x ↦ u 0 • x 0 + u 1 • x 1
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply, smul_add]; abel }
  have hφ_vanish : ∀ b : Torus2, φ (matAct (1 - A.val) b) = 0 := fun b ↦ by
    have h0 : (1 - A.val) 0 0 * u 0 + (1 - A.val) 1 0 * u 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hu_mul 0
    have h1 : (1 - A.val) 0 1 * u 0 + (1 - A.val) 1 1 * u 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hu_mul 1
    have hcalc : φ (matAct (1 - A.val) b) =
        ((1 - A.val) 0 0 * u 0 + (1 - A.val) 1 0 * u 1) • b 0 +
          ((1 - A.val) 0 1 * u 0 + (1 - A.val) 1 1 * u 1) • b 1 := by
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, matAct_apply, Fin.sum_univ_two,
        smul_add, add_zsmul, ← mul_zsmul]
      rw [mul_comm (u 0), mul_comm (u 1), mul_comm (u 0), mul_comm (u 1)]; abel
    rw [hcalc, h0, h1, zero_zsmul, zero_zsmul, add_zero]
  have hconj_φ : ∀ {x₁ x₂ : Torus2},
      ConjClasses.mk (mkAff A x₁) = ConjClasses.mk (mkAff A x₂) →
        ∃ B : GL (Fin 2) ℤ, φ x₂ = φ (matAct B.val x₁) := by
    intro x₁ x₂ hmk
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
    let B := affLinear g; let r := affTrans g
    have hconj : mkAff B r * mkAff A x₁ * (mkAff B r)⁻¹ = mkAff A x₂ := by
      rwa [mkAff_affLinear_affTrans]
    rw [conj_mkAff] at hconj
    have hBAB : B * A * B⁻¹ = A := congrArg affLinear hconj
    have hx₂ : -(matAct (B * A * B⁻¹).val r) + matAct B.val x₁ + r = x₂ :=
      congrArg affTrans hconj
    rw [hBAB] at hx₂
    have hx₂' : x₂ = matAct (1 - A.val) r + matAct B.val x₁ := by
      rw [← hx₂, matAct_sub_matrix, matAct_one]; abel
    exact ⟨B, by rw [hx₂', map_add, hφ_vanish r, zero_add]⟩
  obtain ⟨a₀', ha₀'⟩ := toTorus2_surjective a
  have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h; exact hu_ne (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  let i₀ : Fin 2 := if u 0 ≠ 0 then 0 else 1
  have hi₀ : u i₀ ≠ 0 := by
    dsimp only [i₀]
    split_ifs with h0
    · exact h0
    · exact hu01.resolve_left h0
  let e : Fin 2 → ℤ := fun i ↦ if i = i₀ then 1 else 0
  let a' : Fin 2 → ℝ :=
    if (u 0 : ℝ) * a₀' 0 + (u 1 : ℝ) * a₀' 1 = 0 then a₀' + fun i ↦ (e i : ℝ) else a₀'
  have ha' : toTorus2 a' = a := by
    by_cases hz : (u 0 : ℝ) * a₀' 0 + (u 1 : ℝ) * a₀' 1 = 0
    · simp only [a', hz, ↓reduceIte, map_add, ha₀', toTorus2_int, add_zero]
    · simp only [a', hz, ↓reduceIte, ha₀']
  let r : ℝ := (u 0 : ℝ) * a' 0 + (u 1 : ℝ) * a' 1
  have hr_ne : r ≠ 0 := by
    by_cases hz : (u 0 : ℝ) * a₀' 0 + (u 1 : ℝ) * a₀' 1 = 0
    · have he : (u 0 : ℝ) * (e 0 : ℝ) + (u 1 : ℝ) * (e 1 : ℝ) = (u i₀ : ℝ) := by
        by_cases h0 : u 0 = 0 <;> simp [i₀, e, h0]
      have hval : r = (u i₀ : ℝ) := by
        simp only [r, a', hz, ↓reduceIte, Pi.add_apply]; linear_combination hz + he
      rw [hval]; exact Int.cast_ne_zero.mpr hi₀
    · simp [r, a', hz]
  have hsim_scale : ∀ t : ℝ, t ≠ 0 → IsLiftSimilar g₀ (mkAff A (toTorus2 (t • a'))) := by
    intro t ht; rw [isLiftSimilar_iff]
    refine ⟨scalarGL2 t ht, 0, a', t • a', ha', rfl, ?_, ?_⟩
    · simp [scalarGL2_val, A]
    · simp [scalarGL2_val, Matrix.smul_mulVec]
  have hφ_scale : ∀ t : ℝ, φ (toTorus2 (t • a')) = ((t * r : ℝ) : UnitAddCircle) := fun t ↦ by
    have hsum : ((t * r : ℝ) : UnitAddCircle) =
        ((u 0 : ℝ) * (t * a' 0) : UnitAddCircle) + ((u 1 : ℝ) * (t * a' 1) : UnitAddCircle) := by
      rw [show t * r = (u 0 : ℝ) * (t * a' 0) + (u 1 : ℝ) * (t * a' 1) by dsimp [r]; ring]; rfl
    change u 0 • ((t * a' 0 : ℝ) : UnitAddCircle) + u 1 • ((t * a' 1 : ℝ) : UnitAddCircle) = _
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul, hsum]
  let S₀ : Set (ConjClasses AffTorus) :=
    { c ∈ liftSimilarConjClasses g₀ | ∃ x : Torus2, c = ConjClasses.mk (mkAff A x) }
  have hS₀_inst : Countable S₀ := hcount.mono fun _ hc ↦ hc.1
  have hGL_count : Countable (GL (Fin 2) ℤ) :=
    Function.Injective.countable (f := fun B : GL (Fin 2) ℤ ↦ fun i j : Fin 2 ↦ B.val i j)
      fun _ _ h ↦ Units.ext h
  let fUnion : Set UnitAddCircle :=
    ⋃ c : S₀, Set.range (fun B : GL (Fin 2) ℤ ↦ φ (matAct B.val c.2.2.choose))
  have huniv_sub : (Set.univ : Set UnitAddCircle) ⊆ insert 0 fUnion := by
    intro y _
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
      have ht0 : s / r ≠ 0 := div_ne_zero (fun h0 ↦ hy0 (by rw [h0]; rfl)) hr_ne
      let x := toTorus2 ((s / r) • a'); let c := ConjClasses.mk (mkAff A x)
      have hc : c ∈ S₀ := ⟨(mem_liftSimilarConjClasses_iff g₀ c).mpr
        ⟨mkAff A x, hsim_scale (s / r) ht0, rfl⟩, x, rfl⟩
      obtain ⟨B, hB⟩ := hconj_φ hc.2.choose_spec.symm
      have hφx : φ x = (s : UnitAddCircle) := by
        rw [show x = toTorus2 ((s / r) • a') from rfl, hφ_scale, div_mul_cancel₀ s hr_ne]
      rw [← hφx]; exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, B, hB.symm⟩
  exact unitAddCircle_not_countable_ls <| Set.countable_univ_iff.mp <|
    ((Set.countable_iUnion fun _ ↦ Set.countable_range _).insert 0).mono huniv_sub

/-- Theorem 5.2(2) (`\label{orbit counting}`(2), `main.tex:719`): under `GL(2, ℝ) ⋊ ℝ²`
lift-similarity, `liftSimilarConjClasses (mkAff A a)` is uncountable for every `A : GL (Fin 2) ℤ`
with eigenvalue `1` (even without assuming `A ≠ 1`). -/
theorem orbit_counting_part2 {A : GL (Fin 2) ℤ}
    (h1 : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (A.val.map Int.cast) *ᵥ v = v) (a : Torus2) :
    ¬ (liftSimilarConjClasses (mkAff A a)).Countable := by
  have hdet : ((affLinear (mkAff A a)).val - 1).det = 0 := by
    rw [affLinear_mkAff]; exact (one_eigenvalue_iff_det_sub_one_eq_zero A).mp h1
  exact liftSimilarConjClasses_uncountable_of_det_sub_one_eq_zero (mkAff A a) hdet

end Papers.arxiv_2601_15827
