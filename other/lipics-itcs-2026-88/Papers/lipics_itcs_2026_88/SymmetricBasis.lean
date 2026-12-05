module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Lower Bounds and Separations for Torus Polynomials", lipics-itcs-2026-88, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.88. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.lipics_itcs_2026_88.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
import PaperLib.NumberTheory.GeometryOfNumbers.Vaaler

/-!
# Symmetric Nullspace Basis, Gram Determinant, Shift Invariance, and Lattice Bounds

Formalization of Section 5 of Krishan and Vishwanathan (ITCS 2026):
- Lemma 25 (`lemma_25`, `mem_nullspace_symBinomMatrix_int_iff`): integral nullspace basis
  $\widehat{B}(n, d)$ of $\widehat{M}(n, d)$.
- Lemma 26 (`det_symBasisMatrix_transpose_mul_eq`, `lemma_26`,
  `lemma_26_d_zero_counterexample`): Gram determinant identity and $2^{c d^2 \log n}$ bound for
  $n \ge 2, 1 \le d \le n$.
- Lemma 27 (`shiftVec`, `lemma_27`): right-shift invariance of
  $\mathrm{nullspace}(\widehat{M}(n, d))$.
- Theorem 24 (`theorem_24`, `theorem_24_literal_counterexample`): Bombieri–Vaaler lattice bound.
- Lemma 29 (`lemma_29`, `lemma_29_literal_counterexample`): Minkowski $\ell^1$ lattice bound.
-/

public section

namespace Papers.lipics_itcs_2026_88

open PaperLib PaperLib.TorusPolynomial Cslib Cslib.BitString
open scoped BigOperators Matrix

/-! ### Section 1: Lemma 25 — Symmetric Nullspace Basis -/

private lemma binomialMatrix_eq (n d : ℕ) (j : Fin (d + 1)) (i : Fin (n + 1)) :
    binomialMatrix n d j i = ((i : ℕ).choose (j : ℕ) : ℝ) := rfl

private lemma symBasisMatrix_eq (n d : ℕ) (i : Fin (n + 1)) (k : Fin (n - d)) :
    symBasisMatrix n d i k =
      if k.val ≤ i.val then
        (-1 : ℝ) ^ (i.val - k.val) * ((d + 1).choose (i.val - k.val) : ℝ)
      else 0 := rfl

private lemma symBasisMatrixInt_eq (n d : ℕ) (i : Fin (n + 1)) (k : Fin (n - d)) :
    symBasisMatrixInt n d i k =
      if k.val ≤ i.val then
        (-1 : ℤ) ^ (i.val - k.val) * ((d + 1).choose (i.val - k.val) : ℤ)
      else 0 := rfl

private lemma l1Norm_eq {ι : Type*} [Fintype ι] (γ : ι → ℝ) :
    l1Norm γ = ∑ i : ι, |γ i| := rfl

private lemma symBinom_alt_sum_zero :
    ∀ m k j : ℕ, j < m →
      ∑ t ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ t * (m.choose t : ℝ) * ((k + t).choose j : ℝ) = 0
  | 0, _, _, hj => by omega
  | m + 1, k, 0, _ => by
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
      have h : ∑ t ∈ Finset.range (m + 2), (-1 : ℝ) ^ t * ((m + 1).choose t : ℝ) =
          ((-1 : ℝ) + 1) ^ (m + 1) := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [mul_comm]
      rw [h]; simp
  | m + 1, k, j + 1, hj => by
      have hih := symBinom_alt_sum_zero m k j (by omega)
      have hsplit :
          ∑ t ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ t * ((m + 1).choose t : ℝ) * ((k + t).choose (j + 1) : ℝ) =
          ∑ t ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ t * (m.choose t : ℝ) *
              (((k + t).choose (j + 1) : ℝ) - ((k + t + 1).choose (j + 1) : ℝ)) := by
        rw [Finset.sum_range_succ']
        have hzero : (-1 : ℝ) ^ 0 * ((m + 1).choose 0 : ℝ) * ((k + 0).choose (j + 1) : ℝ) =
            (-1 : ℝ) ^ 0 * (m.choose 0 : ℝ) * ((k + 0).choose (j + 1) : ℝ) := by simp
        have hsucc :
            ∑ t ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (t + 1) * ((m + 1).choose (t + 1) : ℝ) *
                ((k + (t + 1)).choose (j + 1) : ℝ) =
            (∑ t ∈ Finset.range m,
              (-1 : ℝ) ^ (t + 1) * (m.choose (t + 1) : ℝ) *
                ((k + (t + 1)).choose (j + 1) : ℝ)) -
            ∑ t ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ t * (m.choose t : ℝ) * ((k + t + 1).choose (j + 1) : ℝ) := by
          have hchoose : ∀ t ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (t + 1) * ((m + 1).choose (t + 1) : ℝ) *
                ((k + (t + 1)).choose (j + 1) : ℝ) =
              (-1 : ℝ) ^ (t + 1) * (m.choose (t + 1) : ℝ) *
                ((k + (t + 1)).choose (j + 1) : ℝ) -
              (-1 : ℝ) ^ t * (m.choose t : ℝ) * ((k + t + 1).choose (j + 1) : ℝ) := by
            intro t _
            rw [Nat.choose_succ_succ m t]; push_cast; rw [pow_succ]
            simp only [Nat.succ_eq_add_one]; ring
          rw [Finset.sum_congr rfl hchoose, Finset.sum_sub_distrib, Finset.sum_range_succ]
          simp
        rw [hzero, hsucc, sub_add_eq_add_sub]
        have h1 :
            (∑ t ∈ Finset.range m, (-1 : ℝ) ^ (t + 1) * (m.choose (t + 1) : ℝ) *
              ((k + (t + 1)).choose (j + 1) : ℝ)) +
            (-1 : ℝ) ^ 0 * (m.choose 0 : ℝ) * ((k + 0).choose (j + 1) : ℝ) =
            ∑ t ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ t * (m.choose t : ℝ) * ((k + t).choose (j + 1) : ℝ) := by
          rw [Finset.sum_range_succ']
        rw [h1, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hsplit]
      have hterm : ∀ t ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ t * (m.choose t : ℝ) *
            (((k + t).choose (j + 1) : ℝ) - ((k + t + 1).choose (j + 1) : ℝ)) =
          -((-1 : ℝ) ^ t * (m.choose t : ℝ) * ((k + t).choose j : ℝ)) := by
        intro t _
        rw [Nat.choose_succ_succ (k + t) j]; push_cast
        simp only [Nat.succ_eq_add_one]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, hih, neg_zero]

/-- Product identity $\widehat{M}(n, d) \widehat{B}(n, d) = 0$ (Lemma 25). -/
theorem symBinomMatrix_mul_symBasisMatrix (n d : ℕ) :
    binomialMatrix n d * symBasisMatrix n d = 0 := by
  ext j k
  simp only [binomialMatrix_mul_apply, symBasisMatrix_eq, Matrix.zero_apply]
  have hkd : k.val + (d + 1) ≤ n := by omega
  let f : Fin (n + 1) → ℝ := fun i ↦ (i.val.choose j.val : ℝ) *
    (if k.val ≤ i.val then (-1 : ℝ) ^ (i.val - k.val) * ((d + 1).choose (i.val - k.val) : ℝ)
      else 0)
  let g : Fin (d + 2) → Fin (n + 1) := fun t ↦ ⟨k.val + t.val, by omega⟩
  have hsub : ∑ i : Fin (n + 1), f i = ∑ i ∈ Finset.univ.image g, f i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, g] at hi
    by_cases hle : k.val ≤ i.val
    · have hgt : d + 1 < i.val - k.val := by
        by_contra! hle_d
        have hlt : i.val - k.val < d + 2 := by omega
        have := i.isLt
        have hval : (g ⟨i.val - k.val, hlt⟩).val = i.val := by dsimp [g]; omega
        exact hi ⟨i.val - k.val, hlt⟩ (Fin.ext hval)
      simp [f, hle, Nat.choose_eq_zero_of_lt hgt]
    · simp [f, hle]
  have hinj : Function.Injective g := fun t₁ t₂ h ↦ by
    simp only [Fin.ext_iff, g] at h; exact Fin.ext (by omega)
  change ∑ i : Fin (n + 1), f i = 0
  rw [hsub, Finset.sum_image (fun t₁ _ t₂ _ h ↦ hinj h)]
  have hfg : ∑ t : Fin (d + 2), f (g t) = ∑ t : Fin (d + 2),
      (-1 : ℝ) ^ t.val * ((d + 1).choose t.val : ℝ) * ((k.val + t.val).choose j.val : ℝ) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [f, g, le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left]; ring
  have hrange :
      ∑ t : Fin (d + 2), (-1 : ℝ) ^ t.val * ((d + 1).choose t.val : ℝ) *
        ((k.val + t.val).choose j.val : ℝ) =
      ∑ t ∈ Finset.range (d + 2),
        (-1 : ℝ) ^ t * ((d + 1).choose t : ℝ) * ((k.val + t).choose j.val : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun t ↦
      (-1 : ℝ) ^ t * ((d + 1).choose t : ℝ) * ((k.val + t).choose j.val : ℝ)) (d + 2)
  rw [hfg, hrange]
  exact symBinom_alt_sum_zero (d + 1) k.val j.val (by omega)

private lemma lowerTri_mulVec_eq_zero {m : ℕ} {R : Type*} [Ring R]
    {L : Matrix (Fin m) (Fin m) R} (h0 : ∀ i k : Fin m, i < k → L i k = 0)
    (h1 : ∀ i : Fin m, L i i = 1) {x : Fin m → R} (hx : L *ᵥ x = 0) : x = 0 := by
  have hstrong : ∀ r : ℕ, ∀ hr : r < m, x ⟨r, hr⟩ = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      have hrow := congrFun hx ⟨r, hr⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, hr⟩ : Fin m))] at hrow
      have hsum : ∑ k ∈ Finset.univ.erase (⟨r, hr⟩ : Fin m), L ⟨r, hr⟩ k * x k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1) with hlt | hgt
        · rw [show k = ⟨k.val, k.isLt⟩ from rfl, ih k.val hlt k.isLt, mul_zero]
        · rw [h0 ⟨r, hr⟩ k (Fin.mk_lt_mk.mpr hgt), zero_mul]
      rw [hsum, add_zero, h1 ⟨r, hr⟩, one_mul] at hrow
      exact hrow
  funext i; exact hstrong i.val i.isLt

private def lowerTriSolve {m : ℕ} {R : Type*} [Ring R]
    (L : Matrix (Fin m) (Fin m) R) (y : Fin m → R) : ℕ → R
  | i =>
      if hi : i < m then
        y ⟨i, hi⟩ - ∑ k : Fin i, L ⟨i, hi⟩ ⟨k.val, by omega⟩ * lowerTriSolve L y k.val
      else 0
termination_by i => i
decreasing_by exact k.isLt

private lemma lowerTri_exists_mulVec_eq {m : ℕ} {R : Type*} [Ring R]
    {L : Matrix (Fin m) (Fin m) R} (h0 : ∀ i k : Fin m, i < k → L i k = 0)
    (h1 : ∀ i : Fin m, L i i = 1) (y : Fin m → R) :
    ∃ x : Fin m → R, L *ᵥ x = y := by
  refine ⟨fun k ↦ lowerTriSolve L y k.val, ?_⟩
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  let g : Fin i.val → Fin m := fun k ↦ ⟨k.val, by omega⟩
  have hinj : Function.Injective g := fun k₁ k₂ h ↦ by
    simp only [Fin.ext_iff, g] at h; exact Fin.ext h
  have himg_sub : Finset.univ.image g ⊆ Finset.univ.erase i := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨k', _, rfl⟩
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt k'.isLt, Finset.mem_univ _⟩
  have herase :
      ∑ k ∈ Finset.univ.erase i, L i k * lowerTriSolve L y k.val =
      ∑ k : Fin i.val, L i ⟨k.val, by omega⟩ * lowerTriSolve L y k.val := by
    have hsub : ∑ k ∈ Finset.univ.erase i, L i k * lowerTriSolve L y k.val =
        ∑ k ∈ Finset.univ.image g, L i k * lowerTriSolve L y k.val := by
      symm
      refine Finset.sum_subset himg_sub fun k hk hnot ↦ ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, g] at hnot
      have hge : i.val < k.val := by
        by_contra! hle
        exact hnot ⟨k.val, lt_of_le_of_ne hle (Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1)⟩ rfl
      rw [h0 i k hge, zero_mul]
    rw [hsub, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h)]
  rw [herase, h1 i, one_mul]
  have hval : lowerTriSolve L y i.val =
      y i - ∑ k : Fin i.val, L i ⟨k.val, by omega⟩ * lowerTriSolve L y k.val := by
    rw [lowerTriSolve]
    split_ifs with h
    · rfl
    · exact absurd i.isLt h
  rw [hval]; abel

private lemma upperTri_mulVec_eq_zero {m : ℕ} {R : Type*} [Ring R]
    {U : Matrix (Fin m) (Fin m) R} (h0 : ∀ i k : Fin m, k < i → U i k = 0)
    (h1 : ∀ i : Fin m, U i i = 1) {x : Fin m → R} (hx : U *ᵥ x = 0) : x = 0 := by
  have hstrong : ∀ d : ℕ, ∀ i : Fin m, m - 1 - i.val = d → x i = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hd
      have hrow := congrFun hx i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      have hsum : ∑ k ∈ Finset.univ.erase i, U i k * x k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1) with hlt | hgt
        · rw [h0 i k (Fin.mk_lt_mk.mpr hlt), zero_mul]
        · have := k.isLt
          rw [ih (m - 1 - k.val) (by omega) k rfl, mul_zero]
      rw [hsum, add_zero, h1 i, one_mul] at hrow; exact hrow
  funext i; exact hstrong (m - 1 - i.val) i rfl

private def symBinomLower (n d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun j r ↦ if r.val ≤ j.val then ((n - d).choose (j.val - r.val) : ℝ) else 0

private def symBinomUpper (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun r t ↦ (t.val.choose r.val : ℝ)

private def symBinomBotMatrix (n d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun j t ↦ (((n - d + t.val).choose j.val : ℕ) : ℝ)

private lemma symBinomBotMatrix_eq_mul (n d : ℕ) :
    symBinomBotMatrix n d = symBinomLower n d * symBinomUpper d := by
  ext j t
  simp only [symBinomBotMatrix, symBinomLower, symBinomUpper, Matrix.mul_apply, Matrix.of_apply]
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (n - d).choose a * t.val.choose b)]
  push_cast
  have hsub :
      ∑ r : Fin (d + 1), (if r.val ≤ j.val then ((n - d).choose (j.val - r.val) : ℝ) else 0) *
          (t.val.choose r.val : ℝ) =
      ∑ r ∈ Finset.range (j.val + 1),
        ((n - d).choose (j.val - r) : ℝ) * (t.val.choose r : ℝ) := by
    have hrange :
        ∑ r : Fin (d + 1),
          (if r.val ≤ j.val then ((n - d).choose (j.val - r.val) : ℝ) else 0) *
            (t.val.choose r.val : ℝ) =
        ∑ r ∈ Finset.range (d + 1),
          (if r ≤ j.val then ((n - d).choose (j.val - r) : ℝ) else 0) *
            (t.val.choose r : ℝ) :=
      Fin.sum_univ_eq_sum_range (fun r ↦
        (if r ≤ j.val then ((n - d).choose (j.val - r) : ℝ) else 0) * (t.val.choose r : ℝ))
        (d + 1)
    have hj_lt := j.isLt
    have hrange' :
        ∑ r ∈ Finset.range (d + 1),
          (if r ≤ j.val then ((n - d).choose (j.val - r) : ℝ) else 0) * (t.val.choose r : ℝ) =
        ∑ r ∈ Finset.range ((j.val + 1) + (d - j.val)),
          (if r ≤ j.val then ((n - d).choose (j.val - r) : ℝ) else 0) * (t.val.choose r : ℝ) := by
      congr 2; omega
    rw [hrange, hrange', Finset.sum_range_add]
    have hzero : ∑ r ∈ Finset.range (d - j.val),
        (if j.val + 1 + r ≤ j.val then
          ((n - d).choose (j.val - (j.val + 1 + r)) : ℝ) else 0) *
          (t.val.choose (j.val + 1 + r) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h)]
  rw [hsub, ← Finset.sum_range_reflect
    (fun r ↦ ((n - d).choose (j.val - r) : ℝ) * (t.val.choose r : ℝ)) (j.val + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [show j.val - (j.val + 1 - 1 - r) = r by omega, show j.val + 1 - 1 - r = j.val - r by omega]

private lemma symBinomBotMatrix_det (n d : ℕ) : (symBinomBotMatrix n d).det = 1 := by
  rw [symBinomBotMatrix_eq_mul, Matrix.det_mul]
  have hL : (symBinomLower n d).IsLowerTriangular := fun j r hr ↦ by
    have hr' : j < r := hr
    simp only [symBinomLower, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd (Fin.val_le_of_le hle) (not_le.mpr hr')
  have hU : (symBinomUpper d).IsUpperTriangular := fun r t ht ↦ by
    simp only [symBinomUpper, Matrix.of_apply]
    exact_mod_cast Nat.choose_eq_zero_of_lt ht
  rw [Matrix.det_of_isLowerTriangular _ hL, Matrix.det_of_isUpperTriangular hU]
  have hLp : ∏ j : Fin (d + 1), symBinomLower n d j j = 1 :=
    Finset.prod_eq_one fun j _ ↦ by simp [symBinomLower]
  have hUp : ∏ r : Fin (d + 1), symBinomUpper d r r = 1 :=
    Finset.prod_eq_one fun r _ ↦ by simp [symBinomUpper]
  rw [hLp, hUp, mul_one]

private lemma symBinomBotMatrix_mulVec_eq_zero (n d : ℕ) {v : Fin (d + 1) → ℝ}
    (hv : symBinomBotMatrix n d *ᵥ v = 0) : v = 0 := by
  rw [symBinomBotMatrix_eq_mul, ← Matrix.mulVec_mulVec] at hv
  have hU := lowerTri_mulVec_eq_zero (L := symBinomLower n d)
    (fun j r hr ↦ by simp [symBinomLower, not_le.mpr hr])
    (fun j ↦ by simp [symBinomLower]) hv
  exact upperTri_mulVec_eq_zero (U := symBinomUpper d)
    (fun r t ht ↦ by simp [symBinomUpper, Nat.choose_eq_zero_of_lt ht])
    (fun r ↦ by simp [symBinomUpper]) hU

private lemma symBinomMatrix_mulVec_eq_zero_of_top_zero (n d : ℕ) (hd : d ≤ n)
    {w : Fin (n + 1) → ℝ} (hw_mul : binomialMatrix n d *ᵥ w = 0)
    (hw_top : ∀ i : Fin (n - d), w ⟨i.val, by omega⟩ = 0) : w = 0 := by
  let wBot : Fin (d + 1) → ℝ := fun t ↦ w ⟨n - d + t.val, by omega⟩
  have hwBot_mul : symBinomBotMatrix n d *ᵥ wBot = 0 := by
    funext j
    have hrow := congrFun hw_mul j
    rw [binomialMatrix_mulVec_apply] at hrow
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
    let e : Fin ((n - d) + (d + 1)) ≃ Fin (n + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add] at hrow
    have htop_zero : ∑ i : Fin (n - d), ((e (Fin.castAdd (d + 1) i)).val.choose j.val : ℝ) *
        w (e (Fin.castAdd (d + 1) i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have he : e (Fin.castAdd (d + 1) i) = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [he, hw_top i, mul_zero]
    rw [htop_zero, zero_add] at hrow
    convert hrow using 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have he : e (Fin.natAdd (n - d) t) = ⟨n - d + t.val, by omega⟩ := Fin.ext rfl
    rw [he]; rfl
  have hwBot_zero := symBinomBotMatrix_mulVec_eq_zero n d hwBot_mul
  funext i
  by_cases hi : i.val < n - d
  · exact hw_top ⟨i.val, hi⟩
  · have := i.isLt
    have hidx : n - d + (i.val - (n - d)) < n + 1 := by omega
    have hbot := congrFun hwBot_zero ⟨i.val - (n - d), by omega⟩
    have hval : (⟨n - d + (i.val - (n - d)), hidx⟩ : Fin (n + 1)).val = i.val := by
      dsimp only; omega
    simpa [wBot, Fin.ext hval] using hbot

/-- Columns of $\widehat{B}(n, d)$ are linearly independent over $\mathbb{R}$ (Lemma 25). -/
theorem linearIndependent_col_symBasisMatrix (n d : ℕ) :
    LinearIndependent ℝ (symBasisMatrix n d).col := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let L : Matrix (Fin (n - d)) (Fin (n - d)) ℝ :=
    Matrix.of fun i k ↦ symBasisMatrix n d ⟨i.val, by omega⟩ k
  have hL_mul : L *ᵥ c = 0 := by
    funext i
    simpa [L, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using congrFun hc ⟨i.val, by omega⟩
  exact congrFun (lowerTri_mulVec_eq_zero (L := L)
    (fun i k hik ↦ by simp [L, symBasisMatrix_eq, not_le.mpr hik])
    (fun i ↦ by simp [L, symBasisMatrix_eq]) hL_mul)

/-- Vector membership characterization of $\mathrm{nullspace}(\widehat{M}(n, d))$ via
$\widehat{B}(n, d)$. -/
theorem mem_nullspace_symBinomMatrix_iff (n d : ℕ) (hd : d ≤ n) (ψ : Fin (n + 1) → ℝ) :
    binomialMatrix n d *ᵥ ψ = 0 ↔ ∃ x : Fin (n - d) → ℝ, symBasisMatrix n d *ᵥ x = ψ := by
  constructor
  · intro hψ
    let L : Matrix (Fin (n - d)) (Fin (n - d)) ℝ :=
      Matrix.of fun i k ↦ symBasisMatrix n d ⟨i.val, by omega⟩ k
    obtain ⟨x, hx⟩ := lowerTri_exists_mulVec_eq (L := L)
      (fun i k hik ↦ by simp [L, symBasisMatrix_eq, not_le.mpr hik])
      (fun i ↦ by simp [L, symBasisMatrix_eq]) (fun i ↦ ψ ⟨i.val, by omega⟩)
    refine ⟨x, ?_⟩
    let w : Fin (n + 1) → ℝ := ψ - symBasisMatrix n d *ᵥ x
    have hw_top : ∀ i : Fin (n - d), w ⟨i.val, by omega⟩ = 0 := fun i ↦ by
      have hrow := congrFun hx i
      simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply] at hrow
      simp only [w, Pi.sub_apply, Matrix.mulVec, dotProduct, hrow, sub_self]
    have hw_mul : binomialMatrix n d *ᵥ w = 0 := by
      simp only [w, Matrix.mulVec_sub, hψ, zero_sub, neg_eq_zero]
      rw [Matrix.mulVec_mulVec, symBinomMatrix_mul_symBasisMatrix, Matrix.zero_mulVec]
    have hw_zero := symBinomMatrix_mulVec_eq_zero_of_top_zero n d hd hw_mul hw_top
    funext i
    have hi := congrFun hw_zero i
    simp only [w, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi; exact hi.symm
  · rintro ⟨x, rfl⟩
    rw [Matrix.mulVec_mulVec, symBinomMatrix_mul_symBasisMatrix, Matrix.zero_mulVec]

/-- **Lemma 25**: the columns of $\widehat{B}(n, d)$ form a basis of
$\mathrm{nullspace}(\widehat{M}(n, d))$ whenever $d \le n$. -/
theorem lemma_25 (n d : ℕ) (hd : d ≤ n) :
    LinearIndependent ℝ (symBasisMatrix n d).col ∧
      Submodule.span ℝ (Set.range (symBasisMatrix n d).col) =
        LinearMap.ker (Matrix.mulVecLin (binomialMatrix n d)) := by
  refine ⟨linearIndependent_col_symBasisMatrix n d, ?_⟩
  ext ψ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_nullspace_symBinomMatrix_iff n d hd ψ,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]⟩

/-- Integral nullspace characterization: integer vectors in $\mathrm{nullspace}(\widehat{M}(n, d))$
are precisely $\mathbb{Z}$-linear combinations of columns of $\widehat{B}_{\mathbb{Z}}(n, d)$
(Lemma 25). -/
theorem mem_nullspace_symBinomMatrix_int_iff (n d : ℕ) (hd : d ≤ n) (ψ : Fin (n + 1) → ℤ) :
    binomialMatrix n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ↔
      ∃ z : Fin (n - d) → ℤ, symBasisMatrixInt n d *ᵥ z = ψ := by
  constructor
  · intro hψ
    let L : Matrix (Fin (n - d)) (Fin (n - d)) ℤ :=
      Matrix.of fun i k ↦ symBasisMatrixInt n d ⟨i.val, by omega⟩ k
    obtain ⟨z, hz⟩ := lowerTri_exists_mulVec_eq (L := L)
      (fun i k hik ↦ by simp [L, symBasisMatrixInt_eq, not_le.mpr hik])
      (fun i ↦ by simp [L, symBasisMatrixInt_eq]) (fun i ↦ ψ ⟨i.val, by omega⟩)
    refine ⟨z, ?_⟩
    let w : Fin (n + 1) → ℤ := ψ - symBasisMatrixInt n d *ᵥ z
    have hw_top : ∀ i : Fin (n - d), w ⟨i.val, by omega⟩ = 0 := fun i ↦ by
      have hrow := congrFun hz i
      simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply] at hrow
      simp only [w, Pi.sub_apply, Matrix.mulVec, dotProduct, hrow, sub_self]
    have hw_real : (fun i ↦ (w i : ℝ)) =
        (fun i ↦ (ψ i : ℝ)) - symBasisMatrix n d *ᵥ (fun k ↦ (z k : ℝ)) := by
      funext i
      simp only [w, Pi.sub_apply, Int.cast_sub, symBasisMatrix_eq_map_int, Matrix.mulVec,
        dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    have hw_mul : binomialMatrix n d *ᵥ (fun i ↦ (w i : ℝ)) = 0 := by
      rw [hw_real, Matrix.mulVec_sub, hψ, zero_sub, neg_eq_zero, Matrix.mulVec_mulVec,
        symBinomMatrix_mul_symBasisMatrix, Matrix.zero_mulVec]
    have hw_zero := symBinomMatrix_mulVec_eq_zero_of_top_zero n d hd hw_mul
      (fun i ↦ by simp [hw_top i])
    funext i
    have hi := congrFun hw_zero i
    simp only [w, Pi.sub_apply, Pi.zero_apply, Int.cast_eq_zero, sub_eq_zero] at hi; exact hi.symm
  · rintro ⟨z, rfl⟩
    have hcast : (fun i ↦ ((symBasisMatrixInt n d *ᵥ z) i : ℝ)) =
        symBasisMatrix n d *ᵥ (fun k ↦ (z k : ℝ)) := funext fun i ↦ by
      simp [symBasisMatrix_eq_map_int, Matrix.mulVec, dotProduct]
    rw [hcast, Matrix.mulVec_mulVec, symBinomMatrix_mul_symBasisMatrix, Matrix.zero_mulVec]

/-! ### Section 2: Lemma 26 — Gram Determinant Identity and Bound -/

/-- Exact Gram determinant identity
$\det(\widehat{B}(n, d)^\top \widehat{B}(n, d)) = \det(\widehat{M}(n, d) \widehat{M}(n, d)^\top)$
for $d \le n$. -/
theorem det_symBasisMatrix_transpose_mul_eq (n d : ℕ) (hd : d ≤ n) :
    ((symBasisMatrix n d)ᵀ * symBasisMatrix n d).det =
      (binomialMatrix n d * (binomialMatrix n d)ᵀ).det := by
  let m := n - d
  let e : Fin (m + (d + 1)) ≃ Fin (n + 1) := finCongr (by omega)
  let Btop : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i k ↦ symBasisMatrix n d ⟨i.val, by omega⟩ k
  let Bbot : Matrix (Fin (d + 1)) (Fin m) ℝ :=
    Matrix.of fun i k ↦ symBasisMatrix n d ⟨m + i.val, by omega⟩ k
  let Mtop : Matrix (Fin (d + 1)) (Fin m) ℝ :=
    Matrix.of fun j i ↦ binomialMatrix n d j ⟨i.val, by omega⟩
  let Mbot : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := symBinomBotMatrix n d
  let Msq : Matrix (Fin m ⊕ Fin (d + 1)) (Fin m ⊕ Fin (d + 1)) ℝ :=
    Matrix.fromBlocks Btopᵀ Bbotᵀ Mtop Mbot
  let Csq : Matrix (Fin m ⊕ Fin (d + 1)) (Fin m ⊕ Fin (d + 1)) ℝ :=
    Matrix.fromBlocks Btop 0 Bbot 1
  have hsum_split : ∀ f : Fin (n + 1) → ℝ,
      ∑ i : Fin (n + 1), f i =
        (∑ i : Fin m, f ⟨i.val, by omega⟩) + ∑ i : Fin (d + 1), f ⟨m + i.val, by omega⟩ := by
    intro f; rw [← Equiv.sum_comp e, Fin.sum_univ_add]; rfl
  have hBB : Btopᵀ * Btop + Bbotᵀ * Bbot = (symBasisMatrix n d)ᵀ * symBasisMatrix n d := by
    ext k₁ k₂; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Btop, Bbot,
      Matrix.of_apply]
    exact (hsum_split fun i ↦ symBasisMatrix n d i k₁ * symBasisMatrix n d i k₂).symm
  have hMM : Mtop * Mtopᵀ + Mbot * Mbotᵀ = binomialMatrix n d * (binomialMatrix n d)ᵀ := by
    ext j₁ j₂; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Mtop, Mbot,
      symBinomBotMatrix, Matrix.of_apply, binomialMatrix_eq]
    simpa [binomialMatrix_eq] using
      (hsum_split fun i ↦ binomialMatrix n d j₁ i * binomialMatrix n d j₂ i).symm
  have hMB : Mtop * Btop + Mbot * Bbot = 0 := by
    have hzero := symBinomMatrix_mul_symBasisMatrix n d
    ext j k
    have hjk := congrFun (congrFun hzero j) k
    rw [binomialMatrix_mul_apply, Matrix.zero_apply] at hjk
    simp only [Matrix.add_apply, Matrix.mul_apply, Mtop, Mbot, Btop, Bbot, symBinomBotMatrix,
      Matrix.of_apply, binomialMatrix_eq]
    rw [← hsum_split fun i ↦ (i.val.choose j.val : ℝ) * symBasisMatrix n d i k]; exact hjk
  have hBM : Btopᵀ * Mtopᵀ + Bbotᵀ * Mbotᵀ = 0 := by
    have ht : Btopᵀ * Mtopᵀ + Bbotᵀ * Mbotᵀ = (Mtop * Btop + Mbot * Bbot)ᵀ := by
      simp [Matrix.transpose_add, Matrix.transpose_mul]
    rw [ht, hMB, Matrix.transpose_zero]
  have hMsq_mul_T : Msq * Msqᵀ =
      Matrix.fromBlocks ((symBasisMatrix n d)ᵀ * symBasisMatrix n d) 0 0
        (binomialMatrix n d * (binomialMatrix n d)ᵀ) := by
    simp only [Msq, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
      Matrix.fromBlocks_multiply]
    rw [hBB, hBM, hMB, hMM]
  have hMsq_Csq : Msq * Csq =
      Matrix.fromBlocks ((symBasisMatrix n d)ᵀ * symBasisMatrix n d) Bbotᵀ 0 Mbot := by
    simp only [Msq, Csq, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add]
    rw [hBB, hMB]
  have hBtop_det : Btop.det = 1 := by
    have hL : Btop.IsLowerTriangular := fun i k hik ↦ by
      have hik' : i < k := hik
      simp only [Btop, Matrix.of_apply, symBasisMatrix_eq]
      exact ite_eq_right_iff.mpr fun hle ↦ absurd (Fin.val_le_of_le hle) (not_le.mpr hik')
    rw [Matrix.det_of_isLowerTriangular _ hL]
    exact Finset.prod_eq_one fun i _ ↦ by simp [Btop, symBasisMatrix_eq]
  have hCsq_det : Csq.det = 1 := by
    simp only [Csq, Matrix.det_fromBlocks_zero₁₂, hBtop_det, Matrix.det_one, mul_one]
  have hMsq_det : Msq.det = ((symBasisMatrix n d)ᵀ * symBasisMatrix n d).det := by
    have hdet := congrArg Matrix.det hMsq_Csq
    rw [Matrix.det_mul, hCsq_det, mul_one, Matrix.det_fromBlocks_zero₂₁] at hdet
    simpa [Mbot, symBinomBotMatrix_det] using hdet
  have hsq : Msq.det * Msq.det = ((symBasisMatrix n d)ᵀ * symBasisMatrix n d).det *
      (binomialMatrix n d * (binomialMatrix n d)ᵀ).det := by
    have hdet := congrArg Matrix.det hMsq_mul_T
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁] at hdet; exact hdet
  rw [hMsq_det] at hsq
  exact mul_left_cancel₀
    (Matrix.det_transpose_mul_pos (linearIndependent_col_symBasisMatrix n d)).ne' hsq

private lemma nat_factorial_succ_le_pow (d : ℕ) : (d + 1).factorial ≤ (d + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      calc (d + 2).factorial = (d + 2) * (d + 1).factorial := Nat.factorial_succ (d + 1)
        _ ≤ (d + 2) * (d + 1) ^ d := Nat.mul_le_mul_left _ ih
        _ ≤ (d + 2) * (d + 2) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
        _ = (d + 2) ^ (d + 1) := by ring

private lemma choose_le_pow_real {i j n d : ℕ} (hi : i ≤ n) (hj : j ≤ d) (hn : 1 ≤ n) :
    (i.choose j : ℝ) ≤ (n : ℝ) ^ d := by
  exact_mod_cast le_trans (Nat.choose_le_pow i j)
    (le_trans (Nat.pow_le_pow_left hi j) (Nat.pow_le_pow_right hn hj))

/-- Explicit-constant Gram determinant upper bound (Lemma 26): for $2 \le n$ and $1 \le d \le n$,
$\det(\widehat{B}(n, d)^\top \widehat{B}(n, d)) \le 2^{15 d^2 \log n}$. -/
theorem det_symBasisMatrix_transpose_mul_le (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ((symBasisMatrix n d)ᵀ * symBasisMatrix n d).det ≤
      (2 : ℝ) ^ ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  rw [det_symBasisMatrix_transpose_mul_eq n d hdn]
  let G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := binomialMatrix n d * (binomialMatrix n d)ᵀ
  have hn1 : 1 ≤ n := by omega
  have hG_bound : ∀ j k : Fin (d + 1), |G j k| ≤ (n : ℝ) ^ (2 * d + 2) := by
    intro j k
    have hnonneg : 0 ≤ G j k := by
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, binomialMatrix_eq]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [abs_of_nonneg hnonneg]
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, binomialMatrix_eq]
    have hterm : ∀ i : Fin (n + 1),
        (i.val.choose j.val : ℝ) * (i.val.choose k.val : ℝ) ≤ (n : ℝ) ^ (2 * d) := fun i ↦ by
      have hj := choose_le_pow_real (j := j.val) (d := d) (Nat.lt_succ_iff.mp i.isLt)
        (by omega) hn1
      have hk := choose_le_pow_real (j := k.val) (d := d) (Nat.lt_succ_iff.mp i.isLt)
        (by omega) hn1
      calc (i.val.choose j.val : ℝ) * (i.val.choose k.val : ℝ)
          ≤ (n : ℝ) ^ d * (n : ℝ) ^ d := mul_le_mul hj hk (by positivity) (by positivity)
        _ = (n : ℝ) ^ (2 * d) := by rw [← pow_add, two_mul]
    have hn_sq : (n + 1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h : n + 1 ≤ n * n := by nlinarith
      exact_mod_cast (by simpa [sq] using h : (n + 1 : ℕ) ≤ n ^ 2)
    calc ∑ i : Fin (n + 1), (i.val.choose j.val : ℝ) * (i.val.choose k.val : ℝ)
        ≤ ∑ _i : Fin (n + 1), (n : ℝ) ^ (2 * d) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n + 1 : ℝ) * (n : ℝ) ^ (2 * d) := by simp
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * d) := mul_le_mul_of_nonneg_right hn_sq (by positivity)
      _ = (n : ℝ) ^ (2 * d + 2) := by rw [← pow_add, add_comm 2 (2 * d)]
  have hdet_le : G.det ≤ ((d + 1).factorial : ℝ) * ((n : ℝ) ^ (2 * d + 2)) ^ (d + 1) := by
    calc G.det ≤ |G.det| := le_abs_self _
      _ ≤ ∑ σ : Equiv.Perm (Fin (d + 1)),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin (d + 1), G (σ j) j| := by
          rw [Matrix.det_apply' G]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin (d + 1)), ((n : ℝ) ^ (2 * d + 2)) ^ (d + 1) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [abs_mul, hsign, one_mul, Finset.abs_prod]
          calc ∏ j : Fin (d + 1), |G (σ j) j|
              ≤ ∏ _j : Fin (d + 1), (n : ℝ) ^ (2 * d + 2) := by
                gcongr with j _
                exact hG_bound (σ j) j
            _ = ((n : ℝ) ^ (2 * d + 2)) ^ (d + 1) := by simp
      _ = ((d + 1).factorial : ℝ) * ((n : ℝ) ^ (2 * d + 2)) ^ (d + 1) := by simp [Fintype.card_perm]
  have hfact_le : ((d + 1).factorial : ℝ) ≤ (n : ℝ) ^ (2 * d) := by
    have h3 : (d + 1) ^ d ≤ (n ^ 2) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    rw [← pow_mul] at h3
    exact_mod_cast le_trans (nat_factorial_succ_le_pow d) h3
  have hn_pow_le : G.det ≤ (n : ℝ) ^ (10 * d ^ 2) := by
    have hexp_le : 2 * d + (2 * d + 2) * (d + 1) ≤ 10 * d ^ 2 := by nlinarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    calc G.det ≤ ((d + 1).factorial : ℝ) * ((n : ℝ) ^ (2 * d + 2)) ^ (d + 1) := hdet_le
      _ ≤ (n : ℝ) ^ (2 * d) * ((n : ℝ) ^ (2 * d + 2)) ^ (d + 1) :=
          mul_le_mul_of_nonneg_right hfact_le (by positivity)
      _ = (n : ℝ) ^ (2 * d + (2 * d + 2) * (d + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ (n : ℝ) ^ (10 * d ^ 2) := pow_le_pow_right₀ hn_ge1 hexp_le
  have hlog2 : (10 : ℝ) ≤ 15 * Real.log 2 := by
    have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos 1]
    have hlog_lt : 2 < 3 * Real.log 2 := by
      have h := Real.log_lt_log (Real.exp_pos 2) hexp2
      rw [Real.log_exp, Real.log_pow] at h; simpa using h
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  calc G.det ≤ (n : ℝ) ^ (10 * d ^ 2) := hn_pow_le
    _ = Real.exp (((10 * d ^ 2 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
    _ ≤ Real.exp ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log 2) := by
        refine Real.exp_le_exp.mpr ?_; push_cast
        have h1 : 10 * (d : ℝ) ^ 2 ≤ 15 * Real.log 2 * (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hlog2 (sq_nonneg _)
        nlinarith
    _ = (2 : ℝ) ^ ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]

/-- **Lemma 26**: there exists a constant $c > 0$ such that for all $n \ge 2$ and $1 \le d \le n$,
$\det(\widehat{B}(n, d)^\top \widehat{B}(n, d)) \le 2^{c d^2 \log n}$. -/
theorem lemma_26 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n d : ℕ, 2 ≤ n → 1 ≤ d → d ≤ n →
        ((symBasisMatrix n d)ᵀ * symBasisMatrix n d).det ≤
          (2 : ℝ) ^ (c * (d : ℝ) ^ 2 * Real.log (n : ℝ)) :=
  ⟨15, by norm_num, det_symBasisMatrix_transpose_mul_le⟩

/-- Sharpness witness for Lemma 26 at $d = 0$: for any $n \ge 1$,
$\det(\widehat{B}(n, 0)^\top \widehat{B}(n, 0)) = n + 1$, whereas
$2^{c \cdot 0^2 \cdot \log n} = 1$. -/
theorem lemma_26_d_zero_counterexample (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    ((symBasisMatrix n 0)ᵀ * symBasisMatrix n 0).det = (n : ℝ) + 1 ∧
      (2 : ℝ) ^ (c * (0 : ℝ) ^ 2 * Real.log (n : ℝ)) <
        ((symBasisMatrix n 0)ᵀ * symBasisMatrix n 0).det := by
  have hdet : ((symBasisMatrix n 0)ᵀ * symBasisMatrix n 0).det = (n : ℝ) + 1 := by
    rw [det_symBasisMatrix_transpose_mul_eq n 0 (Nat.zero_le n)]
    have hmat : binomialMatrix n 0 * (binomialMatrix n 0)ᵀ =
        Matrix.of fun (_ _ : Fin 1) ↦ (n : ℝ) + 1 := by
      ext j k; simp [Matrix.mul_apply, binomialMatrix_eq]
    rw [hmat, Matrix.det_fin_one]; rfl
  refine ⟨hdet, ?_⟩
  rw [hdet]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    Real.rpow_zero]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-! ### Section 3: Lemma 27 — Shift Invariance of $\mathrm{nullspace}(\widehat{M}(n, d))$ -/

/-- Right-shift of $\psi : \{0, \dots, n\} \to \mathbb{R}$ placing $\psi_{i_0}$ at coordinate $n$
(Lemma 27). -/
def shiftVec {n : ℕ} (i₀ : Fin (n + 1)) (ψ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ if h : n - i₀.val ≤ i.val then ψ ⟨i.val + i₀.val - n, by omega⟩ else 0

@[simp]
lemma shiftVec_apply {n : ℕ} (i₀ : Fin (n + 1)) (ψ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    shiftVec i₀ ψ i =
      if h : n - i₀.val ≤ i.val then ψ ⟨i.val + i₀.val - n, by omega⟩ else 0 := by
  rfl

/-- Integer-valued right-shift of $\psi : \{0, \dots, n\} \to \mathbb{Z}$. -/
def shiftVecInt {n : ℕ} (i₀ : Fin (n + 1)) (ψ : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  fun i ↦ if h : n - i₀.val ≤ i.val then ψ ⟨i.val + i₀.val - n, by omega⟩ else 0

@[simp]
lemma shiftVecInt_apply {n : ℕ} (i₀ : Fin (n + 1)) (ψ : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    shiftVecInt i₀ ψ i =
      if h : n - i₀.val ≤ i.val then ψ ⟨i.val + i₀.val - n, by omega⟩ else 0 := by
  rfl

lemma shiftVec_intCast {n : ℕ} (i₀ : Fin (n + 1)) (ψ : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    shiftVec i₀ (fun k ↦ (ψ k : ℝ)) i = (shiftVecInt i₀ ψ i : ℝ) := by
  simp only [shiftVec_apply, shiftVecInt_apply]; split_ifs <;> simp

private lemma shiftVec_add_sub {n : ℕ} (i₀ k : Fin (n + 1)) (ψ : Fin (n + 1) → ℝ)
    (_hk : k.val ≤ i₀.val) (hidx : k.val + (n - i₀.val) < n + 1) :
    shiftVec i₀ ψ ⟨k.val + (n - i₀.val), hidx⟩ = ψ k := by
  have := i₀.isLt
  simp only [shiftVec_apply]
  split_ifs with h
  · have hval : (⟨k.val + (n - i₀.val) + i₀.val - n, by omega⟩ : Fin (n + 1)).val = k.val := by
      dsimp only; omega
    exact congrArg ψ (Fin.ext hval)
  · omega

lemma shiftVec_last_eq {n : ℕ} (i₀ : Fin (n + 1)) (ψ : Fin (n + 1) → ℝ) :
    shiftVec i₀ ψ ⟨n, Nat.lt_succ_self n⟩ = ψ i₀ := by
  have hi₀ : i₀.val ≤ n := Nat.lt_succ_iff.mp i₀.isLt
  simp only [shiftVec_apply]
  split_ifs with h
  · exact congrArg ψ (Fin.ext (by simp))
  · omega

lemma l1Norm_shiftVec_eq {n : ℕ} (i₀ : Fin (n + 1)) (ψ : Fin (n + 1) → ℝ)
    (hmax : ∀ i : Fin (n + 1), i₀ < i → ψ i = 0) :
    l1Norm (shiftVec i₀ ψ) = l1Norm ψ := by
  have hi₀ : i₀.val ≤ n := Nat.lt_succ_iff.mp i₀.isLt
  simp only [l1Norm_eq]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
    (fun i ↦ n - i₀.val ≤ i.val)]
  have hzero1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ n - i₀.val ≤ i.val),
      |shiftVec i₀ ψ i| = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [shiftVec_apply, (Finset.mem_filter.mp hi).2]
  rw [hzero1, add_zero]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1))) (· ≤ i₀)]
  have hzero2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k ≤ i₀), |ψ k| = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [hmax k (lt_of_not_ge (Finset.mem_filter.mp hk).2)]
  rw [hzero2, add_zero]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.val + (n - i₀.val), by
      have hk' : k.val ≤ i₀.val := (Finset.mem_filter.mp hk).2; omega⟩)
    (fun k hk ↦ by
      have : k.val ≤ i₀.val := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun k₁ _ k₂ _ h ↦ by simp only [Fin.ext_iff] at h; exact Fin.ext (by omega))
    (fun i hi ↦ by
      have hi' : n - i₀.val ≤ i.val := (Finset.mem_filter.mp hi).2
      have := i.isLt
      have hsub_lt : i.val + i₀.val - n < n + 1 := by omega
      have hval : (⟨(⟨i.val + i₀.val - n, hsub_lt⟩ : Fin (n + 1)).val + (n - i₀.val),
          by dsimp only; omega⟩ : Fin (n + 1)).val = i.val := by dsimp only; omega
      refine ⟨⟨i.val + i₀.val - n, hsub_lt⟩, ?_, Fin.ext hval⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega)
    (fun k hk ↦ by
      have hk' : k.val ≤ i₀.val := (Finset.mem_filter.mp hk).2
      have hidx : k.val + (n - i₀.val) < n + 1 := by omega
      exact congrArg abs (shiftVec_add_sub i₀ k ψ hk' hidx).symm)

lemma supNorm_shiftVec_eq {n : ℕ} (i₀ : Fin (n + 1)) (ψ : Fin (n + 1) → ℝ)
    (hmax : ∀ i : Fin (n + 1), i₀ < i → ψ i = 0) :
    supNorm (shiftVec i₀ ψ) = supNorm ψ := by
  have hi₀ : i₀.val ≤ n := Nat.lt_succ_iff.mp i₀.isLt
  refine le_antisymm ?_ ?_
  · rw [supNorm_le_iff (supNorm_nonneg ψ)]
    intro i; simp only [shiftVec_apply]; split_ifs
    · exact abs_le_supNorm ψ _
    · simpa [abs_zero] using supNorm_nonneg ψ
  · rw [supNorm_le_iff (supNorm_nonneg _)]
    intro k
    by_cases hk : i₀ < k
    · rw [hmax k hk, abs_zero]; exact supNorm_nonneg _
    · have hk_le : k.val ≤ i₀.val := not_lt.mp hk
      have hidx : k.val + (n - i₀.val) < n + 1 := by omega
      rw [← shiftVec_add_sub i₀ k ψ hk_le hidx]
      exact abs_le_supNorm (shiftVec i₀ ψ) ⟨k.val + (n - i₀.val), hidx⟩

/-- **Lemma 27**: if $\psi \in \mathrm{nullspace}(\widehat{M}(n, d))$ satisfies $\psi_i = 0$ for all
$i > i_0$, then its right-shift `shiftVec i₀ ψ` also belongs to
$\mathrm{nullspace}(\widehat{M}(n, d))$. -/
theorem lemma_27 (n d : ℕ) (ψ : Fin (n + 1) → ℝ) (i₀ : Fin (n + 1))
    (hψ : binomialMatrix n d *ᵥ ψ = 0) (hmax : ∀ i : Fin (n + 1), i₀ < i → ψ i = 0) :
    binomialMatrix n d *ᵥ shiftVec i₀ ψ = 0 := by
  have hi₀ : i₀.val ≤ n := Nat.lt_succ_iff.mp i₀.isLt
  funext j
  rw [binomialMatrix_mulVec_apply]
  simp only [Pi.zero_apply]
  have hbij :
      ∑ i : Fin (n + 1), (i.val.choose j.val : ℝ) * shiftVec i₀ ψ i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k ≤ i₀),
        ((k.val + (n - i₀.val)).choose j.val : ℝ) * ψ k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
      (fun i ↦ n - i₀.val ≤ i.val)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ n - i₀.val ≤ i.val),
        (i.val.choose j.val : ℝ) * shiftVec i₀ ψ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [shiftVec_apply, (Finset.mem_filter.mp hi).2]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun k hk ↦ ⟨k.val + (n - i₀.val), by
        have hk' : k.val ≤ i₀.val := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun k hk ↦ by
        have : k.val ≤ i₀.val := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k₁ _ k₂ _ h ↦ by simp only [Fin.ext_iff] at h; exact Fin.ext (by omega))
      (fun i hi ↦ by
        have hi' : n - i₀.val ≤ i.val := (Finset.mem_filter.mp hi).2
        have := i.isLt
        have hsub_lt : i.val + i₀.val - n < n + 1 := by omega
        have hval : (⟨(⟨i.val + i₀.val - n, hsub_lt⟩ : Fin (n + 1)).val + (n - i₀.val),
            by dsimp only; omega⟩ : Fin (n + 1)).val = i.val := by dsimp only; omega
        refine ⟨⟨i.val + i₀.val - n, hsub_lt⟩, ?_, Fin.ext hval⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega)
      (fun k hk ↦ by
        have hk' : k.val ≤ i₀.val := (Finset.mem_filter.mp hk).2
        have hidx : k.val + (n - i₀.val) < n + 1 := by omega
        rw [shiftVec_add_sub i₀ k ψ hk' hidx])
  rw [hbij]
  have hvand :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k ≤ i₀),
        ((k.val + (n - i₀.val)).choose j.val : ℝ) * ψ k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k ≤ i₀),
        ∑ r ∈ Finset.range (j.val + 1),
          ((n - i₀.val).choose (j.val - r) : ℝ) * ((k.val.choose r : ℝ) * ψ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ k.val.choose a * (n - i₀.val).choose b)]
    push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring_nf
  rw [hvand, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [← Finset.mul_sum]
  have hr_le : r ≤ d := by have hr' := Finset.mem_range.mp hr; omega
  have hinner : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k ≤ i₀),
      (k.val.choose r : ℝ) * ψ k = 0 := by
    have hrow := congrFun hψ ⟨r, by omega⟩
    rw [binomialMatrix_mulVec_apply] at hrow
    simp only [Pi.zero_apply] at hrow
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1))) (· ≤ i₀)]
      at hrow
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k ≤ i₀),
        (k.val.choose r : ℝ) * ψ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hmax k (lt_of_not_ge (Finset.mem_filter.mp hk).2), mul_zero]
    rwa [hzero, add_zero] at hrow
  rw [hinner, mul_zero]

/-! ### Section 4: Theorem 24 (Bombieri–Vaaler) — Counterexample & Sharp Repair -/

/-- Counterexample to the literal exponent $1 / (n - m)$ in Theorem 24 of the paper: for
$n = 3, m = 1$ and $B = (100, 1, 0)^\top$, $(\det(B^\top B))^{1/(2(n-m))} = 10001^{1/4} < 100$,
while every nonzero $B z$ satisfies $\|B z\|_\infty \ge 100$. -/
theorem theorem_24_literal_counterexample :
    let B : Matrix (Fin 3) (Fin 1) ℤ := ![![100], ![1], ![0]]
    let Bℝ : Matrix (Fin 3) (Fin 1) ℝ := B.map (Int.cast : ℤ → ℝ)
    LinearIndependent ℝ Bℝ.col ∧
      ∀ z : Fin 1 → ℤ, z ≠ 0 →
        (Real.sqrt (Bℝᵀ * Bℝ).det) ^ ((1 : ℝ) / ((3 - 1 : ℕ) : ℝ)) <
          supNorm (Bℝ *ᵥ fun j ↦ (z j : ℝ)) := by
  intro B Bℝ
  have hB0 : Bℝ 0 0 = 100 := by rw [show Bℝ = B.map Int.cast from rfl, Matrix.map_apply]; rfl
  have hB1 : Bℝ 1 0 = 1 := by rw [show Bℝ = B.map Int.cast from rfl, Matrix.map_apply]; norm_num [B]
  have hB2 : Bℝ 2 0 = 0 := by rw [show Bℝ = B.map Int.cast from rfl, Matrix.map_apply]; norm_num [B]
  have hli : LinearIndependent ℝ Bℝ.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hB0] at hj
    have hc0 : c 0 = 0 := by linarith
    rwa [Fin.eq_zero j]
  refine ⟨hli, fun z hz ↦ ?_⟩
  have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (funext fun j ↦ by rwa [Fin.eq_zero j])
  have hdet : (Bℝᵀ * Bℝ).det = 10001 := by
    have hmul : Bℝᵀ * Bℝ = Matrix.of fun (_ _ : Fin 1) ↦ (10001 : ℝ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue,
        hB0, hB1, hB2, Matrix.of_apply]
      norm_num
    rw [hmul, Matrix.det_fin_one]; rfl
  have hlhs : (Real.sqrt (Bℝᵀ * Bℝ).det) ^ ((1 : ℝ) / ((3 - 1 : ℕ) : ℝ)) < 100 := by
    rw [hdet, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]
    have h1 : Real.sqrt 10001 < 100 ^ 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 := Real.rpow_lt_rpow (Real.sqrt_nonneg 10001) h1 (by norm_num : (0 : ℝ) < 1 / 2)
    have h3 : ((100 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h2.trans_eq h3
  have hrhs : (100 : ℝ) ≤ supNorm (Bℝ *ᵥ fun j ↦ (z j : ℝ)) := by
    have h1 : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    have h0 : (100 : ℝ) ≤ |(Bℝ *ᵥ fun j ↦ (z j : ℝ)) 0| := by
      have heq : (Bℝ *ᵥ fun j ↦ (z j : ℝ)) 0 = 100 * (z 0 : ℝ) := by
        simp [Matrix.mulVec, dotProduct, hB0]
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]; linarith
    exact le_trans h0 (abs_le_supNorm _ 0)
  exact lt_of_lt_of_le hlhs hrhs

/-- **Theorem 24 (Sharp Repair — Vaaler Lattice Bound)**: for any $m \ge 1$ and any integer matrix
$B \in \mathbb{Z}^{n \times m}$ with $\mathbb{R}$-linearly independent columns, there exists a
nonzero integer vector $z \in \mathbb{Z}^m$ such that
$\|B z\|_\infty \le (\det(B^\top B))^{1 / (2 m)}$. -/
theorem theorem_24 (n m : ℕ) (hm : 1 ≤ m) (B : Matrix (Fin n) (Fin m) ℤ)
    (hB : LinearIndependent ℝ (B.map (Int.cast : ℤ → ℝ)).col) :
    ∃ z : Fin m → ℤ, z ≠ 0 ∧
      supNorm (B.map (Int.cast : ℤ → ℝ) *ᵥ fun j ↦ (z j : ℝ)) ≤
        (Real.sqrt ((B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)).det) ^
          ((1 : ℝ) / (m : ℝ)) := by
  let Bℝ : Matrix (Fin n) (Fin m) ℝ := B.map (Int.cast : ℤ → ℝ)
  let D : ℝ := Real.sqrt (Bℝᵀ * Bℝ).det
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (Matrix.det_transpose_mul_pos hB)
  let R₀ : ℝ := D ^ ((1 : ℝ) / (m : ℝ))
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos hD_pos _
  let K : ℕ := Nat.floor R₀
  let R : ℝ := (R₀ + ((K : ℝ) + 1)) / 2
  have hlt_K : R₀ < (K : ℝ) + 1 := Nat.lt_floor_add_one R₀
  have hK_le : (K : ℝ) ≤ R₀ := Nat.floor_le hR₀_pos.le
  have hR₀_lt_R : R₀ < R := by dsimp only [R]; linarith
  have hR_lt_K1 : R < (K : ℝ) + 1 := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_trans hR₀_pos hR₀_lt_R
  have h2R_pos : 0 < 2 * R := by linarith
  let A : Matrix (Fin n) (Fin m) ℝ := (1 / (2 * R)) • Bℝ
  have hA_col : LinearIndependent ℝ A.col := by
    have hcol : A.col = fun j ↦ (1 / (2 * R)) • Bℝ.col j := by ext j i; simp [A]
    rw [hcol]
    exact hB.units_smul (fun _ ↦ Units.mk0 (1 / (2 * R)) (by positivity))
  have hdetA : Real.sqrt (Aᵀ * A).det = (1 / (2 * R)) ^ m * D := by
    have hAA : Aᵀ * A = ((1 / (2 * R)) ^ 2) • (Bℝᵀ * Bℝ) := by
      ext i j
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hAA, Matrix.det_smul, Fintype.card_fin,
      show ((1 / (2 * R)) ^ 2) ^ m = ((1 / (2 * R)) ^ m) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  let S : Set (Fin m → ℝ) := {x : Fin m → ℝ | A *ᵥ x ∈ Matrix.halfUnitCube (Fin n)}
  have hvol_real : (2 : ℝ) ^ m < MeasureTheory.volume.real S := by
    have hvaaler := Matrix.inv_sqrt_det_transpose_mul_le_volume_real_preimage_halfUnitCube hA_col
    rw [hdetA] at hvaaler
    have hR₀_pow : R₀ ^ m = D := by
      rw [← Real.rpow_natCast R₀ m, ← Real.rpow_mul hD_pos.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have hD_lt_Rm : D < R ^ m := by
      rw [← hR₀_pow]; exact pow_lt_pow_left₀ hR₀_lt_R hR₀_pos.le (by omega)
    have h2m_lt : (2 : ℝ) ^ m < 1 / ((1 / (2 * R)) ^ m * D) := by
      have hpos_den : 0 < (1 / (2 * R)) ^ m * D := by positivity
      rw [lt_div_iff₀ hpos_den]
      calc (2 : ℝ) ^ m * ((1 / (2 * R)) ^ m * D)
          = (2 * (1 / (2 * R))) ^ m * D := by ring
        _ = (1 / R) ^ m * D := by congr 1; field_simp
        _ = D / R ^ m := by rw [div_pow, one_pow, mul_comm, mul_one_div]
        _ < R ^ m / R ^ m := div_lt_div_of_pos_right hD_lt_Rm (pow_pos hR_pos m)
        _ = 1 := div_self (pow_pos hR_pos m).ne'
    exact lt_of_lt_of_le h2m_lt hvaaler
  have hS_ne_top : MeasureTheory.volume S ≠ ⊤ :=
    (Matrix.isCompact_preimage_halfUnitCube hA_col).measure_lt_top.ne
  have hvol_lt : ENNReal.ofReal ((2 : ℝ) ^ m) < MeasureTheory.volume S := by
    have h1 := (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hvol_real)).mpr hvol_real
    rwa [MeasureTheory.ofReal_measureReal hS_ne_top] at h1
  let b := Pi.basisFun ℝ (Fin m)
  let L : AddSubgroup (Fin m → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hL_eq : ∀ x : Fin m → ℝ, x ∈ L ↔ ∃ z : Fin m → ℤ, (fun j ↦ (z j : ℝ)) = x := by
    intro x; change x ∈ Submodule.span ℤ (Set.range b) ↔ _
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, funext fun j ↦ by simp [b, Pi.basisFun_apply, Pi.single_apply]⟩
    · rintro ⟨z, rfl⟩; exact ⟨z, funext fun j ↦ by simp [b, Pi.basisFun_apply, Pi.single_apply]⟩
  have hcount : Countable ↥L := by
    let f : (Fin m → ℤ) → ↥L := fun z ↦ ⟨fun j ↦ (z j : ℝ), (hL_eq _).mpr ⟨z, rfl⟩⟩
    exact Function.Surjective.countable (f := f) fun ⟨x, hx⟩ ↦
      let ⟨z, hz⟩ := (hL_eq x).mp hx; ⟨z, Subtype.ext hz⟩
  have hfund : MeasureTheory.IsAddFundamentalDomain ↥L (ZSpan.fundamentalDomain b)
      MeasureTheory.volume := ZSpan.isAddFundamentalDomain b MeasureTheory.volume
  have hF_vol : MeasureTheory.volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain b]
    have hmat : Matrix.of ⇑b = (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; simp [b, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hmat, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  have hsymm : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    change A *ᵥ (-x) ∈ Matrix.halfUnitCube (Fin n)
    rw [Matrix.mulVec_neg]; exact Matrix.neg_mem_halfUnitCube hx
  have hconv : Convex ℝ S :=
    (Matrix.convex_halfUnitCube (Fin n)).linear_preimage A.mulVecLin
  have hmeasure : MeasureTheory.volume (ZSpan.fundamentalDomain b) *
      2 ^ Module.finrank ℝ (Fin m → ℝ) < MeasureTheory.volume S := by
    rw [hF_vol, one_mul, Module.finrank_fin_fun]
    simpa [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)] using hvol_lt
  obtain ⟨x, hx0, hxS⟩ :=
    @MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (Fin m → ℝ) _ MeasureTheory.volume (ZSpan.fundamentalDomain b) S _ _ _ _ _ L hcount
      hfund hsymm hconv hmeasure
  obtain ⟨z, hz_eq⟩ := (hL_eq (x : Fin m → ℝ)).mp x.2
  have hz0 : z ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (funext fun i ↦ by
    have hi := congrFun hz_eq i; simp only [h0, Pi.zero_apply, Int.cast_zero] at hi; exact hi.symm))
  have hxS' : (fun j ↦ (z j : ℝ)) ∈ S := by simpa [hz_eq] using hxS
  have hbound_R : ∀ i : Fin n, |(Bℝ *ᵥ fun j ↦ (z j : ℝ)) i| ≤ R := fun i ↦ by
    have hi := Matrix.mem_halfUnitCube_iff.mp hxS' i
    have hmul : (A *ᵥ fun j ↦ (z j : ℝ)) i = (1 / (2 * R)) * (Bℝ *ᵥ fun j ↦ (z j : ℝ)) i := by
      simp [A, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * R)), one_div,
      inv_mul_le_iff₀ h2R_pos] at hi
    linarith
  have hbound_R₀ : supNorm (Bℝ *ᵥ fun j ↦ (z j : ℝ)) ≤ R₀ := by
    rw [supNorm_le_iff hR₀_pos.le]
    intro i
    have hcast : (Bℝ *ᵥ fun j ↦ (z j : ℝ)) i = ((B *ᵥ z) i : ℝ) := by
      simp [Bℝ, Matrix.mulVec, dotProduct]
    have hlt_int : |((B *ᵥ z) i : ℝ)| < (K : ℝ) + 1 := by
      simpa [hcast] using lt_of_le_of_lt (hbound_R i) hR_lt_K1
    rw [abs_lt] at hlt_int
    have hlo : -((K : ℤ) + 1) < (B *ᵥ z) i := by
      have h : ((-((K : ℤ) + 1) : ℤ) : ℝ) < ((B *ᵥ z) i : ℝ) := by push_cast; linarith [hlt_int.1]
      exact_mod_cast h
    have hhi : (B *ᵥ z) i < (K : ℤ) + 1 := by exact_mod_cast hlt_int.2
    have hle_int : -(K : ℤ) ≤ (B *ᵥ z) i ∧ (B *ᵥ z) i ≤ (K : ℤ) := by omega
    have hle_K : |(Bℝ *ᵥ fun j ↦ (z j : ℝ)) i| ≤ (K : ℝ) := by
      rw [hcast, abs_le]; exact ⟨by exact_mod_cast hle_int.1, by exact_mod_cast hle_int.2⟩
    exact le_trans hle_K hK_le
  exact ⟨z, hz0, hbound_R₀⟩

/-! ### Section 5: Lemma 29 (Minkowski) — Counterexample & Sharp Repair -/

/-- Counterexample to the literal exponent $1 / (2 n)$ in Lemma 29 of the paper: for
$n = 3, m = 1$ and $B = (100, 1, 0)^\top$, $\sqrt{1 \cdot 3} \cdot \det(B^\top B)^{1/(2 \cdot 3)}
= \sqrt{3} \cdot 10001^{1/6} < 10$, while every nonzero $B z$ satisfies $\|B z\|_1 \ge 101$. -/
theorem lemma_29_literal_counterexample :
    let B : Matrix (Fin 3) (Fin 1) ℤ := ![![100], ![1], ![0]]
    let Bℝ : Matrix (Fin 3) (Fin 1) ℝ := B.map (Int.cast : ℤ → ℝ)
    LinearIndependent ℝ Bℝ.col ∧
      ∀ z : Fin 1 → ℤ, z ≠ 0 →
        Real.sqrt ((1 * 3 : ℕ) : ℝ) * ((Bℝᵀ * Bℝ).det) ^ ((1 : ℝ) / (2 * (3 : ℝ))) <
          l1Norm (Bℝ *ᵥ fun j ↦ (z j : ℝ)) := by
  intro B Bℝ
  have hB0 : Bℝ 0 0 = 100 := by rw [show Bℝ = B.map Int.cast from rfl, Matrix.map_apply]; rfl
  have hB1 : Bℝ 1 0 = 1 := by rw [show Bℝ = B.map Int.cast from rfl, Matrix.map_apply]; norm_num [B]
  have hB2 : Bℝ 2 0 = 0 := by rw [show Bℝ = B.map Int.cast from rfl, Matrix.map_apply]; norm_num [B]
  refine ⟨theorem_24_literal_counterexample.1, fun z hz ↦ ?_⟩
  have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (funext fun j ↦ by rwa [Fin.eq_zero j])
  have hdet : (Bℝᵀ * Bℝ).det = 10001 := by
    have hmul : Bℝᵀ * Bℝ = Matrix.of fun (_ _ : Fin 1) ↦ (10001 : ℝ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue,
        hB0, hB1, hB2, Matrix.of_apply]
      norm_num
    rw [hmul, Matrix.det_fin_one]; rfl
  have hsqrt3 : Real.sqrt ((1 * 3 : ℕ) : ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpow6 : ((Bℝᵀ * Bℝ).det) ^ ((1 : ℝ) / (2 * (3 : ℝ))) < 5 := by
    rw [hdet, show (2 : ℝ) * (3 : ℝ) = 6 by norm_num]
    have h2 := Real.rpow_lt_rpow (by norm_num) (by norm_num : (10001 : ℝ) < 5 ^ 6)
      (by norm_num : (0 : ℝ) < 1 / 6)
    have h3 : ((5 : ℝ) ^ 6) ^ ((1 : ℝ) / 6) = 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h2.trans_eq h3
  have hlhs :
      Real.sqrt ((1 * 3 : ℕ) : ℝ) * ((Bℝᵀ * Bℝ).det) ^ ((1 : ℝ) / (2 * (3 : ℝ))) < 10 := by
    have h1 := mul_lt_mul hsqrt3 (le_of_lt hpow6) (by positivity) (by norm_num); linarith
  have hrhs : (101 : ℝ) ≤ l1Norm (Bℝ *ᵥ fun j ↦ (z j : ℝ)) := by
    have h1 : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    have hsum : l1Norm (Bℝ *ᵥ fun j ↦ (z j : ℝ)) = 101 * |(z 0 : ℝ)| := by
      simp only [l1Norm_eq, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.isValue,
        hB0, hB1, hB2, zero_mul, abs_zero, add_zero, one_mul]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
      ring
    rw [hsum]; linarith
  linarith

/-- **Lemma 29 (Sharp Repair — Euclidean Minkowski $\ell^1$ Bound)**: for any $m \ge 1$ and any
real matrix $B \in \mathbb{R}^{n \times m}$ with linearly independent columns, there exists a
nonzero integer vector $z \in \mathbb{Z}^m$ such that
$\|B z\|_1 \le \sqrt{m n} \cdot (\det(B^\top B))^{1 / (2 m)}$. -/
theorem lemma_29 (n m : ℕ) (hm : 1 ≤ m) (B : Matrix (Fin n) (Fin m) ℝ)
    (hB : LinearIndependent ℝ B.col) :
    ∃ z : Fin m → ℤ, z ≠ 0 ∧
      l1Norm (B *ᵥ fun j ↦ (z j : ℝ)) ≤
        Real.sqrt ((m * n : ℕ) : ℝ) * ((Bᵀ * B).det) ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
  obtain ⟨z, hz0, hnorm⟩ := Matrix.exists_nonzero_int_norm_mulVec_le_sqrt_mul_sqrt_det hm hB
  refine ⟨z, hz0, ?_⟩
  let v : Fin n → ℝ := B *ᵥ fun j ↦ (z j : ℝ)
  have hl1_cs : l1Norm v ≤ Real.sqrt (n : ℝ) * ‖WithLp.toLp 2 v‖ := by
    have hsq : (l1Norm v) ^ 2 ≤ (n : ℝ) * ‖WithLp.toLp 2 v‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
      have hnorm_sq : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin n, |v i| ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
      simpa [l1Norm_eq, hnorm_sq] using hcs
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (l1Norm_nonneg v), Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hpow_eq : (Real.sqrt (Bᵀ * B).det) ^ ((1 : ℝ) / (m : ℝ)) =
      ((Bᵀ * B).det) ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Matrix.det_transpose_mul_pos hB).le]
    congr 1; ring
  calc l1Norm v ≤ Real.sqrt (n : ℝ) * ‖WithLp.toLp 2 v‖ := hl1_cs
    _ ≤ Real.sqrt (n : ℝ) *
          (Real.sqrt (m : ℝ) * (Real.sqrt (Bᵀ * B).det) ^ ((1 : ℝ) / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
    _ = (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ)) *
          ((Bᵀ * B).det) ^ ((1 : ℝ) / (2 * (m : ℝ))) := by rw [hpow_eq]; ring
    _ = Real.sqrt ((m * n : ℕ) : ℝ) * ((Bᵀ * B).det) ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg m), Nat.cast_mul]

end Papers.lipics_itcs_2026_88

end
