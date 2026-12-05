module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "A certified lower
   bound on the quantum-capacity threshold of the depolarizing channel", arXiv:2608.15870,
   https://arxiv.org/abs/2608.15870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2608_15870.DickeSym

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Clebsch–Gordan Unitary Decomposition

This module constructs the explicit Clebsch–Gordan unitary `cgMatrix d` and proves that it
block-diagonalizes `Sym^d(T) ⊗ T` into `Sym^{d+1}(T) ⊕ (det T • Sym^{d-1}(T))` for every
`2 × 2` complex matrix `T`.
-/

public section

namespace Papers.arxiv_2608_15870

open Matrix
open scoped Kronecker

/-! ### Explicit Clebsch–Gordan unitary and intertwining -/

/-- The explicit Clebsch–Gordan unitary matrix
`cgMatrix d : Matrix (Fin (d + 1) × Fin 2) (Fin (d + 2) ⊕ Fin d) ℂ` decomposing
`Sym^d(ℂ²) ⊗ ℂ² ≅ Sym^{d+1}(ℂ²) ⊕ (det ⊗ Sym^{d-1}(ℂ²))`. -/
noncomputable def cgMatrix (d : ℕ) :
    Matrix (Fin (d + 1) × Fin 2) (Fin (d + 2) ⊕ Fin d) ℂ :=
  Matrix.of fun p q ↦
    match q with
    | Sum.inl j =>
        match p.2 with
        | ⟨0, _⟩ => if p.1.1 = j.1 then
            ((Real.sqrt (((d + 1 - j.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) else 0
        | ⟨1, _⟩ => if p.1.1 + 1 = j.1 then
            ((Real.sqrt ((j.1 : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) else 0
    | Sum.inr j =>
        match p.2 with
        | ⟨0, _⟩ => if p.1.1 = j.1 + 1 then
            -((Real.sqrt (((j.1 + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) else 0
        | ⟨1, _⟩ => if p.1.1 = j.1 then
            ((Real.sqrt (((d - j.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) else 0

/-- Left unitarity of the Clebsch–Gordan matrix: `(cgMatrix d)ᴴ * cgMatrix d = 1`. -/
lemma cgMatrix_conjTranspose_mul_self (d : ℕ) : (cgMatrix d)ᴴ * cgMatrix d = 1 := by
  have hd_pos : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hsq (a : ℕ) :
      ((Real.sqrt ((a : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((a : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
        ((a : ℝ) / ((d + 1 : ℕ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) hd_pos.le)]
    push_cast; rfl
  ext q₁ q₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  cases q₁ with
  | inl i =>
    cases q₂ with
    | inl j =>
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq]
        have h0 :
            (∑ k : Fin (d + 1), (cgMatrix d)ᴴ (Sum.inl i) (k, 0) * cgMatrix d (k, 0) (Sum.inl i)) =
              (((d + 1 - i.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) : ℂ) := by
          by_cases hi : i.1 < d + 1
          · rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin (d + 1))]
            · simp only [conjTranspose_apply, cgMatrix, of_apply, ↓reduceIte, Complex.star_def,
                Complex.conj_ofReal]
              exact hsq (d + 1 - i.1)
            · intro k _ hk
              have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
              simp [conjTranspose_apply, cgMatrix, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have heq : i.1 = d + 1 := by omega
            have hzero : ∀ k : Fin (d + 1),
                (cgMatrix d)ᴴ (Sum.inl i) (k, 0) * cgMatrix d (k, 0) (Sum.inl i) = 0 := by
              intro k
              have hne : k.1 ≠ i.1 := by omega
              simp [conjTranspose_apply, cgMatrix, hne]
            rw [Finset.sum_eq_zero fun k _ ↦ hzero k, heq]
            simp
        have h1 :
            (∑ k : Fin (d + 1), (cgMatrix d)ᴴ (Sum.inl i) (k, 1) * cgMatrix d (k, 1) (Sum.inl i)) =
              ((i.1 : ℝ) / ((d + 1 : ℕ) : ℝ) : ℂ) := by
          by_cases hi : 0 < i.1
          · rw [Finset.sum_eq_single (⟨i.1 - 1, by omega⟩ : Fin (d + 1))]
            · have hadd : i.1 - 1 + 1 = i.1 := by omega
              simp only [conjTranspose_apply, cgMatrix, of_apply, hadd, ↓reduceIte,
                Complex.star_def, Complex.conj_ofReal]
              exact hsq i.1
            · intro k _ hk
              have hne : k.1 + 1 ≠ i.1 := fun h ↦ hk (Fin.ext (show k.1 = i.1 - 1 by omega))
              simp [conjTranspose_apply, cgMatrix, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have heq : i.1 = 0 := by omega
            have hzero : ∀ k : Fin (d + 1),
                (cgMatrix d)ᴴ (Sum.inl i) (k, 1) * cgMatrix d (k, 1) (Sum.inl i) = 0 := by
              intro k
              have hne : k.1 + 1 ≠ i.1 := by omega
              simp [conjTranspose_apply, cgMatrix, hne]
            rw [Finset.sum_eq_zero fun k _ ↦ hzero k, heq]
            simp
        rw [Finset.sum_add_distrib, h0, h1]
        have hsum_nat : (d + 1 - i.1 : ℕ) + i.1 = d + 1 := Nat.sub_add_cancel (by omega)
        have hsum_real :
            ((d + 1 - i.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) + (i.1 : ℝ) / ((d + 1 : ℕ) : ℝ) = 1 := by
          rw [← add_div, ← Nat.cast_add, hsum_nat, div_self hd_pos.ne']
        exact_mod_cast hsum_real
      · rw [Matrix.one_apply_ne (by simp [hij])]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp only [conjTranspose_apply, cgMatrix, of_apply]
        split_ifs <;> first | omega | simp
    | inr j =>
      rw [Matrix.one_apply_ne (by simp)]
      by_cases hij : i.1 = j.1 + 1
      · rw [Finset.sum_add_distrib]
        have h0 :
            (∑ k : Fin (d + 1), (cgMatrix d)ᴴ (Sum.inl i) (k, 0) * cgMatrix d (k, 0) (Sum.inr j)) =
              -(((Real.sqrt (((d - j.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (((j.1 + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
          rw [Finset.sum_eq_single (⟨j.1 + 1, by omega⟩ : Fin (d + 1))]
          · simp only [conjTranspose_apply, cgMatrix, of_apply, hij, ↓reduceIte,
              Nat.add_sub_add_right, Complex.star_def, Complex.conj_ofReal, mul_neg]
          · intro k _ hk
            have hne : k.1 ≠ j.1 + 1 := fun h ↦ hk (Fin.ext h)
            simp [conjTranspose_apply, cgMatrix, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h1 :
            (∑ k : Fin (d + 1), (cgMatrix d)ᴴ (Sum.inl i) (k, 1) * cgMatrix d (k, 1) (Sum.inr j)) =
              ((Real.sqrt (((j.1 + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (((d - j.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single (⟨j.1, by omega⟩ : Fin (d + 1))]
          · simp only [conjTranspose_apply, cgMatrix, of_apply, hij, ↓reduceIte, Complex.star_def,
              Complex.conj_ofReal, Nat.cast_add, Nat.cast_one]
          · intro k _ hk
            have hne : k.1 ≠ j.1 := fun h ↦ hk (Fin.ext h)
            simp [conjTranspose_apply, cgMatrix, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0, h1]
        ring
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [conjTranspose_apply, cgMatrix, of_apply]
        split_ifs <;> first | omega | simp
  | inr i =>
    cases q₂ with
    | inl j =>
      rw [Matrix.one_apply_ne (by simp)]
      by_cases hij : j.1 = i.1 + 1
      · rw [Finset.sum_add_distrib]
        have h0 :
            (∑ k : Fin (d + 1), (cgMatrix d)ᴴ (Sum.inr i) (k, 0) * cgMatrix d (k, 0) (Sum.inl j)) =
              -(((Real.sqrt (((i.1 + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (((d - i.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
          rw [Finset.sum_eq_single (⟨i.1 + 1, by omega⟩ : Fin (d + 1))]
          · simp only [conjTranspose_apply, cgMatrix, of_apply, hij, ↓reduceIte,
              Nat.add_sub_add_right, Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul]
          · intro k _ hk
            have hne : k.1 ≠ i.1 + 1 := fun h ↦ hk (Fin.ext h)
            simp [conjTranspose_apply, cgMatrix, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h1 :
            (∑ k : Fin (d + 1), (cgMatrix d)ᴴ (Sum.inr i) (k, 1) * cgMatrix d (k, 1) (Sum.inl j)) =
              ((Real.sqrt (((d - i.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (((i.1 + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin (d + 1))]
          · simp only [conjTranspose_apply, cgMatrix, of_apply, hij, ↓reduceIte, Complex.star_def,
              Complex.conj_ofReal, Nat.cast_add, Nat.cast_one]
          · intro k _ hk
            have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
            simp [conjTranspose_apply, cgMatrix, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0, h1]
        ring
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [conjTranspose_apply, cgMatrix, of_apply]
        split_ifs <;> first | omega | simp
    | inr j =>
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Finset.sum_add_distrib]
        have h0 :
            (∑ k : Fin (d + 1), (cgMatrix d)ᴴ (Sum.inr i) (k, 0) * cgMatrix d (k, 0) (Sum.inr i)) =
              (((i.1 + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single (⟨i.1 + 1, by omega⟩ : Fin (d + 1))]
          · simp only [conjTranspose_apply, cgMatrix, of_apply, ↓reduceIte, Complex.star_def,
              map_neg, Complex.conj_ofReal, neg_mul_neg]
            exact hsq (i.1 + 1)
          · intro k _ hk
            have hne : k.1 ≠ i.1 + 1 := fun h ↦ hk (Fin.ext h)
            simp [conjTranspose_apply, cgMatrix, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h1 :
            (∑ k : Fin (d + 1), (cgMatrix d)ᴴ (Sum.inr i) (k, 1) * cgMatrix d (k, 1) (Sum.inr i)) =
              (((d - i.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin (d + 1))]
          · simp only [conjTranspose_apply, cgMatrix, of_apply, ↓reduceIte, Complex.star_def,
              Complex.conj_ofReal]
            exact hsq (d - i.1)
          · intro k _ hk
            have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
            simp [conjTranspose_apply, cgMatrix, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0, h1]
        have hsum_nat : (i.1 + 1) + (d - i.1) = d + 1 := by omega
        have hsum_real :
            ((i.1 + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) +
              ((d - i.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) = 1 := by
          rw [← add_div, ← Nat.cast_add, hsum_nat, div_self hd_pos.ne']
        exact_mod_cast hsum_real
      · rw [Matrix.one_apply_ne (by simp [hij])]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp only [conjTranspose_apply, cgMatrix, of_apply]
        split_ifs <;> first | omega | simp

/-- Right unitarity of the Clebsch–Gordan matrix: `cgMatrix d * (cgMatrix d)ᴴ = 1`. -/
lemma cgMatrix_mul_conjTranspose_self (d : ℕ) : cgMatrix d * (cgMatrix d)ᴴ = 1 := by
  have hcard : Fintype.card (Fin (d + 1) × Fin 2) = Fintype.card (Fin (d + 2) ⊕ Fin d) := by
    simp; omega
  let e : (Fin (d + 1) × Fin 2) ≃ (Fin (d + 2) ⊕ Fin d) := Fintype.equivOfCardEq hcard
  let A : Matrix (Fin (d + 1) × Fin 2) (Fin (d + 1) × Fin 2) ℂ :=
    (cgMatrix d).submatrix id e
  have hA : Aᴴ * A = 1 := by
    ext p q
    have h := congr_fun (congr_fun (cgMatrix_conjTranspose_mul_self d) (e p)) (e q)
    simpa [A, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Matrix.one_apply,
      e.injective.eq_iff] using h
  have hA' : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  ext p q
  have h := congr_fun (congr_fun hA' p) q
  rw [Matrix.mul_apply] at h ⊢
  rw [← Equiv.sum_comp e]
  simpa [A, conjTranspose_apply, submatrix_apply] using h

private lemma choose_succ_mul_sub (d j : ℕ) (hj : j ≤ d) :
    ((d + 1 - j : ℕ) : ℝ) * (Nat.choose (d + 1) j : ℝ) =
      ((d + 1 : ℕ) : ℝ) * (Nat.choose d j : ℝ) := by
  have hnat : (d + 1 - j) * Nat.choose (d + 1) j = (d + 1) * Nat.choose d j := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hj)
    have h2 := Nat.choose_mul_factorial_mul_factorial hj
    have hfac1 : (d + 1).factorial = (d + 1) * d.factorial := Nat.factorial_succ d
    have hfac2 : (d + 1 - j).factorial = (d + 1 - j) * (d - j).factorial := by
      rw [show d + 1 - j = (d - j) + 1 by omega, Nat.factorial_succ]
    have hpos : 0 < j.factorial * (d - j).factorial :=
      Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (d - j))
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      (d + 1 - j) * Nat.choose (d + 1) j * (j.factorial * (d - j).factorial)
          = Nat.choose (d + 1) j * j.factorial * ((d + 1 - j) * (d - j).factorial) := by ring
      _ = Nat.choose (d + 1) j * j.factorial * (d + 1 - j).factorial := by rw [← hfac2]
      _ = (d + 1).factorial := h1
      _ = (d + 1) * d.factorial := hfac1
      _ = (d + 1) * (Nat.choose d j * j.factorial * (d - j).factorial) := by rw [← h2]
      _ = (d + 1) * Nat.choose d j * (j.factorial * (d - j).factorial) := by ring
  exact_mod_cast hnat

private lemma choose_succ_mul_idx (d j : ℕ) (hj0 : 0 < j) (hj : j ≤ d + 1) :
    (j : ℝ) * (Nat.choose (d + 1) j : ℝ) = ((d + 1 : ℕ) : ℝ) * (Nat.choose d (j - 1) : ℝ) := by
  have hnat : j * Nat.choose (d + 1) j = (d + 1) * Nat.choose d (j - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
    simpa [Nat.succ_eq_add_one, Nat.mul_comm] using (Nat.add_one_mul_choose_eq d m).symm
  exact_mod_cast hnat

/-- The lower-right Clebsch–Gordan block `det(T) • Sym^{d-1}(T)` on `Fin d` (vacuously `0` on
`Fin 0` when `d = 0`). -/
noncomputable def cgBottomBlock (T : Matrix (Fin 2) (Fin 2) ℂ) : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ
  | 0 => 0
  | d' + 1 => T.det • symPowerMatrix d' T

/-- For `d = d' + 1`, the lower-right Clebsch–Gordan block is `det(T) • Sym^{d'}(T)`. -/
lemma cgBottomBlock_succ (T : Matrix (Fin 2) (Fin 2) ℂ) (d' : ℕ) :
    cgBottomBlock T (d' + 1) = T.det • symPowerMatrix d' T := by
  rfl

/-- **Clebsch–Gordan intertwining theorem**: `cgMatrix d` block-diagonalizes `Sym^d(T) ⊗ T` into
`Sym^{d+1}(T) ⊕ (det T • Sym^{d-1}(T))` for every `2 × 2` complex matrix `T`. -/
theorem cgMatrix_intertwines (d : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (cgMatrix d)ᴴ * (symPowerMatrix d T ⊗ₖ T) * cgMatrix d =
      Matrix.fromBlocks (symPowerMatrix (d + 1) T) 0 0 (cgBottomBlock T d) := by
  -- Isometric embedding `E : (Fin (d+1) × Fin 2) → (Fin (d+1) → Fin 2)` via `dickeIso d ⊗ I_2`.
  let E : Matrix (Fin (d + 1) → Fin 2) (Fin (d + 1) × Fin 2) ℂ :=
    Matrix.of fun x p ↦ dickeIso d (Fin.init x) p.1 * (if x (Fin.last d) = p.2 then 1 else 0)
  have hE_iso : Eᴴ * E = 1 := by
    ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    let eSnoc : (Fin (d + 1) → Fin 2) ≃ (Fin d → Fin 2) × Fin 2 :=
      { toFun := fun x ↦ (Fin.init x, x (Fin.last d))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun x ↦ Fin.snoc_init_self x
        right_inv := fun p ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_last] }
    rw [← Equiv.sum_comp eSnoc.symm, Fintype.sum_prod_type]
    have hterm (y : Fin d → Fin 2) (c : Fin 2) :
        Eᴴ (k₁, b₁) (eSnoc.symm (y, c)) * E (eSnoc.symm (y, c)) (k₂, b₂) =
          ((dickeIso d)ᴴ k₁ y * dickeIso d y k₂) *
            ((if c = b₁ then (1 : ℂ) else 0) * (if c = b₂ then (1 : ℂ) else 0)) := by
      simp only [conjTranspose_apply, E, of_apply, eSnoc, Equiv.coe_fn_symm_mk, Fin.init_snoc,
        Fin.snoc_last, star_mul']
      have hs : star (if c = b₁ then (1 : ℂ) else 0) = if c = b₁ then (1 : ℂ) else 0 := by
        split_ifs <;> simp
      rw [hs]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : (∑ y : Fin d → Fin 2, (dickeIso d)ᴴ k₁ y * dickeIso d y k₂) =
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) k₁ k₂ := by
      have h := congr_fun (congr_fun (dickeIso_conjTranspose_mul_self d) k₁) k₂
      simpa [Matrix.mul_apply] using h
    have h2 : (∑ c : Fin 2, (if c = b₁ then (1 : ℂ) else 0) * (if c = b₂ then (1 : ℂ) else 0)) =
        if b₁ = b₂ then 1 else 0 := by
      rw [Finset.sum_eq_single b₁]
      · by_cases hb : b₁ = b₂ <;> simp [hb]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    by_cases hk : k₁ = k₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [hk, hb, Prod.mk.injEq, Matrix.one_apply]
  have hE_pull :
      Eᴴ * T.kroneckerPower (Fin (d + 1)) * E = symPowerMatrix d T ⊗ₖ T := by
    let eSnoc : (Fin (d + 1) → Fin 2) ≃ (Fin d → Fin 2) × Fin 2 :=
      { toFun := fun x ↦ (Fin.init x, x (Fin.last d))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun x ↦ Fin.snoc_init_self x
        right_inv := fun p ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_last] }
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, kroneckerMap_apply]
    rw [← Equiv.sum_comp eSnoc.symm, Fintype.sum_prod_type]
    have hinner (y : Fin d → Fin 2) (c : Fin 2) :
        (∑ x : Fin (d + 1) → Fin 2,
            Eᴴ (i, a) x * T.kroneckerPower (Fin (d + 1)) x (eSnoc.symm (y, c))) =
          ((dickeIso d)ᴴ * T.kroneckerPower (Fin d)) i y * T a c := by
      rw [← Equiv.sum_comp eSnoc.symm, Fintype.sum_prod_type]
      have hterm (z : Fin d → Fin 2) (r : Fin 2) :
          Eᴴ (i, a) (eSnoc.symm (z, r)) *
              T.kroneckerPower (Fin (d + 1)) (eSnoc.symm (z, r)) (eSnoc.symm (y, c)) =
            ((dickeIso d)ᴴ i z * T.kroneckerPower (Fin d) z y) *
              ((if r = a then (1 : ℂ) else 0) * T r c) := by
        simp only [conjTranspose_apply, E, of_apply, eSnoc, Equiv.coe_fn_symm_mk, Fin.init_snoc,
          Fin.snoc_last, Matrix.kroneckerPower_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
          star_mul']
        have hs : star (if r = a then (1 : ℂ) else 0) = if r = a then (1 : ℂ) else 0 := by
          split_ifs <;> simp
        rw [hs]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hr : (∑ r : Fin 2, (if r = a then (1 : ℂ) else 0) * T r c) = T a c := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hr, Matrix.mul_apply]
    simp_rw [hinner]
    have houter (y : Fin d → Fin 2) (c : Fin 2) :
        ((dickeIso d)ᴴ * T.kroneckerPower (Fin d)) i y * T a c * E (eSnoc.symm (y, c)) (j, b) =
          (((dickeIso d)ᴴ * T.kroneckerPower (Fin d)) i y * dickeIso d y j) *
            (T a c * if c = b then (1 : ℂ) else 0) := by
      simp only [E, of_apply, eSnoc, Equiv.coe_fn_symm_mk, Fin.init_snoc, Fin.snoc_last]
      ring
    simp_rw [houter, ← Finset.mul_sum, ← Finset.sum_mul]
    have hc : (∑ c : Fin 2, T a c * if c = b then (1 : ℂ) else 0) = T a b := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hc]
    have hsym : (dickeIso d)ᴴ * T.kroneckerPower (Fin d) * dickeIso d = symPowerMatrix d T := by
      rw [Matrix.mul_assoc, kroneckerPower_mul_dickeIso, ← Matrix.mul_assoc,
        dickeIso_conjTranspose_mul_self, Matrix.one_mul]
    rw [← hsym, Matrix.mul_apply]
  -- Left columns of `E * cgMatrix d` equal `dickeIso (d + 1)`.
  have hE_inl (x : Fin (d + 1) → Fin 2) (j : Fin (d + 2)) :
      (E * cgMatrix d) x (Sum.inl j) = dickeIso (d + 1) x j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    have hwt := hammingWeight_snoc x
    rw [Finset.sum_add_distrib]
    by_cases hlast : x (Fin.last d) = 0
    · have hne1 : x (Fin.last d) ≠ 1 := by rw [hlast]; decide
      rw [ite_eq_right hne1, add_zero] at hwt
      have h1_zero :
          (∑ k : Fin (d + 1), E x (k, 1) * cgMatrix d (k, 1) (Sum.inl j)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [E, hne1]
      rw [h1_zero, add_zero]
      by_cases hj : j.1 < d + 1
      · rw [Finset.sum_eq_single (⟨j.1, hj⟩ : Fin (d + 1))]
        · simp only [E, of_apply, hlast, ↓reduceIte, mul_one, cgMatrix, dickeIso_apply,
            dickeVec_apply, hwt]
          by_cases hw : hammingWeight (Fin.init x) = j.1
          · rw [ite_eq_left hw, ite_eq_left hw]
            have hchoose := choose_succ_mul_sub d j.1 (Nat.lt_succ_iff.mp hj)
            have hden : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
            have hcd : (0 : ℝ) < Nat.choose d j.1 :=
              Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp hj))
            have hcd1 : (0 : ℝ) < Nat.choose (d + 1) j.1 :=
              Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (Nat.lt_succ_iff.mp hj)))
            have hreal :
                (Real.sqrt (Nat.choose d j.1 : ℝ))⁻¹ *
                    Real.sqrt (((d + 1 - j.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) =
                  (Real.sqrt (Nat.choose (d + 1) j.1 : ℝ))⁻¹ := by
              rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
                ← Real.sqrt_inv]
              congr 1
              field_simp [hden.ne', hcd.ne', hcd1.ne']
              linarith
            exact_mod_cast hreal
          · simp [hw]
        · intro k _ hk
          have hne : k.1 ≠ j.1 := fun h ↦ hk (Fin.ext h)
          simp [cgMatrix, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hj_eq : j.1 = d + 1 := by omega
        have hzero : ∀ k : Fin (d + 1), E x (k, 0) * cgMatrix d (k, 0) (Sum.inl j) = 0 := by
          intro k
          have hne : k.1 ≠ j.1 := by omega
          simp [cgMatrix, hne]
        rw [Finset.sum_eq_zero fun k _ ↦ hzero k]
        have hne : hammingWeight x ≠ j.1 := by
          have := hammingWeight_le (Fin.init x); omega
        simp [dickeIso_apply, dickeVec_apply, hne]
    · have h1 : x (Fin.last d) = 1 := by
        have hfin := (x (Fin.last d)).2
        omega
      rw [ite_eq_left h1] at hwt
      have h0_zero :
          (∑ k : Fin (d + 1), E x (k, 0) * cgMatrix d (k, 0) (Sum.inl j)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [E, hlast]
      rw [h0_zero, zero_add]
      by_cases hj : 0 < j.1
      · rw [Finset.sum_eq_single (⟨j.1 - 1, by omega⟩ : Fin (d + 1))]
        · have hadd : j.1 - 1 + 1 = j.1 := by omega
          simp only [E, of_apply, h1, ↓reduceIte, mul_one, cgMatrix, hadd, dickeIso_apply,
            dickeVec_apply]
          by_cases hw : hammingWeight (Fin.init x) = j.1 - 1
          · have hwx : hammingWeight x = j.1 := by omega
            rw [ite_eq_left hw, ite_eq_left hwx]
            have hchoose := choose_succ_mul_idx d j.1 hj (Nat.lt_succ_iff.mp j.2)
            have hden : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
            have hcd : (0 : ℝ) < Nat.choose d (j.1 - 1) :=
              Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            have hcd1 : (0 : ℝ) < Nat.choose (d + 1) j.1 :=
              Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.2))
            have hreal :
                (Real.sqrt (Nat.choose d (j.1 - 1) : ℝ))⁻¹ *
                    Real.sqrt ((j.1 : ℝ) / ((d + 1 : ℕ) : ℝ)) =
                  (Real.sqrt (Nat.choose (d + 1) j.1 : ℝ))⁻¹ := by
              rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
                ← Real.sqrt_inv]
              congr 1
              field_simp [hden.ne', hcd.ne', hcd1.ne']
              linarith
            exact_mod_cast hreal
          · have hwx : hammingWeight x ≠ j.1 := by omega
            simp [hw, hwx]
        · intro k _ hk
          have hne : k.1 + 1 ≠ j.1 := fun h ↦ hk (Fin.ext (show k.1 = j.1 - 1 by omega))
          simp [cgMatrix, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hj0 : j.1 = 0 := by omega
        have hzero : ∀ k : Fin (d + 1), E x (k, 1) * cgMatrix d (k, 1) (Sum.inl j) = 0 := by
          intro k
          have hne : k.1 + 1 ≠ j.1 := by omega
          simp [cgMatrix, hne]
        rw [Finset.sum_eq_zero fun k _ ↦ hzero k]
        have hne : hammingWeight x ≠ j.1 := by omega
        simp [dickeIso_apply, dickeVec_apply, hne]
  -- Now prove `(E * cgMatrix d)ᴴ * T^{⊗(d+1)} * (E * cgMatrix d)` equals the RHS block-by-block!
  have hmain :
      (E * cgMatrix d)ᴴ * T.kroneckerPower (Fin (d + 1)) * (E * cgMatrix d) =
        Matrix.fromBlocks (symPowerMatrix (d + 1) T) 0 0 (cgBottomBlock T d) := by
    have hV_iso : (E * cgMatrix d)ᴴ * (E * cgMatrix d) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ E, hE_iso, Matrix.one_mul,
        cgMatrix_conjTranspose_mul_self]
    -- Show `T^{⊗(d+1)} * (E * cgMatrix d) = (E * cgMatrix d) * RHS` columnwise!
    have hcol :
        T.kroneckerPower (Fin (d + 1)) * (E * cgMatrix d) =
          (E * cgMatrix d) *
            Matrix.fromBlocks (symPowerMatrix (d + 1) T) 0 0 (cgBottomBlock T d) := by
      ext x q
      cases q with
      | inl j =>
        have hlhs :
            (T.kroneckerPower (Fin (d + 1)) * (E * cgMatrix d)) x (Sum.inl j) =
              (T.kroneckerPower (Fin (d + 1)) * dickeIso (d + 1)) x j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [hE_inl]
        have hrhs :
            ((E * cgMatrix d) * Matrix.fromBlocks (symPowerMatrix (d + 1) T) 0 0
                (cgBottomBlock T d)) x (Sum.inl j) =
              (dickeIso (d + 1) * symPowerMatrix (d + 1) T) x j := by
          rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
          simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
            Finset.sum_const_zero, add_zero]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hE_inl]
        rw [hlhs, hrhs, kroneckerPower_mul_dickeIso]
      | inr j =>
        cases d with
        | zero => exact Fin.elim0 j
        | succ d' =>
          -- Use the symmetrized singlet trick: `(P_{sym, d'+1} ⊗ I_2) (|D^{d'}_j⟩ ⊗ |χ⟩)`.
          let P : Matrix (Fin (d' + 2) → Fin 2) (Fin (d' + 2) → Fin 2) ℂ := E * Eᴴ
          have hP_comm : Commute P (T.kroneckerPower (Fin (d' + 2))) := by
            change P * T.kroneckerPower (Fin (d' + 2)) =
              T.kroneckerPower (Fin (d' + 2)) * P
            let eSnoc : (Fin (d' + 2) → Fin 2) ≃ (Fin (d' + 1) → Fin 2) × Fin 2 :=
              { toFun := fun x ↦ (Fin.init x, x (Fin.last (d' + 1)))
                invFun := fun p ↦ Fin.snoc p.1 p.2
                left_inv := fun x ↦ Fin.snoc_init_self x
                right_inv := fun p ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_last] }
            have hP_apply (u v : Fin (d' + 2) → Fin 2) :
                P u v = (dickeIso (d' + 1) * (dickeIso (d' + 1))ᴴ) (Fin.init u) (Fin.init v) *
                  if u (Fin.last (d' + 1)) = v (Fin.last (d' + 1)) then 1 else 0 := by
              rw [show P = E * Eᴴ from rfl, Matrix.mul_apply, Fintype.sum_prod_type]
              have hterm (k : Fin (d' + 2)) (b : Fin 2) :
                  E u (k, b) * Eᴴ (k, b) v =
                    (dickeIso (d' + 1) (Fin.init u) k * (dickeIso (d' + 1))ᴴ k (Fin.init v)) *
                      ((if u (Fin.last (d' + 1)) = b then (1 : ℂ) else 0) *
                        if v (Fin.last (d' + 1)) = b then (1 : ℂ) else 0) := by
                simp only [E, conjTranspose_apply, of_apply, star_mul']
                have hs : star (if v (Fin.last (d' + 1)) = b then (1 : ℂ) else 0) =
                    if v (Fin.last (d' + 1)) = b then (1 : ℂ) else 0 := by
                  split_ifs <;> simp
                rw [hs]; ring
              simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
              have hb : (∑ b : Fin 2,
                  (if u (Fin.last (d' + 1)) = b then (1 : ℂ) else 0) *
                    if v (Fin.last (d' + 1)) = b then (1 : ℂ) else 0) =
                  if u (Fin.last (d' + 1)) = v (Fin.last (d' + 1)) then 1 else 0 := by
                rw [Finset.sum_eq_single (u (Fin.last (d' + 1)))]
                · by_cases h : u (Fin.last (d' + 1)) = v (Fin.last (d' + 1))
                  · simp [h]
                  · simp [h, Ne.symm h]
                · intro b _ hb; simp [hb.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hb, Matrix.mul_apply]
            ext u v
            rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp eSnoc.symm,
              ← Equiv.sum_comp eSnoc.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
            have hl (z : Fin (d' + 1) → Fin 2) (b : Fin 2) :
                P u (eSnoc.symm (z, b)) * T.kroneckerPower (Fin (d' + 2)) (eSnoc.symm (z, b)) v =
                  ((dickeIso (d' + 1) * (dickeIso (d' + 1))ᴴ) (Fin.init u) z *
                      T.kroneckerPower (Fin (d' + 1)) z (Fin.init v)) *
                    ((if u (Fin.last (d' + 1)) = b then (1 : ℂ) else 0) *
                      T b (v (Fin.last (d' + 1)))) := by
              rw [hP_apply]
              simp only [eSnoc, Equiv.coe_fn_symm_mk, Fin.init_snoc, Fin.snoc_last,
                Matrix.kroneckerPower_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.init]
              ring
            have hr (z : Fin (d' + 1) → Fin 2) (b : Fin 2) :
                T.kroneckerPower (Fin (d' + 2)) u (eSnoc.symm (z, b)) * P (eSnoc.symm (z, b)) v =
                  (T.kroneckerPower (Fin (d' + 1)) (Fin.init u) z *
                      (dickeIso (d' + 1) * (dickeIso (d' + 1))ᴴ) z (Fin.init v)) *
                    (T (u (Fin.last (d' + 1))) b *
                      if b = v (Fin.last (d' + 1)) then (1 : ℂ) else 0) := by
              rw [hP_apply]
              simp only [eSnoc, Equiv.coe_fn_symm_mk, Fin.init_snoc, Fin.snoc_last,
                Matrix.kroneckerPower_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.init]
              ring
            simp_rw [hl, hr, ← Finset.mul_sum, ← Finset.sum_mul]
            have h1 : (∑ b : Fin 2, (if u (Fin.last (d' + 1)) = b then (1 : ℂ) else 0) *
                T b (v (Fin.last (d' + 1)))) =
                T (u (Fin.last (d' + 1))) (v (Fin.last (d' + 1))) := by
              rw [Finset.sum_eq_single (u (Fin.last (d' + 1)))]
              · simp
              · intro b _ hb; simp [hb.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            have h2 : (∑ b : Fin 2, T (u (Fin.last (d' + 1))) b *
                if b = v (Fin.last (d' + 1)) then (1 : ℂ) else 0) =
                T (u (Fin.last (d' + 1))) (v (Fin.last (d' + 1))) := by
              rw [Finset.sum_eq_single (v (Fin.last (d' + 1)))]
              · simp
              · intro b _ hb; simp [hb]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, h2]
            congr 1
            have hc := congr_fun (congr_fun (commute_dickeProj_kroneckerPower (d' + 1) T).eq
              (Fin.init u)) (Fin.init v)
            simpa [Matrix.mul_apply] using hc
          -- Define the singlet-embedded matrix `W : (Fin (d'+2) → Fin 2) × Fin (d'+1)`.
          let chi : Fin 2 → Fin 2 → ℂ := fun a b ↦
            if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
          let W : Matrix (Fin (d' + 2) → Fin 2) (Fin (d' + 1)) ℂ :=
            Matrix.of fun y k ↦
              dickeIso d' (Fin.init (Fin.init y)) k *
                chi (Fin.init y (Fin.last d')) (y (Fin.last (d' + 1)))
          -- Step A: `T^{⊗(d'+2)} * W = W * (T.det • symPowerMatrix d' T)`.
          have hTW :
              T.kroneckerPower (Fin (d' + 2)) * W = W * (T.det • symPowerMatrix d' T) := by
            let e2 : (Fin (d' + 2) → Fin 2) ≃ ((Fin d' → Fin 2) × Fin 2) × Fin 2 :=
              { toFun := fun y ↦ ((Fin.init (Fin.init y), Fin.init y (Fin.last d')),
                    y (Fin.last (d' + 1)))
                invFun := fun p ↦ Fin.snoc (Fin.snoc p.1.1 p.1.2) p.2
                left_inv := fun y ↦ by dsimp only; rw [Fin.snoc_init_self, Fin.snoc_init_self]
                right_inv := fun p ↦ by
                  ext <;> simp [Fin.init_snoc, Fin.snoc_last] }
            have hchi (a b : Fin 2) :
                (∑ c : Fin 2, ∑ e : Fin 2, T a c * T b e * chi c e) = T.det * chi a b := by
              rw [Matrix.det_fin_two]
              fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, chi] <;> ring
            ext u k
            rw [Matrix.mul_apply, ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type,
              Fintype.sum_prod_type]
            have hterm (z : Fin d' → Fin 2) (c e : Fin 2) :
                T.kroneckerPower (Fin (d' + 2)) u (e2.symm ((z, c), e)) *
                    W (e2.symm ((z, c), e)) k =
                  (T.kroneckerPower (Fin d') (Fin.init (Fin.init u)) z * dickeIso d' z k) *
                    (T (Fin.init u (Fin.last d')) c * T (u (Fin.last (d' + 1))) e * chi c e) := by
              simp only [W, of_apply, e2, Equiv.coe_fn_symm_mk, Fin.init_snoc, Fin.snoc_last,
                Matrix.kroneckerPower_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.init]
              ring
            simp_rw [hterm]
            have hpull :
                (∑ z : Fin d' → Fin 2, ∑ c : Fin 2, ∑ e : Fin 2,
                    (T.kroneckerPower (Fin d') (Fin.init (Fin.init u)) z * dickeIso d' z k) *
                      (T (Fin.init u (Fin.last d')) c * T (u (Fin.last (d' + 1))) e * chi c e)) =
                  (∑ z : Fin d' → Fin 2,
                      T.kroneckerPower (Fin d') (Fin.init (Fin.init u)) z * dickeIso d' z k) *
                    (∑ c : Fin 2, ∑ e : Fin 2,
                      T (Fin.init u (Fin.last d')) c * T (u (Fin.last (d' + 1))) e * chi c e) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            rw [hpull, hchi]
            have hmul1 :
                (∑ z : Fin d' → Fin 2,
                    T.kroneckerPower (Fin d') (Fin.init (Fin.init u)) z * dickeIso d' z k) =
                  (dickeIso d' * symPowerMatrix d' T) (Fin.init (Fin.init u)) k := by
              rw [← kroneckerPower_mul_dickeIso, Matrix.mul_apply]
            rw [hmul1, Matrix.mul_apply, Matrix.mul_apply]
            simp only [W, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          -- Step B: `P * W = c • (E * cgMatrix (d'+1))_{inr}` with `c = √((d'+2)/(d'+1)) ≠ 0`!
          let cScale : ℂ := ((Real.sqrt (((d' + 2 : ℕ) : ℝ) / ((d' + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
          have hcScale_ne : cScale ≠ 0 := by
            have hpos : (0 : ℝ) < ((d' + 2 : ℕ) : ℝ) / ((d' + 1 : ℕ) : ℝ) :=
              div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.succ_pos _))
            dsimp only [cScale]
            exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
          have hPW (u : Fin (d' + 2) → Fin 2) (k : Fin (d' + 1)) :
              (P * W) u k = cScale * (E * cgMatrix (d' + 1)) u (Sum.inr k) := by
            -- Compute `Eᴴ * W` directly!
            have hEW (m : Fin (d' + 2)) (b : Fin 2) :
                (Eᴴ * W) (m, b) k = cScale * cgMatrix (d' + 1) (m, b) (Sum.inr k) := by
              let e2 : (Fin (d' + 2) → Fin 2) ≃ ((Fin d' → Fin 2) × Fin 2) × Fin 2 :=
                { toFun := fun y ↦ ((Fin.init (Fin.init y), Fin.init y (Fin.last d')),
                      y (Fin.last (d' + 1)))
                  invFun := fun p ↦ Fin.snoc (Fin.snoc p.1.1 p.1.2) p.2
                  left_inv := fun y ↦ by dsimp only; rw [Fin.snoc_init_self, Fin.snoc_init_self]
                  right_inv := fun p ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_last] }
              rw [Matrix.mul_apply, ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type,
                Fintype.sum_prod_type]
              have hterm (z : Fin d' → Fin 2) (a c : Fin 2) :
                  Eᴴ (m, b) (e2.symm ((z, a), c)) * W (e2.symm ((z, a), c)) k =
                    ((dickeIso (d' + 1))ᴴ m (Fin.snoc z a) * dickeIso d' z k) *
                      ((if c = b then (1 : ℂ) else 0) * chi a c) := by
                simp only [conjTranspose_apply, E, W, of_apply, e2, Equiv.coe_fn_symm_mk,
                  Fin.init_snoc, Fin.snoc_last, star_mul']
                have hs : star (if c = b then (1 : ℂ) else 0) = if c = b then (1 : ℂ) else 0 := by
                  split_ifs <;> simp
                rw [hs]; ring
              simp_rw [hterm]
              have hpull :
                  (∑ z : Fin d' → Fin 2, ∑ a : Fin 2, ∑ c : Fin 2,
                      ((dickeIso (d' + 1))ᴴ m (Fin.snoc z a) * dickeIso d' z k) *
                        ((if c = b then (1 : ℂ) else 0) * chi a c)) =
                    ∑ a : Fin 2,
                      (∑ z : Fin d' → Fin 2,
                          (dickeIso (d' + 1))ᴴ m (Fin.snoc z a) * dickeIso d' z k) *
                        chi a b := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                have hinner_c (z : Fin d' → Fin 2) :
                    (∑ c : Fin 2,
                        ((dickeIso (d' + 1))ᴴ m (Fin.snoc z a) * dickeIso d' z k) *
                          ((if c = b then (1 : ℂ) else 0) * chi a c)) =
                      ((dickeIso (d' + 1))ᴴ m (Fin.snoc z a) * dickeIso d' z k) * chi a b := by
                  rw [Finset.sum_eq_single b]
                  · simp
                  · intro c _ hc; simp [hc]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp_rw [hinner_c, ← Finset.sum_mul]
              rw [hpull, Fin.sum_univ_two]
              have hsum0 :
                  (∑ z : Fin d' → Fin 2, (dickeIso (d' + 1))ᴴ m (Fin.snoc z 0) * dickeIso d' z k) =
                    if m.1 = k.1 then
                      ((Real.sqrt (((d' + 1 - k.1 : ℕ) : ℝ) / ((d' + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
                    else 0 := by
                have hterm0 (z : Fin d' → Fin 2) :
                    (dickeIso (d' + 1))ᴴ m (Fin.snoc z 0) * dickeIso d' z k =
                      if hammingWeight z = k.1 then
                        if m.1 = k.1 then
                          ((Real.sqrt (Nat.choose (d' + 1) k.1 : ℝ) : ℝ) : ℂ)⁻¹ *
                            ((Real.sqrt (Nat.choose d' k.1 : ℝ) : ℝ) : ℂ)⁻¹
                        else 0
                      else 0 := by
                  have hw : hammingWeight (Fin.snoc z (0 : Fin 2)) = hammingWeight z := by
                    rw [hammingWeight_snoc, Fin.init_snoc, Fin.snoc_last]; simp
                  simp only [conjTranspose_apply, dickeIso_apply, dickeVec_apply, hw]
                  by_cases hz : hammingWeight z = k.1
                  · by_cases hm : m.1 = k.1
                    · simp [hz, hm, Complex.star_def]
                    · have hne : k.1 ≠ m.1 := Ne.symm hm
                      simp [hz, hm, hne]
                  · simp [hz]
                simp_rw [hterm0, Finset.sum_ite, Finset.sum_const_zero, add_zero]
                by_cases hm : m.1 = k.1
                · rw [ite_eq_left hm]
                  simp only [hm, Finset.filter_true, Finset.sum_const, nsmul_eq_mul,
                    card_hammingWeight]
                  have hchoose := choose_succ_mul_sub d' k.1 (Nat.lt_succ_iff.mp k.2)
                  have hden : (0 : ℝ) < (d' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d')
                  have hcd : (0 : ℝ) < Nat.choose d' k.1 :=
                    Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))
                  have hcd1 : (0 : ℝ) < Nat.choose (d' + 1) k.1 :=
                    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (Nat.lt_succ_iff.mp k.2)))
                  have hreal :
                      (Nat.choose d' k.1 : ℝ) *
                          ((Real.sqrt (Nat.choose (d' + 1) k.1 : ℝ))⁻¹ *
                            (Real.sqrt (Nat.choose d' k.1 : ℝ))⁻¹) =
                        Real.sqrt (((d' + 1 - k.1 : ℕ) : ℝ) / ((d' + 1 : ℕ) : ℝ)) := by
                    have hsq : Real.sqrt (Nat.choose d' k.1 : ℝ) *
                        Real.sqrt (Nat.choose d' k.1 : ℝ) = (Nat.choose d' k.1 : ℝ) :=
                      Real.mul_self_sqrt (Nat.cast_nonneg _)
                    have h1 : (Nat.choose d' k.1 : ℝ) *
                        ((Real.sqrt (Nat.choose (d' + 1) k.1 : ℝ))⁻¹ *
                          (Real.sqrt (Nat.choose d' k.1 : ℝ))⁻¹) =
                        Real.sqrt ((Nat.choose d' k.1 : ℝ) / (Nat.choose (d' + 1) k.1 : ℝ)) := by
                      rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv]
                      have hne : Real.sqrt (Nat.choose d' k.1 : ℝ) ≠ 0 :=
                        (Real.sqrt_pos.mpr hcd).ne'
                      conv_lhs => rw [← hsq]
                      field_simp [hne]
                      exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
                    rw [h1]
                    congr 1
                    rw [div_eq_div_iff hcd1.ne' hden.ne']
                    linarith
                  exact_mod_cast hreal
                · simp [hm]
              have hsum1 :
                  (∑ z : Fin d' → Fin 2, (dickeIso (d' + 1))ᴴ m (Fin.snoc z 1) * dickeIso d' z k) =
                    if m.1 = k.1 + 1 then
                      ((Real.sqrt (((k.1 + 1 : ℕ) : ℝ) / ((d' + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
                    else 0 := by
                have hterm1 (z : Fin d' → Fin 2) :
                    (dickeIso (d' + 1))ᴴ m (Fin.snoc z 1) * dickeIso d' z k =
                      if hammingWeight z = k.1 then
                        if m.1 = k.1 + 1 then
                          ((Real.sqrt (Nat.choose (d' + 1) (k.1 + 1) : ℝ) : ℝ) : ℂ)⁻¹ *
                            ((Real.sqrt (Nat.choose d' k.1 : ℝ) : ℝ) : ℂ)⁻¹
                        else 0
                      else 0 := by
                  have hw : hammingWeight (Fin.snoc z (1 : Fin 2)) = hammingWeight z + 1 := by
                    rw [hammingWeight_snoc, Fin.init_snoc, Fin.snoc_last]; simp
                  simp only [conjTranspose_apply, dickeIso_apply, dickeVec_apply, hw]
                  by_cases hz : hammingWeight z = k.1
                  · by_cases hm : m.1 = k.1 + 1
                    · simp [hz, hm, Complex.star_def]
                    · have hne : k.1 + 1 ≠ m.1 := Ne.symm hm
                      simp [hz, hm, hne]
                  · simp [hz]
                simp_rw [hterm1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
                by_cases hm : m.1 = k.1 + 1
                · rw [ite_eq_left hm]
                  simp only [hm, Finset.filter_true, Finset.sum_const, nsmul_eq_mul,
                    card_hammingWeight]
                  have hchoose := choose_succ_mul_idx d' (k.1 + 1) (Nat.succ_pos _) (by omega)
                  have hden : (0 : ℝ) < (d' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d')
                  have hcd : (0 : ℝ) < Nat.choose d' k.1 :=
                    Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))
                  have hcd1 : (0 : ℝ) < Nat.choose (d' + 1) (k.1 + 1) :=
                    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
                  have hreal :
                      (Nat.choose d' k.1 : ℝ) *
                          ((Real.sqrt (Nat.choose (d' + 1) (k.1 + 1) : ℝ))⁻¹ *
                            (Real.sqrt (Nat.choose d' k.1 : ℝ))⁻¹) =
                        Real.sqrt (((k.1 + 1 : ℕ) : ℝ) / ((d' + 1 : ℕ) : ℝ)) := by
                    have hsq : Real.sqrt (Nat.choose d' k.1 : ℝ) *
                        Real.sqrt (Nat.choose d' k.1 : ℝ) = (Nat.choose d' k.1 : ℝ) :=
                      Real.mul_self_sqrt (Nat.cast_nonneg _)
                    have h1 : (Nat.choose d' k.1 : ℝ) *
                        ((Real.sqrt (Nat.choose (d' + 1) (k.1 + 1) : ℝ))⁻¹ *
                          (Real.sqrt (Nat.choose d' k.1 : ℝ))⁻¹) =
                        Real.sqrt ((Nat.choose d' k.1 : ℝ) /
                          (Nat.choose (d' + 1) (k.1 + 1) : ℝ)) := by
                      rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv]
                      have hne : Real.sqrt (Nat.choose d' k.1 : ℝ) ≠ 0 :=
                        (Real.sqrt_pos.mpr hcd).ne'
                      conv_lhs => rw [← hsq]
                      field_simp [hne]
                      exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
                    rw [h1]
                    congr 1
                    rw [div_eq_div_iff hcd1.ne' hden.ne']
                    have hc' : ((k.1 + 1 : ℕ) : ℝ) * (Nat.choose (d' + 1) (k.1 + 1) : ℝ) =
                        ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' k.1 : ℝ) := by
                      simpa [Nat.add_sub_cancel] using hchoose
                    linarith
                  exact_mod_cast hreal
                · simp [hm]
              rw [hsum0, hsum1]
              have hsqrt_cancel (a : ℕ) :
                  Real.sqrt (((d' + 2 : ℕ) : ℝ) / ((d' + 1 : ℕ) : ℝ)) *
                      Real.sqrt ((a : ℝ) / ((d' + 2 : ℕ) : ℝ)) =
                    Real.sqrt ((a : ℝ) / ((d' + 1 : ℕ) : ℝ)) := by
                rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
                congr 1
                have h2ne : ((d' + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
                field_simp [h2ne]
              fin_cases b
              · simp only [chi, ↓reduceIte, Fin.zero_eta, zero_ne_one, and_false, and_true,
                  mul_zero, zero_add, mul_neg, mul_one, cgMatrix, of_apply]
                by_cases hm : m.1 = k.1 + 1
                · rw [ite_eq_left hm, ite_eq_left hm, mul_neg]
                  congr 1
                  dsimp only [cScale]
                  exact_mod_cast (hsqrt_cancel (k.1 + 1)).symm
                · simp [hm]
              · simp only [chi, ↓reduceIte, Fin.mk_one, one_ne_zero, and_false, and_true,
                  mul_one, mul_zero, add_zero, cgMatrix, of_apply]
                by_cases hm : m.1 = k.1
                · rw [ite_eq_left hm, ite_eq_left hm]
                  dsimp only [cScale]
                  exact_mod_cast (hsqrt_cancel (d' + 1 - k.1)).symm
                · simp [hm]
            calc
              (P * W) u k = (E * (Eᴴ * W)) u k := by simp [P, Matrix.mul_assoc]
              _ = ∑ p : Fin (d' + 2) × Fin 2, E u p * (Eᴴ * W) p k := by rw [Matrix.mul_apply]
              _ = ∑ p : Fin (d' + 2) × Fin 2,
                    E u p * (cScale * cgMatrix (d' + 1) p (Sum.inr k)) :=
                  Finset.sum_congr rfl fun p _ ↦ by rw [hEW p.1 p.2]
              _ = cScale * (E * cgMatrix (d' + 1)) u (Sum.inr k) := by
                  rw [Matrix.mul_apply, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun p _ ↦ by ring
          -- Combine `hP_comm`, `hTW`, and `hPW`, then cancel `cScale ≠ 0`.
          have hscaled :
              cScale * (T.kroneckerPower (Fin (d' + 2)) * (E * cgMatrix (d' + 1))) x (Sum.inr j) =
                cScale * ((E * cgMatrix (d' + 1)) *
                  Matrix.fromBlocks (symPowerMatrix (d' + 2) T) 0 0
                    (T.det • symPowerMatrix d' T)) x (Sum.inr j) := by
            have hlhs :
                cScale * (T.kroneckerPower (Fin (d' + 2)) * (E * cgMatrix (d' + 1))) x (Sum.inr j) =
                  (T.kroneckerPower (Fin (d' + 2)) * (P * W)) x j := by
              rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ ↦ by rw [hPW y j]; ring
            have hrhs :
                cScale * ((E * cgMatrix (d' + 1)) *
                    Matrix.fromBlocks (symPowerMatrix (d' + 2) T) 0 0
                      (T.det • symPowerMatrix d' T)) x (Sum.inr j) =
                  ((P * W) * (T.det • symPowerMatrix d' T)) x j := by
              rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
              simp only [fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
                Finset.sum_const_zero, zero_add]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [hPW x k]; ring
            rw [hlhs, hrhs]
            have heq :
                T.kroneckerPower (Fin (d' + 2)) * (P * W) =
                  (P * W) * (T.det • symPowerMatrix d' T) := by
              calc
                T.kroneckerPower (Fin (d' + 2)) * (P * W)
                    = (T.kroneckerPower (Fin (d' + 2)) * P) * W := by rw [← Matrix.mul_assoc]
                _ = (P * T.kroneckerPower (Fin (d' + 2))) * W := by rw [hP_comm.eq]
                _ = P * (T.kroneckerPower (Fin (d' + 2)) * W) := by rw [Matrix.mul_assoc]
                _ = P * (W * (T.det • symPowerMatrix d' T)) := by rw [hTW]
                _ = (P * W) * (T.det • symPowerMatrix d' T) := by rw [← Matrix.mul_assoc]
            rw [heq]
          exact mul_left_cancel₀ hcScale_ne hscaled
    calc
      (E * cgMatrix d)ᴴ * T.kroneckerPower (Fin (d + 1)) * (E * cgMatrix d)
          = (E * cgMatrix d)ᴴ * (T.kroneckerPower (Fin (d + 1)) * (E * cgMatrix d)) := by
            rw [Matrix.mul_assoc]
      _ = (E * cgMatrix d)ᴴ * ((E * cgMatrix d) *
            Matrix.fromBlocks (symPowerMatrix (d + 1) T) 0 0 (cgBottomBlock T d)) := by rw [hcol]
      _ = ((E * cgMatrix d)ᴴ * (E * cgMatrix d)) *
            Matrix.fromBlocks (symPowerMatrix (d + 1) T) 0 0 (cgBottomBlock T d) := by
            rw [← Matrix.mul_assoc]
      _ = Matrix.fromBlocks (symPowerMatrix (d + 1) T) 0 0 (cgBottomBlock T d) := by
            rw [hV_iso, Matrix.one_mul]
  calc
    (cgMatrix d)ᴴ * (symPowerMatrix d T ⊗ₖ T) * cgMatrix d
        = (cgMatrix d)ᴴ * (Eᴴ * T.kroneckerPower (Fin (d + 1)) * E) * cgMatrix d := by
          rw [hE_pull]
    _ = (E * cgMatrix d)ᴴ * T.kroneckerPower (Fin (d + 1)) * (E * cgMatrix d) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Matrix.fromBlocks (symPowerMatrix (d + 1) T) 0 0 (cgBottomBlock T d) := hmain

end Papers.arxiv_2608_15870
