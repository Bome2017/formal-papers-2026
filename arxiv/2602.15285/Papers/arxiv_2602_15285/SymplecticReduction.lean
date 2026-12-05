module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Khoruzhii, Patrick Gelß, Sebastian
   Pokutta, "Tensor Decomposition for Non-Clifford Gate Minimization", arXiv:2602.15285,
   https://arxiv.org/abs/2602.15285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15285.BasisChange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Quadratic Form Reduction and Symplectic Gaussian Elimination (SGE)

Formalization of Sec. 5 and Appendix B of
*Tensor Decomposition for Non-Clifford Gate Minimization* (`arXiv:2602.15285`), building
directly on `TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis`.

## Main definitions

* `Papers.arxiv_2602_15285.IsAltMatrix`: alternating (symmetric zero-diagonal) binary
  matrix over `𝔽₂`.
* `Papers.arxiv_2602_15285.wedge2Tensor`: exterior product `B ∧ z` of an alternating
  matrix `B` with a shared linear factor `z`.
* `Papers.arxiv_2602_15285.canonicalSymplecticBlock`: canonical block-diagonal matrix
  consisting of `r` hyperbolic `2 × 2` blocks `[[0, 1], [1, 0]]` followed by zeros.
* `Papers.arxiv_2602_15285.sgeExampleMatrix`: the `3 × 3` alternating matrix of
  Appendix B (`main.tex:912`).

## Main results

* `Papers.arxiv_2602_15285.sum_tripleWedge_shared_factor`,
  `Papers.arxiv_2602_15285.quadForm_sharedFactor_eq_altMatrix`: grouping terms sharing a
  common factor `z` yields `(z · x)` times a quadratic form governed by the alternating matrix
  `B = ∑_q (u_q ∧ v_q)` (`main.tex` Eq. `eq:alternating-matrix`).
* `Papers.arxiv_2602_15285.exists_congruence_canonicalSymplecticBlock`: every alternating
  binary matrix `B` is congruent via `S ∈ GL(n, 2)` (a product of elementary transvections) to
  `canonicalSymplecticBlock n r` with `2 r = rank B` (`main.tex` §5).
* `Papers.arxiv_2602_15285.altMatrix_min_wedge_decomp`,
  `Papers.arxiv_2602_15285.sge_reduction_shared_factor`: exact optimality of SGE rank
  reduction and preservation of the alternating 3-tensor (`main.tex` §5).
* `Papers.arxiv_2602_15285.sgeExample_step1`, `Papers.arxiv_2602_15285.sgeExample_step2`,
  `Papers.arxiv_2602_15285.sgeExample_factorization`: verification of the two-step SGE
  worked example reducing 2 `CCZ` gates to 1 (`main.tex` App. B).
-/

public section

namespace Papers.arxiv_2602_15285

open Cslib Matrix Module

/-! ### Alternating Binary Matrices and Shared-Factor Factorization (`main.tex` §5) -/

/-- An `n × n` binary matrix `B` over `𝔽₂` is alternating if `Bᵀ = B` and its diagonal vanishes
(`main.tex` §5). -/
structure IsAltMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop where
  /-- Symmetry `Bᵀ = B`. -/
  symm : Bᵀ = B
  /-- Zero diagonal `B_{ii} = 0`. -/
  diag : ∀ i, B i i = 0

theorem isAltMatrix_zero (n : ℕ) : IsAltMatrix (0 : Matrix (Fin n) (Fin n) (ZMod 2)) :=
  ⟨Matrix.transpose_zero, fun _ ↦ rfl⟩

theorem IsAltMatrix.add {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h₁ : IsAltMatrix B₁) (h₂ : IsAltMatrix B₂) : IsAltMatrix (B₁ + B₂) where
  symm := by rw [Matrix.transpose_add, h₁.symm, h₂.symm]
  diag i := by simp [h₁.diag i, h₂.diag i]

theorem wedge2_isAltMatrix {n : ℕ} (u v : Fin n → ZMod 2) : IsAltMatrix (wedge2 u v) where
  symm := by
    ext i j
    simp only [Matrix.transpose_apply, wedge2_apply]
    ring
  diag i := wedge2_diag u v i

theorem sum_wedge2_isAltMatrix {n : ℕ} {ι : Type*} (s : Finset ι)
    (u v : ι → Fin n → ZMod 2) :
    IsAltMatrix (∑ q ∈ s, wedge2 (u q) (v q)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isAltMatrix_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wedge2_isAltMatrix (u a) (v a)).add ih

/-- Exterior product `B ∧ z` of an alternating matrix `B` with a vector `z ∈ 𝔽₂ⁿ`,
`(B ∧ z)_{ijk} = B_{ij} z_k + B_{jk} z_i + B_{ki} z_j`. -/
def wedge2Tensor {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (z : Fin n → ZMod 2) :
    Tensor (ZMod 2) (Fin n) (Fin n) (Fin n) :=
  fun i j k ↦ B i j * z k + B j k * z i + B k i * z j

theorem wedge2Tensor_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (z : Fin n → ZMod 2)
    (i j k : Fin n) :
    wedge2Tensor B z i j k = B i j * z k + B j k * z i + B k i * z j := by rfl

theorem wedge2Tensor_wedge2 {n : ℕ} (u v z : Fin n → ZMod 2) :
    wedge2Tensor (wedge2 u v) z = tripleWedge u v z := by
  funext i j k
  rw [wedge2Tensor_apply, tripleWedge_eq_wedge2]

theorem wedge2Tensor_zero {n : ℕ} (z : Fin n → ZMod 2) :
    wedge2Tensor (0 : Matrix (Fin n) (Fin n) (ZMod 2)) z = 0 := by
  funext i j k
  simp [wedge2Tensor_apply]

theorem wedge2Tensor_add {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)) (z : Fin n → ZMod 2) :
    wedge2Tensor (B₁ + B₂) z = wedge2Tensor B₁ z + wedge2Tensor B₂ z := by
  funext i j k
  simp only [wedge2Tensor_apply, Matrix.add_apply, Pi.add_apply]
  ring

theorem wedge2Tensor_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (B : ι → Matrix (Fin n) (Fin n) (ZMod 2)) (z : Fin n → ZMod 2) :
    wedge2Tensor (∑ q ∈ s, B q) z = ∑ q ∈ s, wedge2Tensor (B q) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedge2Tensor_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, wedge2Tensor_add, ih]

/-- Grouping rank-1 terms sharing factor `z` factorizes their sum as `B ∧ z` where
`B = ∑_q (u_q ∧ v_q)` is the alternating matrix (`main.tex` Eq. `eq:alternating-matrix`). -/
theorem sum_tripleWedge_shared_factor {n : ℕ} {ι : Type*} (s : Finset ι)
    (u v : ι → Fin n → ZMod 2) (z : Fin n → ZMod 2) :
    (∑ q ∈ s, tripleWedge (u q) (v q) z) = wedge2Tensor (∑ q ∈ s, wedge2 (u q) (v q)) z := by
  rw [wedge2Tensor_sum]
  exact Finset.sum_congr rfl fun q _ ↦ (wedge2Tensor_wedge2 (u q) (v q) z).symm

/-- Induced quadratic form identity (`main.tex` §5): up to linear terms in `x`,
`∑_q (u_q · x)(v_q · x) = ∑_{i < j} B_{ij} x_i x_j` for `B = ∑_q (u_q ∧ v_q)`. -/
theorem quadForm_sharedFactor_eq_altMatrix {n : ℕ} {ι : Type*} (s : Finset ι)
    (u v : ι → Fin n → ZMod 2) (x : Fin n → ZMod 2) :
    (∑ q ∈ s, (u q ⬝ᵥ x) * (v q ⬝ᵥ x)) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then (∑ q ∈ s, wedge2 (u q) (v q)) i j * x i * x j else 0) +
      ∑ i : Fin n, (∑ q ∈ s, u q i * v q i) * x i := by
  have hsingle : ∀ (a b : Fin n → ZMod 2),
      (a ⬝ᵥ x) * (b ⬝ᵥ x) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then wedge2 a b i j * x i * x j else 0) +
        ∑ i : Fin n, a i * b i * x i := by
    intro a b
    simp only [dotProduct, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ i j : Fin n,
        a i * x i * (b j * x j) =
          (if i < j then a i * b j * x i * x j else 0) +
          (if j < i then a i * b j * x i * x j else 0) +
          (if i = j then a i * b i * x i else 0) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [hij, ne_of_lt hij, not_lt.mpr (le_of_lt hij), ite_true, ite_false, add_zero]
        ring
      · simp only [lt_irrefl, ite_false, ite_true, zero_add]
        have : a i * x i * (b i * x i) = a i * b i * (x i * x i) := by ring
        rw [this, zmod2_mul_self]
      · simp only [hji, ne_of_gt hji, not_lt.mpr (le_of_lt hji), ite_true, ite_false, zero_add,
          add_zero]
        ring
    trans (∑ i : Fin n, ∑ j : Fin n,
        ((if i < j then a i * b j * x i * x j else 0) +
         (if j < i then a i * b j * x i * x j else 0) +
         (if i = j then a i * b i * x i else 0)))
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    simp only [Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then a i * b j * x i * x j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then a j * b i * x i * x j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · ring
      · rfl
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then a i * b i * x i else 0) =
        ∑ i : Fin n, a i * b i * x i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hswap, hdiag, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [wedge2_apply]; ring
    · simp
  simp_rw [hsingle, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [Matrix.sum_apply, Finset.sum_mul]
    · simp
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-! ### Canonical Symplectic Block Form and SGE Congruence Theorem (`main.tex` §5) -/

/-- Canonical block-diagonal symplectic matrix of dimension `n` with `r` hyperbolic `2 × 2`
blocks `[[0, 1], [1, 0]]` followed by zeros (`main.tex` §5). -/
def canonicalSymplecticBlock (n r : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦
    if (i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
       (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)
    then 1 else 0

theorem canonicalSymplecticBlock_apply (n r : ℕ) (i j : Fin n) :
    canonicalSymplecticBlock n r i j =
      if (i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
         (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)
      then 1 else 0 := by rfl

theorem canonicalSymplecticBlock_isAltMatrix (n r : ℕ) :
    IsAltMatrix (canonicalSymplecticBlock n r) where
  symm := by
    ext i j
    simp only [Matrix.transpose_apply, canonicalSymplecticBlock_apply, or_comm]
  diag i := by
    simp [canonicalSymplecticBlock_apply]

/-- For `2 * r ≤ n`, `canonicalSymplecticBlock n r` is the sum of `r` standard hyperbolic
pairs `e_{2m} ∧ e_{2m+1}`. -/
theorem canonicalSymplecticBlock_eq_sum_wedge2 {n r : ℕ} (hr : 2 * r ≤ n) :
    canonicalSymplecticBlock n r =
      ∑ m : Fin r,
        wedge2 (Pi.single ⟨2 * m.val, by omega⟩ 1) (Pi.single ⟨2 * m.val + 1, by omega⟩ 1) := by
  ext i j
  rw [canonicalSymplecticBlock_apply, Matrix.sum_apply]
  by_cases h1 : i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h]
    let m₀ : Fin r := ⟨i.val / 2, by omega⟩
    rw [Finset.sum_eq_single m₀]
    · have hi0 : i = ⟨2 * m₀.val, by omega⟩ := Fin.ext (by simp [m₀]; omega)
      have hj0 : j = ⟨2 * m₀.val + 1, by omega⟩ := Fin.ext (by simp [m₀]; omega)
      simp [wedge2_apply, hi0, hj0]
    · intro m _ hm
      have hne : m.val ≠ i.val / 2 := fun h ↦ hm (Fin.ext h)
      have hi1 : i ≠ ⟨2 * m.val, by omega⟩ := fun h ↦ hne (by
        have := congrArg Fin.val h; dsimp at this; omega)
      have hi2 : i ≠ ⟨2 * m.val + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [wedge2_apply, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
    · intro hm; exact absurd (Finset.mem_univ m₀) hm
  · by_cases h2 : j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2) h]
      let m₀ : Fin r := ⟨j.val / 2, by omega⟩
      rw [Finset.sum_eq_single m₀]
      · have hj0 : j = ⟨2 * m₀.val, by omega⟩ := Fin.ext (by simp [m₀]; omega)
        have hi0 : i = ⟨2 * m₀.val + 1, by omega⟩ := Fin.ext (by simp [m₀]; omega)
        simp [wedge2_apply, hi0, hj0]
      · intro m _ hm
        have hne : m.val ≠ j.val / 2 := fun h ↦ hm (Fin.ext h)
        have hj1 : j ≠ ⟨2 * m.val, by omega⟩ := fun h ↦ hne (by
          have := congrArg Fin.val h; dsimp at this; omega)
        have hj2 : j ≠ ⟨2 * m.val + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [wedge2_apply, Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2]
      · intro hm; exact absurd (Finset.mem_univ m₀) hm
    · rw [ite_eq_right_iff.mpr (by tauto)]
      symm
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne1 : ¬ (i = ⟨2 * m.val, by omega⟩ ∧ j = ⟨2 * m.val + 1, by omega⟩) := by
        rintro ⟨hi, hj⟩; apply h1
        have := congrArg Fin.val hi; have := congrArg Fin.val hj; dsimp at *; omega
      have hne2 : ¬ (j = ⟨2 * m.val, by omega⟩ ∧ i = ⟨2 * m.val + 1, by omega⟩) := by
        rintro ⟨hj, hi⟩; apply h2
        have := congrArg Fin.val hi; have := congrArg Fin.val hj; dsimp at *; omega
      rw [wedge2_apply]
      simp only [Pi.single_apply]
      split_ifs <;> first | (simp; done) | (exfalso; tauto)

/-- Matrix rank of `canonicalSymplecticBlock n r` is `2 * r` whenever `2 * r ≤ n`. -/
theorem rank_canonicalSymplecticBlock {n r : ℕ} (hr : 2 * r ≤ n) :
    (canonicalSymplecticBlock n r).rank = 2 * r := by
  let L := Matrix.toLin' (canonicalSymplecticBlock n r)
  have hrange : LinearMap.range L =
      Submodule.span (ZMod 2)
        (Set.range fun k : Fin (2 * r) ↦ (Pi.single ⟨k.val, by omega⟩ 1 : Fin n → ZMod 2)) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hy : ∀ i : Fin n, (L x) i =
          if hi : i.val < 2 * r then
            if hev : i.val % 2 = 0 then x ⟨i.val + 1, by omega⟩ else x ⟨i.val - 1, by omega⟩
          else 0 := by
        intro i
        simp only [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          canonicalSymplecticBlock_apply]
        by_cases hi : i.val < 2 * r
        · conv_rhs => simp only [hi, dite_true]
          by_cases hev : i.val % 2 = 0
          · conv_rhs => simp only [hev, dite_true]
            let j₀ : Fin n := ⟨i.val + 1, by omega⟩
            rw [Finset.sum_eq_single j₀]
            · simp [j₀, hi, hev]
            · intro j _ hj
              have h0 : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
                  (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by
                have hne : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
                omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ j₀) hm
          · conv_rhs => simp only [hev, dite_false]
            let j₀ : Fin n := ⟨i.val - 1, by omega⟩
            rw [Finset.sum_eq_single j₀]
            · have hj0 : j₀.val < 2 * r ∧ j₀.val % 2 = 0 ∧ i.val = j₀.val + 1 := by
                simp only [j₀]; omega
              rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hj0) h, one_mul]
            · intro j _ hj
              have h0 : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
                  (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by
                have hne : j.val ≠ i.val - 1 := fun h ↦ hj (Fin.ext h)
                omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ j₀) hm
        · conv_rhs => simp only [hi, dite_false]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have h0 : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
              (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_mul]
      have hdecomp : L x = ∑ k : Fin (2 * r),
          (L x ⟨k.val, by omega⟩) • (Pi.single ⟨k.val, by omega⟩ 1 : Fin n → ZMod 2) := by
        funext i
        rw [Finset.sum_apply]
        by_cases hi : i.val < 2 * r
        · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp
          · intro k _ hk
            have hne : i ≠ ⟨k.val, by omega⟩ := fun h ↦ hk (Fin.ext (congrArg Fin.val h).symm)
            simp [Pi.single_eq_of_ne hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [hy i]
          simp only [hi, dite_false]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : i ≠ ⟨k.val, by omega⟩ := fun h ↦ hi (by rw [congrArg Fin.val h]; exact k.isLt)
          simp [Pi.single_eq_of_ne hne]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro y ⟨k, rfl⟩
      by_cases hev : k.val % 2 = 0
      · refine ⟨Pi.single ⟨k.val + 1, by omega⟩ 1, ?_⟩
        funext i
        simp only [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          canonicalSymplecticBlock_apply]
        rw [Finset.sum_eq_single ⟨k.val + 1, by omega⟩]
        · simp only [Pi.single_eq_same, mul_one, Pi.single_apply]
          by_cases hik : i = ⟨k.val, by omega⟩
          · subst hik
            simp [k.isLt, hev]
          · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
            have hcond : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ k.val + 1 = i.val + 1) ∨
                (k.val + 1 < 2 * r ∧ (k.val + 1) % 2 = 0 ∧ i.val = k.val + 1 + 1)) := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
              ite_eq_right_iff.mpr fun h ↦ absurd h hik]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · refine ⟨Pi.single ⟨k.val - 1, by omega⟩ 1, ?_⟩
        funext i
        simp only [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          canonicalSymplecticBlock_apply]
        rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
        · simp only [Pi.single_eq_same, mul_one, Pi.single_apply]
          by_cases hik : i = ⟨k.val, by omega⟩
          · subst hik
            have hcond : k.val - 1 < 2 * r ∧ (k.val - 1) % 2 = 0 ∧ k.val = (k.val - 1) + 1 := by
              omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hcond) h,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
            have hcond : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ k.val - 1 = i.val + 1) ∨
                (k.val - 1 < 2 * r ∧ (k.val - 1) % 2 = 0 ∧ i.val = k.val - 1 + 1)) := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
              ite_eq_right_iff.mpr fun h ↦ absurd h hik]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
  have hli : LinearIndependent (ZMod 2)
      (fun k : Fin (2 * r) ↦ (Pi.single ⟨k.val, by omega⟩ 1 : Fin n → ZMod 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hk := congrFun hc ⟨k.val, by omega⟩
    rw [Finset.sum_apply, Finset.sum_eq_single k] at hk
    · simpa using hk
    · intro j _ hj
      have hne : (⟨k.val, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := fun h ↦
        hj (Fin.ext (congrArg Fin.val h).symm)
      simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  change Module.finrank (ZMod 2) (LinearMap.range L) = 2 * r
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Symplectic Gaussian Elimination / Alternating Congruence Theorem over `𝔽₂`** (`main.tex` §5):
every alternating binary matrix `B ∈ 𝔽₂^{n × n}` is congruent via `S ∈ GL(n, 2)` (expressible as
a product of elementary transvections) to `canonicalSymplecticBlock n r` with `2 * r = B.rank`. -/
theorem exists_congruence_canonicalSymplecticBlock {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) (hB : IsAltMatrix B) :
    ∃ (r : ℕ) (_ : 2 * r ≤ n) (S : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)),
      S.valᵀ * B * S.val = canonicalSymplecticBlock n r ∧ B.rank = 2 * r := by
  -- Convert `B` into an alternating bilinear form `Φ` on `Fin n → ZMod 2`.
  let Φ : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) := Matrix.toBilin' B
  have hΦ_apply : ∀ x y : Fin n → ZMod 2, Φ x y = x ⬝ᵥ (B *ᵥ y) := fun x y ↦
    Matrix.toBilin'_apply' B x y
  have hΦ_alt : Φ.IsAlt := by
    intro x
    rw [hΦ_apply]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hsym : ∀ i j : Fin n, x i * (B i j * x j) = x j * (B j i * x i) := by
      intro i j
      have hBij : B i j = B j i := by
        have := congrFun (congrFun hB.symm j) i
        simpa [Matrix.transpose_apply] using this
      rw [hBij]; ring
    have hdiag : ∀ i : Fin n, x i * (B i i * x i) = 0 := by
      intro i; rw [hB.diag i, zero_mul, mul_zero]
    -- Cancel off-diagonal symmetric pairs over `ZMod 2`.
    have hsplit : ∀ i j : Fin n,
        x i * (B i j * x j) =
          (if i < j then x i * (B i j * x j) else 0) +
          (if j < i then x i * (B i j * x j) else 0) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt.mpr (le_of_lt hij)]
      · simp [hdiag i]
      · simp [hji, not_lt.mpr (le_of_lt hji)]
    trans (∑ i : Fin n, ∑ j : Fin n,
      ((if i < j then x i * (B i j * x j) else 0) +
       (if j < i then x i * (B i j * x j) else 0)))
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    simp only [Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then x i * (B i j * x j) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * (B i j * x j) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · exact hsym j i
      · rfl
    rw [hswap, zmod2_add_self]
  -- Split `Fin n → ZMod 2 = K ⊕ W` where `K = ker Φ`.
  let K : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker Φ
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  let ΦW : LinearMap.BilinForm (ZMod 2) W := Φ.restrict W
  have hΦW_alt : ΦW.IsAlt := fun w ↦ hΦ_alt w.1
  have hΦW_nd : ΦW.Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hΦW_alt.isRefl).mpr fun w hw ↦ ?_
    have hwK : (w : Fin n → ZMod 2) ∈ K := by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro v
      have hv : v ∈ K ⊔ W := by rw [hKW.sup_eq_top]; trivial
      obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add, LinearMap.zero_apply]
      have hwk : Φ w.1 k = 0 := by
        rw [← hΦ_alt.neg_eq, zmod2_neg_eq]
        have := LinearMap.mem_ker.mp hk
        exact congrFun (congrArg DFunLike.coe this) w.1
      have hwu : Φ w.1 u = 0 := hw ⟨u, hu⟩
      rw [hwk, hwu, add_zero]
    have hwbot : (w : Fin n → ZMod 2) ∈ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
      rw [← hKW.inf_eq_bot]
      exact ⟨hwK, w.2⟩
    exact Subtype.ext (by simpa using hwbot)
  -- Apply `TauCeti`'s symplectic basis theorem to `(W, ΦW)`!
  obtain ⟨r, bW, hbW⟩ := hΦW_alt.exists_basis_toMatrix_eq_J hΦW_nd
  have hbW_apply : ∀ a b : Fin r ⊕ Fin r, Φ (bW a).1 (bW b).1 = Matrix.J (Fin r) (ZMod 2) a b := by
    intro a b
    have := congrFun (congrFun hbW a) b
    simpa [LinearMap.BilinForm.toMatrix_apply, ΦW] using this
  let bK := Module.finBasis (ZMod 2) K
  let k := Module.finrank (ZMod 2) K
  have hdim_sum : 2 * r + k = n := by
    have hWdim : Module.finrank (ZMod 2) W = 2 * r := by
      rw [Module.finrank_eq_card_basis bW, Fintype.card_sum, Fintype.card_fin]
      omega
    have htot := Submodule.finrank_add_eq_of_isCompl hKW
    rw [Module.finrank_pi, Fintype.card_fin, hWdim] at htot
    omega
  have hr : 2 * r ≤ n := by omega
  -- Assemble the full basis `b : Fin n → (Fin n → ZMod 2)` with hyperbolic pairs at `(2m, 2m+1)`.
  let bVec : Fin n → (Fin n → ZMod 2) := fun i ↦
    if hi : i.val < 2 * r then
      if i.val % 2 = 0 then (bW (Sum.inl ⟨i.val / 2, by omega⟩)).1
      else (bW (Sum.inr ⟨i.val / 2, by omega⟩)).1
    else (bK ⟨i.val - 2 * r, by omega⟩).1
  let eIdx : Fin n ≃ (Fin r ⊕ Fin r) ⊕ Fin k :=
    { toFun i :=
        if hi : i.val < 2 * r then
          if i.val % 2 = 0 then Sum.inl (Sum.inl ⟨i.val / 2, by omega⟩)
          else Sum.inl (Sum.inr ⟨i.val / 2, by omega⟩)
        else Sum.inr ⟨i.val - 2 * r, by omega⟩
      invFun
        | Sum.inl (Sum.inl m) => ⟨2 * m.val, by omega⟩
        | Sum.inl (Sum.inr m) => ⟨2 * m.val + 1, by omega⟩
        | Sum.inr t => ⟨2 * r + t.val, by omega⟩
      left_inv i := by
        dsimp only
        split_ifs with hi hev
        · apply Fin.ext; dsimp; omega
        · apply Fin.ext; dsimp; omega
        · apply Fin.ext; dsimp; omega
      right_inv x := by
        rcases x with (m | m) | t
        · have h1 : 2 * m.val < 2 * r := by omega
          have h2 : (2 * m.val) % 2 = 0 := by omega
          dsimp only
          simp only [h1, h2, dite_true, ite_true]
          congr 2; apply Fin.ext; dsimp; omega
        · have h1 : 2 * m.val + 1 < 2 * r := by omega
          have h2 : ¬ (2 * m.val + 1) % 2 = 0 := by omega
          dsimp only
          simp only [h1, h2, dite_true, ite_false]
          congr 2; apply Fin.ext; dsimp; omega
        · have h1 : ¬ 2 * r + t.val < 2 * r := by omega
          dsimp only
          simp only [h1, dite_false]
          congr 1; apply Fin.ext; dsimp; omega }
  let prodEquiv : (W × K) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    Submodule.prodEquivOfIsCompl W K hKW.symm
  let bFull : Basis (Fin n) (ZMod 2) (Fin n → ZMod 2) :=
    ((bW.prod bK).map prodEquiv).reindex eIdx.symm
  have hbFull : ∀ i : Fin n, bFull i = bVec i := by
    intro i
    by_cases hi : i.val < 2 * r
    · by_cases hev : i.val % 2 = 0
      · simp [bFull, eIdx, bVec, prodEquiv, hi, hev]
      · simp [bFull, eIdx, bVec, prodEquiv, hi, hev]
    · simp [bFull, eIdx, bVec, prodEquiv, hi]
  -- Build the change-of-basis matrix `S` with columns `bFull`.
  let Smat : Matrix (Fin n) (Fin n) (ZMod 2) := (Pi.basisFun (ZMod 2) (Fin n)).toMatrix bFull
  have hS_col : ∀ i j : Fin n, Smat i j = bVec j i := by
    intro i j
    simp [Smat, Basis.toMatrix_apply, Pi.basisFun_repr, hbFull]
  have hS_inv : bFull.toMatrix (Pi.basisFun (ZMod 2) (Fin n)) * Smat = 1 :=
    Basis.toMatrix_mul_toMatrix_flip bFull (Pi.basisFun (ZMod 2) (Fin n))
  have hS_unit : IsUnit Smat.det := Matrix.isUnit_det_of_left_inverse hS_inv
  let S : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Smat hS_unit.ne_zero
  have hS_val : S.val = Smat := rfl
  have hcongr : S.valᵀ * B * S.val = canonicalSymplecticBlock n r := by
    ext i j
    have hmul : (S.valᵀ * B * S.val) i j = Φ (bVec i) (bVec j) := by
      rw [hΦ_apply, hS_val]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, hS_col,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hmul, canonicalSymplecticBlock_apply]
    have hJ_eval : ∀ (a b : Fin r ⊕ Fin r),
        Matrix.J (Fin r) (ZMod 2) a b =
          match a, b with
          | Sum.inl p, Sum.inr q => if p = q then 1 else 0
          | Sum.inr p, Sum.inl q => if p = q then 1 else 0
          | _, _ => 0 := by
      intro a b
      rcases a with p | p <;> rcases b with q | q <;>
        simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
    by_cases hi : i.val < 2 * r
    · by_cases hiev : i.val % 2 = 0
      · have hbi : bVec i = (bW (Sum.inl ⟨i.val / 2, by omega⟩)).1 := by
          simp [bVec, hi, hiev]
        rw [hbi]
        by_cases hj : j.val < 2 * r
        · by_cases hjev : j.val % 2 = 0
          · have hbj : bVec j = (bW (Sum.inl ⟨j.val / 2, by omega⟩)).1 := by
              simp [bVec, hj, hjev]
            rw [hbj, hbW_apply, hJ_eval]
            have hcond : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
                (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
          · have hbj : bVec j = (bW (Sum.inr ⟨j.val / 2, by omega⟩)).1 := by
              simp [bVec, hj, hjev]
            rw [hbj, hbW_apply, hJ_eval]
            by_cases hpair : j.val = i.val + 1
            · have heq : (⟨i.val / 2, by omega⟩ : Fin r) = ⟨j.val / 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              simp [heq, hi, hiev, hpair]
            · have hne : (⟨i.val / 2, by omega⟩ : Fin r) ≠ ⟨j.val / 2, by omega⟩ := fun h ↦
                hpair (by have := congrArg Fin.val h; dsimp at this; omega)
              have hcond : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
                  (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by omega
              dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
                ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        · have hbj : bVec j = (bK ⟨j.val - 2 * r, by omega⟩).1 := by simp [bVec, hj]
          rw [hbj]
          have h0 : Φ (bW (Sum.inl ⟨i.val / 2, by omega⟩)).1
              (bK ⟨j.val - 2 * r, by omega⟩).1 = 0 := by
            rw [← hΦ_alt.neg_eq, zmod2_neg_eq]
            exact congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp (bK _).2)) _
          have hcond : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
              (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by omega
          rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      · have hbi : bVec i = (bW (Sum.inr ⟨i.val / 2, by omega⟩)).1 := by
          simp [bVec, hi, hiev]
        rw [hbi]
        by_cases hj : j.val < 2 * r
        · by_cases hjev : j.val % 2 = 0
          · have hbj : bVec j = (bW (Sum.inl ⟨j.val / 2, by omega⟩)).1 := by
              simp [bVec, hj, hjev]
            rw [hbj, hbW_apply, hJ_eval]
            by_cases hpair : i.val = j.val + 1
            · have heq : (⟨i.val / 2, by omega⟩ : Fin r) = ⟨j.val / 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              dsimp only
              rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h,
                ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨hj, hjev, hpair⟩) h]
            · have hne : (⟨i.val / 2, by omega⟩ : Fin r) ≠ ⟨j.val / 2, by omega⟩ := fun h ↦
                hpair (by have := congrArg Fin.val h; dsimp at this; omega)
              have hcond : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
                  (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by omega
              dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
                ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
          · have hbj : bVec j = (bW (Sum.inr ⟨j.val / 2, by omega⟩)).1 := by
              simp [bVec, hj, hjev]
            rw [hbj, hbW_apply, hJ_eval]
            have hcond : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
                (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        · have hbj : bVec j = (bK ⟨j.val - 2 * r, by omega⟩).1 := by simp [bVec, hj]
          rw [hbj]
          have h0 : Φ (bW (Sum.inr ⟨i.val / 2, by omega⟩)).1
              (bK ⟨j.val - 2 * r, by omega⟩).1 = 0 := by
            rw [← hΦ_alt.neg_eq, zmod2_neg_eq]
            exact congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp (bK _).2)) _
          have hcond : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
              (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by omega
          rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    · have hbi : bVec i = (bK ⟨i.val - 2 * r, by omega⟩).1 := by simp [bVec, hi]
      rw [hbi]
      have h0 : Φ (bK ⟨i.val - 2 * r, by omega⟩).1 (bVec j) = 0 :=
        congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp (bK _).2)) _
      have hcond : ¬ ((i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
          (j.val < 2 * r ∧ j.val % 2 = 0 ∧ i.val = j.val + 1)) := by omega
      rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  -- Rank invariance under congruence by invertible `S`.
  have hrank : B.rank = 2 * r := by
    have hST_ne : S.valᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hS_unit.ne_zero
    have h1 : (S.valᵀ * B * S.val).rank = B.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det S.val (S.valᵀ * B) hS_unit,
        Matrix.rank_mul_eq_right_of_det_ne_zero S.valᵀ B hST_ne]
    rw [← h1, hcongr, rank_canonicalSymplecticBlock hr]
  exact ⟨r, hr, S, hcongr, hrank⟩

private lemma rank_wedge2_le_two {n : ℕ} (u v : Fin n → ZMod 2) :
    (wedge2 u v).rank ≤ 2 := by
  have hle : LinearMap.range (Matrix.toLin' (wedge2 u v)) ≤ Submodule.span (ZMod 2) {u, v} := by
    rintro y ⟨x, rfl⟩
    have hdecomp : Matrix.toLin' (wedge2 u v) x = (v ⬝ᵥ x) • u + (u ⬝ᵥ x) • v := by
      funext i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, wedge2_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hdim : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ({u, v} : Set (Fin n → ZMod 2))) ≤ 2 := by
    have := finrank_span_le_card (R := ZMod 2) ({u, v} : Set (Fin n → ZMod 2))
    have hcard : ({u, v} : Set (Fin n → ZMod 2)).toFinset.card ≤ 2 := by
      simpa using (Finset.card_le_two (a := u) (b := v))
    omega
  exact (Submodule.finrank_mono hle).trans hdim

private lemma rank_add_le_self {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (A + B).toLin' ≤
      LinearMap.range A.toLin' ⊔ LinearMap.range B.toLin' := by
    rintro y ⟨x, rfl⟩
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.toLin') (LinearMap.range B.toLin')
  have hmono := Submodule.finrank_mono hsub
  change Module.finrank (ZMod 2) (LinearMap.range (A + B).toLin') ≤
    Module.finrank (ZMod 2) (LinearMap.range A.toLin') +
      Module.finrank (ZMod 2) (LinearMap.range B.toLin')
  omega

/-- **Exact Optimality of SGE Quadratic-Form Reduction** (`main.tex` §5):
an alternating matrix `B` decomposes as a sum of `r = B.rank / 2` rank-1 wedges `a_m ∧ b_m`,
and no decomposition into fewer than `r` wedges exists. -/
theorem altMatrix_min_wedge_decomp {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) (hB : IsAltMatrix B) :
    ∃ (r : ℕ) (a b : Fin r → Fin n → ZMod 2),
      2 * r = B.rank ∧
      B = ∑ m : Fin r, wedge2 (a m) (b m) ∧
      ∀ (k : ℕ) (u v : Fin k → Fin n → ZMod 2),
        B = ∑ q : Fin k, wedge2 (u q) (v q) → r ≤ k := by
  obtain ⟨r, hr, S, hcongr, hrank⟩ := exists_congruence_canonicalSymplecticBlock B hB
  let Sinv := (S⁻¹).val
  let a : Fin r → Fin n → ZMod 2 := fun m ↦ Sinvᵀ *ᵥ Pi.single ⟨2 * m.val, by omega⟩ 1
  let b : Fin r → Fin n → ZMod 2 := fun m ↦ Sinvᵀ *ᵥ Pi.single ⟨2 * m.val + 1, by omega⟩ 1
  have hB_eq : B = ∑ m : Fin r, wedge2 (a m) (b m) := by
    have hR : S.val * Sinv = 1 := Units.mul_inv S
    have hL : Sinvᵀ * S.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
    have hpull : B = Sinvᵀ * canonicalSymplecticBlock n r * Sinv := by
      rw [← hcongr]
      calc
        B = 1 * B * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Sinvᵀ * S.valᵀ) * B * (S.val * Sinv) := by rw [hL, hR]
        _ = Sinvᵀ * (S.valᵀ * B * S.val) * Sinv := by simp only [Matrix.mul_assoc]
    rw [hpull, canonicalSymplecticBlock_eq_sum_wedge2 hr, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ congruence_wedge2 Sinv _ _
  refine ⟨r, a, b, hrank.symm, hB_eq, ?_⟩
  intro k u v hBk
  have hrank_le : B.rank ≤ 2 * k := by
    rw [hBk]
    have hsum_le : ∀ (s : Finset (Fin k)),
        (∑ q ∈ s, wedge2 (u q) (v q)).rank ≤ 2 * s.card := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert q s hq ih =>
        rw [Finset.sum_insert hq, Finset.card_insert_of_notMem hq]
        have hadd := rank_add_le_self (wedge2 (u q) (v q)) (∑ p ∈ s, wedge2 (u p) (v p))
        have h2 := rank_wedge2_le_two (u q) (v q)
        omega
    simpa using hsum_le Finset.univ
  omega

/-- **SGE Reduction on Shared-Factor Terms** (`main.tex` §5):
any `k` rank-1 terms `(u_q, v_q, z)` sharing factor `z` reduce to `r ≤ k` rank-1 terms
`(a_m, b_m, z)` with the exact same alternating 3-tensor contribution (where `2 r = rank B`). -/
theorem sge_reduction_shared_factor {n k : ℕ} (u v : Fin k → Fin n → ZMod 2)
    (z : Fin n → ZMod 2) :
    ∃ (r : ℕ) (a b : Fin r → Fin n → ZMod 2),
      r ≤ k ∧
      (∑ m : Fin r, tripleWedge (a m) (b m) z) = ∑ q : Fin k, tripleWedge (u q) (v q) z := by
  let B := ∑ q : Fin k, wedge2 (u q) (v q)
  obtain ⟨r, a, b, _, hB, hmin⟩ := altMatrix_min_wedge_decomp B (sum_wedge2_isAltMatrix _ u v)
  refine ⟨r, a, b, hmin k u v rfl, ?_⟩
  rw [sum_tripleWedge_shared_factor, sum_tripleWedge_shared_factor, ← hB]

/-! ### Worked Symplectic Gaussian Elimination Example (`main.tex` App. B) -/

/-- Alternating matrix of the quadratic form `x₁ x₂ + x₁ x₃ + x₂ x₃` from Appendix B
(`main.tex:912`). -/
def sgeExampleMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- First simultaneous row/column addition `3 ← 3 + 2` in Appendix B (`main.tex:917–918`). -/
theorem sgeExample_step1 :
    let T₁ := Matrix.transvection (2 : Fin 3) 1 (1 : ZMod 2)
    T₁ * sgeExampleMatrix * T₁ᵀ =
      Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
  decide

/-- Second simultaneous row/column addition `3 ← 3 + 1` in Appendix B (`main.tex:919–920`),
yielding `canonicalSymplecticBlock 3 1`. -/
theorem sgeExample_step2 :
    let T₁ := Matrix.transvection (2 : Fin 3) 1 (1 : ZMod 2)
    let T₂ := Matrix.transvection (2 : Fin 3) 0 (1 : ZMod 2)
    (T₂ * T₁) * sgeExampleMatrix * (T₂ * T₁)ᵀ = canonicalSymplecticBlock 3 1 := by
  decide

/-- Resulting single-block factorization `(x₁ + x₃)(x₂ + x₃)` reducing the quadratic form
`x₁ x₂ + x₁ x₃ + x₂ x₃` from 2 `CCZ` gates to 1 (`main.tex:922`). -/
theorem sgeExample_factorization :
    sgeExampleMatrix = wedge2 ![1, 0, 1] ![0, 1, 1] := by
  ext i j
  rw [wedge2_apply]
  fin_cases i <;> fin_cases j <;> decide

end Papers.arxiv_2602_15285
