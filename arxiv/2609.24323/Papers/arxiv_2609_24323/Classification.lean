module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Derivation Algebras of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24323, https://arxiv.org/abs/2609.24323. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24323.Defs

import Mathlib.Tactic.LinearCombination

/-!
# Classification of Three-Dimensional Non-Lie Left Leibniz Algebras

This module establishes the parameter isomorphism equivalences recorded in the sixteen-type
table of three-dimensional non-Lie left Leibniz algebras over an arbitrary field `F`, defines
the sixteen-way canonical classification predicate `IsCanonical3DType`, and proves that every
three-dimensional non-Lie left Leibniz algebra over `F` is isomorphic to one of the sixteen
canonical types.

## Main declarations

- `Leibniz3D.equivL3Inv`, `Leibniz3D.equivL5Sq`, `Leibniz3D.equivL8Change`,
  `Leibniz3D.equivL14Inv`, `Leibniz3D.equivL16Scale`: parameter equivalences among the canonical
  tables `L₃(α)`, `L₅(β)`, `L₈(λ)`, `L₁₄(ρ)`, and `L₁₆(β, γ)`.
- `Leibniz3D.IsCanonical3DType`, `Leibniz3D.isCanonical3DType_of_leibnizEquiv`: sixteen-way
  disjunction of canonical isomorphism types and invariance under `LeibnizEquiv`.
- `Leibniz3D.exists_leibnizEquiv_canonical`: exhaustive classification of three-dimensional
  non-Lie left Leibniz algebras over an arbitrary field `F`.

## Source correspondence

- `derivation_algebras_3d_leibniz.tex`, `\label{tab:status}`:
  `Leibniz3D.equivL3Inv`, `Leibniz3D.equivL5Sq`, `Leibniz3D.equivL8Change`,
  `Leibniz3D.equivL14Inv`, `Leibniz3D.equivL16Scale`, `Leibniz3D.IsCanonical3DType`,
  `Leibniz3D.exists_leibnizEquiv_canonical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24323.Leibniz3D

open LeftLeibnizAlgebra
open StdLeibniz3

/-! ### Helper lemmas for basis changes on `StdLeibniz3` -/

section StdHelpers

/-- Linear independence of three vectors in `StdLeibniz3 T` from a coordinate matrix `M` with
nonzero determinant. -/
theorem linearIndependent_of_mat3 {F : Type*} [Field F] {T : LeibnizTable3 F}
    (v : Fin 3 → StdLeibniz3 T) (M : Matrix (Fin 3) (Fin 3) F)
    (hv : ∀ j k : Fin 3, (v j).coords k = M k j) (hdet : M.det ≠ 0) :
    LinearIndependent F v := by
  refine StdLeibniz3.linearIndependent_of_det_ne_zero v ?_
  have hmat : (Matrix.of fun i j : Fin 3 ↦ (v j).coords i) = M := by
    ext i j
    exact hv j i
  rwa [hmat]

/-- Criterion for three vectors in `StdLeibniz3 T` with coordinate matrix `M` to satisfy the
structure constants of `T'`. -/
theorem table_match_of_mat3 {F : Type*} [CommRing F] {T T' : LeibnizTable3 F}
    (v : Fin 3 → StdLeibniz3 T) (M : Matrix (Fin 3) (Fin 3) F)
    (hv : ∀ j k : Fin 3, (v j).coords k = M k j)
    (hc : ∀ i j k : Fin 3,
      (∑ p : Fin 3, ∑ q : Fin 3, M p i * M q j * T.table p q k) =
      ∑ m : Fin 3, T'.table i j m * M k m) :
    ∀ i j : Fin 3, ⁅v i, v j⁆ = ∑ m : Fin 3, T'.table i j m • v m := by
  intro i j
  ext k
  rw [lie_coords, sum_coords]
  simpa only [hv, smul_coords, Pi.smul_apply, smul_eq_mul] using hc i j k

/-- Equivalence of `StdLeibniz3` algebras induced by entrywise equal structure-constant tables. -/
noncomputable def equivOfTableEq {F : Type*} [CommRing F] {T₁ T₂ : LeibnizTable3 F}
    (h : ∀ i j k : Fin 3, T₁.table i j k = T₂.table i j k) :
    LeibnizEquiv F (StdLeibniz3 T₁) (StdLeibniz3 T₂) :=
  equivOfBasis (stdBasis T₁) T₂ fun i j ↦ by
    rw [lie_stdBasis]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h i j k]

/-- Construct a `LeibnizEquiv` between two `nilpTable` algebras from a `3 × 3` column matrix
`mat3 a00 a01 0 a10 a11 0 a20 a21 a22`. -/
noncomputable def equivNilpOfCols {F : Type*} [Field F]
    (c00 c01 c10 c11 d00 d01 d10 d11 : F)
    (a00 a10 a20 a01 a11 a21 a22 : F)
    (hdet : (a00 * a11 - a01 * a10) * a22 ≠ 0)
    (h00 : a00 * a00 * c00 + a00 * a10 * c01 + a10 * a00 * c10 + a10 * a10 * c11 = d00 * a22)
    (h01 : a00 * a01 * c00 + a00 * a11 * c01 + a10 * a01 * c10 + a10 * a11 * c11 = d01 * a22)
    (h10 : a01 * a00 * c00 + a01 * a10 * c01 + a11 * a00 * c10 + a11 * a10 * c11 = d10 * a22)
    (h11 : a01 * a01 * c00 + a01 * a11 * c01 + a11 * a01 * c10 + a11 * a11 * c11 = d11 * a22) :
    LeibnizEquiv F (StdLeibniz3 (nilpTable c00 c01 c10 c11))
      (StdLeibniz3 (nilpTable d00 d01 d10 d11)) :=
  let v : Fin 3 → StdLeibniz3 (nilpTable c00 c01 c10 c11) :=
    ![a00 • stdBasis _ 0 + a10 • stdBasis _ 1 + a20 • stdBasis _ 2,
      a01 • stdBasis _ 0 + a11 • stdBasis _ 1 + a21 • stdBasis _ 2,
      a22 • stdBasis _ 2]
  let M : Matrix (Fin 3) (Fin 3) F := mat3 a00 a01 0 a10 a11 0 a20 a21 a22
  have hv : ∀ j k : Fin 3, (v j).coords k = M k j := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [v, M]
  equivOfLinearIndependent (finrank_eq_three _) v
    (linearIndependent_of_mat3 v M hv <| by
      rw [mat3_det]
      intro h0
      apply hdet
      linear_combination h0)
    (nilpTable d00 d01 d10 d11)
    (table_match_of_mat3 v M hv fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [M, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
          mat3_20, mat3_21, mat3_22, nilpTable_table, Fin.sum_univ_three, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false,
          Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add] <;>
        first | linear_combination h00 | linear_combination h01 |
          linear_combination h10 | linear_combination h11)

/-- Construct a `LeibnizEquiv` between two `twoDimKernelTable` algebras from a `3 × 3` column
matrix `mat3 a00 0 0 a10 a11 a12 a20 a21 a22`. -/
noncomputable def equivTwoDimOfCols {F : Type*} [Field F]
    (q1 q2 m11 m12 m21 m22 q1' q2' m11' m12' m21' m22' : F)
    (a00 a10 a20 a11 a21 a12 a22 : F)
    (hdet : a00 * (a11 * a22 - a12 * a21) ≠ 0)
    (h001 : a00 * (a00 * q1 + a10 * m11 + a20 * m21) = q1' * a11 + q2' * a12)
    (h002 : a00 * (a00 * q2 + a10 * m12 + a20 * m22) = q1' * a21 + q2' * a22)
    (h011 : a00 * (a11 * m11 + a21 * m21) = m11' * a11 + m12' * a12)
    (h012 : a00 * (a11 * m12 + a21 * m22) = m11' * a21 + m12' * a22)
    (h021 : a00 * (a12 * m11 + a22 * m21) = m21' * a11 + m22' * a12)
    (h022 : a00 * (a12 * m12 + a22 * m22) = m21' * a21 + m22' * a22) :
    LeibnizEquiv F (StdLeibniz3 (twoDimKernelTable q1 q2 m11 m12 m21 m22))
      (StdLeibniz3 (twoDimKernelTable q1' q2' m11' m12' m21' m22')) :=
  let v : Fin 3 → StdLeibniz3 (twoDimKernelTable q1 q2 m11 m12 m21 m22) :=
    ![a00 • stdBasis _ 0 + a10 • stdBasis _ 1 + a20 • stdBasis _ 2,
      a11 • stdBasis _ 1 + a21 • stdBasis _ 2,
      a12 • stdBasis _ 1 + a22 • stdBasis _ 2]
  let M : Matrix (Fin 3) (Fin 3) F := mat3 a00 0 0 a10 a11 a12 a20 a21 a22
  have hv : ∀ j k : Fin 3, (v j).coords k = M k j := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [v, M]
  equivOfLinearIndependent (finrank_eq_three _) v
    (linearIndependent_of_mat3 v M hv <| by
      rw [mat3_det]
      simpa [M, mul_sub, mul_assoc] using hdet)
    (twoDimKernelTable q1' q2' m11' m12' m21' m22')
    (table_match_of_mat3 v M hv fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [M, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
          mat3_20, mat3_21, mat3_22, twoDimKernelTable_table, Fin.sum_univ_three, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero, add_zero, zero_add] <;>
        first | linear_combination h001 | linear_combination h002 |
          linear_combination h011 | linear_combination h012 |
          linear_combination h021 | linear_combination h022)

/-- Construct a `LeibnizEquiv` between two `oneDimKernelTable` algebras from a `3 × 3` column
matrix `mat3 a00 0 0 a10 a11 0 a20 a21 a22`. -/
noncomputable def equivOneDimOfCols {F : Type*} [Field F]
    (u c00 c01 c10 c11 r u' c00' c01' c10' c11' r' : F)
    (hm : u * (c01 + c10) = r * c10) (hs : (2 * u - r) * c11 = 0)
    (hm' : u' * (c01' + c10') = r' * c10') (hs' : (2 * u' - r') * c11' = 0)
    (a00 a10 a20 a11 a21 a22 : F)
    (hdet : a00 * a11 * a22 ≠ 0)
    (hu : a00 * a11 * u = u' * a11)
    (h002 : a00 * a00 * c00 + a00 * a10 * c01 + a10 * a00 * c10 +
      a10 * a10 * c11 + a00 * a20 * r = c00' * a22)
    (h012 : a00 * a11 * c01 + a10 * a11 * c11 + a00 * a21 * r = u' * a21 + c01' * a22)
    (h102 : a11 * a00 * c10 + a11 * a10 * c11 = (-u') * a21 + c10' * a22)
    (h112 : a11 * a11 * c11 = c11' * a22)
    (h022 : a00 * a22 * r = r' * a22) :
    LeibnizEquiv F (StdLeibniz3 (oneDimKernelTable u c00 c01 c10 c11 r hm hs))
      (StdLeibniz3 (oneDimKernelTable u' c00' c01' c10' c11' r' hm' hs')) :=
  let v : Fin 3 → StdLeibniz3 (oneDimKernelTable u c00 c01 c10 c11 r hm hs) :=
    ![a00 • stdBasis _ 0 + a10 • stdBasis _ 1 + a20 • stdBasis _ 2,
      a11 • stdBasis _ 1 + a21 • stdBasis _ 2,
      a22 • stdBasis _ 2]
  let M : Matrix (Fin 3) (Fin 3) F := mat3 a00 0 0 a10 a11 0 a20 a21 a22
  have hv : ∀ j k : Fin 3, (v j).coords k = M k j := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [v, M]
  equivOfLinearIndependent (finrank_eq_three _) v
    (linearIndependent_of_mat3 v M hv <| by rw [mat3_det]; simpa [M] using hdet)
    (oneDimKernelTable u' c00' c01' c10' c11' r' hm' hs')
    (table_match_of_mat3 v M hv fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [M, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
          mat3_20, mat3_21, mat3_22, oneDimKernelTable_table, Fin.sum_univ_three, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero, add_zero, zero_add] <;>
        first | linear_combination hu | linear_combination -hu |
          linear_combination h002 | linear_combination h012 |
          linear_combination h102 | linear_combination h112 |
          linear_combination h022 | ring)

end StdHelpers

/-! ### Parameter isomorphism equivalences for canonical tables -/

section ParameterEquivs

variable {F : Type*} [Field F]

/-- Parameter inversion equivalence `L₃(α) ≃ L₃(α⁻¹)` for `α ≠ 0`. -/
noncomputable def equivL3Inv (α : F) (hα : α ≠ 0) :
    LeibnizEquiv F (StdLeibniz3 (tableL3 α)) (StdLeibniz3 (tableL3 α⁻¹)) :=
  (equivOfTableEq (fun i j k ↦ by rw [tableL3_def])).trans <|
    (equivNilpOfCols 1 α 1 0 1 α⁻¹ 1 0 α 0 0 (1 + α) (-1) 0 (α ^ 2)
      (by simp [hα]) (by ring) (by field_simp; ring) (by ring) (by ring)).trans <|
      equivOfTableEq (fun i j k ↦ by rw [tableL3_def])

/-- Parameter square-scaling equivalence `L₅(β) ≃ L₅(s^2 * β)` for `s ≠ 0`. -/
noncomputable def equivL5Sq (β s : F) (hs : s ≠ 0) :
    LeibnizEquiv F (StdLeibniz3 (tableL5 β)) (StdLeibniz3 (tableL5 (s ^ 2 * β))) :=
  (equivOfTableEq (fun i j k ↦ by rw [tableL5_def])).trans <|
    (equivNilpOfCols 1 0 0 β 1 0 0 (s ^ 2 * β) (1 : F) 0 0 0 s 0 1
      (by simpa using hs) (by ring) (by ring) (by ring) (by ring)).trans <|
      equivOfTableEq (fun i j k ↦ by rw [tableL5_def])

/-- Parameter equivalence `L₈(lam) ≃ L₈((lam + t^2) / s^2)` in characteristic two for `s ≠ 0`. -/
noncomputable def equivL8Change (h2 : ringChar F = 2) (lam t s : F) (hs : s ≠ 0) :
    LeibnizEquiv F (StdLeibniz3 (tableL8 h2 lam))
      (StdLeibniz3 (tableL8 h2 ((lam + t ^ 2) / s ^ 2))) :=
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  have hm1 : (-1 : F) = 1 := by
    calc (-1 : F) = -1 + 2 := by rw [ht, add_zero]
      _ = 1 := by ring
  (equivOfTableEq (tableL8_def h2 lam)).trans <|
    (equivOneDimOfCols 1 lam 0 0 1 0 1 ((lam + t ^ 2) / s ^ 2) 0 0 1 0
      (by simp) (by simp [ht]) (by simp) (by simp [ht])
      (1 : F) t 0 s (s * t) (s ^ 2)
      (by simp [hs]) (by ring) (by field_simp; ring)
      (by ring) (by rw [hm1]; ring) (by ring) (by ring)).trans <|
      equivOfTableEq (fun i j k ↦ (tableL8_def h2 ((lam + t ^ 2) / s ^ 2) i j k).symm)

/-- Parameter inversion equivalence `L₁₄(ρ) ≃ L₁₄(ρ⁻¹)` for `ρ ≠ 0`. -/
noncomputable def equivL14Inv (ρ : F) (hρ : ρ ≠ 0) :
    LeibnizEquiv F (StdLeibniz3 (tableL14 ρ)) (StdLeibniz3 (tableL14 ρ⁻¹)) :=
  ((equivOfTableEq (fun i j k ↦ by rw [tableL14_def])).trans <|
    (equivTwoDimOfCols 1 0 1 0 0 ρ⁻¹ 1 0 1 0 0 ρ ρ (-ρ) 1 0 1 1 0
      (by simpa using hρ) (by ring) (by field_simp; ring) (by ring)
      (by field_simp; ring) (by ring) (by ring)).trans <|
      equivOfTableEq (fun i j k ↦ by rw [tableL14_def])).symm

/-- Parameter scaling equivalence `L₁₆(β, γ) ≃ L₁₆(c^2 * β, c * γ)` for `c ≠ 0`. -/
noncomputable def equivL16Scale (β γ c : F) (hc : c ≠ 0) :
    LeibnizEquiv F (StdLeibniz3 (tableL16 β γ)) (StdLeibniz3 (tableL16 (c ^ 2 * β) (c * γ))) :=
  (equivOfTableEq (fun i j k ↦ by rw [tableL16_def])).trans <|
    (equivTwoDimOfCols 1 0 0 1 β γ 1 0 0 1 (c ^ 2 * β) (c * γ) c 0 0 (c ^ 2) 0 0 (c ^ 3)
      (by simp [hc]) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)).trans <|
      equivOfTableEq (fun i j k ↦ by rw [tableL16_def])

end ParameterEquivs

/-! ### Canonical 16-type predicate -/

section CanonicalPredicate

/-- Disjunction of the sixteen canonical isomorphism types `L₁` through `L₁₆(β, γ)` of
three-dimensional non-Lie left Leibniz algebras over a field `F`. -/
def IsCanonical3DType (F L : Type*) [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] :
    Prop :=
  Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL1 F))) ∨
  Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL2 F))) ∨
  (∃ α : F, α ≠ 0 ∧ α ≠ -1 ∧ Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL3 α)))) ∨
  Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL4 F))) ∨
  (∃ β : F, (∀ x : F, x ^ 2 + β ≠ 0) ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL5 β)))) ∨
  (∃ δ : F, (∀ x : F, x ^ 2 + x + δ ≠ 0) ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL6 δ)))) ∨
  Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL7 F))) ∨
  (∃ (h2 : ringChar F = 2) (lam : F),
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL8 h2 lam)))) ∨
  Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL9 F))) ∨
  (∃ r : F, r ≠ 0 ∧ Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL10 r)))) ∨
  (ringChar F ≠ 2 ∧ Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL11 F)))) ∨
  Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL12 F))) ∨
  Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL13 F))) ∨
  (∃ ρ : F, ρ ≠ 0 ∧ Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL14 ρ)))) ∨
  Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL15 F))) ∨
  (∃ β γ : F, Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β) ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL16 β γ))))

section CanonicalHelpers

variable {F L : Type*} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

private theorem in_L1 (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL1 F)))) :
    IsCanonical3DType F L := Or.inl h
private theorem in_L2 (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL2 F)))) :
    IsCanonical3DType F L := Or.inr (Or.inl h)
private theorem in_L3 (α : F) (h0 : α ≠ 0) (hm1 : α ≠ -1)
    (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL3 α)))) : IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inl ⟨α, h0, hm1, h⟩))
private theorem in_L4 (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL4 F)))) :
    IsCanonical3DType F L := Or.inr (Or.inr (Or.inr (Or.inl h)))
private theorem in_L5 (β : F) (hβ : ∀ x : F, x ^ 2 + β ≠ 0)
    (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL5 β)))) : IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β, hβ, h⟩))))
private theorem in_L6 (δ : F) (hδ : ∀ x : F, x ^ 2 + x + δ ≠ 0)
    (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL6 δ)))) : IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨δ, hδ, h⟩)))))
private theorem in_L7 (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL7 F)))) :
    IsCanonical3DType F L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
private theorem in_L8 (h2 : ringChar F = 2) (lam : F)
    (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL8 h2 lam)))) : IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, lam, h⟩)))))))
private theorem in_L9 (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL9 F)))) :
    IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
private theorem in_L10 (r : F) (hr : r ≠ 0)
    (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL10 r)))) : IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨r, hr, h⟩)))))))))
private theorem in_L11 (h2 : ringChar F ≠ 2)
    (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL11 F)))) : IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨h2, h⟩))))))))))
private theorem in_L12 (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL12 F)))) :
    IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl h)))))))))))
private theorem in_L13 (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL13 F)))) :
    IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
private theorem in_L14 (ρ : F) (hρ : ρ ≠ 0)
    (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL14 ρ)))) : IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ, hρ, h⟩)))))))))))))
private theorem in_L15 (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL15 F)))) :
    IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
private theorem in_L16 (β γ : F)
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β))
    (h : Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL16 β γ)))) : IsCanonical3DType F L :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨β, γ, hirr, h⟩))))))))))))))

end CanonicalHelpers

/-- Transport of `IsCanonical3DType` along a `LeibnizEquiv`. -/
theorem isCanonical3DType_of_leibnizEquiv {F L₁ L₂ : Type*} [Field F]
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra F L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra F L₂]
    (e : LeibnizEquiv F L₁ L₂) (h : IsCanonical3DType F L₂) :
    IsCanonical3DType F L₁ := by
  rcases h with h | h | ⟨α, h0, h1, h⟩ | h | ⟨β, hβ, h⟩ | ⟨δ, hδ, h⟩ |
    h | ⟨h2, lam, h⟩ | h | ⟨r, hr, h⟩ | ⟨h2, h⟩ | h | h |
    ⟨ρ, hρ, h⟩ | h | ⟨β, γ, hirr, h⟩
  · exact in_L1 (h.map (e.trans ·))
  · exact in_L2 (h.map (e.trans ·))
  · exact in_L3 α h0 h1 (h.map (e.trans ·))
  · exact in_L4 (h.map (e.trans ·))
  · exact in_L5 β hβ (h.map (e.trans ·))
  · exact in_L6 δ hδ (h.map (e.trans ·))
  · exact in_L7 (h.map (e.trans ·))
  · exact in_L8 h2 lam (h.map (e.trans ·))
  · exact in_L9 (h.map (e.trans ·))
  · exact in_L10 r hr (h.map (e.trans ·))
  · exact in_L11 h2 (h.map (e.trans ·))
  · exact in_L12 (h.map (e.trans ·))
  · exact in_L13 (h.map (e.trans ·))
  · exact in_L14 ρ hρ (h.map (e.trans ·))
  · exact in_L15 (h.map (e.trans ·))
  · exact in_L16 β γ hirr (h.map (e.trans ·))

private theorem leibnizKernel_ne_bot_of_equiv {F L₁ L₂ : Type*} [CommRing F]
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra F L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra F L₂]
    (e : LeibnizEquiv F L₁ L₂) (hne : leibnizKernel F L₁ ≠ ⊥) :
    leibnizKernel F L₂ ≠ ⊥ := by
  intro hbot
  have hmap := e.symm.map_leibnizKernel
  rw [hbot, Submodule.map_bot] at hmap
  exact hne hmap.symm

end CanonicalPredicate

/-! ### Classification of standard intermediate tables -/

section TableClassifiers

variable {F : Type*} [Field F]

private theorem canonical_of_nilpTable (p q : F) :
    IsCanonical3DType F (StdLeibniz3 (nilpTable 1 p 0 q)) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hp : p = 0
    · subst hp
      exact in_L1 ⟨equivOfTableEq fun i j k ↦ by rw [tableL1_def]⟩
    · refine in_L2 ⟨(equivNilpOfCols 1 p 0 0 1 1 0 0 (1 : F) 0 0 0 p⁻¹ 0 1
          (by simpa using inv_ne_zero hp)
          (by ring) (by field_simp; ring) (by ring) (by ring)).trans
        (equivOfTableEq fun i j k ↦ by rw [tableL2_def])⟩
  · by_cases hroot : ∃ t : F, t ^ 2 + p * t + q = 0
    · rcases hroot with ⟨t, ht⟩
      have ht0 : t ≠ 0 := fun h0 ↦ hq (by rw [h0] at ht; linear_combination ht)
      have htp : t + p ≠ 0 := fun h0 ↦
        hq (by rw [eq_neg_of_add_eq_zero_right h0] at ht; linear_combination ht)
      let α : F := 1 + p * t⁻¹
      have hα0 : α ≠ 0 := fun h0 ↦ htp <| by
        calc
          t + p = t * α := by simp [α]; field_simp
          _ = 0 := by rw [h0, mul_zero]
      have hq_eq : q = -(t ^ 2 + p * t) := by linear_combination ht
      by_cases hαm1 : α = -1
      · refine in_L4 ⟨(equivNilpOfCols 1 p 0 q 1 (-1) 1 0 (1 : F) 0 0 1 t⁻¹ 0 1
            (by simpa using inv_ne_zero ht0)
            (by ring) (by linear_combination hαm1) (by ring)
            (by rw [hq_eq]; field_simp; ring)).trans
          (equivOfTableEq fun i j k ↦ by rw [tableL4_def])⟩
      · refine in_L3 α hα0 hαm1 ⟨(equivNilpOfCols 1 p 0 q 1 α 1 0 (1 : F) 0 0 1 t⁻¹ 0 1
            (by simpa using inv_ne_zero ht0)
            (by ring) (by simp only [α]; field_simp; ring)
            (by ring) (by rw [hq_eq]; field_simp; ring)).trans
          (equivOfTableEq fun i j k ↦ by rw [tableL3_def])⟩
    · push Not at hroot
      by_cases hp : p = 0
      · subst hp
        exact in_L5 q (fun x ↦ by simpa using hroot x)
          ⟨equivOfTableEq fun i j k ↦ by rw [tableL5_def]⟩
      · refine in_L6 (q / p ^ 2) (fun x hx ↦ hroot (p * x) ?_)
          ⟨(equivNilpOfCols 1 p 0 q 1 1 0 (q / p ^ 2) (1 : F) 0 0 0 p⁻¹ 0 1
            (by simpa using inv_ne_zero hp)
            (by ring) (by field_simp; ring) (by ring) (by field_simp; ring)).trans
          (equivOfTableEq fun i j k ↦ by rw [tableL6_def])⟩
        calc
          (p * x) ^ 2 + p * (p * x) + q = p ^ 2 * (x ^ 2 + x + q / p ^ 2) := by
            field_simp
          _ = 0 := by rw [hx, mul_zero]

private theorem tableL16_zero_ne_to_L13 (γ : F) (hγ : γ ≠ 0) :
    Nonempty (LeibnizEquiv F (StdLeibniz3 (tableL16 0 γ)) (StdLeibniz3 (tableL13 F))) :=
  ⟨(equivOfTableEq fun i j k ↦ by rw [tableL16_def]).trans <|
    (equivTwoDimOfCols 1 0 0 1 0 γ 1 0 1 1 0 0 γ⁻¹ 0 0 (γ⁻¹ ^ 2) 0 (-(γ⁻¹ ^ 2)) (γ⁻¹ ^ 3)
      (by simp [hγ]) (by field_simp; ring) (by ring) (by ring) (by field_simp; ring)
      (by ring) (by field_simp; ring)).trans <|
      equivOfTableEq fun i j k ↦ by rw [tableL13_def]⟩

private theorem canonical_of_tableL16 (β γ : F) :
    IsCanonical3DType F (StdLeibniz3 (tableL16 β γ)) := by
  by_cases hroot : ∀ x : F, x ^ 2 - γ * x - β ≠ 0
  · exact in_L16 β γ ((irreducible_quad_iff_no_root γ β).mpr hroot) ⟨LeibnizEquiv.refl⟩
  · push Not at hroot
    rcases hroot with ⟨μ, hμ⟩
    let ν : F := γ - μ
    have hβ : β = -(μ * ν) := by simp [ν]; linear_combination -hμ
    have hγ : γ = μ + ν := by simp [ν]
    by_cases hμ0 : μ = 0
    · have hβ0 : β = 0 := by rw [hβ, hμ0, zero_mul, neg_zero]
      by_cases hν0 : ν = 0
      · have hγ0 : γ = 0 := by rw [hγ, hμ0, hν0, add_zero]
        subst hβ0 hγ0
        exact in_L12 ⟨equivOfTableEq fun i j k ↦ by rw [tableL16_def, tableL12_def]⟩
      · have hγne : γ ≠ 0 := by rw [hγ, hμ0, zero_add]; exact hν0
        rw [hβ0]
        exact in_L13 (tableL16_zero_ne_to_L13 γ hγne)
    · by_cases hν0 : ν = 0
      · have hβ0 : β = 0 := by rw [hβ, hν0, mul_zero, neg_zero]
        have hγne : γ ≠ 0 := by rw [hγ, hν0, add_zero]; exact hμ0
        rw [hβ0]
        exact in_L13 (tableL16_zero_ne_to_L13 γ hγne)
      · by_cases hμν : μ = ν
        · refine in_L15 ⟨(equivOfTableEq fun i j k ↦ by rw [tableL16_def]).trans <|
            (equivTwoDimOfCols 1 0 0 1 β γ 1 0 1 1 0 1
              μ⁻¹ 0 0 (μ⁻¹ ^ 2) 0 (-(μ⁻¹ ^ 2)) (μ⁻¹ ^ 3)
              (by simp [hμ0]) (by field_simp; ring) (by ring) (by ring) (by field_simp; ring)
              (by rw [hβ, ← hμν]; field_simp; ring)
              (by rw [hγ, ← hμν]; field_simp; ring)).trans <|
              equivOfTableEq fun i j k ↦ by rw [tableL15_def]⟩
        · let c1 : F := (μ * ν * (μ - ν))⁻¹
          let c2 : F := (μ ^ 2 * (μ - ν))⁻¹
          have hne : μ - ν ≠ 0 := sub_ne_zero.mpr hμν
          refine in_L14 (ν / μ) (div_ne_zero hν0 hμ0)
            ⟨(equivOfTableEq fun i j k ↦ by rw [tableL16_def]).trans <|
              (equivTwoDimOfCols 1 0 0 1 β γ 1 0 1 0 0 (ν / μ)
                μ⁻¹ (-(c1 * μ)) c1 (-(c2 * ν)) c2 (-μ) 1
                (by
                  intro h0
                  simp only [c2] at h0
                  field_simp at h0
                  exact hne (by linear_combination h0))
                (by simp only [c1, c2]; rw [hβ]; field_simp; ring)
                (by simp only [c1, c2]; rw [hγ]; field_simp; ring)
                (by simp only [c2]; rw [hβ]; field_simp; ring)
                (by simp only [c2]; rw [hγ]; field_simp; ring)
                (by rw [hβ]; field_simp; ring)
                (by rw [hγ]; field_simp; ring)).trans <|
                equivOfTableEq fun i j k ↦ by rw [tableL14_def]⟩

private theorem canonical_of_twoDimKernelTable (μ c ν : F) (hν : ν ≠ 0) :
    IsCanonical3DType F (StdLeibniz3 (twoDimKernelTable 1 0 μ 0 c ν)) := by
  by_cases hμ : μ = 0
  · subst hμ
    refine in_L13 ⟨(equivTwoDimOfCols 1 0 0 0 c ν 1 0 1 1 0 0
        ν⁻¹ c ν (ν⁻¹ ^ 2 + c) ν (-(ν⁻¹ ^ 2)) 0
        (by simp [hν])
        (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
        (by field_simp; ring) (by ring) (by ring)).trans <|
      equivOfTableEq fun i j k ↦ by rw [tableL13_def]⟩
  · by_cases hμν : μ = ν
    · subst hμν
      by_cases hc : c = 0
      · subst hc
        refine in_L14 1 one_ne_zero ⟨(equivTwoDimOfCols 1 0 μ 0 0 μ 1 0 1 0 0 1
            μ⁻¹ 0 0 (μ⁻¹ ^ 2) 0 0 1
            (by simp [hμ]) (by field_simp; ring) (by ring) (by field_simp; ring) (by ring)
            (by ring) (by field_simp; ring)).trans <|
          equivOfTableEq fun i j k ↦ by rw [tableL14_def]⟩
      · refine in_L15 ⟨(equivTwoDimOfCols 1 0 μ 0 c μ 1 0 1 1 0 1
            μ⁻¹ 0 1 (μ⁻¹ ^ 2 + c * μ⁻¹) 1 (c * μ⁻¹) 0
            (by simp [hμ, hc])
            (by field_simp; ring) (by field_simp; ring) (by field_simp) (by field_simp; ring)
            (by field_simp; ring) (by ring)).trans <|
          equivOfTableEq fun i j k ↦ by rw [tableL15_def]⟩
    · refine in_L14 (ν / μ) (div_ne_zero hν hμ)
        ⟨(equivTwoDimOfCols 1 0 μ 0 c ν 1 0 1 0 0 (ν / μ)
            μ⁻¹ 0 0 (μ⁻¹ ^ 2) 0 c (ν - μ)
            (by simp [hμ, sub_ne_zero.mpr (Ne.symm hμν)])
            (by field_simp; ring) (by ring) (by field_simp; ring) (by ring)
            (by field_simp; ring) (by field_simp; ring)).trans <|
          equivOfTableEq fun i j k ↦ by rw [tableL14_def]⟩

private theorem canonical_of_oneDimKernelTable_norm (c00 c11 r : F)
    (hsq : (2 * 1 - r) * c11 = 0)
    (hne : leibnizKernel F
      (StdLeibniz3 (oneDimKernelTable 1 c00 0 0 c11 r (by simp) hsq)) ≠ ⊥) :
    IsCanonical3DType F
      (StdLeibniz3 (oneDimKernelTable 1 c00 0 0 c11 r (by simp) hsq)) := by
  by_cases hr : r = 0
  · subst hr
    have h2c : 2 * c11 = 0 := by simpa using hsq
    by_cases hc11 : c11 = 0
    · subst hc11
      have hc00 : c00 ≠ 0 := fun h0 ↦ hne <| by
        subst h0
        rw [leibnizKernel_eq_bot_iff]
        intro x; ext k; fin_cases k <;> simp [Fin.sum_univ_three]; ring
      refine in_L7 ⟨(equivOneDimOfCols 1 c00 0 0 0 0 1 1 0 0 0 0
          (by simp) hsq (by simp) (by simp)
          (1 : F) 0 0 1 0 c00
          (by simpa using hc00) (by ring) (by ring) (by ring) (by ring) (by ring)
          (by ring)).trans <|
        equivOfTableEq fun i j k ↦ (tableL7_def F i j k).symm⟩
    · have ht2 : (2 : F) = 0 := (mul_eq_zero.mp h2c).resolve_right hc11
      have h2 : ringChar F = 2 := two_eq_zero_iff_ringChar_eq_two.mp ht2
      refine in_L8 h2 (c00 / c11) ⟨(equivOneDimOfCols 1 c00 0 0 c11 0 1 (c00 / c11) 0 0 1 0
          (by simp) hsq (by simp) (by simp [ht2])
          (1 : F) 0 0 1 0 c11
          (by simpa using hc11) (by ring) (by field_simp; ring) (by ring) (by ring)
          (by ring) (by ring)).trans <|
        equivOfTableEq fun i j k ↦ (tableL8_def h2 (c00 / c11) i j k).symm⟩
  · by_cases hc11 : c11 = 0
    · subst hc11
      refine in_L10 r hr ⟨(equivOneDimOfCols 1 c00 0 0 0 r 1 1 0 0 0 r
          (by simp) hsq (by simp) (by simp)
          (1 : F) 0 ((1 - c00) / r) 1 0 1
          (by simp) (by ring) (by field_simp; ring) (by ring) (by ring)
          (by ring) (by ring)).trans <|
        equivOfTableEq fun i j k ↦ (tableL10_def r i j k).symm⟩
    · have hr2 : r = 2 := by
        have hsub : 2 - r = 0 := by
          have := (mul_eq_zero.mp hsq).resolve_right hc11
          linear_combination this
        linear_combination -hsub
      subst hr2
      have h2ne : ringChar F ≠ 2 := ringChar_ne_two_iff.mpr hr
      refine in_L11 h2ne ⟨(equivOneDimOfCols 1 c00 0 0 c11 2 1 0 0 0 1 2
          (by simp) hsq (by simp) (by ring)
          (1 : F) 0 (-(c00 / 2)) 1 0 c11
          (by simpa using hc11) (by ring) (by field_simp; ring) (by ring) (by ring)
          (by ring) (by ring)).trans <|
        equivOfTableEq fun i j k ↦ (tableL11_def F i j k).symm⟩

private theorem canonical_of_oneDimKernelTable (c00 c01 c10 c11 r : F)
    (hmixed : 1 * (c01 + c10) = r * c10) (hsq : (2 * 1 - r) * c11 = 0)
    (hne : leibnizKernel F
      (StdLeibniz3 (oneDimKernelTable 1 c00 c01 c10 c11 r hmixed hsq)) ≠ ⊥) :
    IsCanonical3DType F
      (StdLeibniz3 (oneDimKernelTable 1 c00 c01 c10 c11 r hmixed hsq)) := by
  let T' := oneDimKernelTable 1 c00 0 0 c11 r (by simp) hsq
  have he : Nonempty (LeibnizEquiv F
      (StdLeibniz3 (oneDimKernelTable 1 c00 c01 c10 c11 r hmixed hsq)) (StdLeibniz3 T')) :=
    ⟨equivOneDimOfCols 1 c00 c01 c10 c11 r 1 c00 0 0 c11 r hmixed hsq (by simp) hsq
      (1 : F) 0 0 1 (-c10) 1
      (by simp) (by ring) (by ring) (by linear_combination hmixed) (by ring)
      (by ring) (by ring)⟩
  rcases he with ⟨e⟩
  exact isCanonical3DType_of_leibnizEquiv e
    (canonical_of_oneDimKernelTable_norm c00 c11 r hsq (leibnizKernel_ne_bot_of_equiv e hne))

end TableClassifiers

/-! ### Linear algebra and two-dimensional Lie algebra helpers -/

section LinearAndLieHelpers

private theorem linearIndependent_pair_of_not_mem_span {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L] {v₂ v₃ : L}
    (hv2_ne : v₂ ≠ 0) (hv3_not : v₃ ∉ Submodule.span F ({v₂} : Set L)) :
    LinearIndependent F ![v₂, v₃] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply hv3_not
    have hv : v₃ = (-(c 1)⁻¹ * c 0) • v₂ := by
      calc
        v₃ = (c 1)⁻¹ • (c 1 • v₃) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = (c 1)⁻¹ • (-(c 0 • v₂)) := by
          congr 1
          exact eq_neg_of_add_eq_zero_right hc
        _ = (-(c 1)⁻¹ * c 0) • v₂ := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hc0 : c 0 = 0 := by
    have hc' : c 0 • v₂ = 0 := by simpa [hc1] using hc
    exact (smul_eq_zero.mp hc').resolve_right hv2_ne
  intro i
  fin_cases i <;> assumption

private theorem linearIndependent_fin3_of_mem_subspace {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L] {W : Submodule F L}
    {v₁ v₂ v₃ : L} (hv1 : v₁ ∉ W) (hv2 : v₂ ∈ W) (hv3 : v₃ ∈ W)
    (hv2_ne : v₂ ≠ 0) (hv3_not : v₃ ∉ Submodule.span F ({v₂} : Set L)) :
    LinearIndependent F ![v₁, v₂, v₃] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have hv1_mem : v₁ ∈ W := by
      have h1 : v₁ = (-(c 0)⁻¹ * c 1) • v₂ + (-(c 0)⁻¹ * c 2) • v₃ := by
        calc
          v₁ = (c 0)⁻¹ • (c 0 • v₁) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (c 0)⁻¹ • (-(c 1 • v₂ + c 2 • v₃)) := by
            congr 1
            exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hc)
          _ = (-(c 0)⁻¹ * c 1) • v₂ + (-(c 0)⁻¹ * c 2) • v₃ := by
            rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, ← neg_smul, ← neg_smul,
              neg_mul, neg_mul]
      rw [h1]
      exact W.add_mem (W.smul_mem _ hv2) (W.smul_mem _ hv3)
    exact hv1 hv1_mem
  have hc12 : ∀ i : Fin 2, (![c 1, c 2] : Fin 2 → F) i = 0 := by
    refine Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_not_mem_span hv2_ne hv3_not)
      ![c 1, c 2] ?_
    simpa [Fin.sum_univ_two, hc0] using hc
  intro i
  fin_cases i
  · exact hc0
  · exact hc12 0
  · exact hc12 1

private theorem linearIndependent_fin3_of_mat3_det {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L] (hdim : Module.finrank F L = 3)
    (v : Fin 3 → L) (hli : LinearIndependent F v)
    (a00 a10 a20 a01 a11 a21 a02 a12 a22 : F)
    (hdet : a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 +
      a01 * a12 * a20 + a02 * a10 * a21 - a02 * a11 * a20 ≠ 0) :
    LinearIndependent F
      ![a00 • v 0 + a10 • v 1 + a20 • v 2,
        a01 • v 0 + a11 • v 1 + a21 • v 2,
        a02 • v 0 + a12 • v 1 + a22 • v 2] := by
  let b : Module.Basis (Fin 3) F L :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  let M : Matrix (Fin 3) (Fin 3) F :=
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22
  have hM : M.det ≠ 0 := by rw [mat3_det]; exact hdet
  let e : L ≃ₗ[F] L := Matrix.toLinearEquiv b M (Ne.isUnit hM)
  have hw : ![a00 • v 0 + a10 • v 1 + a20 • v 2,
      a01 • v 0 + a11 • v 1 + a21 • v 2,
      a02 • v 0 + a12 • v 1 + a22 • v 2] = fun j ↦ e (b j) := by
    funext j
    have hb : ∀ k : Fin 3, b k = v k := fun k ↦ by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases j <;>
      (rw [Matrix.toLinearEquiv_apply, Matrix.toLin_self, Fin.sum_univ_three]; simp [M, hb])
  rw [hw]
  exact b.linearIndependent.map' e.toLinearMap e.ker

private theorem span_pair_eq_of_finrank_eq_two {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L] {W : Submodule F L} (hW : Module.finrank F W = 2)
    {v₂ v₃ : L} (hv2 : v₂ ∈ W) (hv3 : v₃ ∈ W)
    (hv2_ne : v₂ ≠ 0) (hv3_not : v₃ ∉ Submodule.span F ({v₂} : Set L)) :
    Submodule.span F ({v₂, v₃} : Set L) = W := by
  have hfinW : Module.Finite F W := Module.finite_of_finrank_pos (by omega)
  have hle : Submodule.span F ({v₂, v₃} : Set L) ≤ W := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  have hli := linearIndependent_pair_of_not_mem_span hv2_ne hv3_not
  have hfin : Module.finrank F (Submodule.span F ({v₂, v₃} : Set L)) = 2 := by
    have hrange : Set.range ![v₂, v₃] = ({v₂, v₃} : Set L) := by
      ext x
      simp [or_comm]
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hW.symm)

private theorem linearIndependent_pair_of_det {F G : Type*} [Field F]
    [AddCommGroup G] [Module F G] (b : Module.Basis (Fin 2) F G)
    (a00 a10 a01 a11 : F) (hdet : a00 * a11 - a01 * a10 ≠ 0) :
    LinearIndependent F ![a00 • b 0 + a10 • b 1, a01 • b 0 + a11 • b 1] := by
  let M : Matrix (Fin 2) (Fin 2) F := mat2 a00 a01 a10 a11
  have hM : M.det ≠ 0 := by rw [mat2_det]; exact hdet
  let e : G ≃ₗ[F] G := Matrix.toLinearEquiv b M (Ne.isUnit hM)
  have hw : ![a00 • b 0 + a10 • b 1, a01 • b 0 + a11 • b 1] = fun j ↦ e (b j) := by
    funext j
    fin_cases j <;>
      simp [e, Matrix.toLinearEquiv_apply, M]
  rw [hw]
  exact b.linearIndependent.map' e.toLinearMap e.ker

private theorem exists_basis_lie_two_dim {F G : Type*} [Field F] [LieRing G] [LieAlgebra F G]
    (hG : Module.finrank F G = 2) :
    ∃ f : Fin 2 → G, LinearIndependent F f ∧ (⁅f 0, f 1⁆ = 0 ∨ ⁅f 0, f 1⁆ = f 1) := by
  have hfin : Module.Finite F G := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) F G := Module.finBasisOfFinrankEq F G hG
  let c : F := b.repr ⁅b 0, b 1⁆ 0
  let d : F := b.repr ⁅b 0, b 1⁆ 1
  have hbr : ⁅b 0, b 1⁆ = c • b 0 + d • b 1 := by
    have hsum := (b.sum_repr ⁅b 0, b 1⁆).symm
    rw [Fin.sum_univ_two] at hsum
    exact hsum
  by_cases hd : d = 0
  · by_cases hc : c = 0
    · refine ⟨![b 0, b 1], ?_, Or.inl ?_⟩
      · simpa using linearIndependent_pair_of_det b 1 0 0 1 (by simp)
      · simp [hbr, hc, hd]
    · refine ⟨![(-c⁻¹) • b 1, c • b 0], ?_, Or.inr ?_⟩
      · simpa using linearIndependent_pair_of_det b 0 (-c⁻¹) c 0 (by simpa using inv_ne_zero hc)
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lie_smul, _root_.smul_lie]
        rw [← lie_skew (b 1) (b 0), smul_neg, neg_smul, neg_neg, hbr, hd, zero_smul, add_zero,
          smul_smul, mul_inv_cancel₀ hc, one_smul]
  · refine ⟨![d⁻¹ • b 0, c • b 0 + d • b 1], ?_, Or.inr ?_⟩
    · simpa using linearIndependent_pair_of_det b d⁻¹ 0 c d (by simp [inv_mul_cancel₀ hd])
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_lie, lie_add, lie_smul, lie_self, smul_zero, zero_add]
      rw [← hbr, smul_smul, mul_inv_cancel₀ hd, one_smul]

end LinearAndLieHelpers

/-! ### Exhaustive classification by dimension of the Leibniz kernel -/

section ClassificationProof

private theorem finrank_leibnizKernel_eq_one_or_two {F L : Type*} [Field F]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) (hnonlie : leibnizKernel F L ≠ ⊥) :
    Module.finrank F (leibnizKernel F L) = 1 ∨ Module.finrank F (leibnizKernel F L) = 2 := by
  have hfin : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  have hpos : 0 < Module.finrank F (leibnizKernel F L) :=
    Nat.pos_of_ne_zero fun h0 ↦ hnonlie (Submodule.finrank_eq_zero.mp h0)
  have hle : Module.finrank F (leibnizKernel F L) ≤ 3 :=
    (Submodule.finrank_le (leibnizKernel F L)).trans hdim.le
  have hne3 : Module.finrank F (leibnizKernel F L) ≠ 3 := by
    intro h3
    have htop : leibnizKernel F L = ⊤ :=
      Submodule.eq_top_of_finrank_eq (h3.trans hdim.symm)
    apply hnonlie
    rw [leibnizKernel_eq_bot_iff]
    intro x
    exact lie_eq_zero_of_mem_leibnizKernel (htop ▸ Submodule.mem_top) x
  omega

private theorem exists_non_kernel_lie_self_ne_zero {F L : Type*} [Field F]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) (hnonlie : leibnizKernel F L ≠ ⊥)
    (hk : Module.finrank F (leibnizKernel F L) = 2) :
    ∃ a₁ : L, a₁ ∉ leibnizKernel F L ∧ ⁅a₁, a₁⁆ ≠ 0 := by
  have hfin : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  have hntop : leibnizKernel F L ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, hdim] at hk
    omega
  obtain ⟨x₀, hx0⟩ : ∃ x₀ : L, x₀ ∉ leibnizKernel F L := by
    by_contra h
    push Not at h
    exact hntop (eq_top_iff.mpr fun x _ ↦ h x)
  by_cases hxx : ⁅x₀, x₀⁆ ≠ 0
  · exact ⟨x₀, hx0, hxx⟩
  · push Not at hxx
    have hz : ∃ z₀ ∈ leibnizKernel F L, ⁅x₀, z₀⁆ ≠ 0 := by
      by_contra h
      push Not at h
      let W : Submodule F L := leibnizKernel F L ⊔ Submodule.span F {x₀}
      have hsup : W = ⊤ := by
        have hlt : leibnizKernel F L < W := by
          refine lt_of_le_of_ne le_sup_left fun heq ↦ hx0 ?_
          rw [heq]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        have hfin_lt : Module.finrank F (leibnizKernel F L) < Module.finrank F W :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have hfin_le : Module.finrank F W ≤ 3 :=
          (Submodule.finrank_le W).trans hdim.le
        exact Submodule.eq_top_of_finrank_eq (by omega)
      apply hnonlie
      rw [leibnizKernel_eq_bot_iff]
      intro y
      have hy : y ∈ W := hsup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hy with ⟨z, hzK, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      have hzz : ⁅z, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel hzK z
      have hzx : ⁅z, x₀⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel hzK x₀
      have hxz : ⁅x₀, z⁆ = 0 := h z hzK
      simp [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, hzz, hzx, hxz, hxx]
    rcases hz with ⟨z₀, hz0K, hxz0⟩
    refine ⟨x₀ + z₀, fun hmem ↦ hx0 ?_, ?_⟩
    · simpa using Submodule.sub_mem _ hmem hz0K
    · have hz1 : ⁅z₀, x₀⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel hz0K x₀
      have hz2 : ⁅z₀, z₀⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel hz0K z₀
      simpa [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, hxx, hz1, hz2] using hxz0

private theorem classify_finrank_two {F L : Type*} [Field F]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) (hnonlie : leibnizKernel F L ≠ ⊥)
    (hk : Module.finrank F (leibnizKernel F L) = 2) :
    IsCanonical3DType F L := by
  have hfin : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨a₁, ha1K, ha1_ne⟩ := exists_non_kernel_lie_self_ne_zero hdim hnonlie hk
  let a₂ : L := ⁅a₁, a₁⁆
  have ha2K : a₂ ∈ leibnizKernel F L := lie_self_mem_leibnizKernel a₁
  have ha12K : ⁅a₁, a₂⁆ ∈ leibnizKernel F L := lie_mem_leibnizKernel_right a₁ ha2K
  by_cases ha12_span : ⁅a₁, a₂⁆ ∈ Submodule.span F ({a₂} : Set L)
  · obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp ha12_span
    obtain ⟨a₃, ha3K, ha3_not⟩ :
        ∃ a₃ ∈ leibnizKernel F L, a₃ ∉ Submodule.span F ({a₂} : Set L) := by
      by_contra h
      push Not at h
      have hle : leibnizKernel F L ≤ Submodule.span F ({a₂} : Set L) := h
      have hfin_le := Submodule.finrank_mono hle
      have hsp : Module.finrank F (Submodule.span F ({a₂} : Set L)) = 1 :=
        finrank_span_singleton ha1_ne
      omega
    have hsp : Submodule.span F ({a₂, a₃} : Set L) = leibnizKernel F L :=
      span_pair_eq_of_finrank_eq_two hk ha2K ha3K ha1_ne ha3_not
    have ha13K : ⁅a₁, a₃⁆ ∈ Submodule.span F ({a₂, a₃} : Set L) :=
      hsp ▸ lie_mem_leibnizKernel_right a₁ ha3K
    obtain ⟨c, ν, hcv⟩ := Submodule.mem_span_pair.mp ha13K
    have hli : LinearIndependent F ![a₁, a₂, a₃] :=
      linearIndependent_fin3_of_mem_subspace ha1K ha2K ha3K ha1_ne ha3_not
    have hν : ν ≠ 0 := by
      intro hν0
      apply ha3_not
      have hle : leibnizKernel F L ≤ Submodule.span F ({a₂} : Set L) := by
        rw [leibnizKernel_def, Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        let b : Module.Basis (Fin 3) F L :=
          basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
        have hx : x = b.repr x 0 • a₁ + b.repr x 1 • a₂ + b.repr x 2 • a₃ := by
          simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank, Fin.sum_univ_three] using
            (b.sum_repr x).symm
        have ha2_l : ∀ z : L, ⁅a₂, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel ha2K
        have ha3_l : ∀ z : L, ⁅a₃, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel ha3K
        have ha13_0 : ⁅a₁, a₃⁆ = c • a₂ := by rw [← hcv, hν0, zero_smul, add_zero]
        dsimp only
        rw [hx]
        have hxx : ⁅b.repr x 0 • a₁ + b.repr x 1 • a₂ + b.repr x 2 • a₃,
            b.repr x 0 • a₁ + b.repr x 1 • a₂ + b.repr x 2 • a₃⁆ =
            (b.repr x 0 * b.repr x 0 + b.repr x 0 * b.repr x 1 * μ +
              b.repr x 0 * b.repr x 2 * c) • a₂ := by
          simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie,
            LeftLeibnizAlgebra.lie_smul, ha2_l, ha3_l, smul_zero, add_zero]
          rw [← hμ, ha13_0]
          dsimp only [a₂]
          module
        rw [hxx]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact hle ha3K
    let T := twoDimKernelTable (1 : F) 0 μ 0 c ν
    have hv : ∀ i j : Fin 3, ⁅![a₁, a₂, a₃] i, ![a₁, a₂, a₃] j⁆ =
        ∑ k : Fin 3, T.table i j k • ![a₁, a₂, a₃] k := by
      have ha2_l : ∀ z : L, ⁅a₂, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel ha2K
      have ha3_l : ∀ z : L, ⁅a₃, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel ha3K
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [T, Fin.sum_univ_three, ha2_l, ha3_l, ← hμ, ← hcv]
      rfl
    let e := equivOfLinearIndependent hdim ![a₁, a₂, a₃] hli T hv
    exact isCanonical3DType_of_leibnizEquiv e (canonical_of_twoDimKernelTable μ c ν hν)
  · let a₃ : L := ⁅a₁, a₂⁆
    have hsp : Submodule.span F ({a₂, a₃} : Set L) = leibnizKernel F L :=
      span_pair_eq_of_finrank_eq_two hk ha2K ha12K ha1_ne ha12_span
    have ha13K : ⁅a₁, a₃⁆ ∈ Submodule.span F ({a₂, a₃} : Set L) :=
      hsp ▸ lie_mem_leibnizKernel_right a₁ ha12K
    obtain ⟨β, γ, hβγ⟩ := Submodule.mem_span_pair.mp ha13K
    have hli : LinearIndependent F ![a₁, a₂, a₃] :=
      linearIndependent_fin3_of_mem_subspace ha1K ha2K ha12K ha1_ne ha12_span
    have hv : ∀ i j : Fin 3, ⁅![a₁, a₂, a₃] i, ![a₁, a₂, a₃] j⁆ =
        ∑ k : Fin 3, (tableL16 β γ).table i j k • ![a₁, a₂, a₃] k := by
      have ha2_l : ∀ z : L, ⁅a₂, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel ha2K
      have ha3_l : ∀ z : L, ⁅a₃, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel ha12K
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [a₃, tableL16_def, Fin.sum_univ_three, ha2_l, ha3_l, ← hβγ]
      rfl
    let e := equivOfLinearIndependent hdim ![a₁, a₂, a₃] hli (tableL16 β γ) hv
    exact isCanonical3DType_of_leibnizEquiv e (canonical_of_tableL16 β γ)

private theorem classify_finrank_one_to_L9 {F L : Type*} [Field F]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] (hdim : Module.finrank F L = 3)
    (e₁ e₂ a₃ : L) (ha3K : a₃ ∈ leibnizKernel F L) (ha3_ne : a₃ ≠ 0)
    (hspan : ∀ y ∈ leibnizKernel F L, ∃ s : F, s • a₃ = y)
    (hli : LinearIndependent F ![e₁, e₂, a₃])
    (he13 : ⁅e₁, a₃⁆ = a₃) (he23 : ⁅e₂, a₃⁆ = 0)
    (he11K : ⁅e₁, e₁⁆ ∈ leibnizKernel F L) (he12K : ⁅e₁, e₂⁆ ∈ leibnizKernel F L)
    (he21K : ⁅e₂, e₁⁆ ∈ leibnizKernel F L) (he22K : ⁅e₂, e₂⁆ ∈ leibnizKernel F L) :
    IsCanonical3DType F L := by
  obtain ⟨d00, hd00⟩ := hspan _ he11K
  obtain ⟨d01, hd01⟩ := hspan _ he12K
  obtain ⟨d10, hd10⟩ := hspan _ he21K
  obtain ⟨d11, hd11⟩ := hspan _ he22K
  have ha3_l : ∀ z : L, ⁅a₃, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel ha3K
  have hd10_0 : d10 = 0 := by
    have hleb := leibniz_lie e₂ e₁ e₁
    rw [← hd00, ← hd10, LeftLeibnizAlgebra.lie_smul, he23, smul_zero,
      LeftLeibnizAlgebra.smul_lie, ha3_l, smul_zero, zero_add,
      LeftLeibnizAlgebra.lie_smul, he13] at hleb
    exact (smul_eq_zero.mp hleb.symm).resolve_right ha3_ne
  have hd11_0 : d11 = 0 := by
    have hleb := leibniz_lie e₂ e₁ e₂
    rw [← hd01, ← hd10, ← hd11, LeftLeibnizAlgebra.lie_smul, he23, smul_zero,
      LeftLeibnizAlgebra.smul_lie, ha3_l, smul_zero, zero_add,
      LeftLeibnizAlgebra.lie_smul, he13] at hleb
    exact (smul_eq_zero.mp hleb.symm).resolve_right ha3_ne
  let v : Fin 3 → L := ![e₁ + (1 - d00) • a₃, e₂ - d01 • a₃, a₃]
  have hv_li : LinearIndependent F v := by
    simpa [v, sub_eq_add_neg, neg_smul] using linearIndependent_fin3_of_mat3_det hdim
      ![e₁, e₂, a₃] hli 1 0 (1 - d00) 0 1 (-d01) 0 0 1 (by ring_nf; exact one_ne_zero)
  have hv_br : ∀ i j : Fin 3, ⁅v i, v j⁆ =
      ∑ k : Fin 3, (tableL9 F).table i j k • v k := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, tableL9_def, Fin.sum_univ_three, ha3_l, he13, he23, ← hd00, ← hd01, ← hd10,
        ← hd11, hd10_0, hd11_0]
  exact in_L9 ⟨equivOfLinearIndependent hdim v hv_li (tableL9 F) hv_br⟩

private theorem classify_finrank_one_central {F L : Type*} [Field F]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] (hdim : Module.finrank F L = 3)
    (e₁ v₂ a₃ : L) (ha3K : a₃ ∈ leibnizKernel F L)
    (hspan : ∀ y ∈ leibnizKernel F L, ∃ s : F, s • a₃ = y)
    (hli : LinearIndependent F ![e₁, v₂, a₃])
    (he13 : ⁅e₁, a₃⁆ = 0) (hv23 : ⁅v₂, a₃⁆ = 0)
    (he11_ne : ⁅e₁, e₁⁆ ≠ 0) (he11K : ⁅e₁, e₁⁆ ∈ leibnizKernel F L)
    (he12K : ⁅e₁, v₂⁆ ∈ leibnizKernel F L) (hv21K : ⁅v₂, e₁⁆ ∈ leibnizKernel F L)
    (hv22K : ⁅v₂, v₂⁆ ∈ leibnizKernel F L) :
    IsCanonical3DType F L := by
  obtain ⟨d00, hd00⟩ := hspan _ he11K
  obtain ⟨d01, hd01⟩ := hspan _ he12K
  obtain ⟨d10, hd10⟩ := hspan _ hv21K
  obtain ⟨d11, hd11⟩ := hspan _ hv22K
  have hd00_ne : d00 ≠ 0 := by
    intro h0
    apply he11_ne
    rw [← hd00, h0, zero_smul]
  let a₃' : L := d00 • a₃
  let r : F := d10 / d00
  let p : F := (d01 - r * d00) / d00
  let q : F := (d11 - r * (d01 + d10) + r ^ 2 * d00) / d00
  let e₂ : L := v₂ - r • e₁
  have ha3_l : ∀ z : L, ⁅a₃, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel ha3K
  have hv_li : LinearIndependent F ![e₁, e₂, a₃'] := by
    simpa [e₂, a₃', sub_eq_add_neg, neg_smul, add_comm] using
      linearIndependent_fin3_of_mat3_det hdim
        ![e₁, v₂, a₃] hli 1 0 0 (-r) 1 0 0 0 d00 (by simpa using hd00_ne)
  have ha3'_l : ∀ z : L, ⁅a₃', z⁆ = 0 := fun z ↦ by
    rw [LeftLeibnizAlgebra.smul_lie, ha3_l, smul_zero]
  have he1_3' : ⁅e₁, a₃'⁆ = 0 := by rw [LeftLeibnizAlgebra.lie_smul, he13, smul_zero]
  have he2_3' : ⁅e₂, a₃'⁆ = 0 := by simp [e₂, a₃', hv23, he13]
  have h00 : ⁅e₁, e₁⁆ = a₃' := hd00.symm
  have h01 : ⁅e₁, e₂⁆ = p • a₃' := by
    rw [LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul, ← hd01, ← hd00, smul_smul,
      ← sub_smul]
    dsimp only [p, a₃']
    rw [smul_smul, div_mul_cancel₀ _ hd00_ne, div_mul_cancel₀ _ hd00_ne]
  have h10 : ⁅e₂, e₁⁆ = 0 := by
    rw [LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, ← hd10, ← hd00, smul_smul,
      ← sub_smul]
    dsimp only [r]
    rw [div_mul_cancel₀ _ hd00_ne, sub_self, zero_smul]
  have h11 : ⁅e₂, e₂⁆ = q • a₃' := by
    rw [LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, h01, LeftLeibnizRing.lie_sub,
      LeftLeibnizAlgebra.lie_smul, ← hd11, ← hd10]
    dsimp only [p, q, r, a₃']
    simp only [smul_smul, ← sub_smul]
    congr 1
    field_simp
    ring
  have hv_br : ∀ i j : Fin 3, ⁅![e₁, e₂, a₃'] i, ![e₁, e₂, a₃'] j⁆ =
      ∑ k : Fin 3, (nilpTable 1 p 0 q).table i j k • ![e₁, e₂, a₃'] k := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h00, h01, h10, h11, he1_3', he2_3', ha3'_l]
  let e := equivOfLinearIndependent hdim ![e₁, e₂, a₃'] hv_li (nilpTable 1 p 0 q) hv_br
  exact isCanonical3DType_of_leibnizEquiv e (canonical_of_nilpTable p q)

private theorem classify_finrank_one {F L : Type*} [Field F]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) (hnonlie : leibnizKernel F L ≠ ⊥)
    (hk : Module.finrank F (leibnizKernel F L) = 1) :
    IsCanonical3DType F L := by
  have hfin : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨a₃, ha3K, ha3_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnonlie
  have hspan_eq : Submodule.span F ({a₃} : Set L) = leibnizKernel F L := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ rfl
      exact ha3K
    · rw [finrank_span_singleton ha3_ne, hk]
  have hspan : ∀ y ∈ leibnizKernel F L, ∃ s : F, s • a₃ = y := by
    intro y hy
    rw [← hspan_eq] at hy
    exact Submodule.mem_span_singleton.mp hy
  have hGdim : Module.finrank F (Liezation F L) = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank (leibnizKernel F L)
    change Module.finrank F (Liezation F L) + Module.finrank F (leibnizKernel F L) =
      Module.finrank F L at hsum
    omega
  obtain ⟨f, hf_li, hf_br⟩ := exists_basis_lie_two_dim hGdim
  obtain ⟨a₁, ha1⟩ := mkLiezation_surjective F L (f 0)
  obtain ⟨a₂, ha2⟩ := mkLiezation_surjective F L (f 1)
  have hli : LinearIndependent F ![a₁, a₂, a₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    have hq : c 0 • f 0 + c 1 • f 1 = 0 := by
      have hm := congrArg (mkLiezation F L) hc
      simp only [map_add, map_smul, map_zero] at hm
      have ha3q : mkLiezation F L a₃ = 0 := mkLiezation_eq_zero_iff.mpr ha3K
      change c 0 • mkLiezation F L a₁ + c 1 • mkLiezation F L a₂ +
        c 2 • mkLiezation F L a₃ = 0 at hm
      simpa [ha1, ha2, ha3q] using hm
    have hc01 : ∀ i : Fin 2, c i.castSucc = 0 := by
      rw [Fintype.linearIndependent_iff] at hf_li
      refine hf_li (fun i ↦ c i.castSucc) ?_
      simpa [Fin.sum_univ_two] using hq
    have hc0 : c 0 = 0 := hc01 0
    have hc1 : c 1 = 0 := hc01 1
    have hc2 : c 2 = 0 := by
      have hc' : c 2 • a₃ = 0 := by simpa [hc0, hc1] using hc
      exact (smul_eq_zero.mp hc').resolve_right ha3_ne
    intro i
    fin_cases i <;> assumption
  have ha13K : ⁅a₁, a₃⁆ ∈ leibnizKernel F L := lie_mem_leibnizKernel_right a₁ ha3K
  have ha23K : ⁅a₂, a₃⁆ ∈ leibnizKernel F L := lie_mem_leibnizKernel_right a₂ ha3K
  have ha11K : ⁅a₁, a₁⁆ ∈ leibnizKernel F L := lie_self_mem_leibnizKernel a₁
  have ha22K : ⁅a₂, a₂⁆ ∈ leibnizKernel F L := lie_self_mem_leibnizKernel a₂
  have ha3_l : ∀ z : L, ⁅a₃, z⁆ = 0 := lie_eq_zero_of_mem_leibnizKernel ha3K
  rcases hf_br with hf0 | hf1
  · have ha12K : ⁅a₁, a₂⁆ ∈ leibnizKernel F L := by
      rw [← mkLiezation_eq_zero_iff, (mkLiezation F L).map_lie, ha1, ha2, hf0]
    have ha21K : ⁅a₂, a₁⁆ ∈ leibnizKernel F L := by
      rw [← mkLiezation_eq_zero_iff, (mkLiezation F L).map_lie, ha2, ha1,
        ← lie_skew (f 1) (f 0), hf0, neg_zero]
    obtain ⟨s1, hs1⟩ := hspan _ ha13K
    obtain ⟨s2, hs2⟩ := hspan _ ha23K
    by_cases hs1_ne : s1 ≠ 0
    · refine classify_finrank_one_to_L9 hdim (s1⁻¹ • a₁) (a₂ - (s2 * s1⁻¹) • a₁) a₃
        ha3K ha3_ne hspan ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simpa [sub_eq_add_neg, neg_smul, add_comm] using
          linearIndependent_fin3_of_mat3_det hdim ![a₁, a₂, a₃] hli
            s1⁻¹ 0 0 (-(s2 * s1⁻¹)) 1 0 0 0 1 (by simpa using inv_ne_zero hs1_ne)
      · rw [LeftLeibnizAlgebra.smul_lie, ← hs1, smul_smul, inv_mul_cancel₀ hs1_ne, one_smul]
      · rw [LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, ← hs2, ← hs1, smul_smul]
        have hz : s2 - s2 * s1⁻¹ * s1 = 0 := by field_simp; ring
        rw [← sub_smul, hz, zero_smul]
      · exact lie_self_mem_leibnizKernel _
      · rw [LeftLeibnizAlgebra.smul_lie, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ ha12K (Submodule.smul_mem _ _ ha11K))
      · rw [LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul,
          LeftLeibnizAlgebra.lie_smul]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ha21K)
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ha11K))
      · exact lie_self_mem_leibnizKernel _
    · push Not at hs1_ne
      by_cases hs2_ne : s2 ≠ 0
      · refine classify_finrank_one_to_L9 hdim (s2⁻¹ • a₂) a₁ a₃
          ha3K ha3_ne hspan ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · simpa using linearIndependent_fin3_of_mat3_det hdim ![a₁, a₂, a₃] hli
            0 s2⁻¹ 0 1 0 0 0 0 1 (by simpa using neg_ne_zero.mpr (inv_ne_zero hs2_ne))
        · rw [LeftLeibnizAlgebra.smul_lie, ← hs2, smul_smul, inv_mul_cancel₀ hs2_ne, one_smul]
        · rw [← hs1, hs1_ne, zero_smul]
        · exact lie_self_mem_leibnizKernel _
        · rw [LeftLeibnizAlgebra.smul_lie]
          exact Submodule.smul_mem _ _ ha21K
        · rw [LeftLeibnizAlgebra.lie_smul]
          exact Submodule.smul_mem _ _ ha12K
        · exact ha11K
      · push Not at hs2_ne
        have ha13_0 : ⁅a₁, a₃⁆ = 0 := by rw [← hs1, hs1_ne, zero_smul]
        have ha23_0 : ⁅a₂, a₃⁆ = 0 := by rw [← hs2, hs2_ne, zero_smul]
        by_cases h11 : ⁅a₁, a₁⁆ ≠ 0
        · exact classify_finrank_one_central hdim a₁ a₂ a₃ ha3K hspan hli ha13_0 ha23_0
            h11 ha11K ha12K ha21K ha22K
        · push Not at h11
          by_cases h22 : ⁅a₂, a₂⁆ ≠ 0
          · refine classify_finrank_one_central hdim a₂ a₁ a₃ ha3K hspan ?_
              ha23_0 ha13_0 h22 ha22K ha21K ha12K ha11K
            simpa using linearIndependent_fin3_of_mat3_det hdim ![a₁, a₂, a₃] hli
              0 1 0 1 0 0 0 0 1 (by norm_num)
          · push Not at h22
            have h12_21 : ⁅a₁ + a₂, a₁ + a₂⁆ ≠ 0 := by
              intro hsum
              apply hnonlie
              rw [leibnizKernel_eq_bot_iff]
              intro x
              let b : Module.Basis (Fin 3) F L :=
                basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
              have hx : x = b.repr x 0 • a₁ + b.repr x 1 • a₂ + b.repr x 2 • a₃ := by
                simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank, Fin.sum_univ_three] using
                  (b.sum_repr x).symm
              have hswap : ⁅a₁, a₂⁆ + ⁅a₂, a₁⁆ = 0 := by
                simpa [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, h11, h22, add_comm] using
                  hsum
              have h21 : ⁅a₂, a₁⁆ = -⁅a₁, a₂⁆ := eq_neg_of_add_eq_zero_right hswap
              rw [hx]
              simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
                LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul,
                h11, h22, ha13_0, ha23_0, ha3_l, smul_zero, add_zero, zero_add, h21, smul_neg]
              module
            refine classify_finrank_one_central hdim (a₁ + a₂) a₂ a₃ ha3K hspan ?_
              (by rw [LeftLeibnizRing.add_lie, ha13_0, ha23_0, add_zero]) ha23_0
              h12_21 (lie_self_mem_leibnizKernel _)
              (by rw [LeftLeibnizRing.add_lie]; exact Submodule.add_mem _ ha12K ha22K)
              (by rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem _ ha21K ha22K) ha22K
            simpa using linearIndependent_fin3_of_mat3_det hdim ![a₁, a₂, a₃] hli
              1 1 0 0 1 0 0 0 1 (by norm_num)
  · have ha12_mem : ⁅a₁, a₂⁆ - a₂ ∈ leibnizKernel F L := by
      rw [← mkLiezation_eq_zero_iff, map_sub, (mkLiezation F L).map_lie, ha1, ha2, hf1, sub_self]
    have ha21_mem : ⁅a₂, a₁⁆ + a₂ ∈ leibnizKernel F L := by
      rw [← mkLiezation_eq_zero_iff, map_add, (mkLiezation F L).map_lie, ha2, ha1,
        ← lie_skew (f 1) (f 0), hf1, neg_add_cancel]
    obtain ⟨c00, hc00⟩ := hspan _ ha11K
    obtain ⟨c01, hc01⟩ := hspan _ ha12_mem
    obtain ⟨c10, hc10⟩ := hspan _ ha21_mem
    obtain ⟨c11, hc11⟩ := hspan _ ha22K
    obtain ⟨r, hr⟩ := hspan _ ha13K
    obtain ⟨s, hs⟩ := hspan _ ha23K
    have ha12_eq : ⁅a₁, a₂⁆ = a₂ + c01 • a₃ := by rw [hc01]; abel
    have ha21_eq : ⁅a₂, a₁⁆ = -a₂ + c10 • a₃ := by rw [hc10]; abel
    have hs0 : s = 0 := by
      have hleb := leibniz_lie a₁ a₂ a₃
      rw [← hs, ha12_eq, LeftLeibnizAlgebra.lie_smul, ← hr, smul_smul, LeftLeibnizRing.add_lie,
        ← hs, LeftLeibnizAlgebra.smul_lie, ha3_l, smul_zero, add_zero, LeftLeibnizAlgebra.lie_smul,
        ← hs, smul_smul, mul_comm s r] at hleb
      have hdiff : s • a₃ = 0 := by
        calc
          s • a₃ = (s • a₃ + (r * s) • a₃) - (r * s) • a₃ := by abel
          _ = 0 := by rw [← hleb, sub_self]
      exact (smul_eq_zero.mp hdiff).resolve_right ha3_ne
    have ha23_0 : ⁅a₂, a₃⁆ = 0 := by rw [← hs, hs0, zero_smul]
    have hmixed : 1 * (c01 + c10) = r * c10 := by
      have hleb := leibniz_lie a₁ a₂ a₁
      rw [ha21_eq, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_neg, ha12_eq,
        ← hc00, LeftLeibnizAlgebra.lie_smul, ← hr, LeftLeibnizRing.add_lie, ha21_eq,
        LeftLeibnizAlgebra.smul_lie, ha3_l, smul_zero, add_zero, LeftLeibnizAlgebra.lie_smul,
        ha23_0, smul_zero, add_zero, neg_add, smul_smul, mul_comm c10 r, ← smul_smul,
        add_assoc] at hleb
      have hsm : (r * c10 - (c01 + c10)) • a₃ = 0 := by
        calc (r * c10 - (c01 + c10)) • a₃
            = (-a₂ + (-(c01 • a₃) + r • c10 • a₃)) - (-a₂ + c10 • a₃) := by
              simp only [sub_smul, add_smul, smul_smul]; abel
          _ = 0 := sub_eq_zero.mpr hleb
      linear_combination -((smul_eq_zero.mp hsm).resolve_right ha3_ne)
    have hsq : (2 * 1 - r) * c11 = 0 := by
      have hleb := leibniz_lie a₁ a₂ a₂
      rw [← hc11, LeftLeibnizAlgebra.lie_smul, ← hr, smul_smul, ha12_eq,
        LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, ha3_l, smul_zero, add_zero,
        LeftLeibnizRing.lie_add, ← hc11, LeftLeibnizAlgebra.lie_smul, ha23_0, smul_zero,
        add_zero, mul_comm c11 r] at hleb
      have hsm : ((2 * 1 - r) * c11) • a₃ = 0 := by
        calc ((2 * 1 - r) * c11) • a₃ = (c11 • a₃ + c11 • a₃) - (r * c11) • a₃ := by
              simp only [sub_smul, mul_smul, two_smul, one_smul]
          _ = 0 := sub_eq_zero.mpr hleb.symm
      exact (smul_eq_zero.mp hsm).resolve_right ha3_ne
    let T := oneDimKernelTable 1 c00 c01 c10 c11 r hmixed hsq
    have hv : ∀ i j : Fin 3, ⁅![a₁, a₂, a₃] i, ![a₁, a₂, a₃] j⁆ =
        ∑ k : Fin 3, T.table i j k • ![a₁, a₂, a₃] k := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [T, Fin.sum_univ_three, ha3_l, ← hc00, ha12_eq, ha21_eq, ← hc11, ← hr, ha23_0]
    let e := equivOfLinearIndependent hdim ![a₁, a₂, a₃] hli T hv
    exact isCanonical3DType_of_leibnizEquiv e
      (canonical_of_oneDimKernelTable c00 c01 c10 c11 r hmixed hsq
        (leibnizKernel_ne_bot_of_equiv e hnonlie))

/-- **Theorem**: Every three-dimensional non-Lie left Leibniz algebra over an
arbitrary field `F` is isomorphic to one of the sixteen canonical types `L₁` through `L₁₆(β, γ)`. -/
theorem exists_leibnizEquiv_canonical {F L : Type*} [Field F] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra F L] (hdim : Module.finrank F L = 3)
    (hnonlie : LeftLeibnizAlgebra.leibnizKernel F L ≠ ⊥) :
    IsCanonical3DType F L := by
  rcases finrank_leibnizKernel_eq_one_or_two hdim hnonlie with h1 | h2
  · exact classify_finrank_one hdim hnonlie h1
  · exact classify_finrank_two hdim hnonlie h2

end ClassificationProof

end Papers.arxiv_2609_24323.Leibniz3D
