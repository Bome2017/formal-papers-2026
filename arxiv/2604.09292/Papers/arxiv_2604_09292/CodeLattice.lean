module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Étienne Burle, Aleksei Udovenko,
   "Cross-Paradigm Models of Restricted Syndrome Decoding with Application to CROSS",
   arXiv:2604.09292 (v1), https://arxiv.org/abs/2604.09292v1, DOI:
   https://doi.org/10.1007/978-3-032-22695-2_7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_09292/README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2604_09292.Defs
public import TauCeti.InformationTheory.Coding.Reindex
public import TauCeti.InformationTheory.Coding.Systematic.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# Code Lattices, Reduced Bijection, and Covolume

Formalizes Section 4.0 (`main.tex:679-709`) of `arXiv:2604.09292v1`:
- `codeLattice`: the Euclidean Construction-A code lattice `ℒ(C) = ℤ(C) + p ℤ^n ⊆ ℝ^n` for a
  linear code `C ≤ (Fin n → ZMod p)`, together with its bridge to `TauCeti.ConstructionA.lattice`.
- `systematicCodeLatticeMatrix` and `systematicCodeLatticeMatrixFin`: the systematic basis matrix
  `A^C = [[I_k, ℤ(R)], [0, p I_{n-k}]]`, equality with `codeLattice C`, determinant `p^{n-k}`,
  and lattice volume `p^{n-k}` (`def:LatCode`).
- `projZMod_surjOn_codeLattice` and `codeLatticeReducedEquiv`: the modulo-`p` surjection from
  `ℒ(C)` onto `C` and bijection between `ℒ(C) ∩ {0, ..., p-1}^n` and `C` (`prop:lcbij`).
- `instDiscreteTopologyCodeLattice`, `instIsZLatticeCodeLattice`, `covolume_codeLattice`, and
  `covolume_codeLattice_checkedBy`: discreteness, explicit `ℤ`-bases, and covolume `p^{n-k}`
  (`prop:vol`).

## Source correspondence
- `def:LatCode` (`main.tex:684-695`): `codeLattice`, `systematicCodeLatticeMatrix`,
  `codeLattice_systematic_eq_rowLattice`, `det_systematicCodeLatticeMatrix`.
- `prop:lcbij` (`main.tex:698-704`): `projZMod_surjOn_codeLattice`, `codeLatticeReducedEquiv`.
- `prop:vol` (`main.tex:707-709`): `covolume_codeLattice`, `covolume_codeLattice_checkedBy`,
  `latticeVolume_systematicCodeLatticeMatrixFin`.
-/

public section

namespace Papers.arxiv_2604_09292

open Matrix TauCeti

section CodeLatticeDef

/-- The Euclidean code lattice `ℒ(C) = { u ∈ ℤ^n | 𝔽_p(u) ∈ C } ⊆ ℝ^n` associated to a linear
code `C ≤ (Fin n → ZMod p)`. -/
def codeLattice {p n : ℕ} (C : LinearCode (ZMod p) (Fin n)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) where
  carrier := {v | ∃ z : Fin n → ℤ, projZMod p z ∈ C ∧ v = WithLp.toLp 2 (fun i ↦ (z i : ℝ))}
  zero_mem' := ⟨0, by
    rw [show projZMod p (0 : Fin n → ℤ) = 0 by ext; simp [projZMod_apply]]
    exact C.zero_mem, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    refine ⟨z₁ + z₂, ?_, ?_⟩
    · rw [projZMod_add]; exact C.add_mem hz₁ hz₂
    · ext i; simp
  smul_mem' := by
    rintro c _ ⟨z, hz, rfl⟩
    refine ⟨fun i ↦ c * z i, ?_, ?_⟩
    · have hproj : projZMod p (fun i ↦ c * z i) = (c : ZMod p) • projZMod p z := by
        ext i; simp [projZMod_apply, smul_eq_mul]
      rw [hproj]
      exact C.smul_mem (c : ZMod p) hz
    · ext i; simp [zsmul_eq_mul]

/-- Definitional unfolding of the underlying set of `codeLattice`. -/
theorem codeLattice_def {p n : ℕ} (C : LinearCode (ZMod p) (Fin n)) :
    (codeLattice C : Set (EuclideanSpace ℝ (Fin n))) =
      {v | ∃ z : Fin n → ℤ, projZMod p z ∈ C ∧ v = WithLp.toLp 2 (fun i ↦ (z i : ℝ))} := by
  rfl

/-- Membership characterization for `codeLattice`. -/
@[simp]
theorem mem_codeLattice_iff {p n : ℕ} {C : LinearCode (ZMod p) (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ codeLattice C ↔
      ∃ z : Fin n → ℤ, projZMod p z ∈ C ∧ v = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := by
  rfl

/-- An integer vector in `EuclideanSpace ℝ (Fin n)` lies in `codeLattice C` if and only if its
modulo-`p` projection belongs to `C`. -/
theorem toLp_intCast_mem_codeLattice_iff {p n : ℕ} {C : LinearCode (ZMod p) (Fin n)}
    {z : Fin n → ℤ} :
    WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ codeLattice C ↔ projZMod p z ∈ C := by
  rw [mem_codeLattice_iff]
  constructor
  · rintro ⟨w, hw, h⟩
    have hwz : w = z := funext fun i ↦ Int.cast_injective (congrArg (fun x ↦ x i) h).symm
    rwa [← hwz]
  · exact fun h ↦ ⟨z, h, rfl⟩

/-- The canonical real integer lift `liftZModReal c` lies in `codeLattice C` if and only if
`c ∈ C`. -/
theorem liftZModReal_mem_codeLattice_iff {p n : ℕ} [NeZero p]
    (C : LinearCode (ZMod p) (Fin n)) {c : Fin n → ZMod p} :
    liftZModReal c ∈ codeLattice C ↔ c ∈ C := by
  have hlift : liftZModReal c = WithLp.toLp 2 (fun i ↦ ((liftZMod c i : ℤ) : ℝ)) := by
    ext i
    simp [liftZModReal_apply, liftZMod_apply]
  rw [hlift, toLp_intCast_mem_codeLattice_iff, projZMod_liftZMod]

/-- Direct bridge between `codeLattice C` and
`TauCeti.ConstructionA.lattice p C.toAddSubgroup`. -/
theorem mem_codeLattice_iff_exists_constructionA {p n : ℕ}
    {C : LinearCode (ZMod p) (Fin n)} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ codeLattice C ↔
      ∃ q ∈ TauCeti.ConstructionA.lattice p C.toAddSubgroup,
        v = WithLp.toLp 2 (fun i ↦ (q i : ℝ)) := by
  rw [mem_codeLattice_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i ↦ (z i : ℚ), ?_, ?_⟩
    · rw [TauCeti.ConstructionA.intCast_mem_lattice]
      simpa [projZMod_def] using hz
    · ext i; simp
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (TauCeti.ConstructionA.mem_lattice p).mp hq
    refine ⟨z, ?_, ?_⟩
    · simpa [projZMod_def] using hz
    · ext i; simp

/-- Every `codeLattice C` has the discrete topology as a submodule of `ℤ^n ⊆ ℝ^n`. -/
instance instDiscreteTopologyCodeLattice {p n : ℕ} (C : LinearCode (ZMod p) (Fin n)) :
    DiscreteTopology (codeLattice C) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hle : codeLattice C ≤ Submodule.span ℤ (Set.range b) := by
    intro v hv
    obtain ⟨z, _, rfl⟩ := (mem_codeLattice_iff).mp hv
    rw [b.mem_span_iff_repr_mem ℤ]
    intro i
    exact ⟨z i, rfl⟩
  exact DiscreteTopology.of_continuous_injective
    (Continuous.subtype_mk continuous_subtype_val _)
    (Submodule.inclusion_injective hle)

/-- For `p ≠ 0`, `codeLattice C` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin n)`. -/
instance instIsZLatticeCodeLattice {p n : ℕ} [NeZero p] (C : LinearCode (ZMod p) (Fin n)) :
    IsZLattice ℝ (codeLattice C) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.isUnitSMul
    fun (_ : Fin n) ↦ (NeZero.ne (p : ℝ)).isUnit
  have hle : Submodule.span ℤ (Set.range b) ≤ codeLattice C := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine (mem_codeLattice_iff).mpr ⟨Pi.single i (p : ℤ), ?_, ?_⟩
    · have h0 : projZMod p (Pi.single i (p : ℤ)) = 0 := by
        ext j
        simp only [projZMod_apply, Pi.zero_apply]
        by_cases hij : j = i <;> simp [hij]
      rw [h0]
      exact C.zero_mem
    · ext j
      simp only [b, Module.Basis.isUnitSMul_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Pi.single_apply]
      by_cases hij : j = i <;> simp [hij]
  exact IsZLattice.of_le hle

end CodeLatticeDef

section SystematicMatrix

/-- The systematic lattice generator matrix `A^C = [[I_k, ℤ(R)], [0, p I_m]]` over `ℝ`
(`def:LatCode`, `main.tex:688-690`). -/
def systematicCodeLatticeMatrix {p k m : ℕ} (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 (R.map fun x ↦ (x.val : ℝ)) 0 ((p : ℝ) • 1)

/-- Definitional unfolding of `systematicCodeLatticeMatrix`. -/
theorem systematicCodeLatticeMatrix_def {p k m : ℕ} (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    systematicCodeLatticeMatrix R =
      Matrix.fromBlocks 1 (R.map fun x ↦ (x.val : ℝ)) 0 ((p : ℝ) • 1) := by
  rfl

/-- Top-left block entry of `systematicCodeLatticeMatrix R`. -/
@[simp]
theorem systematicCodeLatticeMatrix_apply_inl_inl {p k m : ℕ}
    (R : Matrix (Fin k) (Fin m) (ZMod p)) (i j : Fin k) :
    systematicCodeLatticeMatrix R (Sum.inl i) (Sum.inl j) =
      (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
  rfl

/-- Top-right block entry of `systematicCodeLatticeMatrix R`. -/
@[simp]
theorem systematicCodeLatticeMatrix_apply_inl_inr {p k m : ℕ}
    (R : Matrix (Fin k) (Fin m) (ZMod p)) (i : Fin k) (j : Fin m) :
    systematicCodeLatticeMatrix R (Sum.inl i) (Sum.inr j) = ((R i j).val : ℝ) := by
  rfl

/-- Bottom-left block entry of `systematicCodeLatticeMatrix R`. -/
@[simp]
theorem systematicCodeLatticeMatrix_apply_inr_inl {p k m : ℕ}
    (R : Matrix (Fin k) (Fin m) (ZMod p)) (i : Fin m) (j : Fin k) :
    systematicCodeLatticeMatrix R (Sum.inr i) (Sum.inl j) = 0 := by
  rfl

/-- Bottom-right block entry of `systematicCodeLatticeMatrix R`. -/
@[simp]
theorem systematicCodeLatticeMatrix_apply_inr_inr {p k m : ℕ}
    (R : Matrix (Fin k) (Fin m) (ZMod p)) (i j : Fin m) :
    systematicCodeLatticeMatrix R (Sum.inr i) (Sum.inr j) =
      ((p : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j := by
  rfl

/-- Determinant of the systematic lattice generator matrix `A^C`: `det A^C = p ^ m`. -/
theorem det_systematicCodeLatticeMatrix {p k m : ℕ} (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    (systematicCodeLatticeMatrix R).det = (p : ℝ) ^ m := by
  rw [systematicCodeLatticeMatrix_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- The `Fin (k + m)`-indexed version of `systematicCodeLatticeMatrix R`, compatible with
`rowLattice` and `latticeVolume`. -/
def systematicCodeLatticeMatrixFin {p k m : ℕ} (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
  (systematicCodeLatticeMatrix R).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `systematicCodeLatticeMatrixFin`. -/
theorem systematicCodeLatticeMatrixFin_def {p k m : ℕ}
    (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    systematicCodeLatticeMatrixFin R =
      (systematicCodeLatticeMatrix R).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rfl

/-- Determinant of `systematicCodeLatticeMatrixFin R` is `p ^ m`. -/
theorem det_systematicCodeLatticeMatrixFin {p k m : ℕ}
    (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    (systematicCodeLatticeMatrixFin R).det = (p : ℝ) ^ m := by
  rw [systematicCodeLatticeMatrixFin_def, Matrix.det_submatrix_equiv_self,
    det_systematicCodeLatticeMatrix]

/-- For any square real matrix `A`, `latticeVolume A = |A.det|`. -/
theorem latticeVolume_eq_abs_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    latticeVolume A = |A.det| := by
  rw [latticeVolume_def, Matrix.det_mul, Matrix.det_transpose, ← sq, abs_sq,
    Real.sqrt_sq_eq_abs]

/-- The lattice volume of `systematicCodeLatticeMatrixFin R` is `p ^ m`. -/
theorem latticeVolume_systematicCodeLatticeMatrixFin {p k m : ℕ}
    (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    latticeVolume (systematicCodeLatticeMatrixFin R) = (p : ℝ) ^ m := by
  rw [latticeVolume_eq_abs_det, det_systematicCodeLatticeMatrixFin,
    abs_of_nonneg (by positivity)]

/-- Direct Gram-determinant volume identity for `systematicCodeLatticeMatrix R` on
`Fin k ⊕ Fin m`. -/
theorem sqrt_abs_det_mul_transpose_systematicCodeLatticeMatrix {p k m : ℕ}
    (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    Real.sqrt |((systematicCodeLatticeMatrix R) * (systematicCodeLatticeMatrix R)ᵀ).det| =
      (p : ℝ) ^ m := by
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, abs_sq, Real.sqrt_sq_eq_abs,
    det_systematicCodeLatticeMatrix, abs_of_nonneg (by positivity)]

/-- `rowLattice A` coincides with the Euclidean column lattice of `Aᵀ`. -/
theorem rowLattice_eq_euclideanColLattice_transpose {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    rowLattice A = Matrix.euclideanColLattice Aᵀ := by
  rw [rowLattice_def, Matrix.euclideanColLattice_def]
  rfl

/-- The row lattice of an invertible square real matrix is discrete. -/
theorem discreteTopology_rowLattice {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    DiscreteTopology (rowLattice A) := by
  rw [rowLattice_eq_euclideanColLattice_transpose]
  exact Matrix.discreteTopology_euclideanColLattice (by rwa [Matrix.det_transpose])

/-- The row lattice of an invertible square real matrix is a full `ℤ`-lattice in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isZLattice_rowLattice {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    [DiscreteTopology (rowLattice A)] :
    IsZLattice ℝ (rowLattice A) := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hd : DiscreteTopology (Matrix.euclideanColLattice Aᵀ) :=
    Matrix.discreteTopology_euclideanColLattice hAt
  have hZL := Matrix.isZLattice_euclideanColLattice hAt
  exact ⟨by rw [rowLattice_eq_euclideanColLattice_transpose, hZL.span_top]⟩

/-- The covolume of `rowLattice A` for an invertible square real matrix `A` equals `|A.det|`. -/
theorem covolume_rowLattice {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    ZLattice.covolume (rowLattice A) = |A.det| := by
  rw [rowLattice_eq_euclideanColLattice_transpose]
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  simpa [Matrix.det_transpose] using Matrix.covolume_euclideanColLattice hAt

/-- The covolume of `rowLattice (systematicCodeLatticeMatrixFin R)` is `p ^ m` for `p ≠ 0`. -/
theorem covolume_systematicCodeLatticeMatrixFin {p k m : ℕ} [NeZero p]
    (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    ZLattice.covolume (rowLattice (systematicCodeLatticeMatrixFin R)) = (p : ℝ) ^ m := by
  have hdet : (systematicCodeLatticeMatrixFin R).det ≠ 0 := by
    rw [det_systematicCodeLatticeMatrixFin]
    exact pow_ne_zero m (NeZero.ne (p : ℝ))
  rw [covolume_rowLattice hdet, det_systematicCodeLatticeMatrixFin, abs_of_nonneg (by positivity)]

private lemma vecMul_systematic_inl {p k m : ℕ} (R : Matrix (Fin k) (Fin m) (ZMod p))
    (a : Fin k → ℝ) (b : Fin m → ℝ) (j₁ : Fin k) :
    ((Sum.elim a b ∘ finSumFinEquiv.symm) ᵥ* systematicCodeLatticeMatrixFin R)
      (finSumFinEquiv (Sum.inl j₁)) = a j₁ := by
  rw [systematicCodeLatticeMatrixFin_def]
  simp only [Matrix.vecMul, dotProduct]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply,
    systematicCodeLatticeMatrix_apply_inl_inl, systematicCodeLatticeMatrix_apply_inr_inl,
    mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma vecMul_systematic_inr {p k m : ℕ} (R : Matrix (Fin k) (Fin m) (ZMod p))
    (a : Fin k → ℝ) (b : Fin m → ℝ) (j₂ : Fin m) :
    ((Sum.elim a b ∘ finSumFinEquiv.symm) ᵥ* systematicCodeLatticeMatrixFin R)
      (finSumFinEquiv (Sum.inr j₂)) =
        (∑ i₁ : Fin k, a i₁ * ((R i₁ j₂).val : ℝ)) + (p : ℝ) * b j₂ := by
  rw [systematicCodeLatticeMatrixFin_def]
  simp only [Matrix.vecMul, dotProduct]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply,
    systematicCodeLatticeMatrix_apply_inl_inr, systematicCodeLatticeMatrix_apply_inr_inr,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm (b j₂) (p : ℝ)]

/-- For a linear code spanned by the rows of a systematic generator matrix `[I_k | R]`,
`codeLattice` coincides with `rowLattice (systematicCodeLatticeMatrixFin R)` (`def:LatCode`). -/
theorem codeLattice_span_systematic_eq_rowLattice {p k m : ℕ} [NeZero p]
    (R : Matrix (Fin k) (Fin m) (ZMod p)) :
    codeLattice (Submodule.span (ZMod p) (Set.range
      ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod p)) R).submatrix
        id finSumFinEquiv.symm).row)) =
      rowLattice (systematicCodeLatticeMatrixFin R) := by
  let G : Matrix (Fin k) (Fin (k + m)) (ZMod p) :=
    (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod p)) R).submatrix id finSumFinEquiv.symm
  let C : LinearCode (ZMod p) (Fin (k + m)) := Submodule.span (ZMod p) (Set.range G.row)
  apply le_antisymm
  · intro v hv
    obtain ⟨z, hzC, rfl⟩ := (mem_codeLattice_iff).mp hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hzC
    obtain ⟨c, hc⟩ := hzC
    let a : Fin k → ℤ := fun i ↦ z (finSumFinEquiv (Sum.inl i))
    have hc_eq : ∀ i : Fin k, c i = (a i : ZMod p) := by
      intro i
      have hi := congrFun hc (finSumFinEquiv (Sum.inl i))
      simpa [a, Matrix.row_apply, Matrix.fromCols_apply_inl, Matrix.one_apply,
        projZMod_apply, G] using hi
    have hex_b : ∀ j : Fin m, ∃ q : ℤ,
        z (finSumFinEquiv (Sum.inr j)) =
          (∑ i : Fin k, a i * ((R i j).val : ℤ)) + (p : ℤ) * q := by
      intro j
      have hj := congrFun hc (finSumFinEquiv (Sum.inr j))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
        Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, Matrix.fromCols_apply_inr,
        projZMod_apply] at hj
      have hdiff : ((z (finSumFinEquiv (Sum.inr j)) -
          ∑ i : Fin k, a i * ((R i j).val : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast
        simp only [ZMod.natCast_zmod_val, ← hc_eq]
        rw [← hj, sub_self]
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdiff
      exact ⟨q, by linarith⟩
    choose b hb using hex_b
    rw [mem_rowLattice_iff]
    refine ⟨Sum.elim a b ∘ finSumFinEquiv.symm, ?_⟩
    ext j
    have hfun : (fun i ↦ ((Sum.elim a b ∘ finSumFinEquiv.symm) i : ℝ)) =
        Sum.elim (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) ∘ finSumFinEquiv.symm := by
      ext x
      rcases h : finSumFinEquiv.symm x with i₁ | i₂ <;> simp [h]
    rw [PiLp.toLp_apply, PiLp.toLp_apply]
    have hj_eq : j = finSumFinEquiv (finSumFinEquiv.symm j) :=
      (finSumFinEquiv.apply_symm_apply j).symm
    rw [hj_eq, hfun]
    cases hsym : finSumFinEquiv.symm j with
    | inl j₁ =>
      rw [vecMul_systematic_inl]
    | inr j₂ =>
      rw [vecMul_systematic_inr]
      have hbz := congrArg (Int.cast (R := ℝ)) (hb j₂)
      push_cast at hbz
      simpa [hsym] using hbz.symm
  · rw [rowLattice_def, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
    cases s with
    | inl i₁ =>
      let z : Fin (k + m) → ℤ := fun j ↦
        match finSumFinEquiv.symm j with
        | Sum.inl j₁ => if i₁ = j₁ then 1 else 0
        | Sum.inr j₂ => ((R i₁ j₂).val : ℤ)
      refine (mem_codeLattice_iff).mpr ⟨z, ?_, ?_⟩
      · have hrow : projZMod p z = G.row i₁ := by
          ext j
          simp only [projZMod_apply, z, G, Matrix.row_apply, Matrix.submatrix_apply, id_eq]
          cases finSumFinEquiv.symm j with
          | inl j₁ =>
            simp only [Matrix.fromCols_apply_inl, Matrix.one_apply]
            split_ifs <;> simp
          | inr j₂ =>
            simp only [Matrix.fromCols_apply_inr, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hrow]
        exact Submodule.subset_span (Set.mem_range_self i₁)
      · ext j
        simp only [systematicCodeLatticeMatrixFin_def, Matrix.row_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, z]
        cases hsym : finSumFinEquiv.symm j with
        | inl j₁ =>
          simp only [systematicCodeLatticeMatrix_apply_inl_inl, Matrix.one_apply]
          split_ifs <;> simp
        | inr j₂ =>
          simp only [systematicCodeLatticeMatrix_apply_inl_inr, Int.cast_natCast]
    | inr i₂ =>
      let z : Fin (k + m) → ℤ := fun j ↦
        match finSumFinEquiv.symm j with
        | Sum.inl _ => 0
        | Sum.inr j₂ => if i₂ = j₂ then (p : ℤ) else 0
      refine (mem_codeLattice_iff).mpr ⟨z, ?_, ?_⟩
      · have h0 : projZMod p z = 0 := by
          ext j
          simp only [projZMod_apply, Pi.zero_apply, z]
          cases finSumFinEquiv.symm j with
          | inl _ => simp
          | inr j₂ =>
            dsimp only
            split_ifs <;> simp
        rw [h0]
        exact C.zero_mem
      · ext j
        simp only [systematicCodeLatticeMatrixFin_def, Matrix.row_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, z]
        cases hsym : finSumFinEquiv.symm j with
        | inl j₁ => simp
        | inr j₂ =>
          simp only [systematicCodeLatticeMatrix_apply_inr_inr, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]
          split_ifs <;> simp

/-- For `p` prime and a code `C` with systematic generator matrix `[I_k | R]`,
`codeLattice C = rowLattice (systematicCodeLatticeMatrixFin R)` (`def:LatCode`). -/
theorem codeLattice_systematic_eq_rowLattice {p k m : ℕ} [Fact p.Prime]
    {C : LinearCode (ZMod p) (Fin (k + m))} {R : Matrix (Fin k) (Fin m) (ZMod p)}
    (hG : C.IsGeneratorMatrix
      ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod p)) R).submatrix
        id finSumFinEquiv.symm)) :
    codeLattice C = rowLattice (systematicCodeLatticeMatrixFin R) := by
  rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C _).mp hG, Matrix.generatedBy_eq_span_rows]
  exact codeLattice_span_systematic_eq_rowLattice R

end SystematicMatrix

section ReducedBijection

/-- Modulo-`p` projection `projZMod p` maps integer vectors in `codeLattice C` into `C`. -/
theorem projZMod_mapsTo_codeLattice {p n : ℕ} (C : LinearCode (ZMod p) (Fin n)) :
    Set.MapsTo (projZMod p)
      {u : Fin n → ℤ | WithLp.toLp 2 (fun i ↦ (u i : ℝ)) ∈ codeLattice C}
      (C : Set (Fin n → ZMod p)) :=
  fun _ hu ↦ toLp_intCast_mem_codeLattice_iff.mp hu

/-- Modulo-`p` projection `projZMod p` maps integer vectors in `codeLattice C` surjectively onto
`C` (`prop:lcbij`, `main.tex:698-704`). -/
theorem projZMod_surjOn_codeLattice {p n : ℕ} [NeZero p] (C : LinearCode (ZMod p) (Fin n)) :
    Set.SurjOn (projZMod p)
      {u : Fin n → ℤ | WithLp.toLp 2 (fun i ↦ (u i : ℝ)) ∈ codeLattice C}
      (C : Set (Fin n → ZMod p)) := by
  intro c hc
  refine ⟨liftZMod c, ?_, projZMod_liftZMod c⟩
  change WithLp.toLp 2 (fun i ↦ ((liftZMod c i : ℤ) : ℝ)) ∈ codeLattice C
  have hcast : WithLp.toLp 2 (fun i ↦ ((liftZMod c i : ℤ) : ℝ)) = liftZModReal c := by
    ext i; simp [liftZMod_apply, liftZModReal_apply]
  rw [hcast]
  exact (liftZModReal_mem_codeLattice_iff C).mpr hc

/-- Explicit bijection between `ℒ(C) ∩ {0, ..., p - 1}^n` and `C`, via `projZMod p` and
`liftZMod` (`prop:lcbij`, `main.tex:698-704`). -/
def codeLatticeReducedEquiv {p n : ℕ} [NeZero p] (C : LinearCode (ZMod p) (Fin n)) :
    {u : Fin n → ℤ // (∀ i, 0 ≤ u i ∧ u i < p) ∧
      WithLp.toLp 2 (fun i ↦ (u i : ℝ)) ∈ codeLattice C} ≃ C where
  toFun u := ⟨projZMod p u.1, toLp_intCast_mem_codeLattice_iff.mp u.2.2⟩
  invFun c := ⟨liftZMod c.1, ⟨fun i ↦ by
      rw [liftZMod_apply]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt (c.1 i))⟩, by
      have hcast : WithLp.toLp 2 (fun i ↦ ((liftZMod c.1 i : ℤ) : ℝ)) = liftZModReal c.1 := by
        ext i; simp [liftZMod_apply, liftZModReal_apply]
      rw [hcast]
      exact (liftZModReal_mem_codeLattice_iff C).mpr c.2⟩⟩
  left_inv u := by
    ext i
    simp only [liftZMod_apply, projZMod_apply, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (u.2.1 i).1 (u.2.1 i).2
  right_inv c := by
    ext i
    simp [projZMod_apply, liftZMod_apply]

/-- Forward map evaluation of `codeLatticeReducedEquiv`. -/
@[simp]
theorem codeLatticeReducedEquiv_apply {p n : ℕ} [NeZero p]
    (C : LinearCode (ZMod p) (Fin n))
    (u : {u : Fin n → ℤ // (∀ i, 0 ≤ u i ∧ u i < p) ∧
      WithLp.toLp 2 (fun i ↦ (u i : ℝ)) ∈ codeLattice C}) :
    (codeLatticeReducedEquiv C u : Fin n → ZMod p) = projZMod p u.1 := by
  rfl

/-- Inverse map evaluation of `codeLatticeReducedEquiv`. -/
@[simp]
theorem codeLatticeReducedEquiv_symm_apply {p n : ℕ} [NeZero p]
    (C : LinearCode (ZMod p) (Fin n)) (c : C) :
    ((codeLatticeReducedEquiv C).symm c : Fin n → ℤ) = liftZMod c.1 := by
  rfl

/-- `projZMod p` gives a `Set.BijOn` between `ℒ(C) ∩ {0, ..., p - 1}^n` and `C`. -/
theorem projZMod_bijOn_codeLatticeReduced {p n : ℕ} [NeZero p]
    (C : LinearCode (ZMod p) (Fin n)) :
    Set.BijOn (projZMod p)
      {u : Fin n → ℤ | (∀ i, 0 ≤ u i ∧ u i < p) ∧
        WithLp.toLp 2 (fun i ↦ (u i : ℝ)) ∈ codeLattice C}
      (C : Set (Fin n → ZMod p)) := by
  refine ⟨fun _ hu ↦ toLp_intCast_mem_codeLattice_iff.mp hu.2, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ h
    have hSub : codeLatticeReducedEquiv C ⟨u₁, hu₁⟩ = codeLatticeReducedEquiv C ⟨u₂, hu₂⟩ := by
      apply Subtype.ext
      simpa only [codeLatticeReducedEquiv_apply] using h
    have hEq := congrArg (fun c : C ↦ ((codeLatticeReducedEquiv C).symm c : Fin n → ℤ)) hSub
    simpa only [Equiv.symm_apply_apply] using hEq
  · intro c hc
    refine ⟨liftZMod c, ⟨fun i ↦ by
      rw [liftZMod_apply]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt (c i))⟩, ?_⟩,
      projZMod_liftZMod c⟩
    have hcast : WithLp.toLp 2 (fun i ↦ ((liftZMod c i : ℤ) : ℝ)) = liftZModReal c := by
      ext i; simp [liftZMod_apply, liftZModReal_apply]
    rw [hcast]
    exact (liftZModReal_mem_codeLattice_iff C).mpr hc

end ReducedBijection

section CovolumeAndBasis

private lemma codeLattice_eq_comap_reindex {p n m : ℕ} [Fact p.Prime]
    (C : LinearCode (ZMod p) (Fin n)) (e : Fin m ≃ Fin n) :
    codeLattice C = ZLattice.comap ℝ (codeLattice (TauCeti.reindex C e))
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.toLinearMap := by
  ext v
  simp only [ZLattice.mem_comap, mem_codeLattice_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ e, ?_, ?_⟩
    · rw [TauCeti.mem_reindex]
      exact ⟨projZMod p z, hz, fun _ ↦ by simp [projZMod_apply]⟩
    · ext i
      simp [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft']
  · rintro ⟨z, hz, hve⟩
    rw [TauCeti.mem_reindex] at hz
    obtain ⟨c, hcC, hcz⟩ := hz
    refine ⟨z ∘ e.symm, ?_, ?_⟩
    · have hproj : projZMod p (z ∘ e.symm) = c := by
        ext j
        have hj := hcz (e.symm j)
        simpa [projZMod_apply] using hj.symm
      rwa [hproj]
    · have hve' : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm v =
          WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := hve
      have hv := congrArg (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) hve'.symm
      rw [LinearIsometryEquiv.apply_symm_apply] at hv
      rw [← hv]
      ext j
      simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- Every linear code `C ≤ (Fin n → ZMod p)` over `ZMod p` (`p` prime) is coordinate-equivalent
via an information set to a systematic code whose `codeLattice` pulls back from
`rowLattice (systematicCodeLatticeMatrixFin R)`. -/
theorem exists_systematic_codeLattice {p n : ℕ} [Fact p.Prime]
    (C : LinearCode (ZMod p) (Fin n)) :
    ∃ (R : Matrix (Fin (Module.finrank (ZMod p) C))
        (Fin (n - Module.finrank (ZMod p) C)) (ZMod p))
      (e : Fin (Module.finrank (ZMod p) C + (n - Module.finrank (ZMod p) C)) ≃ Fin n),
      codeLattice C = ZLattice.comap ℝ (rowLattice (systematicCodeLatticeMatrixFin R))
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.toLinearMap := by
  classical
  let k := Module.finrank (ZMod p) C
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet C
  have hks : Fintype.card s = k := by
    rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank]
  have hmc : Fintype.card ↥(sᶜ) = n - k := by
    have hsum := Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ s)
    rw [Fintype.card_fin, hks] at hsum
    omega
  let e₁ : Fin k ≃ s := (Fintype.equivFinOfCardEq hks).symm
  let e₂ : Fin (n - k) ≃ ↥(sᶜ) := (Fintype.equivFinOfCardEq hmc).symm
  let eSum : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    (Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl s)
  let e : Fin (k + (n - k)) ≃ Fin n := finSumFinEquiv.symm.trans eSum
  let R : Matrix (Fin k) (Fin (n - k)) (ZMod p) :=
    Matrix.of fun i j ↦ hs.generatorMatrix (e₁ i) (e₂ j : Fin n)
  refine ⟨R, e, ?_⟩
  have hG : hs.generatorMatrix.submatrix e₁ e =
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod p)) R).submatrix
        id finSumFinEquiv.symm := by
    ext i j
    simp only [e, Matrix.submatrix_apply, Equiv.trans_apply, id_eq]
    cases hsym : finSumFinEquiv.symm j with
    | inl j₁ =>
      simp only [Matrix.fromCols_apply_inl, eSum, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
      have hsub := congrFun (congrFun hs.generatorMatrix_submatrix (e₁ i)) (e₁ j₁)
      simpa [Matrix.submatrix_apply, Matrix.one_apply, e₁.injective.eq_iff] using hsub
    | inr j₂ =>
      simp only [Matrix.fromCols_apply_inr, eSum, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.Set.sumCompl_apply_inr, R, Matrix.of_apply]
  have hgenRow : (hs.generatorMatrix.submatrix e₁ id).generatedBy = C := by
    suffices (hs.generatorMatrix.submatrix e₁ id).generatedBy =
        hs.generatorMatrix.generatedBy from
      this.trans hs.generatedBy_generatorMatrix
    ext x
    simp only [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e₁.symm, ?_⟩
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      simpa only [Equiv.symm_apply_apply] using
        (e₁.sum_comp (fun r ↦ a (e₁.symm r) * hs.generatorMatrix r j)).symm
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e₁, ?_⟩
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact e₁.sum_comp (fun r ↦ a r * hs.generatorMatrix r j)
  have hreidx : TauCeti.reindex C e =
      ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod p)) R).submatrix
        id finSumFinEquiv.symm).generatedBy := by
    rw [← hG, show hs.generatorMatrix.submatrix e₁ e =
        (hs.generatorMatrix.submatrix e₁ id).submatrix id e by rfl,
      Matrix.generatedBy_submatrix_equiv, hgenRow, TauCeti.reindex_def]
  rw [codeLattice_eq_comap_reindex C e, hreidx, Matrix.generatedBy_eq_span_rows,
    codeLattice_span_systematic_eq_rowLattice]

/-- Explicit `ℝ`-basis of `EuclideanSpace ℝ (Fin n)` whose `ℤ`-span is `codeLattice C`,
constructed from `systematicCodeLatticeMatrixFin` (`prop:vol`, `main.tex:707-709`). -/
theorem exists_realBasis_span_eq_codeLattice {p n : ℕ} [Fact p.Prime]
    (C : LinearCode (ZMod p) (Fin n)) :
    ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      Submodule.span ℤ (Set.range b) = codeLattice C := by
  obtain ⟨R, e, hcomap⟩ := exists_systematic_codeLattice C
  let k := Module.finrank (ZMod p) C
  let A := systematicCodeLatticeMatrixFin R
  have hdet : A.det ≠ 0 := by
    rw [det_systematicCodeLatticeMatrixFin]
    exact pow_ne_zero (n - k) (NeZero.ne (p : ℝ))
  have hli : LinearIndependent ℝ (fun i : Fin (k + (n - k)) ↦ WithLp.toLp 2 (A.row i)) := by
    have hcols : LinearIndependent ℝ Aᵀ.col :=
      Matrix.linearIndependent_cols_of_det_ne_zero (by rwa [Matrix.det_transpose])
    exact hcols.map' (WithLp.linearEquiv 2 ℝ (Fin (k + (n - k)) → ℝ)).symm.toLinearMap
      (LinearEquiv.ker _)
  let bA : Module.Basis (Fin (k + (n - k))) ℝ (EuclideanSpace ℝ (Fin (k + (n - k)))) :=
    basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ WithLp.toLp 2 (A.row i)) hli (by simp)
  let eL := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hkn : k + (n - k) = n := Nat.add_sub_cancel' (by
    have hle : k ≤ Module.finrank (ZMod p) (Fin n → ZMod p) := Submodule.finrank_le C
    simpa [Module.finrank_fintype_fun_eq_card] using hle)
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (bA.map eL.toLinearEquiv).reindex (finCongr hkn)
  refine ⟨b, ?_⟩
  have hspanA : Submodule.span ℤ (Set.range bA) = rowLattice A := by
    rw [rowLattice_def]
    exact congrArg (Submodule.span ℤ) (congrArg Set.range (funext fun i ↦ by simp [bA]))
  have hmap : Submodule.map (eL.toLinearEquiv.restrictScalars ℤ : _ →ₗ[ℤ] _) (rowLattice A) =
      codeLattice C := by
    ext x
    rw [hcomap, Submodule.mem_map, ZLattice.mem_comap]
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.restrictScalars_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [show (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm (eL y) = y from
        eL.symm_apply_apply y]
      exact hy
    · intro hx
      exact ⟨eL.symm x, hx, eL.apply_symm_apply x⟩
  calc Submodule.span ℤ (Set.range b)
      = Submodule.span ℤ (Set.range (bA.map eL.toLinearEquiv)) := by
        congr 1
        rw [Module.Basis.coe_reindex]
        exact (finCongr hkn).symm.surjective.range_comp _
    _ = Submodule.map (eL.toLinearEquiv.restrictScalars ℤ : _ →ₗ[ℤ] _)
          (Submodule.span ℤ (Set.range bA)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
    _ = codeLattice C := by rw [hspanA, hmap]

/-- Explicit `ℤ`-basis of `codeLattice C` of cardinality `n`. -/
theorem exists_intBasis_codeLattice {p n : ℕ} [Fact p.Prime]
    (C : LinearCode (ZMod p) (Fin n)) :
    Nonempty (Module.Basis (Fin n) ℤ (codeLattice C)) := by
  obtain ⟨b, hb⟩ := exists_realBasis_span_eq_codeLattice C
  have hli : LinearIndependent ℤ (fun i : Fin n ↦
      (⟨b i, hb ▸ Submodule.subset_span (Set.mem_range_self i)⟩ : codeLattice C)) := by
    refine LinearIndependent.of_comp (codeLattice C).subtype ?_
    exact b.linearIndependent.restrict_scalars' ℤ
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range fun i : Fin n ↦
      (⟨b i, hb ▸ Submodule.subset_span (Set.mem_range_self i)⟩ : codeLattice C)) := by
    intro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℤ (Set.range b) := hb ▸ hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx'
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, Subtype.ext (by simpa using hc)⟩
  exact ⟨Module.Basis.mk hli hspan⟩

/-- The covolume of `codeLattice C` is `p ^ (n - dim C)` (`prop:vol`, `main.tex:707-709`). -/
theorem covolume_codeLattice {p n : ℕ} [Fact p.Prime] (C : LinearCode (ZMod p) (Fin n)) :
    ZLattice.covolume (codeLattice C) = (p : ℝ) ^ (n - Module.finrank (ZMod p) C) := by
  obtain ⟨R, e, hcomap⟩ := exists_systematic_codeLattice C
  let eL := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hA : DiscreteTopology (rowLattice (systematicCodeLatticeMatrixFin R)) :=
    discreteTopology_rowLattice (by
      rw [det_systematicCodeLatticeMatrixFin]
      exact pow_ne_zero _ (NeZero.ne (p : ℝ)))
  have hZL : IsZLattice ℝ (rowLattice (systematicCodeLatticeMatrixFin R)) :=
    isZLattice_rowLattice (by
      rw [det_systematicCodeLatticeMatrixFin]
      exact pow_ne_zero _ (NeZero.ne (p : ℝ)))
  have hcov : ZLattice.covolume
      (ZLattice.comap ℝ (rowLattice (systematicCodeLatticeMatrixFin R))
        eL.symm.toContinuousLinearEquiv.toLinearMap) =
      ZLattice.covolume (rowLattice (systematicCodeLatticeMatrixFin R)) :=
    ZLattice.covolume_comap _ MeasureTheory.volume MeasureTheory.volume eL.symm.measurePreserving
  rw [hcomap]
  exact hcov.trans (covolume_systematicCodeLatticeMatrixFin R)

/-- If `H : Matrix (Fin m) (Fin n) (ZMod p)` has linearly independent rows, then
`dim (H.checkedBy) = n - m` and `m ≤ n`. -/
theorem finrank_checkedBy_of_linearIndependent {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} (hli : LinearIndependent (ZMod p) H.row) :
    Module.finrank (ZMod p) H.checkedBy = n - m := by
  have hcard :=
    TauCeti.LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
      (H.isParityCheckMatrix_checkedBy) hli
  simp only [Fintype.card_fin] at hcard
  have hle : Module.finrank (ZMod p) H.checkedBy ≤ n := by
    have h := Submodule.finrank_le H.checkedBy
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  omega

/-- The covolume of `codeLattice H.checkedBy` for a full-row-rank parity-check matrix
`H : Matrix (Fin m) (Fin n) (ZMod p)` equals `p ^ m` (`prop:vol`, `main.tex:707-709`). -/
theorem covolume_codeLattice_checkedBy {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} (hli : LinearIndependent (ZMod p) H.row) :
    ZLattice.covolume (codeLattice H.checkedBy) = (p : ℝ) ^ m := by
  have hrank : m ≤ n := by
    have h := Matrix.rank_le_card_width H
    simp only [hli.rank_matrix, Fintype.card_fin] at h
    exact h
  rw [covolume_codeLattice, finrank_checkedBy_of_linearIndependent hli,
    Nat.sub_sub_self hrank]

/-- A full-row-rank parity-check matrix `H : Matrix (Fin (n - k)) (Fin n) (ZMod p)` with
`k ≤ n` checks a linear code of dimension `k`. -/
theorem finrank_checkedBy_of_linearIndependent_sub {p k n : ℕ} [Fact p.Prime] (hk : k ≤ n)
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod p)} (hli : LinearIndependent (ZMod p) H.row) :
    Module.finrank (ZMod p) H.checkedBy = k := by
  rw [finrank_checkedBy_of_linearIndependent hli, Nat.sub_sub_self hk]

/-- Any matrix `H : Matrix (Fin m) (Fin n) F` over a field `F` with linearly independent rows is
surjective on syndromes (`∀ s, ∃ a, H *ᵥ a = s`). -/
theorem exists_mulVec_eq_of_linearIndependent_row {F : Type*} [Field F] {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) F} (hli : LinearIndependent F H.row) (s : Fin m → F) :
    ∃ a : Fin n → F, H *ᵥ a = s := by
  have hrange : LinearMap.range H.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hr := hli.rank_matrix
    rw [Matrix.rank, Fintype.card_fin] at hr
    rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top (x := s))
  exact ⟨a, ha⟩

end CovolumeAndBasis

section LatticeFinitenessAndBalls

/-- Volume of the closed Euclidean ball `B_{n,R}` in `ℝ^n`:
`Vol(B_{n,R}) = R^n * Vol(B_{n,1}) = R^n * π^(n/2) / Γ(n/2 + 1)` (`main.tex:394-396`). -/
theorem volume_real_closedBall_euclidean (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) =
      R ^ n * MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
    MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) =
      R ^ n * (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hR1 := MeasureTheory.Measure.addHaar_closedBall
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) 0 zero_le_one
  rw [hfin, one_pow, ENNReal.ofReal_one, one_mul] at hR1
  have hRR := MeasureTheory.Measure.addHaar_closedBall
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) 0 hR
  rw [hfin, ← hR1] at hRR
  have hscale :
      MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) =
        R ^ n * MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hRR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR n)]
  refine ⟨hscale, ?_⟩
  have hunit := ConvexBody.volume_real_euclideanUnitBall n
  rw [ConvexBody.coe_euclideanUnitBall] at hunit
  rw [hscale, hunit]

/-- For any discrete `ℤ`-submodule `L` of `EuclideanSpace ℝ (Fin n)`, `listCVPSolutions L y R`
is finite. -/
theorem finite_listCVPSolutions {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] (y : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (listCVPSolutions L y R).Finite := by
  rw [listCVPSolutions_def]
  have hclosed : IsClosed (L : Set (EuclideanSpace ℝ (Fin n))) :=
    AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)
  have hcomp : IsCompact ((L : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall y R) :=
    (isCompact_closedBall y R).inter_left hclosed
  have hdisc : IsDiscrete (L : Set (EuclideanSpace ℝ (Fin n))) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  exact hcomp.finite (hdisc.mono Set.inter_subset_left)

/-- For any discrete `ℤ`-submodule `L` of `EuclideanSpace ℝ (Fin n)`, `listSVPSolutions L R`
is finite. -/
theorem finite_listSVPSolutions {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] (R : ℝ) :
    (listSVPSolutions L R).Finite := by
  have heq : listSVPSolutions L R = listCVPSolutions L 0 R := by
    ext u; simp [mem_listSVPSolutions_iff, mem_listCVPSolutions_iff]
  rw [heq]
  exact finite_listCVPSolutions L 0 R

/-- Every discrete `ℤ`-submodule `L` of `EuclideanSpace ℝ (Fin n)` admits a closest vector
(`(cvpSolutions L y).Nonempty`) to any target `y`. -/
theorem nonempty_cvpSolutions {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] (y : EuclideanSpace ℝ (Fin n)) :
    (cvpSolutions L y).Nonempty := by
  let F := (finite_listCVPSolutions L y ‖y‖).toFinset
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ F := by
    rw [Set.Finite.mem_toFinset, mem_listCVPSolutions_iff]
    exact ⟨L.zero_mem, by simp⟩
  obtain ⟨u₀, hu₀F, hmin⟩ := F.exists_min_image (fun u ↦ ‖y - u‖) ⟨0, h0⟩
  have hu₀ := (Set.Finite.mem_toFinset _).mp hu₀F
  rw [mem_listCVPSolutions_iff] at hu₀
  refine ⟨u₀, mem_cvpSolutions_iff.mpr ⟨hu₀.1, fun v hv ↦ ?_⟩⟩
  by_cases hvy : ‖y - v‖ ≤ ‖y‖
  · exact hmin v ((Set.Finite.mem_toFinset _).mpr (mem_listCVPSolutions_iff.mpr ⟨hv, hvy⟩))
  · exact le_trans (hmin 0 h0) (by simpa using le_of_lt (not_le.mp hvy))

/-- Any discrete `ℤ`-submodule `L` containing a nonzero vector admits a shortest nonzero vector
(`(svpSolutions L).Nonempty`) with positive norm equal to `shortestLatticeVectorNorm L`. -/
theorem nonempty_svpSolutions_of_exists_ne_zero {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (hne : ∃ w ∈ L, w ≠ 0) :
    (svpSolutions L).Nonempty ∧ 0 < shortestLatticeVectorNorm L := by
  classical
  obtain ⟨w, hwL, hw0⟩ := hne
  let F := ((finite_listSVPSolutions L ‖w‖).toFinset).filter (· ≠ 0)
  have hwF : w ∈ F := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_listSVPSolutions_iff]
    exact ⟨⟨hwL, le_rfl⟩, hw0⟩
  obtain ⟨u₀, hu₀F, hmin⟩ := F.exists_min_image (fun u ↦ ‖u‖) ⟨w, hwF⟩
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_listSVPSolutions_iff] at hu₀F
  have hu₀_svp : u₀ ∈ svpSolutions L := by
    rw [mem_svpSolutions_iff]
    refine ⟨hu₀F.1.1, hu₀F.2, fun v hvL hv0 ↦ ?_⟩
    by_cases hvw : ‖v‖ ≤ ‖w‖
    · refine hmin v ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_listSVPSolutions_iff]
      exact ⟨⟨hvL, hvw⟩, hv0⟩
    · exact le_trans (hmin w hwF) (le_of_lt (not_le.mp hvw))
  have hnorm_eq : shortestLatticeVectorNorm L = ‖u₀‖ := by
    rw [shortestLatticeVectorNorm_def]
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ ⟨u₀, hu₀F.1.1, hu₀F.2, rfl⟩
      rintro _ ⟨u, _, _, rfl⟩
      exact norm_nonneg u
    · refine le_csInf ⟨‖u₀‖, u₀, hu₀F.1.1, hu₀F.2, rfl⟩ ?_
      rintro _ ⟨v, hvL, hv0, rfl⟩
      exact (mem_svpSolutions_iff.mp hu₀_svp).2.2 v hvL hv0
  exact ⟨⟨u₀, hu₀_svp⟩, hnorm_eq ▸ norm_pos_iff.mpr hu₀F.2⟩

/-- Uniform probability `ρ = ℙ_{e ∈ E^n}(∑_{i=1}^n (ℤ(e_i) - μ)^2 ≤ R^2)` used in the direct
`List-CVP` and `List-SVP` reductions (`eq:listcvp-success`, `main.tex:983, 1164`). -/
noncomputable def errorBallProb {p : ℕ} (E : Finset (ZMod p)) (n : ℕ) (μ R : ℝ) : ℝ :=
  (MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)).real
    {e : Fin n → ZMod p | ∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2 ≤ R ^ 2}

/-- Definitional unfolding of `errorBallProb`. -/
theorem errorBallProb_def {p : ℕ} (E : Finset (ZMod p)) (n : ℕ) (μ R : ℝ) :
    errorBallProb E n μ R =
      (MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)).real
        {e : Fin n → ZMod p | ∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2 ≤ R ^ 2} := by
  rfl

end LatticeFinitenessAndBalls

end Papers.arxiv_2604_09292
