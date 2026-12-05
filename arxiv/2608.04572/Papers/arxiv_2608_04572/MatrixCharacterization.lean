module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshab Chandra Bakshi, Indrajit Ghosh,
   Sumit Kumar, "A Complete Characterization of Regular Inclusions of Finite Dimensional
   $C^*$-algebras", arXiv:2608.04572, https://arxiv.org/abs/2608.04572. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04572.Preliminaries
public import Papers.arxiv_2608_04572.Regularities

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Characterization of Regular and Unitarily Regular Subalgebras of $\mathrm{M}_n(\mathbb{C})$

Formalizes the matrix-subalgebra regularity characterizations (Section 4, excluding maximal abelian
and homogeneous subalgebras) and low-dimensional counterexamples/enumerations of Bakshi, Ghosh, and
Kumar (`arXiv:2608.04572`) under standard Lean axioms:
- Uniform block-diagonal unitary regularity (`deltaSubalgebra`, `isUnitaryRegular_deltaSubalgebra`,
  `isUnitaryRegular_blockDiagSubalgebra_of_const`).
- Dimension and multiplicity obstructions (`not_isUnitaryRegular_blockDiagSubalgebra_of_ne_dim`,
  `eq_dim_of_isUnitaryRegular_blockDiagSubalgebra`, `not_isRegular_blockDiagSubalgebra_of_ne_mult`,
  `not_isUnitaryRegular_blockDiagSubalgebra_of_ne_mult`,
  `not_isRegular_blockDiagSubalgebra_of_ne_mult_gen`).
- Equal-multiplicity regularity and full characterizations
  (`isRegular_blockDiagSubalgebra_of_eq_mult`, `isRegular_blockDiagSubalgebra_of_const_mult`,
  `isRegular_blockDiagSubalgebra_iff`, `isUnitaryRegular_blockDiagSubalgebra_iff`,
  `isRegular_subalgebra_cstarMatrix_iff`, `isUnitaryRegular_subalgebra_cstarMatrix_iff`).
- Concrete examples, representation dependence, and small-$n$ enumerations (`example_3_12_i`,
  `example_3_12_ii`, `example_3_12_ii_three`, `example_3_12_iii`,
  `remark_4_8_representation_dependence`, `table2RegularList`, `table2UnitaryRegularList`,
  `table2_tuple_pairs`).

## Main declarations

- `deltaSubalgebra`, `deltaSubalgebra_def`, `isUnitaryRegular_deltaSubalgebra`,
  `isUnitaryRegular_blockDiagSubalgebra_of_const`,
  `not_isUnitaryRegular_blockDiagSubalgebra_of_ne_dim`,
  `eq_dim_of_isUnitaryRegular_blockDiagSubalgebra`.
- `not_isRegular_blockDiagSubalgebra_of_ne_mult_gen`,
  `not_isRegular_blockDiagSubalgebra_of_ne_mult`,
  `not_isUnitaryRegular_blockDiagSubalgebra_of_ne_mult`,
  `isRegular_blockDiagSubalgebra_of_const_mult`, `isRegular_blockDiagSubalgebra_of_eq_mult`.
- `isRegular_blockDiagSubalgebra_iff`, `isUnitaryRegular_blockDiagSubalgebra_iff`,
  `isRegular_subalgebra_cstarMatrix_iff`, `isUnitaryRegular_subalgebra_cstarMatrix_iff`,
  `mem_regularTuplePairSet_iff_isRegular`, `mem_unitaryRegularTuplePairSet_iff_isUnitaryRegular`.
- `example_3_12_i`, `example_3_12_ii`, `example_3_12_ii_three`, `example_3_12_iii`,
  `remark_4_8_representation_dependence`, `table2RegularList`, `table2UnitaryRegularList`,
  `table2_tuple_pairs`.

## Source correspondence

- `sections/regularities.tex`: `\label{ex:grop-reg-counter}` -> `example_3_12_i`, `example_3_12_ii`,
  `example_3_12_ii_three`, `example_3_12_iii`.
- `sections/char_reg_sub_mn.tex`:
  - `\label{prop:equal-mult-dim-imply-uni-reg}` -> `deltaSubalgebra`,
    `isUnitaryRegular_deltaSubalgebra`, `isUnitaryRegular_blockDiagSubalgebra_of_const`.
  - `\label{prop:reg-impy-same-dim}` -> `not_isUnitaryRegular_blockDiagSubalgebra_of_ne_dim`,
    `eq_dim_of_isUnitaryRegular_blockDiagSubalgebra`.
  - `\label{prop:reg-imply-equal-mult}`, `\label{prop:reg-imply-equal-mult-gen}` ->
    `not_isRegular_blockDiagSubalgebra_of_ne_mult`,
    `not_isUnitaryRegular_blockDiagSubalgebra_of_ne_mult`,
    `not_isRegular_blockDiagSubalgebra_of_ne_mult_gen`.
  - `\label{prop:equal-multi-imply-reg}` -> `isRegular_blockDiagSubalgebra_of_const_mult`,
    `isRegular_blockDiagSubalgebra_of_eq_mult`.
  - `\label{thm:regularity-char-mnc}`, `\label{thm:uni-reg-char-mnc}` ->
    `isRegular_blockDiagSubalgebra_iff`, `isUnitaryRegular_blockDiagSubalgebra_iff`,
    `isRegular_subalgebra_cstarMatrix_iff`, `isUnitaryRegular_subalgebra_cstarMatrix_iff`,
    `mem_regularTuplePairSet_iff_isRegular`, `mem_unitaryRegularTuplePairSet_iff_isUnitaryRegular`.
  - `\label{rem:abs_vs_concrete}`, `\label{tab:tuple_pairs}` ->
    `remark_4_8_representation_dependence`, `table2RegularList`, `table2UnitaryRegularList`,
    `table2_tuple_pairs`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2608_04572

/-! ### Shared Reindexing and Matrix-Unit Helpers -/

section Helpers

private abbrev BratteliIdx {k : ℕ} (p d : Fin k → ℕ) : Type :=
  Σ q : (Σ j : Fin k, Fin (p j)), Fin (d q.1)
private def rawBlockDiagHom {k : ℕ} (d p : Fin k → ℕ) :
    CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] CStarMatrix (BratteliIdx p d) (BratteliIdx p d) ℂ where
  toFun x := CStarMatrix.ofMatrix
    (Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin (p j)) ↦ CStarMatrix.ofMatrix.symm (x q.1)))
  map_one' := congrArg CStarMatrix.ofMatrix Matrix.blockDiagonal'_one
  map_mul' x y := by
    change CStarMatrix.ofMatrix (Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin (p j)) ↦
      CStarMatrix.ofMatrix.symm (x q.1) * CStarMatrix.ofMatrix.symm (y q.1))) = _
    rw [Matrix.blockDiagonal'_mul]; rfl
  map_zero' := congrArg CStarMatrix.ofMatrix Matrix.blockDiagonal'_zero
  map_add' _ _ := congrArg CStarMatrix.ofMatrix (Matrix.blockDiagonal'_add _ _)
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    change CStarMatrix.ofMatrix (Matrix.blockDiagonal'
      (r • (1 : ∀ q : (Σ j : Fin k, Fin (p j)), Matrix (Fin (d q.1)) (Fin (d q.1)) ℂ))) = _
    rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]; rfl
  map_star' _ := congrArg CStarMatrix.ofMatrix (Matrix.blockDiagonal'_conjTranspose _).symm
private lemma reindex_rawBlockDiagHom_eq_blockDiagHom {k n : ℕ} (d p : Fin k → ℕ)
    (hn : ∑ j : Fin k, d j * p j = n) (x : CStarMatrix.MultiMatrixCStar d) :
    (CStarMatrix.reindexₐ ℂ ℂ
      (CStarMatrix.bratteliBlockIndexEquiv p d (by simp_rw [Nat.mul_comm]; exact hn)))
      (rawBlockDiagHom d p x) = blockDiagHom d p hn x := by
  rw [blockDiagHom_def]; rfl
private lemma map_rawBlockDiagHom_range_eq {k n : ℕ} (d p : Fin k → ℕ)
    (hn : ∑ j : Fin k, d j * p j = n) :
    ((rawBlockDiagHom d p).range).map
      (CStarMatrix.reindexₐ ℂ ℂ
        (CStarMatrix.bratteliBlockIndexEquiv p d
          (by simp_rw [Nat.mul_comm]; exact hn))).toStarAlgHom =
      blockDiagSubalgebra d p hn := by
  ext X; simp only [StarSubalgebra.mem_map, mem_blockDiagSubalgebra_iff]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨rawBlockDiagHom d p x, ⟨x, rfl⟩,
    (reindex_rawBlockDiagHom_eq_blockDiagHom d p hn x).trans hx⟩⟩
  rintro ⟨Y, hY, rfl⟩
  obtain ⟨x, rfl⟩ : ∃ x, rawBlockDiagHom d p x = Y := hY
  exact ⟨x, reindex_rawBlockDiagHom_eq_blockDiagHom d p hn x⟩
private instance finiteDimensional_cstarMatrix (m : Type*) [Finite m] :
    FiniteDimensional ℂ (CStarMatrix m m ℂ) :=
  Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := m) (n := m))
private lemma ne_zero_of_trace_ne_zero {n : ℕ} {P : CStarMatrix (Fin n) (Fin n) ℂ}
    (htr : (CStarMatrix.ofMatrix.symm P).trace ≠ 0) : P ≠ 0 := by
  rintro rfl; exact htr (Matrix.trace_zero (Fin n) ℂ)
private lemma exists_mul_ne_zero_of_ne_zero {n : ℕ} {P Q : CStarMatrix (Fin n) (Fin n) ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) : ∃ X : CStarMatrix (Fin n) (Fin n) ℂ, P * X * Q ≠ 0 := by
  have hP_entry : ∃ j₁ j₂ : Fin n, P j₁ j₂ ≠ 0 := by
    by_contra hall; push Not at hall; exact hP (CStarMatrix.ext hall)
  have hQ_entry : ∃ i₁ i₂ : Fin n, Q i₁ i₂ ≠ 0 := by
    by_contra hall; push Not at hall; exact hQ (CStarMatrix.ext hall)
  obtain ⟨j₁, j₂, hj⟩ := hP_entry; obtain ⟨i₁, i₂, hi⟩ := hQ_entry
  refine ⟨CStarMatrix.stdBasis j₂ i₁, fun h0 ↦ ?_⟩
  have hentry : (P * CStarMatrix.stdBasis j₂ i₁ * Q) j₁ i₂ = P j₁ j₂ * Q i₁ i₂ := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i₁]
    · rw [CStarMatrix.mul_apply, Finset.sum_eq_single j₂]; · simp
      · intro m _ hm; simp [hm.symm]
      · exact fun h ↦ absurd (Finset.mem_univ j₂) h
    · intro k _ hk
      have hleft : (P * CStarMatrix.stdBasis j₂ i₁) j₁ k = 0 := by
        rw [CStarMatrix.mul_apply]; exact Finset.sum_eq_zero fun m _ ↦ by simp [hk.symm]
      rw [hleft, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ i₁) h
  exact mul_ne_zero hj hi (hentry.symm.trans (by rw [h0]; rfl))
private lemma mul_mem_span_of_mul_closed {A : Type*} [Ring A] [Algebra ℂ A] {M : Set A}
    (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M) {X U : A}
    (hX : X ∈ Submodule.span ℂ M) (hU : U ∈ M) : X * U ∈ Submodule.span ℂ M :=
  Submodule.span_induction (p := fun z _ ↦ z * U ∈ Submodule.span ℂ M)
    (fun x hx ↦ Submodule.subset_span (hmul x hx U hU)) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hX
private lemma orth_blockCentralProj_span_false {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n)
    {M : Set (CStarMatrix (Fin n) (Fin n) ℂ)} (hspan : Submodule.span ℂ M = ⊤) (i j : Fin k)
    (horth : ∀ v ∈ M, blockCentralProj d p hn i * v * blockCentralProj d p hn j = 0) : False := by
  have hzi : blockCentralProj d p hn i ≠ 0 := ne_zero_of_trace_ne_zero <| by
    rw [trace_blockCentralProj]; exact Nat.cast_ne_zero.mpr (Nat.mul_pos (hd i) (hp i)).ne'
  have hzj : blockCentralProj d p hn j ≠ 0 := ne_zero_of_trace_ne_zero <| by
    rw [trace_blockCentralProj]; exact Nat.cast_ne_zero.mpr (Nat.mul_pos (hd j) (hp j)).ne'
  obtain ⟨X, hX_ne⟩ := exists_mul_ne_zero_of_ne_zero hzi hzj
  exact hX_ne <| Submodule.span_induction
    (p := fun Y _ ↦ blockCentralProj d p hn i * Y * blockCentralProj d p hn j = 0)
    horth (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, h₁, h₂, add_zero])
    (fun c _ _ hY ↦ by rw [mul_smul_comm, smul_mul_assoc, hY, smul_zero])
    (hspan ▸ Submodule.mem_top)
end Helpers
/-! ### Uniform Block-Diagonal Subalgebras -/
section UniformUnitaryRegular
/-- Concrete uniform block-diagonal unital $C^*$-subalgebra
$\Delta_{d, p, k} = \bigoplus_{j=1}^k (\mathrm{M}_d(\mathbb{C}) \otimes \mathbb{I}_p) \subseteq
\mathrm{M}_n(\mathbb{C})$ when $d p k = n$. -/
noncomputable def deltaSubalgebra (d p k n : ℕ) (hn : d * p * k = n) :
    StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  blockDiagSubalgebra (fun _ : Fin k ↦ d) (fun _ : Fin k ↦ p)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; linarith)
/-- Definitional formula for `deltaSubalgebra`. -/
theorem deltaSubalgebra_def (d p k n : ℕ) (hn : d * p * k = n) :
    deltaSubalgebra d p k n hn = blockDiagSubalgebra (fun _ : Fin k ↦ d) (fun _ : Fin k ↦ p)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; linarith) := rfl
private def diagKron {k p d : ℕ}
    (f : Fin k → CStarMatrix (Fin p) (Fin p) ℂ) (g : Fin k → CStarMatrix (Fin d) (Fin d) ℂ) :
    CStarMatrix (Fin k × Fin p × Fin d) (Fin k × Fin p × Fin d) ℂ :=
  CStarMatrix.ofMatrix fun u v ↦ if u.1 = v.1 then f u.1 u.2.1 v.2.1 * g u.1 u.2.2 v.2.2 else 0
private lemma diagKron_apply {k p d : ℕ}
    (f : Fin k → CStarMatrix (Fin p) (Fin p) ℂ) (g : Fin k → CStarMatrix (Fin d) (Fin d) ℂ)
    (u v : Fin k × Fin p × Fin d) :
    diagKron f g u v = if u.1 = v.1 then f u.1 u.2.1 v.2.1 * g u.1 u.2.2 v.2.2 else 0 := rfl
private lemma diagKron_one_one (k p d : ℕ) :
    diagKron (1 : Fin k → CStarMatrix (Fin p) (Fin p) ℂ)
      (1 : Fin k → CStarMatrix (Fin d) (Fin d) ℂ) = 1 := by
  ext ⟨j₁, r₁, a₁⟩ ⟨j₂, r₂, a₂⟩; rw [diagKron_apply, CStarMatrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [↓reduceIte, Pi.one_apply]
    by_cases hr : r₁ = r₂
    · subst hr; by_cases ha : a₁ = a₂; · subst ha; simp
      · simp [ha, CStarMatrix.one_apply_ne ha]
    · simp [hr, CStarMatrix.one_apply_ne hr]
  · simp [hj]
private lemma diagKron_mul {k p d : ℕ} (f₁ f₂ : Fin k → CStarMatrix (Fin p) (Fin p) ℂ)
    (g₁ g₂ : Fin k → CStarMatrix (Fin d) (Fin d) ℂ) :
    diagKron f₁ g₁ * diagKron f₂ g₂ = diagKron (f₁ * f₂) (g₁ * g₂) := by
  ext ⟨j₁, r₁, a₁⟩ ⟨j₂, r₂, a₂⟩; rw [CStarMatrix.mul_apply, diagKron_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [↓reduceIte, Pi.mul_apply, CStarMatrix.mul_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j₁]
    · rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp [diagKron_apply]; ring
    · intro j _ hj'; exact Finset.sum_eq_zero fun x _ ↦ by simp [diagKron_apply, Ne.symm hj']
    · exact fun h ↦ absurd (Finset.mem_univ j₁) h
  · simp only [hj, ↓reduceIte]; refine Finset.sum_eq_zero fun ⟨j, r, a⟩ _ ↦ ?_
    by_cases hj1 : j₁ = j; · subst hj1; simp [diagKron_apply, hj]
    · simp [diagKron_apply, hj1]
private lemma star_diagKron {k p d : ℕ}
    (f : Fin k → CStarMatrix (Fin p) (Fin p) ℂ) (g : Fin k → CStarMatrix (Fin d) (Fin d) ℂ) :
    star (diagKron f g) = diagKron (star f) (star g) := by
  ext ⟨j₁, r₁, a₁⟩ ⟨j₂, r₂, a₂⟩; rw [CStarMatrix.star_apply, diagKron_apply, diagKron_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [↓reduceIte, Pi.star_apply, CStarMatrix.star_apply, star_mul, mul_comm]
  · simp [hj, Ne.symm hj]
private noncomputable def singleDiagKronBilin {k p d : ℕ} (j₁ : Fin k) :
    CStarMatrix (Fin p) (Fin p) ℂ →ₗ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      CStarMatrix (Fin k × Fin p × Fin d) (Fin k × Fin p × Fin d) ℂ where
  toFun Y :=
    { toFun := fun Z ↦ by classical exact diagKron (Pi.single j₁ Y) (Pi.single j₁ Z)
      map_add' := fun _ _ ↦ by
        classical ext u v; simp only [diagKron_apply, CStarMatrix.add_apply, Pi.single_add,
          Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by
        classical ext u v; simp only [diagKron_apply, CStarMatrix.smul_apply, Pi.single_smul,
          Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    classical ext u v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      diagKron_apply, CStarMatrix.add_apply, Pi.single_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    classical ext u v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      diagKron_apply, CStarMatrix.smul_apply, Pi.single_smul, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul]; split_ifs <;> ring
private def unifBlockHom (k p d : ℕ) :
    (Fin k → CStarMatrix (Fin d) (Fin d) ℂ) →⋆ₐ[ℂ]
      CStarMatrix (Fin k × Fin p × Fin d) (Fin k × Fin p × Fin d) ℂ where
  toFun x := diagKron 1 x
  map_one' := diagKron_one_one k p d
  map_mul' x y := by rw [diagKron_mul, one_mul]
  map_zero' := by ext u v; simp [diagKron_apply]
  map_add' x y := by
    ext u v; simp only [diagKron_apply, CStarMatrix.add_apply, Pi.add_apply]; split_ifs <;> ring
  commutes' c := by
    ext ⟨j₁, r₁, a₁⟩ ⟨j₂, r₂, a₂⟩
    rw [diagKron_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      CStarMatrix.smul_apply, CStarMatrix.one_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte, Pi.one_apply, Pi.smul_apply, CStarMatrix.smul_apply, smul_eq_mul]
      by_cases hr : r₁ = r₂
      · subst hr
        by_cases ha : a₁ = a₂
        · subst ha; simp
        · simp [ha, CStarMatrix.one_apply_ne ha]
      · simp [hr, CStarMatrix.one_apply_ne hr]
    · simp [hj]
  map_star' x := by rw [star_diagKron, star_one]
private lemma unifBlockHom_apply (k p d : ℕ) (x : Fin k → CStarMatrix (Fin d) (Fin d) ℂ) :
    unifBlockHom k p d x = diagKron 1 x := rfl
private lemma diagKron_mem_unitaryNormalizer {k p d : ℕ}
    (f : Fin k → CStarMatrix (Fin p) (Fin p) ℂ) (g : Fin k → CStarMatrix (Fin d) (Fin d) ℂ)
    (hf : ∀ j, f j ∈ unitary (CStarMatrix (Fin p) (Fin p) ℂ))
    (hg : ∀ j, g j ∈ unitary (CStarMatrix (Fin d) (Fin d) ℂ)) :
    diagKron f g ∈ unitaryNormalizer (unifBlockHom k p d).range := by
  have hfs : star f * f = 1 ∧ f * star f = 1 :=
    ⟨funext fun j ↦ (Unitary.mem_iff.mp (hf j)).1, funext fun j ↦ (Unitary.mem_iff.mp (hf j)).2⟩
  have hgs : star g * g = 1 ∧ g * star g = 1 :=
    ⟨funext fun j ↦ (Unitary.mem_iff.mp (hg j)).1, funext fun j ↦ (Unitary.mem_iff.mp (hg j)).2⟩
  rw [unitaryNormalizer_eq_unitary_inter_normalizer]
  refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [star_diagKron, diagKron_mul, hfs.1, hgs.1, diagKron_one_one]
  · rw [star_diagKron, diagKron_mul, hfs.2, hgs.2, diagKron_one_one]
  · intro b hb; obtain ⟨x, rfl⟩ : ∃ x, unifBlockHom k p d x = b := hb
    refine ⟨g * x * star g, ?_⟩
    change diagKron 1 (g * x * star g) = diagKron f g * diagKron 1 x * star (diagKron f g)
    rw [star_diagKron, diagKron_mul, diagKron_mul, mul_one, hfs.2]
  · intro b hb; obtain ⟨x, rfl⟩ : ∃ x, unifBlockHom k p d x = b := hb
    refine ⟨star g * x * g, ?_⟩
    change diagKron 1 (star g * x * g) = star (diagKron f g) * diagKron 1 x * diagKron f g
    rw [star_diagKron, diagKron_mul, diagKron_mul, mul_one, hfs.1]
private def swapBlockMat {k p d : ℕ} (j₁ j₂ : Fin k) :
    CStarMatrix (Fin k × Fin p × Fin d) (Fin k × Fin p × Fin d) ℂ :=
  CStarMatrix.ofMatrix fun u v ↦ if Equiv.swap j₁ j₂ u.1 = v.1 ∧ u.2 = v.2 then 1 else 0
private lemma star_swapBlockMat {k p d : ℕ} (j₁ j₂ : Fin k) :
    star (swapBlockMat (p := p) (d := d) j₁ j₂) = swapBlockMat j₁ j₂ := by
  ext u v
  change star (if Equiv.swap j₁ j₂ v.1 = u.1 ∧ v.2 = u.2 then (1 : ℂ) else 0) =
    if Equiv.swap j₁ j₂ u.1 = v.1 ∧ u.2 = v.2 then 1 else 0
  have hiff : (Equiv.swap j₁ j₂ v.1 = u.1 ∧ v.2 = u.2) ↔
      (Equiv.swap j₁ j₂ u.1 = v.1 ∧ u.2 = v.2) := by
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2.symm⟩⟩ <;>
      rw [← h1, Equiv.swap_apply_self]
  by_cases h : Equiv.swap j₁ j₂ u.1 = v.1 ∧ u.2 = v.2
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (fun hc ↦ h (hiff.mp hc)), ite_eq_right h, star_zero]
private lemma swapBlockMat_mul_apply {k p d : ℕ} (j₁ j₂ : Fin k)
    (M : CStarMatrix (Fin k × Fin p × Fin d) (Fin k × Fin p × Fin d) ℂ)
    (u v : Fin k × Fin p × Fin d) :
    (swapBlockMat (p := p) (d := d) j₁ j₂ * M) u v = M (Equiv.swap j₁ j₂ u.1, u.2) v := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single (Equiv.swap j₁ j₂ u.1, u.2)]
  · change (if Equiv.swap j₁ j₂ u.1 = Equiv.swap j₁ j₂ u.1 ∧ u.2 = u.2 then (1 : ℂ) else 0) *
      M (Equiv.swap j₁ j₂ u.1, u.2) v = _
    simp
  · intro w _ hw
    have hnot : ¬ (Equiv.swap j₁ j₂ u.1 = w.1 ∧ u.2 = w.2) :=
      fun ⟨h1, h2⟩ ↦ hw (Prod.ext h1.symm h2.symm)
    change (if Equiv.swap j₁ j₂ u.1 = w.1 ∧ u.2 = w.2 then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right hnot, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
private lemma mul_swapBlockMat_apply {k p d : ℕ} (j₁ j₂ : Fin k)
    (M : CStarMatrix (Fin k × Fin p × Fin d) (Fin k × Fin p × Fin d) ℂ)
    (u v : Fin k × Fin p × Fin d) :
    (M * swapBlockMat (p := p) (d := d) j₁ j₂) u v = M u (Equiv.swap j₁ j₂ v.1, v.2) := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single (Equiv.swap j₁ j₂ v.1, v.2)]
  · change M u (Equiv.swap j₁ j₂ v.1, v.2) *
      (if Equiv.swap j₁ j₂ (Equiv.swap j₁ j₂ v.1) = v.1 ∧ v.2 = v.2 then (1 : ℂ) else 0) = _
    simp [Equiv.swap_apply_self]
  · intro w _ hw
    have hnot : ¬ (Equiv.swap j₁ j₂ w.1 = v.1 ∧ w.2 = v.2) := by
      rintro ⟨h1, h2⟩; refine hw (Prod.ext ?_ h2); rw [← h1, Equiv.swap_apply_self]
    change _ * (if Equiv.swap j₁ j₂ w.1 = v.1 ∧ w.2 = v.2 then (1 : ℂ) else 0) = 0
    rw [ite_eq_right hnot, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
private lemma swapBlockMat_mul_self {k p d : ℕ} (j₁ j₂ : Fin k) :
    swapBlockMat (p := p) (d := d) j₁ j₂ * swapBlockMat j₁ j₂ = 1 := by
  ext u v; rw [swapBlockMat_mul_apply]
  change (if Equiv.swap j₁ j₂ (Equiv.swap j₁ j₂ u.1) = v.1 ∧ u.2 = v.2 then (1 : ℂ) else 0) = _
  simp [Equiv.swap_apply_self, CStarMatrix.one_apply, Prod.ext_iff]
private lemma swapBlockMat_conj_unifBlockHom {k p d : ℕ} (j₁ j₂ : Fin k)
    (x : Fin k → CStarMatrix (Fin d) (Fin d) ℂ) :
    swapBlockMat (p := p) (d := d) j₁ j₂ * unifBlockHom k p d x * swapBlockMat j₁ j₂ =
      unifBlockHom k p d (fun j ↦ x (Equiv.swap j₁ j₂ j)) := by
  ext u v; rw [mul_swapBlockMat_apply, swapBlockMat_mul_apply]
  simp only [unifBlockHom_apply, diagKron_apply, Equiv.injective (Equiv.swap j₁ j₂) |>.eq_iff,
    Pi.one_apply]
private lemma swapBlockMat_mem_unitaryNormalizer {k p d : ℕ} (j₁ j₂ : Fin k) :
    swapBlockMat (p := p) (d := d) j₁ j₂ ∈ unitaryNormalizer (unifBlockHom k p d).range := by
  rw [unitaryNormalizer_eq_unitary_inter_normalizer]
  have hsa := star_swapBlockMat (p := p) (d := d) j₁ j₂
  have hsq := swapBlockMat_mul_self (p := p) (d := d) j₁ j₂
  refine ⟨Unitary.mem_iff.mpr ⟨by rw [hsa, hsq], by rw [hsa, hsq]⟩, ?_, ?_⟩ <;>
    · intro b hb; obtain ⟨x, rfl⟩ : ∃ x, unifBlockHom k p d x = b := hb
      rw [hsa, swapBlockMat_conj_unifBlockHom]; exact ⟨_, rfl⟩
private lemma stdBasis_mul_swapBlockMat {k p d : ℕ} (j₁ j₂ : Fin k)
    (r₁ r₂ : Fin p) (a₁ a₂ : Fin d) :
    CStarMatrix.stdBasis (j₁, r₁, a₁) (j₁, r₂, a₂) * swapBlockMat (p := p) (d := d) j₁ j₂ =
      CStarMatrix.stdBasis (j₁, r₁, a₁) (j₂, r₂, a₂) := by
  ext u v; rw [mul_swapBlockMat_apply, CStarMatrix.stdBasis_apply, CStarMatrix.stdBasis_apply]
  by_cases hu : (j₁, r₁, a₁) = u
  · subst hu
    by_cases hv : (j₂, r₂, a₂) = v
    · subst hv; simp [Equiv.swap_apply_right]
    · have hnot : ¬ ((j₁, r₂, a₂) = (Equiv.swap j₁ j₂ v.1, v.2)) := fun hc ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj hc
        have hj2 : j₂ = v.1 := by
          simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap j₁ j₂) h1
        exact hv (Prod.ext hj2 h2)
      simp [hv, hnot]
  · simp [hu]
private lemma isUnitaryRegular_unifBlockRange (k p d : ℕ) :
    IsUnitaryRegular (unifBlockHom k p d).range := by
  classical
  let Idx := Fin k × Fin p × Fin d; let B₀ := (unifBlockHom k p d).range
  rw [isUnitaryRegular_iff_span_unitaryNormalizer_eq_top, Submodule.eq_top_iff']
  have hsingle_unit : ∀ (j₁ : Fin k)
      (W : CStarMatrix (Fin p) (Fin p) ℂ) (_ : W ∈ unitary (CStarMatrix (Fin p) (Fin p) ℂ))
      (V : CStarMatrix (Fin d) (Fin d) ℂ) (_ : V ∈ unitary (CStarMatrix (Fin d) (Fin d) ℂ)),
      singleDiagKronBilin j₁ W V ∈ Submodule.span ℂ (unitaryNormalizer B₀) := by
    intro j₁ W hW V hV
    let fPos : Fin k → CStarMatrix (Fin p) (Fin p) ℂ := Function.update 1 j₁ W
    let fNeg : Fin k → CStarMatrix (Fin p) (Fin p) ℂ := Function.update 1 j₁ (-W)
    let g : Fin k → CStarMatrix (Fin d) (Fin d) ℂ := Function.update 1 j₁ V
    have hfPos : ∀ j, fPos j ∈ unitary _ := fun j ↦ by
      by_cases hj : j = j₁; · subst hj; simpa [fPos] using hW
      · simp [fPos, hj]
    have hfNeg : ∀ j, fNeg j ∈ unitary _ := fun j ↦ by
      by_cases hj : j = j₁
      · subst hj; obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hW
        simpa [fNeg] using Unitary.mem_iff.mpr ⟨by simpa using h1, by simpa using h2⟩
      · simp [fNeg, hj]
    have hg : ∀ j, g j ∈ unitary _ := fun j ↦ by
      by_cases hj : j = j₁; · subst hj; simpa [g] using hV
      · simp [g, hj]
    have heq : singleDiagKronBilin j₁ W V =
        (2⁻¹ : ℂ) • (diagKron fPos g - diagKron fNeg g) := by
      ext u v; change diagKron (Pi.single j₁ W) (Pi.single j₁ V) u v = _
      simp only [CStarMatrix.smul_apply, CStarMatrix.sub_apply, diagKron_apply, smul_eq_mul]
      by_cases huv : u.1 = v.1
      · simp only [huv, ↓reduceIte]
        by_cases hj : v.1 = j₁
        · subst hj
          simp only [Pi.single_eq_same, fPos, fNeg, g, Function.update_self, CStarMatrix.neg_apply]
          ring
        · simp [Pi.single_eq_of_ne hj, fPos, fNeg, g, Function.update_of_ne hj]
      · simp [huv]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span (diagKron_mem_unitaryNormalizer fPos g hfPos hg))
      (Submodule.subset_span (diagKron_mem_unitaryNormalizer fNeg g hfNeg hg)))
  have hsingle_all : ∀ (j₁ : Fin k) (Y : CStarMatrix (Fin p) (Fin p) ℂ)
      (Z : CStarMatrix (Fin d) (Fin d) ℂ),
      singleDiagKronBilin j₁ Y Z ∈ Submodule.span ℂ (unitaryNormalizer B₀) := fun j₁ Y Z ↦ by
    have hY : Y ∈ Submodule.span ℂ (unitary (CStarMatrix (Fin p) (Fin p) ℂ) : Set _) := by
      rw [CStarAlgebra.span_unitary]; trivial
    have hZ : Z ∈ Submodule.span ℂ (unitary (CStarMatrix (Fin d) (Fin d) ℂ) : Set _) := by
      rw [CStarAlgebra.span_unitary]; trivial
    exact Submodule.span_induction
      (p := fun Y' _ ↦ singleDiagKronBilin j₁ Y' Z ∈ Submodule.span ℂ (unitaryNormalizer B₀))
      (fun W hW ↦ Submodule.span_induction
        (p := fun Z' _ ↦ singleDiagKronBilin j₁ W Z' ∈ Submodule.span ℂ (unitaryNormalizer B₀))
        (fun V hV ↦ hsingle_unit j₁ W hW V hV) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun c _ _ hZ' ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hZ') hZ)
      (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ hY' ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hY') hY
  have hbasis_diag : ∀ (j₁ : Fin k) (r₁ r₂ : Fin p) (a₁ a₂ : Fin d),
      CStarMatrix.stdBasis (j₁, r₁, a₁) (j₁, r₂, a₂) ∈ Submodule.span ℂ (unitaryNormalizer B₀) :=
    fun j₁ r₁ r₂ a₁ a₂ ↦ by
      have heq : CStarMatrix.stdBasis (j₁, r₁, a₁) (j₁, r₂, a₂) =
          singleDiagKronBilin j₁ (CStarMatrix.stdBasis r₁ r₂) (CStarMatrix.stdBasis a₁ a₂) := by
        ext ⟨j, r, a⟩ ⟨j', r', a'⟩; rw [CStarMatrix.stdBasis_apply]
        change _ = diagKron (Pi.single j₁ (CStarMatrix.stdBasis r₁ r₂))
          (Pi.single j₁ (CStarMatrix.stdBasis a₁ a₂)) (j, r, a) (j', r', a')
        rw [diagKron_apply]; by_cases hj : j = j'
        · subst hj; by_cases hj1 : j = j₁
          · subst hj1; simp only [↓reduceIte, Pi.single_eq_same, CStarMatrix.stdBasis_apply]
            by_cases hr1 : r₁ = r <;> by_cases hr2 : r₂ = r' <;>
              by_cases ha1 : a₁ = a <;> by_cases ha2 : a₂ = a' <;>
              simp [Prod.ext_iff, hr1, hr2, ha1, ha2]
          · simp [Ne.symm hj1]
        · simp only [hj, ↓reduceIte, Prod.ext_iff]
          have hfalse : ¬ ((j₁ = j ∧ r₁ = r ∧ a₁ = a) ∧ (j₁ = j' ∧ r₂ = r' ∧ a₂ = a')) := by
            rintro ⟨⟨rfl, _⟩, ⟨hjj', _⟩⟩; exact hj hjj'
          simp [hfalse]
      rw [heq]; exact hsingle_all j₁ _ _
  have hbasis_all : ∀ u v : Idx,
      CStarMatrix.stdBasis u v ∈ Submodule.span ℂ (unitaryNormalizer B₀) := by
    rintro ⟨j₁, r₁, a₁⟩ ⟨j₂, r₂, a₂⟩; rw [← stdBasis_mul_swapBlockMat j₁ j₂ r₁ r₂ a₁ a₂]
    exact mul_mem_span_of_mul_closed (fun _ hx _ hy ↦ mul_mem_unitaryNormalizer hx hy)
      (hbasis_diag j₁ r₁ r₂ a₁ a₂) (swapBlockMat_mem_unitaryNormalizer j₁ j₂)
  intro M; rw [CStarMatrix.matrix_eq_sum_stdBasis M]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦
    Submodule.smul_mem _ _ (hbasis_all u v)
@[simps] private def constBratteliProdEquiv {k d₀ p₀ : ℕ} {d p : Fin k → ℕ}
    (hd_eq : ∀ j, d j = d₀) (hp_eq : ∀ j, p j = p₀) :
    BratteliIdx p d ≃ Fin k × Fin p₀ × Fin d₀ where
  toFun s := (s.1.1, Fin.cast (hp_eq s.1.1) s.1.2, Fin.cast (hd_eq s.1.1) s.2)
  invFun u := ⟨⟨u.1, Fin.cast (hp_eq u.1).symm u.2.1⟩, Fin.cast (hd_eq u.1).symm u.2.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl
private lemma map_unifBlockRange_eq_rawBlockDiagRange {k d₀ p₀ : ℕ} {d p : Fin k → ℕ}
    (hd_eq : ∀ j, d j = d₀) (hp_eq : ∀ j, p j = p₀) :
    ((unifBlockHom k p₀ d₀).range).map
      (CStarMatrix.reindexₐ ℂ ℂ (constBratteliProdEquiv hd_eq hp_eq).symm).toStarAlgHom =
      (rawBlockDiagHom d p).range := by
  let e := constBratteliProdEquiv hd_eq hp_eq
  have hpointwise : ∀ x : Fin k → CStarMatrix (Fin d₀) (Fin d₀) ℂ,
      (CStarMatrix.reindexₐ ℂ ℂ e.symm) (unifBlockHom k p₀ d₀ x) =
        rawBlockDiagHom d p (fun j ↦ CStarMatrix.reindexₐ ℂ ℂ (finCongr (hd_eq j)).symm (x j)) :=
    fun x ↦ by
      ext ⟨⟨j₁, r₁⟩, a₁⟩ ⟨⟨j₂, r₂⟩, a₂⟩
      change diagKron 1 x (e ⟨⟨j₁, r₁⟩, a₁⟩) (e ⟨⟨j₂, r₂⟩, a₂⟩) =
        Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin (p j)) ↦
          CStarMatrix.ofMatrix.symm (CStarMatrix.reindexₐ ℂ ℂ (finCongr (hd_eq q.1)).symm (x q.1)))
          ⟨⟨j₁, r₁⟩, a₁⟩ ⟨⟨j₂, r₂⟩, a₂⟩
      simp only [diagKron_apply, e, constBratteliProdEquiv_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        by_cases hr : r₁ = r₂
        · subst hr
          rw [Matrix.blockDiagonal'_apply_eq]
          simp only [↓reduceIte, Pi.one_apply, CStarMatrix.one_apply_eq, one_mul]; rfl
        · have hne_q : (⟨j₁, r₁⟩ : Σ j : Fin k, Fin (p j)) ≠ ⟨j₁, r₂⟩ :=
            fun h ↦ hr (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
          have hne_r : Fin.cast (hp_eq j₁) r₁ ≠ Fin.cast (hp_eq j₁) r₂ :=
            fun h ↦ hr (Fin.ext (by simpa using congrArg Fin.val h))
          rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne_q]
          simp only [↓reduceIte, Pi.one_apply, CStarMatrix.one_apply_ne hne_r, zero_mul]
      · have hne_q : (⟨j₁, r₁⟩ : Σ j : Fin k, Fin (p j)) ≠ ⟨j₂, r₂⟩ :=
          fun h ↦ hj (congrArg Sigma.fst h)
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne_q]; simp [hj]
  ext Y; simp only [StarSubalgebra.mem_map]; refine ⟨?_, ?_⟩
  · rintro ⟨Z, hZ, rfl⟩; obtain ⟨x, rfl⟩ : ∃ x, unifBlockHom k p₀ d₀ x = Z := hZ
    exact ⟨_, (hpointwise x).symm⟩
  · intro hY; obtain ⟨y, rfl⟩ : ∃ y, rawBlockDiagHom d p y = Y := hY
    let x : Fin k → CStarMatrix (Fin d₀) (Fin d₀) ℂ :=
      fun j ↦ CStarMatrix.reindexₐ ℂ ℂ (finCongr (hd_eq j)) (y j)
    exact ⟨unifBlockHom k p₀ d₀ x, ⟨x, rfl⟩, hpointwise x⟩

/-- Every block-diagonal subalgebra $\bigoplus_{j=1}^k (\mathrm{M}_{d_j}(\mathbb{C}) \otimes
\mathbb{I}_{p_j}) \subseteq \mathrm{M}_n(\mathbb{C})$ with constant block dimensions
$d_1 = \cdots = d_k$ and constant multiplicities $p_1 = \cdots = p_k$ is unitarily regular. -/
theorem isUnitaryRegular_blockDiagSubalgebra_of_const {k n : ℕ} {d p : Fin k → ℕ}
    (hn : ∑ j : Fin k, d j * p j = n) (hd_eq : ∀ i j : Fin k, d i = d j)
    (hp_eq : ∀ i j : Fin k, p i = p j) :
    IsUnitaryRegular (blockDiagSubalgebra d p hn) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hn; subst hn
    rw [isUnitaryRegular_iff_span_unitaryNormalizer_eq_top, Submodule.eq_top_iff']
    intro M; rw [show M = 0 from CStarMatrix.ext fun i _ ↦ i.elim0]; exact Submodule.zero_mem _
  · let j₀ : Fin k := ⟨0, hk⟩
    have hd₀ : ∀ j, d j = d j₀ := fun j ↦ hd_eq j j₀
    have hp₀ : ∀ j, p j = p j₀ := fun j ↦ hp_eq j j₀
    rw [← map_rawBlockDiagHom_range_eq d p hn, isUnitaryRegular_map_starAlgEquiv_iff,
      ← map_unifBlockRange_eq_rawBlockDiagRange hd₀ hp₀, isUnitaryRegular_map_starAlgEquiv_iff]
    exact isUnitaryRegular_unifBlockRange k (p j₀) (d j₀)
/-- The uniform block-diagonal subalgebra
$\Delta_{d, p, k} = \bigoplus_{j=1}^k (\mathrm{M}_d(\mathbb{C}) \otimes \mathbb{I}_p) \subseteq
\mathrm{M}_n(\mathbb{C})$ is unitarily regular whenever $d p k = n$. -/
theorem isUnitaryRegular_deltaSubalgebra {d p k n : ℕ} (hn : d * p * k = n) :
    IsUnitaryRegular (deltaSubalgebra d p k n hn) := by
  rw [deltaSubalgebra_def]
  exact isUnitaryRegular_blockDiagSubalgebra_of_const _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
end UniformUnitaryRegular
/-! ### Dimension Obstruction to Unitary Regularity -/
section DimensionObstruction

private lemma center_cstarMatrix_eq_smul_one {d : ℕ} (hd : 0 < d)
    {M : CStarMatrix (Fin d) (Fin d) ℂ}
    (hcomm : ∀ X : CStarMatrix (Fin d) (Fin d) ℂ, M * X = X * M) :
    ∃ c : ℂ, M = c • 1 := by
  let a₀ : Fin d := ⟨0, hd⟩; refine ⟨M a₀ a₀, ?_⟩; ext a b
  by_cases hab : a = b
  · subst hab
    have h1 := congrFun (congrFun (hcomm (CStarMatrix.stdBasis a a₀)) a) a₀
    simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply] at h1
    rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca.symm])
        (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single a₀ (fun c _ hc0 ↦ by simp [hc0.symm])
        (fun h ↦ absurd (Finset.mem_univ a₀) h)] at h1
    simp only [and_self, ↓reduceIte, mul_one, one_mul] at h1; simp [CStarMatrix.one_apply_eq, h1]
  · have h1 := congrFun (congrFun (hcomm (CStarMatrix.stdBasis b b)) a) b
    simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply] at h1
    rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [hcb.symm])
        (fun h ↦ absurd (Finset.mem_univ b) h),
      Finset.sum_eq_zero (fun c _ ↦ by
        split_ifs with h <;> [exact absurd h.1.symm hab; simp])] at h1
    simp only [and_self, ↓reduceIte, mul_one] at h1; simp [CStarMatrix.one_apply_ne hab, h1]
private lemma central_proj_coords_zero_or_one {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n)
    {P : CStarMatrix (Fin n) (Fin n) ℂ} (hPB : P ∈ blockDiagSubalgebra d p hn)
    (hP : IsStarProjection P) (hcomm : ∀ X ∈ blockDiagSubalgebra d p hn, P * X = X * P) :
    ∃ y : CStarMatrix.MultiMatrixCStar d,
      blockDiagHom d p hn y = P ∧ ∀ j : Fin k, y j = 0 ∨ y j = 1 := by
  have hinj := injective_blockDiagHom hp hn
  obtain ⟨y, hy⟩ := mem_blockDiagSubalgebra_iff.mp hPB
  have hy_idem : y * y = y := hinj (by rw [map_mul, hy, hP.isIdempotentElem.eq])
  refine ⟨y, hy, fun j ↦ ?_⟩
  obtain ⟨α, hα⟩ := center_cstarMatrix_eq_smul_one (hd j) fun X ↦ by
    have hc : y * CStarMatrix.piSingleNonUnitalStarAlgHom d j X =
        CStarMatrix.piSingleNonUnitalStarAlgHom d j X * y := hinj (by
      rw [map_mul, map_mul, hy]
      exact hcomm _ ⟨CStarMatrix.piSingleNonUnitalStarAlgHom d j X, rfl⟩)
    simpa [Pi.mul_apply, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same] using congrFun hc j
  have : Nonempty (Fin (d j)) := ⟨⟨0, hd j⟩⟩
  have hidem_j : y j * y j = y j := congrFun hy_idem j
  rw [hα, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul] at hidem_j
  have hsub : (α * α - α) • (1 : CStarMatrix (Fin (d j)) (Fin (d j)) ℂ) = 0 := by
    rw [sub_smul, hidem_j, sub_self]
  have hzero : α * (α - 1) = 0 := by
    have h1 : α * α - α = 0 := (smul_eq_zero.mp hsub).resolve_right one_ne_zero
    linear_combination h1
  rcases mul_eq_zero.mp hzero with rfl | hα1
  · left; simp [hα]
  · right; rw [sub_eq_zero.mp hα1, one_smul] at hα; exact hα
private lemma unitary_conj_centralProj_data {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n)
    {u : CStarMatrix (Fin n) (Fin n) ℂ}
    (hu : u ∈ unitaryNormalizer (blockDiagSubalgebra d p hn)) (b : Fin k) :
    ∃ y : CStarMatrix.MultiMatrixCStar d,
      blockDiagHom d p hn y = u * blockCentralProj d p hn b * star u ∧
      (∀ j : Fin k, y j = 0 ∨ y j = 1) ∧
      (CStarMatrix.ofMatrix.symm (u * blockCentralProj d p hn b * star u)).trace =
        ((d b * p b : ℕ) : ℂ) := by
  let B := blockDiagSubalgebra d p hn; let z := blockCentralProj d p hn
  rw [unitaryNormalizer_eq_unitary_inter_normalizer] at hu
  obtain ⟨hu_unit, hu_norm⟩ := hu
  obtain ⟨hu_left, hu_right⟩ := Unitary.mem_iff.mp hu_unit
  have hzb_proj := isStarProjection_blockCentralProj d p hn b
  have hw_proj : IsStarProjection (u * z b * star u) :=
    ⟨by rw [IsIdempotentElem]
        calc (u * z b * star u) * (u * z b * star u)
            = u * z b * (star u * u) * z b * star u := by simp only [mul_assoc]
          _ = u * (z b * z b) * star u := by rw [hu_left, mul_one]; simp only [mul_assoc]
          _ = u * z b * star u := by rw [hzb_proj.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, star_mul, star_mul, star_star, hzb_proj.isSelfAdjoint.star_eq,
          mul_assoc]⟩
  have hw_comm : ∀ X ∈ B, (u * z b * star u) * X = X * (u * z b * star u) := fun X hX ↦ by
    have hcomm := mul_comm_blockCentralProj d p hn b (hu_norm.2 X hX)
    calc (u * z b * star u) * X
        = u * (z b * (star u * X * u)) * star u := by
          calc (u * z b * star u) * X = u * z b * star u * (X * (u * star u)) := by
                rw [hu_right, mul_one]
            _ = u * (z b * (star u * X * u)) * star u := by simp only [mul_assoc]
      _ = u * ((star u * X * u) * z b) * star u := by rw [hcomm]
      _ = (u * star u) * X * (u * z b * star u) := by simp only [mul_assoc]
      _ = X * (u * z b * star u) := by rw [hu_right, one_mul]
  obtain ⟨y, hy, hy01⟩ := central_proj_coords_zero_or_one hd hp hn
    (hu_norm.1 (z b) (mem_blockDiagSubalgebra_blockCentralProj d p hn b)) hw_proj hw_comm
  have htr : (CStarMatrix.ofMatrix.symm (u * z b * star u)).trace = ((d b * p b : ℕ) : ℂ) := by
    have hm : CStarMatrix.ofMatrix.symm (u * z b * star u) =
        CStarMatrix.ofMatrix.symm u * CStarMatrix.ofMatrix.symm (z b) *
          (CStarMatrix.ofMatrix.symm u)ᴴ := rfl
    rw [hm, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show (CStarMatrix.ofMatrix.symm u)ᴴ * CStarMatrix.ofMatrix.symm u = 1 from
        congrArg CStarMatrix.ofMatrix.symm hu_left, Matrix.one_mul, trace_blockCentralProj]
  exact ⟨y, hy, hy01, htr⟩
private lemma exists_blockCentralProj_conj_of_mem_unitaryNormalizer {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n)
    {u : CStarMatrix (Fin n) (Fin n) ℂ}
    (hu : u ∈ unitaryNormalizer (blockDiagSubalgebra d p hn)) (b : Fin k) :
    ∃ c : Fin k, u * blockCentralProj d p hn b * star u = blockCentralProj d p hn c ∧
      d b * p b = d c * p c := by
  classical
  let z := blockCentralProj d p hn
  obtain ⟨hu_unit, hu_norm⟩ :=
    (unitaryNormalizer_eq_unitary_inter_normalizer (blockDiagSubalgebra d p hn) ▸ hu)
  obtain ⟨hu_left, hu_right⟩ := Unitary.mem_iff.mp hu_unit
  have hinj := injective_blockDiagHom hp hn
  obtain ⟨y, hy, hy01, htr_w⟩ := unitary_conj_centralProj_data hd hp hn hu b
  let w := u * z b * star u
  have hw_ne : w ≠ 0 := ne_zero_of_trace_ne_zero <| by
    rw [htr_w]; exact Nat.cast_ne_zero.mpr (Nat.mul_pos (hd b) (hp b)).ne'
  obtain ⟨c, hc1⟩ : ∃ c : Fin k, y c = 1 := by
    by_contra hall; push Not at hall
    have hy0 : y = 0 := funext fun j ↦ (hy01 j).resolve_right (hall j)
    exact hw_ne (by change u * z b * star u = 0; rw [← hy, hy0, map_zero])
  have hzc_w : z c * w = z c := by
    dsimp [z, w]; rw [blockCentralProj_def, ← hy, ← map_mul]; congr 1; ext j
    by_cases hjc : j = c
    · subst hjc; simp [Pi.mul_apply, hc1]
    · simp [Pi.mul_apply, Pi.single_eq_of_ne hjc]
  have hsu : star u ∈ unitaryNormalizer (blockDiagSubalgebra d p hn) := by
    rw [unitaryNormalizer_eq_unitary_inter_normalizer]
    exact ⟨Unitary.mem_iff.mpr ⟨by simpa using hu_right, by simpa using hu_left⟩,
      by simpa using hu_norm.2, by simpa using hu_norm.1⟩
  obtain ⟨r, hr, hr01, htr_q⟩ := unitary_conj_centralProj_data hd hp hn hsu c
  rw [star_star] at hr htr_q; let q := star u * z c * u
  have hqz : q * z b = q := by
    dsimp [q]
    calc (star u * z c * u) * z b
        = star u * z c * (u * z b * (star u * u)) := by rw [hu_left, mul_one]; simp [mul_assoc]
      _ = star u * (z c * w) * u := by simp [w, mul_assoc]
      _ = star u * z c * u := by rw [hzc_w]
  have hr_supp : r * Pi.single b 1 = r :=
    hinj (by rw [map_mul, hr, ← blockCentralProj_def]; exact hqz)
  have hr_other : ∀ j ≠ b, r j = 0 := fun j hjb ↦ by
    simpa [Pi.mul_apply, Pi.single_eq_of_ne hjb] using (congrFun hr_supp j).symm
  have hq_ne : q ≠ 0 := ne_zero_of_trace_ne_zero <| by
    rw [htr_q]; exact Nat.cast_ne_zero.mpr (Nat.mul_pos (hd c) (hp c)).ne'
  have hrb1 : r b = 1 := (hr01 b).resolve_left fun hrb0 ↦ hq_ne <| by
    have hr0 : r = 0 := funext fun j ↦ by
      by_cases hjb : j = b
      · subst hjb; exact hrb0
      · exact hr_other j hjb
    change star u * z c * u = 0; rw [← hr, hr0, map_zero]
  have hq_eq_zb : q = z b := by
    dsimp [q, z]; rw [← hr, blockCentralProj_def]; congr 1; ext j
    by_cases hjb : j = b
    · subst hjb; simp [hrb1]
    · rw [hr_other j hjb, Pi.single_eq_of_ne hjb]
  have hw_eq_zc : w = z c := by
    dsimp [w]; rw [← hq_eq_zb]; dsimp [q]
    calc u * (star u * z c * u) * star u
        = (u * star u) * z c * (u * star u) := by simp only [mul_assoc]
      _ = z c := by rw [hu_right, one_mul, mul_one]
  refine ⟨c, hw_eq_zc, Nat.cast_injective (R := ℂ) ?_⟩
  have htr_w' : (CStarMatrix.ofMatrix.symm w).trace = ((d b * p b : ℕ) : ℂ) := htr_w
  rw [← htr_w', hw_eq_zc, trace_blockCentralProj]
private lemma not_isUnitaryRegular_of_eq_mult_of_ne_dim {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n)
    (hp_eq : ∀ i j, p i = p j) {a b : Fin k} (hd_ne : d a ≠ d b) :
    ¬ IsUnitaryRegular (blockDiagSubalgebra d p hn) := by
  intro hureg
  let B := blockDiagSubalgebra d p hn; let z := blockCentralProj d p hn
  have hspan := (isUnitaryRegular_iff_span_unitaryNormalizer_eq_top B).mp hureg
  have horth_unit : ∀ u ∈ unitaryNormalizer B, z a * u * z b = 0 := fun u hu ↦ by
    obtain ⟨c, hconj, hprod⟩ := exists_blockCentralProj_conj_of_mem_unitaryNormalizer hd hp hn hu b
    rw [hp_eq c b] at hprod
    have hdc : d b = d c := Nat.eq_of_mul_eq_mul_right (hp b) hprod
    have hac : a ≠ c := fun h ↦ hd_ne (h ▸ hdc.symm)
    obtain ⟨hu_unit, _⟩ := (Set.mem_inter_iff _ _ _).mp
      (unitaryNormalizer_eq_unitary_inter_normalizer B ▸ hu)
    have huzb : u * z b = z c * u := by
      calc u * z b = u * z b * (star u * u) := by rw [(Unitary.mem_iff.mp hu_unit).1, mul_one]
        _ = (u * z b * star u) * u := by simp only [mul_assoc]
        _ = z c * u := by rw [hconj]
    calc z a * u * z b = z a * (u * z b) := by rw [mul_assoc]
      _ = (z a * z c) * u := by rw [huzb, mul_assoc]
      _ = 0 := by rw [blockCentralProj_mul_of_ne d p hn hac, zero_mul]
  exact orth_blockCentralProj_span_false hd hp hn hspan a b horth_unit
/-- If $d_a \neq d_b$ for some indices $a, b$ and $d_j > 0$, $p > 0$, then
$\bigoplus_{j=1}^k (\mathrm{M}_{d_j}(\mathbb{C}) \otimes \mathbb{I}_p) \subseteq
\mathrm{M}_n(\mathbb{C})$ is not unitarily regular. -/
theorem not_isUnitaryRegular_blockDiagSubalgebra_of_ne_dim {k n : ℕ} {d : Fin k → ℕ} {p : ℕ}
    (hd : ∀ j, 0 < d j) (hp : 0 < p) (hn : ∑ j, d j * p = n) {a b : Fin k} (hd_ne : d a ≠ d b) :
    ¬ IsUnitaryRegular (blockDiagSubalgebra d (fun _ ↦ p) hn) :=
  not_isUnitaryRegular_of_eq_mult_of_ne_dim hd (fun _ ↦ hp) hn (fun _ _ ↦ rfl) hd_ne
end DimensionObstruction
/-! ### Multiplicity Obstruction to Regularity -/
section MultiplicityObstruction

private lemma exists_single_isStarProjection_of_central_mul {k n : ℕ} {d p : Fin k → ℕ}
    (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n) (j : Fin k)
    {P : CStarMatrix (Fin n) (Fin n) ℂ} (hPB : P ∈ blockDiagSubalgebra d p hn)
    (hP : IsStarProjection P) (hzP : blockCentralProj d p hn j * P = P) :
    ∃ Q : CStarMatrix (Fin (d j)) (Fin (d j)) ℂ,
      IsStarProjection Q ∧
        P = blockDiagHom d p hn (CStarMatrix.piSingleNonUnitalStarAlgHom d j Q) := by
  have hinj := injective_blockDiagHom hp hn
  obtain ⟨x, rfl⟩ := mem_blockDiagSubalgebra_iff.mp hPB
  have hx_supp : Pi.single j 1 * x = x := hinj (by rw [map_mul, ← blockCentralProj_def, hzP])
  have hx_idem : x * x = x := hinj (by rw [map_mul, hP.isIdempotentElem.eq])
  have hx_sa : star x = x := hinj (by rw [map_star, hP.isSelfAdjoint.star_eq])
  refine ⟨x j, ⟨congrFun hx_idem j, congrFun hx_sa j⟩, congrArg (blockDiagHom d p hn) ?_⟩
  ext i; by_cases hij : i = j
  · subst hij; simp [CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same]
  · have hi0 : x i = 0 := by
      simpa [Pi.mul_apply, Pi.single_eq_of_ne hij] using (congrFun hx_supp i).symm
    rw [hi0, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hij]
private noncomputable def isomCornerHom {k n q : ℕ} {d p : Fin k → ℕ}
    (hn : ∑ i, d i * p i = n) (j : Fin k)
    (W : Matrix (Fin (d j)) (Fin q) ℂ) (hW_left : Wᴴ * W = 1) :
    CStarMatrix (Fin q) (Fin q) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
  ((blockDiagHom d p hn).toNonUnitalStarAlgHom.comp
    (CStarMatrix.piSingleNonUnitalStarAlgHom d j)).comp
    { toFun := fun X ↦ CStarMatrix.ofMatrix (W * CStarMatrix.ofMatrix.symm X * Wᴴ)
      map_smul' := fun c X ↦ CStarMatrix.ofMatrix.symm.injective <| by
        change W * (c • CStarMatrix.ofMatrix.symm X) * Wᴴ =
          c • (W * CStarMatrix.ofMatrix.symm X * Wᴴ)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      map_zero' := CStarMatrix.ofMatrix.symm.injective <| by
        change W * (0 : Matrix (Fin q) (Fin q) ℂ) * Wᴴ = 0; rw [Matrix.mul_zero, Matrix.zero_mul]
      map_add' := fun X₁ X₂ ↦ CStarMatrix.ofMatrix.symm.injective <| by
        change W * (CStarMatrix.ofMatrix.symm X₁ + CStarMatrix.ofMatrix.symm X₂) * Wᴴ =
          W * CStarMatrix.ofMatrix.symm X₁ * Wᴴ + W * CStarMatrix.ofMatrix.symm X₂ * Wᴴ
        rw [Matrix.mul_add, Matrix.add_mul]
      map_mul' := fun X₁ X₂ ↦ CStarMatrix.ofMatrix.symm.injective <| by
        let M₁ := CStarMatrix.ofMatrix.symm X₁; let M₂ := CStarMatrix.ofMatrix.symm X₂
        change W * (M₁ * M₂) * Wᴴ = (W * M₁ * Wᴴ) * (W * M₂ * Wᴴ)
        calc W * (M₁ * M₂) * Wᴴ = W * (M₁ * 1 * M₂) * Wᴴ := by rw [Matrix.mul_one]
          _ = W * (M₁ * (Wᴴ * W) * M₂) * Wᴴ := by rw [hW_left]
          _ = (W * M₁ * Wᴴ) * (W * M₂ * Wᴴ) := by simp only [Matrix.mul_assoc]
      map_star' := fun X ↦ CStarMatrix.ofMatrix.symm.injective <| by
        change W * (CStarMatrix.ofMatrix.symm X)ᴴ * Wᴴ = (W * CStarMatrix.ofMatrix.symm X * Wᴴ)ᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] }
private lemma isomCornerHom_mem {k n q : ℕ} {d p : Fin k → ℕ}
    (hn : ∑ i, d i * p i = n) (j : Fin k) (W : Matrix (Fin (d j)) (Fin q) ℂ)
    (hW_left : Wᴴ * W = 1) (X : CStarMatrix (Fin q) (Fin q) ℂ) :
    isomCornerHom hn j W hW_left X ∈ blockDiagSubalgebra d p hn := ⟨_, rfl⟩
private lemma isomCornerHom_one {k n q : ℕ} {d p : Fin k → ℕ}
    (hn : ∑ i, d i * p i = n) (j : Fin k) {Q : CStarMatrix (Fin (d j)) (Fin (d j)) ℂ}
    (W : Matrix (Fin (d j)) (Fin q) ℂ) (hW_left : Wᴴ * W = 1)
    (hW_right : W * Wᴴ = CStarMatrix.ofMatrix.symm Q) :
    isomCornerHom hn j W hW_left 1 =
      blockDiagHom d p hn (CStarMatrix.piSingleNonUnitalStarAlgHom d j Q) := by
  change blockDiagHom d p hn (CStarMatrix.piSingleNonUnitalStarAlgHom d j
    (CStarMatrix.ofMatrix (W * CStarMatrix.ofMatrix.symm
      (1 : CStarMatrix (Fin q) (Fin q) ℂ) * Wᴴ))) = _
  congr 2; refine CStarMatrix.ofMatrix.symm.injective ?_
  change W * (1 : Matrix (Fin q) (Fin q) ℂ) * Wᴴ = CStarMatrix.ofMatrix.symm Q
  rw [Matrix.mul_one, hW_right]
private lemma isomCornerHom_injective {k n q : ℕ} {d p : Fin k → ℕ}
    (hp : ∀ i, 0 < p i) (hn : ∑ i, d i * p i = n) (j : Fin k)
    (W : Matrix (Fin (d j)) (Fin q) ℂ) (hW_left : Wᴴ * W = 1) :
    Function.Injective (isomCornerHom hn j W hW_left) := fun X₁ X₂ h12 ↦ by
  have hmat : W * CStarMatrix.ofMatrix.symm X₁ * Wᴴ = W * CStarMatrix.ofMatrix.symm X₂ * Wᴴ := by
    have hbd := (injective_blockDiagHom hp hn) h12
    simpa [isomCornerHom, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same] using
      congrArg CStarMatrix.ofMatrix.symm (congrFun hbd j)
  apply CStarMatrix.ofMatrix.symm.injective
  calc CStarMatrix.ofMatrix.symm X₁
      = (Wᴴ * W) * CStarMatrix.ofMatrix.symm X₁ * (Wᴴ * W) := by
        rw [hW_left, Matrix.one_mul, Matrix.mul_one]
    _ = Wᴴ * (W * CStarMatrix.ofMatrix.symm X₁ * Wᴴ) * W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * (W * CStarMatrix.ofMatrix.symm X₂ * Wᴴ) * W := by rw [hmat]
    _ = (Wᴴ * W) * CStarMatrix.ofMatrix.symm X₂ * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    _ = CStarMatrix.ofMatrix.symm X₂ := by rw [hW_left, Matrix.one_mul, Matrix.mul_one]
private noncomputable def isomCornerCompress {k n q : ℕ} {d p : Fin k → ℕ}
    (hp : ∀ i, 0 < p i) (hn : ∑ i, d i * p i = n) (j : Fin k) (W : Matrix (Fin (d j)) (Fin q) ℂ)
    (Y : CStarMatrix (Fin n) (Fin n) ℂ) (hYB : Y ∈ blockDiagSubalgebra d p hn) :
    CStarMatrix (Fin q) (Fin q) ℂ :=
  CStarMatrix.ofMatrix
    (Wᴴ * CStarMatrix.ofMatrix.symm ((blockDiagEquiv d p hp hn).symm ⟨Y, hYB⟩ j) * W)
private lemma isomCornerHom_compress {k n q : ℕ} {d p : Fin k → ℕ}
    (hp : ∀ i, 0 < p i) (hn : ∑ i, d i * p i = n) (j : Fin k)
    {Q : CStarMatrix (Fin (d j)) (Fin (d j)) ℂ}
    (W : Matrix (Fin (d j)) (Fin q) ℂ) (hW_left : Wᴴ * W = 1)
    (hW_right : W * Wᴴ = CStarMatrix.ofMatrix.symm Q)
    (Y : CStarMatrix (Fin n) (Fin n) ℂ) (hYB : Y ∈ blockDiagSubalgebra d p hn)
    (hcorner : isomCornerHom hn j W hW_left 1 * Y * isomCornerHom hn j W hW_left 1 = Y) :
    isomCornerHom hn j W hW_left (isomCornerCompress hp hn j W Y hYB) = Y := by
  let y := (blockDiagEquiv d p hp hn).symm ⟨Y, hYB⟩
  have hy_val : blockDiagHom d p hn y = Y := by
    rw [← coe_blockDiagEquiv_apply d p hp hn y, (blockDiagEquiv d p hp hn).apply_symm_apply]
  rw [isomCornerHom_one hn j W hW_left hW_right, ← hy_val] at hcorner
  have hy_eq : CStarMatrix.piSingleNonUnitalStarAlgHom d j Q * y *
      CStarMatrix.piSingleNonUnitalStarAlgHom d j Q = y :=
    (injective_blockDiagHom hp hn) (by rw [map_mul, map_mul, hcorner])
  refine Eq.trans ?_ hy_val
  change blockDiagHom d p hn (CStarMatrix.piSingleNonUnitalStarAlgHom d j
    (CStarMatrix.ofMatrix (W * (Wᴴ * CStarMatrix.ofMatrix.symm (y j) * W) * Wᴴ))) =
    blockDiagHom d p hn y
  congr 1; refine funext fun i ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same]
    have hij_eq := congrFun hy_eq i
    simp only [Pi.mul_apply, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same] at hij_eq
    apply CStarMatrix.ofMatrix.symm.injective
    calc W * (Wᴴ * CStarMatrix.ofMatrix.symm (y i) * W) * Wᴴ
        = (W * Wᴴ) * CStarMatrix.ofMatrix.symm (y i) * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = CStarMatrix.ofMatrix.symm (Q * y i * Q) := by rw [hW_right]; rfl
      _ = CStarMatrix.ofMatrix.symm (y i) := congrArg CStarMatrix.ofMatrix.symm hij_eq
  · rw [CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hij]
    simpa [Pi.mul_apply, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hij] using
      congrFun hy_eq i

/-- If $p_a \neq p_b$ for some indices $a, b$ and $d_j > 0$, $p_j > 0$, then
$\bigoplus_{j=1}^k (\mathrm{M}_{d_j}(\mathbb{C}) \otimes \mathbb{I}_{p_j}) \subseteq
\mathrm{M}_n(\mathbb{C})$ is not regular. -/
theorem not_isRegular_blockDiagSubalgebra_of_ne_mult_gen {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n) {a b : Fin k}
    (hp_ne : p a ≠ p b) :
    ¬ IsRegular (blockDiagSubalgebra d p hn) := by
  classical
  intro hreg
  let B := blockDiagSubalgebra d p hn; let z := blockCentralProj d p hn
  have hzb_zero : ∀ v ∈ groupoidNormalizer B, z b * v * z a = 0 := fun v hv ↦ by
    let w := z b * v * z a
    have hza_proj := isStarProjection_blockCentralProj d p hn a
    have hzb_proj := isStarProjection_blockCentralProj d p hn b
    have hw : w ∈ groupoidNormalizer B :=
      mul_center_mem_groupoidNormalizer hv
        (mem_blockDiagSubalgebra_blockCentralProj d p hn a)
        (mem_blockDiagSubalgebra_blockCentralProj d p hn b) hza_proj hzb_proj
        (fun X hX ↦ mul_comm_blockCentralProj d p hn a hX)
        (fun X hX ↦ mul_comm_blockCentralProj d p hn b hX)
    have hza_starw : z a * star w = star w := by
      dsimp [w]
      rw [star_mul, star_mul, hza_proj.isSelfAdjoint.star_eq, hzb_proj.isSelfAdjoint.star_eq,
        ← mul_assoc (z a), ← mul_assoc (z a), hza_proj.isIdempotentElem.eq, mul_assoc]
    have hzb_w : z b * w = w := by
      dsimp [w]; rw [← mul_assoc, ← mul_assoc, hzb_proj.isIdempotentElem.eq]
    obtain ⟨Q_a, hQa, hinit⟩ := exists_single_isStarProjection_of_central_mul hp hn a
      (star_mul_self_mem_of_mem_groupoidNormalizer hw)
      (isStarProjection_star_mul_self_of_partialIsometry hw.2) (by rw [← mul_assoc, hza_starw])
    obtain ⟨R_b, hRb, hfin⟩ := exists_single_isStarProjection_of_central_mul hp hn b
      (mul_star_self_mem_of_mem_groupoidNormalizer hw)
      (isStarProjection_mul_star_self_of_partialIsometry hw.2) (by rw [← mul_assoc, hzb_w])
    obtain ⟨q, W_a, _, hWa_left, hWa_right, htr_Qa⟩ :=
      StarProjection.exists_isometry_decomp_of_isStarProjection_complex
        (CStarMatrix.ofMatrix.symm Q_a) hQa
    obtain ⟨r, W_b, _, hWb_left, hWb_right, htr_Rb⟩ :=
      StarProjection.exists_isometry_decomp_of_isStarProjection_complex
        (CStarMatrix.ofMatrix.symm R_b) hRb
    have htr_single : ∀ (j : Fin k) (M : CStarMatrix (Fin (d j)) (Fin (d j)) ℂ),
        (CStarMatrix.ofMatrix.symm
          (blockDiagHom d p hn (CStarMatrix.piSingleNonUnitalStarAlgHom d j M))).trace =
          (p j : ℂ) * (CStarMatrix.ofMatrix.symm M).trace := fun j M ↦ by
      rw [trace_blockDiagHom, Finset.sum_eq_single j]
      · rw [CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same]
      · intro i _ hij; rw [CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hij]
        change (p i : ℂ) * (0 : Matrix (Fin (d i)) (Fin (d i)) ℂ).trace = 0
        rw [Matrix.trace_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have htr_eq : p a * q = p b * r := by
      have hc : (CStarMatrix.ofMatrix.symm (star w * w)).trace =
          (CStarMatrix.ofMatrix.symm (w * star w)).trace :=
        Matrix.trace_mul_comm (CStarMatrix.ofMatrix.symm (star w)) (CStarMatrix.ofMatrix.symm w)
      rw [hinit, hfin, htr_single, htr_single, htr_Qa, htr_Rb] at hc
      exact Nat.cast_injective (R := ℂ) (by push_cast; linear_combination hc)
    rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
    · subst hq0
      have hQa0 : Q_a = 0 := CStarMatrix.ofMatrix.symm.injective <| by
        rw [← hWa_right]; ext i j; rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ ↦ x.elim0
      exact star_mul_self_eq_zero.mp (by rw [hinit, hQa0, map_zero, map_zero])
    · exfalso
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hrp
        · rw [mul_zero] at htr_eq; exact absurd htr_eq (Nat.mul_pos (hp a) hq_pos).ne'
        · exact hrp
      let ιa := isomCornerHom hn a W_a hWa_left
      let ιb := isomCornerHom hn b W_b hWb_left
      have hιa_one : ιa 1 = star w * w :=
        (isomCornerHom_one hn a W_a hWa_left hWa_right).trans hinit.symm
      have hιb_one : ιb 1 = w * star w :=
        (isomCornerHom_one hn b W_b hWb_left hWb_right).trans hfin.symm
      have hιa_inj := isomCornerHom_injective hp hn a W_a hWa_left
      have hιb_inj := isomCornerHom_injective hp hn b W_b hWb_left
      have hw_st : star w * w * star w = star w := by
        simpa [star_star] using (star_mem_groupoidNormalizer hw).2
      let ψ_fun : CStarMatrix (Fin q) (Fin q) ℂ → CStarMatrix (Fin r) (Fin r) ℂ := fun X ↦
        isomCornerCompress hp hn b W_b (w * ιa X * star w)
          (hw.1.1 _ (isomCornerHom_mem hn a W_a hWa_left X))
      let φ_fun : CStarMatrix (Fin r) (Fin r) ℂ → CStarMatrix (Fin q) (Fin q) ℂ := fun Y ↦
        isomCornerCompress hp hn a W_a (star w * ιb Y * w)
          (hw.1.2 _ (isomCornerHom_mem hn b W_b hWb_left Y))
      have hιb_ψ : ∀ X, isomCornerHom hn b W_b hWb_left (ψ_fun X) = w * ιa X * star w := fun X ↦
        isomCornerHom_compress hp hn b W_b hWb_left hWb_right _ _ <| by
          rw [show isomCornerHom hn b W_b hWb_left 1 = w * star w from hιb_one]
          calc (w * star w) * (w * ιa X * star w) * (w * star w)
              = (w * star w * w) * ιa X * (star w * w * star w) := by simp only [mul_assoc]
            _ = w * ιa X * star w := by rw [hw.2, hw_st]
      have hιa_φ : ∀ Y, isomCornerHom hn a W_a hWa_left (φ_fun Y) = star w * ιb Y * w := fun Y ↦
        isomCornerHom_compress hp hn a W_a hWa_left hWa_right _ _ <| by
          rw [show isomCornerHom hn a W_a hWa_left 1 = star w * w from hιa_one]
          calc (star w * w) * (star w * ιb Y * w) * (star w * w)
              = (star w * w * star w) * ιb Y * (w * star w * w) := by simp only [mul_assoc]
            _ = star w * ιb Y * w := by rw [hw_st, hw.2]
      let e_qr : CStarMatrix (Fin q) (Fin q) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin r) (Fin r) ℂ :=
        { toFun := ψ_fun, invFun := φ_fun
          left_inv := fun X ↦ hιa_inj <| by
            rw [hιa_φ]; change star w * (ιb (ψ_fun X)) * w = ιa X; rw [hιb_ψ]
            calc star w * (w * ιa X * star w) * w = (star w * w) * ιa X * (star w * w) := by
                  simp only [mul_assoc]
              _ = ιa 1 * ιa X * ιa 1 := by rw [hιa_one]
              _ = ιa X := by rw [← map_mul, ← map_mul, one_mul, mul_one]
          right_inv := fun Y ↦ hιb_inj <| by
            rw [hιb_ψ]; change w * (ιa (φ_fun Y)) * star w = ιb Y; rw [hιa_φ]
            calc w * (star w * ιb Y * w) * star w = (w * star w) * ιb Y * (w * star w) := by
                  simp only [mul_assoc]
              _ = ιb 1 * ιb Y * ιb 1 := by rw [hιb_one]
              _ = ιb Y := by rw [← map_mul, ← map_mul, one_mul, mul_one]
          map_mul' := fun X₁ X₂ ↦ hιb_inj <| by
            change ιb (ψ_fun (X₁ * X₂)) = ιb (ψ_fun X₁ * ψ_fun X₂)
            rw [hιb_ψ, map_mul ιb, hιb_ψ, hιb_ψ]
            calc w * ιa (X₁ * X₂) * star w = w * (ιa X₁ * ιa 1 * ιa X₂) * star w := by
                  rw [← map_mul ιa, mul_one, ← map_mul ιa]
              _ = (w * ιa X₁ * star w) * (w * ιa X₂ * star w) := by
                  rw [hιa_one]; simp only [mul_assoc]
          map_add' := fun X₁ X₂ ↦ hιb_inj <| by
            change ιb (ψ_fun (X₁ + X₂)) = ιb (ψ_fun X₁ + ψ_fun X₂)
            rw [hιb_ψ, map_add, map_add, hιb_ψ, hιb_ψ, mul_add, add_mul]
          map_smul' := fun c X ↦ hιb_inj <| by
            change ιb (ψ_fun (c • X)) = ιb (c • ψ_fun X)
            rw [hιb_ψ, map_smul ιb, map_smul ιa, hιb_ψ, mul_smul_comm, smul_mul_assoc]
          map_star' := fun X ↦ hιb_inj <| by
            change ιb (ψ_fun (star X)) = ιb (star (ψ_fun X))
            rw [hιb_ψ, map_star, map_star, hιb_ψ,
              star_mul (w * ιa X) (star w), star_mul w (ιa X), star_star w, mul_assoc] }
      have : NeZero q := ⟨hq_pos.ne'⟩
      have : NeZero r := ⟨hr_pos.ne'⟩
      have hqr : q = r := (CStarMatrix.nonempty_starAlgEquiv_iff_eq q r).mp ⟨e_qr⟩
      subst hqr; exact hp_ne (Nat.eq_of_mul_eq_mul_right hq_pos htr_eq)
  exact orth_blockCentralProj_span_false hd hp hn
    ((isRegular_iff_span_groupoidNormalizer_eq_top B).mp hreg) b a hzb_zero

/-- Specialization of the multiplicity obstruction when all summands share a common internal matrix
dimension $d > 0$: if $p_a \neq p_b$ with $p_j > 0$, then
$\bigoplus_{j=1}^k (\mathrm{M}_d(\mathbb{C}) \otimes \mathbb{I}_{p_j}) \subseteq
\mathrm{M}_n(\mathbb{C})$ is not regular. -/
theorem not_isRegular_blockDiagSubalgebra_of_ne_mult {k n d : ℕ} {p : Fin k → ℕ}
    (hd : 0 < d) (hp : ∀ j, 0 < p j) (hn : ∑ j, d * p j = n) {a b : Fin k} (hp_ne : p a ≠ p b) :
    ¬ IsRegular (blockDiagSubalgebra (fun _ ↦ d) p hn) :=
  not_isRegular_blockDiagSubalgebra_of_ne_mult_gen (fun _ ↦ hd) hp hn hp_ne
/-- If $p_a \neq p_b$ with $d > 0$ and $p_j > 0$, then
$\bigoplus_{j=1}^k (\mathrm{M}_d(\mathbb{C}) \otimes \mathbb{I}_{p_j}) \subseteq
\mathrm{M}_n(\mathbb{C})$ is not unitarily regular. -/
theorem not_isUnitaryRegular_blockDiagSubalgebra_of_ne_mult {k n d : ℕ} {p : Fin k → ℕ}
    (hd : 0 < d) (hp : ∀ j, 0 < p j) (hn : ∑ j, d * p j = n) {a b : Fin k} (hp_ne : p a ≠ p b) :
    ¬ IsUnitaryRegular (blockDiagSubalgebra (fun _ ↦ d) p hn) :=
  fun h ↦ not_isRegular_blockDiagSubalgebra_of_ne_mult hd hp hn hp_ne h.isRegular
/-- Every unitarily regular block-diagonal subalgebra with positive block sizes $d_j > 0$ and
multiplicities $p_j > 0$ has equal internal block dimensions $d_i = d_j$. -/
theorem eq_dim_of_isUnitaryRegular_blockDiagSubalgebra {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n)
    (hu : IsUnitaryRegular (blockDiagSubalgebra d p hn)) :
    ∀ i j : Fin k, d i = d j := by
  have hp_eq : ∀ i j : Fin k, p i = p j := fun i j ↦ by
    by_contra hne
    exact not_isRegular_blockDiagSubalgebra_of_ne_mult_gen hd hp hn hne hu.isRegular
  intro i j; by_contra hne
  exact not_isUnitaryRegular_of_eq_mult_of_ne_dim hd hp hn hp_eq hne hu

end MultiplicityObstruction

/-! ### Sufficiency of Equal Multiplicities for Regularity -/

section EqualMultiplicityRegular

private abbrev DIdx {k : ℕ} (d : Fin k → ℕ) : Type := Σ j : Fin k, Fin (d j)
private def kronMat {α β : Type*} (M : CStarMatrix α α ℂ) (N : CStarMatrix β β ℂ) :
    CStarMatrix (α × β) (α × β) ℂ :=
  CStarMatrix.ofMatrix fun u v ↦ M u.1 v.1 * N u.2 v.2
private lemma kronMat_apply {α β : Type*} (M : CStarMatrix α α ℂ) (N : CStarMatrix β β ℂ)
    (u v : α × β) : kronMat M N u v = M u.1 v.1 * N u.2 v.2 := rfl
private lemma kronMat_one_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    kronMat (1 : CStarMatrix α α ℂ) (1 : CStarMatrix β β ℂ) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [kronMat_apply, CStarMatrix.one_apply, CStarMatrix.one_apply, CStarMatrix.one_apply]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Prod.ext_iff, ha, hb]
private lemma kronMat_mul {α β : Type*} [Fintype α] [Fintype β]
    (M₁ M₂ : CStarMatrix α α ℂ) (N₁ N₂ : CStarMatrix β β ℂ) :
    kronMat M₁ N₁ * kronMat M₂ N₂ = kronMat (M₁ * M₂) (N₁ * N₂) := by
  ext u v
  rw [CStarMatrix.mul_apply, kronMat_apply, CStarMatrix.mul_apply, CStarMatrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by simp only [kronMat_apply]; ring
private lemma star_kronMat {α β : Type*} (M : CStarMatrix α α ℂ) (N : CStarMatrix β β ℂ) :
    star (kronMat M N) = kronMat (star M) (star N) := by
  ext u v; change star (M v.1 u.1 * N v.2 u.2) = (star M) u.1 v.1 * (star N) u.2 v.2
  rw [star_mul, CStarMatrix.star_apply, CStarMatrix.star_apply, mul_comm]
private def flatDiagMatrix {k : ℕ} {d : Fin k → ℕ} (x : CStarMatrix.MultiMatrixCStar d) :
    CStarMatrix (DIdx d) (DIdx d) ℂ :=
  CStarMatrix.ofMatrix (Matrix.blockDiagonal' (fun j : Fin k ↦ CStarMatrix.ofMatrix.symm (x j)))
private def ampBlockHom {k : ℕ} (d : Fin k → ℕ) (p₀ : ℕ) :
    CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] CStarMatrix (DIdx d × Fin p₀) (DIdx d × Fin p₀) ℂ where
  toFun x := kronMat (flatDiagMatrix x) 1
  map_one' := by
    rw [show flatDiagMatrix (1 : CStarMatrix.MultiMatrixCStar d) = 1 from
      congrArg CStarMatrix.ofMatrix Matrix.blockDiagonal'_one, kronMat_one_one]
  map_mul' x y := by
    have hm : flatDiagMatrix (x * y) = flatDiagMatrix x * flatDiagMatrix y := by
      change CStarMatrix.ofMatrix (Matrix.blockDiagonal'
        (fun j ↦ CStarMatrix.ofMatrix.symm (x j) * CStarMatrix.ofMatrix.symm (y j))) = _
      rw [Matrix.blockDiagonal'_mul]; rfl
    rw [kronMat_mul, hm, mul_one]
  map_zero' := by
    rw [show flatDiagMatrix (0 : CStarMatrix.MultiMatrixCStar d) = 0 from
      congrArg CStarMatrix.ofMatrix Matrix.blockDiagonal'_zero]
    ext u v; simp [kronMat_apply]
  map_add' x y := by
    rw [show flatDiagMatrix (x + y) = flatDiagMatrix x + flatDiagMatrix y from
      congrArg CStarMatrix.ofMatrix (Matrix.blockDiagonal'_add _ _)]
    ext u v; simp only [kronMat_apply, CStarMatrix.add_apply]; ring
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    have hc : flatDiagMatrix (c • (1 : CStarMatrix.MultiMatrixCStar d)) = c • 1 := by
      change CStarMatrix.ofMatrix (Matrix.blockDiagonal'
        (c • (1 : ∀ j : Fin k, Matrix (Fin (d j)) (Fin (d j)) ℂ))) = _
      rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]; rfl
    ext u v; rw [kronMat_apply, hc, CStarMatrix.smul_apply, CStarMatrix.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc, ← kronMat_apply, kronMat_one_one]
  map_star' x := by
    rw [show flatDiagMatrix (star x) = star (flatDiagMatrix x) from
      congrArg CStarMatrix.ofMatrix (Matrix.blockDiagonal'_conjTranspose _).symm,
      star_kronMat, star_one]
@[simps] private def bratteliConstMultEquiv {k p₀ : ℕ} (d : Fin k → ℕ) {p : Fin k → ℕ}
    (hp_eq : ∀ j, p j = p₀) :
    BratteliIdx p d ≃ DIdx d × Fin p₀ where
  toFun s := (⟨s.1.1, s.2⟩, Fin.cast (hp_eq s.1.1) s.1.2)
  invFun u := ⟨⟨u.1.1, Fin.cast (hp_eq u.1.1).symm u.2⟩, u.1.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
private lemma map_ampBlockRange_eq_rawBlockDiagRange {k p₀ : ℕ} {d p : Fin k → ℕ}
    (hp_eq : ∀ j, p j = p₀) :
    ((ampBlockHom d p₀).range).map
      (CStarMatrix.reindexₐ ℂ ℂ (bratteliConstMultEquiv d hp_eq).symm).toStarAlgHom =
      (rawBlockDiagHom d p).range := by
  let e := bratteliConstMultEquiv d hp_eq
  have hpointwise : ∀ x : CStarMatrix.MultiMatrixCStar d,
      (CStarMatrix.reindexₐ ℂ ℂ e.symm) (ampBlockHom d p₀ x) = rawBlockDiagHom d p x := fun x ↦ by
    ext ⟨⟨j₁, r₁⟩, a₁⟩ ⟨⟨j₂, r₂⟩, a₂⟩
    change kronMat (flatDiagMatrix x) 1 (e ⟨⟨j₁, r₁⟩, a₁⟩) (e ⟨⟨j₂, r₂⟩, a₂⟩) =
      Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin (p j)) ↦ CStarMatrix.ofMatrix.symm (x q.1))
        ⟨⟨j₁, r₁⟩, a₁⟩ ⟨⟨j₂, r₂⟩, a₂⟩
    simp only [kronMat_apply, e, bratteliConstMultEquiv_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hr : r₁ = r₂
      · subst hr; simp [flatDiagMatrix, Matrix.blockDiagonal'_apply_eq]
      · have hne_q : (⟨j₁, r₁⟩ : Σ j : Fin k, Fin (p j)) ≠ ⟨j₁, r₂⟩ :=
          fun h ↦ hr (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
        have hne_r : Fin.cast (hp_eq j₁) r₁ ≠ Fin.cast (hp_eq j₁) r₂ :=
          fun h ↦ hr (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne_q, CStarMatrix.one_apply_ne hne_r, mul_zero]
    · have hne_q : (⟨j₁, r₁⟩ : Σ j : Fin k, Fin (p j)) ≠ ⟨j₂, r₂⟩ :=
        fun h ↦ hj (congrArg Sigma.fst h)
      have hd0 : flatDiagMatrix x ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ = 0 :=
        Matrix.blockDiagonal'_apply_ne _ _ _ hj
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne_q, hd0, zero_mul]
  ext Y; simp only [StarSubalgebra.mem_map]; refine ⟨?_, fun hY ↦ ?_⟩
  · rintro ⟨Z, hZ, rfl⟩; obtain ⟨x, rfl⟩ : ∃ x, ampBlockHom d p₀ x = Z := hZ
    exact ⟨x, (hpointwise x).symm⟩
  · obtain ⟨x, rfl⟩ : ∃ x, rawBlockDiagHom d p x = Y := hY
    exact ⟨ampBlockHom d p₀ x, ⟨x, rfl⟩, hpointwise x⟩
private lemma stdBasis_mul_flatDiagMatrix_mul_stdBasis {k : ℕ} {d : Fin k → ℕ}
    (s₁ s₂ : DIdx d) (x : CStarMatrix.MultiMatrixCStar d) :
    CStarMatrix.stdBasis s₁ s₂ * flatDiagMatrix x * CStarMatrix.stdBasis s₂ s₁ =
      flatDiagMatrix (CStarMatrix.piSingleNonUnitalStarAlgHom d s₁.1
        ((x s₂.1 s₂.2 s₂.2) • CStarMatrix.stdBasis s₁.2 s₁.2)) := by
  ext u v
  have hlhs : (CStarMatrix.stdBasis s₁ s₂ * flatDiagMatrix x * CStarMatrix.stdBasis s₂ s₁) u v =
      if s₁ = u ∧ s₁ = v then x s₂.1 s₂.2 s₂.2 else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single s₂]
    · rw [CStarMatrix.mul_apply, Finset.sum_eq_single s₂]
      · rw [CStarMatrix.stdBasis_apply, CStarMatrix.stdBasis_apply]
        change (if s₁ = u ∧ s₂ = s₂ then (1 : ℂ) else 0) *
          Matrix.blockDiagonal' (fun j : Fin k ↦ CStarMatrix.ofMatrix.symm (x j)) s₂ s₂ *
          (if s₂ = s₂ ∧ s₁ = v then 1 else 0) = _
        rw [Matrix.blockDiagonal'_apply_eq]
        by_cases hu : s₁ = u <;> by_cases hv : s₁ = v <;> simp [hu, hv]
      · intro w _ hw; rw [CStarMatrix.stdBasis_apply]; simp [hw.symm]
      · exact fun h ↦ absurd (Finset.mem_univ s₂) h
    · intro w _ hw; rw [CStarMatrix.stdBasis_apply]; simp [hw.symm]
    · exact fun h ↦ absurd (Finset.mem_univ s₂) h
  rw [hlhs]; change _ = Matrix.blockDiagonal' (fun j : Fin k ↦ CStarMatrix.ofMatrix.symm
    (CStarMatrix.piSingleNonUnitalStarAlgHom d s₁.1
      ((x s₂.1 s₂.2 s₂.2) • CStarMatrix.stdBasis s₁.2 s₁.2) j)) u v
  by_cases huv : u.1 = v.1
  · rcases u with ⟨j₁, a₁⟩; rcases v with ⟨j₂, a₂⟩; dsimp at huv; subst huv
    by_cases hj : j₁ = s₁.1
    · rcases s₁ with ⟨j₀, a₀⟩; dsimp at hj; subst hj
      simp only [Matrix.blockDiagonal'_apply_eq, CStarMatrix.ofMatrix_symm_apply,
        CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same, CStarMatrix.smul_apply,
        CStarMatrix.stdBasis_apply, smul_eq_mul, Sigma.mk.inj_iff, heq_eq_eq, true_and]
      by_cases ha1 : a₀ = a₁ <;> by_cases ha2 : a₀ = a₂ <;> simp [ha1, ha2]
    · have hne1 : (⟨s₁.1, s₁.2⟩ : DIdx d) ≠ ⟨j₁, a₁⟩ := fun h ↦ hj (congrArg Sigma.fst h).symm
      simp [Matrix.blockDiagonal'_apply_eq,
        CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hj, hne1]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ huv]
    have hnot : ¬ (s₁ = u ∧ s₁ = v) := by rintro ⟨rfl, h1⟩; exact huv (congrArg Sigma.fst h1)
    simp [hnot]
private lemma isRegular_ampBlockRange {k : ℕ} (d : Fin k → ℕ) (p₀ : ℕ) :
    IsRegular (ampBlockHom d p₀).range := by
  classical
  let Idx := DIdx d × Fin p₀; let B₁ := (ampBlockHom d p₀).range
  rw [isRegular_iff_span_groupoidNormalizer_eq_top, Submodule.eq_top_iff']
  have hmem_gn : ∀ (s₁ s₂ : DIdx d) (W : CStarMatrix (Fin p₀) (Fin p₀) ℂ),
      W ∈ unitary (CStarMatrix (Fin p₀) (Fin p₀) ℂ) →
      kronMat (CStarMatrix.stdBasis s₁ s₂) W ∈ groupoidNormalizer B₁ := by
    intro s₁ s₂ W hW; obtain ⟨hWl, hWr⟩ := Unitary.mem_iff.mp hW; refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro b hb; obtain ⟨x, rfl⟩ : ∃ x, ampBlockHom d p₀ x = b := hb
      refine ⟨CStarMatrix.piSingleNonUnitalStarAlgHom d s₁.1
        ((x s₂.1 s₂.2 s₂.2) • CStarMatrix.stdBasis s₁.2 s₁.2), ?_⟩
      change kronMat (flatDiagMatrix _) 1 = kronMat (CStarMatrix.stdBasis s₁ s₂) W *
        kronMat (flatDiagMatrix x) 1 * star (kronMat (CStarMatrix.stdBasis s₁ s₂) W)
      rw [star_kronMat, kronMat_mul, kronMat_mul, CStarMatrix.star_stdBasis,
        stdBasis_mul_flatDiagMatrix_mul_stdBasis, mul_one, hWr]
    · intro b hb; obtain ⟨x, rfl⟩ : ∃ x, ampBlockHom d p₀ x = b := hb
      refine ⟨CStarMatrix.piSingleNonUnitalStarAlgHom d s₂.1
        ((x s₁.1 s₁.2 s₁.2) • CStarMatrix.stdBasis s₂.2 s₂.2), ?_⟩
      change kronMat (flatDiagMatrix _) 1 = star (kronMat (CStarMatrix.stdBasis s₁ s₂) W) *
        kronMat (flatDiagMatrix x) 1 * kronMat (CStarMatrix.stdBasis s₁ s₂) W
      rw [star_kronMat, kronMat_mul, kronMat_mul, CStarMatrix.star_stdBasis,
        stdBasis_mul_flatDiagMatrix_mul_stdBasis, mul_one, hWl]
    · rw [star_kronMat, kronMat_mul, kronMat_mul, CStarMatrix.star_stdBasis,
        CStarMatrix.stdBasis_mul, ite_eq_left rfl, CStarMatrix.stdBasis_mul, ite_eq_left rfl,
        hWr, one_mul]
  have hspan_kron : ∀ (s₁ s₂ : DIdx d) (Y : CStarMatrix (Fin p₀) (Fin p₀) ℂ),
      kronMat (CStarMatrix.stdBasis s₁ s₂) Y ∈ Submodule.span ℂ (groupoidNormalizer B₁) := by
    intro s₁ s₂ Y
    let L : CStarMatrix (Fin p₀) (Fin p₀) ℂ →ₗ[ℂ] CStarMatrix Idx Idx ℂ :=
      { toFun := kronMat (CStarMatrix.stdBasis s₁ s₂)
        map_add' := fun _ _ ↦ by ext u v; simp only [kronMat_apply, CStarMatrix.add_apply]; ring
        map_smul' := fun _ _ ↦ by
          ext u v; simp only [kronMat_apply, CStarMatrix.smul_apply, RingHom.id_apply,
            smul_eq_mul]; ring }
    have hY : Y ∈ Submodule.span ℂ (unitary (CStarMatrix (Fin p₀) (Fin p₀) ℂ) : Set _) := by
      rw [CStarAlgebra.span_unitary]; trivial
    exact Submodule.span_induction (p := fun Y' _ ↦ L Y' ∈ Submodule.span ℂ (groupoidNormalizer B₁))
      (fun W hW ↦ Submodule.subset_span (hmem_gn s₁ s₂ W hW)) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ hY' ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hY') hY
  have hbasis : ∀ u v : Idx,
      CStarMatrix.stdBasis u v ∈ Submodule.span ℂ (groupoidNormalizer B₁) := by
    rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    have heq : CStarMatrix.stdBasis (s₁, r₁) (s₂, r₂) =
        kronMat (CStarMatrix.stdBasis s₁ s₂) (CStarMatrix.stdBasis r₁ r₂) := by
      ext ⟨u₁, q₁⟩ ⟨v₁, q₂⟩
      rw [CStarMatrix.stdBasis_apply, kronMat_apply, CStarMatrix.stdBasis_apply,
        CStarMatrix.stdBasis_apply]
      by_cases hs1 : s₁ = u₁ <;> by_cases hs2 : s₂ = v₁ <;>
        by_cases hr1 : r₁ = q₁ <;> by_cases hr2 : r₂ = q₂ <;>
        simp [Prod.ext_iff, hs1, hs2, hr1, hr2]
    rw [heq]; exact hspan_kron s₁ s₂ _
  intro M; rw [CStarMatrix.matrix_eq_sum_stdBasis M]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦
    Submodule.smul_mem _ _ (hbasis u v)

/-- Every block-diagonal subalgebra $\bigoplus_{j=1}^k (\mathrm{M}_{d_j}(\mathbb{C}) \otimes
\mathbb{I}_{p_j}) \subseteq \mathrm{M}_n(\mathbb{C})$ with equal multiplicities
$p_1 = \cdots = p_k$ is regular. -/
theorem isRegular_blockDiagSubalgebra_of_eq_mult {k n : ℕ} {d p : Fin k → ℕ}
    (hn : ∑ j : Fin k, d j * p j = n) (hp_eq : ∀ i j : Fin k, p i = p j) :
    IsRegular (blockDiagSubalgebra d p hn) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hn; subst hn
    rw [isRegular_iff_span_groupoidNormalizer_eq_top, Submodule.eq_top_iff']
    intro M; rw [show M = 0 from CStarMatrix.ext fun i _ ↦ i.elim0]; exact Submodule.zero_mem _
  · let j₀ : Fin k := ⟨0, hk⟩
    have hp₀ : ∀ j, p j = p j₀ := fun j ↦ hp_eq j j₀
    rw [← map_rawBlockDiagHom_range_eq d p hn, isRegular_map_starAlgEquiv_iff,
      ← map_ampBlockRange_eq_rawBlockDiagRange hp₀, isRegular_map_starAlgEquiv_iff]
    exact isRegular_ampBlockRange d (p j₀)
/-- Every block-diagonal subalgebra
$\bigoplus_{j=1}^k (\mathrm{M}_{d_j}(\mathbb{C}) \otimes \mathbb{I}_p) \subseteq
\mathrm{M}_n(\mathbb{C})$ with common multiplicity $p$ is regular. -/
theorem isRegular_blockDiagSubalgebra_of_const_mult {k n : ℕ} {d : Fin k → ℕ} {p : ℕ}
    (hn : ∑ j : Fin k, d j * p = n) :
    IsRegular (blockDiagSubalgebra d (fun _ ↦ p) hn) :=
  isRegular_blockDiagSubalgebra_of_eq_mult hn (fun _ _ ↦ rfl)

end EqualMultiplicityRegular
/-! ### Complete Regularity Characterizations and Low-Dimensional Enumerations -/
section CharacterizationsAndExamples
/-- **Characterization of regular block-diagonal subalgebras of $\mathrm{M}_n(\mathbb{C})$.**
For $d_j > 0$ and $p_j > 0$ with $\sum_{j=1}^k d_j p_j = n$, `blockDiagSubalgebra d p hn` is
regular if and only if $p_1 = \cdots = p_k$. -/
theorem isRegular_blockDiagSubalgebra_iff {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n) :
    IsRegular (blockDiagSubalgebra d p hn) ↔ ∀ i j : Fin k, p i = p j :=
  ⟨fun hreg i j ↦ by
    by_contra hne; exact not_isRegular_blockDiagSubalgebra_of_ne_mult_gen hd hp hn hne hreg,
   isRegular_blockDiagSubalgebra_of_eq_mult hn⟩
/-- **Characterization of unitarily regular block-diagonal subalgebras of
$\mathrm{M}_n(\mathbb{C})$.** For $d_j > 0$ and $p_j > 0$ with $\sum_{j=1}^k d_j p_j = n$,
`blockDiagSubalgebra d p hn` is unitarily regular iff $p_1 = \cdots = p_k$ and
$d_1 = \cdots = d_k$. -/
theorem isUnitaryRegular_blockDiagSubalgebra_iff {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n) :
    IsUnitaryRegular (blockDiagSubalgebra d p hn) ↔
      (∀ i j : Fin k, p i = p j) ∧ (∀ i j : Fin k, d i = d j) :=
  ⟨fun hu ↦ ⟨(isRegular_blockDiagSubalgebra_iff hd hp hn).mp hu.isRegular,
    eq_dim_of_isUnitaryRegular_blockDiagSubalgebra hd hp hn hu⟩,
   fun ⟨hp_eq, hd_eq⟩ ↦ isUnitaryRegular_blockDiagSubalgebra_of_const hn hd_eq hp_eq⟩
/-- **Characterization of regular unital $C^*$-subalgebras of $\mathrm{M}_n(\mathbb{C})$.**
For $n > 0$, $B \subseteq \mathrm{M}_n(\mathbb{C})$ is regular iff it is unitarily conjugate to
`blockDiagSubalgebra d p hn` with $d_j > 0$, $p_j > 0$, and $p_1 = \cdots = p_k$. -/
theorem isRegular_subalgebra_cstarMatrix_iff {n : ℕ} (hn0 : 0 < n)
    (B : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsRegular B ↔
      ∃ (k : ℕ) (d p : Fin k → ℕ) (hn : ∑ j, d j * p j = n)
        (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)),
        (∀ j, 0 < d j) ∧ (∀ j, 0 < p j) ∧
        B.map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom = blockDiagSubalgebra d p hn ∧
        (∀ i j : Fin k, p i = p j) := by
  refine ⟨fun hreg ↦ ?_, fun ⟨_, d, p, hn, u, hd, hp, hmap, hp_eq⟩ ↦ ?_⟩
  · obtain ⟨k, d, p, hn, u, hd, hp, hmap⟩ := spatial_inclusion_subalgebra hn0 B
    have hbd : IsRegular (blockDiagSubalgebra d p hn) := by
      rwa [← hmap, isRegular_map_starAlgEquiv_iff]
    exact ⟨k, d, p, hn, u, hd, hp, hmap, (isRegular_blockDiagSubalgebra_iff hd hp hn).mp hbd⟩
  · rw [← isRegular_map_starAlgEquiv_iff (Unitary.conjStarAlgAut ℂ _ u) B, hmap]
    exact (isRegular_blockDiagSubalgebra_iff hd hp hn).mpr hp_eq
/-- **Characterization of unitarily regular unital $C^*$-subalgebras of
$\mathrm{M}_n(\mathbb{C})$.** For $n > 0$, $B \subseteq \mathrm{M}_n(\mathbb{C})$ is unitarily
regular iff it is unitarily conjugate to `blockDiagSubalgebra d p hn` with $d_j > 0$, $p_j > 0$,
$p_1 = \cdots = p_k$, and $d_1 = \cdots = d_k$. -/
theorem isUnitaryRegular_subalgebra_cstarMatrix_iff {n : ℕ} (hn0 : 0 < n)
    (B : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsUnitaryRegular B ↔
      ∃ (k : ℕ) (d p : Fin k → ℕ) (hn : ∑ j, d j * p j = n)
        (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)),
        (∀ j, 0 < d j) ∧ (∀ j, 0 < p j) ∧
        B.map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom = blockDiagSubalgebra d p hn ∧
        (∀ i j : Fin k, p i = p j) ∧ (∀ i j : Fin k, d i = d j) := by
  refine ⟨fun hureg ↦ ?_, fun ⟨_, d, p, hn, u, hd, hp, hmap, hp_eq, hd_eq⟩ ↦ ?_⟩
  · obtain ⟨k, d, p, hn, u, hd, hp, hmap⟩ := spatial_inclusion_subalgebra hn0 B
    have hbd : IsUnitaryRegular (blockDiagSubalgebra d p hn) := by
      rwa [← hmap, isUnitaryRegular_map_starAlgEquiv_iff]
    obtain ⟨hp_eq, hd_eq⟩ := (isUnitaryRegular_blockDiagSubalgebra_iff hd hp hn).mp hbd
    exact ⟨k, d, p, hn, u, hd, hp, hmap, hp_eq, hd_eq⟩
  · rw [← isUnitaryRegular_map_starAlgEquiv_iff (Unitary.conjStarAlgAut ℂ _ u) B, hmap]
    exact (isUnitaryRegular_blockDiagSubalgebra_iff hd hp hn).mpr ⟨hp_eq, hd_eq⟩
/-- Combinatorial `regularTuplePairSet n` characterization of `IsRegular`. -/
theorem mem_regularTuplePairSet_iff_isRegular {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n) :
    (⟨k, (p, d)⟩ : Σ m : ℕ, (Fin m → ℕ) × (Fin m → ℕ)) ∈ regularTuplePairSet n ↔
      IsRegular (blockDiagSubalgebra d p hn) := by
  rw [mem_regularTuplePairSet_iff, isRegular_blockDiagSubalgebra_iff hd hp hn]
  have hsum : ∑ j : Fin k, p j * d j = n := by simp_rw [Nat.mul_comm]; exact hn
  exact ⟨fun ⟨_, _, _, hp_eq⟩ ↦ hp_eq, fun hp_eq ↦ ⟨hp, hd, hsum, hp_eq⟩⟩
/-- Combinatorial `unitaryRegularTuplePairSet n` characterization of `IsUnitaryRegular`. -/
theorem mem_unitaryRegularTuplePairSet_iff_isUnitaryRegular {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n) :
    (⟨k, (p, d)⟩ : Σ m : ℕ, (Fin m → ℕ) × (Fin m → ℕ)) ∈ unitaryRegularTuplePairSet n ↔
      IsUnitaryRegular (blockDiagSubalgebra d p hn) := by
  rw [mem_unitaryRegularTuplePairSet_iff, isUnitaryRegular_blockDiagSubalgebra_iff hd hp hn]
  have hsum : ∑ j : Fin k, p j * d j = n := by simp_rw [Nat.mul_comm]; exact hn
  exact ⟨fun ⟨_, _, _, hp_eq, hd_eq⟩ ↦ ⟨hp_eq, hd_eq⟩,
    fun ⟨hp_eq, hd_eq⟩ ↦ ⟨hp, hd, hsum, hp_eq, hd_eq⟩⟩
/-- $(\mathbb{C} \otimes \mathbb{I}_2) \oplus (\mathbb{C} \otimes \mathbb{I}_2) \subseteq
\mathrm{M}_4(\mathbb{C})$ is unitarily regular. -/
theorem example_3_12_i :
    IsUnitaryRegular
      (blockDiagSubalgebra (n := 4) (![1, 1] : Fin 2 → ℕ) (![2, 2] : Fin 2 → ℕ) (by decide)) :=
  (isUnitaryRegular_blockDiagSubalgebra_iff (by decide) (by decide) (by decide)).mpr
    ⟨by decide, by decide⟩
/-- For $n \ge 3$, $\mathbb{C} \oplus \mathrm{M}_{n - 1}(\mathbb{C}) \subseteq
\mathrm{M}_n(\mathbb{C})$ is regular and groupoid regular, but not unitarily regular. -/
theorem example_3_12_ii {n : ℕ} (hn3 : 3 ≤ n) :
    let hn : ∑ j : Fin 2, (![1, n - 1] : Fin 2 → ℕ) j * (![1, 1] : Fin 2 → ℕ) j = n := by
      simp [Fin.sum_univ_two]; omega
    IsRegular (blockDiagSubalgebra (![1, n - 1] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) hn) ∧
      IsGroupoidRegular (blockDiagSubalgebra (![1, n - 1] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) hn) ∧
      ¬ IsUnitaryRegular
        (blockDiagSubalgebra (![1, n - 1] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) hn) := by
  intro hn
  have hd : ∀ j : Fin 2, 0 < (![1, n - 1] : Fin 2 → ℕ) j := by
    intro j; fin_cases j <;> simp; omega
  have hp : ∀ j : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) j := by decide
  have : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
    finiteDimensional_cstarMatrix (Fin n)
  have hreg : IsRegular (blockDiagSubalgebra (![1, n - 1] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) hn) :=
    (isRegular_blockDiagSubalgebra_iff hd hp hn).mpr (by decide)
  refine ⟨hreg, (isRegular_iff_isGroupoidRegular _).mp hreg, ?_⟩
  rw [isUnitaryRegular_blockDiagSubalgebra_iff hd hp hn]; rintro ⟨_, hd_eq⟩
  have h01 := hd_eq 0 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01; omega
/-- Concrete $n = 3$ specialization: $\mathbb{C} \oplus \mathrm{M}_2(\mathbb{C}) \subseteq
\mathrm{M}_3(\mathbb{C})$ is regular and groupoid regular, but not unitarily regular. -/
theorem example_3_12_ii_three :
    IsRegular
      (blockDiagSubalgebra (n := 3) (![1, 2] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) (by decide)) ∧
      IsGroupoidRegular
        (blockDiagSubalgebra (n := 3) (![1, 2] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) (by decide)) ∧
      ¬ IsUnitaryRegular
        (blockDiagSubalgebra (n := 3) (![1, 2] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) (by decide)) :=
  example_3_12_ii (by decide : 3 ≤ 3)
/-- $\mathbb{C} \oplus (\mathbb{C} \otimes \mathbb{I}_2) \subseteq \mathrm{M}_3(\mathbb{C})$ is
not regular. -/
theorem example_3_12_iii :
    ¬ IsRegular
      (blockDiagSubalgebra (n := 3) (![1, 1] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℕ) (by decide)) :=
  not_isRegular_blockDiagSubalgebra_of_ne_mult_gen (by decide) (by decide) (by decide)
    (a := 0) (b := 1) (by decide)
private def piTwoComplexEquivMultiMatrix :
    (Fin 2 → ℂ) ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar (![1, 1] : Fin 2 → ℕ) where
  toFun f j := f j • 1
  invFun x j := if j = 0 then x 0 ⟨0, by decide⟩ ⟨0, by decide⟩
    else x 1 ⟨0, by decide⟩ ⟨0, by decide⟩
  left_inv f := funext fun j ↦ by
    fin_cases j
    · change (f 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = f 0; simp
    · change (f 1 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = f 1; simp
  right_inv x := funext fun j ↦ by
    fin_cases j <;>
      · ext a b; fin_cases a; fin_cases b
        change (CStarMatrix.ofMatrix.symm (x _) ⟨0, by decide⟩ ⟨0, by decide⟩ •
          (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = _
        simp; rfl
  map_mul' f g := funext fun j ↦ by simp [Pi.mul_apply, mul_comm, smul_smul]
  map_add' f g := funext fun j ↦ add_smul (f j) (g j) 1
  map_smul' c f := funext fun j ↦ by simp [smul_smul]
  map_star' f := funext fun j ↦ by simp [star_smul]
/-- **Representation dependence of regularity and unitary regularity.**
$(\mathbb{C} \otimes \mathbb{I}_3) \oplus (\mathbb{C} \otimes \mathbb{I}_3) \subseteq
\mathrm{M}_6(\mathbb{C})$ and $(\mathbb{C} \otimes \mathbb{I}_4) \oplus
(\mathbb{C} \otimes \mathbb{I}_2) \subseteq \mathrm{M}_6(\mathbb{C})$ are both $*$-isomorphic to
$\mathbb{C}^2$, yet the first is unitarily regular while the second is not regular. -/
theorem remark_4_8_representation_dependence :
    let B₁ := blockDiagSubalgebra (n := 6) (![1, 1] : Fin 2 → ℕ) (![3, 3] : Fin 2 → ℕ) (by decide)
    let B₂ := blockDiagSubalgebra (n := 6) (![1, 1] : Fin 2 → ℕ) (![4, 2] : Fin 2 → ℕ) (by decide)
    Nonempty ((Fin 2 → ℂ) ≃⋆ₐ[ℂ] B₁) ∧ Nonempty ((Fin 2 → ℂ) ≃⋆ₐ[ℂ] B₂) ∧
      Nonempty (B₁ ≃⋆ₐ[ℂ] B₂) ∧ IsUnitaryRegular B₁ ∧ IsRegular B₁ ∧ ¬ IsRegular B₂ := by
  let e₁ :=
    blockDiagEquiv (n := 6) (![1, 1] : Fin 2 → ℕ) (![3, 3] : Fin 2 → ℕ) (by decide) (by decide)
  let e₂ :=
    blockDiagEquiv (n := 6) (![1, 1] : Fin 2 → ℕ) (![4, 2] : Fin 2 → ℕ) (by decide) (by decide)
  have hu₁ : IsUnitaryRegular
      (blockDiagSubalgebra (n := 6) (![1, 1] : Fin 2 → ℕ) (![3, 3] : Fin 2 → ℕ) (by decide)) :=
    (isUnitaryRegular_blockDiagSubalgebra_iff (by decide) (by decide) (by decide)).mpr
      ⟨by decide, by decide⟩
  have hnot₂ : ¬ IsRegular
      (blockDiagSubalgebra (n := 6) (![1, 1] : Fin 2 → ℕ) (![4, 2] : Fin 2 → ℕ) (by decide)) :=
    not_isRegular_blockDiagSubalgebra_of_ne_mult_gen (by decide) (by decide) (by decide)
      (a := 0) (b := 1) (by decide)
  exact ⟨⟨piTwoComplexEquivMultiMatrix.trans e₁⟩, ⟨piTwoComplexEquivMultiMatrix.trans e₂⟩,
    ⟨e₁.symm.trans e₂⟩, hu₁, hu₁.isRegular, hnot₂⟩
/-- Explicit enumeration of all regular tuple pairs $(\vec{p}, \vec{d})$ for $1 \le n \le 4$. -/
def table2RegularList : ℕ → List (Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ))
  | 1 => [⟨1, (![1], ![1])⟩]
  | 2 => [⟨1, (![1], ![2])⟩, ⟨1, (![2], ![1])⟩, ⟨2, (![1, 1], ![1, 1])⟩]
  | 3 => [⟨1, (![1], ![3])⟩, ⟨1, (![3], ![1])⟩, ⟨2, (![1, 1], ![1, 2])⟩,
      ⟨2, (![1, 1], ![2, 1])⟩, ⟨3, (![1, 1, 1], ![1, 1, 1])⟩]
  | 4 => [⟨1, (![1], ![4])⟩, ⟨1, (![2], ![2])⟩, ⟨1, (![4], ![1])⟩,
      ⟨2, (![1, 1], ![1, 3])⟩, ⟨2, (![1, 1], ![3, 1])⟩, ⟨2, (![1, 1], ![2, 2])⟩,
      ⟨2, (![2, 2], ![1, 1])⟩, ⟨3, (![1, 1, 1], ![1, 1, 2])⟩, ⟨3, (![1, 1, 1], ![1, 2, 1])⟩,
      ⟨3, (![1, 1, 1], ![2, 1, 1])⟩, ⟨4, (![1, 1, 1, 1], ![1, 1, 1, 1])⟩]
  | _ => []
/-- Definitional unfolding of `table2RegularList` at $n = 1, 2, 3, 4$. -/
theorem table2RegularList_def :
    table2RegularList 1 = [⟨1, (![1], ![1])⟩] ∧
    table2RegularList 2 = [⟨1, (![1], ![2])⟩, ⟨1, (![2], ![1])⟩, ⟨2, (![1, 1], ![1, 1])⟩] ∧
    table2RegularList 3 = [⟨1, (![1], ![3])⟩, ⟨1, (![3], ![1])⟩, ⟨2, (![1, 1], ![1, 2])⟩,
      ⟨2, (![1, 1], ![2, 1])⟩, ⟨3, (![1, 1, 1], ![1, 1, 1])⟩] ∧
    table2RegularList 4 = [⟨1, (![1], ![4])⟩, ⟨1, (![2], ![2])⟩, ⟨1, (![4], ![1])⟩,
      ⟨2, (![1, 1], ![1, 3])⟩, ⟨2, (![1, 1], ![3, 1])⟩, ⟨2, (![1, 1], ![2, 2])⟩,
      ⟨2, (![2, 2], ![1, 1])⟩, ⟨3, (![1, 1, 1], ![1, 1, 2])⟩, ⟨3, (![1, 1, 1], ![1, 2, 1])⟩,
      ⟨3, (![1, 1, 1], ![2, 1, 1])⟩, ⟨4, (![1, 1, 1, 1], ![1, 1, 1, 1])⟩] := ⟨rfl, rfl, rfl, rfl⟩
/-- Explicit enumeration of all unitarily regular tuple pairs $(\vec{p}, \vec{d})$ for
$1 \le n \le 4$. -/
def table2UnitaryRegularList : ℕ → List (Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ))
  | 1 => [⟨1, (![1], ![1])⟩]
  | 2 => [⟨1, (![1], ![2])⟩, ⟨1, (![2], ![1])⟩, ⟨2, (![1, 1], ![1, 1])⟩]
  | 3 => [⟨1, (![1], ![3])⟩, ⟨1, (![3], ![1])⟩, ⟨3, (![1, 1, 1], ![1, 1, 1])⟩]
  | 4 => [⟨1, (![1], ![4])⟩, ⟨1, (![2], ![2])⟩, ⟨1, (![4], ![1])⟩,
      ⟨2, (![1, 1], ![2, 2])⟩, ⟨2, (![2, 2], ![1, 1])⟩, ⟨4, (![1, 1, 1, 1], ![1, 1, 1, 1])⟩]
  | _ => []
/-- Definitional unfolding of `table2UnitaryRegularList` at $n = 1, 2, 3, 4$. -/
theorem table2UnitaryRegularList_def :
    table2UnitaryRegularList 1 = [⟨1, (![1], ![1])⟩] ∧
    table2UnitaryRegularList 2 =
      [⟨1, (![1], ![2])⟩, ⟨1, (![2], ![1])⟩, ⟨2, (![1, 1], ![1, 1])⟩] ∧
    table2UnitaryRegularList 3 =
      [⟨1, (![1], ![3])⟩, ⟨1, (![3], ![1])⟩, ⟨3, (![1, 1, 1], ![1, 1, 1])⟩] ∧
    table2UnitaryRegularList 4 = [⟨1, (![1], ![4])⟩, ⟨1, (![2], ![2])⟩, ⟨1, (![4], ![1])⟩,
      ⟨2, (![1, 1], ![2, 2])⟩, ⟨2, (![2, 2], ![1, 1])⟩,
      ⟨4, (![1, 1, 1, 1], ![1, 1, 1, 1])⟩] := ⟨rfl, rfl, rfl, rfl⟩
private lemma list_toSet_eq_of_nodup_of_length_eq_card {α : Type*} {L : List α} {S : Set α}
    (hfin : S.Finite) (hsub : ∀ x ∈ L, x ∈ S) (hnodup : L.Nodup)
    (hlen : L.length = Nat.card S) : {x : α | x ∈ L} = S := by
  classical
  have hsub_fin : L.toFinset ⊆ hfin.toFinset := fun x hx ↦
    hfin.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hcard_S : Nat.card S = hfin.toFinset.card :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset.symm)).trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe hfin.toFinset))
  have heq_fin : L.toFinset = hfin.toFinset :=
    Finset.eq_of_subset_of_card_le hsub_fin
      (by rw [List.toFinset_card_of_nodup hnodup, hlen, hcard_S])
  ext x; simp only [Set.mem_ofPred_eq, ← List.mem_toFinset, heq_fin, Set.Finite.mem_toFinset]
private def tuplePairToLists (pd : Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ)) : List ℕ × List ℕ :=
  (List.ofFn pd.2.1, List.ofFn pd.2.2)
private lemma table2_row_spec {n : ℕ}
    (hr : ∀ pd ∈ table2RegularList n, pd ∈ regularTuplePairSet n)
    (hnr : ((table2RegularList n).map tuplePairToLists).Nodup)
    (hlr : (table2RegularList n).length = Nat.card (regularTuplePairSet n))
    (hu : ∀ pd ∈ table2UnitaryRegularList n, pd ∈ unitaryRegularTuplePairSet n)
    (hnu : ((table2UnitaryRegularList n).map tuplePairToLists).Nodup)
    (hlu : (table2UnitaryRegularList n).length = Nat.card (unitaryRegularTuplePairSet n)) :
    (table2RegularList n).Nodup ∧ (table2RegularList n).length = Nat.card (regularTuplePairSet n) ∧
      {pd | pd ∈ table2RegularList n} = regularTuplePairSet n ∧ (table2UnitaryRegularList n).Nodup ∧
      (table2UnitaryRegularList n).length = Nat.card (unitaryRegularTuplePairSet n) ∧
      {pd | pd ∈ table2UnitaryRegularList n} = unitaryRegularTuplePairSet n :=
  have h1 := List.Nodup.of_map tuplePairToLists hnr
  have h2 := List.Nodup.of_map tuplePairToLists hnu
  ⟨h1, hlr, list_toSet_eq_of_nodup_of_length_eq_card (finite_regularTuplePairSet n) hr h1 hlr, h2,
   hlu, list_toSet_eq_of_nodup_of_length_eq_card (finite_unitaryRegularTuplePairSet n) hu h2 hlu⟩
/-- Complete verification of the tuple-pair enumeration for $1 \le n \le 4$. -/
theorem table2_tuple_pairs : ∀ n ∈ ([1, 2, 3, 4] : List ℕ),
    (table2RegularList n).Nodup ∧ (table2RegularList n).length = Nat.card (regularTuplePairSet n) ∧
      {pd | pd ∈ table2RegularList n} = regularTuplePairSet n ∧ (table2UnitaryRegularList n).Nodup ∧
      (table2UnitaryRegularList n).length = Nat.card (unitaryRegularTuplePairSet n) ∧
      {pd | pd ∈ table2UnitaryRegularList n} = unitaryRegularTuplePairSet n := by
  intro n hn; fin_cases hn <;>
    refine table2_row_spec
      (fun pd hpd ↦ by fin_cases hpd <;> (rw [mem_regularTuplePairSet_iff]; decide))
      (by decide) (by rw [card_regularTuplePairSet_eq (by decide)]; decide)
      (fun pd hpd ↦ by fin_cases hpd <;> (rw [mem_unitaryRegularTuplePairSet_iff]; decide))
      (by decide) (by rw [card_unitaryRegularTuplePairSet_eq (by decide)]; decide)
end CharacterizationsAndExamples
end Papers.arxiv_2608_04572
