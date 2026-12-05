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

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import Papers.arxiv_2608_04572.Preliminaries
public import Papers.arxiv_2608_04572.Regularities

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Papers.arxiv_2608_04572.MatrixCharacterization

/-!
# Multi-Matrix Inclusions, Cut-Downs, and Identical-Column Regularity

Formalizes the first part of Section 5 of Bakshi, Ghosh, and Kumar (`arXiv:2608.04572`) under
standard Lean axioms: multi-matrix inclusion matrices and concrete subalgebras, unitary-conjugacy
classification of unital $C^*$-subalgebras of $\mathrm{M}_{\vec{n}}(\mathbb{C})$ with the
Hadamard-diagonal counterexample to literal equality, direct sums and central cut-downs of regular
and unitarily regular inclusions, the column-equality obstruction to regularity, and sufficiency of
identical positive columns for regularity and unitary regularity.

## Main declarations

- **Multi-matrix inclusions**: `IsInclusionMatrix`, `inclusionHom`, `inclusionSubalgebra`,
  `hadamardDiagSubalgebra`, `not_exists_eq_inclusionSubalgebra_hadamardDiagSubalgebra`,
  `not_exists_pos_eq_inclusionSubalgebra_hadamardDiagSubalgebra`,
  `exists_unitary_conj_inclusionSubalgebra`,
  `subalgebra_multiMatrix_iff_exists_unitary_conj_inclusionSubalgebra`.
- **Direct sums and cut-downs**: `piStarSubalgebra`, `isRegular_piStarSubalgebra`,
  `isUnitaryRegular_piStarSubalgebra`, `remark_5_5_not_direct_sum`, `centralCutDownHom`,
  `cutDownSubalgebra`, `image_normalizer_centralCutDownHom_subset`,
  `image_groupoidNormalizer_centralCutDownHom_subset`,
  `image_unitaryNormalizer_centralCutDownHom_subset`, `isRegular_cutDownSubalgebra`,
  `isGroupoidRegular_cutDownSubalgebra`, `isUnitaryRegular_cutDownSubalgebra`,
  `isRegular_blockDiagSubalgebra_row_of_isRegular_inclusionSubalgebra`,
  `isUnitaryRegular_blockDiagSubalgebra_row_of_isUnitaryRegular_inclusionSubalgebra`.
- **Column equality and identical columns**: `eq_col_of_isRegular_inclusionSubalgebra`,
  `not_isRegular_example53`, `remark_5_8_not_regular`,
  `isRegular_inclusionSubalgebra_of_identical_pos_cols`,
  `isUnitaryRegular_inclusionSubalgebra_of_identical_pos_cols`.

## Source correspondence

- `sections/char_reg_sub_gen.tex` (lines 1–263):
  - Inclusion matrices & `\label{prop:subalg_of_fin_dim_alg}` (Prop. 5.1, Def. 5.2):
    `IsInclusionMatrix`, `inclusionHom`, `inclusionSubalgebra`, `hadamardDiagSubalgebra`,
    `not_exists_eq_inclusionSubalgebra_hadamardDiagSubalgebra`,
    `exists_unitary_conj_inclusionSubalgebra`,
    `subalgebra_multiMatrix_iff_exists_unitary_conj_inclusionSubalgebra`.
  - Example 5.3, `\label{lem:reg_pres_direct_sum}` (Lem. 5.4), Remark 5.5,
    `\label{cut-down-regularity}` (Lem. 5.6): `not_isRegular_example53`, `piStarSubalgebra`,
    `isRegular_piStarSubalgebra`, `isUnitaryRegular_piStarSubalgebra`,
    `remark_5_5_not_direct_sum`, `centralCutDownHom`, `cutDownSubalgebra`,
    `isRegular_cutDownSubalgebra`, `isUnitaryRegular_cutDownSubalgebra`,
    `isRegular_blockDiagSubalgebra_row_of_isRegular_inclusionSubalgebra`,
    `isUnitaryRegular_blockDiagSubalgebra_row_of_isUnitaryRegular_inclusionSubalgebra`.
  - `\label{prop:reg_imply_col_cond}` (Prop. 5.7), Remark 5.8,
    `\label{prop:reg_identical_cols}` (Prop. 5.9),
    `\label{prop:unitary_reg_identical_column}` (Prop. 5.10):
    `eq_col_of_isRegular_inclusionSubalgebra`, `remark_5_8_not_regular`,
    `isRegular_inclusionSubalgebra_of_identical_pos_cols`,
    `isUnitaryRegular_inclusionSubalgebra_of_identical_pos_cols`.

## Formalization Notes

- In Proposition 5.1 (`\label{prop:subalg_of_fin_dim_alg}`, `char_reg_sub_gen.tex:46-63`), the
  statement writes literal equality $\mathcal{B} = \mathcal{B}(\vec{d}, \Lambda)$ rather than
  unitary conjugacy $\mathcal{B} = u \mathcal{B}(\vec{d}, \Lambda) u^*$. Because every
  $\mathcal{B}(\vec{d}, \Lambda)$ is block-diagonal in the standard basis, `hadamardDiagSubalgebra`
  refutes literal equality (`not_exists_eq_inclusionSubalgebra_hadamardDiagSubalgebra`), whereas
  unitary conjugacy holds (`subalgebra_multiMatrix_iff_exists_unitary_conj_inclusionSubalgebra`).
-/

@[expose] public section
open scoped ComplexOrder Matrix
namespace Papers.arxiv_2608_04572

private instance finiteDimensional_cstarMatrix' (m : Type*) [Finite m] :
    FiniteDimensional ℂ (CStarMatrix m m ℂ) :=
  Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := m) (n := m))
private instance finiteDimensional_multiMatrixCStar {l : ℕ} (n : Fin l → ℕ) :
    FiniteDimensional ℂ (CStarMatrix.MultiMatrixCStar n) :=
  Module.Finite.pi

/-! ### Inclusion Matrices, Multi-Matrix Embeddings, and Concrete Subalgebras -/

section InclusionSubalgebras

/-- An $l \times k$ nonnegative integer matrix $\Lambda$ is an *inclusion matrix* for dimension
vectors $\vec{d} \in \mathbb{N}^k$ and $\vec{n} \in \mathbb{N}^l$ if
$\sum_{j=1}^k \Lambda_{ij} d_j = n_i$ for every $i$. -/
def IsInclusionMatrix {l k : ℕ} (d : Fin k → ℕ) (n : Fin l → ℕ)
    (Λ : Matrix (Fin l) (Fin k) ℕ) : Prop :=
  ∀ i : Fin l, ∑ j : Fin k, Λ i j * d j = n i
/-- Definitional formula for `IsInclusionMatrix`. -/
theorem isInclusionMatrix_def {l k : ℕ} (d : Fin k → ℕ) (n : Fin l → ℕ)
    (Λ : Matrix (Fin l) (Fin k) ℕ) :
    IsInclusionMatrix d n Λ = (∀ i : Fin l, ∑ j : Fin k, Λ i j * d j = n i) := rfl
/-- Row-sum characterization of `IsInclusionMatrix`. -/
@[simp, grind =] theorem isInclusionMatrix_iff {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} :
    IsInclusionMatrix d n Λ ↔ ∀ i : Fin l, ∑ j : Fin k, Λ i j * d j = n i := Iff.rfl
/-- Decidability of `IsInclusionMatrix` on concrete dimension vectors and matrices. -/
instance instDecidableIsInclusionMatrix {l k : ℕ} (d : Fin k → ℕ) (n : Fin l → ℕ)
    (Λ : Matrix (Fin l) (Fin k) ℕ) : Decidable (IsInclusionMatrix d n Λ) :=
  inferInstanceAs (Decidable (∀ i : Fin l, ∑ j : Fin k, Λ i j * d j = n i))
/-- Commuted row-sum identity $\sum_{j=1}^k d_j \Lambda_{ij} = n_i$ for an inclusion matrix. -/
theorem IsInclusionMatrix.row_sum {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ : IsInclusionMatrix d n Λ) (i : Fin l) :
    ∑ j : Fin k, d j * Λ i j = n i :=
  (Finset.sum_congr rfl fun j _ ↦ Nat.mul_comm (d j) (Λ i j)).trans (hΛ i)
/-- Matrix-vector product characterization $\Lambda \vec{d} = \vec{n}$ of `IsInclusionMatrix`. -/
theorem isInclusionMatrix_iff_mulVec {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} : IsInclusionMatrix d n Λ ↔ Λ.mulVec d = n := by
  rw [isInclusionMatrix_iff, funext_iff]; rfl
/-- Canonical unital $*$-homomorphism $\Phi_\Lambda : \mathrm{M}_{\vec{d}}(\mathbb{C}) \to
\mathrm{M}_{\vec{n}}(\mathbb{C})$ placing $\Lambda_{ij}$ diagonal copies of $x_j$ inside the
$i$-th summand $\mathrm{M}_{n_i}(\mathbb{C})$. -/
noncomputable def inclusionHom {l k : ℕ} (d : Fin k → ℕ) {n : Fin l → ℕ}
    (Λ : Matrix (Fin l) (Fin k) ℕ) (hΛ : IsInclusionMatrix d n Λ) :
    CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n :=
  CStarMatrix.bratteliMultiMatrixHom Λ hΛ
/-- Definitional formula for `inclusionHom`. -/
theorem inclusionHom_def {l k : ℕ} (d : Fin k → ℕ) {n : Fin l → ℕ}
    (Λ : Matrix (Fin l) (Fin k) ℕ) (hΛ : IsInclusionMatrix d n Λ) :
    inclusionHom d Λ hΛ = CStarMatrix.bratteliMultiMatrixHom Λ hΛ := rfl
/-- Coordinatewise evaluation of `inclusionHom` in terms of `blockDiagHom`. -/
@[simp, grind =] theorem inclusionHom_apply {l k : ℕ} (d : Fin k → ℕ) {n : Fin l → ℕ}
    (Λ : Matrix (Fin l) (Fin k) ℕ) (hΛ : IsInclusionMatrix d n Λ)
    (x : CStarMatrix.MultiMatrixCStar d) (i : Fin l) :
    inclusionHom d Λ hΛ x i = blockDiagHom d (fun j ↦ Λ i j) (hΛ.row_sum i) x := rfl
/-- Concrete unital $C^*$-subalgebra $\mathcal{B}(\vec{d}, \Lambda) =
\Phi_\Lambda(\mathrm{M}_{\vec{d}}(\mathbb{C})) \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$
determined by $(\vec{d}, \Lambda)$. -/
noncomputable def inclusionSubalgebra {l k : ℕ} (d : Fin k → ℕ) {n : Fin l → ℕ}
    (Λ : Matrix (Fin l) (Fin k) ℕ) (hΛ : IsInclusionMatrix d n Λ) :
    StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n) :=
  (inclusionHom d Λ hΛ).range
/-- Definitional formula for `inclusionSubalgebra`. -/
theorem inclusionSubalgebra_def {l k : ℕ} (d : Fin k → ℕ) {n : Fin l → ℕ}
    (Λ : Matrix (Fin l) (Fin k) ℕ) (hΛ : IsInclusionMatrix d n Λ) :
    inclusionSubalgebra d Λ hΛ = (inclusionHom d Λ hΛ).range := rfl
/-- Membership characterization for `inclusionSubalgebra`. -/
@[simp, grind =] theorem mem_inclusionSubalgebra_iff {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} {hΛ : IsInclusionMatrix d n Λ}
    {X : CStarMatrix.MultiMatrixCStar n} :
    X ∈ inclusionSubalgebra d Λ hΛ ↔
      ∃ x : CStarMatrix.MultiMatrixCStar d, inclusionHom d Λ hΛ x = X := Iff.rfl

end InclusionSubalgebras

/-! ### Unitary-Conjugacy Classification of Multi-Matrix Subalgebras and Counterexample -/

section SubalgebraClassification

private def swapTwoMat : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.stdBasis 0 1 + CStarMatrix.stdBasis 1 0
private lemma star_swapTwoMat : star swapTwoMat = swapTwoMat := by
  simp only [swapTwoMat, star_add, CStarMatrix.star_stdBasis, add_comm]
private lemma swapTwoMat_mul_self : swapTwoMat * swapTwoMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapTwoMat, CStarMatrix.mul_apply]
/-- The Hadamard-rotated diagonal maximal abelian $*$-subalgebra
$\{a I_2 + b (E_{01} + E_{10}) : a, b \in \mathbb{C}\} \subseteq \mathrm{M}_{(2)}(\mathbb{C})$. -/
def hadamardDiagSubalgebra :
    StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ 2)) where
  carrier := {X | ∃ a b : ℂ,
    X 0 = a • 1 + b • (CStarMatrix.stdBasis 0 1 + CStarMatrix.stdBasis 1 0)}
  mul_mem' {X Y} hX hY := by
    obtain ⟨a₁, b₁, hx⟩ := hX; obtain ⟨a₂, b₂, hy⟩ := hY
    refine ⟨a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    change X 0 * Y 0 = (a₁ * a₂ + b₁ * b₂) • 1 + (a₁ * b₂ + b₁ * a₂) • swapTwoMat
    have hx' : X 0 = a₁ • 1 + b₁ • swapTwoMat := hx; have hy' : Y 0 = a₂ • 1 + b₂ • swapTwoMat := hy
    rw [hx', hy']
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      swapTwoMat_mul_self]
    module
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' {X Y} hX hY := by
    obtain ⟨a₁, b₁, hx⟩ := hX; obtain ⟨a₂, b₂, hy⟩ := hY
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩; change X 0 + Y 0 = _; rw [hx, hy]; module
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' c := ⟨c, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' {X} hX := by
    obtain ⟨a, b, hx⟩ := hX; refine ⟨star a, star b, ?_⟩
    change star (X 0) = star a • 1 + star b • swapTwoMat
    have hx' : X 0 = a • 1 + b • swapTwoMat := hx
    rw [hx', star_add, star_smul, star_smul, star_one, star_swapTwoMat]
/-- Definitional formula for the carrier of `hadamardDiagSubalgebra`. -/
theorem hadamardDiagSubalgebra_def :
    (hadamardDiagSubalgebra : Set (CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ 2))) =
      {X | ∃ a b : ℂ,
        X 0 = a • 1 + b • (CStarMatrix.stdBasis 0 1 + CStarMatrix.stdBasis 1 0)} := rfl
/-- Membership characterization for `hadamardDiagSubalgebra`. -/
@[simp, grind =] theorem mem_hadamardDiagSubalgebra_iff
    {X : CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ 2)} :
    X ∈ hadamardDiagSubalgebra ↔
      ∃ a b : ℂ, X 0 = a • 1 + b • (CStarMatrix.stdBasis 0 1 + CStarMatrix.stdBasis 1 0) :=
  Iff.rfl
/-- `hadamardDiagSubalgebra` is norm-closed as a subset of $\mathrm{M}_{(2)}(\mathbb{C})$. -/
theorem isClosed_hadamardDiagSubalgebra :
    IsClosed (hadamardDiagSubalgebra :
      Set (CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ 2))) :=
  hadamardDiagSubalgebra.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional

private lemma diag_eq_of_mem_hadamardDiagSubalgebra
    {X : CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ 2)} (hX : X ∈ hadamardDiagSubalgebra) :
    X 0 0 0 = X 0 1 1 := by
  obtain ⟨a, b, hx⟩ := mem_hadamardDiagSubalgebra_iff.mp hX
  rw [congrFun (congrFun hx 0) 0, congrFun (congrFun hx 1) 1]; simp

/-- Counterexample to literal equality $\mathcal{B} = \mathcal{B}(\vec{d}, \Lambda)$ without
unitary conjugation: `hadamardDiagSubalgebra` is a closed unital $*$-subalgebra of
$\mathrm{M}_{(2)}(\mathbb{C})$ not literally equal to `inclusionSubalgebra d Λ hΛ` for any
dimension tuple `d` and inclusion matrix `Λ`. -/
theorem not_exists_eq_inclusionSubalgebra_hadamardDiagSubalgebra :
    ¬ ∃ (k : ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin 1) (Fin k) ℕ)
      (hΛ : IsInclusionMatrix d (fun _ : Fin 1 ↦ 2) Λ),
      hadamardDiagSubalgebra = inclusionSubalgebra d Λ hΛ := by
  rintro ⟨k, d, Λ, hΛ, heq⟩
  have hsum : ∑ j : Fin k, Λ 0 j * d j = 2 := hΛ 0
  let e := CStarMatrix.bratteliBlockIndexEquiv (Λ 0) d (hΛ 0)
  by_cases hex : ∃ j₀ : Fin k, 0 < Λ 0 j₀ ∧ 2 ≤ d j₀
  · obtain ⟨j₀, hj₀_pos, hdj₀⟩ := hex
    have hle : Λ 0 j₀ * d j₀ ≤ 2 := hsum ▸
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (Λ 0 j * d j)) (Finset.mem_univ j₀)
    have hΛ1 : Λ 0 j₀ = 1 := by nlinarith
    let E₀ : CStarMatrix (Fin (d j₀)) (Fin (d j₀)) ℂ :=
      CStarMatrix.stdBasis ⟨0, by omega⟩ ⟨0, by omega⟩
    let x : CStarMatrix.MultiMatrixCStar d := CStarMatrix.piSingleNonUnitalStarAlgHom d j₀ E₀
    let Y : CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ 2) := inclusionHom d Λ hΛ x
    have hY_diag_eq : Y 0 0 0 = Y 0 1 1 :=
      diag_eq_of_mem_hadamardDiagSubalgebra (heq ▸ ⟨x, rfl⟩)
    have hY00_01 : Y 0 0 0 = 0 ∨ Y 0 0 0 = 1 := by
      let s := e.symm 0
      have hval : Y 0 0 0 = x s.1.1 s.2 s.2 := by
        change Matrix.blockDiagonal' (fun p : (Σ j : Fin k, Fin (Λ 0 j)) ↦
          CStarMatrix.ofMatrix.symm (x p.1)) s s = _
        rw [Matrix.blockDiagonal'_apply_eq]; rfl
      rw [hval]; by_cases hs : s.1.1 = j₀
      · subst hs
        simp only [x, E₀, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same,
          CStarMatrix.stdBasis_apply]
        by_cases h0 : (⟨0, by omega⟩ : Fin (d s.1.1)) = s.2 <;> [right; left] <;> simp [h0]
      · left; simp [x, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hs]
    have htr : Y 0 0 0 + Y 0 1 1 = 1 := by
      have h1 : (CStarMatrix.ofMatrix.symm (Y 0)).trace = Y 0 0 0 + Y 0 1 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; rfl
      rw [← h1]
      change (CStarMatrix.ofMatrix.symm
        (blockDiagHom d (fun j ↦ Λ 0 j) (hΛ.row_sum 0) x)).trace = 1
      rw [trace_blockDiagHom, Finset.sum_eq_single j₀]
      · simp only [x, E₀, hΛ1, Nat.cast_one, one_mul,
          CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same]
        rw [Matrix.trace, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d j₀))]
        · simp [CStarMatrix.stdBasis_apply]
        · intro b _ hb; simp [CStarMatrix.stdBasis_apply, hb.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; simp only [x, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hj]
        change (Λ 0 j : ℂ) * (0 : Matrix (Fin (d j)) (Fin (d j)) ℂ).trace = 0
        rw [Matrix.trace_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rcases hY00_01 with h0 | h1 <;> [rw [h0, ← hY_diag_eq, h0] at htr;
      rw [h1, ← hY_diag_eq, h1] at htr] <;> norm_num at htr
  · push Not at hex
    let S : CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ 2) := fun _ ↦ swapTwoMat
    obtain ⟨x, hx⟩ := mem_inclusionSubalgebra_iff.mp
      (heq ▸ mem_hadamardDiagSubalgebra_iff.mpr ⟨0, 1, by simp [S, swapTwoMat]⟩ :
        S ∈ inclusionSubalgebra d Λ hΛ)
    have hS01 : S 0 0 1 = 1 := by simp [S, swapTwoMat, CStarMatrix.stdBasis_apply]
    have hbd01 : inclusionHom d Λ hΛ x 0 0 1 = 0 := by
      let s₀ := e.symm 0; let s₁ := e.symm 1
      have hne_s : s₀ ≠ s₁ := fun h ↦ absurd (e.symm.injective h) (by decide)
      have hne_p : s₀.1 ≠ s₁.1 := fun hp_eq ↦ by
        rcases s₀ with ⟨⟨j, r⟩, a₀⟩; rcases s₁ with ⟨p₁, a₁⟩; dsimp at hp_eq; subst hp_eq
        have hd_le : d j ≤ 1 := Nat.lt_succ_iff.mp (hex j (Nat.zero_lt_of_lt r.isLt))
        have ha₀ : (a₀ : ℕ) < d j := a₀.2; have ha₁ : (a₁ : ℕ) < d j := a₁.2
        have ha_eq : a₀ = a₁ := Fin.ext (by omega)
        exact hne_s (by subst ha_eq; rfl)
      change Matrix.blockDiagonal' (fun p : (Σ j : Fin k, Fin (Λ 0 j)) ↦
        CStarMatrix.ofMatrix.symm (x p.1)) s₀ s₁ = 0
      exact Matrix.blockDiagonal'_apply_ne _ _ _ hne_p
    exact one_ne_zero (hS01.symm.trans (by rw [← hx, hbd01]))

/-- Corollary of `not_exists_eq_inclusionSubalgebra_hadamardDiagSubalgebra` under positive
summand count $k > 0$ and positive block sizes $d_j > 0$. -/
theorem not_exists_pos_eq_inclusionSubalgebra_hadamardDiagSubalgebra :
    ¬ ∃ (k : ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin 1) (Fin k) ℕ)
      (hΛ : IsInclusionMatrix d (fun _ : Fin 1 ↦ 2) Λ),
      0 < k ∧ (∀ j, 0 < d j) ∧ hadamardDiagSubalgebra = inclusionSubalgebra d Λ hΛ := by
  rintro ⟨k, d, Λ, hΛ, _, _, heq⟩
  exact not_exists_eq_inclusionSubalgebra_hadamardDiagSubalgebra ⟨k, d, Λ, hΛ, heq⟩

/-- **Unitary-conjugacy realization of unital $C^*$-subalgebras of
$\mathrm{M}_{\vec{n}}(\mathbb{C})$.** When every $n_i > 0$, every unital $*$-subalgebra
$B \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is unitarily conjugate to
`inclusionSubalgebra d Λ hΛ` for positive block sizes $d_j > 0$ (with $k > 0$ whenever $l > 0$). -/
theorem exists_unitary_conj_inclusionSubalgebra {l : ℕ} {n : Fin l → ℕ}
    (hn : ∀ i, 0 < n i) (B : StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n)) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
      (hΛ : IsInclusionMatrix d n Λ) (u : unitary (CStarMatrix.MultiMatrixCStar n)),
      (0 < l → 0 < k) ∧ (∀ j, 0 < d j) ∧
      B = (inclusionSubalgebra d Λ hΛ).map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom := by
  have hB_closed : IsClosed (B : Set (CStarMatrix.MultiMatrixCStar n)) :=
    B.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  let _ := StarSubalgebra.cstarAlgebra B (h_closed := hB_closed)
  have : FiniteDimensional ℂ B :=
    FiniteDimensional.of_injective B.subtype.toLinearMap Subtype.val_injective
  obtain ⟨k, d, hd, ⟨eB⟩⟩ := artin_wedderburn_cstar B
  have hk_pos : 0 < l → 0 < k := fun hl ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · let i₀ : Fin l := ⟨0, hl⟩
      have : Nonempty (Fin (n i₀)) := ⟨⟨0, hn i₀⟩⟩
      have h10 : (1 : B) ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) i₀ :
        (1 : CStarMatrix (Fin (n i₀)) (Fin (n i₀)) ℂ) = 0)
      have : Subsingleton (CStarMatrix.MultiMatrixCStar d) := ⟨fun _ _ ↦ funext fun j ↦ j.elim0⟩
      exact False.elim (h10 (eB.injective (Subsingleton.elim _ _)))
    · exact hk
  have : ∀ j, NeZero (d j) := fun j ↦ ⟨(hd j).ne'⟩
  have : ∀ i, NeZero (n i) := fun i ↦ ⟨(hn i).ne'⟩
  let φ : CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n :=
    B.subtype.comp eB.symm.toStarAlgHom
  obtain ⟨Λ, hΛ_raw, u, hu⟩ := CStarMatrix.exists_unitary_conj_bratteliMultiMatrixHom φ
  have hΛ : IsInclusionMatrix d n Λ := hΛ_raw
  refine ⟨k, d, Λ, hΛ, u, hk_pos, hd, ?_⟩; ext X; rw [StarSubalgebra.mem_map]
  refine ⟨fun hX ↦ ⟨inclusionHom d Λ hΛ (eB ⟨X, hX⟩), ⟨eB ⟨X, hX⟩, rfl⟩, ?_⟩, ?_⟩
  · change (u : CStarMatrix.MultiMatrixCStar n) *
      CStarMatrix.bratteliMultiMatrixHom Λ hΛ_raw (eB ⟨X, hX⟩) *
        star (u : CStarMatrix.MultiMatrixCStar n) = X
    rw [← hu (eB ⟨X, hX⟩)]
    change ((eB.symm (eB ⟨X, hX⟩) : B) : CStarMatrix.MultiMatrixCStar n) = X
    rw [eB.symm_apply_apply]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    change (u : CStarMatrix.MultiMatrixCStar n) * CStarMatrix.bratteliMultiMatrixHom Λ hΛ_raw x *
      star (u : CStarMatrix.MultiMatrixCStar n) ∈ B
    rw [← hu x]; exact (eB.symm x).2

/-- **Sharp characterization of closed unital $*$-subalgebras of
$\mathrm{M}_{\vec{n}}(\mathbb{C})$.** For $l > 0$ and $n_i > 0$, a subset
$S \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is the carrier of a closed unital $*$-subalgebra
if and only if $S = u \mathcal{B}(\vec{d}, \Lambda) u^*$ for some $k > 0$, $d_j > 0$, inclusion
matrix $\Lambda$ ($\Lambda \vec{d} = \vec{n}$), and unitary
$u \in \mathcal{U}(\mathrm{M}_{\vec{n}}(\mathbb{C}))$. -/
theorem subalgebra_multiMatrix_iff_exists_unitary_conj_inclusionSubalgebra
    {l : ℕ} {n : Fin l → ℕ} (hl : 0 < l) (hn : ∀ i, 0 < n i)
    (S : Set (CStarMatrix.MultiMatrixCStar n)) :
    (∃ B : StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n),
        IsClosed (B : Set (CStarMatrix.MultiMatrixCStar n)) ∧
        (B : Set (CStarMatrix.MultiMatrixCStar n)) = S) ↔
      ∃ (k : ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
        (hΛ : IsInclusionMatrix d n Λ) (u : unitary (CStarMatrix.MultiMatrixCStar n)),
        0 < k ∧ (∀ j, 0 < d j) ∧
        S = (((inclusionSubalgebra d Λ hΛ).map
          (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom :
            StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n)) :
              Set (CStarMatrix.MultiMatrixCStar n)) := by
  refine ⟨fun ⟨B, _, hBS⟩ ↦ ?_, fun ⟨k, d, Λ, hΛ, u, _, _, hS⟩ ↦ ?_⟩
  · obtain ⟨k, d, Λ, hΛ, u, hk, hd, hB⟩ := exists_unitary_conj_inclusionSubalgebra hn B
    exact ⟨k, d, Λ, hΛ, u, hk hl, hd, hBS.symm.trans (congrArg SetLike.coe hB)⟩
  · let B' := (inclusionSubalgebra d Λ hΛ).map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom
    exact ⟨B', B'.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional, hS.symm⟩

end SubalgebraClassification

/-! ### Direct Sums of Regular and Unitarily Regular Inclusions -/

section DirectSums

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module ℂ (A i)] (x : ∀ i, A i) :
    x = ∑ i : ι, LinearMap.single ℂ A i (x i) := by
  ext j; simp only [Finset.sum_apply, LinearMap.single_apply]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ Pi.single_eq_of_ne (M := A) (Ne.symm hij) (x i))
    (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same]

/-- Coordinatewise direct-sum unital $*$-subalgebra $\bigoplus_i B_i \subseteq \prod_i A_i$ of a
family of unital $*$-subalgebras $B_i \subseteq A_i$. -/
def piStarSubalgebra {ι : Type*} {A : ι → Type*} [∀ i, CStarAlgebra (A i)]
    (B : ∀ i, StarSubalgebra ℂ (A i)) : StarSubalgebra ℂ (∀ i, A i) where
  carrier := {x | ∀ i, x i ∈ B i}
  mul_mem' hx hy i := (B i).mul_mem (hx i) (hy i)
  one_mem' i := (B i).one_mem
  add_mem' hx hy i := (B i).add_mem (hx i) (hy i)
  zero_mem' i := (B i).zero_mem
  algebraMap_mem' r i := (B i).algebraMap_mem r
  star_mem' hx i := (B i).star_mem' (hx i)
/-- Definitional formula for the carrier of `piStarSubalgebra`. -/
theorem piStarSubalgebra_def {ι : Type*} {A : ι → Type*} [∀ i, CStarAlgebra (A i)]
    (B : ∀ i, StarSubalgebra ℂ (A i)) :
    (piStarSubalgebra B : Set (∀ i, A i)) = {x | ∀ i, x i ∈ B i} := rfl
/-- Membership characterization for `piStarSubalgebra`. -/
@[simp, grind =] theorem mem_piStarSubalgebra_iff {ι : Type*} {A : ι → Type*}
    [∀ i, CStarAlgebra (A i)] {B : ∀ i, StarSubalgebra ℂ (A i)} {x : ∀ i, A i} :
    x ∈ piStarSubalgebra B ↔ ∀ i, x i ∈ B i := Iff.rfl

/-- Direct sums of finite-dimensional regular unital $C^*$-inclusions $B_i \subseteq A_i$ are
regular in $\bigoplus_i A_i$. -/
theorem isRegular_piStarSubalgebra {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, CStarAlgebra (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    {B : ∀ i, StarSubalgebra ℂ (A i)} (hB : ∀ i, IsRegular (B i)) :
    IsRegular (piStarSubalgebra B) := by
  classical
  rw [isRegular_iff_span_groupoidNormalizer_eq_top, Submodule.eq_top_iff']
  have hsingle_gn : ∀ (i : ι) {v : A i}, v ∈ groupoidNormalizer (B i) →
      LinearMap.single ℂ A i v ∈ groupoidNormalizer (piStarSubalgebra B) := by
    intro i v hv; rw [mem_groupoidNormalizer_iff, mem_normalizer_iff] at hv ⊢
    refine ⟨⟨fun x hx ↦ mem_piStarSubalgebra_iff.mpr fun j ↦ ?_,
             fun x hx ↦ mem_piStarSubalgebra_iff.mpr fun j ↦ ?_⟩, funext fun j ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; simpa [LinearMap.single_apply, Pi.mul_apply, Pi.star_apply] using
          hv.1.1 (x j) (mem_piStarSubalgebra_iff.mp hx j)
      · simp [LinearMap.single_apply, Pi.single_eq_of_ne hji]
    · by_cases hji : j = i
      · subst hji; simpa [LinearMap.single_apply, Pi.mul_apply, Pi.star_apply] using
          hv.1.2 (x j) (mem_piStarSubalgebra_iff.mp hx j)
      · simp [LinearMap.single_apply, Pi.single_eq_of_ne hji]
    · by_cases hji : j = i
      · subst hji; simpa [LinearMap.single_apply, Pi.mul_apply, Pi.star_apply] using hv.2
      · simp [LinearMap.single_apply, Pi.single_eq_of_ne hji]
  have hsingle_all : ∀ (i : ι) (y : A i),
      LinearMap.single ℂ A i y ∈ Submodule.span ℂ (groupoidNormalizer (piStarSubalgebra B)) := by
    intro i y
    have hy : y ∈ Submodule.span ℂ (groupoidNormalizer (B i)) := by
      rw [(isRegular_iff_span_groupoidNormalizer_eq_top (B i)).mp (hB i)]; trivial
    exact Submodule.span_induction
      (p := fun z _ ↦
        LinearMap.single ℂ A i z ∈ Submodule.span ℂ (groupoidNormalizer (piStarSubalgebra B)))
      (fun v hv ↦ Submodule.subset_span (hsingle_gn i hv)) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hy
  intro x; rw [pi_eq_sum_single x]; exact Submodule.sum_mem _ fun i _ ↦ hsingle_all i (x i)

/-- Direct sums of finite-dimensional unitarily regular unital $C^*$-inclusions
$B_i \subseteq A_i$ are unitarily regular in $\bigoplus_i A_i$. -/
theorem isUnitaryRegular_piStarSubalgebra {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, CStarAlgebra (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    {B : ∀ i, StarSubalgebra ℂ (A i)} (hB : ∀ i, IsUnitaryRegular (B i)) :
    IsUnitaryRegular (piStarSubalgebra B) := by
  classical
  rw [isUnitaryRegular_iff_span_unitaryNormalizer_eq_top, Submodule.eq_top_iff']
  have hupd_mem : ∀ (i : ι) {w : A i}, w ∈ unitaryNormalizer (B i) →
      Function.update (1 : ∀ j, A j) i w ∈ unitaryNormalizer (piStarSubalgebra B) := by
    intro i w hw; rw [unitaryNormalizer_eq_unitary_inter_normalizer] at hw ⊢
    obtain ⟨hw_u, hw_n⟩ := hw; rw [mem_normalizer_iff] at hw_n
    obtain ⟨hw_l, hw_r⟩ := Unitary.mem_iff.mp hw_u
    refine ⟨Unitary.mem_iff.mpr ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩,
      mem_normalizer_iff.mpr ⟨fun x hx ↦ mem_piStarSubalgebra_iff.mpr fun j ↦ ?_,
        fun x hx ↦ mem_piStarSubalgebra_iff.mpr fun j ↦ ?_⟩⟩
    · by_cases hji : j = i <;> [subst hji; skip]
      · simpa [Function.update_self] using hw_l
      · simp [Function.update_of_ne hji]
    · by_cases hji : j = i <;> [subst hji; skip]
      · simpa [Function.update_self] using hw_r
      · simp [Function.update_of_ne hji]
    · by_cases hji : j = i <;> [subst hji; skip]
      · simpa [Function.update_self] using hw_n.1 (x j) (mem_piStarSubalgebra_iff.mp hx j)
      · simpa [Function.update_of_ne hji] using mem_piStarSubalgebra_iff.mp hx j
    · by_cases hji : j = i <;> [subst hji; skip]
      · simpa [Function.update_self] using hw_n.2 (x j) (mem_piStarSubalgebra_iff.mp hx j)
      · simpa [Function.update_of_ne hji] using mem_piStarSubalgebra_iff.mp hx j
  have hneg_mem : ∀ (i : ι) {u : A i}, u ∈ unitaryNormalizer (B i) →
      -u ∈ unitaryNormalizer (B i) := by
    intro i u hu; rw [unitaryNormalizer_eq_unitary_inter_normalizer] at hu ⊢
    obtain ⟨hu_u, hu_n⟩ := hu; obtain ⟨hu_l, hu_r⟩ := Unitary.mem_iff.mp hu_u
    rw [mem_normalizer_iff] at hu_n
    exact ⟨Unitary.mem_iff.mpr ⟨by simpa using hu_l, by simpa using hu_r⟩,
      mem_normalizer_iff.mpr
        ⟨fun b hb ↦ by simpa using hu_n.1 b hb, fun b hb ↦ by simpa using hu_n.2 b hb⟩⟩
  have hsingle_un : ∀ (i : ι) {u : A i}, u ∈ unitaryNormalizer (B i) →
      LinearMap.single ℂ A i u ∈ Submodule.span ℂ (unitaryNormalizer (piStarSubalgebra B)) := by
    intro i u hu
    have heq : LinearMap.single ℂ A i u =
        (2⁻¹ : ℂ) • (Function.update (1 : ∀ j, A j) i u -
          Function.update (1 : ∀ j, A j) i (-u)) := by
      ext j; by_cases hji : j = i
      · subst hji
        simp only [LinearMap.single_apply, Pi.single_eq_same, Pi.smul_apply, Pi.sub_apply,
          Function.update_self, sub_neg_eq_add, ← two_smul ℂ u, smul_smul]; norm_num
      · simp [LinearMap.single_apply, Pi.single_eq_of_ne hji, Function.update_of_ne hji]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span (hupd_mem i hu))
      (Submodule.subset_span (hupd_mem i (hneg_mem i hu))))
  have hsingle_all : ∀ (i : ι) (y : A i),
      LinearMap.single ℂ A i y ∈ Submodule.span ℂ (unitaryNormalizer (piStarSubalgebra B)) := by
    intro i y
    have hy : y ∈ Submodule.span ℂ (unitaryNormalizer (B i)) := by
      rw [(isUnitaryRegular_iff_span_unitaryNormalizer_eq_top (B i)).mp (hB i)]; trivial
    exact Submodule.span_induction
      (p := fun z _ ↦
        LinearMap.single ℂ A i z ∈ Submodule.span ℂ (unitaryNormalizer (piStarSubalgebra B)))
      (fun u hu ↦ hsingle_un i hu) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hy
  intro x; rw [pi_eq_sum_single x]; exact Submodule.sum_mem _ fun i _ ↦ hsingle_all i (x i)

/-- Counterexample to the converse of direct-sum regularity preservation: the diagonal scalar
inclusion $\mathbb{C} \subseteq \mathrm{M}_2(\mathbb{C}) \oplus \mathrm{M}_3(\mathbb{C})$ with
inclusion matrix $\Lambda = (2, 3)^T$ is unitarily regular (hence regular), yet does not split as
a direct sum $B_0 \oplus B_1$ of unital $*$-subalgebras. -/
theorem remark_5_5_not_direct_sum :
    let d : Fin 1 → ℕ := ![1]; let n : Fin 2 → ℕ := ![2, 3]
    let Λ : Matrix (Fin 2) (Fin 1) ℕ := Matrix.of ![![2], ![3]]
    let hΛ : IsInclusionMatrix d n Λ := by decide
    IsUnitaryRegular (inclusionSubalgebra d Λ hΛ) ∧
      IsRegular (inclusionSubalgebra d Λ hΛ) ∧
      ¬ ∃ (B₀ : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
          (B₁ : StarSubalgebra ℂ (CStarMatrix (Fin 3) (Fin 3) ℂ)),
          ∀ x : CStarMatrix.MultiMatrixCStar n,
            x ∈ inclusionSubalgebra d Λ hΛ ↔ x 0 ∈ B₀ ∧ x 1 ∈ B₁ := by
  dsimp only
  let d : Fin 1 → ℕ := ![1]; let n : Fin 2 → ℕ := ![2, 3]
  let Λ : Matrix (Fin 2) (Fin 1) ℕ := Matrix.of ![![2], ![3]]
  have hΛ : IsInclusionMatrix d n Λ := by decide
  let B := inclusionSubalgebra d Λ hΛ; let a₀ : Fin (d 0) := ⟨0, by decide⟩
  have hscalar : ∀ z : CStarMatrix.MultiMatrixCStar d,
      inclusionHom d Λ hΛ z = (z 0 a₀ a₀) • 1 := fun z ↦ by
    let c : ℂ := z 0 a₀ a₀
    have hz : z = c • 1 := by ext j a b; fin_cases j; fin_cases a; fin_cases b; simp [c, a₀]
    change inclusionHom d Λ hΛ z = c • 1; rw [hz, map_smul, map_one]
  have hu : IsUnitaryRegular B := by
    rw [isUnitaryRegular_iff_span_unitaryNormalizer_eq_top, Submodule.eq_top_iff']
    have hunit_sub : (unitary (CStarMatrix.MultiMatrixCStar n) : Set _) ⊆ unitaryNormalizer B := by
      intro u hu_mem; rw [unitaryNormalizer_eq_unitary_inter_normalizer]
      obtain ⟨hu_l, hu_r⟩ := Unitary.mem_iff.mp hu_mem
      refine ⟨hu_mem, mem_normalizer_iff.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩⟩
      · obtain ⟨z, rfl⟩ := mem_inclusionSubalgebra_iff.mp hb; let c : ℂ := z 0 a₀ a₀
        change u * inclusionHom d Λ hΛ z * star u ∈ B
        rw [hscalar z]; change u * (c • 1) * star u ∈ B
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hu_r]; exact ⟨z, hscalar z⟩
      · obtain ⟨z, rfl⟩ := mem_inclusionSubalgebra_iff.mp hb; let c : ℂ := z 0 a₀ a₀
        change star u * inclusionHom d Λ hΛ z * u ∈ B
        rw [hscalar z]; change star u * (c • 1) * u ∈ B
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hu_l]; exact ⟨z, hscalar z⟩
    intro x; exact Submodule.span_mono hunit_sub (by rw [CStarAlgebra.span_unitary]; trivial)
  refine ⟨hu, hu.isRegular, ?_⟩
  rintro ⟨B₀, B₁, hsplit⟩; classical
  let y : CStarMatrix.MultiMatrixCStar n := Pi.single 0 1
  have hy0 : y 0 ∈ B₀ := by dsimp [y]; rw [Pi.single_eq_same]; exact B₀.one_mem
  have hy1 : y 1 ∈ B₁ := by
    dsimp [y]; rw [Pi.single_eq_of_ne (M := fun i ↦ CStarMatrix (Fin (n i)) (Fin (n i)) ℂ)
      (by decide : (1 : Fin 2) ≠ 0)]; exact B₁.zero_mem
  obtain ⟨z, hz⟩ := mem_inclusionSubalgebra_iff.mp ((hsplit y).mpr ⟨hy0, hy1⟩)
  rw [hscalar z] at hz
  have hc1 : z 0 a₀ a₀ = 1 := by
    simpa [y, CStarMatrix.one_apply] using
      congrFun (congrFun (congrFun hz 0) (⟨0, by decide⟩ : Fin (n 0))) ⟨0, by decide⟩
  have hc0 : z 0 a₀ a₀ = 0 := by
    simpa [y, Pi.single_eq_of_ne (M := fun i ↦ CStarMatrix (Fin (n i)) (Fin (n i)) ℂ)
      (by decide : (1 : Fin 2) ≠ 0), CStarMatrix.one_apply] using
      congrFun (congrFun (congrFun hz 1) (⟨0, by decide⟩ : Fin (n 1))) ⟨0, by decide⟩
  exact one_ne_zero (hc1.symm.trans hc0)

end DirectSums

/-! ### Central Projection Cut-Downs and Row Cut-Downs -/

section CentralCutDowns

/-- Unital $*$-homomorphism $a \mapsto p a p$ from a $C^*$-algebra $A$ onto the projection corner
`hp.corner` ($p A p$) determined by a central $*$-projection $p \in Z(A)$. -/
noncomputable def centralCutDownHom {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p) : A →⋆ₐ[ℂ] hp.corner where
  toFun a := ⟨p * a * p, hp.mul_mem_corner a⟩
  map_one' := Subtype.ext <| by simp [hp.isIdempotentElem.eq]
  map_mul' a b := Subtype.ext <| by
    change p * (a * b) * p = (p * a * p) * (p * b * p)
    have hp_mul : ∀ x : A, p * x * p = p * x := fun x ↦ by
      rw [hp_comm x, mul_assoc, hp.isIdempotentElem.eq, ← hp_comm x]
    rw [hp_mul a, hp_mul b, hp_mul (a * b), ← mul_assoc (p * a) p b, mul_assoc p a p,
      ← hp_comm a, ← mul_assoc p p a, hp.isIdempotentElem.eq, mul_assoc]
  map_zero' := Subtype.ext <| by simp
  map_add' a b := Subtype.ext <| by
    change p * (a + b) * p = p * a * p + p * b * p; rw [mul_add, add_mul]
  commutes' r := Subtype.ext <| by
    change p * algebraMap ℂ A r * p = r • p
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      hp.isIdempotentElem.eq]
  map_star' a := Subtype.ext <| by
    change p * star a * p = star (p * a * p)
    rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq, mul_assoc]
/-- Definitional formula for `centralCutDownHom` on elements. -/
theorem centralCutDownHom_def {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p) (a : A) :
    centralCutDownHom hp hp_comm a = ⟨p * a * p, hp.mul_mem_corner a⟩ := rfl
/-- Evaluation of `centralCutDownHom` inside the ambient $C^*$-algebra $A$. -/
@[simp, grind =] theorem coe_centralCutDownHom_apply {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p) (a : A) :
    (centralCutDownHom hp hp_comm a : A) = p * a * p := rfl

private lemma centralCutDownHom_surjective {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p) :
    Function.Surjective (centralCutDownHom hp hp_comm) :=
  fun y ↦ ⟨y.1, Subtype.ext (hp.mem_corner_iff.mp y.2)⟩
private lemma centralCutDownHom_continuous {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p) :
    Continuous (centralCutDownHom hp hp_comm) :=
  Continuous.subtype_mk ((continuous_const_mul p).mul_const p) fun a ↦ hp.mul_mem_corner a

/-- Central cut-down unital $*$-subalgebra $p B \subseteq p A p$ (`hp.corner`) obtained as the
image of $B \subseteq A$ under `centralCutDownHom hp hp_comm`. -/
noncomputable def cutDownSubalgebra {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p)
    (B : StarSubalgebra ℂ A) : StarSubalgebra ℂ hp.corner :=
  B.map (centralCutDownHom hp hp_comm)
/-- Definitional formula for `cutDownSubalgebra`. -/
theorem cutDownSubalgebra_def {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p) (B : StarSubalgebra ℂ A) :
    cutDownSubalgebra hp hp_comm B = B.map (centralCutDownHom hp hp_comm) := rfl
/-- Membership characterization for `cutDownSubalgebra`. -/
@[simp, grind =] theorem mem_cutDownSubalgebra_iff {A : Type*} [CStarAlgebra A] {p : A}
    {hp : IsStarProjection p} {hp_comm : ∀ a : A, p * a = a * p}
    {B : StarSubalgebra ℂ A} {y : hp.corner} :
    y ∈ cutDownSubalgebra hp hp_comm B ↔
      ∃ b ∈ B, centralCutDownHom hp hp_comm b = y := StarSubalgebra.mem_map

/-- Cutting down by a central $*$-projection $p \in Z(A)$ maps `normalizer B` into
`normalizer (cutDownSubalgebra hp hp_comm B)`. -/
theorem image_normalizer_centralCutDownHom_subset {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p) (B : StarSubalgebra ℂ A) :
    centralCutDownHom hp hp_comm '' normalizer B ⊆ normalizer (cutDownSubalgebra hp hp_comm B) := by
  rintro _ ⟨v, hv, rfl⟩; rw [mem_normalizer_iff] at hv ⊢
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩ <;> obtain ⟨b, hb, rfl⟩ := mem_cutDownSubalgebra_iff.mp hc
  · exact mem_cutDownSubalgebra_iff.mpr ⟨v * b * star v, hv.1 b hb, by simp [map_mul, map_star]⟩
  · exact mem_cutDownSubalgebra_iff.mpr ⟨star v * b * v, hv.2 b hb, by simp [map_mul, map_star]⟩
/-- Cutting down by a central $*$-projection $p \in Z(A)$ maps `groupoidNormalizer B` into
`groupoidNormalizer (cutDownSubalgebra hp hp_comm B)`. -/
theorem image_groupoidNormalizer_centralCutDownHom_subset {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p) (B : StarSubalgebra ℂ A) :
    centralCutDownHom hp hp_comm '' groupoidNormalizer B ⊆
      groupoidNormalizer (cutDownSubalgebra hp hp_comm B) := by
  let f := centralCutDownHom hp hp_comm; rintro _ ⟨v, hv, rfl⟩
  rw [mem_groupoidNormalizer_iff] at hv ⊢
  exact ⟨image_normalizer_centralCutDownHom_subset hp hp_comm B ⟨v, hv.1, rfl⟩,
    by simpa [f, map_mul, map_star] using congrArg f hv.2⟩
/-- Cutting down by a central $*$-projection $p \in Z(A)$ maps `unitaryNormalizer B` into
`unitaryNormalizer (cutDownSubalgebra hp hp_comm B)`. -/
theorem image_unitaryNormalizer_centralCutDownHom_subset {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p) (B : StarSubalgebra ℂ A) :
    centralCutDownHom hp hp_comm '' unitaryNormalizer B ⊆
      unitaryNormalizer (cutDownSubalgebra hp hp_comm B) := by
  let f := centralCutDownHom hp hp_comm; rintro _ ⟨u, hu, rfl⟩
  rw [unitaryNormalizer_eq_unitary_inter_normalizer] at hu ⊢
  obtain ⟨hu_u, hu_n⟩ := hu; obtain ⟨hu_l, hu_r⟩ := Unitary.mem_iff.mp hu_u
  exact ⟨Unitary.mem_iff.mpr
      ⟨by simpa [f, map_mul, map_star] using congrArg f hu_l,
       by simpa [f, map_mul, map_star] using congrArg f hu_r⟩,
    image_normalizer_centralCutDownHom_subset hp hp_comm B ⟨u, hu_n, rfl⟩⟩

private lemma cstarGen_image_eq_top_of_surjective {A C : Type*} [CStarAlgebra A] [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    {S : Set A} (hS : cstarGen S = ⊤) : cstarGen (f '' S) = ⊤ := by
  rw [eq_top_iff]; intro y _; obtain ⟨a, rfl⟩ := hf_surj y
  let K : NonUnitalStarSubalgebra ℂ A := (cstarGen (f '' S)).comap f.toNonUnitalStarAlgHom
  have hle : cstarGen S ≤ K := by
    rw [cstarGen_def]
    exact NonUnitalStarSubalgebra.topologicalClosure_minimal _
      (NonUnitalStarAlgebra.adjoin_le fun s hs ↦ subset_cstarGen (f '' S) ⟨s, hs, rfl⟩)
      ((isClosed_cstarGen (f '' S)).preimage hf_cont)
  exact hle (by rw [hS]; trivial)

/-- If $B \subseteq A$ is regular and $p \in Z(A)$ is a central $*$-projection, then
`cutDownSubalgebra hp hp_comm B` is regular in `hp.corner`. -/
theorem isRegular_cutDownSubalgebra {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p)
    {B : StarSubalgebra ℂ A} (hreg : IsRegular B) :
    IsRegular (cutDownSubalgebra hp hp_comm B) := by
  rw [isRegular_iff] at hreg ⊢
  rw [eq_top_iff, ← cstarGen_image_eq_top_of_surjective (centralCutDownHom hp hp_comm)
    (centralCutDownHom_continuous hp hp_comm) (centralCutDownHom_surjective hp hp_comm) hreg]
  exact cstarGen_mono (image_normalizer_centralCutDownHom_subset hp hp_comm B)
/-- If $B \subseteq A$ is groupoid regular and $p \in Z(A)$ is a central $*$-projection, then
`cutDownSubalgebra hp hp_comm B` is groupoid regular in `hp.corner`. -/
theorem isGroupoidRegular_cutDownSubalgebra {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p)
    {B : StarSubalgebra ℂ A} (hreg : IsGroupoidRegular B) :
    IsGroupoidRegular (cutDownSubalgebra hp hp_comm B) := by
  rw [isGroupoidRegular_iff] at hreg ⊢
  rw [eq_top_iff, ← cstarGen_image_eq_top_of_surjective (centralCutDownHom hp hp_comm)
    (centralCutDownHom_continuous hp hp_comm) (centralCutDownHom_surjective hp hp_comm) hreg]
  exact cstarGen_mono (image_groupoidNormalizer_centralCutDownHom_subset hp hp_comm B)
/-- If $B \subseteq A$ is unitarily regular and $p \in Z(A)$ is a central $*$-projection, then
`cutDownSubalgebra hp hp_comm B` is unitarily regular in `hp.corner`. -/
theorem isUnitaryRegular_cutDownSubalgebra {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (hp_comm : ∀ a : A, p * a = a * p)
    {B : StarSubalgebra ℂ A} (hreg : IsUnitaryRegular B) :
    IsUnitaryRegular (cutDownSubalgebra hp hp_comm B) := by
  rw [isUnitaryRegular_iff] at hreg ⊢
  rw [eq_top_iff, ← cstarGen_image_eq_top_of_surjective (centralCutDownHom hp hp_comm)
    (centralCutDownHom_continuous hp hp_comm) (centralCutDownHom_surjective hp hp_comm) hreg]
  exact cstarGen_mono (image_unitaryNormalizer_centralCutDownHom_subset hp hp_comm B)

private lemma rowCentralProj_data {l : ℕ} (n : Fin l → ℕ) (i : Fin l) :
    ∃ (p : CStarMatrix.MultiMatrixCStar n) (hp : IsStarProjection p)
      (hp_comm : ∀ a : CStarMatrix.MultiMatrixCStar n, p * a = a * p)
      (e : hp.corner ≃⋆ₐ[ℂ] CStarMatrix (Fin (n i)) (Fin (n i)) ℂ),
      ∀ a : CStarMatrix.MultiMatrixCStar n, e (centralCutDownHom hp hp_comm a) = a i := by
  classical
  let p : CStarMatrix.MultiMatrixCStar n := Pi.single i 1
  have hp : IsStarProjection p :=
    ⟨funext fun j ↦ by by_cases h : j = i <;> [subst h; simp [p, Pi.single_eq_of_ne h]]; simp [p],
     funext fun j ↦ by by_cases h : j = i <;> [subst h; simp [p, Pi.single_eq_of_ne h]]; simp [p]⟩
  have hp_comm : ∀ a : CStarMatrix.MultiMatrixCStar n, p * a = a * p := fun a ↦
    funext fun j ↦ by by_cases h : j = i <;> [subst h; simp [p, Pi.single_eq_of_ne h]]; simp [p]
  let e : hp.corner ≃⋆ₐ[ℂ] CStarMatrix (Fin (n i)) (Fin (n i)) ℂ :=
    { toFun := fun y ↦ y.1 i
      invFun := fun M ↦ ⟨Pi.single i M, hp.mem_corner_iff.mpr <| funext fun j ↦ by
        by_cases h : j = i <;> [subst h; simp [p, Pi.single_eq_of_ne h]]; simp [p]⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun j ↦ by
        by_cases h : j = i
        · subst h; simp
        · simpa [p, Pi.single_eq_of_ne h] using congrFun (hp.mem_corner_iff.mp y.2) j
      right_inv := fun M ↦ by simp
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  exact ⟨p, hp, hp_comm, e, fun a ↦ by change (p * a * p) i = a i; simp [p]⟩

private lemma map_cutDown_inclusionSubalgebra_eq_blockDiagSubalgebra
    {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ}
    (hΛ : IsInclusionMatrix d n Λ) (i : Fin l) {p : CStarMatrix.MultiMatrixCStar n}
    (hp : IsStarProjection p) (hp_comm : ∀ a : CStarMatrix.MultiMatrixCStar n, p * a = a * p)
    (e : hp.corner ≃⋆ₐ[ℂ] CStarMatrix (Fin (n i)) (Fin (n i)) ℂ)
    (he : ∀ a : CStarMatrix.MultiMatrixCStar n, e (centralCutDownHom hp hp_comm a) = a i) :
    (cutDownSubalgebra hp hp_comm (inclusionSubalgebra d Λ hΛ)).map e.toStarAlgHom =
      blockDiagSubalgebra d (fun j ↦ Λ i j) (hΛ.row_sum i) := by
  ext X
  simp only [StarSubalgebra.mem_map, mem_cutDownSubalgebra_iff, mem_inclusionSubalgebra_iff,
    mem_blockDiagSubalgebra_iff]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨centralCutDownHom hp hp_comm (inclusionHom d Λ hΛ x),
    ⟨inclusionHom d Λ hΛ x, ⟨x, rfl⟩, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, (he (inclusionHom d Λ hΛ x)).symm⟩
  · change e (centralCutDownHom hp hp_comm (inclusionHom d Λ hΛ x)) = X
    rw [he, inclusionHom_apply, hx]

/-- If `inclusionSubalgebra d Λ hΛ` is regular in $\mathrm{M}_{\vec{n}}(\mathbb{C})$, then every
row cut-down `blockDiagSubalgebra d (fun j ↦ Λ i j) (hΛ.row_sum i)` is regular in
$\mathrm{M}_{n_i}(\mathbb{C})$. -/
theorem isRegular_blockDiagSubalgebra_row_of_isRegular_inclusionSubalgebra
    {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ}
    (hΛ : IsInclusionMatrix d n Λ) (hreg : IsRegular (inclusionSubalgebra d Λ hΛ)) (i : Fin l) :
    IsRegular (blockDiagSubalgebra d (fun j ↦ Λ i j) (hΛ.row_sum i)) := by
  obtain ⟨p, hp, hp_comm, e, he⟩ := rowCentralProj_data n i
  rw [← map_cutDown_inclusionSubalgebra_eq_blockDiagSubalgebra hΛ i hp hp_comm e he,
    isRegular_map_starAlgEquiv_iff]
  exact isRegular_cutDownSubalgebra hp hp_comm hreg
/-- If `inclusionSubalgebra d Λ hΛ` is unitarily regular in $\mathrm{M}_{\vec{n}}(\mathbb{C})$,
then every row cut-down `blockDiagSubalgebra d (fun j ↦ Λ i j) (hΛ.row_sum i)` is unitarily
regular in $\mathrm{M}_{n_i}(\mathbb{C})$. -/
theorem isUnitaryRegular_blockDiagSubalgebra_row_of_isUnitaryRegular_inclusionSubalgebra
    {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ}
    (hΛ : IsInclusionMatrix d n Λ) (hreg : IsUnitaryRegular (inclusionSubalgebra d Λ hΛ))
    (i : Fin l) :
    IsUnitaryRegular (blockDiagSubalgebra d (fun j ↦ Λ i j) (hΛ.row_sum i)) := by
  obtain ⟨p, hp, hp_comm, e, he⟩ := rowCentralProj_data n i
  rw [← map_cutDown_inclusionSubalgebra_eq_blockDiagSubalgebra hΛ i hp hp_comm e he,
    isUnitaryRegular_map_starAlgEquiv_iff]
  exact isUnitaryRegular_cutDownSubalgebra hp hp_comm hreg

end CentralCutDowns

/-! ### Column-Equality Obstruction and Non-Regular Examples -/

section ColumnObstruction

private lemma injective_inclusionHom_piSingle {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ : IsInclusionMatrix d n Λ) {i₀ : Fin l} {c : Fin k}
    (hc : 0 < Λ i₀ c) :
    Function.Injective
      (fun M : CStarMatrix (Fin (d c)) (Fin (d c)) ℂ ↦
        inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c M)) := by
  intro M₁ M₂ h12; dsimp at h12
  let Δ := M₁ - M₂
  let y := CStarMatrix.piSingleNonUnitalStarAlgHom d c Δ
  have hy0 : inclusionHom d Λ hΛ y = 0 := by
    change inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c (M₁ - M₂)) = 0
    rw [map_sub, map_sub, h12, sub_self]
  have hstar0 : inclusionHom d Λ hΛ (star y * y) i₀ = 0 := by rw [map_mul, hy0, mul_zero]; rfl
  have htr0 : (CStarMatrix.ofMatrix.symm (inclusionHom d Λ hΛ (star y * y) i₀)).trace = 0 := by
    rw [hstar0]; exact Matrix.trace_zero (Fin (n i₀)) ℂ
  rw [inclusionHom_apply, trace_blockDiagHom, Finset.sum_eq_single c] at htr0
  · simp only [y, Pi.mul_apply, Pi.star_apply,
      CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same] at htr0
    have htr_Δ : (CStarMatrix.ofMatrix.symm (star Δ * Δ)).trace =
        ∑ a : Fin (d c), ∑ b : Fin (d c), ((‖Δ b a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply,
        CStarMatrix.mul_apply, CStarMatrix.star_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      change starRingEnd ℂ (Δ b a) * Δ b a = ((‖Δ b a‖ ^ 2 : ℝ) : ℂ)
      rw [RCLike.conj_mul]; norm_cast
    have htr_zero : (CStarMatrix.ofMatrix.symm (star Δ * Δ)).trace = 0 :=
      (mul_eq_zero.mp htr0).resolve_left (Nat.cast_ne_zero.mpr hc.ne')
    have hre : ∑ a : Fin (d c), ∑ b : Fin (d c), ‖Δ b a‖ ^ 2 = 0 := by
      simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using
        congrArg Complex.re (htr_Δ.symm.trans htr_zero)
    have hΔ0 : Δ = 0 := CStarMatrix.ext fun b a ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hre a (Finset.mem_univ a))
        b (Finset.mem_univ b)
    exact sub_eq_zero.mp hΔ0
  · intro j _ hjc
    simp only [y, Pi.mul_apply, Pi.star_apply,
      CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hjc, mul_zero]
    change (Λ i₀ j : ℂ) * (0 : Matrix (Fin (d j)) (Fin (d j)) ℂ).trace = 0
    rw [Matrix.trace_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ c) h

private def subalgCornerSubmodule {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (P : A) :
    Submodule ℂ A where
  carrier := {X : A | X ∈ B ∧ P * X * P = X}
  add_mem' h₁ h₂ := ⟨B.add_mem h₁.1 h₂.1, by rw [mul_add, add_mul, h₁.2, h₂.2]⟩
  zero_mem' := ⟨B.zero_mem, by simp⟩
  smul_mem' c {_} hX := ⟨SMulMemClass.smul_mem c hX.1, by rw [mul_smul_comm, smul_mul_assoc, hX.2]⟩

private lemma finrank_subalgCorner_single {l k q : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ : IsInclusionMatrix d n Λ) {i₀ : Fin l} {c : Fin k}
    (hc : 0 < Λ i₀ c) {Q_c : CStarMatrix (Fin (d c)) (Fin (d c)) ℂ}
    (W : Matrix (Fin (d c)) (Fin q) ℂ) (hW_left : Wᴴ * W = 1)
    (hW_right : W * Wᴴ = CStarMatrix.ofMatrix.symm Q_c) :
    Module.finrank ℂ (subalgCornerSubmodule (inclusionSubalgebra d Λ hΛ)
      (inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c Q_c))) = q * q := by
  let B := inclusionSubalgebra d Λ hΛ
  let R := inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c Q_c)
  let emb : CStarMatrix (Fin q) (Fin q) ℂ → CStarMatrix (Fin (d c)) (Fin (d c)) ℂ :=
    fun M ↦ CStarMatrix.ofMatrix (W * CStarMatrix.ofMatrix.symm M * Wᴴ)
  have hemb_R : ∀ M, Q_c * emb M * Q_c = emb M := fun M ↦ by
    apply CStarMatrix.ofMatrix.symm.injective
    change CStarMatrix.ofMatrix.symm Q_c * (W * CStarMatrix.ofMatrix.symm M * Wᴴ) *
      CStarMatrix.ofMatrix.symm Q_c = W * CStarMatrix.ofMatrix.symm M * Wᴴ
    calc CStarMatrix.ofMatrix.symm Q_c * (W * CStarMatrix.ofMatrix.symm M * Wᴴ) *
          CStarMatrix.ofMatrix.symm Q_c
        = W * ((Wᴴ * W) * CStarMatrix.ofMatrix.symm M * (Wᴴ * W)) * Wᴴ := by
          rw [← hW_right]; simp only [Matrix.mul_assoc]
      _ = W * CStarMatrix.ofMatrix.symm M * Wᴴ := by rw [hW_left, Matrix.one_mul, Matrix.mul_one]
  let f : CStarMatrix (Fin q) (Fin q) ℂ →ₗ[ℂ] subalgCornerSubmodule B R :=
    { toFun := fun M ↦
        ⟨inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c (emb M)), ⟨_, rfl⟩, by
          dsimp [R]; rw [← map_mul, ← map_mul,
            ← map_mul (CStarMatrix.piSingleNonUnitalStarAlgHom d c),
            ← map_mul (CStarMatrix.piSingleNonUnitalStarAlgHom d c), hemb_R]⟩
      map_add' := fun M₁ M₂ ↦ Subtype.ext <| by
        have hadd : emb (M₁ + M₂) = emb M₁ + emb M₂ := CStarMatrix.ofMatrix.symm.injective <| by
          change W * (CStarMatrix.ofMatrix.symm M₁ + CStarMatrix.ofMatrix.symm M₂) * Wᴴ = _
          rw [Matrix.mul_add, Matrix.add_mul]; rfl
        change inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c (emb (M₁ + M₂))) =
          inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c (emb M₁)) +
            inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c (emb M₂))
        rw [hadd, map_add, map_add]
      map_smul' := fun r M ↦ Subtype.ext <| by
        have hsmul : emb (r • M) = r • emb M := CStarMatrix.ofMatrix.symm.injective <| by
          change W * (r • CStarMatrix.ofMatrix.symm M) * Wᴴ = _
          rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
        change inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c (emb (r • M))) =
          r • inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c (emb M))
        rw [hsmul, map_smul, map_smul] }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun M₁ M₂ h12 ↦ ?_, fun ⟨X, hXB, hRXR⟩ ↦ ?_⟩
    · have hmat : W * CStarMatrix.ofMatrix.symm M₁ * Wᴴ =
          W * CStarMatrix.ofMatrix.symm M₂ * Wᴴ :=
        congrArg CStarMatrix.ofMatrix.symm
          (injective_inclusionHom_piSingle hΛ hc (congrArg Subtype.val h12))
      apply CStarMatrix.ofMatrix.symm.injective
      calc CStarMatrix.ofMatrix.symm M₁
          = (Wᴴ * W) * CStarMatrix.ofMatrix.symm M₁ * (Wᴴ * W) := by
            rw [hW_left, Matrix.one_mul, Matrix.mul_one]
        _ = Wᴴ * (W * CStarMatrix.ofMatrix.symm M₁ * Wᴴ) * W := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * (W * CStarMatrix.ofMatrix.symm M₂ * Wᴴ) * W := by rw [hmat]
        _ = (Wᴴ * W) * CStarMatrix.ofMatrix.symm M₂ * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = CStarMatrix.ofMatrix.symm M₂ := by rw [hW_left, Matrix.one_mul, Matrix.mul_one]
    · obtain ⟨z, rfl⟩ := mem_inclusionSubalgebra_iff.mp hXB
      refine ⟨CStarMatrix.ofMatrix (Wᴴ * CStarMatrix.ofMatrix.symm (z c) * W),
        Subtype.ext (Eq.trans ?_ hRXR)⟩
      dsimp [f, R]; rw [← map_mul, ← map_mul]
      congr 1; refine funext fun j ↦ ?_
      by_cases hjc : j = c
      · subst hjc
        simp only [Pi.mul_apply, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same]
        apply CStarMatrix.ofMatrix.symm.injective
        change W * (Wᴴ * CStarMatrix.ofMatrix.symm (z j) * W) * Wᴴ =
          CStarMatrix.ofMatrix.symm Q_c * CStarMatrix.ofMatrix.symm (z j) *
            CStarMatrix.ofMatrix.symm Q_c
        rw [← hW_right]; simp only [Matrix.mul_assoc]
      · simp [Pi.mul_apply, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hjc]
  rw [(LinearEquiv.ofBijective f hf_bij).symm.finrank_eq,
    (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin q) (n := Fin q)).finrank_eq.symm]
  have hcur := (LinearEquiv.curry ℂ ℂ (Fin q) (Fin q)).finrank_eq.symm
  change Module.finrank ℂ (Fin q → Fin q → ℂ) = q * q
  rw [hcur, Module.finrank_pi (R := ℂ)]; simp

/-- **Column-equality obstruction to regularity.** If `inclusionSubalgebra d Λ hΛ` ($d_j > 0$) is
regular in $\mathrm{M}_{\vec{n}}(\mathbb{C})$ and columns $a, b$ both have positive entries in
some row $i_0$ ($\Lambda_{i_0, a} > 0$ and $\Lambda_{i_0, b} > 0$), then
$\Lambda_{i, a} = \Lambda_{i, b}$ for every row $i$. -/
theorem eq_col_of_isRegular_inclusionSubalgebra {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hd : ∀ j, 0 < d j) (hΛ : IsInclusionMatrix d n Λ)
    (hreg : IsRegular (inclusionSubalgebra d Λ hΛ)) {i₀ : Fin l} {a b : Fin k}
    (ha : 0 < Λ i₀ a) (hb : 0 < Λ i₀ b) :
    ∀ i : Fin l, Λ i a = Λ i b := by
  classical
  by_cases hab : a = b
  · subst hab; intro _; rfl
  let B := inclusionSubalgebra d Λ hΛ
  let z : Fin k → CStarMatrix.MultiMatrixCStar n := fun c ↦ inclusionHom d Λ hΛ (Pi.single c 1)
  have hz_mem : ∀ c, z c ∈ B := fun c ↦ ⟨Pi.single c 1, rfl⟩
  have hz_proj : ∀ c, IsStarProjection (z c) := fun c ↦
    IsStarProjection.map
      ⟨funext fun j ↦ by by_cases h : j = c <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp,
       funext fun j ↦ by by_cases h : j = c <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp⟩
      (inclusionHom d Λ hΛ)
  have hz_comm : ∀ c, ∀ X ∈ B, z c * X = X * z c := fun c X hX ↦ by
    obtain ⟨x, rfl⟩ := mem_inclusionSubalgebra_iff.mp hX
    dsimp [z]; rw [← map_mul, ← map_mul]; congr 1; ext j
    by_cases hjc : j = c <;> [subst hjc; simp [Pi.mul_apply, Pi.single_eq_of_ne hjc]]
    simp [Pi.mul_apply]
  have hz_row_ne : ∀ {c : Fin k}, 0 < Λ i₀ c → z c i₀ ≠ 0 := fun {c} hc h0 ↦ by
    have htr : (CStarMatrix.ofMatrix.symm (z c i₀)).trace = ((d c * Λ i₀ c : ℕ) : ℂ) :=
      trace_blockCentralProj d (fun j ↦ Λ i₀ j) (hΛ.row_sum i₀) c
    rw [h0] at htr
    exact (Nat.cast_ne_zero.mpr (Nat.mul_pos (hd c) hc).ne')
      (htr.symm.trans (Matrix.trace_zero (Fin (n i₀)) ℂ))
  obtain ⟨r₁, r₂, hzb_ent⟩ : ∃ r₁ r₂ : Fin (n i₀), z b i₀ r₁ r₂ ≠ 0 := by
    by_contra hall; push Not at hall; exact hz_row_ne hb (CStarMatrix.ext hall)
  obtain ⟨s₁, s₂, hza_ent⟩ : ∃ s₁ s₂ : Fin (n i₀), z a i₀ s₁ s₂ ≠ 0 := by
    by_contra hall; push Not at hall; exact hz_row_ne ha (CStarMatrix.ext hall)
  let X₀ : CStarMatrix.MultiMatrixCStar n := Pi.single i₀ (CStarMatrix.stdBasis r₂ s₁)
  have hX₀_ne : z b * X₀ * z a ≠ 0 := fun h0 ↦ by
    have hent : (z b i₀ * CStarMatrix.stdBasis r₂ s₁ * z a i₀) r₁ s₂ =
        z b i₀ r₁ r₂ * z a i₀ s₁ s₂ := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single s₁]
      · rw [CStarMatrix.mul_apply, Finset.sum_eq_single r₂]
        · simp [CStarMatrix.stdBasis_apply]
        · intro m _ hm; simp [CStarMatrix.stdBasis_apply, hm.symm]
        · exact fun h ↦ absurd (Finset.mem_univ r₂) h
      · intro m _ hm
        rw [CStarMatrix.mul_apply,
          Finset.sum_eq_zero fun t _ ↦ by simp [CStarMatrix.stdBasis_apply, hm.symm], zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ s₁) h
    exact mul_ne_zero hzb_ent hza_ent (hent.symm.trans <| by
      simpa [X₀, Pi.mul_apply] using congrFun (congrFun (congrFun h0 i₀) r₁) s₂)
  have hspan := (isRegular_iff_span_groupoidNormalizer_eq_top B).mp hreg
  obtain ⟨v, hv, hw_ne⟩ : ∃ v ∈ groupoidNormalizer B, z b * v * z a ≠ 0 := by
    by_contra hall; push Not at hall
    exact hX₀_ne <| Submodule.span_induction (p := fun Y _ ↦ z b * Y * z a = 0)
      hall (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, h₁, h₂, add_zero])
      (fun c _ _ hY ↦ by rw [mul_smul_comm, smul_mul_assoc, hY, smul_zero])
      (hspan ▸ Submodule.mem_top)
  let w := z b * v * z a
  have hw : w ∈ groupoidNormalizer B := mul_center_mem_groupoidNormalizer hv (hz_mem a) (hz_mem b)
    (hz_proj a) (hz_proj b) (hz_comm a) (hz_comm b)
  have hw_st : star w * w * star w = star w := by
    simpa [star_star] using (star_mem_groupoidNormalizer hw).2
  let P := star w * w; let Q := w * star w
  have hP_ne : P ≠ 0 := star_mul_self_eq_zero.not.mpr hw_ne
  have hPB : P ∈ B := star_mul_self_mem_of_mem_groupoidNormalizer hw
  have hQB : Q ∈ B := mul_star_self_mem_of_mem_groupoidNormalizer hw
  have hP_proj : IsStarProjection P := isStarProjection_star_mul_self_of_partialIsometry hw.2
  have hQ_proj : IsStarProjection Q := isStarProjection_mul_star_self_of_partialIsometry hw.2
  have hza_P : z a * P = P := by
    dsimp [P, w]
    rw [star_mul, star_mul, (hz_proj a).isSelfAdjoint.star_eq, (hz_proj b).isSelfAdjoint.star_eq,
      ← mul_assoc (z a), ← mul_assoc (z a), (hz_proj a).isIdempotentElem.eq, mul_assoc]
  have hzb_Q : z b * Q = Q := by
    dsimp [Q, w]; calc z b * (z b * v * z a * star (z b * v * z a))
        = (z b * z b) * v * z a * star (z b * v * z a) := by simp only [mul_assoc]
      _ = z b * v * z a * star (z b * v * z a) := by rw [(hz_proj b).isIdempotentElem.eq]
  have hcut_single : ∀ (c : Fin k) (R : CStarMatrix.MultiMatrixCStar n)
      (xR : CStarMatrix.MultiMatrixCStar d), inclusionHom d Λ hΛ xR = R → z c * R = R →
      R = inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c (xR c)) := by
    intro c R xR hxR hzcR; rw [← hzcR, ← hxR]; dsimp [z]; rw [← map_mul]; congr 1
    refine funext fun j ↦ ?_
    by_cases hjc : j = c
    · subst hjc; simp [Pi.mul_apply, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same]
    · simp [Pi.mul_apply, Pi.single_eq_of_ne hjc,
        CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hjc]
  obtain ⟨xP, hxP⟩ := mem_inclusionSubalgebra_iff.mp hPB
  obtain ⟨yQ, hyQ⟩ := mem_inclusionSubalgebra_iff.mp hQB
  have hP_eq := hcut_single a P xP hxP hza_P; have hQ_eq := hcut_single b Q yQ hyQ hzb_Q
  have hQa_proj : IsStarProjection (xP a) :=
    ⟨injective_inclusionHom_piSingle hΛ ha <| by
        dsimp; rw [map_mul, map_mul, ← hP_eq, hP_proj.isIdempotentElem.eq],
     injective_inclusionHom_piSingle hΛ ha <| by
        dsimp; rw [map_star, map_star, ← hP_eq, hP_proj.isSelfAdjoint.star_eq]⟩
  have hQb_proj : IsStarProjection (yQ b) :=
    ⟨injective_inclusionHom_piSingle hΛ hb <| by
        dsimp; rw [map_mul, map_mul, ← hQ_eq, hQ_proj.isIdempotentElem.eq],
     injective_inclusionHom_piSingle hΛ hb <| by
        dsimp; rw [map_star, map_star, ← hQ_eq, hQ_proj.isSelfAdjoint.star_eq]⟩
  obtain ⟨q, W_a, _, hWa_left, hWa_right, htr_Qa⟩ :=
    StarProjection.exists_isometry_decomp_of_isStarProjection_complex
      (CStarMatrix.ofMatrix.symm (xP a)) hQa_proj
  obtain ⟨r, W_b, _, hWb_left, hWb_right, htr_Qb⟩ :=
    StarProjection.exists_isometry_decomp_of_isStarProjection_complex
      (CStarMatrix.ofMatrix.symm (yQ b)) hQb_proj
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · refine False.elim (hP_ne ?_)
      have hQa0 : xP a = 0 := CStarMatrix.ofMatrix.symm.injective <| by
        rw [← hWa_right]; ext u₁ u₂; rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun m _ ↦ m.elim0
      rw [hP_eq, hQa0, map_zero, map_zero]
    · exact hqp
  let eCorner : subalgCornerSubmodule B P ≃ₗ[ℂ] subalgCornerSubmodule B Q :=
    { toFun := fun X ↦ ⟨w * X.1 * star w, hw.1.1 X.1 X.2.1, by
        dsimp [Q]; calc (w * star w) * (w * X.1 * star w) * (w * star w)
            = (w * star w * w) * X.1 * (star w * w * star w) := by simp only [mul_assoc]
          _ = w * X.1 * star w := by rw [hw.2, hw_st]⟩
      invFun := fun Y ↦ ⟨star w * Y.1 * w, hw.1.2 Y.1 Y.2.1, by
        dsimp [P]; calc (star w * w) * (star w * Y.1 * w) * (star w * w)
            = (star w * w * star w) * Y.1 * (w * star w * w) := by simp only [mul_assoc]
          _ = star w * Y.1 * w := by rw [hw_st, hw.2]⟩
      left_inv := fun X ↦ Subtype.ext <| by
        calc star w * (w * X.1 * star w) * w = P * X.1 * P := by dsimp [P]; simp only [mul_assoc]
          _ = X.1 := X.2.2
      right_inv := fun Y ↦ Subtype.ext <| by
        calc w * (star w * Y.1 * w) * star w = Q * Y.1 * Q := by dsimp [Q]; simp only [mul_assoc]
          _ = Y.1 := Y.2.2
      map_add' := fun X₁ X₂ ↦ Subtype.ext <| by
        change w * (X₁.1 + X₂.1) * star w = w * X₁.1 * star w + w * X₂.1 * star w; noncomm_ring
      map_smul' := fun c X ↦ Subtype.ext <| by
        change w * (c • X.1) * star w = c • (w * X.1 * star w); rw [mul_smul_comm, smul_mul_assoc] }
  have hqr : q = r := Nat.mul_self_inj.mp <| by
    have h1 := finrank_subalgCorner_single hΛ ha W_a hWa_left hWa_right
    have h2 := finrank_subalgCorner_single hΛ hb W_b hWb_left hWb_right
    rw [← hP_eq] at h1; rw [← hQ_eq] at h2
    exact h1.symm.trans (eCorner.finrank_eq.trans h2)
  subst hqr; intro i
  have htr_single : ∀ (c : Fin k) (M : CStarMatrix (Fin (d c)) (Fin (d c)) ℂ),
      (CStarMatrix.ofMatrix.symm
        (inclusionHom d Λ hΛ (CStarMatrix.piSingleNonUnitalStarAlgHom d c M) i)).trace =
        (Λ i c : ℂ) * (CStarMatrix.ofMatrix.symm M).trace := fun c M ↦ by
    rw [inclusionHom_apply, trace_blockDiagHom, Finset.sum_eq_single c]
    · rw [CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same]
    · intro j _ hjc; rw [CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hjc]
      change (Λ i j : ℂ) * (0 : Matrix (Fin (d j)) (Fin (d j)) ℂ).trace = 0
      rw [Matrix.trace_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ c) h
  have htr_eq : (CStarMatrix.ofMatrix.symm (P i)).trace =
      (CStarMatrix.ofMatrix.symm (Q i)).trace :=
    Matrix.trace_mul_comm (CStarMatrix.ofMatrix.symm (star (w i)))
      (CStarMatrix.ofMatrix.symm (w i))
  rw [hP_eq, hQ_eq, htr_single a (xP a), htr_single b (yQ b), htr_Qa, htr_Qb] at htr_eq
  exact Nat.eq_of_mul_eq_mul_right hq_pos
    (Nat.cast_injective (R := ℂ) (by push_cast; exact htr_eq))

/-- Concrete non-regular multi-matrix inclusion $\mathrm{M}_2(\mathbb{C}) \oplus
\mathrm{M}_4(\mathbb{C}) \subseteq \mathrm{M}_2(\mathbb{C}) \oplus \mathrm{M}_4(\mathbb{C})
\oplus \mathrm{M}_6(\mathbb{C})$ with inclusion matrix
$\Lambda = \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 1 & 1 \end{pmatrix}$. -/
theorem not_isRegular_example53 :
    let d : Fin 2 → ℕ := ![2, 4]; let n : Fin 3 → ℕ := ![2, 4, 6]
    let Λ : Matrix (Fin 3) (Fin 2) ℕ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
    let hΛ : IsInclusionMatrix d n Λ := by decide
    ¬ IsRegular (inclusionSubalgebra d Λ hΛ) := by
  dsimp only; intro hreg
  exact absurd (eq_col_of_isRegular_inclusionSubalgebra (by decide) (by decide) hreg
    (i₀ := 2) (a := 0) (b := 1) (by decide) (by decide) 0) (by decide)

/-- Concrete non-regular inclusion $\mathrm{M}_2(\mathbb{C}) \oplus \mathrm{M}_2(\mathbb{C})
\subseteq \mathrm{M}_2(\mathbb{C}) \oplus \mathrm{M}_4(\mathbb{C})$ with inclusion matrix
$\Lambda = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, which is neither regular nor unitarily
regular. -/
theorem remark_5_8_not_regular :
    let d : Fin 2 → ℕ := ![2, 2]; let n : Fin 2 → ℕ := ![2, 4]
    let Λ : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![1, 0], ![1, 1]]
    let hΛ : IsInclusionMatrix d n Λ := by decide
    ¬ IsRegular (inclusionSubalgebra d Λ hΛ) ∧
      ¬ IsUnitaryRegular (inclusionSubalgebra d Λ hΛ) := by
  dsimp only
  have hnot : ¬ IsRegular (inclusionSubalgebra (![2, 2] : Fin 2 → ℕ)
      (Matrix.of ![![1, 0], ![1, 1]]) (n := ![2, 4]) (by decide)) := fun hreg ↦
    absurd (eq_col_of_isRegular_inclusionSubalgebra (by decide) (by decide) hreg
      (i₀ := 1) (a := 0) (b := 1) (by decide) (by decide) 0) (by decide)
  exact ⟨hnot, fun hu ↦ hnot hu.isRegular⟩

end ColumnObstruction

/-! ### Regularity and Unitary Regularity of Inclusions with Identical Positive Columns -/

section IdenticalColumns

private def kronMat' {α β : Type*} (M : CStarMatrix α α ℂ) (N : CStarMatrix β β ℂ) :
    CStarMatrix (α × β) (α × β) ℂ :=
  CStarMatrix.ofMatrix fun u v ↦ M u.1 v.1 * N u.2 v.2
private lemma kronMat'_apply {α β : Type*} (M : CStarMatrix α α ℂ) (N : CStarMatrix β β ℂ)
    (u v : α × β) : kronMat' M N u v = M u.1 v.1 * N u.2 v.2 := rfl
private lemma kronMat'_one_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    kronMat' (1 : CStarMatrix α α ℂ) (1 : CStarMatrix β β ℂ) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [kronMat'_apply, CStarMatrix.one_apply, CStarMatrix.one_apply, CStarMatrix.one_apply]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Prod.ext_iff, ha, hb]
private lemma kronMat'_mul {α β : Type*} [Fintype α] [Fintype β]
    (M₁ M₂ : CStarMatrix α α ℂ) (N₁ N₂ : CStarMatrix β β ℂ) :
    kronMat' M₁ N₁ * kronMat' M₂ N₂ = kronMat' (M₁ * M₂) (N₁ * N₂) := by
  ext u v
  rw [CStarMatrix.mul_apply, kronMat'_apply, CStarMatrix.mul_apply, CStarMatrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by simp only [kronMat'_apply]; ring
private lemma star_kronMat' {α β : Type*} (M : CStarMatrix α α ℂ) (N : CStarMatrix β β ℂ) :
    star (kronMat' M N) = kronMat' (star M) (star N) := by
  ext u v; change star (M v.1 u.1 * N v.2 u.2) = (star M) u.1 v.1 * (star N) u.2 v.2
  rw [star_mul, CStarMatrix.star_apply, CStarMatrix.star_apply, mul_comm]
private lemma kronMat'_one_injective {D p₀ : ℕ} (hp₀ : 0 < p₀) :
    Function.Injective
      (fun M : CStarMatrix (Fin D) (Fin D) ℂ ↦
        kronMat' M (1 : CStarMatrix (Fin p₀) (Fin p₀) ℂ)) := by
  intro M₁ M₂ h; let r₀ : Fin p₀ := ⟨0, hp₀⟩
  ext a b
  simpa [kronMat'_apply, CStarMatrix.one_apply_eq] using
    congrFun (congrFun h (a, r₀)) (b, r₀)

private lemma sum_one_mul_eq_sum_mul_one {k : ℕ} (d : Fin k → ℕ) :
    ∑ j : Fin k, 1 * d j = ∑ j : Fin k, d j * 1 := by
  simp_rw [Nat.one_mul, Nat.mul_one]

private def sigmaRowEquivProd {l k : ℕ} (d : Fin k → ℕ) {p : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ_eq : ∀ i j, Λ i j = p i) (i : Fin l) :
    (Σ q : (Σ j : Fin k, Fin (Λ i j)), Fin (d q.1)) ≃
      Fin (∑ j : Fin k, d j * 1) × Fin (p i) where
  toFun s := (CStarMatrix.bratteliBlockIndexEquiv (fun _ : Fin k ↦ 1) d
    (sum_one_mul_eq_sum_mul_one d) ⟨⟨s.1.1, 0⟩, s.2⟩, Fin.cast (hΛ_eq i s.1.1) s.1.2)
  invFun u :=
    let s₀ := (CStarMatrix.bratteliBlockIndexEquiv (fun _ : Fin k ↦ 1) d
      (sum_one_mul_eq_sum_mul_one d)).symm u.1
    ⟨⟨s₀.1.1, Fin.cast (hΛ_eq i s₀.1.1).symm u.2⟩, s₀.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by
    dsimp only; rw [Equiv.symm_apply_apply]
    exact Sigma.ext (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))) (heq_of_eq rfl)
  right_inv := fun ⟨u, _⟩ ↦ by
    let eD := CStarMatrix.bratteliBlockIndexEquiv (fun _ : Fin k ↦ 1) d
      (sum_one_mul_eq_sum_mul_one d)
    have hs₀ : (⟨⟨(eD.symm u).1.1, 0⟩, (eD.symm u).2⟩ :
        Σ q : (Σ j : Fin k, Fin 1), Fin (d q.1)) = eD.symm u := by
      rcases eD.symm u with ⟨⟨j, z⟩, a⟩
      have hz : (0 : Fin 1) = z := Subsingleton.elim _ _; subst hz; rfl
    exact Prod.ext (by dsimp only; rw [hs₀, Equiv.apply_symm_apply]) (Fin.ext rfl)

private def rowProdEquiv {l k : ℕ} (d : Fin k → ℕ) {n p : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ_eq : ∀ i j, Λ i j = p i)
    (hΛ : IsInclusionMatrix d n Λ) (i : Fin l) :
    Fin (∑ j : Fin k, d j * 1) × Fin (p i) ≃ Fin (n i) :=
  (sigmaRowEquivProd d hΛ_eq i).symm.trans (CStarMatrix.bratteliBlockIndexEquiv (Λ i) d (hΛ i))

private lemma reindex_kronMat'_blockDiagHom_eq {l k : ℕ} (d : Fin k → ℕ) {n p : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ_eq : ∀ i j, Λ i j = p i)
    (hΛ : IsInclusionMatrix d n Λ) (x : CStarMatrix.MultiMatrixCStar d) (i : Fin l) :
    CStarMatrix.reindexₐ ℂ ℂ (rowProdEquiv d hΛ_eq hΛ i)
      (kronMat' (blockDiagHom d (fun _ ↦ 1) rfl x) 1) = inclusionHom d Λ hΛ x i := by
  let eRow := CStarMatrix.bratteliBlockIndexEquiv (Λ i) d (hΛ i)
  let eD := CStarMatrix.bratteliBlockIndexEquiv (fun _ : Fin k ↦ 1) d (sum_one_mul_eq_sum_mul_one d)
  ext u v
  change (kronMat' (blockDiagHom d (fun _ ↦ 1) rfl x) 1)
      (sigmaRowEquivProd d hΛ_eq i (eRow.symm u))
      (sigmaRowEquivProd d hΛ_eq i (eRow.symm v)) =
    Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin (Λ i j)) ↦
      CStarMatrix.ofMatrix.symm (x q.1)) (eRow.symm u) (eRow.symm v)
  rcases hx₁ : eRow.symm u with ⟨⟨j₁, r₁⟩, a₁⟩
  rcases hx₂ : eRow.symm v with ⟨⟨j₂, r₂⟩, a₂⟩
  rw [kronMat'_apply]
  change blockDiagHom d (fun _ ↦ 1) rfl x (eD ⟨⟨j₁, 0⟩, a₁⟩) (eD ⟨⟨j₂, 0⟩, a₂⟩) *
      (1 : CStarMatrix (Fin (p i)) (Fin (p i)) ℂ)
        (Fin.cast (hΛ_eq i j₁) r₁) (Fin.cast (hΛ_eq i j₂) r₂) =
    Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin (Λ i j)) ↦
      CStarMatrix.ofMatrix.symm (x q.1)) ⟨⟨j₁, r₁⟩, a₁⟩ ⟨⟨j₂, r₂⟩, a₂⟩
  have hbD : blockDiagHom d (fun _ ↦ 1) rfl x (eD ⟨⟨j₁, 0⟩, a₁⟩) (eD ⟨⟨j₂, 0⟩, a₂⟩) =
      Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin 1) ↦
        CStarMatrix.ofMatrix.symm (x q.1)) ⟨⟨j₁, 0⟩, a₁⟩ ⟨⟨j₂, 0⟩, a₂⟩ := by
    change Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin 1) ↦
      CStarMatrix.ofMatrix.symm (x q.1)) (eD.symm (eD ⟨⟨j₁, 0⟩, a₁⟩))
        (eD.symm (eD ⟨⟨j₂, 0⟩, a₂⟩)) = _
    rw [eD.symm_apply_apply, eD.symm_apply_apply]
  rw [hbD]
  by_cases hj : j₁ = j₂
  · subst hj; by_cases hr : r₁ = r₂
    · subst hr; simp [Matrix.blockDiagonal'_apply_eq, CStarMatrix.one_apply_eq]
    · have hne_q : (⟨j₁, r₁⟩ : Σ j : Fin k, Fin (Λ i j)) ≠ ⟨j₁, r₂⟩ :=
        fun h ↦ hr (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
      have hne_r : Fin.cast (hΛ_eq i j₁) r₁ ≠ Fin.cast (hΛ_eq i j₁) r₂ :=
        fun h ↦ hr (Fin.ext (by simpa using congrArg Fin.val h))
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne_q, CStarMatrix.one_apply_ne hne_r, mul_zero]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun h ↦ hj (congrArg Sigma.fst h)),
      Matrix.blockDiagonal'_apply_ne _ _ _ (fun h ↦ hj (congrArg Sigma.fst h)), zero_mul]

private noncomputable def liftKron {l k : ℕ} (d : Fin k → ℕ) {n p : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ_eq : ∀ i j, Λ i j = p i) (hΛ : IsInclusionMatrix d n Λ)
    (M : CStarMatrix (Fin (∑ j : Fin k, d j * 1)) (Fin (∑ j : Fin k, d j * 1)) ℂ)
    (U : ∀ i : Fin l, CStarMatrix (Fin (p i)) (Fin (p i)) ℂ) : CStarMatrix.MultiMatrixCStar n :=
  fun i ↦ CStarMatrix.reindexₐ ℂ ℂ (rowProdEquiv d hΛ_eq hΛ i) (kronMat' M (U i))
private lemma liftKron_one_one {l k : ℕ} (d : Fin k → ℕ) {n p : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ_eq : ∀ i j, Λ i j = p i) (hΛ : IsInclusionMatrix d n Λ) :
    liftKron d hΛ_eq hΛ 1 1 = 1 := by
  funext i; dsimp only [liftKron, Pi.one_apply]; rw [kronMat'_one_one, map_one]
private lemma liftKron_mul {l k : ℕ} (d : Fin k → ℕ) {n p : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ_eq : ∀ i j, Λ i j = p i) (hΛ : IsInclusionMatrix d n Λ)
    (M₁ M₂ : CStarMatrix (Fin (∑ j : Fin k, d j * 1)) (Fin (∑ j : Fin k, d j * 1)) ℂ)
    (U₁ U₂ : ∀ i : Fin l, CStarMatrix (Fin (p i)) (Fin (p i)) ℂ) :
    liftKron d hΛ_eq hΛ M₁ U₁ * liftKron d hΛ_eq hΛ M₂ U₂ =
      liftKron d hΛ_eq hΛ (M₁ * M₂) (U₁ * U₂) := by
  funext i; dsimp only [liftKron, Pi.mul_apply]; rw [← map_mul, kronMat'_mul]
private lemma star_liftKron {l k : ℕ} (d : Fin k → ℕ) {n p : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ_eq : ∀ i j, Λ i j = p i) (hΛ : IsInclusionMatrix d n Λ)
    (M : CStarMatrix (Fin (∑ j : Fin k, d j * 1)) (Fin (∑ j : Fin k, d j * 1)) ℂ)
    (U : ∀ i : Fin l, CStarMatrix (Fin (p i)) (Fin (p i)) ℂ) :
    star (liftKron d hΛ_eq hΛ M U) = liftKron d hΛ_eq hΛ (star M) (star U) := by
  funext i; dsimp only [liftKron, Pi.star_apply]; rw [← map_star, star_kronMat']

private lemma liftKron_mem_normalizer_of_row {l k : ℕ} {d : Fin k → ℕ} {n p : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hp : ∀ i, 0 < p i) (hΛ_eq : ∀ i j, Λ i j = p i)
    (hΛ : IsInclusionMatrix d n Λ) (i₀ : Fin l)
    {M : CStarMatrix (Fin (∑ j : Fin k, d j * 1)) (Fin (∑ j : Fin k, d j * 1)) ℂ}
    (hM : M ∈ normalizer (blockDiagSubalgebra d (fun _ ↦ 1) rfl))
    {U : ∀ i : Fin l, CStarMatrix (Fin (p i)) (Fin (p i)) ℂ}
    (hU : ∀ i, U i ∈ unitary (CStarMatrix (Fin (p i)) (Fin (p i)) ℂ)) :
    liftKron d hΛ_eq hΛ M U ∈ normalizer (inclusionSubalgebra d Λ hΛ) := by
  have hU_lr : star U * U = 1 ∧ U * star U = 1 :=
    ⟨funext fun i ↦ (Unitary.mem_iff.mp (hU i)).1, funext fun i ↦ (Unitary.mem_iff.mp (hU i)).2⟩
  have hinc : ∀ x : CStarMatrix.MultiMatrixCStar d,
      inclusionHom d Λ hΛ x = liftKron d hΛ_eq hΛ (blockDiagHom d (fun _ ↦ 1) rfl x) 1 :=
    fun x ↦ funext fun i ↦ (reindex_kronMat'_blockDiagHom_eq d hΛ_eq hΛ x i).symm
  have hp_row : ∀ j : Fin k, 0 < Λ i₀ j := fun j ↦ (hΛ_eq i₀ j).symm ▸ hp i₀
  let eRow₀ := blockDiagEquiv d (fun j ↦ Λ i₀ j) hp_row (hΛ.row_sum i₀)
  have hpull : ∀ (N : CStarMatrix (Fin (∑ j : Fin k, d j * 1)) (Fin (∑ j : Fin k, d j * 1)) ℂ),
      N ∈ blockDiagSubalgebra d (fun _ ↦ 1) rfl →
      ∃ y : CStarMatrix.MultiMatrixCStar d, blockDiagHom d (fun _ ↦ 1) rfl y = N := by
    intro N hN
    let Y₀ := CStarMatrix.reindexₐ ℂ ℂ (rowProdEquiv d hΛ_eq hΛ i₀)
      (kronMat' N (1 : CStarMatrix (Fin (p i₀)) (Fin (p i₀)) ℂ))
    have hY₀ : Y₀ ∈ blockDiagSubalgebra d (fun j ↦ Λ i₀ j) (hΛ.row_sum i₀) := by
      obtain ⟨z, rfl⟩ := mem_blockDiagSubalgebra_iff.mp hN
      exact ⟨z, (reindex_kronMat'_blockDiagHom_eq d hΛ_eq hΛ z i₀).symm⟩
    refine ⟨eRow₀.symm ⟨Y₀, hY₀⟩, kronMat'_one_injective (hp i₀) <|
      (CStarMatrix.reindexₐ ℂ ℂ (rowProdEquiv d hΛ_eq hΛ i₀)).injective ?_⟩
    change CStarMatrix.reindexₐ ℂ ℂ (rowProdEquiv d hΛ_eq hΛ i₀)
      (kronMat' (blockDiagHom d (fun _ ↦ 1) rfl (eRow₀.symm ⟨Y₀, hY₀⟩)) 1) = Y₀
    rw [reindex_kronMat'_blockDiagHom_eq d hΛ_eq hΛ _ i₀, inclusionHom_apply]
    exact congrArg Subtype.val (eRow₀.apply_symm_apply ⟨Y₀, hY₀⟩)
  rw [mem_normalizer_iff] at hM ⊢
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := mem_inclusionSubalgebra_iff.mp hb
    obtain ⟨y, hy⟩ := hpull _ (hM.1 _ ⟨x, rfl⟩)
    refine ⟨y, ?_⟩; change inclusionHom d Λ hΛ y = _
    rw [hinc y, hinc x, star_liftKron, liftKron_mul, liftKron_mul, mul_one, hU_lr.2, hy]; rfl
  · obtain ⟨x, rfl⟩ := mem_inclusionSubalgebra_iff.mp hb
    obtain ⟨y, hy⟩ := hpull _ (hM.2 _ ⟨x, rfl⟩)
    refine ⟨y, ?_⟩; change inclusionHom d Λ hΛ y = _
    rw [hinc y, hinc x, star_liftKron, liftKron_mul, liftKron_mul, mul_one, hU_lr.1, hy]; rfl

private lemma single_mem_span_of_liftKron {l k : ℕ} {d : Fin k → ℕ} {n p : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ_eq : ∀ i j, Λ i j = p i) (hΛ : IsInclusionMatrix d n Λ)
    {S₀ : Set (CStarMatrix (Fin (∑ j : Fin k, d j * 1)) (Fin (∑ j : Fin k, d j * 1)) ℂ)}
    (hS₀_span : Submodule.span ℂ S₀ = ⊤) {S : Set (CStarMatrix.MultiMatrixCStar n)} (i₀ : Fin l)
    (hlift : ∀ M ∈ S₀, ∀ U : (∀ i : Fin l, CStarMatrix (Fin (p i)) (Fin (p i)) ℂ),
      (∀ i, U i ∈ unitary (CStarMatrix (Fin (p i)) (Fin (p i)) ℂ)) →
      liftKron d hΛ_eq hΛ M U ∈ S)
    (Y : CStarMatrix (Fin (n i₀)) (Fin (n i₀)) ℂ) :
    LinearMap.single ℂ (fun i ↦ CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) i₀ Y ∈
      Submodule.span ℂ S := by
  classical
  let D := ∑ j : Fin k, d j * 1; let e₀ := rowProdEquiv d hΛ_eq hΛ i₀
  let fam : Fin l → Type := fun i ↦ CStarMatrix (Fin (n i)) (Fin (n i)) ℂ
  let sk (M : CStarMatrix (Fin D) (Fin D) ℂ) (N : CStarMatrix (Fin (p i₀)) (Fin (p i₀)) ℂ) :
      CStarMatrix.MultiMatrixCStar n :=
    LinearMap.single ℂ fam i₀ (CStarMatrix.reindexₐ ℂ ℂ e₀ (kronMat' M N))
  have hunit_mem : ∀ M ∈ S₀, ∀ W ∈ unitary (CStarMatrix (Fin (p i₀)) (Fin (p i₀)) ℂ),
      sk M W ∈ Submodule.span ℂ S := by
    intro M hM W hW
    let Upos : ∀ i : Fin l, CStarMatrix (Fin (p i)) (Fin (p i)) ℂ := Function.update 1 i₀ W
    let Uneg : ∀ i : Fin l, CStarMatrix (Fin (p i)) (Fin (p i)) ℂ := Function.update (-1) i₀ W
    have hUpos : ∀ i, Upos i ∈ unitary _ := fun i ↦ by
      by_cases hi : i = i₀ <;> [subst hi; skip]
      · simpa [Upos] using hW
      · simp [Upos, hi]
    have hUneg : ∀ i, Uneg i ∈ unitary _ := fun i ↦ by
      by_cases hi : i = i₀ <;> [subst hi; skip]
      · simpa [Uneg] using hW
      · simp only [Uneg, Function.update_of_ne hi, Pi.neg_apply, Pi.one_apply]
        exact Unitary.mem_iff.mpr ⟨by simp, by simp⟩
    have heq : sk M W =
        (2⁻¹ : ℂ) • (liftKron d hΛ_eq hΛ M Upos + liftKron d hΛ_eq hΛ M Uneg) := by
      ext i a b; by_cases hi : i = i₀
      · subst hi
        simp only [sk, LinearMap.single_apply, Pi.single_eq_same, Pi.smul_apply, Pi.add_apply,
          liftKron, Upos, Uneg, Function.update_self, CStarMatrix.smul_apply,
          CStarMatrix.add_apply, smul_eq_mul]; ring
      · have hsum0 : kronMat' M (Upos i) + kronMat' M (Uneg i) = 0 := by
          ext u v
          simp only [CStarMatrix.add_apply, kronMat'_apply, Upos, Uneg, Function.update_of_ne hi,
            Pi.one_apply, Pi.neg_apply, CStarMatrix.neg_apply, CStarMatrix.zero_apply]; ring
        change (LinearMap.single ℂ fam i₀ (CStarMatrix.reindexₐ ℂ ℂ e₀ (kronMat' M W)) i) a b =
          ((2⁻¹ : ℂ) • (CStarMatrix.reindexₐ ℂ ℂ (rowProdEquiv d hΛ_eq hΛ i)
              (kronMat' M (Upos i)) +
            CStarMatrix.reindexₐ ℂ ℂ (rowProdEquiv d hΛ_eq hΛ i) (kronMat' M (Uneg i)))) a b
        rw [← map_add, hsum0, map_zero, smul_zero, LinearMap.single_apply, Pi.single_eq_of_ne hi]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.subset_span (hlift M hM Upos hUpos))
      (Submodule.subset_span (hlift M hM Uneg hUneg)))
  have hall_kron : ∀ (M : CStarMatrix (Fin D) (Fin D) ℂ)
      (N : CStarMatrix (Fin (p i₀)) (Fin (p i₀)) ℂ), sk M N ∈ Submodule.span ℂ S := fun M N ↦ by
    have hM_sp : M ∈ Submodule.span ℂ S₀ := by rw [hS₀_span]; trivial
    have hN_sp : N ∈ Submodule.span ℂ
        (unitary (CStarMatrix (Fin (p i₀)) (Fin (p i₀)) ℂ) : Set _) := by
      rw [CStarAlgebra.span_unitary]; trivial
    refine Submodule.span_induction (p := fun M' _ ↦ sk M' N ∈ Submodule.span ℂ S)
      (fun M' hM' ↦ Submodule.span_induction (p := fun N' _ ↦ sk M' N' ∈ Submodule.span ℂ S)
        (fun W hW ↦ hunit_mem M' hM' W hW)
        (by have h0 : kronMat' M' (0 : CStarMatrix (Fin (p i₀)) (Fin (p i₀)) ℂ) = 0 := by
              ext u v; simp [kronMat'_apply]
            dsimp only [sk]; rw [h0, map_zero, map_zero]; exact Submodule.zero_mem _)
        (fun N₁ N₂ _ _ h₁ h₂ ↦ by
          have hadd : kronMat' M' (N₁ + N₂) = kronMat' M' N₁ + kronMat' M' N₂ := by
            ext u v; simp only [kronMat'_apply, CStarMatrix.add_apply]; ring
          dsimp only [sk]; rw [hadd, map_add, map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun c N' _ hN' ↦ by
          have hsm : kronMat' M' (c • N') = c • kronMat' M' N' := by
            ext u v; simp only [kronMat'_apply, CStarMatrix.smul_apply, smul_eq_mul]; ring
          dsimp only [sk]; rw [hsm, map_smul, map_smul]; exact Submodule.smul_mem _ c hN') hN_sp)
      (by have h0 : kronMat' (0 : CStarMatrix (Fin D) (Fin D) ℂ) N = 0 := by
            ext u v; simp [kronMat'_apply]
          dsimp only [sk]; rw [h0, map_zero, map_zero]; exact Submodule.zero_mem _)
      (fun M₁ M₂ _ _ h₁ h₂ ↦ by
        have hadd : kronMat' (M₁ + M₂) N = kronMat' M₁ N + kronMat' M₂ N := by
          ext u v; simp only [kronMat'_apply, CStarMatrix.add_apply]; ring
        dsimp only [sk]; rw [hadd, map_add, map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c M' _ hM' ↦ by
        have hsm : kronMat' (c • M') N = c • kronMat' M' N := by
          ext u v; simp only [kronMat'_apply, CStarMatrix.smul_apply, smul_eq_mul]; ring
        dsimp only [sk]; rw [hsm, map_smul, map_smul]; exact Submodule.smul_mem _ c hM') hM_sp
  rw [((CStarMatrix.reindexₐ ℂ ℂ e₀).apply_symm_apply Y).symm,
    CStarMatrix.matrix_eq_sum_stdBasis ((CStarMatrix.reindexₐ ℂ ℂ e₀).symm Y), map_sum, map_sum]
  refine Submodule.sum_mem _ fun ⟨a₁, b₁⟩ _ ↦ ?_
  rw [map_sum, map_sum]; refine Submodule.sum_mem _ fun ⟨a₂, b₂⟩ _ ↦ ?_
  rw [map_smul, map_smul]; refine Submodule.smul_mem _ _ ?_
  have hbasis : CStarMatrix.stdBasis (a₁, b₁) (a₂, b₂) =
      kronMat' (CStarMatrix.stdBasis a₁ a₂) (CStarMatrix.stdBasis b₁ b₂) := by
    ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    rw [CStarMatrix.stdBasis_apply, kronMat'_apply, CStarMatrix.stdBasis_apply,
      CStarMatrix.stdBasis_apply]
    by_cases ha : a₁ = u₁ <;> by_cases ha' : a₂ = u₂ <;>
      by_cases hb : b₁ = v₁ <;> by_cases hb' : b₂ = v₂ <;> simp [Prod.ext_iff, ha, ha', hb, hb']
  rw [hbasis]; exact hall_kron _ _

/-- **Regularity of multi-matrix inclusions with identical positive columns.**
If $d_j > 0$, $p_i > 0$, and $\Lambda_{ij} = p_i$ for all $i, j$ with $\Lambda \vec{d} = \vec{n}$,
then `inclusionSubalgebra d Λ hΛ` is regular in $\mathrm{M}_{\vec{n}}(\mathbb{C})$. -/
theorem isRegular_inclusionSubalgebra_of_identical_pos_cols {l k : ℕ} {d : Fin k → ℕ}
    {n p : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ} (hd : ∀ j, 0 < d j) (hp : ∀ i, 0 < p i)
    (hΛ_eq : ∀ i j, Λ i j = p i) (hΛ : IsInclusionMatrix d n Λ) :
    IsRegular (inclusionSubalgebra d Λ hΛ) := by
  classical
  let B₀ := blockDiagSubalgebra d (fun _ : Fin k ↦ 1) rfl
  have hB₀_span := (isRegular_iff_span_groupoidNormalizer_eq_top B₀).mp
    ((isRegular_blockDiagSubalgebra_iff hd (fun _ ↦ Nat.one_pos) rfl).mpr (fun _ _ ↦ rfl))
  rw [isRegular_iff_span_groupoidNormalizer_eq_top, Submodule.eq_top_iff']
  intro X; rw [pi_eq_sum_single X]
  refine Submodule.sum_mem _ fun i₀ _ ↦
    single_mem_span_of_liftKron hΛ_eq hΛ hB₀_span i₀ (fun M hM U hU ↦ ?_) (X i₀)
  rw [mem_groupoidNormalizer_iff] at hM ⊢
  have hU_r : U * star U = 1 := funext fun i ↦ (Unitary.mem_iff.mp (hU i)).2
  refine ⟨liftKron_mem_normalizer_of_row hp hΛ_eq hΛ i₀ hM.1 hU, ?_⟩
  rw [star_liftKron, liftKron_mul, liftKron_mul, hM.2, hU_r, one_mul]

/-- **Unitary regularity of multi-matrix inclusions with identical positive columns and equal block
dimensions.** If $d_j > 0$ with $d_{j_1} = d_{j_2}$ for all $j_1, j_2$, $p_i > 0$, and
$\Lambda_{ij} = p_i$ for all $i, j$ with $\Lambda \vec{d} = \vec{n}$, then
`inclusionSubalgebra d Λ hΛ` is unitarily regular in $\mathrm{M}_{\vec{n}}(\mathbb{C})$. -/
theorem isUnitaryRegular_inclusionSubalgebra_of_identical_pos_cols {l k : ℕ} {d : Fin k → ℕ}
    {n p : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ} (hd : ∀ j, 0 < d j)
    (hd_eq : ∀ j₁ j₂, d j₁ = d j₂) (hp : ∀ i, 0 < p i) (hΛ_eq : ∀ i j, Λ i j = p i)
    (hΛ : IsInclusionMatrix d n Λ) :
    IsUnitaryRegular (inclusionSubalgebra d Λ hΛ) := by
  classical
  let B₀ := blockDiagSubalgebra d (fun _ : Fin k ↦ 1) rfl
  have hB₀_span := (isUnitaryRegular_iff_span_unitaryNormalizer_eq_top B₀).mp
    ((isUnitaryRegular_blockDiagSubalgebra_iff hd (fun _ ↦ Nat.one_pos) rfl).mpr
      ⟨fun _ _ ↦ rfl, hd_eq⟩)
  rw [isUnitaryRegular_iff_span_unitaryNormalizer_eq_top, Submodule.eq_top_iff']
  intro X; rw [pi_eq_sum_single X]
  refine Submodule.sum_mem _ fun i₀ _ ↦
    single_mem_span_of_liftKron hΛ_eq hΛ hB₀_span i₀ (fun M hM U hU ↦ ?_) (X i₀)
  rw [unitaryNormalizer_eq_unitary_inter_normalizer] at hM ⊢
  obtain ⟨hM_u, hM_n⟩ := hM; obtain ⟨hM_l, hM_r⟩ := Unitary.mem_iff.mp hM_u
  have hU_lr : star U * U = 1 ∧ U * star U = 1 :=
    ⟨funext fun i ↦ (Unitary.mem_iff.mp (hU i)).1, funext fun i ↦ (Unitary.mem_iff.mp (hU i)).2⟩
  refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, liftKron_mem_normalizer_of_row hp hΛ_eq hΛ i₀ hM_n hU⟩
  · rw [star_liftKron, liftKron_mul, hM_l, hU_lr.1, liftKron_one_one]
  · rw [star_liftKron, liftKron_mul, hM_r, hU_lr.2, liftKron_one_one]

end IdenticalColumns

end Papers.arxiv_2608_04572
