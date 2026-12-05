module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2603_04693.LocalRegulated

import Mathlib.Tactic.Linarith

/-!
# Principal Matrices, Projections, and Sign-Incidence Lemmas

This module formalizes the principal-matrix and coordinate-projection machinery in Section 2 of
Su Gao and Steve Jackson, *On regulated partitions*
(`arXiv:2603.04693v1`): sign matrices, principal matrices of a locally regulated cover or
partition about an interior point, nonzero columns and boundary rank, positive and negative
submatrices and coordinate projections, and opposite-sign boundary incidence.

## Main declarations

- Sign matrices, principal matrices, and boundary rank:
  `Papers.arxiv_2603_04693.IsSignMatrix`, `Papers.arxiv_2603_04693.principalMatrix`,
  `Papers.arxiv_2603_04693.IsPrincipalMatrix`,
  `Papers.arxiv_2603_04693.isPrincipalMatrix_principalMatrix`,
  `Papers.arxiv_2603_04693.isSignMatrix_of_isPrincipalMatrix`,
  `Papers.arxiv_2603_04693.nonzeroCols`,
  `Papers.arxiv_2603_04693.isBoundaryVec_iff_exists_ne_zero`,
  `Papers.arxiv_2603_04693.boundaryVecs_eq_nonzeroCols`,
  `Papers.arxiv_2603_04693.boundaryRank_eq_card_nonzeroCols`.
- Submatrices and coordinate projections:
  `Papers.arxiv_2603_04693.submatrixPos`, `Papers.arxiv_2603_04693.submatrixNeg`,
  `Papers.arxiv_2603_04693.boxesPos`, `Papers.arxiv_2603_04693.boxesNeg`,
  `Papers.arxiv_2603_04693.projBoxesPos`, `Papers.arxiv_2603_04693.projBoxesNeg`,
  `Papers.arxiv_2603_04693.projPoint`, `Papers.arxiv_2603_04693.projBox`,
  `Papers.arxiv_2603_04693.projPointFin`, `Papers.arxiv_2603_04693.projBoxFin`,
  `Papers.arxiv_2603_04693.isLocallyRegulatedCover_and_isAbout_projBoxesPos`,
  `Papers.arxiv_2603_04693.isLocallyRegulatedCover_and_isAbout_projBoxesNeg`,
  `Papers.arxiv_2603_04693.isLocallyRegulatedPartition_projBoxesPos`,
  `Papers.arxiv_2603_04693.isLocallyRegulatedPartition_projBoxesNeg`,
  `Papers.arxiv_2603_04693.exists_equiv_isPrincipalMatrix_submatrixPos_of_injOn`,
  `Papers.arxiv_2603_04693.exists_equiv_isPrincipalMatrix_submatrixNeg_of_injOn`,
  `Papers.arxiv_2603_04693.exists_equiv_isPrincipalMatrix_submatrixPos`,
  `Papers.arxiv_2603_04693.exists_equiv_isPrincipalMatrix_submatrixNeg`,
  `Papers.arxiv_2603_04693.not_lem_principal0_cover_literal`.
- Opposite-sign boundary incidence:
  `Papers.arxiv_2603_04693.exists_neg_boundaryIncidence_of_partition`,
  `Papers.arxiv_2603_04693.exists_neg_entry_of_isPrincipalMatrix`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 2: principal matrices, and `\label{lem:principal1}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

section PrincipalMatrices

variable {n : ℕ}

/-- A matrix `M : ι → κ → ℤ` is a sign matrix if all its entries lie in `{-1, 0, 1}`. -/
def IsSignMatrix {ι κ : Type*} (M : ι → κ → ℤ) : Prop :=
  ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1

lemma isSignMatrix_def {ι κ : Type*} (M : ι → κ → ℤ) :
    IsSignMatrix M = ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1 := by
  rfl

lemma IsSignMatrix.apply {ι κ : Type*} {M : ι → κ → ℤ} (hM : IsSignMatrix M) (i : ι) (j : κ) :
    M i j = -1 ∨ M i j = 0 ∨ M i j = 1 :=
  (isSignMatrix_def M ▸ hM) i j

/-- The canonical principal matrix of `x` with respect to `P`, indexed directly by `P`. -/
noncomputable def principalMatrix (x : Fin n → ℝ) (P : Finset (Box (Fin n))) :
    P → Fin n → ℤ :=
  fun Q j ↦ boundaryIncidence Q.1 x j

lemma principalMatrix_def (x : Fin n → ℝ) (P : Finset (Box (Fin n))) :
    principalMatrix x P = fun Q j ↦ boundaryIncidence Q.1 x j := by
  rfl

@[simp] lemma principalMatrix_apply (x : Fin n → ℝ) (P : Finset (Box (Fin n)))
    (Q : P) (j : Fin n) :
    principalMatrix x P Q j = boundaryIncidence Q.1 x j := by
  rfl

/-- `M` is a principal matrix of `x` with respect to `P` under enumeration `e : ι ≃ P`. -/
def IsPrincipalMatrix {ι : Type*} (x : Fin n → ℝ) (P : Finset (Box (Fin n)))
    (e : ι ≃ P) (M : ι → Fin n → ℤ) : Prop :=
  ∀ i j, M i j = boundaryIncidence (e i).1 x j

lemma isPrincipalMatrix_def {ι : Type*} (x : Fin n → ℝ) (P : Finset (Box (Fin n)))
    (e : ι ≃ P) (M : ι → Fin n → ℤ) :
    IsPrincipalMatrix x P e M = ∀ i j, M i j = boundaryIncidence (e i).1 x j := by
  rfl

lemma IsPrincipalMatrix.apply {ι : Type*} {x : Fin n → ℝ} {P : Finset (Box (Fin n))}
    {e : ι ≃ P} {M : ι → Fin n → ℤ} (hM : IsPrincipalMatrix x P e M) (i : ι) (j : Fin n) :
    M i j = boundaryIncidence (e i).1 x j :=
  (isPrincipalMatrix_def x P e M ▸ hM) i j

lemma isPrincipalMatrix_principalMatrix (x : Fin n → ℝ) (P : Finset (Box (Fin n))) :
    IsPrincipalMatrix x P (Equiv.refl P) (principalMatrix x P) :=
  fun _ _ ↦ rfl

lemma isSignMatrix_of_isPrincipalMatrix {ι : Type*} {x : Fin n → ℝ} {P : Finset (Box (Fin n))}
    {e : ι ≃ P} {M : ι → Fin n → ℤ} (hM : IsPrincipalMatrix x P e M) :
    IsSignMatrix M := fun i j ↦ by
  rw [hM i j]
  rcases boundaryIncidence_mem_sign (e i).1 x j with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-- The finset of columns of `M` that are not identically zero. -/
noncomputable def nonzeroCols {ι κ : Type*} [Fintype κ] (M : ι → κ → ℤ) : Finset κ :=
  by classical exact Finset.univ.filter fun j : κ ↦ ∃ i : ι, M i j ≠ 0

lemma nonzeroCols_def {ι κ : Type*} [Fintype κ] (M : ι → κ → ℤ) :
    nonzeroCols M = (by classical exact Finset.univ.filter fun j : κ ↦ ∃ i : ι, M i j ≠ 0) := by
  rfl

@[simp] lemma mem_nonzeroCols_iff {ι κ : Type*} [Fintype κ] {M : ι → κ → ℤ} {j : κ} :
    j ∈ nonzeroCols M ↔ ∃ i : ι, M i j ≠ 0 := by
  classical
  rw [nonzeroCols_def]
  simp

/-- Coordinate `j` is a boundary vector of `x` with respect to `P` iff column `j` of a principal
matrix `M` has a nonzero entry. -/
theorem isBoundaryVec_iff_exists_ne_zero {ι : Type*} {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} {e : ι ≃ P} {M : ι → Fin n → ℤ}
    (hcov : IsLocallyRegulatedCover R P) (hab : IsAbout R x P)
    (hM : IsPrincipalMatrix x P e M) (j : Fin n) :
    IsBoundaryVec (P : Set (Box (Fin n))) x j ↔ ∃ i : ι, M i j ≠ 0 := by
  rw [isBoundaryVec_def]
  constructor
  · rintro ⟨Q, hQ, -, hne⟩
    exact ⟨e.symm ⟨Q, hQ⟩, by rw [hM, Equiv.apply_symm_apply]; exact hne⟩
  · rintro ⟨i, hne⟩
    exact ⟨(e i).1, (e i).2, mem_boxIcc_of_isAbout hcov hab (e i).2, by rwa [← hM i j]⟩

/-- The boundary vectors of `x` with respect to `P` coincide with the nonzero columns of any
principal matrix `M`. -/
theorem boundaryVecs_eq_nonzeroCols {ι : Type*} {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} {e : ι ≃ P} {M : ι → Fin n → ℤ}
    (hcov : IsLocallyRegulatedCover R P) (hab : IsAbout R x P)
    (hM : IsPrincipalMatrix x P e M) :
    boundaryVecs (P : Set (Box (Fin n))) x = nonzeroCols M := by
  ext j
  rw [mem_boundaryVecs_iff, mem_nonzeroCols_iff, isBoundaryVec_iff_exists_ne_zero hcov hab hM]

/-- The boundary rank $\beta_{\mathcal{P}}(x)$ equals the number of nonzero columns of any
principal matrix `M`. -/
theorem boundaryRank_eq_card_nonzeroCols {ι : Type*} {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} {e : ι ≃ P} {M : ι → Fin n → ℤ}
    (hcov : IsLocallyRegulatedCover R P) (hab : IsAbout R x P)
    (hM : IsPrincipalMatrix x P e M) :
    boundaryRank (P : Set (Box (Fin n))) x = (nonzeroCols M).card := by
  rw [boundaryRank_def, boundaryVecs_eq_nonzeroCols hcov hab hM]

/-- The submatrix $M_{j,+}$ obtained by deleting column `j` and all rows with entry `-1` in
column `j`. -/
def submatrixPos {ι κ : Type*} (M : ι → κ → ℤ) (j : κ) :
    {i : ι // M i j ≠ -1} → {c : κ // c ≠ j} → ℤ :=
  fun i c ↦ M i.1 c.1

lemma submatrixPos_def {ι κ : Type*} (M : ι → κ → ℤ) (j : κ) :
    submatrixPos M j = fun (i : {i : ι // M i j ≠ -1}) (c : {c : κ // c ≠ j}) ↦ M i.1 c.1 := by
  rfl

@[simp] lemma submatrixPos_apply {ι κ : Type*} (M : ι → κ → ℤ) (j : κ)
    (i : {i : ι // M i j ≠ -1}) (c : {c : κ // c ≠ j}) :
    submatrixPos M j i c = M i.1 c.1 := by
  rfl

/-- The submatrix $M_{j,-}$ obtained by deleting column `j` and all rows with entry `+1` in
column `j`. -/
def submatrixNeg {ι κ : Type*} (M : ι → κ → ℤ) (j : κ) :
    {i : ι // M i j ≠ 1} → {c : κ // c ≠ j} → ℤ :=
  fun i c ↦ M i.1 c.1

lemma submatrixNeg_def {ι κ : Type*} (M : ι → κ → ℤ) (j : κ) :
    submatrixNeg M j = fun (i : {i : ι // M i j ≠ 1}) (c : {c : κ // c ≠ j}) ↦ M i.1 c.1 := by
  rfl

@[simp] lemma submatrixNeg_apply {ι κ : Type*} (M : ι → κ → ℤ) (j : κ)
    (i : {i : ι // M i j ≠ 1}) (c : {c : κ // c ≠ j}) :
    submatrixNeg M j i c = M i.1 c.1 := by
  rfl

lemma isSignMatrix_submatrixPos {ι κ : Type*} {M : ι → κ → ℤ} (hM : IsSignMatrix M) (j : κ) :
    IsSignMatrix (submatrixPos M j) :=
  fun i c ↦ hM i.1 c.1

lemma isSignMatrix_submatrixNeg {ι κ : Type*} {M : ι → κ → ℤ} (hM : IsSignMatrix M) (j : κ) :
    IsSignMatrix (submatrixNeg M j) :=
  fun i c ↦ hM i.1 c.1

/-- The subcollection $\mathcal{P}_{j,+} = \{Q \in \mathcal{P} \mid \pi_j(B_Q(x)) \neq -1\}$. -/
noncomputable def boxesPos (P : Finset (Box (Fin n))) (x : Fin n → ℝ) (j : Fin n) :
    Finset (Box (Fin n)) :=
  by classical exact P.filter fun Q ↦ boundaryIncidence Q x j ≠ -1

lemma boxesPos_def (P : Finset (Box (Fin n))) (x : Fin n → ℝ) (j : Fin n) :
    boxesPos P x j = (by classical exact P.filter fun Q ↦ boundaryIncidence Q x j ≠ -1) := by
  rfl

@[simp] lemma mem_boxesPos_iff {P : Finset (Box (Fin n))} {x : Fin n → ℝ} {j : Fin n}
    {Q : Box (Fin n)} :
    Q ∈ boxesPos P x j ↔ Q ∈ P ∧ boundaryIncidence Q x j ≠ -1 := by
  classical
  rw [boxesPos_def, Finset.mem_filter]

/-- The subcollection $\mathcal{P}_{j,-} = \{Q \in \mathcal{P} \mid \pi_j(B_Q(x)) \neq +1\}$. -/
noncomputable def boxesNeg (P : Finset (Box (Fin n))) (x : Fin n → ℝ) (j : Fin n) :
    Finset (Box (Fin n)) :=
  by classical exact P.filter fun Q ↦ boundaryIncidence Q x j ≠ 1

lemma boxesNeg_def (P : Finset (Box (Fin n))) (x : Fin n → ℝ) (j : Fin n) :
    boxesNeg P x j = (by classical exact P.filter fun Q ↦ boundaryIncidence Q x j ≠ 1) := by
  rfl

@[simp] lemma mem_boxesNeg_iff {P : Finset (Box (Fin n))} {x : Fin n → ℝ} {j : Fin n}
    {Q : Box (Fin n)} :
    Q ∈ boxesNeg P x j ↔ Q ∈ P ∧ boundaryIncidence Q x j ≠ 1 := by
  classical
  rw [boxesNeg_def, Finset.mem_filter]

/-- The projection $\pi_{A}(\mathcal{P}_{j,+})$ onto the complementary coordinates
$A = \{1, \dots, n\} \setminus \{j\}$. -/
noncomputable def projBoxesPos {k : ℕ} (P : Finset (Box (Fin (k + 1)))) (x : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) : Finset (Box (Fin k)) :=
  by classical exact (boxesPos P x j).image fun Q ↦ Q.face j

lemma projBoxesPos_def {k : ℕ} (P : Finset (Box (Fin (k + 1)))) (x : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) :
    projBoxesPos P x j = (by classical exact (boxesPos P x j).image fun Q ↦ Q.face j) := by
  rfl

@[simp] lemma mem_projBoxesPos_iff {k : ℕ} {P : Finset (Box (Fin (k + 1)))} {x : Fin (k + 1) → ℝ}
    {j : Fin (k + 1)} {B : Box (Fin k)} :
    B ∈ projBoxesPos P x j ↔ ∃ Q ∈ boxesPos P x j, Q.face j = B := by
  classical
  rw [projBoxesPos_def, Finset.mem_image]

/-- The projection $\pi_{A}(\mathcal{P}_{j,-})$ onto the complementary coordinates
$A = \{1, \dots, n\} \setminus \{j\}$. -/
noncomputable def projBoxesNeg {k : ℕ} (P : Finset (Box (Fin (k + 1)))) (x : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) : Finset (Box (Fin k)) :=
  by classical exact (boxesNeg P x j).image fun Q ↦ Q.face j

lemma projBoxesNeg_def {k : ℕ} (P : Finset (Box (Fin (k + 1)))) (x : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) :
    projBoxesNeg P x j = (by classical exact (boxesNeg P x j).image fun Q ↦ Q.face j) := by
  rfl

@[simp] lemma mem_projBoxesNeg_iff {k : ℕ} {P : Finset (Box (Fin (k + 1)))} {x : Fin (k + 1) → ℝ}
    {j : Fin (k + 1)} {B : Box (Fin k)} :
    B ∈ projBoxesNeg P x j ↔ ∃ Q ∈ boxesNeg P x j, Q.face j = B := by
  classical
  rw [projBoxesNeg_def, Finset.mem_image]

/-- Projection of a point `x : Fin n → ℝ` onto a coordinate subset `B : Finset (Fin n)`. -/
def projPoint (B : Finset (Fin n)) (x : Fin n → ℝ) : B → ℝ :=
  fun c ↦ x c.1

lemma projPoint_def (B : Finset (Fin n)) (x : Fin n → ℝ) :
    projPoint B x = fun c : B ↦ x c.1 := by
  rfl

/-- Projection of a box `R : Box (Fin n)` onto a coordinate subset `B : Finset (Fin n)`. -/
def projBox (B : Finset (Fin n)) (R : Box (Fin n)) : Box B where
  lower := fun c ↦ R.lower c.1
  upper := fun c ↦ R.upper c.1
  lower_lt_upper := fun c ↦ R.lower_lt_upper c.1

lemma projBox_def (B : Finset (Fin n)) (R : Box (Fin n)) :
    projBox B R = ⟨fun c : B ↦ R.lower c.1, fun c : B ↦ R.upper c.1,
      fun c : B ↦ R.lower_lt_upper c.1⟩ := by
  rfl

/-- Projection of a point `x : Fin n → ℝ` onto `Fin B.card` via the order embedding of `B`. -/
def projPointFin (B : Finset (Fin n)) (x : Fin n → ℝ) : Fin B.card → ℝ :=
  fun c ↦ x (B.orderEmbOfFin rfl c)

lemma projPointFin_def (B : Finset (Fin n)) (x : Fin n → ℝ) :
    projPointFin B x = fun c ↦ x (B.orderEmbOfFin rfl c) := by
  rfl

/-- Projection of a box `R : Box (Fin n)` onto `Fin B.card` via the order embedding of `B`. -/
def projBoxFin (B : Finset (Fin n)) (R : Box (Fin n)) : Box (Fin B.card) where
  lower := fun c ↦ R.lower (B.orderEmbOfFin rfl c)
  upper := fun c ↦ R.upper (B.orderEmbOfFin rfl c)
  lower_lt_upper := fun c ↦ R.lower_lt_upper (B.orderEmbOfFin rfl c)

lemma projBoxFin_def (B : Finset (Fin n)) (R : Box (Fin n)) :
    projBoxFin B R = ⟨fun c ↦ R.lower (B.orderEmbOfFin rfl c),
      fun c ↦ R.upper (B.orderEmbOfFin rfl c),
      fun c ↦ R.lower_lt_upper (B.orderEmbOfFin rfl c)⟩ := by
  rfl

@[simp] lemma boundaryIncidence_projBoxFin (B : Finset (Fin n)) (Q : Box (Fin n))
    (x : Fin n → ℝ) (c : Fin B.card) :
    boundaryIncidence (projBoxFin B Q) (projPointFin B x) c =
      boundaryIncidence Q x (B.orderEmbOfFin rfl c) := by
  classical
  rw [boundaryIncidence_def, boundaryIncidence_def, projBoxFin_def, projPointFin_def]

@[simp] lemma boundaryIncidence_boxFace {k : ℕ} (Q : Box (Fin (k + 1))) (x : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (c : Fin k) :
    boundaryIncidence (Q.face j) (x ∘ j.succAbove) c = boundaryIncidence Q x (j.succAbove c) := by
  classical
  rw [boundaryIncidence_def, boundaryIncidence_def]
  rfl

private lemma projBoxes_side_cover_and_about {k : ℕ} {R : Box (Fin (k + 1))}
    {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    (hcov : IsLocallyRegulatedCover R P) (hab : IsAbout R x P) (j : Fin (k + 1))
    (S : Finset (Box (Fin (k + 1)))) (hSP : S ⊆ P) (t : ℝ)
    (ht : t ∈ Set.Icc (R.lower j) (R.upper j))
    (hmemS : ∀ Q ∈ P, Q.lower j ≤ t → t ≤ Q.upper j → Q ∈ S) :
    IsLocallyRegulatedCover (R.face j) (by classical exact S.image fun Q ↦ Q.face j) ∧
      IsAbout (R.face j) (x ∘ j.succAbove) (by classical exact S.image fun Q ↦ Q.face j) := by
  classical
  obtain ⟨hxR, hcoords⟩ := (isAbout_iff_coords hcov).mp hab
  have hcov' : IsLocallyRegulatedCover (R.face j) (S.image fun Q ↦ Q.face j) := by
    rw [isLocallyRegulatedCover_def]
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun B hB ↦ ?_
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hB
      exact Box.le_iff_Icc.mp (Box.face_mono (hcov.le_of_mem (hSP hQ)) j)
    · intro y hy
      have hzR : j.insertNth t y ∈ Box.Icc R := Box.mapsTo_insertNth_face_Icc R ht hy
      rw [← hcov.biUnion_Icc] at hzR
      obtain ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.mp hzR
      have hzQj := mem_boxIcc_iff.mp hzQ j
      simp only [Fin.insertNth_apply_same] at hzQj
      refine Set.mem_biUnion (Finset.mem_image_of_mem _ (hmemS Q hQ hzQj.1 hzQj.2))
        (mem_boxIcc_iff.mpr fun c ↦ ?_)
      have hzc := mem_boxIcc_iff.mp hzQ (j.succAbove c)
      simp only [Fin.insertNth_apply_succAbove] at hzc
      exact hzc
  refine ⟨hcov', (isAbout_iff_coords hcov').mpr ⟨mem_boxIoo_iff.mpr fun c ↦
    mem_boxIoo_iff.mp hxR (j.succAbove c), fun B hB c ↦ ?_⟩⟩
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hB
  exact hcoords Q (hSP hQ) (j.succAbove c)

private lemma projBoxes_side_partition {k : ℕ} {R : Box (Fin (k + 1))}
    {P : Finset (Box (Fin (k + 1)))}
    (hpart : IsLocallyRegulatedPartition R P) (j : Fin (k + 1))
    (S : Finset (Box (Fin (k + 1)))) (hSP : S ⊆ P)
    (hcov' : IsLocallyRegulatedCover (R.face j) (by classical exact S.image fun Q ↦ Q.face j))
    (t : ℝ) (htQ : ∀ Q ∈ S, Q.lower j < t ∧ t < Q.upper j) :
    IsLocallyRegulatedPartition (R.face j) (by classical exact S.image fun Q ↦ Q.face j) ∧
      Set.InjOn (fun Q : Box (Fin (k + 1)) ↦ Q.face j) S := by
  classical
  have hlift : ∀ {Q : Box (Fin (k + 1))}, Q ∈ S → ∀ {y : Fin k → ℝ}, y ∈ Box.Ioo (Q.face j) →
      j.insertNth t y ∈ Box.Ioo Q := fun {Q} hQ {y} hy ↦
    mem_boxIoo_iff.mpr fun i ↦ by
      cases i using j.succAboveCases with
      | x => simpa only [Fin.insertNth_apply_same] using htQ Q hQ
      | p c =>
        have hyc := mem_boxIoo_iff.mp hy c
        rw [Fin.insertNth_apply_succAbove]
        exact hyc
  refine ⟨(isLocallyRegulatedPartition_def _ _).mpr ⟨hcov', fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩, ?_⟩
  · obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₁)
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₂)
    change Disjoint (Box.Ioo (Q₁.face j)) (Box.Ioo (Q₂.face j))
    rw [Set.disjoint_left]
    exact fun y hy₁ hy₂ ↦ Set.disjoint_left.mp
      (hpart.pairwiseDisjoint (hSP hQ₁) (hSP hQ₂) (fun h ↦ hne (congr_arg (fun Q ↦ Q.face j) h)))
      (hlift hQ₁ hy₁) (hlift hQ₂ hy₂)
  · intro Q₁ hQ₁ Q₂ hQ₂ hEq
    dsimp only at hEq
    by_contra hne
    let y : Fin k → ℝ := fun c ↦ ((Q₁.face j).lower c + (Q₁.face j).upper c) / 2
    have hy₁ : y ∈ Box.Ioo (Q₁.face j) := mem_boxIoo_iff.mpr fun c ↦ by
      have := (Q₁.face j).lower_lt_upper c; dsimp [y]; constructor <;> linarith
    have hy₂ : y ∈ Box.Ioo (Q₂.face j) := by rwa [← hEq]
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint (hSP hQ₁) (hSP hQ₂) hne)
      (hlift hQ₁ hy₁) (hlift hQ₂ hy₂)

/-- The positive projection $\pi_A(\mathcal{P}_{j,+})$ of a locally regulated cover about `x`
is a locally regulated cover of $\pi_A(R)$ about $\pi_A(x)$. -/
theorem isLocallyRegulatedCover_and_isAbout_projBoxesPos {k : ℕ}
    {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    (hcov : IsLocallyRegulatedCover R P) (hab : IsAbout R x P) (j : Fin (k + 1)) :
    IsLocallyRegulatedCover (R.face j) (projBoxesPos P x j) ∧
      IsAbout (R.face j) (x ∘ j.succAbove) (projBoxesPos P x j) := by
  have hxj := mem_boxIoo_iff.mp ((isAbout_iff_coords hcov).mp hab).1 j
  rw [projBoxesPos_def]
  exact projBoxes_side_cover_and_about hcov hab j (boxesPos P x j)
    (fun Q hQ ↦ (mem_boxesPos_iff.mp hQ).1) ((x j + R.upper j) / 2)
    ⟨by linarith, by linarith⟩ fun Q hQ _ hle ↦ mem_boxesPos_iff.mpr ⟨hQ, fun hneg ↦ by
      linarith [boundaryIncidence_eq_neg_one_iff.mp hneg]⟩

/-- The negative projection $\pi_A(\mathcal{P}_{j,-})$ of a locally regulated cover about `x`
is a locally regulated cover of $\pi_A(R)$ about $\pi_A(x)$. -/
theorem isLocallyRegulatedCover_and_isAbout_projBoxesNeg {k : ℕ}
    {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    (hcov : IsLocallyRegulatedCover R P) (hab : IsAbout R x P) (j : Fin (k + 1)) :
    IsLocallyRegulatedCover (R.face j) (projBoxesNeg P x j) ∧
      IsAbout (R.face j) (x ∘ j.succAbove) (projBoxesNeg P x j) := by
  have hxj := mem_boxIoo_iff.mp ((isAbout_iff_coords hcov).mp hab).1 j
  rw [projBoxesNeg_def]
  exact projBoxes_side_cover_and_about hcov hab j (boxesNeg P x j)
    (fun Q hQ ↦ (mem_boxesNeg_iff.mp hQ).1) ((R.lower j + x j) / 2)
    ⟨by linarith, by linarith⟩ fun Q hQ hge _ ↦ mem_boxesNeg_iff.mpr ⟨hQ, fun hpos ↦ by
      linarith [boundaryIncidence_eq_one_iff.mp hpos]⟩

/-- On a locally regulated partition about `x`, projecting along coordinate `j` is injective on
`boxesPos P x j` and produces a locally regulated partition of `R.face j` about
`x ∘ j.succAbove`. -/
theorem isLocallyRegulatedPartition_projBoxesPos {k : ℕ}
    {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P) (j : Fin (k + 1)) :
    IsLocallyRegulatedPartition (R.face j) (projBoxesPos P x j) ∧
      Set.InjOn (fun Q : Box (Fin (k + 1)) ↦ Q.face j) (boxesPos P x j) := by
  obtain ⟨hxR, hcoords⟩ := (isAbout_iff_coords hpart.isCover).mp hab
  have hxj := mem_boxIoo_iff.mp hxR j
  have hcov' := (isLocallyRegulatedCover_and_isAbout_projBoxesPos hpart.isCover hab j).1
  rw [projBoxesPos_def] at hcov' ⊢
  refine projBoxes_side_partition hpart j (boxesPos P x j)
    (fun Q hQ ↦ (mem_boxesPos_iff.mp hQ).1) hcov' ((x j + R.upper j) / 2) fun Q hQ ↦ ?_
  obtain ⟨hQP, hne⟩ := mem_boxesPos_iff.mp hQ
  have hlo := (mem_boxIcc_iff.mp (mem_boxIcc_of_isAbout hpart.isCover hab hQP) j).1
  have hup : Q.upper j = R.upper j := by
    rcases (hcoords Q hQP j).2 with h | h
    · exact absurd (boundaryIncidence_eq_neg_one_iff.mpr h.symm) hne
    · exact h
  constructor <;> linarith

/-- On a locally regulated partition about `x`, projecting along coordinate `j` is injective on
`boxesNeg P x j` and produces a locally regulated partition of `R.face j` about
`x ∘ j.succAbove`. -/
theorem isLocallyRegulatedPartition_projBoxesNeg {k : ℕ}
    {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P) (j : Fin (k + 1)) :
    IsLocallyRegulatedPartition (R.face j) (projBoxesNeg P x j) ∧
      Set.InjOn (fun Q : Box (Fin (k + 1)) ↦ Q.face j) (boxesNeg P x j) := by
  obtain ⟨hxR, hcoords⟩ := (isAbout_iff_coords hpart.isCover).mp hab
  have hxj := mem_boxIoo_iff.mp hxR j
  have hcov' := (isLocallyRegulatedCover_and_isAbout_projBoxesNeg hpart.isCover hab j).1
  rw [projBoxesNeg_def] at hcov' ⊢
  refine projBoxes_side_partition hpart j (boxesNeg P x j)
    (fun Q hQ ↦ (mem_boxesNeg_iff.mp hQ).1) hcov' ((R.lower j + x j) / 2) fun Q hQ ↦ ?_
  obtain ⟨hQP, hne⟩ := mem_boxesNeg_iff.mp hQ
  have hup := (mem_boxIcc_iff.mp (mem_boxIcc_of_isAbout hpart.isCover hab hQP) j).2
  have hlo : Q.lower j = R.lower j := by
    rcases (hcoords Q hQP j).1 with h | h
    · exact absurd (boundaryIncidence_eq_one_iff.mpr h.symm) hne
    · exact h
  constructor <;> linarith

/-- For a locally regulated cover `P` about `x` with principal matrix `M`, if the face projection
`(·.face j)` is injective on `boxesPos P x j`, then the positive submatrix
`fun i c ↦ M i.1 (j.succAbove c)` is a principal matrix of `x ∘ j.succAbove` with respect to
`projBoxesPos P x j`. -/
theorem exists_equiv_isPrincipalMatrix_submatrixPos_of_injOn {k : ℕ} {ι : Type*}
    {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    {e : ι ≃ P} {M : ι → Fin (k + 1) → ℤ}
    (_hcov : IsLocallyRegulatedCover R P) (_hab : IsAbout R x P)
    (hM : IsPrincipalMatrix x P e M) (j : Fin (k + 1))
    (hinj : Set.InjOn (·.face j) (boxesPos P x j : Set (Box (Fin (k + 1))))) :
    ∃ e' : {i : ι // M i j ≠ -1} ≃ projBoxesPos P x j,
      IsPrincipalMatrix (x ∘ j.succAbove) (projBoxesPos P x j) e'
        (fun i c ↦ M i.1 (j.succAbove c)) := by
  let f : {i : ι // M i j ≠ -1} → projBoxesPos P x j := fun i ↦
    ⟨(e i.1).1.face j, mem_projBoxesPos_iff.mpr ⟨(e i.1).1,
      mem_boxesPos_iff.mpr ⟨(e i.1).2, (hM i.1 j) ▸ i.2⟩, rfl⟩⟩
  have hf_bij : Function.Bijective f := ⟨fun i₁ i₂ hEq ↦ by
    have hQeq := hinj (mem_boxesPos_iff.mpr ⟨(e i₁.1).2, (hM i₁.1 j) ▸ i₁.2⟩)
      (mem_boxesPos_iff.mpr ⟨(e i₂.1).2, (hM i₂.1 j) ▸ i₂.2⟩) (congr_arg Subtype.val hEq)
    exact Subtype.ext (e.injective (Subtype.ext hQeq)),
    fun ⟨B, hB⟩ ↦ by
      obtain ⟨Q, hQ, rfl⟩ := mem_projBoxesPos_iff.mp hB
      obtain ⟨hQP, hne⟩ := mem_boxesPos_iff.mp hQ
      refine ⟨⟨e.symm ⟨Q, hQP⟩, by rw [hM, Equiv.apply_symm_apply]; exact hne⟩, ?_⟩
      ext; simp [f]⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun i c ↦ ?_⟩
  change M i.1 (j.succAbove c) = boundaryIncidence ((e i.1).1.face j) (x ∘ j.succAbove) c
  rw [boundaryIncidence_boxFace, hM]

/-- For a locally regulated cover `P` about `x` with principal matrix `M`, if the face projection
`(·.face j)` is injective on `boxesNeg P x j`, then the negative submatrix
`fun i c ↦ M i.1 (j.succAbove c)` is a principal matrix of `x ∘ j.succAbove` with respect to
`projBoxesNeg P x j`. -/
theorem exists_equiv_isPrincipalMatrix_submatrixNeg_of_injOn {k : ℕ} {ι : Type*}
    {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    {e : ι ≃ P} {M : ι → Fin (k + 1) → ℤ}
    (_hcov : IsLocallyRegulatedCover R P) (_hab : IsAbout R x P)
    (hM : IsPrincipalMatrix x P e M) (j : Fin (k + 1))
    (hinj : Set.InjOn (·.face j) (boxesNeg P x j : Set (Box (Fin (k + 1))))) :
    ∃ e' : {i : ι // M i j ≠ 1} ≃ projBoxesNeg P x j,
      IsPrincipalMatrix (x ∘ j.succAbove) (projBoxesNeg P x j) e'
        (fun i c ↦ M i.1 (j.succAbove c)) := by
  let f : {i : ι // M i j ≠ 1} → projBoxesNeg P x j := fun i ↦
    ⟨(e i.1).1.face j, mem_projBoxesNeg_iff.mpr ⟨(e i.1).1,
      mem_boxesNeg_iff.mpr ⟨(e i.1).2, (hM i.1 j) ▸ i.2⟩, rfl⟩⟩
  have hf_bij : Function.Bijective f := ⟨fun i₁ i₂ hEq ↦ by
    have hQeq := hinj (mem_boxesNeg_iff.mpr ⟨(e i₁.1).2, (hM i₁.1 j) ▸ i₁.2⟩)
      (mem_boxesNeg_iff.mpr ⟨(e i₂.1).2, (hM i₂.1 j) ▸ i₂.2⟩) (congr_arg Subtype.val hEq)
    exact Subtype.ext (e.injective (Subtype.ext hQeq)),
    fun ⟨B, hB⟩ ↦ by
      obtain ⟨Q, hQ, rfl⟩ := mem_projBoxesNeg_iff.mp hB
      obtain ⟨hQP, hne⟩ := mem_boxesNeg_iff.mp hQ
      refine ⟨⟨e.symm ⟨Q, hQP⟩, by rw [hM, Equiv.apply_symm_apply]; exact hne⟩, ?_⟩
      ext; simp [f]⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun i c ↦ ?_⟩
  change M i.1 (j.succAbove c) = boundaryIncidence ((e i.1).1.face j) (x ∘ j.succAbove) c
  rw [boundaryIncidence_boxFace, hM]

/-- For a locally regulated partition `P` about `x` with principal matrix `M`, the positive
submatrix `fun i c ↦ M i.1 (j.succAbove c)` is a principal matrix of `x ∘ j.succAbove` with
respect to `projBoxesPos P x j`. -/
theorem exists_equiv_isPrincipalMatrix_submatrixPos {k : ℕ} {ι : Type*}
    {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    {e : ι ≃ P} {M : ι → Fin (k + 1) → ℤ}
    (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P)
    (hM : IsPrincipalMatrix x P e M) (j : Fin (k + 1)) :
    ∃ e' : {i : ι // M i j ≠ -1} ≃ projBoxesPos P x j,
      IsPrincipalMatrix (x ∘ j.succAbove) (projBoxesPos P x j) e'
        (fun i c ↦ M i.1 (j.succAbove c)) :=
  exists_equiv_isPrincipalMatrix_submatrixPos_of_injOn hpart.isCover hab hM j
    (isLocallyRegulatedPartition_projBoxesPos hpart hab j).2

/-- For a locally regulated partition `P` about `x` with principal matrix `M`, the negative
submatrix `fun i c ↦ M i.1 (j.succAbove c)` is a principal matrix of `x ∘ j.succAbove` with
respect to `projBoxesNeg P x j`. -/
theorem exists_equiv_isPrincipalMatrix_submatrixNeg {k : ℕ} {ι : Type*}
    {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    {e : ι ≃ P} {M : ι → Fin (k + 1) → ℤ}
    (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P)
    (hM : IsPrincipalMatrix x P e M) (j : Fin (k + 1)) :
    ∃ e' : {i : ι // M i j ≠ 1} ≃ projBoxesNeg P x j,
      IsPrincipalMatrix (x ∘ j.succAbove) (projBoxesNeg P x j) e'
        (fun i c ↦ M i.1 (j.succAbove c)) :=
  exists_equiv_isPrincipalMatrix_submatrixNeg_of_injOn hpart.isCover hab hM j
    (isLocallyRegulatedPartition_projBoxesNeg hpart hab j).2

/-- Formalization note for Lemma `\label{lem:principal0}` (ii)
(`RegulatedPartitions20260304.tex:408`): for a general locally regulated *cover* (not a partition),
two distinct rectangles in `boxesPos P x j` can share the same face projection under `(·.face j)`,
so `M_{j,+}` can have strictly more rows than `projBoxesPos P x j` has elements. Concretely, on
`[-1, 1]²` about `0`, the cover `{[-1, 0] × [-1, 1], [0, 1] × [-1, 1], [-1, 1]²}` has two distinct
boxes in `boxesPos` at `j = 0` that both project to `[-1, 1]`. -/
theorem not_lem_principal0_cover_literal :
    ∃ (R : Box (Fin 2)) (x : Fin 2 → ℝ) (P : Finset (Box (Fin 2)))
      (M : P → Fin 2 → ℤ),
      IsLocallyRegulatedCover R P ∧ IsAbout R x P ∧
      IsPrincipalMatrix x P (Equiv.refl P) M ∧
      ¬ ∃ e' : {i : P // M i 0 ≠ -1} ≃ projBoxesPos P x 0,
        IsPrincipalMatrix (x ∘ (0 : Fin 2).succAbove) (projBoxesPos P x 0) e'
          (fun i c ↦ M i.1 ((0 : Fin 2).succAbove c)) := by
  classical
  let qL : Box (Fin 2) :=
    ⟨![(-1 : ℝ), -1], ![0, 1], fun i ↦ by fin_cases i <;> norm_num⟩
  let qR : Box (Fin 2) :=
    ⟨![(0 : ℝ), -1], ![1, 1], fun i ↦ by fin_cases i <;> norm_num⟩
  let qU : Box (Fin 2) := unitBox 2
  let P : Finset (Box (Fin 2)) := {qL, qR, qU}
  have hcov : IsLocallyRegulatedCover (unitBox 2) P := by
    rw [isLocallyRegulatedCover_def]
    ext y
    simp only [Set.mem_iUnion, exists_prop, P, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, hy⟩
      · exact mem_boxIcc_iff.mpr fun i ↦ by
          have hi := mem_boxIcc_iff.mp hy i
          fin_cases i <;> simp [qL] at hi ⊢ <;> constructor <;> linarith
      · exact mem_boxIcc_iff.mpr fun i ↦ by
          have hi := mem_boxIcc_iff.mp hy i
          fin_cases i <;> simp [qR] at hi ⊢ <;> constructor <;> linarith
      · exact hy
    · intro hy
      exact ⟨qU, Or.inr (Or.inr rfl), hy⟩
  refine ⟨unitBox 2, 0, P, principalMatrix 0 P, hcov, ?_,
    isPrincipalMatrix_principalMatrix 0 P, ?_⟩
  · refine (isAbout_iff_coords hcov).mpr ⟨mem_boxIoo_iff.mpr fun i ↦ by simp, fun Q hQ j ↦ ?_⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl <;> fin_cases j <;> simp [qL, qR, qU]
  · rintro ⟨e', _⟩
    have hqR_mem : qR ∈ P := by simp [P]
    have hqU_mem : qU ∈ P := by simp [P]
    have hqR_bi : principalMatrix 0 P ⟨qR, hqR_mem⟩ 0 ≠ -1 := by
      rw [principalMatrix_apply, boundaryIncidence_def]
      simp [qR]
    have hqU_bi : principalMatrix 0 P ⟨qU, hqU_mem⟩ 0 ≠ -1 := by
      rw [principalMatrix_apply, boundaryIncidence_def]
      simp [qU]
    have hface_eq : ∀ Q ∈ P, Q.face (0 : Fin 2) = unitBox 1 := fun Q hQ ↦ by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl <;>
        exact Box.ext fun y ↦ forall_congr' fun i ↦ by
          fin_cases i; simp [Box.face, qL, qR, qU]
    have hall_eq : ∀ B ∈ projBoxesPos P 0 (0 : Fin 2), B = unitBox 1 := fun B hB ↦ by
      obtain ⟨Q, hQ, rfl⟩ := mem_projBoxesPos_iff.mp hB
      exact hface_eq Q (mem_boxesPos_iff.mp hQ).1
    let a : {i : P // principalMatrix 0 P i 0 ≠ -1} := ⟨⟨qR, hqR_mem⟩, hqR_bi⟩
    let b : {i : P // principalMatrix 0 P i 0 ≠ -1} := ⟨⟨qU, hqU_mem⟩, hqU_bi⟩
    have heq_img : e' a = e' b :=
      Subtype.ext ((hall_eq _ (e' a).2).trans (hall_eq _ (e' b).2).symm)
    have hab_eq : qR = qU :=
      congr_arg Subtype.val (congr_arg Subtype.val (e'.injective heq_img))
    have hlo0 : qR.lower 0 = qU.lower 0 := congr_arg (fun B ↦ B.lower 0) hab_eq
    simp [qR, qU] at hlo0

/-- In a locally regulated partition about `x`, every nonzero boundary incidence in coordinate `j`
is matched by an opposite boundary incidence in coordinate `j`. -/
theorem exists_neg_boundaryIncidence_of_partition {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P)
    {Q : Box (Fin n)} (hQ : Q ∈ P) {j : Fin n} (hne : boundaryIncidence Q x j ≠ 0) :
    ∃ Q' ∈ P, boundaryIncidence Q' x j = - boundaryIncidence Q x j := by
  obtain ⟨hxR, hcoords⟩ := (isAbout_iff_coords hpart.isCover).mp hab
  have hbounds := Box.le_iff_bounds.mp (hpart.isCover.le_of_mem hQ)
  have hxj := mem_boxIoo_iff.mp hxR j
  rcases boundaryIncidence_mem_sign Q x j with h0 | hpos | hneg
  · exact absurd h0 hne
  · rw [hpos]
    have hQlo : Q.lower j = x j := (boundaryIncidence_eq_one_iff.mp hpos).symm
    have hQup : Q.upper j = R.upper j := by
      rcases (hcoords Q hQ j).2 with h | h
      · linarith [Q.lower_lt_upper j]
      · exact h
    let y : Fin n → ℝ := fun k ↦
      if k = j then (R.lower j + x j) / 2 else (Q.lower k + Q.upper k) / 2
    have hyR : y ∈ Box.Icc R := mem_boxIcc_iff.mpr fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp only [y, ↓reduceIte]; constructor <;> linarith
      · have := Q.lower_lt_upper k; have := hbounds.1 k; have := hbounds.2 k
        simp only [y, hkj, ↓reduceIte]; constructor <;> linarith
    rw [← hpart.isCover.biUnion_Icc] at hyR
    obtain ⟨Q', hQ', hyQ'⟩ := Set.mem_iUnion₂.mp hyR
    refine ⟨Q', hQ', ?_⟩
    rw [boundaryIncidence_eq_neg_one_iff]
    rcases (hcoords Q' hQ' j).2 with h | h
    · exact h.symm
    · exfalso
      have hneQ : Q' ≠ Q := by
        rintro rfl
        have := (mem_boxIcc_iff.mp hyQ' j).1
        simp only [y, ↓reduceIte] at this
        linarith
      have hyj := mem_boxIcc_iff.mp hyQ' j; simp only [y, ↓reduceIte] at hyj
      exact not_disjoint_of_coord_overlap hyQ'
        (max_lt (lt_min (Q'.lower_lt_upper j) (by linarith))
          (lt_min (by linarith) (Q.lower_lt_upper j)))
        (hpart.pairwiseDisjoint hQ' hQ hneQ)
  · rw [hneg]
    have hQup : Q.upper j = x j := (boundaryIncidence_eq_neg_one_iff.mp hneg).symm
    have hQlo : Q.lower j = R.lower j := by
      rcases (hcoords Q hQ j).1 with h | h
      · linarith [Q.lower_lt_upper j]
      · exact h
    let y : Fin n → ℝ := fun k ↦
      if k = j then (x j + R.upper j) / 2 else (Q.lower k + Q.upper k) / 2
    have hyR : y ∈ Box.Icc R := mem_boxIcc_iff.mpr fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp only [y, ↓reduceIte]; constructor <;> linarith
      · have := Q.lower_lt_upper k; have := hbounds.1 k; have := hbounds.2 k
        simp only [y, hkj, ↓reduceIte]; constructor <;> linarith
    rw [← hpart.isCover.biUnion_Icc] at hyR
    obtain ⟨Q', hQ', hyQ'⟩ := Set.mem_iUnion₂.mp hyR
    refine ⟨Q', hQ', ?_⟩
    rw [neg_neg, boundaryIncidence_eq_one_iff]
    rcases (hcoords Q' hQ' j).1 with h | h
    · exact h.symm
    · exfalso
      have hneQ : Q' ≠ Q := by
        rintro rfl
        have := (mem_boxIcc_iff.mp hyQ' j).2
        simp only [y, ↓reduceIte] at this
        linarith
      have hyj := mem_boxIcc_iff.mp hyQ' j; simp only [y, ↓reduceIte] at hyj
      exact not_disjoint_of_coord_overlap hyQ'
        (max_lt (lt_min (Q'.lower_lt_upper j) (by linarith))
          (lt_min (by linarith) (Q.lower_lt_upper j)))
        (hpart.pairwiseDisjoint hQ' hQ hneQ)

/-- In a principal matrix of a locally regulated partition about `x`, every nonzero entry has an
opposite entry in the same column. -/
theorem exists_neg_entry_of_isPrincipalMatrix {ι : Type*} {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} {e : ι ≃ P} {M : ι → Fin n → ℤ}
    (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P)
    (hM : IsPrincipalMatrix x P e M) {i : ι} {j : Fin n} (hne : M i j ≠ 0) :
    ∃ i' : ι, M i' j = - M i j := by
  rw [hM i j] at hne ⊢
  obtain ⟨Q', hQ', hEq⟩ := exists_neg_boundaryIncidence_of_partition hpart hab (e i).2 hne
  exact ⟨e.symm ⟨Q', hQ'⟩, by rw [hM, Equiv.apply_symm_apply]; exact hEq⟩

end PrincipalMatrices

end Papers.arxiv_2603_04693
