module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.SeparativeMatrix

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimal Locally Regulated Partitions About a Point

Formalizes the first half of Section 3 of Su Gao and Steve Jackson,
*On regulated partitions* (`arXiv:2603.04693v1`): projection minimality,
orthogonality about a point and its corollary, $e_j$-pairs with the merge and split lemmas, and
the 3D five-box non-minimal locally regulated partition without $e_j$-pairs.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 3: `\label{thm:minimal}`, Corollary on orthogonal projections,
  $e_j$-pairs, and the 3D five-box example.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

/-! ### 1. Projection Minimality and Orthogonality About a Point -/

section ProjectionMinimality

variable {n : ℕ}

/-- Extensionality for `Box ι` via coordinatewise equality of `lower` and `upper`. -/
lemma box_ext {ι : Type*} {P Q : Box ι}
    (hlo : ∀ i, P.lower i = Q.lower i) (hup : ∀ i, P.upper i = Q.upper i) : P = Q := by
  cases P; cases Q; simp only [Box.mk.injEq]; exact ⟨funext hlo, funext hup⟩

/-- Every box `Q : Box (Fin n)` has a nonempty open interior `Box.Ioo Q`. -/
lemma exists_mem_boxIoo (Q : Box (Fin n)) : ∃ y : Fin n → ℝ, y ∈ Box.Ioo Q :=
  ⟨fun i ↦ (Q.lower i + Q.upper i) / 2, mem_boxIoo_iff.mpr fun i ↦ by
    have := Q.lower_lt_upper i; constructor <;> linarith⟩

/-- In a locally regulated cover about `x`, `c` is a boundary vector iff some box has nonzero
boundary incidence at `(x, c)`. -/
lemma mem_boundaryVecs_iff_of_isAbout {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R Ps) (hab : IsAbout R x Ps)
    (c : Fin n) :
    c ∈ boundaryVecs (Ps : Set (Box (Fin n))) x ↔ ∃ Q ∈ Ps, boundaryIncidence Q x c ≠ 0 := by
  rw [mem_boundaryVecs_iff, isBoundaryVec_def]
  exact ⟨fun ⟨Q, hQ, _, hne⟩ ↦ ⟨Q, hQ, hne⟩,
    fun ⟨Q, hQ, hne⟩ ↦ ⟨Q, hQ, mem_boxIcc_of_isAbout hcov hab hQ, hne⟩⟩

lemma IsMinimalAbout.isPartition {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (h : IsMinimalAbout R x P) : IsLocallyRegulatedPartition R P :=
  (isMinimalAbout_def R x P ▸ h).1

lemma IsMinimalAbout.isAbout {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (h : IsMinimalAbout R x P) : IsAbout R x P :=
  (isMinimalAbout_def R x P ▸ h).2.1

lemma IsMinimalAbout.mem_boxIoo {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (h : IsMinimalAbout R x P) : x ∈ Box.Ioo R :=
  ((isAbout_iff_coords h.isPartition.isCover).mp h.isAbout).1

lemma IsMinimalAbout.card_eq_boundaryRank_add_one {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (h : IsMinimalAbout R x P) :
    P.card = boundaryRank (P : Set (Box (Fin n))) x + 1 := by
  rw [← partitionNum_eq_card_of_isAbout h.isPartition.isCover h.isAbout]
  exact (isMinimalAbout_def R x P ▸ h).2.2

/-- Coordinates of a box `Q ∈ P` in a cover about `x` determined by `boundaryIncidence Q x i`. -/
lemma coords_of_boundaryIncidence {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R P) (hab : IsAbout R x P)
    {Q : Box (Fin n)} (hQ : Q ∈ P) (i : Fin n) :
    (boundaryIncidence Q x i = 1 → Q.lower i = x i ∧ Q.upper i = R.upper i) ∧
    (boundaryIncidence Q x i = -1 → Q.lower i = R.lower i ∧ Q.upper i = x i) ∧
    (boundaryIncidence Q x i = 0 → Q.lower i = R.lower i ∧ Q.upper i = R.upper i) := by
  obtain ⟨_, hcoords⟩ := (isAbout_iff_coords hcov).mp hab
  have hlt := Q.lower_lt_upper i; obtain ⟨hlo, hup⟩ := hcoords Q hQ i
  refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hl := (boundaryIncidence_eq_one_iff.mp h1).symm
    exact hup.elim (fun hu ↦ by linarith) fun hu ↦ ⟨hl, hu⟩
  · have hu := (boundaryIncidence_eq_neg_one_iff.mp hm1).symm
    exact hlo.elim (fun hl ↦ by linarith) fun hl ↦ ⟨hl, hu⟩
  · obtain ⟨h1, h2⟩ := boundaryIncidence_eq_zero_iff.mp h0
    exact hlo.elim (fun hl ↦ absurd hl.symm h1) fun hl ↦
      hup.elim (fun hu ↦ absurd hu.symm h2) fun hu ↦ ⟨hl, hu⟩

/-- Any boundary vector `j` of a partition about `x` is witnessed with both `+1` and `-1`. -/
lemma exists_pos_neg_of_mem_boundaryVecs {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P)
    {j : Fin n} (hj : j ∈ boundaryVecs (P : Set (Box (Fin n))) x) :
    (∃ Q ∈ P, boundaryIncidence Q x j = 1) ∧ (∃ Q ∈ P, boundaryIncidence Q x j = -1) := by
  obtain ⟨Q, hQP, hne⟩ := (mem_boundaryVecs_iff_of_isAbout hpart.isCover hab j).mp hj
  obtain ⟨Q', hQ'P, hEq'⟩ := exists_neg_boundaryIncidence_of_partition hpart hab hQP hne
  rcases boundaryIncidence_mem_sign Q x j with h | h | h
  · exact absurd h hne
  · exact ⟨⟨Q, hQP, h⟩, ⟨Q', hQ'P, by omega⟩⟩
  · exact ⟨⟨Q', hQ'P, by omega⟩, ⟨Q, hQP, h⟩⟩

private lemma mem_boundaryVecs_projBoxesPos_iff {k : ℕ} {R : Box (Fin (k + 1))}
    {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P) (j : Fin (k + 1)) (c : Fin k) :
    c ∈ boundaryVecs (projBoxesPos P x j : Set (Box (Fin k))) (x ∘ j.succAbove) ↔
      ∃ Q ∈ boxesPos P x j, boundaryIncidence Q x (j.succAbove c) ≠ 0 := by
  obtain ⟨hc, ha⟩ := isLocallyRegulatedCover_and_isAbout_projBoxesPos hpart.isCover hab j
  rw [mem_boundaryVecs_iff_of_isAbout hc ha]
  exact ⟨fun ⟨_, hB, hne⟩ ↦ let ⟨Q, hQ, hBQ⟩ := mem_projBoxesPos_iff.mp hB
      ⟨Q, hQ, by rw [← hBQ, boundaryIncidence_boxFace] at hne; exact hne⟩,
    fun ⟨Q, hQ, hne⟩ ↦ ⟨Q.face j, mem_projBoxesPos_iff.mpr ⟨Q, hQ, rfl⟩,
      by rwa [boundaryIncidence_boxFace]⟩⟩

private lemma mem_boundaryVecs_projBoxesNeg_iff {k : ℕ} {R : Box (Fin (k + 1))}
    {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P) (j : Fin (k + 1)) (c : Fin k) :
    c ∈ boundaryVecs (projBoxesNeg P x j : Set (Box (Fin k))) (x ∘ j.succAbove) ↔
      ∃ Q ∈ boxesNeg P x j, boundaryIncidence Q x (j.succAbove c) ≠ 0 := by
  obtain ⟨hc, ha⟩ := isLocallyRegulatedCover_and_isAbout_projBoxesNeg hpart.isCover hab j
  rw [mem_boundaryVecs_iff_of_isAbout hc ha]
  exact ⟨fun ⟨_, hB, hne⟩ ↦ let ⟨Q, hQ, hBQ⟩ := mem_projBoxesNeg_iff.mp hB
      ⟨Q, hQ, by rw [← hBQ, boundaryIncidence_boxFace] at hne; exact hne⟩,
    fun ⟨Q, hQ, hne⟩ ↦ ⟨Q.face j, mem_projBoxesNeg_iff.mpr ⟨Q, hQ, rfl⟩,
      by rwa [boundaryIncidence_boxFace]⟩⟩

/-- Cardinality of `projBoxesPos P x j` equals that of `boxesPos P x j`. -/
lemma card_projBoxesPos_eq {k : ℕ} {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ}
    {P : Finset (Box (Fin (k + 1)))} (hpart : IsLocallyRegulatedPartition R P)
    (hab : IsAbout R x P) (j : Fin (k + 1)) :
    (projBoxesPos P x j).card = (boxesPos P x j).card := by
  classical
  rw [projBoxesPos_def]
  exact Finset.card_image_of_injOn (isLocallyRegulatedPartition_projBoxesPos hpart hab j).2

/-- Cardinality of `projBoxesNeg P x j` equals that of `boxesNeg P x j`. -/
lemma card_projBoxesNeg_eq {k : ℕ} {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ}
    {P : Finset (Box (Fin (k + 1)))} (hpart : IsLocallyRegulatedPartition R P)
    (hab : IsAbout R x P) (j : Fin (k + 1)) :
    (projBoxesNeg P x j).card = (boxesNeg P x j).card := by
  classical
  rw [projBoxesNeg_def]
  exact Finset.card_image_of_injOn (isLocallyRegulatedPartition_projBoxesNeg hpart hab j).2

private lemma card_filter_sign_ge {R : Box (Fin n)} {x : Fin n → ℝ} {P : Finset (Box (Fin n))}
    (hpart : IsLocallyRegulatedPartition R P) (hab : IsAbout R x P) (j : Fin n) (s : ℤ)
    (B : Finset (Fin n)) (hSne : ∃ Q ∈ P, boundaryIncidence Q x j = s)
    (hBsub : B ⊆ boundaryVecs (P : Set (Box (Fin n))) x)
    (hzero : ∀ Q ∈ P, boundaryIncidence Q x j ≠ s → ∀ c ∈ B, boundaryIncidence Q x c = 0) :
    B.card + 1 ≤ (by classical exact (P.filter fun Q ↦ boundaryIncidence Q x j = s).card) := by
  classical
  obtain ⟨Q₀, hQ₀P, hQ₀s⟩ := hSne
  by_cases hB : B = ∅
  · exact hB ▸ by simpa using Finset.card_pos.mpr ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀P, hQ₀s⟩⟩
  · have hM := isPrincipalMatrix_principalMatrix x P
    have hsign := isSignMatrix_of_isPrincipalMatrix hM
    have hsep := isSeparative_of_isLocallyRegulatedPartition hpart hab hM
    let N : {Q : P // principalMatrix x P Q j = s} → {c : Fin n // c ∈ B} → ℤ :=
      fun Q c ↦ principalMatrix x P Q.1 c.1
    have hNbound := separative_card_rows_ge_nonzeroCols_add_one
      ((isSignMatrix_def N).mpr fun Q c ↦ hsign.apply Q.1 c.1)
      (isSeparative_blockSubmatrix hsign hsep
        ⟨⟨Q₀, hQ₀P⟩, by rw [principalMatrix_apply]; exact hQ₀s⟩
        (Finset.nonempty_iff_ne_empty.mpr hB) fun Q hQne c hc ↦ by
          rw [principalMatrix_apply] at hQne ⊢; exact hzero Q.1 Q.2 hQne c hc)
    have hNcols : (nonzeroCols N).card = B.card := by
      rw [show nonzeroCols N = Finset.univ from Finset.eq_univ_iff_forall.mpr fun c ↦ by
        obtain ⟨Q, hQP, hne0⟩ :=
          (mem_boundaryVecs_iff_of_isAbout hpart.isCover hab c.1).mp (hBsub c.2)
        have hQs : principalMatrix x P ⟨Q, hQP⟩ j = s := by
          by_contra hnot; rw [principalMatrix_apply] at hnot; exact hne0 (hzero Q hQP hnot c.1 c.2)
        exact mem_nonzeroCols_iff.mpr ⟨⟨⟨Q, hQP⟩, hQs⟩, by simpa [N] using hne0⟩,
        Finset.card_univ, Fintype.card_coe]
    have hcard : Fintype.card {Q : P // principalMatrix x P Q j = s} =
        (P.filter fun Q ↦ boundaryIncidence Q x j = s).card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        { toFun := fun Q ↦ ⟨Q.1.1, Finset.mem_filter.mpr
            ⟨Q.1.2, by simpa [principalMatrix_apply] using Q.2⟩⟩
          invFun := fun Q ↦ ⟨⟨Q.1, (Finset.mem_filter.mp Q.2).1⟩, by
            rw [principalMatrix_apply]; exact (Finset.mem_filter.mp Q.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    omega

private lemma minimal_proj_analysis_nonzero {k : ℕ} {R : Box (Fin (k + 1))}
    {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    (hmin : IsMinimalAbout R x P) {j : Fin (k + 1)}
    (hj : j ∈ boundaryVecs (P : Set (Box (Fin (k + 1)))) x) :
    IsMinimalAbout (R.face j) (x ∘ j.succAbove) (projBoxesPos P x j) ∧
    IsMinimalAbout (R.face j) (x ∘ j.succAbove) (projBoxesNeg P x j) ∧
    (by classical exact (P.filter fun Q ↦ boundaryIncidence Q x j = 0).card) =
      (by classical exact
        (boundaryVecs (projBoxesPos P x j : Set (Box (Fin k))) (x ∘ j.succAbove) ∩
         boundaryVecs (projBoxesNeg P x j : Set (Box (Fin k))) (x ∘ j.succAbove)).card) := by
  classical
  have hpart := hmin.isPartition; have hab := hmin.isAbout
  obtain ⟨hpartPos, _⟩ := isLocallyRegulatedPartition_projBoxesPos hpart hab j
  have habPos := (isLocallyRegulatedCover_and_isAbout_projBoxesPos hpart.isCover hab j).2
  obtain ⟨hpartNeg, _⟩ := isLocallyRegulatedPartition_projBoxesNeg hpart hab j
  have habNeg := (isLocallyRegulatedCover_and_isAbout_projBoxesNeg hpart.isCover hab j).2
  set Cpos := P.filter fun Q ↦ boundaryIncidence Q x j = 1
  set Cneg := P.filter fun Q ↦ boundaryIncidence Q x j = -1
  set Czero := P.filter fun Q ↦ boundaryIncidence Q x j = 0
  have hCne := exists_pos_neg_of_mem_boundaryVecs hpart hab hj
  have hboxesPos_card : (boxesPos P x j).card = Cpos.card + Czero.card := by
    rw [show boxesPos P x j = Cpos ∪ Czero by
        ext Q; simp only [mem_boxesPos_iff, Finset.mem_union, Cpos, Czero, Finset.mem_filter]
        rcases boundaryIncidence_mem_sign Q x j with h | h | h <;> simp [h],
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun Q h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
  have hboxesNeg_card : (boxesNeg P x j).card = Cneg.card + Czero.card := by
    rw [show boxesNeg P x j = Cneg ∪ Czero by
        ext Q; simp only [mem_boxesNeg_iff, Finset.mem_union, Cneg, Czero, Finset.mem_filter]
        rcases boundaryIncidence_mem_sign Q x j with h | h | h <;> simp [h],
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun Q h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
  have hP_card_split : Cpos.card + Czero.card + Cneg.card = P.card := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun Q h1 h2 ↦
      (mem_boxesPos_iff.mp h1).2 (Finset.mem_filter.mp h2).2 : Disjoint (boxesPos P x j) Cneg)
    rw [show boxesPos P x j ∪ Cneg = P by
        ext Q; simp only [Finset.mem_union, mem_boxesPos_iff, Cneg, Finset.mem_filter]
        by_cases h1 : boundaryIncidence Q x j = -1 <;> simp [h1], hboxesPos_card] at h1
    exact h1.symm
  set Bpos := boundaryVecs (projBoxesPos P x j : Set (Box (Fin k))) (x ∘ j.succAbove)
  set Bneg := boundaryVecs (projBoxesNeg P x j : Set (Box (Fin k))) (x ∘ j.succAbove)
  set Ball := boundaryVecs (P : Set (Box (Fin (k + 1)))) x
  set Aall := (Ball.erase j).preimage j.succAbove j.succAbove_right_injective.injOn
  have hAall_card : Aall.card + 1 = Ball.card := by
    have h1 := Finset.card_image_of_injective Aall j.succAbove_right_injective
    rw [show Aall.image j.succAbove = Ball.erase j by
        ext c; simp only [Aall, Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
        exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun ⟨hne, hc⟩ ↦
          let ⟨a, ha⟩ := Fin.exists_succAbove_eq hne; ⟨a, ⟨ha ▸ hne, ha ▸ hc⟩, ha⟩⟩,
      Finset.card_erase_of_mem hj] at h1
    have : 1 ≤ Ball.card := Finset.card_pos.mpr ⟨j, hj⟩; omega
  have hBpos_sub : Bpos ⊆ Aall := fun c hc ↦
    let ⟨Q, hQ, hne⟩ := (mem_boundaryVecs_projBoxesPos_iff hpart hab j c).mp hc
    Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨j.succAbove_ne c,
      (mem_boundaryVecs_iff_of_isAbout hpart.isCover hab _).mpr
        ⟨Q, (mem_boxesPos_iff.mp hQ).1, hne⟩⟩)
  have hBneg_sub : Bneg ⊆ Aall := fun c hc ↦
    let ⟨Q, hQ, hne⟩ := (mem_boundaryVecs_projBoxesNeg_iff hpart hab j c).mp hc
    Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨j.succAbove_ne c,
      (mem_boundaryVecs_iff_of_isAbout hpart.isCover hab _).mpr
        ⟨Q, (mem_boxesNeg_iff.mp hQ).1, hne⟩⟩)
  have hBunion : Bpos ∪ Bneg = Aall :=
    Finset.Subset.antisymm (Finset.union_subset hBpos_sub hBneg_sub) fun c hc ↦ by
      obtain ⟨Q, hQP, hne⟩ := (mem_boundaryVecs_iff_of_isAbout hpart.isCover hab _).mp
        (Finset.mem_of_mem_erase (Finset.mem_preimage.mp hc))
      by_cases hneg : boundaryIncidence Q x j = -1
      · exact Finset.mem_union_right _ ((mem_boundaryVecs_projBoxesNeg_iff hpart hab j c).mpr
          ⟨Q, mem_boxesNeg_iff.mpr ⟨hQP, by omega⟩, hne⟩)
      · exact Finset.mem_union_left _ ((mem_boundaryVecs_projBoxesPos_iff hpart hab j c).mpr
          ⟨Q, mem_boxesPos_iff.mpr ⟨hQP, hneg⟩, hne⟩)
  set A1 := Aall \ Bpos; set A2 := Aall \ Bneg; set A3 := Bpos ∩ Bneg
  have hBpos_card : Bpos.card = A2.card + A3.card := by
    rw [show A2 = Bpos \ Bneg by
      ext c; simp only [A2, ← hBunion, Finset.mem_sdiff, Finset.mem_union]; tauto,
      Finset.card_sdiff_add_card_inter]
  have hBneg_card : Bneg.card = A1.card + A3.card := by
    rw [show A1 = Bneg \ Bpos by
      ext c; simp only [A1, ← hBunion, Finset.mem_sdiff, Finset.mem_union]; tauto,
      show A3 = Bneg ∩ Bpos from Finset.inter_comm _ _, Finset.card_sdiff_add_card_inter]
  have hA_sum : A1.card + A2.card + A3.card = Aall.card := by
    have h1 : A1.card + Bpos.card = Aall.card := Finset.card_sdiff_add_card_eq_card hBpos_sub
    omega
  have hlbPos : Bpos.card + 1 ≤ Cpos.card + Czero.card := by
    have h := boundaryRank_add_one_le_partitionNum_of_isAbout hpartPos habPos
    rwa [boundaryRank_def, partitionNum_eq_card_of_isAbout hpartPos.isCover habPos,
      card_projBoxesPos_eq hpart hab j, hboxesPos_card] at h
  have hlbNeg : Bneg.card + 1 ≤ Cneg.card + Czero.card := by
    have h := boundaryRank_add_one_le_partitionNum_of_isAbout hpartNeg habNeg
    rwa [boundaryRank_def, partitionNum_eq_card_of_isAbout hpartNeg.isCover habNeg,
      card_projBoxesNeg_eq hpart hab j, hboxesNeg_card] at h
  have hsubA : ∀ A : Finset (Fin k), A ⊆ Aall → A.image j.succAbove ⊆ Ball := fun A hA c hc ↦
    let ⟨_, ha, h⟩ := Finset.mem_image.mp hc
    h ▸ Finset.mem_of_mem_erase (Finset.mem_preimage.mp (hA ha))
  have hlbA1 : A1.card + 1 ≤ Cneg.card := by
    have h := card_filter_sign_ge hpart hab j (-1) (A1.image j.succAbove) hCne.2
      (hsubA A1 Finset.sdiff_subset) fun Q hQP hne c hc ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc; by_contra hne0
        exact (Finset.mem_sdiff.mp ha).2 ((mem_boundaryVecs_projBoxesPos_iff hpart hab j a).mpr
          ⟨Q, mem_boxesPos_iff.mpr ⟨hQP, hne⟩, hne0⟩)
    rwa [Finset.card_image_of_injective A1 j.succAbove_right_injective] at h
  have hlbA2 : A2.card + 1 ≤ Cpos.card := by
    have h := card_filter_sign_ge hpart hab j 1 (A2.image j.succAbove) hCne.1
      (hsubA A2 Finset.sdiff_subset) fun Q hQP hne c hc ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc; by_contra hne0
        exact (Finset.mem_sdiff.mp ha).2 ((mem_boundaryVecs_projBoxesNeg_iff hpart hab j a).mpr
          ⟨Q, mem_boxesNeg_iff.mpr ⟨hQP, hne⟩, hne0⟩)
    rwa [Finset.card_image_of_injective A2 j.succAbove_right_injective] at h
  have hPmin : P.card = Ball.card + 1 := by
    have := hmin.card_eq_boundaryRank_add_one; rwa [boundaryRank_def] at this
  refine ⟨(isMinimalAbout_def _ _ _).mpr ⟨hpartPos, habPos, ?_⟩,
    (isMinimalAbout_def _ _ _).mpr ⟨hpartNeg, habNeg, ?_⟩, by omega⟩
  · rw [partitionNum_eq_card_of_isAbout hpartPos.isCover habPos,
      card_projBoxesPos_eq hpart hab j, hboxesPos_card, boundaryRank_def]
    change Cpos.card + Czero.card = Bpos.card + 1; omega
  · rw [partitionNum_eq_card_of_isAbout hpartNeg.isCover habNeg,
      card_projBoxesNeg_eq hpart hab j, hboxesNeg_card, boundaryRank_def]
    change Cneg.card + Czero.card = Bneg.card + 1; omega

private lemma minimal_proj_zero_col {k : ℕ} {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ}
    {P : Finset (Box (Fin (k + 1)))} (hmin : IsMinimalAbout R x P) {j : Fin (k + 1)}
    (hj : j ∉ boundaryVecs (P : Set (Box (Fin (k + 1)))) x) {S : Finset (Box (Fin k))}
    (hpartS : IsLocallyRegulatedPartition (R.face j) S)
    (habS : IsAbout (R.face j) (x ∘ j.succAbove) S) (hcardS : S.card = P.card)
    (hBiff : ∀ c : Fin k, c ∈ boundaryVecs (S : Set (Box (Fin k))) (x ∘ j.succAbove) ↔
      ∃ Q ∈ P, boundaryIncidence Q x (j.succAbove c) ≠ 0) :
    IsMinimalAbout (R.face j) (x ∘ j.succAbove) S := by
  classical
  have hBimg : (boundaryVecs (S : Set (Box (Fin k))) (x ∘ j.succAbove)).image j.succAbove =
      boundaryVecs (P : Set (Box (Fin (k + 1)))) x := by
    ext c; simp only [Finset.mem_image, hBiff,
      mem_boundaryVecs_iff_of_isAbout hmin.isPartition.isCover hmin.isAbout]
    refine ⟨fun ⟨_, h, hEq⟩ ↦ hEq ▸ h, fun h ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (show c ≠ j from fun hEq ↦ hj (hEq ▸
      (mem_boundaryVecs_iff_of_isAbout hmin.isPartition.isCover hmin.isAbout _).mpr h))
    exact ⟨a, h, rfl⟩
  refine (isMinimalAbout_def _ _ _).mpr ⟨hpartS, habS, ?_⟩
  rw [partitionNum_eq_card_of_isAbout hpartS.isCover habS, hcardS, boundaryRank_def,
    ← Finset.card_image_of_injective _ j.succAbove_right_injective, hBimg, ← boundaryRank_def]
  exact hmin.card_eq_boundaryRank_add_one

/-- Theorem (`thm:minimal`): if `P` is a minimal locally regulated partition of `R` about `x`,
then `projBoxesPos P x j` is a minimal locally regulated partition of `R.face j` about
`x ∘ j.succAbove`. -/
theorem isMinimalAbout_projBoxesPos {k : ℕ} {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ}
    {P : Finset (Box (Fin (k + 1)))} (hmin : IsMinimalAbout R x P) (j : Fin (k + 1)) :
    IsMinimalAbout (R.face j) (x ∘ j.succAbove) (projBoxesPos P x j) := by
  classical
  by_cases hj : j ∈ boundaryVecs (P : Set (Box (Fin (k + 1)))) x
  · exact (minimal_proj_analysis_nonzero hmin hj).1
  · have hpart := hmin.isPartition; have hab := hmin.isAbout
    have hEq : boxesPos P x j = P := by
      ext Q; simp only [mem_boxesPos_iff, and_iff_left_iff_imp]
      intro hQP _; exact hj ((mem_boundaryVecs_iff_of_isAbout hpart.isCover hab j).mpr
        ⟨Q, hQP, by omega⟩)
    exact minimal_proj_zero_col hmin hj (isLocallyRegulatedPartition_projBoxesPos hpart hab j).1
      (isLocallyRegulatedCover_and_isAbout_projBoxesPos hpart.isCover hab j).2
      (by rw [card_projBoxesPos_eq hpart hab j, hEq])
      fun c ↦ by rw [mem_boundaryVecs_projBoxesPos_iff hpart hab j c, hEq]

/-- Theorem (`thm:minimal`): if `P` is a minimal locally regulated partition of `R` about `x`,
then `projBoxesNeg P x j` is a minimal locally regulated partition of `R.face j` about
`x ∘ j.succAbove`. -/
theorem isMinimalAbout_projBoxesNeg {k : ℕ} {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ}
    {P : Finset (Box (Fin (k + 1)))} (hmin : IsMinimalAbout R x P) (j : Fin (k + 1)) :
    IsMinimalAbout (R.face j) (x ∘ j.succAbove) (projBoxesNeg P x j) := by
  classical
  by_cases hj : j ∈ boundaryVecs (P : Set (Box (Fin (k + 1)))) x
  · exact (minimal_proj_analysis_nonzero hmin hj).2.1
  · have hpart := hmin.isPartition; have hab := hmin.isAbout
    have hEq : boxesNeg P x j = P := by
      ext Q; simp only [mem_boxesNeg_iff, and_iff_left_iff_imp]
      intro hQP _; exact hj ((mem_boundaryVecs_iff_of_isAbout hpart.isCover hab j).mpr
        ⟨Q, hQP, by omega⟩)
    exact minimal_proj_zero_col hmin hj (isLocallyRegulatedPartition_projBoxesNeg hpart hab j).1
      (isLocallyRegulatedCover_and_isAbout_projBoxesNeg hpart.isCover hab j).2
      (by rw [card_projBoxesNeg_eq hpart hab j, hEq])
      fun c ↦ by rw [mem_boundaryVecs_projBoxesNeg_iff hpart hab j c, hEq]

/-- Two locally regulated partitions `P, Q` of `R` about `x` are *orthogonal* if their sets of
boundary vectors at `x` are disjoint. -/
def IsOrthogonalAbout (R : Box (Fin n)) (x : Fin n → ℝ) (P Q : Finset (Box (Fin n))) : Prop :=
  IsLocallyRegulatedPartition R P ∧ IsAbout R x P ∧
  IsLocallyRegulatedPartition R Q ∧ IsAbout R x Q ∧
    Disjoint (boundaryVecs (P : Set (Box (Fin n))) x) (boundaryVecs (Q : Set (Box (Fin n))) x)

lemma isOrthogonalAbout_def (R : Box (Fin n)) (x : Fin n → ℝ) (P Q : Finset (Box (Fin n))) :
    IsOrthogonalAbout R x P Q =
      (IsLocallyRegulatedPartition R P ∧ IsAbout R x P ∧ IsLocallyRegulatedPartition R Q ∧
        IsAbout R x Q ∧ Disjoint (boundaryVecs (P : Set (Box (Fin n))) x)
          (boundaryVecs (Q : Set (Box (Fin n))) x)) := by rfl

lemma IsOrthogonalAbout.disjoint_boundaryVecs {R : Box (Fin n)} {x : Fin n → ℝ}
    {P Q : Finset (Box (Fin n))} (h : IsOrthogonalAbout R x P Q) :
    Disjoint (boundaryVecs (P : Set (Box (Fin n))) x) (boundaryVecs (Q : Set (Box (Fin n))) x) :=
  (isOrthogonalAbout_def R x P Q ▸ h).2.2.2.2

/-- Corollary of projection minimality: if `P` is minimal about `x` and no box of `P` has zero
boundary incidence in coordinate `j`, then `projBoxesPos P x j` and `projBoxesNeg P x j` are
orthogonal about `x ∘ j.succAbove`. -/
theorem isOrthogonalAbout_projBoxesPos_projBoxesNeg {k : ℕ} {R : Box (Fin (k + 1))}
    {x : Fin (k + 1) → ℝ} {P : Finset (Box (Fin (k + 1)))}
    (hmin : IsMinimalAbout R x P) {j : Fin (k + 1)}
    (hnozero : ∀ Q ∈ P, boundaryIncidence Q x j ≠ 0) :
    IsOrthogonalAbout (R.face j) (x ∘ j.succAbove) (projBoxesPos P x j) (projBoxesNeg P x j) := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := hmin.isPartition.isCover.nonempty
  obtain ⟨hpos, hneg, hcard⟩ := minimal_proj_analysis_nonzero hmin
    ((mem_boundaryVecs_iff_of_isAbout hmin.isPartition.isCover hmin.isAbout j).mpr
      ⟨Q₀, hQ₀, hnozero Q₀ hQ₀⟩)
  rw [Finset.filter_eq_empty_iff.mpr hnozero, Finset.card_empty] at hcard
  exact (isOrthogonalAbout_def _ _ _ _).mpr ⟨hpos.isPartition, hpos.isAbout, hneg.isPartition,
    hneg.isAbout, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hcard.symm)⟩

end ProjectionMinimality

/-! ### 2. $e_j$-Pairs, Merging, Splitting, and a 3D Counterexample -/

section EjPairs

variable {n : ℕ}

/-- Two boxes `P, Q` form an $e_j$-pair at `x` if their boundary incidences at `x` agree on all
coordinates `j' ≠ j` and have opposite nonzero values at `j`. -/
def IsEjPair (x : Fin n → ℝ) (j : Fin n) (P Q : Box (Fin n)) : Prop :=
  (∀ j' : Fin n, j' ≠ j → boundaryIncidence P x j' = boundaryIncidence Q x j') ∧
    boundaryIncidence P x j * boundaryIncidence Q x j = -1

lemma isEjPair_def (x : Fin n → ℝ) (j : Fin n) (P Q : Box (Fin n)) :
    IsEjPair x j P Q =
      ((∀ j' : Fin n, j' ≠ j → boundaryIncidence P x j' = boundaryIncidence Q x j') ∧
        boundaryIncidence P x j * boundaryIncidence Q x j = -1) := by rfl

lemma IsEjPair.symm {x : Fin n → ℝ} {j : Fin n} {P Q : Box (Fin n)} (h : IsEjPair x j P Q) :
    IsEjPair x j Q P := by
  rw [isEjPair_def] at h ⊢; exact ⟨fun j' hj' ↦ (h.1 j' hj').symm, by rw [mul_comm]; exact h.2⟩

lemma IsEjPair.ne {x : Fin n → ℝ} {j : Fin n} {P Q : Box (Fin n)} (h : IsEjPair x j P Q) :
    P ≠ Q := by
  rintro rfl; have hmul := (isEjPair_def x j P P ▸ h).2
  rcases boundaryIncidence_mem_sign P x j with hs | hs | hs <;> rw [hs] at hmul <;> norm_num at hmul

lemma IsEjPair.sign_cases {x : Fin n → ℝ} {j : Fin n} {P Q : Box (Fin n)} (h : IsEjPair x j P Q) :
    (boundaryIncidence P x j = 1 ∧ boundaryIncidence Q x j = -1) ∨
    (boundaryIncidence P x j = -1 ∧ boundaryIncidence Q x j = 1) := by
  have hmul := (isEjPair_def x j P Q ▸ h).2
  rcases boundaryIncidence_mem_sign P x j with h1 | h1 | h1 <;>
    rcases boundaryIncidence_mem_sign Q x j with h2 | h2 | h2 <;>
    rw [h1, h2] at hmul
  all_goals first | (norm_num at hmul; done) | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩

/-- The bounding box combining `P` and `Q`; when `P, Q` form an $e_j$-pair in a locally regulated
cover about `x`, its closed box equals `Box.Icc P ∪ Box.Icc Q`. -/
def mergeEjPairBox (P Q : Box (Fin n)) : Box (Fin n) where
  lower := fun i ↦ min (P.lower i) (Q.lower i)
  upper := fun i ↦ max (P.upper i) (Q.upper i)
  lower_lt_upper := fun i ↦
    (min_le_left _ _).trans_lt ((P.lower_lt_upper i).trans_le (le_max_left _ _))

lemma mergeEjPairBox_def (P Q : Box (Fin n)) :
    mergeEjPairBox P Q = ⟨fun i ↦ min (P.lower i) (Q.lower i), fun i ↦ max (P.upper i) (Q.upper i),
      fun i ↦ (min_le_left _ _).trans_lt ((P.lower_lt_upper i).trans_le (le_max_left _ _))⟩ := by
  rfl

@[simp] lemma mergeEjPairBox_lower (P Q : Box (Fin n)) (i : Fin n) :
    (mergeEjPairBox P Q).lower i = min (P.lower i) (Q.lower i) := by rfl

@[simp] lemma mergeEjPairBox_upper (P Q : Box (Fin n)) (i : Fin n) :
    (mergeEjPairBox P Q).upper i = max (P.upper i) (Q.upper i) := by rfl

private lemma mergeEjPairBox_comm (P Q : Box (Fin n)) : mergeEjPairBox P Q = mergeEjPairBox Q P :=
  box_ext (fun _ ↦ min_comm _ _) (fun _ ↦ max_comm _ _)

/-- The positive half of `Q` relative to `R` along coordinate `j` at `x ∈ Box.Ioo R`. -/
def halfBoxPos (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R) (Q : Box (Fin n))
    (j : Fin n) : Box (Fin n) where
  lower := fun c ↦ if c = j then x j else Q.lower c
  upper := fun c ↦ if c = j then R.upper j else Q.upper c
  lower_lt_upper := fun c ↦ by
    split_ifs
    · exact (mem_boxIoo_iff.mp hx j).2
    · exact Q.lower_lt_upper c

lemma halfBoxPos_def (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R) (Q : Box (Fin n))
    (j : Fin n) :
    halfBoxPos R x hx Q j = ⟨fun c ↦ if c = j then x j else Q.lower c,
      fun c ↦ if c = j then R.upper j else Q.upper c,
      fun c ↦ by
        split_ifs
        · exact (mem_boxIoo_iff.mp hx j).2
        · exact Q.lower_lt_upper c⟩ := by rfl

@[simp] lemma halfBoxPos_lower (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (Q : Box (Fin n)) (j c : Fin n) :
    (halfBoxPos R x hx Q j).lower c = if c = j then x j else Q.lower c := by rfl

@[simp] lemma halfBoxPos_upper (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (Q : Box (Fin n)) (j c : Fin n) :
    (halfBoxPos R x hx Q j).upper c = if c = j then R.upper j else Q.upper c := by rfl

/-- The negative half of `Q` relative to `R` along coordinate `j` at `x ∈ Box.Ioo R`. -/
def halfBoxNeg (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R) (Q : Box (Fin n))
    (j : Fin n) : Box (Fin n) where
  lower := fun c ↦ if c = j then R.lower j else Q.lower c
  upper := fun c ↦ if c = j then x j else Q.upper c
  lower_lt_upper := fun c ↦ by
    split_ifs
    · exact (mem_boxIoo_iff.mp hx j).1
    · exact Q.lower_lt_upper c

lemma halfBoxNeg_def (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R) (Q : Box (Fin n))
    (j : Fin n) :
    halfBoxNeg R x hx Q j = ⟨fun c ↦ if c = j then R.lower j else Q.lower c,
      fun c ↦ if c = j then x j else Q.upper c,
      fun c ↦ by
        split_ifs
        · exact (mem_boxIoo_iff.mp hx j).1
        · exact Q.lower_lt_upper c⟩ := by rfl

@[simp] lemma halfBoxNeg_lower (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (Q : Box (Fin n)) (j c : Fin n) :
    (halfBoxNeg R x hx Q j).lower c = if c = j then R.lower j else Q.lower c := by rfl

@[simp] lemma halfBoxNeg_upper (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (Q : Box (Fin n)) (j c : Fin n) :
    (halfBoxNeg R x hx Q j).upper c = if c = j then x j else Q.upper c := by rfl

/-- Boundary incidence of `halfBoxPos R x hx Q j` at `x`. -/
lemma boundaryIncidence_halfBoxPos {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (Q : Box (Fin n)) (j c : Fin n) :
    boundaryIncidence (halfBoxPos R x hx Q j) x c =
      if c = j then 1 else boundaryIncidence Q x c := by
  classical
  by_cases hcj : c = j
  · subst hcj; simp [boundaryIncidence_eq_one_iff]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcj), boundaryIncidence_def, boundaryIncidence_def]
    simp [hcj]

/-- Boundary incidence of `halfBoxNeg R x hx Q j` at `x`. -/
lemma boundaryIncidence_halfBoxNeg {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (Q : Box (Fin n)) (j c : Fin n) :
    boundaryIncidence (halfBoxNeg R x hx Q j) x c =
      if c = j then -1 else boundaryIncidence Q x c := by
  classical
  by_cases hcj : c = j
  · subst hcj; simp [boundaryIncidence_eq_neg_one_iff]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcj), boundaryIncidence_def, boundaryIncidence_def]
    simp [hcj]

private lemma boxIcc_halfBox_union {R : Box (Fin n)} {x : Fin n → ℝ} (hx : x ∈ Box.Ioo R)
    {M : Box (Fin n)} {j : Fin n} (hlo : M.lower j = R.lower j) (hup : M.upper j = R.upper j) :
    Box.Icc (halfBoxPos R x hx M j) ∪ Box.Icc (halfBoxNeg R x hx M j) = Box.Icc M := by
  have hxj := mem_boxIoo_iff.mp hx j
  ext y; simp only [Set.mem_union, mem_boxIcc_iff, halfBoxPos_lower, halfBoxPos_upper,
    halfBoxNeg_lower, halfBoxNeg_upper]
  refine ⟨fun h i ↦ ?_, fun hy ↦ ?_⟩
  · rcases h with hy | hy <;>
    · have hi := hy i; split_ifs at hi with hij
      · subst hij; rw [hlo, hup]; constructor <;> linarith
      · exact hi
  · have hyj := hy j; rw [hlo, hup] at hyj
    by_cases hle : x j ≤ y j
    · left; intro i; split_ifs with hij
      · subst hij; exact ⟨hle, hyj.2⟩
      · exact hy i
    · right; intro i; split_ifs with hij
      · subst hij; exact ⟨hyj.1, le_of_not_ge hle⟩
      · exact hy i

private lemma mem_boxIoo_halfBox_ne {R : Box (Fin n)} {x : Fin n → ℝ} (hx : x ∈ Box.Ioo R)
    {M : Box (Fin n)} {j : Fin n} (hlo : M.lower j = R.lower j) (hup : M.upper j = R.upper j)
    {y : Fin n → ℝ} (hyM : y ∈ Box.Ioo M) (hyne : y j ≠ x j) :
    y ∈ Box.Ioo (halfBoxPos R x hx M j) ∨ y ∈ Box.Ioo (halfBoxNeg R x hx M j) := by
  have hyj := mem_boxIoo_iff.mp hyM j; rw [hlo, hup] at hyj
  rcases lt_or_gt_of_ne hyne with hlt | hgt
  · right; refine mem_boxIoo_iff.mpr fun i ↦ ?_
    simp only [halfBoxNeg_lower, halfBoxNeg_upper]; split_ifs with hij
    · subst hij; exact ⟨hyj.1, hlt⟩
    · exact mem_boxIoo_iff.mp hyM i
  · left; refine mem_boxIoo_iff.mpr fun i ↦ ?_
    simp only [halfBoxPos_lower, halfBoxPos_upper]; split_ifs with hij
    · subst hij; exact ⟨hgt, hyj.2⟩
    · exact mem_boxIoo_iff.mp hyM i

private lemma mergeEjPairBox_coords {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R Ps) (hab : IsAbout R x Ps)
    {P Q : Box (Fin n)} (hP : P ∈ Ps) (hQ : Q ∈ Ps) {j : Fin n} (hpair : IsEjPair x j P Q) :
    ((mergeEjPairBox P Q).lower j = R.lower j ∧ (mergeEjPairBox P Q).upper j = R.upper j) ∧
    ∀ j' : Fin n, j' ≠ j →
      (mergeEjPairBox P Q).lower j' = P.lower j' ∧ (mergeEjPairBox P Q).upper j' = P.upper j' ∧
      P.lower j' = Q.lower j' ∧ P.upper j' = Q.upper j' := by
  have hxj := mem_boxIoo_iff.mp ((isAbout_iff_coords hcov).mp hab).1 j
  have hPj := coords_of_boundaryIncidence hcov hab hP j
  have hQj := coords_of_boundaryIncidence hcov hab hQ j
  refine ⟨?_, fun j' hj' ↦ ?_⟩
  · rcases hpair.sign_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hPl, hPu⟩ := hPj.1 h1; obtain ⟨hQl, hQu⟩ := hQj.2.1 h2
      simp only [mergeEjPairBox_lower, mergeEjPairBox_upper, hPl, hPu, hQl, hQu]
      exact ⟨min_eq_right hxj.1.le, max_eq_left hxj.2.le⟩
    · obtain ⟨hPl, hPu⟩ := hPj.2.1 h1; obtain ⟨hQl, hQu⟩ := hQj.1 h2
      simp only [mergeEjPairBox_lower, mergeEjPairBox_upper, hPl, hPu, hQl, hQu]
      exact ⟨min_eq_left hxj.1.le, max_eq_right hxj.2.le⟩
  · have hEq := (isEjPair_def x j P Q ▸ hpair).1 j' hj'
    have h1 := coords_of_boundaryIncidence hcov hab hP j'
    have h2 := coords_of_boundaryIncidence hcov hab hQ j'
    have hlu : P.lower j' = Q.lower j' ∧ P.upper j' = Q.upper j' := by
      rcases boundaryIncidence_mem_sign P x j' with h | h | h
      · exact ⟨(h1.2.2 h).1.trans (h2.2.2 (hEq.symm.trans h)).1.symm,
          (h1.2.2 h).2.trans (h2.2.2 (hEq.symm.trans h)).2.symm⟩
      · exact ⟨(h1.1 h).1.trans (h2.1 (hEq.symm.trans h)).1.symm,
          (h1.1 h).2.trans (h2.1 (hEq.symm.trans h)).2.symm⟩
      · exact ⟨(h1.2.1 h).1.trans (h2.2.1 (hEq.symm.trans h)).1.symm,
          (h1.2.1 h).2.trans (h2.2.1 (hEq.symm.trans h)).2.symm⟩
    exact ⟨by simp [hlu.1], by simp [hlu.2], hlu.1, hlu.2⟩

/-- Splitting `mergeEjPairBox A B` along `j` recovers the `+1` box `A` and `-1` box `B`. -/
lemma halfBox_mergeEjPairBox {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R Ps) (hab : IsAbout R x Ps)
    {A B : Box (Fin n)} (hA : A ∈ Ps) (hB : B ∈ Ps) {j : Fin n} (hAB : IsEjPair x j A B)
    (h1 : boundaryIncidence A x j = 1) (h2 : boundaryIncidence B x j = -1) :
    let hx := ((isAbout_iff_coords hcov).mp hab).1
    halfBoxPos R x hx (mergeEjPairBox A B) j = A ∧
    halfBoxNeg R x hx (mergeEjPairBox A B) j = B := by
  obtain ⟨-, hrest⟩ := mergeEjPairBox_coords hcov hab hA hB hAB
  obtain ⟨hAlo, hAup⟩ := (coords_of_boundaryIncidence hcov hab hA j).1 h1
  obtain ⟨hBlo, hBup⟩ := (coords_of_boundaryIncidence hcov hab hB j).2.1 h2
  refine ⟨box_ext (fun c ↦ ?_) (fun c ↦ ?_), box_ext (fun c ↦ ?_) (fun c ↦ ?_)⟩ <;>
    simp only [halfBoxPos_lower, halfBoxPos_upper, halfBoxNeg_lower, halfBoxNeg_upper] <;>
    split_ifs with hc
  · exact hc ▸ hAlo.symm
  · exact (hrest c hc).1
  · exact hc ▸ hAup.symm
  · exact (hrest c hc).2.1
  · exact hc ▸ hBlo.symm
  · exact (hrest c hc).1.trans (hrest c hc).2.2.1
  · exact hc ▸ hBup.symm
  · exact (hrest c hc).2.1.trans (hrest c hc).2.2.2

/-- Boundary incidence of `mergeEjPairBox P Q` vanishes at `j` and matches `P` elsewhere. -/
lemma boundaryIncidence_mergeEjPairBox {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R Ps) (hab : IsAbout R x Ps)
    {P Q : Box (Fin n)} (hP : P ∈ Ps) (hQ : Q ∈ Ps) {j : Fin n} (hpair : IsEjPair x j P Q)
    (c : Fin n) :
    boundaryIncidence (mergeEjPairBox P Q) x c =
      if c = j then 0 else boundaryIncidence P x c := by
  have hxR := ((isAbout_iff_coords hcov).mp hab).1
  obtain ⟨⟨hlo, hup⟩, hrest⟩ := mergeEjPairBox_coords hcov hab hP hQ hpair
  by_cases hcj : c = j
  · subst hcj; simp only [↓reduceIte, boundaryIncidence_eq_zero_iff, hlo, hup]
    have hxj := mem_boxIoo_iff.mp hxR c; exact ⟨hxj.1.ne', hxj.2.ne⟩
  · obtain ⟨h1, h2, -, -⟩ := hrest c hcj; classical
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcj), boundaryIncidence_def, boundaryIncidence_def,
      h1, h2]

/-- If `P, Q ∈ Ps` form an $e_j$-pair in a locally regulated cover about `x`, then
`Box.Icc (mergeEjPairBox P Q) = Box.Icc P ∪ Box.Icc Q`. -/
theorem boxIcc_mergeEjPairBox_eq_union {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R Ps) (hab : IsAbout R x Ps)
    {P Q : Box (Fin n)} (hP : P ∈ Ps) (hQ : Q ∈ Ps) {j : Fin n} (hpair : IsEjPair x j P Q) :
    Box.Icc (mergeEjPairBox P Q) = Box.Icc P ∪ Box.Icc Q := by
  obtain ⟨⟨hlo, hup⟩, -⟩ := mergeEjPairBox_coords hcov hab hP hQ hpair
  rcases hpair.sign_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hA, hB⟩ := halfBox_mergeEjPairBox hcov hab hP hQ hpair h1 h2
    rw [← boxIcc_halfBox_union ((isAbout_iff_coords hcov).mp hab).1 hlo hup, hA, hB]
  · obtain ⟨hA, hB⟩ := halfBox_mergeEjPairBox hcov hab hQ hP hpair.symm h2 h1
    rw [mergeEjPairBox_comm, Set.union_comm,
      ← boxIcc_halfBox_union ((isAbout_iff_coords hcov).mp hab).1
        (mergeEjPairBox_comm P Q ▸ hlo) (mergeEjPairBox_comm P Q ▸ hup), hA, hB]

private lemma mem_boxIoo_mergeEjPairBox_ne {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R Ps) (hab : IsAbout R x Ps)
    {P Q : Box (Fin n)} (hP : P ∈ Ps) (hQ : Q ∈ Ps) {j : Fin n} (hpair : IsEjPair x j P Q)
    {y : Fin n → ℝ} (hyM : y ∈ Box.Ioo (mergeEjPairBox P Q)) (hyne : y j ≠ x j) :
    y ∈ Box.Ioo P ∨ y ∈ Box.Ioo Q := by
  obtain ⟨⟨hlo, hup⟩, -⟩ := mergeEjPairBox_coords hcov hab hP hQ hpair
  rcases hpair.sign_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hA, hB⟩ := halfBox_mergeEjPairBox hcov hab hP hQ hpair h1 h2
    have h := mem_boxIoo_halfBox_ne ((isAbout_iff_coords hcov).mp hab).1 hlo hup hyM hyne
    rwa [hA, hB] at h
  · obtain ⟨hA, hB⟩ := halfBox_mergeEjPairBox hcov hab hQ hP hpair.symm h2 h1
    have h := mem_boxIoo_halfBox_ne ((isAbout_iff_coords hcov).mp hab).1
      (mergeEjPairBox_comm P Q ▸ hlo) (mergeEjPairBox_comm P Q ▸ hup)
      (mergeEjPairBox_comm P Q ▸ hyM) hyne
    rw [hA, hB] at h; exact h.symm

/-- Merge Lemma (Section 3): merging an $e_j$-pair `P, Q ∈ Ps` into `mergeEjPairBox P Q` yields a
locally regulated partition of `R` about `x` of cardinality `Ps.card - 1`. -/
theorem isLocallyRegulatedPartition_and_isAbout_mergeEjPair {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hpart : IsLocallyRegulatedPartition R Ps) (hab : IsAbout R x Ps)
    {P Q : Box (Fin n)} (hP : P ∈ Ps) (hQ : Q ∈ Ps) {j : Fin n} (hpair : IsEjPair x j P Q) :
    let M := mergeEjPairBox P Q
    let Ps' : Finset (Box (Fin n)) := by classical exact insert M ((Ps.erase P).erase Q)
    IsLocallyRegulatedPartition R Ps' ∧ IsAbout R x Ps' ∧
      Box.Icc M = Box.Icc P ∪ Box.Icc Q ∧ Ps'.card + 1 = Ps.card := by
  classical
  intro M Ps'
  have hPQne := hpair.ne
  have hIccM := boxIcc_mergeEjPairBox_eq_union hpart.isCover hab hP hQ hpair
  obtain ⟨⟨hMlo, hMup⟩, hMrest⟩ := mergeEjPairBox_coords hpart.isCover hab hP hQ hpair
  have hcov' : IsLocallyRegulatedCover R Ps' := by
    rw [isLocallyRegulatedCover_def, ← hpart.isCover.biUnion_Icc]
    ext y; simp only [Set.mem_iUnion, Ps', Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun ⟨B, hB, hyB⟩ ↦ ?_, fun ⟨B, hB, hyB⟩ ↦ ?_⟩
    · rcases hB with rfl | ⟨-, -, hB⟩
      · exact (hIccM ▸ hyB).elim (fun h ↦ ⟨P, hP, h⟩) fun h ↦ ⟨Q, hQ, h⟩
      · exact ⟨B, hB, hyB⟩
    · by_cases hBP : B = P
      · exact ⟨M, Or.inl rfl, hIccM.symm ▸ Or.inl (hBP ▸ hyB)⟩
      · by_cases hBQ : B = Q
        · exact ⟨M, Or.inl rfl, hIccM.symm ▸ Or.inr (hBQ ▸ hyB)⟩
        · exact ⟨B, Or.inr ⟨hBQ, hBP, hB⟩, hyB⟩
  have hdisjM : ∀ B ∈ Ps, B ≠ P → B ≠ Q → Disjoint (Box.Ioo M) (Box.Ioo B) := by
    intro B hBP hneP hneQ; rw [Set.disjoint_left]; intro z hzM hzB
    have hcontra : ∀ y, y ∈ Box.Ioo M → y ∈ Box.Ioo B → y j ≠ x j → False := fun y hyM hyB hne ↦
      (mem_boxIoo_mergeEjPairBox_ne hpart.isCover hab hP hQ hpair hyM hne).elim
        (fun h ↦ Set.disjoint_left.mp (hpart.pairwiseDisjoint hP hBP hneP.symm) h hyB)
        (fun h ↦ Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ hBP hneQ.symm) h hyB)
    by_cases hzj : z j = x j
    · have hzBj := mem_boxIoo_iff.mp hzB j; have hzMj := mem_boxIoo_iff.mp hzM j
      let t : ℝ := (x j + min (B.upper j) (M.upper j)) / 2
      have hmin : x j < min (B.upper j) (M.upper j) := lt_min (by linarith) (by linarith)
      have ht1 : x j < t := by dsimp [t]; linarith
      have ht2 : t < min (B.upper j) (M.upper j) := by dsimp [t]; linarith
      have hupd : ∀ {C : Box (Fin n)}, z ∈ Box.Ioo C → C.lower j < t → t < C.upper j →
          Function.update z j t ∈ Box.Ioo C := fun hzC h1 h2 ↦ mem_boxIoo_iff.mpr fun i ↦ by
        by_cases hij : i = j
        · subst hij; simpa using ⟨h1, h2⟩
        · simp only [Function.update_of_ne hij]; exact mem_boxIoo_iff.mp hzC i
      exact hcontra (Function.update z j t)
        (hupd hzM (by linarith) (lt_of_lt_of_le ht2 (min_le_right _ _)))
        (hupd hzB (by linarith) (lt_of_lt_of_le ht2 (min_le_left _ _)))
        (by simp only [Function.update_self]; linarith)
    · exact hcontra z hzM hzB hzj
  have hpart' : IsLocallyRegulatedPartition R Ps' :=
    (isLocallyRegulatedPartition_def R Ps').mpr ⟨hcov', fun B₁ hB₁ B₂ hB₂ hne ↦ by
      rw [Finset.mem_coe] at hB₁ hB₂
      simp only [Ps', Finset.mem_insert, Finset.mem_erase] at hB₁ hB₂
      rcases hB₁ with rfl | ⟨h1Q, h1P, h1m⟩ <;> rcases hB₂ with rfl | ⟨h2Q, h2P, h2m⟩
      · exact absurd rfl hne
      · exact hdisjM B₂ h2m h2P h2Q
      · exact (hdisjM B₁ h1m h1P h1Q).symm
      · exact hpart.pairwiseDisjoint h1m h2m hne⟩
  have hab' : IsAbout R x Ps' := by
    obtain ⟨hxR, hcoords⟩ := (isAbout_iff_coords hpart.isCover).mp hab
    refine (isAbout_iff_coords hcov').mpr ⟨hxR, fun B hB i ↦ ?_⟩
    simp only [Ps', Finset.mem_insert, Finset.mem_erase] at hB
    rcases hB with rfl | ⟨-, -, hBmem⟩
    · by_cases hij : i = j
      · exact ⟨Or.inr (hij ▸ hMlo), Or.inr (hij ▸ hMup)⟩
      · obtain ⟨hml, hmu, -, -⟩ := hMrest i hij; rw [hml, hmu]; exact hcoords P hP i
    · exact hcoords B hBmem i
  have hMnot : M ∉ (Ps.erase P).erase Q := fun hMmem ↦ by
    obtain ⟨hMQ, hMP, hMPs⟩ := by simpa [Finset.mem_erase] using hMmem
    obtain ⟨y, hy⟩ := exists_mem_boxIoo M; exact Set.disjoint_left.mp (hdisjM M hMPs hMP hMQ) hy hy
  have hcard' : Ps'.card + 1 = Ps.card := by
    have h1 : Ps'.card = ((Ps.erase P).erase Q).card + 1 := Finset.card_insert_of_notMem hMnot
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hPQne.symm, hQ⟩)
    have h3 := Finset.card_erase_of_mem hP
    have h2le : 2 ≤ Ps.card :=
      (Finset.card_pair hPQne).symm.trans_le (Finset.card_le_card fun B hB ↦ by
        rcases Finset.mem_insert.mp hB with rfl | h
        · exact hP
        · exact Finset.mem_singleton.mp h ▸ hQ)
    omega
  exact ⟨hpart', hab', hIccM, hcard'⟩

/-- Merging an $e_j$-pair preserves all boundary vectors other than `j`. -/
lemma boundaryVecs_mergeEjPair {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hpart : IsLocallyRegulatedPartition R Ps) (hab : IsAbout R x Ps)
    {P Q : Box (Fin n)} (hP : P ∈ Ps) (hQ : Q ∈ Ps) {j : Fin n} (hpair : IsEjPair x j P Q) :
    let Ps' : Finset (Box (Fin n)) :=
      by classical exact insert (mergeEjPairBox P Q) ((Ps.erase P).erase Q)
    boundaryVecs (Ps' : Set (Box (Fin n))) x ⊆ boundaryVecs (Ps : Set (Box (Fin n))) x ∧
    ∀ c : Fin n, c ≠ j →
      (c ∈ boundaryVecs (Ps' : Set (Box (Fin n))) x ↔
       c ∈ boundaryVecs (Ps : Set (Box (Fin n))) x) := by
  classical
  intro Ps'
  obtain ⟨hpart', hab', -, -⟩ :=
    isLocallyRegulatedPartition_and_isAbout_mergeEjPair hpart hab hP hQ hpair
  have hsub : ∀ c, c ∈ boundaryVecs (Ps' : Set (Box (Fin n))) x →
      c ∈ boundaryVecs (Ps : Set (Box (Fin n))) x := fun c hc ↦ by
    obtain ⟨B, hB, hne⟩ := (mem_boundaryVecs_iff_of_isAbout hpart'.isCover hab' c).mp hc
    rw [mem_boundaryVecs_iff_of_isAbout hpart.isCover hab c]
    simp only [Finset.mem_insert, Finset.mem_erase] at hB
    rcases hB with rfl | ⟨-, -, hBmem⟩
    · rw [boundaryIncidence_mergeEjPairBox hpart.isCover hab hP hQ hpair c] at hne
      split_ifs at hne
      · exact absurd rfl hne
      · exact ⟨P, hP, hne⟩
    · exact ⟨B, hBmem, hne⟩
  refine ⟨hsub, fun c hcj ↦ ⟨hsub c, fun hc ↦ ?_⟩⟩
  obtain ⟨B, hB, hne⟩ := (mem_boundaryVecs_iff_of_isAbout hpart.isCover hab c).mp hc
  rw [mem_boundaryVecs_iff_of_isAbout hpart'.isCover hab' c]
  have hMbi : boundaryIncidence (mergeEjPairBox P Q) x c = boundaryIncidence P x c := by
    rw [boundaryIncidence_mergeEjPairBox hpart.isCover hab hP hQ hpair c,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcj)]
  by_cases hBP : B = P
  · exact ⟨mergeEjPairBox P Q, Finset.mem_insert_self _ _, hMbi.symm ▸ hBP ▸ hne⟩
  · by_cases hBQ : B = Q
    · have hEq := (isEjPair_def x j P Q ▸ hpair).1 c hcj
      exact ⟨mergeEjPairBox P Q, Finset.mem_insert_self _ _, by rwa [hMbi, hEq, ← hBQ]⟩
    · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hBQ, Finset.mem_erase.mpr ⟨hBP, hB⟩⟩), hne⟩

/-- Splitting a box `Q ∈ Ps` with zero boundary incidence in coordinate `j` along `x j` yields a
locally regulated partition about `x` with one more box. -/
lemma splitBox_partition {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hpart : IsLocallyRegulatedPartition R Ps) (hab : IsAbout R x Ps)
    {Q : Box (Fin n)} (hQ : Q ∈ Ps) {j : Fin n} (h0 : boundaryIncidence Q x j = 0) :
    let hx := ((isAbout_iff_coords hpart.isCover).mp hab).1
    let Qpos := halfBoxPos R x hx Q j
    let Qneg := halfBoxNeg R x hx Q j
    let Ps' : Finset (Box (Fin n)) := by classical exact insert Qpos (insert Qneg (Ps.erase Q))
    IsLocallyRegulatedPartition R Ps' ∧ IsAbout R x Ps' ∧
      Qpos ≠ Qneg ∧ (∀ B ∈ Ps, B ≠ Q → B ≠ Qpos) ∧ Ps'.card = Ps.card + 1 := by
  classical
  intro hx Qpos Qneg Ps'
  have hQc := (coords_of_boundaryIncidence hpart.isCover hab hQ j).2.2 h0
  have hxj := mem_boxIoo_iff.mp hx j
  have hIcc_union : Box.Icc Qpos ∪ Box.Icc Qneg = Box.Icc Q :=
    boxIcc_halfBox_union hx hQc.1 hQc.2
  have hIoo_pos_sub : Box.Ioo Qpos ⊆ Box.Ioo Q := fun y hy ↦ mem_boxIoo_iff.mpr fun i ↦ by
    have hi := mem_boxIoo_iff.mp hy i; simp only [Qpos, halfBoxPos_lower, halfBoxPos_upper] at hi
    split_ifs at hi with hij
    · subst hij; rw [hQc.1, hQc.2]; exact ⟨by linarith, hi.2⟩
    · exact hi
  have hIoo_neg_sub : Box.Ioo Qneg ⊆ Box.Ioo Q := fun y hy ↦ mem_boxIoo_iff.mpr fun i ↦ by
    have hi := mem_boxIoo_iff.mp hy i; simp only [Qneg, halfBoxNeg_lower, halfBoxNeg_upper] at hi
    split_ifs at hi with hij
    · subst hij; rw [hQc.1, hQc.2]; exact ⟨hi.1, by linarith⟩
    · exact hi
  have hdisj_pn : Disjoint (Box.Ioo Qpos) (Box.Ioo Qneg) := Set.disjoint_left.mpr fun y h1 h2 ↦ by
    have := (mem_boxIoo_iff.mp h1 j).1; have := (mem_boxIoo_iff.mp h2 j).2
    simp only [Qpos, Qneg, halfBoxPos_lower, halfBoxNeg_upper, ↓reduceIte] at *; linarith
  have hne_pn : Qpos ≠ Qneg := fun h ↦
    let ⟨y, hy⟩ := exists_mem_boxIoo Qpos; Set.disjoint_left.mp hdisj_pn hy (h ▸ hy)
  have hpos_not : ∀ B ∈ Ps, B ≠ Q → B ≠ Qpos := fun B hBP hneQ hEq ↦ by
    subst hEq; obtain ⟨y, hy⟩ := exists_mem_boxIoo Qpos
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hBP hQ hneQ) hy (hIoo_pos_sub hy)
  have hneg_not : Qneg ∉ Ps.erase Q := fun hmem ↦ by
    obtain ⟨hneQ, hmemP⟩ := Finset.mem_erase.mp hmem; obtain ⟨y, hy⟩ := exists_mem_boxIoo Qneg
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hmemP hQ hneQ) hy (hIoo_neg_sub hy)
  have hcov' : IsLocallyRegulatedCover R Ps' := by
    rw [isLocallyRegulatedCover_def, ← hpart.isCover.biUnion_Icc]
    ext y; simp only [Set.mem_iUnion, Ps', Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun ⟨B, hB, hyB⟩ ↦ ?_, fun ⟨B, hB, hyB⟩ ↦ ?_⟩
    · rcases hB with rfl | rfl | ⟨-, hB⟩
      · exact ⟨Q, hQ, hIcc_union ▸ Or.inl hyB⟩
      · exact ⟨Q, hQ, hIcc_union ▸ Or.inr hyB⟩
      · exact ⟨B, hB, hyB⟩
    · by_cases hBQ : B = Q
      · exact (hIcc_union.symm ▸ hBQ ▸ hyB).elim (fun h ↦ ⟨Qpos, Or.inl rfl, h⟩)
          fun h ↦ ⟨Qneg, Or.inr (Or.inl rfl), h⟩
      · exact ⟨B, Or.inr (Or.inr ⟨hBQ, hB⟩), hyB⟩
  have hpart' : IsLocallyRegulatedPartition R Ps' :=
    (isLocallyRegulatedPartition_def R Ps').mpr ⟨hcov', fun B₁ hB₁ B₂ hB₂ hne ↦ by
      rw [Finset.mem_coe] at hB₁ hB₂
      simp only [Ps', Finset.mem_insert, Finset.mem_erase] at hB₁ hB₂
      rcases hB₁ with rfl | rfl | ⟨h1Q, h1P⟩ <;> rcases hB₂ with rfl | rfl | ⟨h2Q, h2P⟩
      all_goals first
        | exact absurd rfl hne | exact hdisj_pn | exact hdisj_pn.symm
        | exact (hpart.pairwiseDisjoint hQ h2P h2Q.symm).mono_left hIoo_pos_sub
        | exact (hpart.pairwiseDisjoint hQ h2P h2Q.symm).mono_left hIoo_neg_sub
        | exact (hpart.pairwiseDisjoint h1P hQ h1Q).mono_right hIoo_pos_sub
        | exact (hpart.pairwiseDisjoint h1P hQ h1Q).mono_right hIoo_neg_sub
        | exact hpart.pairwiseDisjoint h1P h2P hne⟩
  have hab' : IsAbout R x Ps' := by
    obtain ⟨_, hcoords⟩ := (isAbout_iff_coords hpart.isCover).mp hab
    refine (isAbout_iff_coords hcov').mpr ⟨hx, fun B hB i ↦ ?_⟩
    simp only [Ps', Finset.mem_insert, Finset.mem_erase] at hB
    rcases hB with rfl | rfl | ⟨-, hBmem⟩
    · simp only [Qpos, halfBoxPos_lower, halfBoxPos_upper]
      split_ifs with h
      · exact ⟨Or.inl (h ▸ rfl), Or.inr (h ▸ rfl)⟩
      · exact hcoords Q hQ i
    · simp only [Qneg, halfBoxNeg_lower, halfBoxNeg_upper]
      split_ifs with h
      · exact ⟨Or.inr (h ▸ rfl), Or.inl (h ▸ rfl)⟩
      · exact hcoords Q hQ i
    · exact hcoords B hBmem i
  have hcard' : Ps'.card = Ps.card + 1 := by
    have hpos_not_er : Qpos ∉ Ps.erase Q := fun h ↦
      let ⟨hne, hmem⟩ := Finset.mem_erase.mp h; hpos_not Qpos hmem hne rfl
    have h1 : Ps'.card = (insert Qneg (Ps.erase Q)).card + 1 :=
      Finset.card_insert_of_notMem (by simp [hne_pn, hpos_not_er])
    have h2 := Finset.card_insert_of_notMem hneg_not
    have h3 := Finset.card_erase_of_mem hQ; have : 1 ≤ Ps.card := Finset.card_pos.mpr ⟨Q, hQ⟩
    omega
  exact ⟨hpart', hab', hne_pn, hpos_not, hcard'⟩

/-- The $5 \times 3$ principal matrix of the 3D locally regulated partition without $e_j$-pairs. -/
def noEjPairMatrix : Fin 5 → Fin 3 → ℤ
  | 0, 0 => 1  | 0, 1 => 0  | 0, 2 => 1
  | 1, 0 => -1 | 1, 1 => 1  | 1, 2 => 0
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1
  | 4, 0 => 0  | 4, 1 => -1 | 4, 2 => -1

lemma noEjPairMatrix_def (i : Fin 5) (j : Fin 3) :
    noEjPairMatrix i j = match i, j with
      | 0, 0 => 1  | 0, 1 => 0  | 0, 2 => 1
      | 1, 0 => -1 | 1, 1 => 1  | 1, 2 => 0
      | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 1
      | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1
      | 4, 0 => 0  | 4, 1 => -1 | 4, 2 => -1 := by rfl

/-- The 5-box locally regulated partition of $[-1, 1]^3$ about `0` with principal matrix
`noEjPairMatrix` and no $e_j$-pair for any `j : Fin 3`. -/
noncomputable def noEjPairPartition : Finset (Box (Fin 3)) :=
  separativeCoverOfMatrix noEjPairMatrix

lemma noEjPairPartition_def : noEjPairPartition = separativeCoverOfMatrix noEjPairMatrix := by rfl

/-- Example (Section 3): `noEjPairPartition` is a 5-box locally regulated partition of
`unitBox 3` about `0` with principal matrix `noEjPairMatrix` and no $e_j$-pair for any `j`. -/
theorem noEjPairPartition_isPartition_and_no_ejPair :
    IsLocallyRegulatedPartition (unitBox 3) noEjPairPartition ∧
    IsAbout (unitBox 3) 0 noEjPairPartition ∧
    noEjPairPartition.card = 5 ∧
    (∃ e : Fin 5 ≃ noEjPairPartition, IsPrincipalMatrix 0 noEjPairPartition e noEjPairMatrix) ∧
    ∀ j : Fin 3, ∀ P ∈ noEjPairPartition, ∀ Q ∈ noEjPairPartition, ¬ IsEjPair 0 j P Q := by
  have hsign : IsSignMatrix noEjPairMatrix := (isSignMatrix_def _).mpr (by decide)
  have hsep_pair : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ →
      ∃ c : Fin 3, noEjPairMatrix i₁ c * noEjPairMatrix i₂ c = -1 := by decide
  have hinjM : Function.Injective noEjPairMatrix := fun i₁ i₂ hEq ↦ by
    by_contra hne; obtain ⟨c, hmul⟩ := hsep_pair i₁ i₂ hne; rw [congr_fun hEq c] at hmul
    rcases hsign.apply i₂ c with h | h | h <;> rw [h] at hmul <;> norm_num at hmul
  have hcov : IsLocallyRegulatedCover (unitBox 3) noEjPairPartition := by
    rw [isLocallyRegulatedCover_def]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun Q hQ y hy ↦ ?_) fun y hy ↦ ?_
    · rw [noEjPairPartition_def, mem_separativeCoverOfMatrix_iff] at hQ
      obtain ⟨i, rfl⟩ := hQ; refine mem_boxIcc_iff.mpr fun j ↦ ?_
      have hj := mem_boxIcc_iff.mp hy j; simp only [boxOfRow_lower, boxOfRow_upper] at hj
      simp only [unitBox_lower, unitBox_upper]; split_ifs at hj <;> constructor <;> linarith
    · have hy0 := mem_boxIcc_iff.mp hy 0; have hy1 := mem_boxIcc_iff.mp hy 1
      have hy2 := mem_boxIcc_iff.mp hy 2; simp only [unitBox_lower, unitBox_upper] at hy0 hy1 hy2
      have hit : ∀ i : Fin 5, (∀ j : Fin 3,
          (if noEjPairMatrix i j = 1 then (0 : ℝ) else -1) ≤ y j ∧
          y j ≤ (if noEjPairMatrix i j = -1 then (0 : ℝ) else 1)) →
          y ∈ ⋃ Q ∈ noEjPairPartition, Box.Icc Q := fun i hi ↦
        Set.mem_biUnion (show boxOfRow noEjPairMatrix i ∈ noEjPairPartition by
            rw [noEjPairPartition_def, mem_separativeCoverOfMatrix_iff]; exact ⟨i, rfl⟩)
          (mem_boxIcc_iff.mpr fun j ↦ by simp only [boxOfRow_lower, boxOfRow_upper]; exact hi j)
      by_cases h0 : 0 ≤ y 0 <;> by_cases h1 : 0 ≤ y 1 <;> by_cases h2 : 0 ≤ y 2
      · exact hit 0 fun j ↦ by fin_cases j <;> simp [noEjPairMatrix] <;> constructor <;> linarith
      · exact hit 3 fun j ↦ by fin_cases j <;> simp [noEjPairMatrix] <;> constructor <;> linarith
      · exact hit 0 fun j ↦ by fin_cases j <;> simp [noEjPairMatrix] <;> constructor <;> linarith
      · exact hit 4 fun j ↦ by fin_cases j <;> simp [noEjPairMatrix] <;> constructor <;> linarith
      · exact hit 1 fun j ↦ by fin_cases j <;> simp [noEjPairMatrix] <;> constructor <;> linarith
      · exact hit 1 fun j ↦ by fin_cases j <;> simp [noEjPairMatrix] <;> constructor <;> linarith
      · exact hit 2 fun j ↦ by fin_cases j <;> simp [noEjPairMatrix] <;> constructor <;> linarith
      · exact hit 4 fun j ↦ by fin_cases j <;> simp [noEjPairMatrix] <;> constructor <;> linarith
  have hpart : IsLocallyRegulatedPartition (unitBox 3) noEjPairPartition :=
    (isLocallyRegulatedPartition_def _ _).mpr ⟨hcov, fun P hP Q hQ hne ↦ by
      rw [Finset.mem_coe, noEjPairPartition_def, mem_separativeCoverOfMatrix_iff] at hP hQ
      obtain ⟨i₁, rfl⟩ := hP; obtain ⟨i₂, rfl⟩ := hQ
      obtain ⟨c, hmul⟩ := hsep_pair i₁ i₂ (fun h ↦ hne (congr_arg _ h))
      refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
      have h1 := mem_boxIoo_iff.mp hy₁ c; have h2 := mem_boxIoo_iff.mp hy₂ c
      simp only [boxOfRow_lower, boxOfRow_upper] at h1 h2
      rcases hsign.apply i₁ c with hs1 | hs1 | hs1 <;>
        rcases hsign.apply i₂ c with hs2 | hs2 | hs2 <;> rw [hs1, hs2] at hmul
      all_goals try (norm_num at hmul; done)
      all_goals simp [hs1, hs2] at h1 h2; linarith⟩
  have hab : IsAbout (unitBox 3) 0 noEjPairPartition :=
    (isAbout_iff_coords hcov).mpr ⟨mem_boxIoo_iff.mpr fun _ ↦ by simp, fun Q hQ j ↦ by
      rw [noEjPairPartition_def, mem_separativeCoverOfMatrix_iff] at hQ; obtain ⟨i, rfl⟩ := hQ
      simp only [boxOfRow_lower, boxOfRow_upper, Pi.zero_apply, unitBox_lower, unitBox_upper]
      split_ifs <;> simp⟩
  obtain ⟨e, he⟩ := isPrincipalMatrix_separativeCoverOfMatrix hsign hinjM
  have hcard : noEjPairPartition.card = 5 := by
    have h := Fintype.card_congr e; simpa [noEjPairPartition_def] using h.symm
  have hno : ∀ j : Fin 3, ∀ P ∈ noEjPairPartition, ∀ Q ∈ noEjPairPartition,
      ¬ IsEjPair 0 j P Q := by
    have hdec : ∀ (j : Fin 3) (i₁ i₂ : Fin 5),
        ¬ ((∀ j' : Fin 3, j' ≠ j → noEjPairMatrix i₁ j' = noEjPairMatrix i₂ j') ∧
          noEjPairMatrix i₁ j * noEjPairMatrix i₂ j = -1) := by decide
    intro j P hP Q hQ hpair
    rw [noEjPairPartition_def, mem_separativeCoverOfMatrix_iff] at hP hQ
    obtain ⟨i₁, rfl⟩ := hP; obtain ⟨i₂, rfl⟩ := hQ; rw [isEjPair_def] at hpair
    exact hdec j i₁ i₂ ⟨fun j' hj' ↦ by
        have h := hpair.1 j' hj'
        rwa [boundaryIncidence_boxOfRow hsign i₁ j', boundaryIncidence_boxOfRow hsign i₂ j'] at h,
      by have h := hpair.2
         rwa [boundaryIncidence_boxOfRow hsign i₁ j, boundaryIncidence_boxOfRow hsign i₂ j] at h⟩
  exact ⟨hpart, hab, hcard, ⟨e, he⟩, hno⟩

end EjPairs

end Papers.arxiv_2603_04693
