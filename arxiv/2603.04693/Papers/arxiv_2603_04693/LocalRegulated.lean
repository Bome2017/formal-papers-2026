module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Local Restrictions, Localization, and Coordinate Normalization for Regulated Partitions

This module formalizes the geometric restriction and normalization machinery in Section 2 of Su
Gao and Steve Jackson, *On regulated partitions*
(`arXiv:2603.04693v1`): box intersections, restrictions of regulated covers and partitions to
boxes, localization about an interior point, the orthant partition, and coordinate
normalization to $[-1, 1]^n$.

## Main declarations

- Box intersections, restrictions, and localization about a point:
  `Papers.arxiv_2603_04693.interBox`, `Papers.arxiv_2603_04693.interBox_eq_some_iff`,
  `Papers.arxiv_2603_04693.exists_interBox_of_mem_boxIoo`,
  `Papers.arxiv_2603_04693.boundaryIncidence_eq_of_boxIcc_inter`,
  `Papers.arxiv_2603_04693.restrictSet`, `Papers.arxiv_2603_04693.restrictFinset`,
  `Papers.arxiv_2603_04693.finite_restrictSet_of_hasDiscretenessConst`,
  `Papers.arxiv_2603_04693.isLocallyRegulatedCover_restrictSet`,
  `Papers.arxiv_2603_04693.isLocallyRegulatedPartition_restrictSet`,
  `Papers.arxiv_2603_04693.mem_boxIcc_of_isAbout`,
  `Papers.arxiv_2603_04693.partitionNum_eq_card_of_isAbout`,
  `Papers.arxiv_2603_04693.isAbout_iff_forall_mem_boxIcc`,
  `Papers.arxiv_2603_04693.exists_restrict_isAbout_of_cover`,
  `Papers.arxiv_2603_04693.exists_restrict_isAbout_of_partition`.
- Orthant partition and coordinate normalization equivalence:
  `Papers.arxiv_2603_04693.orthantBox`, `Papers.arxiv_2603_04693.orthantPartition`,
  `Papers.arxiv_2603_04693.orthantPartition_card`,
  `Papers.arxiv_2603_04693.isLocallyRegulatedPartition_orthantPartition`,
  `Papers.arxiv_2603_04693.isAbout_orthantPartition`,
  `Papers.arxiv_2603_04693.coords_of_isAbout_unitBox`,
  `Papers.arxiv_2603_04693.normalizeCoord`, `Papers.arxiv_2603_04693.denormalizeCoord`,
  `Papers.arxiv_2603_04693.normalizeBoxEquiv`, `Papers.arxiv_2603_04693.normalizeCover`,
  `Papers.arxiv_2603_04693.isLocallyRegulatedCover_normalizeCover_iff`,
  `Papers.arxiv_2603_04693.isLocallyRegulatedPartition_normalizeCover_iff`,
  `Papers.arxiv_2603_04693.isAbout_normalizeCover_iff`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 2: `\label{lem:regulatedvslocal}`, remark on covers/partitions
  about $x$, orthant example, and normalization correspondence.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

/-! ### 1. Box Intersections, Restrictions, and Localization About a Point -/

section RestrictionsAndLocalization

variable {n : ℕ}

lemma IsLocallyRegulatedCover.biUnion_Icc {R : Box (Fin n)} {P : Finset (Box (Fin n))}
    (h : IsLocallyRegulatedCover R P) :
    (⋃ Q ∈ P, Box.Icc Q) = Box.Icc R :=
  isLocallyRegulatedCover_def R P ▸ h

lemma IsLocallyRegulatedCover.le_of_mem {R : Box (Fin n)} {P : Finset (Box (Fin n))}
    (h : IsLocallyRegulatedCover R P) {Q : Box (Fin n)} (hQ : Q ∈ P) :
    Q ≤ R := by
  rw [Box.le_iff_Icc, ← h.biUnion_Icc]
  exact Set.subset_biUnion_of_mem hQ

lemma IsLocallyRegulatedCover.nonempty {R : Box (Fin n)} {P : Finset (Box (Fin n))}
    (h : IsLocallyRegulatedCover R P) :
    P.Nonempty := by
  have hmem : R.upper ∈ Box.Icc R := Box.upper_mem_Icc R
  rw [← h.biUnion_Icc] at hmem
  obtain ⟨Q, hQ, -⟩ := Set.mem_iUnion₂.mp hmem
  exact ⟨Q, hQ⟩

lemma IsLocallyRegulatedPartition.isCover {R : Box (Fin n)} {P : Finset (Box (Fin n))}
    (h : IsLocallyRegulatedPartition R P) :
    IsLocallyRegulatedCover R P :=
  (isLocallyRegulatedPartition_def R P ▸ h).1

lemma IsLocallyRegulatedPartition.pairwiseDisjoint {R : Box (Fin n)} {P : Finset (Box (Fin n))}
    (h : IsLocallyRegulatedPartition R P) :
    (P : Set (Box (Fin n))).PairwiseDisjoint (fun Q ↦ Box.Ioo Q) :=
  (isLocallyRegulatedPartition_def R P ▸ h).2

private lemma box_ext {ι : Type*} {P Q : Box ι}
    (hlo : ∀ i, P.lower i = Q.lower i) (hup : ∀ i, P.upper i = Q.upper i) : P = Q := by
  cases P; cases Q
  simp only [Box.mk.injEq]
  exact ⟨funext hlo, funext hup⟩

private lemma boxIcc_inter_eq_Icc (P R : Box (Fin n)) :
    Box.Icc P ∩ Box.Icc R =
      Set.Icc (fun i ↦ max (P.lower i) (R.lower i)) (fun i ↦ min (P.upper i) (R.upper i)) := by
  ext y
  simp only [Set.mem_inter_iff, mem_boxIcc_iff, Set.mem_Icc, Pi.le_def, max_le_iff, le_min_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩⟩

private lemma exists_mem_inter_boxIoo_of_bounds {P Q : Box (Fin n)}
    (h : ∀ i : Fin n, max (P.lower i) (Q.lower i) < min (P.upper i) (Q.upper i)) :
    ∃ z : Fin n → ℝ, z ∈ Box.Ioo P ∧ z ∈ Box.Ioo Q := by
  refine ⟨fun i ↦ (max (P.lower i) (Q.lower i) + min (P.upper i) (Q.upper i)) / 2,
    mem_boxIoo_iff.mpr fun i ↦ ?_, mem_boxIoo_iff.mpr fun i ↦ ?_⟩
  · have := h i; have := le_max_left (P.lower i) (Q.lower i)
    have := min_le_left (P.upper i) (Q.upper i); constructor <;> linarith
  · have := h i; have := le_max_right (P.lower i) (Q.lower i)
    have := min_le_right (P.upper i) (Q.upper i); constructor <;> linarith

private lemma max_lt_min_of_mem_Ioo_Icc {a₁ b₁ a₂ b₂ p : ℝ}
    (h1 : a₁ < p ∧ p < b₁) (h2 : a₂ ≤ p ∧ p ≤ b₂) (hlt : a₂ < b₂) :
    max a₁ a₂ < min b₁ b₂ :=
  max_lt (lt_min (h1.1.trans h1.2) (h1.1.trans_le h2.2))
    (lt_min (h2.1.trans_lt h1.2) hlt)

/-- The intersection of two boxes `P` and `R`, returning `some Q` when `Box.Icc P ∩ Box.Icc R`
is an $n$-dimensional box `Box.Icc Q`, and `none` otherwise. -/
noncomputable def interBox (P R : Box (Fin n)) : Option (Box (Fin n)) :=
  by classical exact
    if h : ∀ i : Fin n, max (P.lower i) (R.lower i) < min (P.upper i) (R.upper i) then
      Option.some ⟨fun i ↦ max (P.lower i) (R.lower i), fun i ↦ min (P.upper i) (R.upper i), h⟩
    else
      none

lemma interBox_def (P R : Box (Fin n)) :
    interBox P R =
      (by classical exact
        if h : ∀ i : Fin n, max (P.lower i) (R.lower i) < min (P.upper i) (R.upper i) then
          Option.some ⟨fun i ↦ max (P.lower i) (R.lower i), fun i ↦ min (P.upper i) (R.upper i), h⟩
        else
          none) := by
  rfl

/-- `interBox P R = some Q` iff `Box.Icc Q = Box.Icc P ∩ Box.Icc R`. -/
theorem interBox_eq_some_iff {P R Q : Box (Fin n)} :
    interBox P R = some Q ↔ Box.Icc Q = Box.Icc P ∩ Box.Icc R := by
  classical
  rw [interBox_def]
  split_ifs with h
  · constructor
    · intro hEq
      have hQ : Q = ⟨fun i ↦ max (P.lower i) (R.lower i),
          fun i ↦ min (P.upper i) (R.upper i), h⟩ := (Option.some.inj hEq).symm
      rw [hQ, boxIcc_inter_eq_Icc]; rfl
    · intro hIcc
      rw [boxIcc_inter_eq_Icc] at hIcc
      have hbounds := (Set.Icc_eq_Icc_iff fun i ↦ (Q.lower_lt_upper i).le).mp hIcc
      exact congr_arg Option.some (box_ext (fun i ↦ (congr_fun hbounds.1 i).symm)
        (fun i ↦ (congr_fun hbounds.2 i).symm))
  · constructor
    · intro hEq; cases hEq
    · intro hIcc
      exfalso; apply h
      rw [boxIcc_inter_eq_Icc] at hIcc
      have hbounds := (Set.Icc_eq_Icc_iff fun i ↦ (Q.lower_lt_upper i).le).mp hIcc
      intro i
      rw [← congr_fun hbounds.1 i, ← congr_fun hbounds.2 i]
      exact Q.lower_lt_upper i

private lemma boxIoo_eq_inter_of_boxIcc_eq_inter {P R Q : Box (Fin n)}
    (h : Box.Icc Q = Box.Icc P ∩ Box.Icc R) :
    Box.Ioo Q = Box.Ioo P ∩ Box.Ioo R := by
  rw [← interior_boxIcc, h, interior_inter, interior_boxIcc, interior_boxIcc]

lemma exists_interBox_of_mem_boxIoo {P R : Box (Fin n)} {x : Fin n → ℝ}
    (hxP : x ∈ Box.Icc P) (hxR : x ∈ Box.Ioo R) :
    ∃ Q : Box (Fin n), interBox P R = some Q ∧ x ∈ Box.Icc Q := by
  have hlt : ∀ i : Fin n, max (P.lower i) (R.lower i) < min (P.upper i) (R.upper i) := fun i ↦ by
    simpa only [max_comm, min_comm] using
      max_lt_min_of_mem_Ioo_Icc (mem_boxIoo_iff.mp hxR i) (mem_boxIcc_iff.mp hxP i)
        (P.lower_lt_upper i)
  let Q : Box (Fin n) := ⟨fun i ↦ max (P.lower i) (R.lower i),
    fun i ↦ min (P.upper i) (R.upper i), hlt⟩
  have hIcc : Box.Icc Q = Box.Icc P ∩ Box.Icc R := by rw [boxIcc_inter_eq_Icc]; rfl
  exact ⟨Q, interBox_eq_some_iff.mpr hIcc, hIcc.symm ▸ ⟨hxP, Box.Ioo_subset_Icc R hxR⟩⟩

lemma boundaryIncidence_eq_of_boxIcc_inter {P R Q : Box (Fin n)} {x : Fin n → ℝ}
    (hQ : Box.Icc Q = Box.Icc P ∩ Box.Icc R) (hxR : x ∈ Box.Ioo R) (i : Fin n) :
    boundaryIncidence Q x i = boundaryIncidence P x i := by
  rw [boxIcc_inter_eq_Icc] at hQ
  have hbounds := (Set.Icc_eq_Icc_iff fun k ↦ (Q.lower_lt_upper k).le).mp hQ
  have hlo : Q.lower i = max (P.lower i) (R.lower i) := congr_fun hbounds.1 i
  have hup : Q.upper i = min (P.upper i) (R.upper i) := congr_fun hbounds.2 i
  have hxi := mem_boxIoo_iff.mp hxR i
  have hEqLo : x i = Q.lower i ↔ x i = P.lower i := by
    rw [hlo]
    exact ⟨fun h ↦ by rcases max_choice (P.lower i) (R.lower i) with hm | hm <;> linarith,
      fun h ↦ by rw [← h, max_eq_left hxi.1.le]⟩
  have hEqUp : x i = Q.upper i ↔ x i = P.upper i := by
    rw [hup]
    exact ⟨fun h ↦ by rcases min_choice (P.upper i) (R.upper i) with hm | hm <;> linarith,
      fun h ↦ by rw [← h, min_eq_left hxi.2.le]⟩
  classical
  rw [boundaryIncidence_def, boundaryIncidence_def]
  simp only [hEqLo, hEqUp]

/-- The set of full-dimensional intersections `P' ∩ R` for `P' ∈ P`. -/
def restrictSet (P : Set (Box (Fin n))) (R : Box (Fin n)) : Set (Box (Fin n)) :=
  {Q : Box (Fin n) | ∃ P' ∈ P, Box.Icc Q = Box.Icc P' ∩ Box.Icc R}

lemma restrictSet_def (P : Set (Box (Fin n))) (R : Box (Fin n)) :
    restrictSet P R = {Q : Box (Fin n) | ∃ P' ∈ P, Box.Icc Q = Box.Icc P' ∩ Box.Icc R} := by
  rfl

@[simp] lemma mem_restrictSet_iff {P : Set (Box (Fin n))} {R Q : Box (Fin n)} :
    Q ∈ restrictSet P R ↔ ∃ P' ∈ P, Box.Icc Q = Box.Icc P' ∩ Box.Icc R := by
  rfl

/-- The finset of full-dimensional intersections `P' ∩ R` for `P' ∈ P`. -/
noncomputable def restrictFinset (P : Finset (Box (Fin n))) (R : Box (Fin n)) :
    Finset (Box (Fin n)) :=
  by classical exact P.biUnion fun P' ↦ (interBox P' R).toFinset

lemma restrictFinset_def (P : Finset (Box (Fin n))) (R : Box (Fin n)) :
    restrictFinset P R = (by classical exact P.biUnion fun P' ↦ (interBox P' R).toFinset) := by
  rfl

@[simp] lemma mem_restrictFinset_iff {P : Finset (Box (Fin n))} {R Q : Box (Fin n)} :
    Q ∈ restrictFinset P R ↔ ∃ P' ∈ P, Box.Icc Q = Box.Icc P' ∩ Box.Icc R := by
  classical
  rw [restrictFinset_def, Finset.mem_biUnion]
  simp only [Option.mem_toFinset, Option.mem_def, interBox_eq_some_iff]

private lemma finite_dSeparated_inter_Icc {D : Set ℝ} {d a b : ℝ} (hd : 0 < d)
    (hsep : ∀ r₁ ∈ D, ∀ r₂ ∈ D, r₁ ≠ r₂ → d < |r₁ - r₂|) :
    (D ∩ Set.Icc a b).Finite := by
  let f : ↑(D ∩ Set.Icc a b) → Finset.Icc (0 : ℤ) ⌊(b - a) / d⌋ := fun r ↦
    ⟨⌊(r.1 - a) / d⌋, Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr r.2.2.1)
      hd.le), Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right r.2.2.2 a) hd.le)⟩⟩
  have hf : Function.Injective f := by
    intro r₁ r₂ hEq
    by_contra hne
    have hval : ⌊(r₁.1 - a) / d⌋ = ⌊(r₂.1 - a) / d⌋ := congr_arg Subtype.val hEq
    have hdist : d < |r₁.1 - r₂.1| := hsep r₁.1 r₁.2.1 r₂.1 r₂.2.1 (Subtype.coe_ne_coe.mpr hne)
    have h1 := Int.floor_le ((r₁.1 - a) / d)
    have h2 := Int.lt_floor_add_one ((r₁.1 - a) / d)
    have h3 := Int.floor_le ((r₂.1 - a) / d)
    have h4 := Int.lt_floor_add_one ((r₂.1 - a) / d)
    rw [hval] at h1 h2
    have hlt1 : |(r₁.1 - a) / d - (r₂.1 - a) / d| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hEqDiv : (r₁.1 - a) / d - (r₂.1 - a) / d = (r₁.1 - r₂.1) / d := by ring
    rw [hEqDiv, abs_div, abs_of_pos hd, div_lt_one hd] at hlt1
    linarith
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- Any collection of boxes with a discreteness constant restricts to finitely many boxes in `R`. -/
theorem finite_restrictSet_of_hasDiscretenessConst {P : Set (Box (Fin n))} {d : ℝ}
    (hd : HasDiscretenessConst P d) (R : Box (Fin n)) :
    (restrictSet P R).Finite := by
  rw [hasDiscretenessConst_def] at hd
  rcases hd with ⟨hdpos, D, hsep, hmemD⟩
  let S : Fin n → Set ℝ := fun i ↦
    (D ∩ Set.Icc (R.lower i) (R.upper i)) ∪ {R.lower i, R.upper i}
  have hSfin : ∀ i : Fin n, (S i).Finite := fun i ↦
    (finite_dSeparated_inter_Icc hdpos hsep).union (Set.toFinite _)
  have hPiFin : ({f : Fin n → ℝ | ∀ i, f i ∈ S i} ×ˢ {f : Fin n → ℝ | ∀ i, f i ∈ S i}).Finite :=
    (Set.Finite.pi' hSfin).prod (Set.Finite.pi' hSfin)
  refine (hPiFin.preimage (f := fun Q : Box (Fin n) ↦ (Q.lower, Q.upper)) fun Q₁ _ Q₂ _ hEq ↦
    box_ext (fun i ↦ congr_fun (congr_arg Prod.fst hEq) i)
      (fun i ↦ congr_fun (congr_arg Prod.snd hEq) i)).subset ?_
  rintro Q ⟨P', hP', hIcc⟩
  rw [boxIcc_inter_eq_Icc] at hIcc
  have hbounds := (Set.Icc_eq_Icc_iff fun i ↦ (Q.lower_lt_upper i).le).mp hIcc
  have hQleR : ∀ i : Fin n, R.lower i ≤ Q.lower i ∧ Q.upper i ≤ R.upper i := fun i ↦ by
    rw [congr_fun hbounds.1 i, congr_fun hbounds.2 i]
    exact ⟨le_max_right _ _, min_le_right _ _⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · change Q.lower i ∈ S i
    have hlo : Q.lower i = max (P'.lower i) (R.lower i) := congr_fun hbounds.1 i
    rcases max_choice (P'.lower i) (R.lower i) with hmax | hmax
    · left
      refine ⟨?_, (hQleR i).1, (Q.lower_lt_upper i).le.trans (hQleR i).2⟩
      rw [hlo, hmax]; exact (hmemD P' hP' i).1
    · right; rw [hlo, hmax]; left; rfl
  · change Q.upper i ∈ S i
    have hup : Q.upper i = min (P'.upper i) (R.upper i) := congr_fun hbounds.2 i
    rcases min_choice (P'.upper i) (R.upper i) with hmin | hmin
    · left
      refine ⟨?_, (hQleR i).1.trans (Q.lower_lt_upper i).le, (hQleR i).2⟩
      rw [hup, hmin]; exact (hmemD P' hP' i).2
    · right; rw [hup, hmin]; right; rfl

/-- Restricting a regulated cover of $\mathbb{R}^n$ to a box `R` yields a locally regulated cover
of `R` preserving boundary vectors and boundary rank at every interior point of `R`. -/
theorem isLocallyRegulatedCover_restrictSet {P : Set (Box (Fin n))}
    (hP : IsRegulatedCover P) (R : Box (Fin n)) :
    ∃ Q : Finset (Box (Fin n)),
      (Q : Set (Box (Fin n))) = restrictSet P R ∧
      IsLocallyRegulatedCover R Q ∧
      ∀ x ∈ Box.Ioo R,
        boundaryVecs (Q : Set (Box (Fin n))) x = boundaryVecs P x ∧
        boundaryRank (Q : Set (Box (Fin n))) x = boundaryRank P x := by
  rw [isRegulatedCover_def] at hP
  rcases hP with ⟨⟨d, hd⟩, hcov⟩
  have hfin : (restrictSet P R).Finite := finite_restrictSet_of_hasDiscretenessConst hd R
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_, ?_⟩
  · rw [isLocallyRegulatedCover_def]
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun B hB ↦ ?_
      rw [Set.Finite.mem_toFinset] at hB
      rcases hB with ⟨P', _, hIcc⟩
      rw [hIcc]; exact Set.inter_subset_right
    · have hopen : Box.Ioo R ⊆ ⋃ B ∈ hfin.toFinset, Box.Icc B := by
        intro x hxR
        obtain ⟨P', hP', hxP'⟩ := hcov x
        obtain ⟨B, hB, hxB⟩ := exists_interBox_of_mem_boxIoo hxP' hxR
        have hBmem : B ∈ hfin.toFinset :=
          hfin.mem_toFinset.mpr ⟨P', hP', interBox_eq_some_iff.mp hB⟩
        exact Set.mem_biUnion hBmem hxB
      have hclosed : IsClosed (⋃ B ∈ hfin.toFinset, Box.Icc B) :=
        isClosed_biUnion_finset fun B _ ↦ (Box.isCompact_Icc B).isClosed
      calc Box.Icc R = closure (Box.Ioo R) := (closure_boxIoo R).symm
        _ ⊆ closure (⋃ B ∈ hfin.toFinset, Box.Icc B) := closure_mono hopen
        _ = ⋃ B ∈ hfin.toFinset, Box.Icc B := hclosed.closure_eq
  · intro x hxR
    have hBV : boundaryVecs (hfin.toFinset : Set (Box (Fin n))) x = boundaryVecs P x := by
      ext i
      simp only [mem_boundaryVecs_iff, isBoundaryVec_def, Finset.mem_coe, Set.Finite.mem_toFinset,
        mem_restrictSet_iff]
      constructor
      · rintro ⟨B, ⟨P', hP', hIcc⟩, hxB, hne⟩
        refine ⟨P', hP', (hIcc ▸ hxB).1, ?_⟩
        rwa [← boundaryIncidence_eq_of_boxIcc_inter hIcc hxR i]
      · rintro ⟨P', hP', hxP', hne⟩
        obtain ⟨B, hB, hxB⟩ := exists_interBox_of_mem_boxIoo hxP' hxR
        have hIcc := interBox_eq_some_iff.mp hB
        refine ⟨B, ⟨P', hP', hIcc⟩, hxB, ?_⟩
        rwa [boundaryIncidence_eq_of_boxIcc_inter hIcc hxR i]
    exact ⟨hBV, by rw [boundaryRank_def, boundaryRank_def, hBV]⟩

/-- Restricting a regulated partition of $\mathbb{R}^n$ to a box `R` yields a locally regulated
partition of `R` preserving partition numbers, boundary vectors, and boundary rank at every
interior point of `R`. -/
theorem isLocallyRegulatedPartition_restrictSet {P : Set (Box (Fin n))}
    (hP : IsRegulatedPartition P) (R : Box (Fin n)) :
    ∃ Q : Finset (Box (Fin n)),
      (Q : Set (Box (Fin n))) = restrictSet P R ∧
      IsLocallyRegulatedPartition R Q ∧
      ∀ x ∈ Box.Ioo R,
        partitionNum (Q : Set (Box (Fin n))) x = partitionNum P x ∧
        boundaryVecs (Q : Set (Box (Fin n))) x = boundaryVecs P x ∧
        boundaryRank (Q : Set (Box (Fin n))) x = boundaryRank P x := by
  rw [isRegulatedPartition_def] at hP
  obtain ⟨Q, hQset, hQcov, hQbv⟩ := isLocallyRegulatedCover_restrictSet hP.1 R
  refine ⟨Q, hQset, ?_, ?_⟩
  · rw [isLocallyRegulatedPartition_def]
    refine ⟨hQcov, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
    rw [hQset] at hB₁ hB₂
    rcases hB₁ with ⟨P₁, hP₁, hIcc₁⟩
    rcases hB₂ with ⟨P₂, hP₂, hIcc₂⟩
    have hPne : P₁ ≠ P₂ := by rintro rfl; exact hne (Box.Icc.injective (hIcc₁.trans hIcc₂.symm))
    change Disjoint (Box.Ioo B₁) (Box.Ioo B₂)
    rw [boxIoo_eq_inter_of_boxIcc_eq_inter hIcc₁, boxIoo_eq_inter_of_boxIcc_eq_inter hIcc₂]
    exact (hP.2 hP₁ hP₂ hPne).mono Set.inter_subset_left Set.inter_subset_left
  · intro x hxR
    refine ⟨?_, hQbv x hxR⟩
    rw [partitionNum_def, partitionNum_def]
    refine (Set.ncard_congr (fun P' _ ↦ (interBox P' R).getD R) ?_ ?_ ?_).symm
    · intro P' hP'
      obtain ⟨hP'P, hxP'⟩ := mem_containingBoxes_iff.mp hP'
      obtain ⟨B, hB, hxB⟩ := exists_interBox_of_mem_boxIoo hxP' hxR
      rw [hB, Option.getD_some, mem_containingBoxes_iff, hQset]
      exact ⟨⟨P', hP'P, interBox_eq_some_iff.mp hB⟩, hxB⟩
    · intro P₁ P₂ hP₁ hP₂ hEq
      obtain ⟨hP₁P, hxP₁⟩ := mem_containingBoxes_iff.mp hP₁
      obtain ⟨hP₂P, hxP₂⟩ := mem_containingBoxes_iff.mp hP₂
      obtain ⟨B₁, hB₁, -⟩ := exists_interBox_of_mem_boxIoo hxP₁ hxR
      obtain ⟨B₂, hB₂, -⟩ := exists_interBox_of_mem_boxIoo hxP₂ hxR
      simp only [hB₁, hB₂, Option.getD_some] at hEq
      subst hEq
      by_contra hne
      have h1 := boxIoo_eq_inter_of_boxIcc_eq_inter (interBox_eq_some_iff.mp hB₁)
      have h2 := boxIoo_eq_inter_of_boxIcc_eq_inter (interBox_eq_some_iff.mp hB₂)
      let mid : Fin n → ℝ := fun i ↦ (B₁.lower i + B₁.upper i) / 2
      have hmid : mid ∈ Box.Ioo B₁ := mem_boxIoo_iff.mpr fun i ↦ by
        have := B₁.lower_lt_upper i; dsimp [mid]; constructor <;> linarith
      exact Set.disjoint_left.mp (hP.2 hP₁P hP₂P hne) (h1 ▸ hmid).1 (h2 ▸ hmid).1
    · intro B hB
      obtain ⟨hBQ, hxB⟩ := mem_containingBoxes_iff.mp hB
      rw [hQset] at hBQ
      rcases hBQ with ⟨P', hP', hIcc⟩
      refine ⟨P', mem_containingBoxes_iff.mpr ⟨hP', (hIcc ▸ hxB).1⟩, ?_⟩
      rw [interBox_eq_some_iff.mpr hIcc, Option.getD_some]

/-- Every rectangle in a locally regulated cover about `x` contains `x`. -/
theorem mem_boxIcc_of_isAbout {R : Box (Fin n)} {x : Fin n → ℝ} {P : Finset (Box (Fin n))}
    (hcov : IsLocallyRegulatedCover R P) (hab : IsAbout R x P) {Q : Box (Fin n)} (hQ : Q ∈ P) :
    x ∈ Box.Icc Q := by
  obtain ⟨hxR, hcoords⟩ := (isAbout_iff_coords hcov).mp hab
  refine mem_boxIcc_iff.mpr fun i ↦ ?_
  have hxi := mem_boxIoo_iff.mp hxR i
  rcases (hcoords Q hQ i).1 with h1 | h1 <;> rcases (hcoords Q hQ i).2 with h2 | h2 <;>
    constructor <;> linarith

/-- For a locally regulated cover `P` of `R` about `x`, $\nu_{\mathcal{P}}(x) = |\mathcal{P}|$. -/
theorem partitionNum_eq_card_of_isAbout {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R P) (hab : IsAbout R x P) :
    partitionNum (P : Set (Box (Fin n))) x = P.card := by
  classical
  rw [partitionNum_finset]
  rw [Finset.filter_eq_self.mpr fun Q hQ ↦ mem_boxIcc_of_isAbout hcov hab hQ]

lemma not_disjoint_of_coord_overlap {Q Q' : Box (Fin n)} {i : Fin n} {t : ℝ}
    (hmem : (fun k ↦ if k = i then t else (Q.lower k + Q.upper k) / 2) ∈ Box.Icc Q')
    (hi : max (Q'.lower i) (Q.lower i) < min (Q'.upper i) (Q.upper i)) :
    ¬ Disjoint (Box.Ioo Q') (Box.Ioo Q) := by
  intro hdisj
  obtain ⟨z, hz', hz⟩ := exists_mem_inter_boxIoo_of_bounds (P := Q') (Q := Q) fun k ↦ by
    by_cases hki : k = i
    · subst hki; exact hi
    · have hyk := mem_boxIcc_iff.mp hmem k
      simp only [hki, ↓reduceIte] at hyk
      have hmid : Q.lower k < (Q.lower k + Q.upper k) / 2 ∧
          (Q.lower k + Q.upper k) / 2 < Q.upper k := by
        have := Q.lower_lt_upper k; constructor <;> linarith
      simpa only [max_comm, min_comm] using
        max_lt_min_of_mem_Ioo_Icc hmid hyk (Q'.lower_lt_upper k)
  exact Set.disjoint_left.mp hdisj hz' hz

/-- A locally regulated partition `P` of `R` is about `x ∈ int(R)` iff `x` lies in every box of
`P`. -/
theorem isAbout_iff_forall_mem_boxIcc {R : Box (Fin n)} {x : Fin n → ℝ} {P : Finset (Box (Fin n))}
    (hpart : IsLocallyRegulatedPartition R P) (hxR : x ∈ Box.Ioo R) :
    IsAbout R x P ↔ ∀ Q ∈ P, x ∈ Box.Icc Q := by
  constructor
  · intro hab Q hQ; exact mem_boxIcc_of_isAbout hpart.isCover hab hQ
  · intro hall
    rw [isAbout_iff_coords hpart.isCover]
    refine ⟨hxR, fun Q hQ i ↦ ?_⟩
    have hbounds := Box.le_iff_bounds.mp (hpart.isCover.le_of_mem hQ)
    have hxQ := mem_boxIcc_iff.mp (hall Q hQ)
    constructor
    · by_contra hnot
      push Not at hnot
      have hlo : R.lower i < Q.lower i := lt_of_le_of_ne (hbounds.1 i) (Ne.symm hnot.2)
      have hhi : Q.lower i < x i := lt_of_le_of_ne (hxQ i).1 hnot.1
      let y : Fin n → ℝ := fun k ↦
        if k = i then (R.lower i + Q.lower i) / 2 else (Q.lower k + Q.upper k) / 2
      have hyR : y ∈ Box.Icc R := mem_boxIcc_iff.mpr fun k ↦ by
        by_cases hki : k = i
        · subst hki; have := Q.lower_lt_upper k; have := hbounds.2 k
          simp only [y, ↓reduceIte]; constructor <;> linarith
        · have := Q.lower_lt_upper k; have := hbounds.1 k; have := hbounds.2 k
          simp only [y, hki, ↓reduceIte]; constructor <;> linarith
      rw [← hpart.isCover.biUnion_Icc] at hyR
      obtain ⟨Q', hQ', hyQ'⟩ := Set.mem_iUnion₂.mp hyR
      have hne : Q' ≠ Q := by
        rintro rfl
        have := (mem_boxIcc_iff.mp hyQ' i).1
        simp only [y, ↓reduceIte] at this
        linarith
      have hyi := mem_boxIcc_iff.mp hyQ' i; simp only [y, ↓reduceIte] at hyi
      have hxQ'i := mem_boxIcc_iff.mp (hall Q' hQ') i
      exact not_disjoint_of_coord_overlap hyQ'
        (max_lt (lt_min (Q'.lower_lt_upper i) (by linarith [Q.lower_lt_upper i]))
          (lt_min (by linarith) (Q.lower_lt_upper i)))
        (hpart.pairwiseDisjoint hQ' hQ hne)
    · by_contra hnot
      push Not at hnot
      have hhi : Q.upper i < R.upper i := lt_of_le_of_ne (hbounds.2 i) hnot.2
      have hlo : x i < Q.upper i := lt_of_le_of_ne (hxQ i).2 (Ne.symm hnot.1)
      let y : Fin n → ℝ := fun k ↦
        if k = i then (Q.upper i + R.upper i) / 2 else (Q.lower k + Q.upper k) / 2
      have hyR : y ∈ Box.Icc R := mem_boxIcc_iff.mpr fun k ↦ by
        by_cases hki : k = i
        · subst hki; have := Q.lower_lt_upper k; have := hbounds.1 k
          simp only [y, ↓reduceIte]; constructor <;> linarith
        · have := Q.lower_lt_upper k; have := hbounds.1 k; have := hbounds.2 k
          simp only [y, hki, ↓reduceIte]; constructor <;> linarith
      rw [← hpart.isCover.biUnion_Icc] at hyR
      obtain ⟨Q', hQ', hyQ'⟩ := Set.mem_iUnion₂.mp hyR
      have hne : Q' ≠ Q := by
        rintro rfl
        have := (mem_boxIcc_iff.mp hyQ' i).2
        simp only [y, ↓reduceIte] at this
        linarith
      have hyi := mem_boxIcc_iff.mp hyQ' i; simp only [y, ↓reduceIte] at hyi
      have hxQ'i := mem_boxIcc_iff.mp (hall Q' hQ') i
      exact not_disjoint_of_coord_overlap hyQ'
        (max_lt (lt_min (Q'.lower_lt_upper i) (by linarith))
          (lt_min (by linarith [Q.lower_lt_upper i]) (Q.lower_lt_upper i)))
        (hpart.pairwiseDisjoint hQ' hQ hne)

private lemma exists_localizing_box (R : Box (Fin n)) (x : Fin n → ℝ)
    (P : Finset (Box (Fin n))) (hxR : x ∈ Box.Ioo R) :
    ∃ R_x ≤ R, x ∈ Box.Ioo R_x ∧
      (∀ Q ∈ P, ∀ i : Fin n, Q.lower i < x i → Q.lower i < R_x.lower i) ∧
      (∀ Q ∈ P, ∀ i : Fin n, Q.upper i < x i → Q.upper i < R_x.lower i) ∧
      (∀ Q ∈ P, ∀ i : Fin n, x i < Q.lower i → R_x.upper i < Q.lower i) ∧
      (∀ Q ∈ P, ∀ i : Fin n, x i < Q.upper i → R_x.upper i < Q.upper i) := by
  classical
  let E : Fin n → Finset ℝ := fun i ↦ P.image (fun Q ↦ Q.lower i) ∪ P.image (fun Q ↦ Q.upper i)
  let L : Fin n → Finset ℝ := fun i ↦ insert (R.lower i) ((E i).filter fun t ↦ t < x i)
  let U : Fin n → Finset ℝ := fun i ↦ insert (R.upper i) ((E i).filter fun t ↦ x i < t)
  have hLne : ∀ i, (L i).Nonempty := fun i ↦ Finset.insert_nonempty _ _
  have hUne : ∀ i, (U i).Nonempty := fun i ↦ Finset.insert_nonempty _ _
  let l : Fin n → ℝ := fun i ↦ (L i).max' (hLne i)
  let u : Fin n → ℝ := fun i ↦ (U i).min' (hUne i)
  have hl_lt : ∀ i, l i < x i := fun i ↦ (Finset.max'_lt_iff _ (hLne i)).mpr fun t ht ↦ by
    simp only [L, Finset.mem_insert, Finset.mem_filter] at ht
    rcases ht with rfl | ⟨_, h⟩
    · exact (mem_boxIoo_iff.mp hxR i).1
    · exact h
  have hlt_u : ∀ i, x i < u i := fun i ↦ (Finset.lt_min'_iff _ (hUne i)).mpr fun t ht ↦ by
    simp only [U, Finset.mem_insert, Finset.mem_filter] at ht
    rcases ht with rfl | ⟨_, h⟩
    · exact (mem_boxIoo_iff.mp hxR i).2
    · exact h
  let R_x : Box (Fin n) := ⟨fun i ↦ (l i + x i) / 2, fun i ↦ (x i + u i) / 2, fun i ↦ by
    have := hl_lt i; have := hlt_u i; linarith⟩
  have hleL : ∀ i t, t ∈ E i → t < x i → t < R_x.lower i := fun i t ht hlt ↦ by
    have := Finset.le_max' (L i) t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, hlt⟩))
    have := hl_lt i; dsimp [R_x]; linarith
  have hleU : ∀ i t, t ∈ E i → x i < t → R_x.upper i < t := fun i t ht hlt ↦ by
    have := Finset.min'_le (U i) t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, hlt⟩))
    have := hlt_u i; dsimp [R_x]; linarith
  refine ⟨R_x, Box.le_iff_bounds.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩,
    mem_boxIoo_iff.mpr fun i ↦ ⟨by have := hl_lt i; dsimp [R_x]; linarith,
      by have := hlt_u i; dsimp [R_x]; linarith⟩,
    fun Q hQ i ↦ hleL i _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ)),
    fun Q hQ i ↦ hleL i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)),
    fun Q hQ i ↦ hleU i _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ)),
    fun Q hQ i ↦ hleU i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ))⟩
  · have := Finset.le_max' (L i) _ (Finset.mem_insert_self _ _)
    have := hl_lt i; dsimp [R_x]; linarith
  · have := Finset.min'_le (U i) _ (Finset.mem_insert_self _ _)
    have := hlt_u i; dsimp [R_x]; linarith

/-- Localizing a locally regulated cover of `R` at `x ∈ int(R)` yields a subbox `R_x ≤ R` with
`x ∈ int(R_x)` such that the restricted finset is a locally regulated cover of `R_x` about `x`
with the same boundary vectors and boundary rank at `x`. -/
theorem exists_restrict_isAbout_of_cover {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R P) (hxR : x ∈ Box.Ioo R) :
    ∃ R_x ≤ R, x ∈ Box.Ioo R_x ∧
      IsLocallyRegulatedCover R_x (restrictFinset P R_x) ∧
      IsAbout R_x x (restrictFinset P R_x) ∧
      boundaryVecs (restrictFinset P R_x : Set (Box (Fin n))) x =
        boundaryVecs (P : Set (Box (Fin n))) x ∧
      boundaryRank (restrictFinset P R_x : Set (Box (Fin n))) x =
        boundaryRank (P : Set (Box (Fin n))) x := by
  obtain ⟨R_x, hle, hxRx, h1, h2, h3, h4⟩ := exists_localizing_box R x P hxR
  have hdisj : ∀ Q ∈ P, x ∉ Box.Icc Q → Box.Icc Q ∩ Box.Icc R_x = ∅ := by
    intro Q hQ hnot
    rw [mem_boxIcc_iff] at hnot; push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    ext y
    simp only [Set.mem_inter_iff, mem_boxIcc_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hyQ, hyRx⟩
    by_cases hlt : Q.lower i ≤ x i
    · linarith [h2 Q hQ i (hi hlt), (hyQ i).2, (hyRx i).1]
    · linarith [h3 Q hQ i (lt_of_not_ge hlt), (hyQ i).1, (hyRx i).2]
  have hQcov : IsLocallyRegulatedCover R_x (restrictFinset P R_x) := by
    rw [isLocallyRegulatedCover_def]
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun B hB ↦ ?_
      obtain ⟨Q, _, hIcc⟩ := mem_restrictFinset_iff.mp hB
      rw [hIcc]; exact Set.inter_subset_right
    · intro y hyRx
      have hyR : y ∈ Box.Icc R := Box.le_iff_Icc.mp hle hyRx
      rw [← hcov.biUnion_Icc] at hyR
      obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.mp hyR
      have hxQ : x ∈ Box.Icc Q := by
        by_contra hnot
        exact (hdisj Q hQ hnot ▸ ⟨hyQ, hyRx⟩ : y ∈ (∅ : Set (Fin n → ℝ)))
      obtain ⟨B, hB, -⟩ := exists_interBox_of_mem_boxIoo hxQ hxRx
      have hIcc := interBox_eq_some_iff.mp hB
      exact Set.mem_biUnion (mem_restrictFinset_iff.mpr ⟨Q, hQ, hIcc⟩) (hIcc.symm ▸ ⟨hyQ, hyRx⟩)
  have hQab : IsAbout R_x x (restrictFinset P R_x) := by
    rw [isAbout_iff_coords hQcov]
    refine ⟨hxRx, fun B hB i ↦ ?_⟩
    obtain ⟨Q, hQ, hIcc⟩ := mem_restrictFinset_iff.mp hB
    have hxQ : x ∈ Box.Icc Q := by
      by_contra hnot
      exact ((hdisj Q hQ hnot ▸ hIcc) ▸ Box.lower_mem_Icc B : B.lower ∈ (∅ : Set (Fin n → ℝ)))
    rw [boxIcc_inter_eq_Icc] at hIcc
    have hbounds := (Set.Icc_eq_Icc_iff fun k ↦ (B.lower_lt_upper k).le).mp hIcc
    have hxiQ := mem_boxIcc_iff.mp hxQ i
    have hxiRx := mem_boxIoo_iff.mp hxRx i
    constructor
    · rw [congr_fun hbounds.1 i]
      rcases eq_or_lt_of_le hxiQ.1 with heq | hlt
      · left; rw [heq, max_eq_left hxiRx.1.le]
      · right; rw [max_eq_right (h1 Q hQ i hlt).le]
    · rw [congr_fun hbounds.2 i]
      rcases eq_or_lt_of_le hxiQ.2 with heq | hlt
      · left; rw [← heq, min_eq_left hxiRx.2.le]
      · right; rw [min_eq_right (h4 Q hQ i hlt).le]
  have hBV : boundaryVecs (restrictFinset P R_x : Set (Box (Fin n))) x =
      boundaryVecs (P : Set (Box (Fin n))) x := by
    ext i
    simp only [mem_boundaryVecs_iff, isBoundaryVec_def, Finset.mem_coe, mem_restrictFinset_iff]
    constructor
    · rintro ⟨B, ⟨Q, hQ, hIcc⟩, hxB, hne⟩
      exact ⟨Q, hQ, (hIcc ▸ hxB).1, by rwa [← boundaryIncidence_eq_of_boxIcc_inter hIcc hxRx i]⟩
    · rintro ⟨Q, hQ, hxQ, hne⟩
      obtain ⟨B, hB, hxB⟩ := exists_interBox_of_mem_boxIoo hxQ hxRx
      have hIcc := interBox_eq_some_iff.mp hB
      exact ⟨B, ⟨Q, hQ, hIcc⟩, hxB, by rwa [boundaryIncidence_eq_of_boxIcc_inter hIcc hxRx i]⟩
  exact ⟨R_x, hle, hxRx, hQcov, hQab, hBV, by rw [boundaryRank_def, boundaryRank_def, hBV]⟩

/-- Localizing a locally regulated partition of `R` at `x ∈ int(R)` yields a subbox `R_x ≤ R`
with `x ∈ int(R_x)` such that the restricted finset is a locally regulated partition of `R_x`
about `x`, preserving partition number, boundary vectors, and boundary rank at `x`. -/
theorem exists_restrict_isAbout_of_partition {R : Box (Fin n)} {x : Fin n → ℝ}
    {P : Finset (Box (Fin n))} (hpart : IsLocallyRegulatedPartition R P) (hxR : x ∈ Box.Ioo R) :
    ∃ R_x ≤ R, x ∈ Box.Ioo R_x ∧
      IsLocallyRegulatedPartition R_x (restrictFinset P R_x) ∧
      IsAbout R_x x (restrictFinset P R_x) ∧
      (restrictFinset P R_x).card = partitionNum (P : Set (Box (Fin n))) x ∧
      partitionNum (restrictFinset P R_x : Set (Box (Fin n))) x =
        partitionNum (P : Set (Box (Fin n))) x ∧
      boundaryVecs (restrictFinset P R_x : Set (Box (Fin n))) x =
        boundaryVecs (P : Set (Box (Fin n))) x ∧
      boundaryRank (restrictFinset P R_x : Set (Box (Fin n))) x =
        boundaryRank (P : Set (Box (Fin n))) x := by
  obtain ⟨R_x, hle, hxRx, hQcov, hQab, hBV, hBR⟩ :=
    exists_restrict_isAbout_of_cover hpart.isCover hxR
  have hQpart : IsLocallyRegulatedPartition R_x (restrictFinset P R_x) := by
    rw [isLocallyRegulatedPartition_def]
    refine ⟨hQcov, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
    obtain ⟨Q₁, hQ₁, hIcc₁⟩ := mem_restrictFinset_iff.mp hB₁
    obtain ⟨Q₂, hQ₂, hIcc₂⟩ := mem_restrictFinset_iff.mp hB₂
    have hQne : Q₁ ≠ Q₂ := by rintro rfl; exact hne (Box.Icc.injective (hIcc₁.trans hIcc₂.symm))
    change Disjoint (Box.Ioo B₁) (Box.Ioo B₂)
    rw [boxIoo_eq_inter_of_boxIcc_eq_inter hIcc₁, boxIoo_eq_inter_of_boxIcc_eq_inter hIcc₂]
    exact (hpart.pairwiseDisjoint hQ₁ hQ₂ hQne).mono Set.inter_subset_left Set.inter_subset_left
  have hcard : (restrictFinset P R_x).card = partitionNum (P : Set (Box (Fin n))) x := by
    classical
    rw [partitionNum_finset]
    refine Finset.card_bij (t := P.filter fun Q ↦ x ∈ Box.Icc Q)
      (fun B hB ↦ (mem_restrictFinset_iff.mp hB).choose) ?_ ?_ ?_
    · intro B hB
      have hspec := (mem_restrictFinset_iff.mp hB).choose_spec
      exact Finset.mem_filter.mpr ⟨hspec.1, (hspec.2 ▸ mem_boxIcc_of_isAbout hQcov hQab hB).1⟩
    · intro B₁ hB₁ B₂ hB₂ hEq
      have h1 := (mem_restrictFinset_iff.mp hB₁).choose_spec
      have h2 := (mem_restrictFinset_iff.mp hB₂).choose_spec
      rw [hEq] at h1
      exact Box.Icc.injective (h1.2.trans h2.2.symm)
    · intro Q hQ
      obtain ⟨hQP, hxQ⟩ := Finset.mem_filter.mp hQ
      obtain ⟨B, hB, -⟩ := exists_interBox_of_mem_boxIoo hxQ hxRx
      have hIcc := interBox_eq_some_iff.mp hB
      have hBmem : B ∈ restrictFinset P R_x := mem_restrictFinset_iff.mpr ⟨Q, hQP, hIcc⟩
      refine ⟨B, hBmem, ?_⟩
      have hspec := (mem_restrictFinset_iff.mp hBmem).choose_spec
      by_contra hne
      have h1 := boxIoo_eq_inter_of_boxIcc_eq_inter hspec.2
      have h2 := boxIoo_eq_inter_of_boxIcc_eq_inter hIcc
      let mid : Fin n → ℝ := fun i ↦ (B.lower i + B.upper i) / 2
      have hmid : mid ∈ Box.Ioo B := mem_boxIoo_iff.mpr fun i ↦ by
        have := B.lower_lt_upper i; dsimp [mid]; constructor <;> linarith
      exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hspec.1 hQP hne)
        (h1 ▸ hmid).1 (h2 ▸ hmid).1
  exact ⟨R_x, hle, hxRx, hQpart, hQab, hcard,
    (partitionNum_eq_card_of_isAbout hQcov hQab).trans hcard, hBV, hBR⟩

end RestrictionsAndLocalization

/-! ### 2. Orthant Partition and Coordinate Normalization Equivalence -/

section OrthantAndNormalization

variable {n : ℕ}

/-- The orthant box in $[-1, 1]^n$ indexed by `σ : Fin n → Bool`, with coordinate interval
`[0, 1]` when `σ i = true` and `[-1, 0]` when `σ i = false`. -/
def orthantBox (σ : Fin n → Bool) : Box (Fin n) where
  lower := fun i ↦ if σ i then 0 else -1
  upper := fun i ↦ if σ i then 1 else 0
  lower_lt_upper := fun i ↦ by cases σ i <;> norm_num

lemma orthantBox_def (σ : Fin n → Bool) :
    orthantBox σ =
      ⟨fun i ↦ if σ i then 0 else -1, fun i ↦ if σ i then 1 else 0,
        fun i ↦ by cases σ i <;> norm_num⟩ := by
  rfl

@[simp] lemma orthantBox_lower (σ : Fin n → Bool) (i : Fin n) :
    (orthantBox σ).lower i = if σ i then 0 else -1 := by
  rfl

@[simp] lemma orthantBox_upper (σ : Fin n → Bool) (i : Fin n) :
    (orthantBox σ).upper i = if σ i then 1 else 0 := by
  rfl

lemma orthantBox_injective : Function.Injective (@orthantBox n) := by
  intro σ₁ σ₂ h
  funext i
  have hlo := congr_fun (congr_arg Box.lower h) i
  simp only [orthantBox_lower] at hlo
  cases h₁ : σ₁ i <;> cases h₂ : σ₂ i <;> simp [h₁, h₂] at hlo ⊢

/-- The standard orthant partition of $[-1, 1]^n$ into $2^n$ subcubes about the origin. -/
noncomputable def orthantPartition (n : ℕ) : Finset (Box (Fin n)) :=
  by classical exact Finset.univ.image orthantBox

lemma orthantPartition_def (n : ℕ) :
    orthantPartition n = (by classical exact Finset.univ.image orthantBox) := by
  rfl

/-- The orthant partition of $[-1, 1]^n$ has cardinality $2^n$. -/
theorem orthantPartition_card (n : ℕ) : (orthantPartition n).card = 2 ^ n := by
  classical
  rw [orthantPartition_def, Finset.card_image_of_injective _ orthantBox_injective,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The orthant partition is a locally regulated partition of $[-1, 1]^n$. -/
theorem isLocallyRegulatedPartition_orthantPartition (n : ℕ) :
    IsLocallyRegulatedPartition (unitBox n) (orthantPartition n) := by
  classical
  rw [isLocallyRegulatedPartition_def, isLocallyRegulatedCover_def]
  refine ⟨?_, ?_⟩
  · apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun Q hQ ↦ ?_
      rw [orthantPartition_def, Finset.mem_image] at hQ
      rcases hQ with ⟨σ, -, rfl⟩
      intro y hy
      refine mem_boxIcc_iff.mpr fun i ↦ ?_
      have hi := mem_boxIcc_iff.mp hy i
      simp only [orthantBox_lower, orthantBox_upper] at hi
      simp only [unitBox_lower, unitBox_upper]
      cases hσ : σ i <;> simp [hσ] at hi <;> constructor <;> linarith
    · intro y hy
      let σ : Fin n → Bool := fun i ↦ decide (0 ≤ y i)
      have hmem : orthantBox σ ∈ orthantPartition n := by
        rw [orthantPartition_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
      refine Set.mem_biUnion hmem (mem_boxIcc_iff.mpr fun i ↦ ?_)
      have hi := mem_boxIcc_iff.mp hy i
      simp only [unitBox_lower, unitBox_upper] at hi
      simp only [orthantBox_lower, orthantBox_upper, σ]
      by_cases h0 : 0 ≤ y i
      · simp [h0, hi.2]
      · simp [h0, hi.1, le_of_not_ge h0]
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Finset.mem_coe, orthantPartition_def, Finset.mem_image] at hQ₁ hQ₂
    rcases hQ₁ with ⟨σ₁, -, rfl⟩
    rcases hQ₂ with ⟨σ₂, -, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hne (congr_arg orthantBox h))
    change Disjoint (Box.Ioo (orthantBox σ₁)) (Box.Ioo (orthantBox σ₂))
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have h1 := mem_boxIoo_iff.mp hy₁ i
    have h2 := mem_boxIoo_iff.mp hy₂ i
    simp only [orthantBox_lower, orthantBox_upper] at h1 h2
    cases hs1 : σ₁ i <;> cases hs2 : σ₂ i <;> simp [hs1, hs2] at hi h1 h2 <;> linarith

/-- The orthant partition of $[-1, 1]^n$ is about the origin. -/
theorem isAbout_orthantPartition (n : ℕ) :
    IsAbout (unitBox n) 0 (orthantPartition n) := by
  classical
  rw [isAbout_iff_coords (isLocallyRegulatedPartition_orthantPartition n).isCover]
  refine ⟨mem_boxIoo_iff.mpr fun i ↦ by simp, fun Q hQ i ↦ ?_⟩
  rw [orthantPartition_def, Finset.mem_image] at hQ
  rcases hQ with ⟨σ, -, rfl⟩
  cases hσ : σ i <;> simp [hσ]

/-- Every box in a locally regulated cover of $[-1, 1]^n$ about `0` has each coordinate interval
equal to $[-1, 0]$, $[0, 1]$, or $[-1, 1]$. -/
theorem coords_of_isAbout_unitBox {P : Finset (Box (Fin n))}
    (hcov : IsLocallyRegulatedCover (unitBox n) P) (hab : IsAbout (unitBox n) 0 P)
    {Q : Box (Fin n)} (hQ : Q ∈ P) (i : Fin n) :
    (Q.lower i = -1 ∧ Q.upper i = 0) ∨
    (Q.lower i = 0 ∧ Q.upper i = 1) ∨
    (Q.lower i = -1 ∧ Q.upper i = 1) := by
  have hc := ((isAbout_iff_coords hcov).mp hab).2 Q hQ i
  have hlt := Q.lower_lt_upper i
  simp only [Pi.zero_apply, unitBox_lower, unitBox_upper] at hc
  rcases hc.1 with hlo | hlo <;> rcases hc.2 with hup | hup
  · linarith
  · exact Or.inr (Or.inl ⟨hlo, hup⟩)
  · exact Or.inl ⟨hlo, hup⟩
  · exact Or.inr (Or.inr ⟨hlo, hup⟩)

/-- Piecewise-linear coordinate map sending `R.lower i ↦ -1`, `x i ↦ 0`, and `R.upper i ↦ 1`. -/
noncomputable def normalizeCoord (R : Box (Fin n)) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  if t ≤ x i then (t - x i) / (x i - R.lower i) else (t - x i) / (R.upper i - x i)

lemma normalizeCoord_def (R : Box (Fin n)) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    normalizeCoord R x i t =
      if t ≤ x i then (t - x i) / (x i - R.lower i) else (t - x i) / (R.upper i - x i) := by
  rfl

/-- Inverse of `normalizeCoord R x i`, sending `-1 ↦ R.lower i`, `0 ↦ x i`, `1 ↦ R.upper i`. -/
noncomputable def denormalizeCoord (R : Box (Fin n)) (x : Fin n → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  if s ≤ 0 then x i + s * (x i - R.lower i) else x i + s * (R.upper i - x i)

lemma denormalizeCoord_def (R : Box (Fin n)) (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    denormalizeCoord R x i s =
      if s ≤ 0 then x i + s * (x i - R.lower i) else x i + s * (R.upper i - x i) := by
  rfl

lemma normalizeCoord_strictMono {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (i : Fin n) :
    StrictMono (normalizeCoord R x i) := by
  intro t₁ t₂ hlt
  have hxi := mem_boxIoo_iff.mp hx i
  have hd₁ : 0 < x i - R.lower i := sub_pos.mpr hxi.1
  have hd₂ : 0 < R.upper i - x i := sub_pos.mpr hxi.2
  rw [normalizeCoord_def, normalizeCoord_def]
  split_ifs with h1 h2 h2
  · exact div_lt_div_of_pos_right (sub_lt_sub_right hlt _) hd₁
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hd₁.le).trans_lt
      (div_pos (by linarith) hd₂)
  · linarith
  · exact div_lt_div_of_pos_right (sub_lt_sub_right hlt _) hd₂

private lemma denormalizeCoord_strictMono {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (i : Fin n) :
    StrictMono (denormalizeCoord R x i) := by
  intro s₁ s₂ hlt
  have hxi := mem_boxIoo_iff.mp hx i
  rw [denormalizeCoord_def, denormalizeCoord_def]
  split_ifs <;> nlinarith [sub_pos.mpr hxi.1, sub_pos.mpr hxi.2]

private lemma normalizeCoord_denormalizeCoord {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (i : Fin n) (s : ℝ) :
    normalizeCoord R x i (denormalizeCoord R x i s) = s := by
  have hxi := mem_boxIoo_iff.mp hx i
  have hd₁ : x i - R.lower i ≠ 0 := (sub_pos.mpr hxi.1).ne'
  have hd₂ : R.upper i - x i ≠ 0 := (sub_pos.mpr hxi.2).ne'
  rw [normalizeCoord_def, denormalizeCoord_def]
  split_ifs with hs hle hle
  · field_simp [hd₁]; ring
  · exfalso; exact hle (by nlinarith [sub_pos.mpr hxi.1])
  · exfalso; nlinarith [sub_pos.mpr hxi.2]
  · field_simp [hd₂]; ring

private lemma denormalizeCoord_normalizeCoord {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (i : Fin n) (t : ℝ) :
    denormalizeCoord R x i (normalizeCoord R x i t) = t := by
  have hxi := mem_boxIoo_iff.mp hx i
  have hd₁ : x i - R.lower i ≠ 0 := (sub_pos.mpr hxi.1).ne'
  have hd₂ : R.upper i - x i ≠ 0 := (sub_pos.mpr hxi.2).ne'
  rw [denormalizeCoord_def, normalizeCoord_def]
  split_ifs with ht hle hle
  · field_simp [hd₁]; ring
  · exfalso; exact hle (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hxi.1).le)
  · exfalso; linarith [div_pos (sub_pos.mpr (lt_of_not_ge ht)) (sub_pos.mpr hxi.2)]
  · field_simp [hd₂]; ring

private lemma normalizeCoord_lower {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (i : Fin n) :
    normalizeCoord R x i (R.lower i) = -1 := by
  have hxi := mem_boxIoo_iff.mp hx i
  have hd : x i - R.lower i ≠ 0 := (sub_pos.mpr hxi.1).ne'
  rw [normalizeCoord_def, ite_eq_left_iff.mpr fun h ↦ absurd hxi.1.le h]
  field_simp [hd]; ring

private lemma normalizeCoord_center {R : Box (Fin n)} {x : Fin n → ℝ} (i : Fin n) :
    normalizeCoord R x i (x i) = 0 := by
  rw [normalizeCoord_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_self, zero_div]

private lemma normalizeCoord_upper {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (i : Fin n) :
    normalizeCoord R x i (R.upper i) = 1 := by
  have hxi := mem_boxIoo_iff.mp hx i
  have hd : R.upper i - x i ≠ 0 := (sub_pos.mpr hxi.2).ne'
  rw [normalizeCoord_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hxi.2)]
  exact div_self hd

/-- The coordinatewise rescaling/translation bijection `Box (Fin n) ≃ Box (Fin n)` sending `R` to
`unitBox n` and `x ∈ int(R)` to `0`. -/
noncomputable def normalizeBoxEquiv (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R) :
    Box (Fin n) ≃ Box (Fin n) where
  toFun Q := ⟨fun i ↦ normalizeCoord R x i (Q.lower i),
    fun i ↦ normalizeCoord R x i (Q.upper i),
    fun i ↦ normalizeCoord_strictMono hx i (Q.lower_lt_upper i)⟩
  invFun Q := ⟨fun i ↦ denormalizeCoord R x i (Q.lower i),
    fun i ↦ denormalizeCoord R x i (Q.upper i),
    fun i ↦ denormalizeCoord_strictMono hx i (Q.lower_lt_upper i)⟩
  left_inv Q := box_ext (fun i ↦ denormalizeCoord_normalizeCoord hx i (Q.lower i))
    (fun i ↦ denormalizeCoord_normalizeCoord hx i (Q.upper i))
  right_inv Q := box_ext (fun i ↦ normalizeCoord_denormalizeCoord hx i (Q.lower i))
    (fun i ↦ normalizeCoord_denormalizeCoord hx i (Q.upper i))

@[simp] lemma normalizeBoxEquiv_lower (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (Q : Box (Fin n)) (i : Fin n) :
    (normalizeBoxEquiv R x hx Q).lower i = normalizeCoord R x i (Q.lower i) := by
  rfl

@[simp] lemma normalizeBoxEquiv_upper (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (Q : Box (Fin n)) (i : Fin n) :
    (normalizeBoxEquiv R x hx Q).upper i = normalizeCoord R x i (Q.upper i) := by
  rfl

@[simp] lemma normalizeBoxEquiv_self (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R) :
    normalizeBoxEquiv R x hx R = unitBox n :=
  box_ext (fun i ↦ by rw [normalizeBoxEquiv_lower, unitBox_lower, normalizeCoord_lower hx i])
    (fun i ↦ by rw [normalizeBoxEquiv_upper, unitBox_upper, normalizeCoord_upper hx i])

lemma boundaryIncidence_normalizeBoxEquiv {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (Q : Box (Fin n)) (i : Fin n) :
    boundaryIncidence (normalizeBoxEquiv R x hx Q) 0 i = boundaryIncidence Q x i := by
  have hinj := (normalizeCoord_strictMono hx i).injective
  have hlo : (0 : Fin n → ℝ) i = (normalizeBoxEquiv R x hx Q).lower i ↔ x i = Q.lower i := by
    rw [Pi.zero_apply, normalizeBoxEquiv_lower, ← normalizeCoord_center (R := R) (x := x) i]
    exact hinj.eq_iff
  have hup : (0 : Fin n → ℝ) i = (normalizeBoxEquiv R x hx Q).upper i ↔ x i = Q.upper i := by
    rw [Pi.zero_apply, normalizeBoxEquiv_upper, ← normalizeCoord_center (R := R) (x := x) i]
    exact hinj.eq_iff
  classical
  rw [boundaryIncidence_def, boundaryIncidence_def]
  simp only [hlo, hup]

/-- The image of a finset of boxes under `normalizeBoxEquiv R x hx`. -/
noncomputable def normalizeCover (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (P : Finset (Box (Fin n))) : Finset (Box (Fin n)) :=
  P.map (normalizeBoxEquiv R x hx).toEmbedding

lemma normalizeCover_def (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (P : Finset (Box (Fin n))) :
    normalizeCover R x hx P = P.map (normalizeBoxEquiv R x hx).toEmbedding := by
  rfl

@[simp] lemma normalizeCover_card (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (P : Finset (Box (Fin n))) :
    (normalizeCover R x hx P).card = P.card := by
  rw [normalizeCover_def, Finset.card_map]

/-- The bijection `normalizeCover R x hx` preserves locally regulated covers. -/
theorem isLocallyRegulatedCover_normalizeCover_iff {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (P : Finset (Box (Fin n))) :
    IsLocallyRegulatedCover (unitBox n) (normalizeCover R x hx P) ↔
      IsLocallyRegulatedCover R P := by
  have hmemIcc : ∀ (Q : Box (Fin n)) (y : Fin n → ℝ),
      (fun i ↦ normalizeCoord R x i (y i)) ∈ Box.Icc (normalizeBoxEquiv R x hx Q) ↔
        y ∈ Box.Icc Q := fun Q y ↦ by
    simp only [mem_boxIcc_iff, normalizeBoxEquiv_lower, normalizeBoxEquiv_upper]
    exact forall_congr' fun i ↦ by
      rw [(normalizeCoord_strictMono hx i).le_iff_le,
        (normalizeCoord_strictMono hx i).le_iff_le]
  rw [isLocallyRegulatedCover_def, isLocallyRegulatedCover_def]
  constructor
  · intro h
    ext y
    have hy := Set.ext_iff.mp h (fun i ↦ normalizeCoord R x i (y i))
    simp only [Set.mem_iUnion, normalizeCover_def, Finset.mem_map, Equiv.coe_toEmbedding] at hy
    rw [← normalizeBoxEquiv_self R x hx, hmemIcc R y] at hy
    simp only [Set.mem_iUnion]
    rw [← hy]
    exact ⟨fun ⟨Q, hQ, hyQ⟩ ↦ ⟨_, ⟨Q, hQ, rfl⟩, (hmemIcc Q y).mpr hyQ⟩,
      fun ⟨_, ⟨Q, hQ, rfl⟩, hyQ⟩ ↦ ⟨Q, hQ, (hmemIcc Q y).mp hyQ⟩⟩
  · intro h
    ext z
    let y : Fin n → ℝ := fun i ↦ denormalizeCoord R x i (z i)
    have hzy : (fun i ↦ normalizeCoord R x i (y i)) = z :=
      funext fun i ↦ normalizeCoord_denormalizeCoord hx i (z i)
    have hy := Set.ext_iff.mp h y
    simp only [Set.mem_iUnion, normalizeCover_def, Finset.mem_map, Equiv.coe_toEmbedding] at hy ⊢
    rw [← hzy, ← normalizeBoxEquiv_self R x hx, hmemIcc R y, ← hy]
    exact ⟨fun ⟨_, ⟨Q, hQ, rfl⟩, hzQ⟩ ↦ ⟨Q, hQ, (hmemIcc Q y).mp hzQ⟩,
      fun ⟨Q, hQ, hyQ⟩ ↦ ⟨_, ⟨Q, hQ, rfl⟩, (hmemIcc Q y).mpr hyQ⟩⟩

/-- The bijection `normalizeCover R x hx` preserves locally regulated partitions. -/
theorem isLocallyRegulatedPartition_normalizeCover_iff {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (P : Finset (Box (Fin n))) :
    IsLocallyRegulatedPartition (unitBox n) (normalizeCover R x hx P) ↔
      IsLocallyRegulatedPartition R P := by
  have hmemIoo : ∀ (Q : Box (Fin n)) (y : Fin n → ℝ),
      (fun i ↦ normalizeCoord R x i (y i)) ∈ Box.Ioo (normalizeBoxEquiv R x hx Q) ↔
        y ∈ Box.Ioo Q := fun Q y ↦ by
    simp only [mem_boxIoo_iff, normalizeBoxEquiv_lower, normalizeBoxEquiv_upper]
    exact forall_congr' fun i ↦ by
      rw [(normalizeCoord_strictMono hx i).lt_iff_lt,
        (normalizeCoord_strictMono hx i).lt_iff_lt]
  rw [isLocallyRegulatedPartition_def, isLocallyRegulatedPartition_def,
    isLocallyRegulatedCover_normalizeCover_iff hx P]
  refine and_congr_right fun _ ↦ ⟨fun hdisj Q₁ hQ₁ Q₂ hQ₂ hne ↦ ?_,
    fun hdisj B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
  · have h1 : normalizeBoxEquiv R x hx Q₁ ∈ (normalizeCover R x hx P : Set (Box (Fin n))) := by
      rw [Finset.mem_coe, normalizeCover_def, Finset.mem_map]; exact ⟨Q₁, hQ₁, rfl⟩
    have h2 : normalizeBoxEquiv R x hx Q₂ ∈ (normalizeCover R x hx P : Set (Box (Fin n))) := by
      rw [Finset.mem_coe, normalizeCover_def, Finset.mem_map]; exact ⟨Q₂, hQ₂, rfl⟩
    have hd := hdisj h1 h2 ((normalizeBoxEquiv R x hx).injective.ne hne)
    change Disjoint (Box.Ioo Q₁) (Box.Ioo Q₂)
    rw [Set.disjoint_left]
    exact fun y hy₁ hy₂ ↦ Set.disjoint_left.mp hd ((hmemIoo Q₁ y).mpr hy₁) ((hmemIoo Q₂ y).mpr hy₂)
  · rw [Finset.mem_coe, normalizeCover_def, Finset.mem_map] at hB₁ hB₂
    rcases hB₁ with ⟨Q₁, hQ₁, rfl⟩
    rcases hB₂ with ⟨Q₂, hQ₂, rfl⟩
    have hd := hdisj hQ₁ hQ₂ (fun h ↦ hne (congr_arg _ h))
    change Disjoint (Box.Ioo (normalizeBoxEquiv R x hx Q₁)) (Box.Ioo (normalizeBoxEquiv R x hx Q₂))
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    let y : Fin n → ℝ := fun i ↦ denormalizeCoord R x i (z i)
    have hzy : (fun i ↦ normalizeCoord R x i (y i)) = z :=
      funext fun i ↦ normalizeCoord_denormalizeCoord hx i (z i)
    rw [← hzy] at hz₁ hz₂
    exact Set.disjoint_left.mp hd ((hmemIoo Q₁ y).mp hz₁) ((hmemIoo Q₂ y).mp hz₂)

/-- The bijection `normalizeCover R x hx` preserves being about the reference point. -/
theorem isAbout_normalizeCover_iff {R : Box (Fin n)} {x : Fin n → ℝ} (hx : x ∈ Box.Ioo R)
    {P : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R P) :
    IsAbout (unitBox n) 0 (normalizeCover R x hx P) ↔ IsAbout R x P := by
  have hcov' := (isLocallyRegulatedCover_normalizeCover_iff hx P).mpr hcov
  rw [isAbout_iff_coords hcov', isAbout_iff_coords hcov]
  have h0 : (0 : Fin n → ℝ) ∈ Box.Ioo (unitBox n) := mem_boxIoo_iff.mpr fun _ ↦ by simp
  simp only [h0, hx, true_and, normalizeCover_def, Finset.mem_map, Equiv.coe_toEmbedding,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun Q ↦ imp_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hinj := (normalizeCoord_strictMono hx i).injective
  simp only [normalizeBoxEquiv_lower, normalizeBoxEquiv_upper, Pi.zero_apply, unitBox_lower,
    unitBox_upper]
  rw [← normalizeCoord_center (R := R) (x := x) i, ← normalizeCoord_lower hx i,
    ← normalizeCoord_upper hx i, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]

end OrthantAndNormalization

end Papers.arxiv_2603_04693
