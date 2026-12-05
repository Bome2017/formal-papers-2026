module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin,
"Connectivity for slice-projections of connected polymatroids", arXiv:2606.22819,
https://arxiv.org/abs/2606.22819v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_22819.Defs

/-!
# Connectivity and Duality for Slice-Projections of Polymatroids (arXiv:2606.22819)

Formalization of Sections 1 and 2 of Xiaxia Guan and Xian'an Jin, *"Connectivity for
slice-projections of connected polymatroids"* (`arXiv:2606.22819`, compiled source strictly before
`\end{document}`): consecutive slice-projection connectedness for connected polymatroids, Tutte's
deletion-contraction connectivity theorem for finite matroids, slice-projection connectedness
duality under Jowett–Mo–Whittle natural duality, deletion/contraction connectedness equivalence,
and the Section 1 remark on connectedness vs. minor-duality non-commutation.

## Main declarations

- `Polymatroid.sliceProj_or_pred_connected`: for a connected polymatroid `P`, `e ∈ P.E`, and
  `j ∈ P.sliceRange e` with `P.sliceAlpha e + 1 ≤ j`, at least one of `P.sliceProj e j` and
  `P.sliceProj e (j - 1)` is connected.
- `Polymatroid.tutte_matroid_connected_delete_or_contract`: Tutte's theorem for finite connected
  matroids `M` and `e ∈ M.E`: at least one of `M ＼ {e}` and `M ／ {e}` is connected.
- `Polymatroid.dual_sliceProj_connected_iff`: for `e ∈ P.E` and `j ∈ P.dualSliceRange e`,
  `P.dual.sliceProj e j` is connected if and only if `P.sliceProj e (P.rk {e} - j)` is connected.
- `Polymatroid.contract_connected_iff_dual_delete`,
  `Polymatroid.delete_connected_iff_dual_contract`, `Polymatroid.dual_minor_connected_equiv`:
  connectedness equivalence of `P.contract {e}` with `P.dual.delete {e}` and of `P.delete {e}`
  with `P.dual.contract {e}`.
- `Polymatroid.remark_dual_connected_and_minor_duality`,
  `Polymatroid.exists_connected_contract_dual_ne_dual_delete`,
  `Polymatroid.exists_connected_proper_sliceProj_witness`,
  `Polymatroid.exists_tutte_matroid_witness`: Section 1 remark revisit and intended-domain
  non-vacuity witnesses.

## Source correspondence

In `Connectivity_for_slice-projections_of_connected_polymatroids.tex`
(in `arXiv:2606.22819`):
- `\label{I-j}` (lines 138–140, proof lines 200–332): `Polymatroid.sliceProj_or_pred_connected`
  (via private helpers `sliceProj_claim1` and `sliceProj_case1`–`sliceProj_case4`).
- `Corollary (\cite{Tutte})` (lines 143–145):
  `Polymatroid.tutte_matroid_connected_delete_or_contract`.
- `\label{dual-connected}` (lines 171–173, proof lines 335–400):
  `Polymatroid.dual_sliceProj_connected_iff` (via private helpers `dual_sliceProj_claim1`,
  `dual_sliceProj_case1`–`dual_sliceProj_case3`, and `dual_sliceProj_isOneSeparation_iff`).
- `\label{dual-equal}` (lines 177–183):
  `Polymatroid.contract_connected_iff_dual_delete`,
  `Polymatroid.delete_connected_iff_dual_contract`, `Polymatroid.dual_minor_connected_equiv`.
- Section 1 `Remark` (lines 185–187): `Polymatroid.remark_dual_connected_and_minor_duality`,
  `Polymatroid.exists_connected_contract_dual_ne_dual_delete` (revisiting
  `Polymatroid.dual_connected_iff` and `Polymatroid.exists_contract_dual_ne_dual_delete`), and
  `Polymatroid.exists_connected_proper_sliceProj_witness`.

-/

@[expose] public section

open Set
open scoped Matroid

namespace Papers.arxiv_2606_22819

open _root_.Polymatroid

/-! ### 1. Consecutive Slice-Projection Connectedness and Tutte's Corollary -/

section ConsecutiveSlice

variable {α : Type*}

private lemma sdiff_singleton_sdiff_eq (E I : Set α) (e : α) :
    (E \ {e}) \ I = E \ insert e I := by
  ext x
  simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
  tauto

private lemma insert_sdiff_insert_eq {E I : Set α} {e : α} (he : e ∈ E) (hI : I ⊆ E \ {e}) :
    insert e (E \ insert e I) = E \ I := by
  ext x
  simp only [mem_insert_iff, mem_sdiff]
  constructor
  · rintro (rfl | ⟨hxE, hnx⟩)
    · exact ⟨he, fun heI ↦ (hI heI).2 rfl⟩
    · exact ⟨hxE, fun hxI ↦ hnx (Or.inr hxI)⟩
  · rintro ⟨hxE, hnxI⟩
    by_cases hxe : x = e
    · exact Or.inl hxe
    · exact Or.inr ⟨hxE, fun h ↦ h.elim hxe hnxI⟩

private lemma sdiff_insert_sdiff_insert_eq {E I : Set α} {e : α} (hI : I ⊆ E \ {e}) :
    E \ insert e (E \ insert e I) = I := by
  ext x
  simp only [mem_sdiff, mem_insert_iff]
  constructor
  · rintro ⟨hxE, hnx⟩
    by_contra hxI
    exact hnx (Or.inr ⟨hxE, fun h ↦ h.elim (fun hxe ↦ hnx (Or.inl hxe)) hxI⟩)
  · intro hxI
    exact ⟨(hI hxI).1, fun h ↦ h.elim (fun hxe ↦ (hI hxI).2 hxe)
      fun ⟨_, hnx⟩ ↦ hnx (Or.inr hxI)⟩

private lemma sliceProj_isOneSeparation_props {P : Polymatroid α} {e : α} (he : e ∈ P.E)
    {k : ℕ} {S : Set α} (hS : IsOneSeparation (sliceProj P e k) S) :
    S ⊆ P.E \ {e} ∧ S ⊆ P.E ∧ S.Nonempty ∧ S ≠ P.E ∧ e ∉ S ∧
      insert e S ⊆ P.E ∧ (insert e S).Nonempty ∧ insert e S ≠ P.E := by
  have hSE : S ⊆ P.E \ {e} := sliceProj_ground P e k ▸ hS.subset_ground
  have heS : e ∉ S := fun h ↦ (hSE h).2 rfl
  have hSsub : S ⊆ P.E := hSE.trans sdiff_subset
  have hSne : S ≠ P.E := fun h ↦ heS (h ▸ he)
  have hins_sub : insert e S ⊆ P.E := insert_subset he hSsub
  have hins_ne : insert e S ≠ P.E := fun heq ↦ by
    apply hS.ne_ground
    rw [sliceProj_ground]
    ext x
    simp only [mem_sdiff, mem_singleton_iff]
    constructor
    · intro hx; exact ⟨hSsub hx, fun hxe ↦ heS (hxe ▸ hx)⟩
    · rintro ⟨hxE, hne⟩
      rw [← heq] at hxE
      exact hxE.resolve_left hne
  exact ⟨hSE, hSsub, hS.nonempty, hSne, heS, hins_sub, insert_nonempty e S, hins_ne⟩

private lemma sliceProj_claim1 {P : Polymatroid α} (hP : P.Connected) {e : α} (he : e ∈ P.E)
    {k : ℕ} (hk : k ∈ sliceRange P e) (hrk : (sliceProj P e k).r + k = P.r)
    {S : Set α} (hS : IsOneSeparation (sliceProj P e k) S) :
    (P.rk S + k < P.rk (insert e S) ∧ P.rk (P.E \ insert e S) + k < P.rk (P.E \ S) ∧
        P.rk S + P.rk (P.E \ insert e S) + k = P.r) ∨
      (P.rk (insert e S) < P.rk S + k ∧ P.rk (P.E \ S) < P.rk (P.E \ insert e S) + k ∧
        P.rk (insert e S) + P.rk (P.E \ S) = P.r + k) := by
  obtain ⟨hSE, hSsub, hSne, hSneq, heS, hins_sub, hins_ne, hins_neq⟩ :=
    sliceProj_isOneSeparation_props he hS
  have hconn1 : P.r < P.rk S + P.rk (P.E \ S) :=
    (connected_iff_forall_r_lt_rk_add_rk_compl P).mp hP S hSsub hSne hSneq
  have hconn2 : P.r < P.rk (insert e S) + P.rk (P.E \ insert e S) :=
    (connected_iff_forall_r_lt_rk_add_rk_compl P).mp hP (insert e S) hins_sub hins_ne hins_neq
  have hsep := hS.isSeparator.rk_add_compl
  rw [sliceProj_ground, sdiff_singleton_sdiff_eq] at hsep
  have hcompl_sub : P.E \ insert e S ⊆ P.E \ {e} := by
    rw [← sdiff_singleton_sdiff_eq]; exact sdiff_subset
  rw [sliceProj_rk_of_mem_sliceRange P hk hSE,
    sliceProj_rk_of_mem_sliceRange P hk hcompl_sub,
    insert_sdiff_insert_eq he hSE] at hsep
  have hk_le : k ≤ P.rk {e} := by
    have hb := (mem_sliceRange_iff.mp hk).2
    rwa [sliceBeta_def] at hb
  have hk_ins : k ≤ P.rk (insert e S) :=
    hk_le.trans (P.rk_mono (singleton_subset_iff.mpr (mem_insert e S)))
  have hk_compl : k ≤ P.rk (P.E \ S) :=
    hk_le.trans (P.rk_mono (singleton_subset_iff.mpr ⟨he, heS⟩))
  omega

private lemma sliceProj_case1 {P : Polymatroid α} (hP : P.Connected) {e : α} (he : e ∈ P.E)
    {I J : Set α} (hI : I ⊆ P.E \ {e}) (hJ : J ⊆ P.E \ {e}) {j : ℕ} (hj1 : 1 ≤ j)
    (hI1 : P.rk (insert e I) < P.rk I + j)
    (hI2 : P.rk (P.E \ I) < P.rk (P.E \ insert e I) + j)
    (hIeq : P.rk (insert e I) + P.rk (P.E \ I) = P.r + j)
    (hJ1 : P.rk J + (j - 1) < P.rk (insert e J))
    (hJ2 : P.rk (P.E \ insert e J) + (j - 1) < P.rk (P.E \ J))
    (hJeq : P.rk J + P.rk (P.E \ insert e J) + (j - 1) = P.r) : False := by
  have heI : e ∉ I := fun h ↦ (hI h).2 rfl
  have heJ : e ∉ J := fun h ↦ (hJ h).2 rfl
  have hUnionNe : insert e (I ∪ J) ≠ P.E := by
    intro heq
    have hsub1 : P.E \ insert e I ⊆ (P.E \ I) ∩ J := fun x ⟨hxE, hnx⟩ ↦ by
      have hne : x ≠ e := fun h ↦ hnx (Or.inl h)
      have hnxI : x ∉ I := fun h ↦ hnx (Or.inr h)
      have hxU : x ∈ insert e (I ∪ J) := heq ▸ hxE
      have hxJ : x ∈ J := by
        rcases hxU with rfl | (hxI | hxJ)
        · exact False.elim (hne rfl)
        · exact False.elim (hnxI hxI)
        · exact hxJ
      exact ⟨⟨hxE, hnxI⟩, hxJ⟩
    have hsub2 : insert e J ⊆ (P.E \ I) ∪ J := fun x hx ↦
      hx.elim (fun hxe ↦ Or.inl ⟨hxe ▸ he, hxe ▸ heI⟩) Or.inr
    have hsubm := P.rk_submod (P.E \ I) J
    have hm1 := P.rk_mono hsub1
    have hm2 := P.rk_mono hsub2
    omega
  have hInterNe : (I ∩ J).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub1 : I ⊆ insert e I ∩ (P.E \ insert e J) := fun x hxI ↦ by
      have hxJ : x ∉ J := fun h ↦ notMem_empty x (hemp ▸ ⟨hxI, h⟩)
      exact ⟨Or.inr hxI, (hI hxI).1, fun h ↦ h.elim (hI hxI).2 hxJ⟩
    have hsub2 : P.E \ J ⊆ insert e I ∪ (P.E \ insert e J) := fun x ⟨hxE, hnxJ⟩ ↦ by
      by_cases hxe : x = e
      · exact Or.inl (Or.inl hxe)
      · exact Or.inr ⟨hxE, fun h ↦ h.elim hxe hnxJ⟩
    have hsubm := P.rk_submod (insert e I) (P.E \ insert e J)
    have hm1 := P.rk_mono hsub1
    have hm2 := P.rk_mono hsub2
    omega
  have hUnionSub : insert e (I ∪ J) ⊆ P.E :=
    insert_subset he (union_subset (hI.trans sdiff_subset) (hJ.trans sdiff_subset))
  have hInterSub : I ∩ J ⊆ P.E := inter_subset_left.trans (hI.trans sdiff_subset)
  have hInterNeq : I ∩ J ≠ P.E := fun h ↦ heI (h ▸ he).1
  have hconn1 : P.r < P.rk (insert e (I ∪ J)) + P.rk (P.E \ insert e (I ∪ J)) :=
    (connected_iff_forall_r_lt_rk_add_rk_compl P).mp hP _ hUnionSub
      (insert_nonempty e (I ∪ J)) hUnionNe
  have hconn2 : P.r < P.rk (I ∩ J) + P.rk (P.E \ (I ∩ J)) :=
    (connected_iff_forall_r_lt_rk_add_rk_compl P).mp hP _ hInterSub hInterNe hInterNeq
  have hsubm1 := P.rk_submod (insert e I) J
  have hi1 : insert e I ∩ J = I ∩ J := insert_inter_of_notMem heJ
  have hu1 : insert e I ∪ J = insert e (I ∪ J) := by
    ext x; simp only [mem_union, mem_insert_iff]; tauto
  rw [hi1, hu1] at hsubm1
  have hsubm2 := P.rk_submod (P.E \ I) (P.E \ insert e J)
  have hi2 : (P.E \ I) ∩ (P.E \ insert e J) = P.E \ insert e (I ∪ J) := by
    ext x; simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_union]; tauto
  have hu2 : (P.E \ I) ∪ (P.E \ insert e J) = P.E \ (I ∩ J) := by
    ext x; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_inter_iff]
    constructor
    · rintro (⟨hxE, hnxI⟩ | ⟨hxE, hnx⟩)
      · exact ⟨hxE, fun h ↦ hnxI h.1⟩
      · exact ⟨hxE, fun h ↦ hnx (Or.inr h.2)⟩
    · rintro ⟨hxE, hnx⟩
      by_cases hxe : x = e
      · exact Or.inl ⟨hxE, hxe ▸ heI⟩
      · by_cases hxI : x ∈ I
        · exact Or.inr ⟨hxE, fun h ↦ h.elim hxe fun hxJ ↦ hnx ⟨hxI, hxJ⟩⟩
        · exact Or.inl ⟨hxE, hxI⟩
  rw [hi2, hu2] at hsubm2
  omega

private lemma sliceProj_case2 {P : Polymatroid α} {e : α} (he : e ∈ P.E)
    {I J : Set α} (hI : I ⊆ P.E \ {e}) (hJ : J ⊆ P.E \ {e}) {j : ℕ}
    (hj1 : 1 ≤ j) (hj_le : j ≤ P.rk {e})
    (hIeq : P.rk (insert e I) + P.rk (P.E \ I) = P.r + j)
    (hJeq : P.rk (insert e J) + P.rk (P.E \ J) = P.r + (j - 1)) : False := by
  have hsubm1 := P.rk_submod (insert e I) (insert e J)
  have hsubm2 := P.rk_submod (P.E \ I) (P.E \ J)
  have hi1 : insert e I ∩ insert e J = insert e (I ∩ J) := (insert_inter_distrib e I J).symm
  have hu1 : insert e I ∪ insert e J = insert e (I ∪ J) := by
    ext x; simp only [mem_union, mem_insert_iff]; tauto
  have hi2 : (P.E \ I) ∩ (P.E \ J) = P.E \ (I ∪ J) := by
    ext x; simp only [mem_inter_iff, mem_sdiff, mem_union]; tauto
  have hu2 : (P.E \ I) ∪ (P.E \ J) = P.E \ (I ∩ J) := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  rw [hi1, hu1] at hsubm1
  rw [hi2, hu2] at hsubm2
  have hsub_u := P.rk_submod (insert e (I ∪ J)) (P.E \ (I ∪ J))
  have hi_u : insert e (I ∪ J) ∩ (P.E \ (I ∪ J)) = {e} := by
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | (hxI | hxJ), _, hnx⟩
      · rfl
      · exact False.elim (hnx (Or.inl hxI))
      · exact False.elim (hnx (Or.inr hxJ))
    · rintro rfl
      exact ⟨Or.inl rfl, he, fun h ↦ h.elim (fun hI' ↦ (hI hI').2 rfl) fun hJ' ↦ (hJ hJ').2 rfl⟩
  have hu_u : insert e (I ∪ J) ∪ (P.E \ (I ∪ J)) = P.E := by
    ext x; simp only [mem_union, mem_insert_iff, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hx.elim (fun hxe ↦ hxe ▸ he)
        (fun hU ↦ hU.elim (fun hxI ↦ (hI hxI).1) fun hxJ ↦ (hJ hxJ).1)) And.left,
      fun hxE ↦ (em (x ∈ I ∪ J)).elim (Or.inl ∘ Or.inr) fun hnx ↦ Or.inr ⟨hxE, hnx⟩⟩
  rw [hi_u, hu_u, rk_ground] at hsub_u
  have hsub_i := P.rk_submod (insert e (I ∩ J)) (P.E \ (I ∩ J))
  have hi_i : insert e (I ∩ J) ∩ (P.E \ (I ∩ J)) = {e} := by
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hxIJ, _, hnx⟩
      · rfl
      · exact False.elim (hnx hxIJ)
    · rintro rfl
      exact ⟨Or.inl rfl, he, fun h ↦ (hI h.1).2 rfl⟩
  have hu_i : insert e (I ∩ J) ∪ (P.E \ (I ∩ J)) = P.E := by
    ext x; simp only [mem_union, mem_insert_iff, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hx.elim (fun hxe ↦ hxe ▸ he)
        (fun hIJ ↦ (hI hIJ.1).1)) And.left,
      fun hxE ↦ (em (x ∈ I ∩ J)).elim (Or.inl ∘ Or.inr) fun hnx ↦ Or.inr ⟨hxE, hnx⟩⟩
  rw [hi_i, hu_i, rk_ground] at hsub_i
  omega

private lemma sliceProj_case3 {P : Polymatroid α} {e : α}
    {I J : Set α} (hI : I ⊆ P.E \ {e}) (hJ : J ⊆ P.E \ {e}) {j : ℕ}
    (hj1 : 1 ≤ j) (hge : sliceAlpha P e + 1 ≤ j)
    (hIeq : P.rk I + P.rk (P.E \ insert e I) + j = P.r)
    (hJeq : P.rk J + P.rk (P.E \ insert e J) + (j - 1) = P.r) : False := by
  have hsubm1 := P.rk_submod I J
  have hsubm2 := P.rk_submod (P.E \ insert e I) (P.E \ insert e J)
  have hi2 : (P.E \ insert e I) ∩ (P.E \ insert e J) = P.E \ insert e (I ∪ J) := by
    ext x; simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_union]; tauto
  have hu2 : (P.E \ insert e I) ∪ (P.E \ insert e J) = P.E \ insert e (I ∩ J) := by
    ext x; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_inter_iff]; tauto
  rw [hi2, hu2] at hsubm2
  have hcov_u : (I ∪ J) ∪ (P.E \ insert e (I ∪ J)) = P.E \ {e} := by
    ext x; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ((hxI | hxJ) | ⟨hxE, hnx⟩)
      · exact hI hxI
      · exact hJ hxJ
      · exact ⟨hxE, fun hxe ↦ hnx (Or.inl hxe)⟩
    · rintro ⟨hxE, hxe⟩
      exact (em (x ∈ I ∪ J)).elim Or.inl fun hnx ↦ Or.inr ⟨hxE, fun h ↦ h.elim hxe hnx⟩
  have hcov_i : (I ∩ J) ∪ (P.E \ insert e (I ∩ J)) = P.E \ {e} := by
    ext x; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro (⟨hxI, _⟩ | ⟨hxE, hnx⟩)
      · exact hI hxI
      · exact ⟨hxE, fun hxe ↦ hnx (Or.inl hxe)⟩
    · rintro ⟨hxE, hxe⟩
      exact (em (x ∈ I ∩ J)).elim Or.inl fun hnx ↦ Or.inr ⟨hxE, fun h ↦ h.elim hxe hnx⟩
  have hu_le1 : P.rk (P.E \ {e}) ≤ P.rk (I ∪ J) + P.rk (P.E \ insert e (I ∪ J)) := by
    rw [← hcov_u]; exact P.rk_union_le_add _ _
  have hu_le2 : P.rk (P.E \ {e}) ≤ P.rk (I ∩ J) + P.rk (P.E \ insert e (I ∩ J)) := by
    rw [← hcov_i]; exact P.rk_union_le_add _ _
  have hadd := sliceAlpha_add_rk_sdiff P e
  omega

private lemma sliceProj_case4 {P : Polymatroid α} {e : α} (he : e ∈ P.E)
    {I J : Set α} (hI : I ⊆ P.E \ {e}) (hJ : J ⊆ P.E \ {e}) {j : ℕ} (hj1 : 1 ≤ j)
    (hIeq : P.rk I + P.rk (P.E \ insert e I) + j = P.r)
    (hJeq : P.rk (insert e J) + P.rk (P.E \ J) = P.r + (j - 1)) : False := by
  have heI : e ∉ I := fun h ↦ (hI h).2 rfl
  have heJ : e ∉ J := fun h ↦ (hJ h).2 rfl
  have hsubm1 := P.rk_submod I (insert e J)
  have hi1 : I ∩ insert e J = I ∩ J := inter_insert_of_notMem heI
  have hu1 : I ∪ insert e J = insert e (I ∪ J) := by
    ext x; simp only [mem_union, mem_insert_iff]; tauto
  rw [hi1, hu1] at hsubm1
  have hsubm2 := P.rk_submod (P.E \ insert e I) (P.E \ J)
  have hi2 : (P.E \ insert e I) ∩ (P.E \ J) = P.E \ insert e (I ∪ J) := by
    ext x; simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_union]; tauto
  have hu2 : (P.E \ insert e I) ∪ (P.E \ J) = P.E \ (I ∩ J) := by
    ext x; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_inter_iff]
    constructor
    · rintro (⟨hxE, hnx⟩ | ⟨hxE, hnxJ⟩)
      · exact ⟨hxE, fun h ↦ hnx (Or.inr h.1)⟩
      · exact ⟨hxE, fun h ↦ hnxJ h.2⟩
    · rintro ⟨hxE, hnx⟩
      by_cases hxe : x = e
      · exact Or.inr ⟨hxE, hxe ▸ heJ⟩
      · by_cases hxI : x ∈ I
        · exact Or.inr ⟨hxE, fun hxJ ↦ hnx ⟨hxI, hxJ⟩⟩
        · exact Or.inl ⟨hxE, fun h ↦ h.elim hxe hxI⟩
  rw [hi2, hu2] at hsubm2
  have hcov_u : insert e (I ∪ J) ∪ (P.E \ insert e (I ∪ J)) = P.E := by
    ext x; simp only [mem_union, mem_insert_iff, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hx.elim (fun hxe ↦ hxe ▸ he)
        (fun hU ↦ hU.elim (fun hxI ↦ (hI hxI).1) fun hxJ ↦ (hJ hxJ).1)) And.left,
      fun hxE ↦ (em (x ∈ insert e (I ∪ J))).elim Or.inl fun hnx ↦ Or.inr ⟨hxE, hnx⟩⟩
  have hcov_i : (I ∩ J) ∪ (P.E \ (I ∩ J)) = P.E := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ (hI hx.1).1) And.left,
      fun hxE ↦ (em (x ∈ I ∩ J)).elim Or.inl fun hnx ↦ Or.inr ⟨hxE, hnx⟩⟩
  have hr1 := P.rk_union_le_add (insert e (I ∪ J)) (P.E \ insert e (I ∪ J))
  rw [hcov_u, rk_ground] at hr1
  have hr2 := P.rk_union_le_add (I ∩ J) (P.E \ (I ∩ J))
  rw [hcov_i, rk_ground] at hr2
  omega

/-- For any connected polymatroid `P`, `e ∈ P.E`, and slice index `j ∈ P.sliceRange e` with
`P.sliceAlpha e + 1 ≤ j`, at least one of the consecutive slice-projections `P.sliceProj e j` and
`P.sliceProj e (j - 1)` is connected. -/
theorem sliceProj_or_pred_connected (P : Polymatroid α) (hP : P.Connected)
    {e : α} (he : e ∈ P.E) {j : ℕ} (hj : j ∈ sliceRange P e)
    (hge : sliceAlpha P e + 1 ≤ j) :
    (sliceProj P e j).Connected ∨ (sliceProj P e (j - 1)).Connected := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnot_j, hnot_pred⟩ := hnot
  obtain ⟨I, hI⟩ := (not_connected_iff_exists_isOneSeparation (sliceProj P e j)).mp hnot_j
  obtain ⟨J, hJ⟩ := (not_connected_iff_exists_isOneSeparation (sliceProj P e (j - 1))).mp hnot_pred
  have hlt : sliceAlpha P e < j := by omega
  have hj_pred : j - 1 ∈ sliceRange P e := by
    have hb := (mem_sliceRange_iff.mp hj).2
    exact mem_sliceRange_iff.mpr ⟨by omega, by omega⟩
  have ⟨hrj, hrpred⟩ := sliceProj_r_of_sliceAlpha_lt P he hj hlt
  have hj_le : j ≤ P.rk {e} := by
    have hb := (mem_sliceRange_iff.mp hj).2
    rwa [sliceBeta_def] at hb
  have hIsub : I ⊆ P.E \ {e} := sliceProj_ground P e j ▸ hI.subset_ground
  have hJsub : J ⊆ P.E \ {e} := sliceProj_ground P e (j - 1) ▸ hJ.subset_ground
  have hj1 : 1 ≤ j := by omega
  rcases sliceProj_claim1 hP he hj hrj hI with
      ⟨_, _, hIeq⟩ | ⟨hI1, hI2, hIeq⟩ <;>
    rcases sliceProj_claim1 hP he hj_pred hrpred hJ with
      ⟨hJ1, hJ2, hJeq⟩ | ⟨_, _, hJeq⟩
  · exact sliceProj_case3 hIsub hJsub hj1 hge hIeq hJeq
  · exact sliceProj_case4 he hIsub hJsub hj1 hIeq hJeq
  · exact sliceProj_case1 hP he hIsub hJsub hj1 hI1 hI2 hIeq hJ1 hJ2 hJeq
  · exact sliceProj_case2 he hIsub hJsub hj1 hj_le hIeq hJeq

/-- Tutte's theorem on connectivity of single-element minors: for any finite connected matroid `M`
and `e ∈ M.E`, at least one of `M ＼ {e}` and `M ／ {e}` is connected. -/
theorem tutte_matroid_connected_delete_or_contract (M : Matroid α) [M.Finite]
    (hM : M.Connected) {e : α} (he : e ∈ M.E) :
    (M ＼ {e}).Connected ∨ (M ／ {e}).Connected := by
  by_cases hcard : M.E.ncard ≤ 1
  · left
    refine Matroid.connected_of_subsingleton_ground ?_
    have hss : M.E.Subsingleton := fun _ hx _ hy ↦
      (Set.ncard_le_one_iff M.ground_finite).mp hcard hx hy
    exact hss.anti (by rw [Matroid.delete_ground]; exact sdiff_subset)
  · have htwo : 2 ≤ M.E.ncard := by omega
    have hconn : (ofMatroid M).Connected := (ofMatroid_connected_iff M).mpr hM
    have ha := ofMatroid_sliceAlpha_eq_zero_of_connected hM htwo he
    have hb := ofMatroid_sliceBeta_eq_one_of_connected hM htwo he
    have h1mem : 1 ∈ sliceRange (ofMatroid M) e := mem_sliceRange_iff.mpr ⟨by omega, by omega⟩
    have hge : sliceAlpha (ofMatroid M) e + 1 ≤ 1 := by omega
    have hdisj := sliceProj_or_pred_connected (ofMatroid M) hconn he h1mem hge
    have hbeta : sliceProj (ofMatroid M) e 1 = ofMatroid (M ／ {e}) := by
      rw [← hb, sliceProj_sliceBeta, ofMatroid_contract]
    have halpha : sliceProj (ofMatroid M) e (1 - 1) = ofMatroid (M ＼ {e}) := by
      rw [show (1 - 1 : ℕ) = sliceAlpha (ofMatroid M) e by omega,
        sliceProj_sliceAlpha, ofMatroid_delete]
    rw [hbeta, halpha, ofMatroid_connected_iff, ofMatroid_connected_iff] at hdisj
    exact hdisj.symm

end ConsecutiveSlice

/-! ### 2. Duality for Slice-Projections and Single-Element Minors -/

section DualSliceProj

variable {α : Type*}

private lemma dual_sliceProj_dual_sums (P : Polymatroid α) {e : α} (he : e ∈ P.E)
    {I : Set α} (hI : I ⊆ P.E \ {e}) :
    ∃ sI sC : ℕ,
      P.dual.rk I + P.r = P.rk (P.E \ I) + sI ∧
      P.dual.rk (insert e I) + P.r = P.rk (P.E \ insert e I) + P.rk {e} + sI ∧
      P.dual.rk (P.E \ insert e I) + P.r = P.rk (insert e I) + sC ∧
      P.dual.rk (P.E \ I) + P.r = P.rk I + P.rk {e} + sC ∧
      P.dual.r + P.r = P.rk {e} + sI + sC := by
  classical
  have hIE : I ⊆ P.E := hI.trans sdiff_subset
  have hinsE : insert e I ⊆ P.E := insert_subset he hIE
  have hCE : P.E \ insert e I ⊆ P.E := sdiff_subset
  have hC'E : P.E \ I ⊆ P.E := sdiff_subset
  have heI : e ∉ I := fun h ↦ (hI h).2 rfl
  let finI := (P.finite_ground.subset hIE).toFinset
  let finC := (P.finite_ground.subset hCE).toFinset
  let finIns := (P.finite_ground.subset hinsE).toFinset
  let finC' := (P.finite_ground.subset hC'E).toFinset
  have hfinIns : finIns = insert e finI := by
    ext x
    simp only [finIns, finI, Finite.mem_toFinset, Finset.mem_insert, mem_insert_iff]
  have hfinC' : finC' = insert e finC := by
    ext x
    simp only [finC', finC, Finite.mem_toFinset, Finset.mem_insert, mem_sdiff, mem_insert_iff]
    constructor
    · rintro ⟨hxE, hnxI⟩
      by_cases hxe : x = e
      · exact Or.inl hxe
      · exact Or.inr ⟨hxE, fun h ↦ h.elim hxe hnxI⟩
    · rintro (rfl | ⟨hxE, hnx⟩)
      · exact ⟨he, heI⟩
      · exact ⟨hxE, fun hxI ↦ hnx (Or.inr hxI)⟩
  have he_not_finI : e ∉ finI := by simp [finI, heI]
  have he_not_finC : e ∉ finC := by simp [finC]
  have hfinE : P.finite_ground.toFinset = insert e (finI ∪ finC) := by
    ext x
    simp only [finI, finC, Finite.mem_toFinset, Finset.mem_insert, Finset.mem_union,
      mem_sdiff, mem_insert_iff]
    constructor
    · intro hxE
      by_cases hxe : x = e
      · exact Or.inl hxe
      · by_cases hxI : x ∈ I
        · exact Or.inr (Or.inl hxI)
        · exact Or.inr (Or.inr ⟨hxE, fun h ↦ h.elim hxe hxI⟩)
    · rintro (rfl | (hxI | ⟨hxE, _⟩))
      · exact he
      · exact hIE hxI
      · exact hxE
  have he_not_union : e ∉ finI ∪ finC := by
    rw [Finset.mem_union]; push Not; exact ⟨he_not_finI, he_not_finC⟩
  have hdisj : Disjoint finI finC := by
    rw [Finset.disjoint_left]
    intro x hxI hxC
    rw [Finite.mem_toFinset] at hxI hxC
    exact hxC.2 (Or.inr hxI)
  have hsum_ins : ∑ i ∈ finIns, P.rk {i} = P.rk {e} + ∑ i ∈ finI, P.rk {i} := by
    rw [hfinIns, Finset.sum_insert he_not_finI]
  have hsum_C' : ∑ i ∈ finC', P.rk {i} = P.rk {e} + ∑ i ∈ finC, P.rk {i} := by
    rw [hfinC', Finset.sum_insert he_not_finC]
  have hsum_E : ∑ i ∈ P.finite_ground.toFinset, P.rk {i} =
      P.rk {e} + ∑ i ∈ finI, P.rk {i} + ∑ i ∈ finC, P.rk {i} := by
    rw [hfinE, Finset.sum_insert he_not_union, Finset.sum_union hdisj, add_assoc]
  have h1 := P.dual_rk_add_r hIE
  have h2 := P.dual_rk_add_r hinsE
  have h3 := P.dual_rk_add_r hCE
  have h4 := P.dual_rk_add_r hC'E
  have h5 := P.dual_r_add_r
  have hcc1 : P.E \ (P.E \ insert e I) = insert e I := sdiff_sdiff_cancel_left hinsE
  have hcc2 : P.E \ (P.E \ I) = I := sdiff_sdiff_cancel_left hIE
  change P.dual.rk I + P.r = P.rk (P.E \ I) + ∑ i ∈ finI, P.rk {i} at h1
  change P.dual.rk (insert e I) + P.r = P.rk (P.E \ insert e I) + ∑ i ∈ finIns, P.rk {i} at h2
  change P.dual.rk (P.E \ insert e I) + P.r =
    P.rk (P.E \ (P.E \ insert e I)) + ∑ i ∈ finC, P.rk {i} at h3
  change P.dual.rk (P.E \ I) + P.r = P.rk (P.E \ (P.E \ I)) + ∑ i ∈ finC', P.rk {i} at h4
  rw [hsum_ins] at h2
  rw [hcc1] at h3
  rw [hcc2, hsum_C'] at h4
  rw [hsum_E] at h5
  exact ⟨∑ i ∈ finI, P.rk {i}, ∑ i ∈ finC, P.rk {i},
    by omega, by omega, by omega, by omega, by omega⟩

private lemma dual_sliceProj_claim1 (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e}) :
    P.dual.rk I + j > P.dual.rk (insert e I) ↔
      P.rk (P.E \ insert e I) + (P.rk {e} - j) < P.rk (P.E \ I) := by
  have hj_le := le_rk_singleton_of_mem_dualSliceRange P he hj
  obtain ⟨sI, _, h1, h2, _, _, _⟩ := dual_sliceProj_dual_sums P he hI
  change P.dual.rk (insert e I) < P.dual.rk I + j ↔
    P.rk (P.E \ insert e I) + (P.rk {e} - j) < P.rk (P.E \ I)
  omega

private lemma dual_sliceProj_claim1_compl (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e}) :
    P.dual.rk (P.E \ insert e I) + j > P.dual.rk (P.E \ I) ↔
      P.rk I + (P.rk {e} - j) < P.rk (insert e I) := by
  have hcompl_sub : P.E \ insert e I ⊆ P.E \ {e} := by
    rw [← sdiff_singleton_sdiff_eq]; exact sdiff_subset
  have hcl := dual_sliceProj_claim1 P he hj hcompl_sub
  rwa [sdiff_insert_sdiff_insert_eq hI, insert_sdiff_insert_eq he hI,
    sdiff_sdiff_cancel_left (insert_subset he (hI.trans sdiff_subset))] at hcl

private lemma dual_sliceProj_bounds (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e}) :
    j ≤ P.rk {e} ∧ j ≤ P.dual.r ∧ P.rk {e} - j ≤ P.r ∧
      j ≤ P.dual.rk (insert e I) ∧ j ≤ P.dual.rk (P.E \ I) ∧
      P.rk {e} - j ≤ P.rk (insert e I) ∧ P.rk {e} - j ≤ P.rk (P.E \ I) := by
  have heI : e ∉ I := fun h ↦ (hI h).2 rfl
  have hj_le : j ≤ P.rk {e} := le_rk_singleton_of_mem_dualSliceRange P he hj
  have hj_dual_le : j ≤ P.dual.rk {e} := by
    have hb := (mem_dualSliceRange_iff.mp hj).2
    rwa [dualSliceBeta_def, sliceBeta_def] at hb
  have h1 : j ≤ P.dual.rk (insert e I) :=
    hj_dual_le.trans (P.dual.rk_mono (singleton_subset_iff.mpr (mem_insert e I)))
  have h2 : j ≤ P.dual.rk (P.E \ I) :=
    hj_dual_le.trans (P.dual.rk_mono (singleton_subset_iff.mpr ⟨he, heI⟩))
  have h3 : j ≤ P.dual.r := hj_dual_le.trans (P.dual.rk_le_r {e})
  have h4 : P.rk {e} - j ≤ P.rk (insert e I) :=
    (Nat.sub_le _ _).trans (P.rk_mono (singleton_subset_iff.mpr (mem_insert e I)))
  have h5 : P.rk {e} - j ≤ P.rk (P.E \ I) :=
    (Nat.sub_le _ _).trans (P.rk_mono (singleton_subset_iff.mpr ⟨he, heI⟩))
  have h6 : P.rk {e} - j ≤ P.r := (Nat.sub_le _ _).trans (P.rk_le_r {e})
  exact ⟨hj_le, h3, h6, h1, h2, h4, h5⟩

private lemma dual_sliceProj_rk_equations (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e}) :
    (sliceProj P.dual e j).rk I = min (P.dual.rk I) (P.dual.rk (insert e I) - j) ∧
      (sliceProj P.dual e j).rk (P.E \ insert e I) =
        min (P.dual.rk (P.E \ insert e I)) (P.dual.rk (P.E \ I) - j) ∧
      (sliceProj P e (P.rk {e} - j)).rk I = min (P.rk I) (P.rk (insert e I) - (P.rk {e} - j)) ∧
      (sliceProj P e (P.rk {e} - j)).rk (P.E \ insert e I) =
        min (P.rk (P.E \ insert e I)) (P.rk (P.E \ I) - (P.rk {e} - j)) ∧
      (sliceProj P.dual e j).r + j = P.dual.r ∧
      (sliceProj P e (P.rk {e} - j)).r + (P.rk {e} - j) = P.r := by
  have hj_dual : j ∈ sliceRange P.dual e := hj
  have hj_primal : P.rk {e} - j ∈ sliceRange P e := rk_singleton_sub_mem_sliceRange P he hj
  have hcompl_sub : P.E \ insert e I ⊆ P.E \ {e} := by
    rw [← sdiff_singleton_sdiff_eq]; exact sdiff_subset
  have hI_dual : I ⊆ P.dual.E \ {e} := by rw [dual_ground]; exact hI
  have hcompl_dual : P.E \ insert e I ⊆ P.dual.E \ {e} := by
    rw [dual_ground]; exact hcompl_sub
  refine ⟨sliceProj_rk_of_mem_sliceRange P.dual hj_dual hI_dual, ?_,
    sliceProj_rk_of_mem_sliceRange P hj_primal hI, ?_,
    sliceProj_r_add_of_mem_sliceRange P.dual hj_dual,
    sliceProj_r_add_of_mem_sliceRange P hj_primal⟩
  · have h := sliceProj_rk_of_mem_sliceRange P.dual hj_dual hcompl_dual
    rwa [insert_sdiff_insert_eq he hI] at h
  · have h := sliceProj_rk_of_mem_sliceRange P hj_primal hcompl_sub
    rwa [insert_sdiff_insert_eq he hI] at h

private lemma dual_sliceProj_case1 (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e})
    (h1 : P.dual.rk I + j ≤ P.dual.rk (insert e I))
    (h2 : P.dual.rk (P.E \ insert e I) + j ≤ P.dual.rk (P.E \ I)) :
    (sliceProj P.dual e j).rk I + (sliceProj P.dual e j).rk (P.E \ insert e I) =
        (sliceProj P.dual e j).r ↔
      (sliceProj P e (P.rk {e} - j)).rk I +
          (sliceProj P e (P.rk {e} - j)).rk (P.E \ insert e I) =
        (sliceProj P e (P.rk {e} - j)).r := by
  obtain ⟨_, _, _, _, _, _, _⟩ := dual_sliceProj_bounds P he hj hI
  obtain ⟨_, _, hd1, _, hd3, _, hd5⟩ := dual_sliceProj_dual_sums P he hI
  have hc1 := (dual_sliceProj_claim1 P he hj hI).not.mp (by omega)
  have hc2 := (dual_sliceProj_claim1_compl P he hj hI).not.mp (by omega)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := dual_sliceProj_rk_equations P he hj hI
  rw [e1, e2, e3, e4]
  omega

private lemma dual_sliceProj_case2 (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e})
    (h1 : P.dual.rk (insert e I) < P.dual.rk I + j)
    (h2 : P.dual.rk (P.E \ insert e I) + j ≤ P.dual.rk (P.E \ I)) :
    (sliceProj P.dual e j).rk I + (sliceProj P.dual e j).rk (P.E \ insert e I) =
        (sliceProj P.dual e j).r ↔
      (sliceProj P e (P.rk {e} - j)).rk I +
          (sliceProj P e (P.rk {e} - j)).rk (P.E \ insert e I) =
        (sliceProj P e (P.rk {e} - j)).r := by
  obtain ⟨_, _, _, _, _, _, _⟩ := dual_sliceProj_bounds P he hj hI
  obtain ⟨_, _, _, hd2, hd3, _, hd5⟩ := dual_sliceProj_dual_sums P he hI
  have hc1 := (dual_sliceProj_claim1 P he hj hI).mp h1
  have hc2 := (dual_sliceProj_claim1_compl P he hj hI).not.mp (by omega)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := dual_sliceProj_rk_equations P he hj hI
  rw [e1, e2, e3, e4]
  omega

private lemma dual_sliceProj_case3 (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e})
    (h1 : P.dual.rk (insert e I) < P.dual.rk I + j)
    (h2 : P.dual.rk (P.E \ I) < P.dual.rk (P.E \ insert e I) + j) :
    (sliceProj P.dual e j).rk I + (sliceProj P.dual e j).rk (P.E \ insert e I) =
        (sliceProj P.dual e j).r ↔
      (sliceProj P e (P.rk {e} - j)).rk I +
          (sliceProj P e (P.rk {e} - j)).rk (P.E \ insert e I) =
        (sliceProj P e (P.rk {e} - j)).r := by
  obtain ⟨_, _, _, _, _, _, _⟩ := dual_sliceProj_bounds P he hj hI
  obtain ⟨_, _, _, hd2, _, hd4, hd5⟩ := dual_sliceProj_dual_sums P he hI
  have hc1 := (dual_sliceProj_claim1 P he hj hI).mp h1
  have hc2 := (dual_sliceProj_claim1_compl P he hj hI).mp h2
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := dual_sliceProj_rk_equations P he hj hI
  rw [e1, e2, e3, e4]
  omega

private lemma isOneSeparation_compl_iff {Q : Polymatroid α} {I : Set α} (hI : I ⊆ Q.E) :
    IsOneSeparation Q I ↔ IsOneSeparation Q (Q.E \ I) :=
  ⟨IsOneSeparation.compl, fun h ↦ by
    have heq : Q.E \ (Q.E \ I) = I := sdiff_sdiff_cancel_left hI
    exact heq ▸ h.compl⟩

private lemma dual_sliceProj_isOneSeparation_of_cases (P : Polymatroid α) {e : α} (he : e ∈ P.E)
    {j : ℕ} (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e})
    (hcases : (P.dual.rk I + j ≤ P.dual.rk (insert e I) ∧
        P.dual.rk (P.E \ insert e I) + j ≤ P.dual.rk (P.E \ I)) ∨
      (P.dual.rk (insert e I) < P.dual.rk I + j ∧
        P.dual.rk (P.E \ insert e I) + j ≤ P.dual.rk (P.E \ I)) ∨
      (P.dual.rk (insert e I) < P.dual.rk I + j ∧
        P.dual.rk (P.E \ I) < P.dual.rk (P.E \ insert e I) + j)) :
    IsOneSeparation (sliceProj P.dual e j) I ↔
      IsOneSeparation (sliceProj P e (P.rk {e} - j)) I := by
  have hrk : (sliceProj P.dual e j).rk I + (sliceProj P.dual e j).rk (P.E \ insert e I) =
        (sliceProj P.dual e j).r ↔
      (sliceProj P e (P.rk {e} - j)).rk I +
          (sliceProj P e (P.rk {e} - j)).rk (P.E \ insert e I) =
        (sliceProj P e (P.rk {e} - j)).r := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact dual_sliceProj_case1 P he hj hI h1 h2
    · exact dual_sliceProj_case2 P he hj hI h1 h2
    · exact dual_sliceProj_case3 P he hj hI h1 h2
  have hEd : (sliceProj P.dual e j).E = P.E \ {e} := by rw [sliceProj_ground, dual_ground]
  have hEp : (sliceProj P e (P.rk {e} - j)).E = P.E \ {e} := sliceProj_ground P e _
  simp only [isOneSeparation_def, isSeparator_def, hEd, hEp, sdiff_singleton_sdiff_eq]
  rw [hrk]

private lemma dual_sliceProj_isOneSeparation_iff (P : Polymatroid α) {e : α} (he : e ∈ P.E)
    {j : ℕ} (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e}) :
    IsOneSeparation (sliceProj P.dual e j) I ↔
      IsOneSeparation (sliceProj P e (P.rk {e} - j)) I := by
  by_cases h1 : P.dual.rk (insert e I) < P.dual.rk I + j <;>
    by_cases h2 : P.dual.rk (P.E \ I) < P.dual.rk (P.E \ insert e I) + j
  · exact dual_sliceProj_isOneSeparation_of_cases P he hj hI (Or.inr (Or.inr ⟨h1, h2⟩))
  · exact dual_sliceProj_isOneSeparation_of_cases P he hj hI
      (Or.inr (Or.inl ⟨h1, Nat.le_of_not_lt h2⟩))
  · have hId : I ⊆ (sliceProj P.dual e j).E := by rw [sliceProj_ground, dual_ground]; exact hI
    have hIp : I ⊆ (sliceProj P e (P.rk {e} - j)).E := by rw [sliceProj_ground]; exact hI
    rw [isOneSeparation_compl_iff hId, isOneSeparation_compl_iff hIp,
      sliceProj_ground, dual_ground, sliceProj_ground, sdiff_singleton_sdiff_eq]
    have hcompl_sub : P.E \ insert e I ⊆ P.E \ {e} := by
      rw [← sdiff_singleton_sdiff_eq]; exact sdiff_subset
    have h1' : P.dual.rk (insert e (P.E \ insert e I)) < P.dual.rk (P.E \ insert e I) + j := by
      rw [insert_sdiff_insert_eq he hI]; exact h2
    have h2' : P.dual.rk (P.E \ insert e (P.E \ insert e I)) + j ≤
        P.dual.rk (P.E \ (P.E \ insert e I)) := by
      rw [sdiff_insert_sdiff_insert_eq hI,
        sdiff_sdiff_cancel_left (insert_subset he (hI.trans sdiff_subset))]
      exact Nat.le_of_not_lt h1
    exact dual_sliceProj_isOneSeparation_of_cases P he hj hcompl_sub
      (Or.inr (Or.inl ⟨h1', h2'⟩))
  · exact dual_sliceProj_isOneSeparation_of_cases P he hj hI
      (Or.inl ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt h2⟩)

/-- Slice-projection connectedness duality: for any polymatroid `P`, `e ∈ P.E`, and
`j ∈ dualSliceRange P e`, `sliceProj P.dual e j` is connected if and only if
`sliceProj P e (P.rk {e} - j)` is connected. -/
theorem dual_sliceProj_connected_iff (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) :
    (sliceProj P.dual e j).Connected ↔ (sliceProj P e (P.rk {e} - j)).Connected := by
  rw [← not_iff_not, not_connected_iff_exists_isOneSeparation,
    not_connected_iff_exists_isOneSeparation]
  constructor
  · rintro ⟨I, hI⟩
    have hIsub : I ⊆ P.E \ {e} := by
      have h := hI.subset_ground; rwa [sliceProj_ground, dual_ground] at h
    exact ⟨I, (dual_sliceProj_isOneSeparation_iff P he hj hIsub).mp hI⟩
  · rintro ⟨I, hI⟩
    have hIsub : I ⊆ P.E \ {e} := by
      have h := hI.subset_ground; rwa [sliceProj_ground] at h
    exact ⟨I, (dual_sliceProj_isOneSeparation_iff P he hj hIsub).mpr hI⟩

/-- For any polymatroid `P` and `e ∈ P.E`, `P.contract {e}` and `P.dual.delete {e}` are equally
connected. -/
theorem contract_connected_iff_dual_delete (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    (P.contract {e}).Connected ↔ (P.dual.delete {e}).Connected := by
  have hmem : 0 ∈ dualSliceRange P e := by
    rw [← dualSliceAlpha_eq_zero P he, dualSliceAlpha_def, dualSliceRange_def]
    exact sliceAlpha_mem_sliceRange P.dual e
  have heq := dual_sliceProj_connected_iff P he hmem
  have h0 : sliceAlpha P.dual e = 0 := dualSliceAlpha_eq_zero P he
  have hleft : sliceProj P.dual e 0 = P.dual.delete {e} := by
    rw [← h0, sliceProj_sliceAlpha]
  have hright : sliceProj P e (P.rk {e} - 0) = P.contract {e} := by
    rw [Nat.sub_zero, ← sliceBeta_def, sliceProj_sliceBeta]
  rw [hleft, hright] at heq
  exact heq.symm

/-- For any polymatroid `P` and `e ∈ P.E`, `P.delete {e}` and `P.dual.contract {e}` are equally
connected. -/
theorem delete_connected_iff_dual_contract (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    (P.delete {e}).Connected ↔ (P.dual.contract {e}).Connected := by
  have hmem : dualSliceBeta P e ∈ dualSliceRange P e := by
    rw [dualSliceBeta_def, dualSliceRange_def]
    exact sliceBeta_mem_sliceRange P.dual e
  have heq := dual_sliceProj_connected_iff P he hmem
  have hsub : P.rk {e} - dualSliceBeta P e = sliceAlpha P e := by
    have hadd := dualSliceBeta_add_sliceAlpha P he
    rw [sliceBeta_def] at hadd
    omega
  rw [hsub, sliceProj_sliceAlpha] at heq
  rw [dualSliceBeta_def, sliceProj_sliceBeta] at heq
  exact heq.symm

/-- Combined duality equivalence for single-element minors: for any `e ∈ P.E`, `P.contract {e}`
and `P.dual.delete {e}` are equally connected, and `P.delete {e}` and `P.dual.contract {e}` are
equally connected. -/
theorem dual_minor_connected_equiv (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    ((P.contract {e}).Connected ↔ (P.dual.delete {e}).Connected) ∧
      ((P.delete {e}).Connected ↔ (P.dual.contract {e}).Connected) :=
  ⟨contract_connected_iff_dual_delete P he, delete_connected_iff_dual_contract P he⟩

end DualSliceProj

/-! ### 3. Section 1 Remark and Intended-Domain Non-Vacuity Witnesses -/

section RemarkAndWitnesses

variable {α : Type*}

/-- Section 1 Remark summary for any polymatroid `P` and `e ∈ P.E`: `P.dual` and `P` are equally
connected, `(P.delete {e}).dual = P.dual.contract {e}` holds unconditionally, and both
single-element minor connectedness equivalences hold unconditionally. -/
theorem remark_dual_connected_and_minor_duality (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    (P.dual.Connected ↔ P.Connected) ∧
      (P.delete {e}).dual = P.dual.contract {e} ∧
      ((P.contract {e}).Connected ↔ (P.dual.delete {e}).Connected) ∧
      ((P.delete {e}).Connected ↔ (P.dual.contract {e}).Connected) :=
  ⟨P.dual_connected_iff, P.delete_dual_eq_dual_contract {e},
    contract_connected_iff_dual_delete P he, delete_connected_iff_dual_contract P he⟩

private noncomputable def twoElemConnAsym (a b : α) : Polymatroid α := by
  classical
  exact ofSetRank {a, b} ((finite_singleton b).insert a)
    (fun X ↦ if b ∈ X then 2 else if a ∈ X then 1 else 0) (by simp)
    (fun X Y hXY _ ↦ by
      by_cases hbX : b ∈ X <;> by_cases haX : a ∈ X <;>
        by_cases hbY : b ∈ Y <;> by_cases haY : a ∈ Y
      all_goals
        simp only [hbX, haX, hbY, haY, ↓reduceIte]
        first | omega | exact absurd (hXY hbX) hbY | exact absurd (hXY haX) haY)
    (fun X Y _ _ ↦ by
      by_cases hbX : b ∈ X <;> by_cases haX : a ∈ X <;>
        by_cases hbY : b ∈ Y <;> by_cases haY : a ∈ Y <;>
        simp [hbX, haX, hbY, haY])

private lemma twoElemConnAsym_connected {a b : α} (hab : a ≠ b) :
    (twoElemConnAsym a b).Connected := by
  classical
  rw [connected_iff_forall_r_lt_rk_add_rk_compl]
  intro X hXE hXne hXtop
  have hE : (twoElemConnAsym a b).E = {a, b} := rfl
  have hPr : (twoElemConnAsym a b).r = 2 := by
    change (twoElemConnAsym a b).rk {a, b} = 2
    simp [twoElemConnAsym]
  have hba : b ∉ ({a} : Set α) := fun h ↦ hab (mem_singleton_iff.mp h).symm
  have hPa : (twoElemConnAsym a b).rk {a} = 1 := by simp [twoElemConnAsym, hba]
  have hPb : (twoElemConnAsym a b).rk {b} = 2 := by simp [twoElemConnAsym]
  rw [hE] at hXE hXtop
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
  · exact absurd (Subset.antisymm hXE fun x hx ↦
      (mem_insert_iff.mp hx).elim (fun h ↦ h ▸ ha) fun h ↦ (mem_singleton_iff.mp h) ▸ hb) hXtop
  · have hX : X = {a} := Subset.antisymm
      (fun x hx ↦ (hXE hx).resolve_right fun hxb ↦ hb (hxb ▸ hx)) (singleton_subset_iff.mpr ha)
    have hC : {a, b} \ X = {b} := by
      ext x; rw [hX]; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hab.symm⟩⟩
    rw [hE, hC, hX, hPa, hPb, hPr]; omega
  · have hX : X = {b} := Subset.antisymm
      (fun x hx ↦ (hXE hx).resolve_left fun hxa ↦ ha (hxa ▸ hx)) (singleton_subset_iff.mpr hb)
    have hC : {a, b} \ X = {a} := by
      ext x; rw [hX]; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hab⟩⟩
    rw [hE, hC, hX, hPb, hPa, hPr]; omega
  · obtain ⟨x, hx⟩ := hXne
    exact ((hXE hx).elim (fun h ↦ ha (h ▸ hx)) fun h ↦ hb (mem_singleton_iff.mp h ▸ hx)).elim

/-- On any nontrivial carrier `α`, there exists a connected polymatroid `P` with `2 ≤ P.E.ncard`
and `e ∈ P.E` such that `(P.contract {e}).dual ≠ P.dual.delete {e}`, while
`(P.delete {e}).dual = P.dual.contract {e}` holds unconditionally. -/
theorem exists_connected_contract_dual_ne_dual_delete (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e : α),
      P.Connected ∧ 2 ≤ P.E.ncard ∧ e ∈ P.E ∧
        (P.contract {e}).dual ≠ P.dual.delete {e} ∧
        (P.delete {e}).dual = P.dual.contract {e} := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let P := twoElemConnAsym a b
  have hE : P.E = {a, b} := rfl
  have ha : a ∈ P.E := mem_insert a {b}
  have hb : b ∈ P.E := mem_insert_of_mem a (mem_singleton b)
  have hPr : P.r = 2 := by change P.rk {a, b} = 2; simp [P, twoElemConnAsym]
  have hba : b ∉ ({a} : Set α) := fun h ↦ hab (mem_singleton_iff.mp h).symm
  have hPa : P.rk {a} = 1 := by simp [P, twoElemConnAsym, hba]
  have hPb : P.rk {b} = 2 := by simp [P, twoElemConnAsym]
  have hPab : P.rk {a, b} = 2 := by rw [← hE, rk_ground, hPr]
  have haSub : {a} ⊆ (P.contract {b}).E := by
    rw [contract_ground, hE]
    exact singleton_subset_iff.mpr ⟨mem_insert a {b}, hab⟩
  have hConA : (P.contract {b}).rk {a} = 0 := by
    rw [contract_rk, show ({a} ∪ {b} : Set α) = {a, b} from rfl, hPab, hPb, Nat.sub_self]
  have hConDualA : (P.contract {b}).dual.rk {a} = 0 := by
    have h := (P.contract {b}).dual_rk_singleton (singleton_subset_iff.mp haSub)
    have hle := (P.contract {b}).rk_le_r ((P.contract {b}).E \ {a})
    rw [hConA] at h
    omega
  have hDelDualA : (P.dual.delete {b}).rk {a} = 1 := by
    have haDel : {a} ⊆ P.dual.E \ {b} := by
      rw [dual_ground, hE]
      exact singleton_subset_iff.mpr ⟨mem_insert a {b}, hab⟩
    have hsdiff : P.E \ {a} = {b} := by
      ext x; rw [hE]; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hab.symm⟩⟩
    rw [delete_rk_of_subset _ haDel, dual_rk_singleton P ha, hsdiff, hPa, hPb, hPr]
  refine ⟨P, b, twoElemConnAsym_connected hab, by rw [hE, ncard_pair hab], hb, fun h ↦ ?_,
    P.delete_dual_eq_dual_contract {b}⟩
  have hrk := congr_arg (fun R : Polymatroid α ↦ R.rk {a}) h
  rw [hConDualA, hDelDualA] at hrk
  omega

private lemma fin3_forall (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private noncomputable def fin3Weight (X : Set (Fin 3)) : ℕ :=
  @ite ℕ ((0 : Fin 3) ∈ X) (Classical.propDecidable _) 2 0 +
    @ite ℕ ((1 : Fin 3) ∈ X) (Classical.propDecidable _) 1 0 +
    @ite ℕ ((2 : Fin 3) ∈ X) (Classical.propDecidable _) 1 0

private lemma fin3Weight_empty : fin3Weight ∅ = 0 := by
  classical simp [fin3Weight]

private lemma fin3Ind_mono (k : Fin 3) (c : ℕ) {X Y : Set (Fin 3)} (hXY : X ⊆ Y) :
    @ite ℕ (k ∈ X) (Classical.propDecidable _) c 0 ≤
      @ite ℕ (k ∈ Y) (Classical.propDecidable _) c 0 := by
  by_cases hx : k ∈ X <;> by_cases hy : k ∈ Y
  · simp only [hx, hy, ↓reduceIte, le_rfl]
  · exact absurd (hXY hx) hy
  · simp only [hx, hy, ↓reduceIte, Nat.zero_le]
  · simp only [hx, hy, ↓reduceIte, le_rfl]

private lemma fin3Weight_mono {X Y : Set (Fin 3)} (hXY : X ⊆ Y) :
    fin3Weight X ≤ fin3Weight Y := by
  dsimp only [fin3Weight]
  have h0 := fin3Ind_mono 0 2 hXY
  have h1 := fin3Ind_mono 1 1 hXY
  have h2 := fin3Ind_mono 2 1 hXY
  omega

private lemma fin3Ind_modular (k : Fin 3) (c : ℕ) (X Y : Set (Fin 3)) :
    @ite ℕ (k ∈ X ∩ Y) (Classical.propDecidable _) c 0 +
        @ite ℕ (k ∈ X ∪ Y) (Classical.propDecidable _) c 0 =
      @ite ℕ (k ∈ X) (Classical.propDecidable _) c 0 +
        @ite ℕ (k ∈ Y) (Classical.propDecidable _) c 0 := by
  by_cases hx : k ∈ X <;> by_cases hy : k ∈ Y
  · have h1 : k ∈ X ∩ Y := ⟨hx, hy⟩
    have h2 : k ∈ X ∪ Y := Or.inl hx
    simp only [h1, h2, hx, hy, ↓reduceIte]
  · have h1 : k ∉ X ∩ Y := fun h ↦ hy h.2
    have h2 : k ∈ X ∪ Y := Or.inl hx
    simp only [h1, h2, hx, hy, ↓reduceIte, zero_add, add_zero]
  · have h1 : k ∉ X ∩ Y := fun h ↦ hx h.1
    have h2 : k ∈ X ∪ Y := Or.inr hy
    simp only [h1, h2, hx, hy, ↓reduceIte, zero_add]
  · have h1 : k ∉ X ∩ Y := fun h ↦ hx h.1
    have h2 : k ∉ X ∪ Y := fun h ↦ h.elim hx hy
    simp only [h1, h2, hx, hy, ↓reduceIte]

private lemma fin3Weight_modular (X Y : Set (Fin 3)) :
    fin3Weight (X ∩ Y) + fin3Weight (X ∪ Y) = fin3Weight X + fin3Weight Y := by
  dsimp only [fin3Weight]
  have h0 := fin3Ind_modular 0 2 X Y
  have h1 := fin3Ind_modular 1 1 X Y
  have h2 := fin3Ind_modular 2 1 X Y
  omega

private noncomputable def fin3Witness : Polymatroid (Fin 3) :=
  ofSetRank Set.univ Set.finite_univ (fun X ↦ min 2 (fin3Weight X))
    (by rw [fin3Weight_empty]; rfl)
    (fun _ _ hXY _ ↦ min_le_min_left 2 (fin3Weight_mono hXY))
    (fun X Y _ _ ↦ by
      have hm1 := fin3Weight_mono (inter_subset_left : X ∩ Y ⊆ X)
      have hm2 := fin3Weight_mono (inter_subset_right : X ∩ Y ⊆ Y)
      have hmod := fin3Weight_modular X Y
      omega)

private lemma fin3Witness_rk (X : Set (Fin 3)) :
    fin3Witness.rk X = min 2 (fin3Weight X) := by
  change min 2 (fin3Weight (X ∩ Set.univ)) = min 2 (fin3Weight X)
  rw [inter_univ]

private lemma fin3Witness_connected : fin3Witness.Connected := by
  rw [connected_iff_forall_r_lt_rk_add_rk_compl]
  intro X _ hXne hXtop
  change fin3Witness.rk Set.univ < fin3Witness.rk X + fin3Witness.rk (Set.univ \ X)
  rw [fin3Witness_rk, fin3Witness_rk, fin3Witness_rk]
  by_cases h0 : (0 : Fin 3) ∈ X <;> by_cases h1 : (1 : Fin 3) ∈ X <;>
    by_cases h2 : (2 : Fin 3) ∈ X
  · exact absurd (eq_univ_iff_forall.mpr (fin3_forall (· ∈ X) h0 h1 h2)) hXtop
  · simp [fin3Weight, h0, h1, h2]
  · simp [fin3Weight, h0, h1, h2]
  · simp [fin3Weight, h0, h1, h2]
  · simp [fin3Weight, h0, h1, h2]
  · simp [fin3Weight, h0, h1, h2]
  · simp [fin3Weight, h0, h1, h2]
  · obtain ⟨x, hx⟩ := hXne
    exact absurd hx (fin3_forall (· ∉ X) h0 h1 h2 x)

private lemma fin3Witness_sliceProj_one_connected : (sliceProj fin3Witness 0 1).Connected := by
  have hb : sliceBeta fin3Witness 0 = 2 := by
    rw [sliceBeta_def, fin3Witness_rk]
    classical simp [fin3Weight]
  have ha : sliceAlpha fin3Witness 0 = 0 := by
    rw [sliceAlpha_def, r_def, show fin3Witness.E = Set.univ from rfl, fin3Witness_rk,
      fin3Witness_rk]
    classical simp [fin3Weight]
  have h1mem : 1 ∈ sliceRange fin3Witness 0 := mem_sliceRange_iff.mpr ⟨by omega, by omega⟩
  rw [connected_iff_forall_r_lt_rk_add_rk_compl]
  intro I hI hIne hItop
  rw [sliceProj_ground] at hI hItop
  have h0I : (0 : Fin 3) ∉ I := fun h ↦ (hI h).2 rfl
  have hr : (sliceProj fin3Witness 0 1).r = 1 := by
    have hadd := sliceProj_r_add_of_mem_sliceRange fin3Witness h1mem
    have hr0 : fin3Witness.r = 2 := by
      rw [r_def, show fin3Witness.E = Set.univ from rfl, fin3Witness_rk]
      classical simp [fin3Weight]
    omega
  rw [hr, sliceProj_ground, sliceProj_rk_of_mem_sliceRange fin3Witness h1mem hI,
    sliceProj_rk_of_mem_sliceRange fin3Witness h1mem sdiff_subset,
    fin3Witness_rk, fin3Witness_rk, fin3Witness_rk, fin3Witness_rk]
  change 1 < min (min 2 (fin3Weight I)) (min 2 (fin3Weight (insert 0 I)) - 1) +
    min (min 2 (fin3Weight ((Set.univ \ {0}) \ I)))
      (min 2 (fin3Weight (insert 0 ((Set.univ \ {0}) \ I))) - 1)
  by_cases h1 : (1 : Fin 3) ∈ I <;> by_cases h2 : (2 : Fin 3) ∈ I
  · exact absurd (Subset.antisymm hI
      (fin3_forall (fun x ↦ x ∈ Set.univ \ {0} → x ∈ I)
        (fun h ↦ False.elim (h.2 rfl)) (fun _ ↦ h1) (fun _ ↦ h2))) hItop
  · simp [fin3Weight, h0I, h1, h2]
  · simp [fin3Weight, h0I, h1, h2]
  · obtain ⟨x, hx⟩ := hIne
    exact absurd hx (fin3_forall (· ∉ I) h0I h1 h2 x)

/-- Intended-domain non-vacuity witness on a connected `2`-polymatroid on `3` elements (`Fin 3`)
with a proper intermediate slice index `j` (`sliceAlpha P 0 + 1 ≤ j < sliceBeta P 0`):
- `P` is a connected `2`-polymatroid (and not a `1`-polymatroid) on `3` elements;
- `sliceProj P 0 j` is connected while `sliceProj P 0 (j - 1)` is disconnected (and at
  `sliceBeta P 0`, `sliceProj P 0 2` is disconnected while `sliceProj P 0 1` is connected);
- `sliceProj P.dual 0 (P.rk {0} - j)` is connected while `sliceProj P.dual 0 0` is disconnected,
  witnessing both positive and negative instances of `dual_sliceProj_connected_iff`;
- `(P.contract {0}).dual ≠ P.dual.delete {0}`, witnessing the Section 1 Remark even for a
  connected `2`-polymatroid on `3` elements. -/
theorem exists_connected_proper_sliceProj_witness :
    ∃ (P : Polymatroid (Fin 3)) (j : ℕ),
      P.Connected ∧ P.IsKPolymatroid 2 ∧ ¬ P.IsKPolymatroid 1 ∧ P.E.ncard = 3 ∧
        (0 : Fin 3) ∈ P.E ∧ sliceAlpha P 0 + 1 ≤ j ∧ j ∈ sliceRange P 0 ∧ j < sliceBeta P 0 ∧
        (sliceProj P 0 j).Connected ∧ ¬ (sliceProj P 0 (j - 1)).Connected ∧
        ¬ (sliceProj P 0 (sliceBeta P 0)).Connected ∧
        (sliceProj P.dual 0 (P.rk {0} - j)).Connected ∧
        ¬ (sliceProj P.dual 0 0).Connected ∧ ¬ (sliceProj P 0 (P.rk {0} - 0)).Connected ∧
        (P.contract {0}).dual ≠ P.dual.delete {0} := by
  have hE : fin3Witness.E = Set.univ := rfl
  have hrk0 : fin3Witness.rk {0} = 2 := by
    rw [fin3Witness_rk]; classical simp [fin3Weight]
  have hrk1 : fin3Witness.rk {1} = 1 := by
    rw [fin3Witness_rk]; classical simp [fin3Weight]
  have hrk2 : fin3Witness.rk {2} = 1 := by
    rw [fin3Witness_rk]; classical simp [fin3Weight]
  have hrk01 : fin3Witness.rk {0, 1} = 2 := by
    rw [fin3Witness_rk]; classical simp [fin3Weight]
  have hrk02 : fin3Witness.rk {0, 2} = 2 := by
    rw [fin3Witness_rk]; classical simp [fin3Weight]
  have hrk12 : fin3Witness.rk {1, 2} = 2 := by
    rw [fin3Witness_rk]; classical simp [fin3Weight]
  have hrP : fin3Witness.r = 2 := by
    rw [r_def, hE, fin3Witness_rk]; classical simp [fin3Weight]
  have h2poly : fin3Witness.IsKPolymatroid 2 :=
    (isKPolymatroid_iff 2 fin3Witness).mpr <|
      fin3_forall (fun e ↦ fin3Witness.rk {e} ≤ 2)
        (by rw [hrk0]) (by rw [hrk1]; decide) (by rw [hrk2]; decide)
  have hnot1 : ¬ fin3Witness.IsKPolymatroid 1 := fun h ↦ by
    have := h 0 (mem_univ 0)
    omega
  have hsdiff0 : fin3Witness.E \ {0} = {1, 2} := by
    ext x
    revert x
    refine fin3_forall (fun x ↦ x ∈ fin3Witness.E \ {0} ↔ x ∈ ({1, 2} : Set (Fin 3)))
      (by simp [hE]) (by simp [hE]) (by simp [hE])
  have ha : sliceAlpha fin3Witness 0 = 0 := by
    rw [sliceAlpha_def, hsdiff0, hrk12, hrP]
  have hb : sliceBeta fin3Witness 0 = 2 := by
    rw [sliceBeta_def, hrk0]
  have h1mem : 1 ∈ sliceRange fin3Witness 0 := mem_sliceRange_iff.mpr ⟨by omega, by omega⟩
  have hsdiff01 : ({1, 2} : Set (Fin 3)) \ {1} = {2} := by
    ext x
    revert x
    refine fin3_forall (fun x ↦ x ∈ ({1, 2} : Set (Fin 3)) \ {1} ↔ x ∈ ({2} : Set (Fin 3)))
      (by simp) (by simp) (by simp)
  have hnot_del : ¬ (sliceProj fin3Witness 0 0).Connected := by
    have hdel : sliceProj fin3Witness 0 0 = fin3Witness.delete {0} := by
      rw [← ha, sliceProj_sliceAlpha]
    rw [hdel, not_connected_iff_exists_isOneSeparation]
    refine ⟨{1}, ⟨⟨by rw [delete_ground, hsdiff0]; simp, ?_⟩,
      singleton_nonempty 1, fun heq ↦ ?_⟩⟩
    · rw [r_def, delete_ground, hsdiff0, delete_rk_of_subset _ (by rw [hsdiff0]; simp),
        delete_rk_of_subset _ (by rw [hsdiff0]; simp),
        delete_rk_of_subset _ (by rw [hsdiff0]),
        hsdiff01, hrk1, hrk2, hrk12]
    · rw [delete_ground, hsdiff0] at heq
      have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := heq ▸ Or.inr rfl
      simp at this
  have hnot_con : ¬ (sliceProj fin3Witness 0 2).Connected := by
    have hcon : sliceProj fin3Witness 0 2 = fin3Witness.contract {0} := by
      rw [← sliceProj_sliceBeta, hb]
    rw [hcon, not_connected_iff_exists_isOneSeparation]
    refine ⟨{1}, ⟨⟨by rw [contract_ground, hsdiff0]; simp, ?_⟩,
      singleton_nonempty 1, fun heq ↦ ?_⟩⟩
    · have hu10 : ({1} ∪ {0} : Set (Fin 3)) = {0, 1} := by
        ext x; revert x
        exact fin3_forall (fun x ↦ x ∈ ({1} ∪ {0} : Set (Fin 3)) ↔ x ∈ ({0, 1} : Set (Fin 3)))
          (by simp) (by simp) (by simp)
      have hu20 : ({2} ∪ {0} : Set (Fin 3)) = {0, 2} := by
        ext x; revert x
        exact fin3_forall (fun x ↦ x ∈ ({2} ∪ {0} : Set (Fin 3)) ↔ x ∈ ({0, 2} : Set (Fin 3)))
          (by simp) (by simp) (by simp)
      have hu120 : ({1, 2} ∪ {0} : Set (Fin 3)) = Set.univ := by
        ext x; revert x
        exact fin3_forall (fun x ↦ x ∈ ({1, 2} ∪ {0} : Set (Fin 3)) ↔ x ∈ (Set.univ : Set (Fin 3)))
          (by simp) (by simp) (by simp)
      rw [r_def, contract_ground, hsdiff0, hsdiff01, contract_rk, contract_rk, contract_rk,
        hu10, hu20, hu120, hrk01, hrk02, show fin3Witness.rk Set.univ = 2 from hrP, hrk0]
    · rw [contract_ground, hsdiff0] at heq
      have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := heq ▸ Or.inr rfl
      simp at this
  have hd_mem1 : fin3Witness.rk {0} - 1 ∈ dualSliceRange fin3Witness 0 := by
    rw [hrk0, mem_dualSliceRange_iff, dualSliceAlpha_eq_zero fin3Witness (mem_univ 0),
      dualSliceBeta_eq fin3Witness (mem_univ 0), ha, hb]
    omega
  have hd_mem0 : 0 ∈ dualSliceRange fin3Witness 0 := by
    rw [mem_dualSliceRange_iff, dualSliceAlpha_eq_zero fin3Witness (mem_univ 0),
      dualSliceBeta_eq fin3Witness (mem_univ 0), ha, hb]
    omega
  have hdual1 : (sliceProj fin3Witness.dual 0 (fin3Witness.rk {0} - 1)).Connected := by
    rw [dual_sliceProj_connected_iff fin3Witness (mem_univ 0) hd_mem1, hrk0]
    exact fin3Witness_sliceProj_one_connected
  have hdual0 : ¬ (sliceProj fin3Witness.dual 0 0).Connected := by
    rw [dual_sliceProj_connected_iff fin3Witness (mem_univ 0) hd_mem0, Nat.sub_zero, hrk0]
    exact hnot_con
  have hcon_dual_ne : (fin3Witness.contract {0}).dual ≠ fin3Witness.dual.delete {0} := by
    have h1Sub : {1} ⊆ (fin3Witness.contract {0}).E := by
      rw [contract_ground, hsdiff0]; simp
    have hu10 : ({1} ∪ {0} : Set (Fin 3)) = {0, 1} := by
      ext x; revert x
      exact fin3_forall (fun x ↦ x ∈ ({1} ∪ {0} : Set (Fin 3)) ↔ x ∈ ({0, 1} : Set (Fin 3)))
        (by simp) (by simp) (by simp)
    have hc1 : (fin3Witness.contract {0}).rk {1} = 0 := by
      rw [contract_rk, hu10, hrk01, hrk0]
    have hcd1 : (fin3Witness.contract {0}).dual.rk {1} = 0 := by
      have h := (fin3Witness.contract {0}).dual_rk_singleton (singleton_subset_iff.mp h1Sub)
      have hle := (fin3Witness.contract {0}).rk_le_r ((fin3Witness.contract {0}).E \ {1})
      rw [hc1] at h
      omega
    have hd1 : (fin3Witness.dual.delete {0}).rk {1} = 1 := by
      have h1Del : {1} ⊆ fin3Witness.dual.E \ {0} := by
        rw [dual_ground, hsdiff0]; simp
      have hsdiff1 : fin3Witness.E \ {1} = {0, 2} := by
        ext x; revert x
        exact fin3_forall (fun x ↦ x ∈ fin3Witness.E \ {1} ↔ x ∈ ({0, 2} : Set (Fin 3)))
          (by simp [hE]) (by simp [hE]) (by simp [hE])
      rw [delete_rk_of_subset _ h1Del, dual_rk_singleton fin3Witness (mem_univ 1),
        hsdiff1, hrk02, hrk1, hrP]
    intro heq
    have h := congr_arg (fun R : Polymatroid (Fin 3) ↦ R.rk {1}) heq
    rw [hcd1, hd1] at h
    omega
  refine ⟨fin3Witness, 1, fin3Witness_connected, h2poly, hnot1,
    by rw [hE, ncard_univ, Nat.card_fin], mem_univ 0, by omega, h1mem, by omega,
    fin3Witness_sliceProj_one_connected, hnot_del, by rw [hb]; exact hnot_con, hdual1,
    hdual0, by rw [Nat.sub_zero, hrk0]; exact hnot_con, hcon_dual_ne⟩

/-- Intended-domain witness for `tutte_matroid_connected_delete_or_contract` on `Fin 3`:
for `unif 2 3`, deletion of `{0}` is disconnected and contraction of `{0}` is connected, while
for `unif 1 3`, deletion of `{0}` is connected and contraction of `{0}` is disconnected. -/
theorem exists_tutte_matroid_witness :
    (Matroid.unif 2 3).Connected ∧ ¬ (Matroid.unif 2 3 ＼ {0}).Connected ∧
        (Matroid.unif 2 3 ／ {0}).Connected ∧
      (Matroid.unif 1 3).Connected ∧ (Matroid.unif 1 3 ＼ {0}).Connected ∧
        ¬ (Matroid.unif 1 3 ／ {0}).Connected := by
  have h23 : (Matroid.unif 2 3).Connected :=
    Matroid.unif_connected_iff.mpr (Or.inr ⟨by decide, by decide⟩)
  have h13 : (Matroid.unif 1 3).Connected :=
    Matroid.unif_connected_iff.mpr (Or.inr ⟨by decide, by decide⟩)
  have hs0 : (Set.univ \ {0} : Set (Fin 3)) = {1, 2} := by
    ext x; revert x
    exact fin3_forall (fun x ↦ x ∈ (Set.univ \ {0} : Set (Fin 3)) ↔ x ∈ ({1, 2} : Set (Fin 3)))
      (by simp) (by simp) (by simp)
  have hs01 : ((Set.univ \ {0}) \ {1} : Set (Fin 3)) = {2} := by
    ext x; revert x
    exact fin3_forall
      (fun x ↦ x ∈ ((Set.univ \ {0}) \ {1} : Set (Fin 3)) ↔ x ∈ ({2} : Set (Fin 3)))
      (by simp) (by simp) (by simp)
  have hnot_del23 : ¬ (Matroid.unif 2 3 ＼ {0}).Connected := by
    intro hconn
    have hsep : (Matroid.unif 2 3 ＼ {0}).IsSeparator {1} := by
      rw [Matroid.isSeparator_iff_rk_add_rk_compl_eq_rank]
      refine ⟨by simp, ?_⟩
      have heq1 : (Matroid.unif 2 3 ＼ {0}).E \ {1} = {2} := by
        rw [Matroid.delete_ground, Matroid.unif_ground]; exact hs01
      have hrk1 : (Matroid.unif 2 3 ＼ {0}).rk {1} = 1 := by
        rw [Matroid.delete_rk_eq, show ({1} \ {0} : Set (Fin 3)) = {1} by simp,
          Matroid.unif_rk_eq, ncard_singleton]; decide
      have hrk2 : (Matroid.unif 2 3 ＼ {0}).rk {2} = 1 := by
        rw [Matroid.delete_rk_eq, show ({2} \ {0} : Set (Fin 3)) = {2} by simp,
          Matroid.unif_rk_eq, ncard_singleton]; decide
      have hrank : (Matroid.unif 2 3 ＼ {0}).rank = 2 := by
        rw [← Matroid.rk_ground, Matroid.delete_ground, Matroid.delete_rk_eq, Matroid.unif_ground,
          show ((Set.univ \ {0} : Set (Fin 3)) \ {0}) = Set.univ \ {0} by simp,
          Matroid.unif_rk_eq, hs0, ncard_pair (by decide : (1 : Fin 3) ≠ 2)]; decide
      rw [heq1, hrk1, hrk2, hrank]
    rcases hconn.eq_empty_or_eq_ground_of_isSeparator hsep with h | h
    · exact singleton_ne_empty _ h
    · rw [Matroid.delete_ground] at h
      have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ ⟨mem_univ 2, by decide⟩
      simp at this
  have hcon23 : (Matroid.unif 2 3 ／ {0}).Connected :=
    (tutte_matroid_connected_delete_or_contract (Matroid.unif 2 3) h23
      (mem_univ 0)).resolve_left hnot_del23
  have hnot_con13 : ¬ (Matroid.unif 1 3 ／ {0}).Connected := by
    intro hconn
    have hsep : (Matroid.unif 1 3 ／ {0}).IsSeparator {1} := by
      rw [Matroid.isSeparator_iff_rk_add_rk_compl_eq_rank]
      refine ⟨by simp, ?_⟩
      have heq1 : (Matroid.unif 1 3 ／ {0}).E \ {1} = {2} := by
        rw [Matroid.contract_ground, Matroid.unif_ground]; exact hs01
      have hc0 : (Matroid.unif 1 3).rk {0} = 1 := by
        rw [Matroid.unif_rk_eq, ncard_singleton]; decide
      have hc01 : (Matroid.unif 1 3).rk {0, 1} = 1 := by
        rw [Matroid.unif_rk_eq, ncard_pair (by decide : (0 : Fin 3) ≠ 1)]; decide
      have hc02 : (Matroid.unif 1 3).rk {0, 2} = 1 := by
        rw [Matroid.unif_rk_eq, ncard_pair (by decide : (0 : Fin 3) ≠ 2)]; decide
      have hc012 : (Matroid.unif 1 3).rk Set.univ = 1 := by
        rw [Matroid.unif_rk_eq, ncard_univ, Nat.card_fin]; decide
      have hu10 : ({1} ∪ {0} : Set (Fin 3)) = {0, 1} := by
        ext x; revert x
        exact fin3_forall (fun x ↦ x ∈ ({1} ∪ {0} : Set (Fin 3)) ↔ x ∈ ({0, 1} : Set (Fin 3)))
          (by simp) (by simp) (by simp)
      have hu20 : ({2} ∪ {0} : Set (Fin 3)) = {0, 2} := by
        ext x; revert x
        exact fin3_forall (fun x ↦ x ∈ ({2} ∪ {0} : Set (Fin 3)) ↔ x ∈ ({0, 2} : Set (Fin 3)))
          (by simp) (by simp) (by simp)
      have hu0 : ((Set.univ \ {0} : Set (Fin 3)) ∪ {0}) = Set.univ := by
        ext x; revert x
        exact fin3_forall
          (fun x ↦ x ∈ ((Set.univ \ {0} : Set (Fin 3)) ∪ {0}) ↔ x ∈ (Set.univ : Set (Fin 3)))
          (by simp) (by simp) (by simp)
      have hrk1 : (Matroid.unif 1 3 ／ {0}).rk {1} = 0 := by
        have h := (Matroid.unif 1 3).contract_rk_add_rk_eq {0} {1}
        rw [hu10, hc01, hc0] at h
        omega
      have hrk2 : (Matroid.unif 1 3 ／ {0}).rk {2} = 0 := by
        have h := (Matroid.unif 1 3).contract_rk_add_rk_eq {0} {2}
        rw [hu20, hc02, hc0] at h
        omega
      have hrank : (Matroid.unif 1 3 ／ {0}).rank = 0 := by
        have h := (Matroid.unif 1 3).contract_rk_add_rk_eq {0} (Matroid.unif 1 3 ／ {0}).E
        rw [Matroid.rk_ground, Matroid.contract_ground, Matroid.unif_ground, hu0, hc012, hc0] at h
        omega
      rw [heq1, hrk1, hrk2, hrank]
    rcases hconn.eq_empty_or_eq_ground_of_isSeparator hsep with h | h
    · exact singleton_ne_empty _ h
    · rw [Matroid.contract_ground] at h
      have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ ⟨mem_univ 2, by decide⟩
      simp at this
  have hdel13 : (Matroid.unif 1 3 ＼ {0}).Connected :=
    (tutte_matroid_connected_delete_or_contract (Matroid.unif 1 3) h13
      (mem_univ 0)).resolve_right hnot_con13
  exact ⟨h23, hnot_del23, hcon23, h13, hdel13, hnot_con13⟩

end RemarkAndWitnesses

end Papers.arxiv_2606_22819
