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

public import PaperLib.Combinatorics.Polymatroid.Bases
public import PaperLib.Combinatorics.Polymatroid.NaturalDual

/-!
# Slice-Projections, Separators, and Dual Parameters for Polymatroids (arXiv:2606.22819)

Section 1 and Section 2.1 definitions and foundational slice-projection lemmas of
Xiaxia Guan and Xian'an Jin, *"Connectivity for slice-projections of connected polymatroids"*
(`arXiv:2606.22819`, compiled source strictly before `\end{document}`).

## Main declarations

- `Polymatroid.IsSeparator`, `Polymatroid.IsOneSeparation`,
  `Polymatroid.not_connected_iff_exists_isOneSeparation`,
  `Polymatroid.Connected.not_isOneSeparation`, `Polymatroid.isSeparator_ofMatroid_iff`:
  polymatroid separators, `1`-separations, characterization of disconnectedness, and agreement
  with matroid separators.
- `Polymatroid.sliceAlpha`, `Polymatroid.sliceBeta`, `Polymatroid.sliceRange`,
  `Polymatroid.sliceBases`, `Polymatroid.projBases`, `Polymatroid.sliceProj`:
  slice endpoints $\alpha_e, \beta_e$, slice index range $T_e$, slice base set $B_{P^e_j}$,
  projected base set $B_{\widehat{P}^e_j}$, and slice-projection $\widehat{P}^e_j$.
- `Polymatroid.sliceProj_bases_eq_projBases`, `Polymatroid.eq_sliceProj_of_bases_eq`,
  `Polymatroid.sliceProj_sliceAlpha`, `Polymatroid.sliceProj_sliceBeta`,
  `Polymatroid.sliceProj_rk_of_mem_sliceRange`, `Polymatroid.sliceProj_r_add_of_mem_sliceRange`,
  `Polymatroid.sliceProj_r_of_sliceAlpha_lt`:
  base-set characterization, uniqueness, deletion/contraction endpoints, rank function formula,
  and total rank identities for slice-projections.
- `Polymatroid.isOneSeparation_singleton_of_sliceRange_card_eq_one`,
  `Polymatroid.sliceRange_card_ge_two_of_connected`,
  `Polymatroid.sliceAlpha_lt_sliceBeta_of_connected`,
  `Polymatroid.ofMatroid_sliceAlpha_eq_zero_of_connected`,
  `Polymatroid.ofMatroid_sliceBeta_eq_one_of_connected`,
  `Polymatroid.ofMatroid_sliceRange_card_eq_two_of_connected`:
  singleton `1`-separations when $|T_e| = 1$, lower bound $|T_e| \ge 2$ for connected
  polymatroids on $|E| \ge 2$ elements, and matroid specialization $|T_e| = 2$.
- `Polymatroid.dualSliceAlpha`, `Polymatroid.dualSliceBeta`, `Polymatroid.dualSliceRange`,
  `Polymatroid.dualSliceAlpha_eq_zero`, `Polymatroid.dualSliceBeta_add_sliceAlpha`,
  `Polymatroid.dualSliceBeta_eq`, `Polymatroid.dualSliceRange_card_eq`,
  `Polymatroid.le_rk_singleton_of_mem_dualSliceRange`,
  `Polymatroid.rk_singleton_sub_mem_sliceRange`,
  `Polymatroid.rk_singleton_sub_mem_sliceRange_iff`,
  `Polymatroid.rk_singleton_sub_mem_dualSliceRange_iff`:
  dual slice-projection parameters $\alpha^*_e, \beta^*_e, T^*_e$, cardinality equality, and
  index reflection between $T^*_e$ and $T_e$.

## Source correspondence

In `Connectivity_for_slice-projections_of_connected_polymatroids.tex`
(in `arXiv:2606.22819`):
- `\label{polymatroid}` (lines 76–89): `Polymatroid`, `Polymatroid.bases` (imported from
  `PaperLib.Combinatorics.Polymatroid.Bases`).
- `\label{del-con}` (lines 97–99): `Polymatroid.delete`, `Polymatroid.contract` (imported),
  with `Polymatroid.ofMatroid_delete` and `Polymatroid.ofMatroid_contract` for lines 101–103.
- `\label{def-co}` (lines 109–116): `Polymatroid.IsSeparator`, `Polymatroid.isSeparator_def`,
  `Polymatroid.IsSeparator.subset_ground`, `Polymatroid.IsSeparator.rk_add_compl`,
  `Polymatroid.IsSeparator.compl`, `Polymatroid.empty_isSeparator`,
  `Polymatroid.ground_isSeparator`, `Polymatroid.isSeparator_ofMatroid_iff`,
  `Polymatroid.IsOneSeparation`, `Polymatroid.isOneSeparation_def`,
  `Polymatroid.IsOneSeparation.compl`, `Polymatroid.not_connected_iff_exists_isOneSeparation`,
  `Polymatroid.Connected.not_isOneSeparation`, together with `Polymatroid.Connected` and
  `Polymatroid.ofMatroid_connected_iff`.
- `\label{projection}` (lines 119–130): `Polymatroid.sliceAlpha`, `Polymatroid.sliceAlpha_def`,
  `Polymatroid.sliceAlpha_eq_sliceMin`, `Polymatroid.sliceAlpha_add_rk_sdiff`,
  `Polymatroid.sliceBeta`, `Polymatroid.sliceBeta_def`, `Polymatroid.sliceAlpha_le_sliceBeta`,
  `Polymatroid.sliceRange`, `Polymatroid.sliceRange_def`, `Polymatroid.mem_sliceRange_iff`,
  `Polymatroid.sliceAlpha_mem_sliceRange`, `Polymatroid.sliceBeta_mem_sliceRange`,
  `Polymatroid.sliceRange_card`, `Polymatroid.sliceBases`, `Polymatroid.sliceBases_def`,
  `Polymatroid.mem_sliceBases_iff`, `Polymatroid.projBases`, `Polymatroid.projBases_def`,
  `Polymatroid.mem_projBases_iff`, `Polymatroid.sliceProj`, `Polymatroid.sliceProj_def`,
  `Polymatroid.sliceProj_ground`, `Polymatroid.sliceProj_bases_eq_projBases`,
  `Polymatroid.eq_sliceProj_of_bases_eq`.
- `\label{Del-Con}` (lines 130–133): `Polymatroid.sliceProj_sliceAlpha`,
  `Polymatroid.sliceProj_sliceBeta`.
- Lines 136 and 142 (`|T_e| \ge 2` and matroid `|T_e| = 2`):
  `Polymatroid.isOneSeparation_singleton_of_sliceRange_card_eq_one`,
  `Polymatroid.sliceRange_card_ge_two_of_connected`,
  `Polymatroid.sliceAlpha_lt_sliceBeta_of_connected`,
  `Polymatroid.ofMatroid_sliceAlpha_eq_zero_of_connected`,
  `Polymatroid.ofMatroid_sliceBeta_eq_one_of_connected`,
  `Polymatroid.ofMatroid_sliceRange_card_eq_two_of_connected`.
- `\label{dual-rank}` (lines 147–170): `Polymatroid.dual` and
  `Polymatroid.dual_connected_iff` (imported from
  `PaperLib.Combinatorics.Polymatroid.NaturalDual`), `Polymatroid.dualSliceAlpha`,
  `Polymatroid.dualSliceAlpha_def`, `Polymatroid.dualSliceBeta`,
  `Polymatroid.dualSliceBeta_def`, `Polymatroid.dualSliceRange`,
  `Polymatroid.dualSliceRange_def`, `Polymatroid.mem_dualSliceRange_iff`,
  `Polymatroid.dualSliceAlpha_eq_zero`, `Polymatroid.dualSliceBeta_add_sliceAlpha`,
  `Polymatroid.dualSliceBeta_eq`, `Polymatroid.dualSliceRange_card_eq`,
  `Polymatroid.le_rk_singleton_of_mem_dualSliceRange`,
  `Polymatroid.rk_singleton_sub_mem_sliceRange`,
  `Polymatroid.rk_singleton_sub_mem_sliceRange_iff`,
  `Polymatroid.rk_singleton_sub_mem_dualSliceRange_iff`.
- `\label{rank function of Pj}` (lines 195–197): `Polymatroid.sliceProj_rk_of_mem_sliceRange`
  (generalized without requiring `e ∈ P.E`).
- `\label{I}` (lines 207–210): `Polymatroid.sliceProj_r_add_of_mem_sliceRange`,
  `Polymatroid.sliceProj_r_of_sliceAlpha_lt`.

-/

@[expose] public section

open Set Function
open scoped Matroid

namespace Papers.arxiv_2606_22819

open _root_.Polymatroid

/-! ### 1. Separators and `1`-Separations -/

section Separators

variable {α : Type*} {P : Polymatroid α} {I : Set α}

/-- A subset `I` of `P.E` is a separator of `P` if `P.rk I + P.rk (P.E \ I) = P.r`. -/
def IsSeparator (P : Polymatroid α) (I : Set α) : Prop :=
  I ⊆ P.E ∧ P.rk I + P.rk (P.E \ I) = P.r

/-- Unfolded characterization of `Polymatroid.IsSeparator`. -/
lemma isSeparator_def (P : Polymatroid α) (I : Set α) :
    IsSeparator P I ↔ I ⊆ P.E ∧ P.rk I + P.rk (P.E \ I) = P.r := Iff.rfl

/-- Every separator of `P` is contained in `P.E`. -/
lemma IsSeparator.subset_ground (h : IsSeparator P I) : I ⊆ P.E := h.1

/-- Rank additivity across a separator `I` of `P`. -/
lemma IsSeparator.rk_add_compl (h : IsSeparator P I) : P.rk I + P.rk (P.E \ I) = P.r := h.2

/-- The complement `P.E \ I` of a separator `I` is again a separator. -/
lemma IsSeparator.compl (h : IsSeparator P I) : IsSeparator P (P.E \ I) := by
  refine ⟨sdiff_subset, ?_⟩
  rw [sdiff_sdiff_cancel_left h.1, add_comm]
  exact h.2

/-- The empty set is a separator of any polymatroid `P`. -/
@[simp] lemma empty_isSeparator (P : Polymatroid α) : IsSeparator P ∅ :=
  ⟨empty_subset P.E, by simp⟩

/-- The ground set `P.E` is a separator of `P`. -/
@[simp] lemma ground_isSeparator (P : Polymatroid α) : IsSeparator P P.E :=
  ⟨Subset.rfl, by simp⟩

/-- A subset `I` is a separator of `ofMatroid M` if and only if it is a separator of the finite
matroid `M`. -/
theorem isSeparator_ofMatroid_iff (M : Matroid α) [M.Finite] (I : Set α) :
    IsSeparator (ofMatroid M) I ↔ M.IsSeparator I := by
  rw [isSeparator_def, Matroid.isSeparator_iff_rk_add_rk_compl_eq_rank]
  simp only [ofMatroid_ground, ofMatroid_rk, ofMatroid_r]

/-- A subset `I` defines a `1`-separation `(I, P.E \ I)` of `P` if `I` is a nonempty proper
separator of `P`. -/
def IsOneSeparation (P : Polymatroid α) (I : Set α) : Prop :=
  IsSeparator P I ∧ I.Nonempty ∧ I ≠ P.E

/-- Unfolded characterization of `Polymatroid.IsOneSeparation`. -/
lemma isOneSeparation_def (P : Polymatroid α) (I : Set α) :
    IsOneSeparation P I ↔ IsSeparator P I ∧ I.Nonempty ∧ I ≠ P.E := Iff.rfl

/-- The underlying separator of a `1`-separation. -/
lemma IsOneSeparation.isSeparator (h : IsOneSeparation P I) : IsSeparator P I := h.1

/-- Ground-set inclusion for a `1`-separation. -/
lemma IsOneSeparation.subset_ground (h : IsOneSeparation P I) : I ⊆ P.E := h.1.1

/-- Nonemptiness of a `1`-separation. -/
lemma IsOneSeparation.nonempty (h : IsOneSeparation P I) : I.Nonempty := h.2.1

/-- Properness (`I ≠ P.E`) of a `1`-separation. -/
lemma IsOneSeparation.ne_ground (h : IsOneSeparation P I) : I ≠ P.E := h.2.2

/-- Complementation `I ↦ P.E \ I` preserves `1`-separations. -/
lemma IsOneSeparation.compl (h : IsOneSeparation P I) : IsOneSeparation P (P.E \ I) := by
  refine ⟨h.1.compl, sdiff_nonempty.mpr fun hsub ↦ h.2.2 (Subset.antisymm h.1.1 hsub), ?_⟩
  obtain ⟨e, heI⟩ := h.2.1
  intro heq
  exact (heq.symm ▸ h.1.1 heI).2 heI

/-- A polymatroid `P` is disconnected if and only if it admits a `1`-separation. -/
theorem not_connected_iff_exists_isOneSeparation (P : Polymatroid α) :
    ¬ P.Connected ↔ ∃ I, IsOneSeparation P I := by
  rw [P.connected_iff_forall_r_lt_rk_add_rk_compl]
  push Not
  constructor
  · rintro ⟨I, hIE, hIne, hItop, hle⟩
    have hge : P.r ≤ P.rk I + P.rk (P.E \ I) := by
      calc P.r = P.rk (I ∪ (P.E \ I)) := by rw [union_sdiff_cancel hIE, rk_ground]
        _ ≤ P.rk I + P.rk (P.E \ I) := P.rk_union_le_add I (P.E \ I)
    exact ⟨I, ⟨hIE, by omega⟩, hIne, hItop⟩
  · rintro ⟨I, ⟨hIE, hrk⟩, hIne, hItop⟩
    exact ⟨I, hIE, hIne, hItop, by omega⟩

/-- A connected polymatroid admits no `1`-separation. -/
lemma Connected.not_isOneSeparation (hP : P.Connected) (I : Set α) :
    ¬ IsOneSeparation P I := fun h ↦
  (not_connected_iff_exists_isOneSeparation P).mpr ⟨I, h⟩ hP

end Separators

/-! ### 2. Slice-Projections and Rank Formula -/

section SliceProjections

variable {α : Type*}

/-- Lower slice endpoint `P.r - P.rk (P.E \ {e})` of `P` at `e`. -/
def sliceAlpha (P : Polymatroid α) (e : α) : ℕ := P.sliceMin e

/-- Unfolded formula for `Polymatroid.sliceAlpha`. -/
lemma sliceAlpha_def (P : Polymatroid α) (e : α) :
    sliceAlpha P e = P.r - P.rk (P.E \ {e}) := P.sliceMin_def e

/-- Identification of `Polymatroid.sliceAlpha` with `Polymatroid.sliceMin`. -/
lemma sliceAlpha_eq_sliceMin (P : Polymatroid α) (e : α) :
    sliceAlpha P e = P.sliceMin e := rfl

/-- Subtraction-free identity `sliceAlpha P e + P.rk (P.E \ {e}) = P.r`. -/
lemma sliceAlpha_add_rk_sdiff (P : Polymatroid α) (e : α) :
    sliceAlpha P e + P.rk (P.E \ {e}) = P.r := P.sliceMin_add_rk_sdiff e

/-- Upper slice endpoint `P.rk {e}` of `P` at `e`. -/
def sliceBeta (P : Polymatroid α) (e : α) : ℕ := P.rk {e}

/-- Unfolded formula for `Polymatroid.sliceBeta`. -/
lemma sliceBeta_def (P : Polymatroid α) (e : α) : sliceBeta P e = P.rk {e} := rfl

/-- Lower slice endpoint is bounded above by the upper slice endpoint:
`sliceAlpha P e ≤ sliceBeta P e`. -/
lemma sliceAlpha_le_sliceBeta (P : Polymatroid α) (e : α) :
    sliceAlpha P e ≤ sliceBeta P e := P.sliceMin_le_rk_singleton e

/-- Slice index range `Finset.Icc (sliceAlpha P e) (sliceBeta P e)` of `P` at `e`. -/
def sliceRange (P : Polymatroid α) (e : α) : Finset ℕ :=
  Finset.Icc (sliceAlpha P e) (sliceBeta P e)

/-- Unfolded definition of `Polymatroid.sliceRange`. -/
lemma sliceRange_def (P : Polymatroid α) (e : α) :
    sliceRange P e = Finset.Icc (sliceAlpha P e) (sliceBeta P e) := rfl

/-- Membership characterization for `Polymatroid.sliceRange`. -/
@[simp, grind =] lemma mem_sliceRange_iff {P : Polymatroid α} {e : α} {j : ℕ} :
    j ∈ sliceRange P e ↔ sliceAlpha P e ≤ j ∧ j ≤ sliceBeta P e := Finset.mem_Icc

/-- The lower slice endpoint `sliceAlpha P e` lies in `sliceRange P e`. -/
lemma sliceAlpha_mem_sliceRange (P : Polymatroid α) (e : α) :
    sliceAlpha P e ∈ sliceRange P e :=
  mem_sliceRange_iff.mpr ⟨le_rfl, sliceAlpha_le_sliceBeta P e⟩

/-- The upper slice endpoint `sliceBeta P e` lies in `sliceRange P e`. -/
lemma sliceBeta_mem_sliceRange (P : Polymatroid α) (e : α) :
    sliceBeta P e ∈ sliceRange P e :=
  mem_sliceRange_iff.mpr ⟨sliceAlpha_le_sliceBeta P e, le_rfl⟩

/-- Cardinality of the slice range `sliceRange P e`. -/
lemma sliceRange_card (P : Polymatroid α) (e : α) :
    (sliceRange P e).card = sliceBeta P e - sliceAlpha P e + 1 := by
  rw [sliceRange_def, Nat.card_Icc]
  have hle := sliceAlpha_le_sliceBeta P e
  omega

/-- The `j`-slice of discrete bases of `P` at `e`: bases `a ∈ P.bases` satisfying `a e = j`. -/
def sliceBases (P : Polymatroid α) (e : α) (j : ℕ) : Set (α → ℕ) :=
  {a ∈ P.bases | a e = j}

/-- Unfolded definition of `Polymatroid.sliceBases`. -/
lemma sliceBases_def (P : Polymatroid α) (e : α) (j : ℕ) :
    sliceBases P e j = {a ∈ P.bases | a e = j} := rfl

/-- Membership characterization for `Polymatroid.sliceBases`. -/
@[simp, grind =] lemma mem_sliceBases_iff {P : Polymatroid α} {e : α} {j : ℕ} {a : α → ℕ} :
    a ∈ sliceBases P e j ↔ a ∈ P.bases ∧ a e = j := Iff.rfl

/-- Projected base set on `P.E \ {e}` obtained by zeroing out coordinate `e` on
`sliceBases P e j`. -/
def projBases (P : Polymatroid α) (e : α) (j : ℕ) : Set (α → ℕ) :=
  {b | ∃ a ∈ sliceBases P e j, b e = 0 ∧ ∀ x ≠ e, b x = a x}

/-- Unfolded definition of `Polymatroid.projBases`. -/
lemma projBases_def (P : Polymatroid α) (e : α) (j : ℕ) :
    projBases P e j = {b | ∃ a ∈ sliceBases P e j, b e = 0 ∧ ∀ x ≠ e, b x = a x} := rfl

/-- Membership characterization for `Polymatroid.projBases`. -/
@[simp, grind =] lemma mem_projBases_iff {P : Polymatroid α} {e : α} {j : ℕ} {b : α → ℕ} :
    b ∈ projBases P e j ↔ ∃ a ∈ sliceBases P e j, b e = 0 ∧ ∀ x ≠ e, b x = a x := Iff.rfl

/-- The `j`-th slice-projection of `P` along `e`, realized via elementary compression
`P.lCompress e j`. -/
def sliceProj (P : Polymatroid α) (e : α) (j : ℕ) : Polymatroid α :=
  P.lCompress e j

/-- Unfolded definition of `Polymatroid.sliceProj` as `P.lCompress e j`. -/
lemma sliceProj_def (P : Polymatroid α) (e : α) (j : ℕ) :
    sliceProj P e j = P.lCompress e j := rfl

/-- Ground set of a slice-projection `sliceProj P e j`. -/
@[simp] lemma sliceProj_ground (P : Polymatroid α) (e : α) (j : ℕ) :
    (sliceProj P e j).E = P.E \ {e} := P.lCompress_ground e j

/-- For `e ∈ P.E` and `j ∈ sliceRange P e`, the discrete bases of `sliceProj P e j` equal
`projBases P e j`. -/
theorem sliceProj_bases_eq_projBases (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ sliceRange P e) : (sliceProj P e j).bases = projBases P e j := by
  ext b
  obtain ⟨hmin, hmax⟩ := mem_sliceRange_iff.mp hj
  rw [sliceProj_def, mem_lCompress_bases_iff he hmin hmax b, mem_projBases_iff]
  simp only [mem_sliceBases_iff, and_assoc]

/-- Uniqueness of the slice-projection polymatroid: any polymatroid on `P.E \ {e}` with base set
`projBases P e j` (for `e ∈ P.E` and `j ∈ sliceRange P e`) equals `sliceProj P e j`. -/
theorem eq_sliceProj_of_bases_eq {P Q : Polymatroid α} {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ sliceRange P e) (hE : Q.E = P.E \ {e}) (hB : Q.bases = projBases P e j) :
    Q = sliceProj P e j :=
  eq_of_bases_eq (hE.trans (sliceProj_ground P e j).symm)
    (hB.trans (sliceProj_bases_eq_projBases P he hj).symm)

/-- The bottom slice-projection at `sliceAlpha P e` coincides with deleting `{e}`. -/
theorem sliceProj_sliceAlpha (P : Polymatroid α) (e : α) :
    sliceProj P e (sliceAlpha P e) = P.delete {e} :=
  P.lCompress_eq_delete_of_sliceMin e

/-- The top slice-projection at `sliceBeta P e` coincides with contracting `{e}`. -/
theorem sliceProj_sliceBeta (P : Polymatroid α) (e : α) :
    sliceProj P e (sliceBeta P e) = P.contract {e} :=
  P.lCompress_of_rk_le e le_rfl

/-- Rank function formula for `sliceProj P e j` on subsets `I ⊆ P.E \ {e}` when
`j ∈ sliceRange P e`. -/
theorem sliceProj_rk_of_mem_sliceRange (P : Polymatroid α) {e : α} {j : ℕ}
    (hj : j ∈ sliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e}) :
    (sliceProj P e j).rk I = min (P.rk I) (P.rk (insert e I) - j) :=
  P.lCompress_rk_of_le e j hI (mem_sliceRange_iff.mp hj).2

/-- For `j ∈ sliceRange P e`, the total rank of `sliceProj P e j` satisfies
`(sliceProj P e j).r + j = P.r`. -/
theorem sliceProj_r_add_of_mem_sliceRange (P : Polymatroid α) {e : α} {j : ℕ}
    (hj : j ∈ sliceRange P e) : (sliceProj P e j).r + j = P.r := by
  obtain ⟨hmin, hmax⟩ := mem_sliceRange_iff.mp hj
  rw [sliceProj_def, P.lCompress_r_of_le e hmax]
  have hadd := sliceAlpha_add_rk_sdiff P e
  have hjr : j ≤ P.r := hmax.trans (P.rk_le_r {e})
  have hle : P.r - j ≤ P.rk (P.E \ {e}) := by omega
  rw [min_eq_right hle]
  omega

/-- When `e ∈ P.E`, `j ∈ sliceRange P e`, and `sliceAlpha P e < j`, both `sliceProj P e j` and
`sliceProj P e (j - 1)` satisfy `(sliceProj P e k).r + k = P.r`. -/
theorem sliceProj_r_of_sliceAlpha_lt (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ sliceRange P e) (hlt : sliceAlpha P e < j) :
    (sliceProj P e j).r + j = P.r ∧ (sliceProj P e (j - 1)).r + (j - 1) = P.r := by
  obtain ⟨_, hmax⟩ := mem_sliceRange_iff.mp hj
  have hj_sub : j - 1 ∈ sliceRange P e :=
    mem_sliceRange_iff.mpr ⟨by omega, by omega⟩
  have h1 := sliceProj_rk_of_mem_sliceRange P hj (Subset.rfl : P.E \ {e} ⊆ P.E \ {e})
  have hr : (sliceProj P e j).rk (P.E \ {e}) = (sliceProj P e j).r := by
    rw [← sliceProj_ground P e j, rk_ground]
  have hins : insert e (P.E \ {e}) = P.E := by
    rw [insert_sdiff_singleton, insert_eq_of_mem he]
  rw [hr, hins, rk_ground] at h1
  have hadd := sliceAlpha_add_rk_sdiff P e
  have hjr : j ≤ P.r := hmax.trans (P.rk_le_r {e})
  rw [min_eq_right (by omega)] at h1
  exact ⟨by omega, sliceProj_r_add_of_mem_sliceRange P hj_sub⟩

end SliceProjections

/-! ### 3. Connectedness, Slice-Range Lower Bound, and Matroids -/

section ConnectedRange

variable {α : Type*}

/-- If `P` has at least two ground elements, `e ∈ P.E`, and `(P.sliceRange e).card = 1`, then
`{e}` defines a `1`-separation of `P`. -/
theorem isOneSeparation_singleton_of_sliceRange_card_eq_one {P : Polymatroid α}
    (hcard : 2 ≤ P.E.ncard) {e : α} (he : e ∈ P.E) (hT : (sliceRange P e).card = 1) :
    IsOneSeparation P {e} := by
  have hcard_eq := sliceRange_card P e
  have hle := sliceAlpha_le_sliceBeta P e
  have hab : sliceAlpha P e = sliceBeta P e := by omega
  have hadd := sliceAlpha_add_rk_sdiff P e
  rw [hab, sliceBeta_def] at hadd
  refine ⟨⟨singleton_subset_iff.mpr he, hadd⟩, singleton_nonempty e, fun heq ↦ ?_⟩
  have hnc := congr_arg Set.ncard heq
  rw [ncard_singleton] at hnc
  omega

/-- In any connected polymatroid `P` with at least two ground elements, `2 ≤ (sliceRange P e).card`
for every `e ∈ P.E`. -/
theorem sliceRange_card_ge_two_of_connected {P : Polymatroid α} (hP : P.Connected)
    (hcard : 2 ≤ P.E.ncard) {e : α} (he : e ∈ P.E) : 2 ≤ (sliceRange P e).card := by
  have hcard_eq := sliceRange_card P e
  have hle := sliceAlpha_le_sliceBeta P e
  by_contra hlt
  have h1 : (sliceRange P e).card = 1 := by omega
  exact Connected.not_isOneSeparation hP {e}
    (isOneSeparation_singleton_of_sliceRange_card_eq_one hcard he h1)

/-- In any connected polymatroid `P` with at least two ground elements,
`sliceAlpha P e < sliceBeta P e` for every `e ∈ P.E`. -/
theorem sliceAlpha_lt_sliceBeta_of_connected {P : Polymatroid α} (hP : P.Connected)
    (hcard : 2 ≤ P.E.ncard) {e : α} (he : e ∈ P.E) : sliceAlpha P e < sliceBeta P e := by
  have htwo := sliceRange_card_ge_two_of_connected hP hcard he
  have hcard_eq := sliceRange_card P e
  have hle := sliceAlpha_le_sliceBeta P e
  omega

/-- In a connected finite matroid `M` with at least two ground elements, every `e ∈ M.E` has
`sliceBeta (ofMatroid M) e = 1`. -/
theorem ofMatroid_sliceBeta_eq_one_of_connected {M : Matroid α} [M.Finite] (hM : M.Connected)
    (hcard : 2 ≤ M.E.ncard) {e : α} (he : e ∈ M.E) :
    sliceBeta (ofMatroid M) e = 1 := by
  have hconn : (ofMatroid M).Connected := (ofMatroid_connected_iff M).mpr hM
  have hnot : ¬ (ofMatroid M).IsLoop e :=
    hconn.not_isLoop_of_two_le_ncard (by simpa using hcard) e
  have hne0 : (ofMatroid M).rk {e} ≠ 0 := fun h0 ↦ hnot ⟨by simpa using he, h0⟩
  have hle1 : (ofMatroid M).rk {e} ≤ 1 :=
    (ofMatroid_isKPolymatroid_one M) e (by simpa using he)
  rw [sliceBeta_def]
  omega

/-- In a connected finite matroid `M` with at least two ground elements, every `e ∈ M.E` has
`sliceAlpha (ofMatroid M) e = 0`. -/
theorem ofMatroid_sliceAlpha_eq_zero_of_connected {M : Matroid α} [M.Finite] (hM : M.Connected)
    (hcard : 2 ≤ M.E.ncard) {e : α} (he : e ∈ M.E) :
    sliceAlpha (ofMatroid M) e = 0 := by
  have hconn : (ofMatroid M).Connected := (ofMatroid_connected_iff M).mpr hM
  have hlt := sliceAlpha_lt_sliceBeta_of_connected hconn (by simpa using hcard)
    (by simpa using he)
  have hbeta := ofMatroid_sliceBeta_eq_one_of_connected hM hcard he
  omega

/-- In a connected finite matroid `M` with at least two ground elements, every `e ∈ M.E` has
`(sliceRange (ofMatroid M) e).card = 2`. -/
theorem ofMatroid_sliceRange_card_eq_two_of_connected {M : Matroid α} [M.Finite]
    (hM : M.Connected) (hcard : 2 ≤ M.E.ncard) {e : α} (he : e ∈ M.E) :
    (sliceRange (ofMatroid M) e).card = 2 := by
  rw [sliceRange_card, ofMatroid_sliceBeta_eq_one_of_connected hM hcard he,
    ofMatroid_sliceAlpha_eq_zero_of_connected hM hcard he]

end ConnectedRange

/-! ### 4. Dual Slice-Projection Parameters -/

section DualSlice

variable {α : Type*}

/-- Lower slice endpoint of the natural dual `P.dual` at `e`. -/
noncomputable def dualSliceAlpha (P : Polymatroid α) (e : α) : ℕ := sliceAlpha P.dual e

/-- Unfolded definition of `Polymatroid.dualSliceAlpha`. -/
lemma dualSliceAlpha_def (P : Polymatroid α) (e : α) :
    dualSliceAlpha P e = sliceAlpha P.dual e := rfl

/-- Upper slice endpoint of the natural dual `P.dual` at `e`. -/
noncomputable def dualSliceBeta (P : Polymatroid α) (e : α) : ℕ := sliceBeta P.dual e

/-- Unfolded definition of `Polymatroid.dualSliceBeta`. -/
lemma dualSliceBeta_def (P : Polymatroid α) (e : α) :
    dualSliceBeta P e = sliceBeta P.dual e := rfl

/-- Slice index range `sliceRange P.dual e` of the natural dual `P.dual` at `e`. -/
noncomputable def dualSliceRange (P : Polymatroid α) (e : α) : Finset ℕ := sliceRange P.dual e

/-- Unfolded definition of `Polymatroid.dualSliceRange`. -/
lemma dualSliceRange_def (P : Polymatroid α) (e : α) :
    dualSliceRange P e = sliceRange P.dual e := rfl

/-- Membership characterization for `Polymatroid.dualSliceRange`. -/
@[simp, grind =] lemma mem_dualSliceRange_iff {P : Polymatroid α} {e : α} {j : ℕ} :
    j ∈ dualSliceRange P e ↔ dualSliceAlpha P e ≤ j ∧ j ≤ dualSliceBeta P e :=
  mem_sliceRange_iff

/-- For `e ∈ P.E`, the lower dual slice endpoint vanishes: `dualSliceAlpha P e = 0`. -/
lemma dualSliceAlpha_eq_zero (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    dualSliceAlpha P e = 0 := by
  rw [dualSliceAlpha_def, sliceAlpha_def, dual_ground, P.dual_rk_sdiff_singleton he, Nat.sub_self]

/-- Subtraction-free identity relating the upper dual slice endpoint to primal slice endpoints:
for `e ∈ P.E`, `dualSliceBeta P e + sliceAlpha P e = sliceBeta P e`. -/
lemma dualSliceBeta_add_sliceAlpha (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    dualSliceBeta P e + sliceAlpha P e = sliceBeta P e := by
  have h1 := P.dual_rk_singleton_add_r he
  have h2 := sliceAlpha_add_rk_sdiff P e
  rw [dualSliceBeta_def, sliceBeta_def, sliceBeta_def]
  omega

/-- For `e ∈ P.E`, `dualSliceBeta P e = sliceBeta P e - sliceAlpha P e`. -/
lemma dualSliceBeta_eq (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    dualSliceBeta P e = sliceBeta P e - sliceAlpha P e := by
  have h := dualSliceBeta_add_sliceAlpha P he
  omega

/-- The dual slice range `dualSliceRange P e` and primal slice range `sliceRange P e` have equal
cardinalities. -/
lemma dualSliceRange_card_eq (P : Polymatroid α) (e : α) :
    (dualSliceRange P e).card = (sliceRange P e).card := by
  by_cases he : e ∈ P.E
  · rw [dualSliceRange_def, sliceRange_card, sliceRange_card, ← dualSliceAlpha_def,
      ← dualSliceBeta_def, dualSliceAlpha_eq_zero P he, dualSliceBeta_eq P he, Nat.sub_zero]
  · have he_dual : e ∉ P.dual.E := by simpa using he
    have ha : sliceAlpha P e = 0 := by
      have h := sliceAlpha_add_rk_sdiff P e
      rw [sdiff_singleton_eq_self he, rk_ground] at h
      omega
    have hb : sliceBeta P e = 0 := by
      rw [sliceBeta_def, P.rk_singleton_eq_zero_of_notMem he]
    have hda : dualSliceAlpha P e = 0 := by
      have h := sliceAlpha_add_rk_sdiff P.dual e
      rw [sdiff_singleton_eq_self he_dual, rk_ground, ← dualSliceAlpha_def] at h
      omega
    have hdb : dualSliceBeta P e = 0 := by
      rw [dualSliceBeta_def, sliceBeta_def, P.dual.rk_singleton_eq_zero_of_notMem he_dual]
    rw [dualSliceRange_def, sliceRange_card, sliceRange_card, ← dualSliceAlpha_def,
      ← dualSliceBeta_def, ha, hb, hda, hdb]

/-- For `e ∈ P.E`, any dual slice index `j ∈ dualSliceRange P e` satisfies `j ≤ P.rk {e}`. -/
lemma le_rk_singleton_of_mem_dualSliceRange (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) : j ≤ P.rk {e} := by
  have hle := (mem_dualSliceRange_iff.mp hj).2
  have hadd := dualSliceBeta_add_sliceAlpha P he
  rw [sliceBeta_def] at hadd
  omega

/-- For `e ∈ P.E` and `j ∈ dualSliceRange P e`, the reflected index `P.rk {e} - j` belongs to
`sliceRange P e`. -/
lemma rk_singleton_sub_mem_sliceRange (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ∈ dualSliceRange P e) : P.rk {e} - j ∈ sliceRange P e := by
  have hle := (mem_dualSliceRange_iff.mp hj).2
  have hadd := dualSliceBeta_add_sliceAlpha P he
  rw [sliceBeta_def] at hadd
  rw [mem_sliceRange_iff, sliceBeta_def]
  omega

/-- For `e ∈ P.E` and `j ≤ P.rk {e}`, `P.rk {e} - j ∈ sliceRange P e` if and only if
`j ∈ dualSliceRange P e`. -/
lemma rk_singleton_sub_mem_sliceRange_iff (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ≤ P.rk {e}) : P.rk {e} - j ∈ sliceRange P e ↔ j ∈ dualSliceRange P e := by
  have h0 := dualSliceAlpha_eq_zero P he
  have hadd := dualSliceBeta_add_sliceAlpha P he
  rw [sliceBeta_def] at hadd
  rw [mem_sliceRange_iff, mem_dualSliceRange_iff, sliceBeta_def]
  omega

/-- For `e ∈ P.E` and `j ≤ P.rk {e}`, `P.rk {e} - j ∈ dualSliceRange P e` if and only if
`j ∈ sliceRange P e`. -/
lemma rk_singleton_sub_mem_dualSliceRange_iff (P : Polymatroid α) {e : α} (he : e ∈ P.E) {j : ℕ}
    (hj : j ≤ P.rk {e}) : P.rk {e} - j ∈ dualSliceRange P e ↔ j ∈ sliceRange P e := by
  have h0 := dualSliceAlpha_eq_zero P he
  have hadd := dualSliceBeta_add_sliceAlpha P he
  rw [sliceBeta_def] at hadd
  rw [mem_sliceRange_iff, mem_dualSliceRange_iff, sliceBeta_def]
  omega

end DualSlice

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Counterexample showing `2 ≤ P.E.ncard` is necessary for `|T_e| ≥ 2` in connected
polymatroids: a single-element polymatroid on any nonempty carrier is connected yet has
`(P.sliceRange e).card = 1` and admits no `1`-separation. -/
theorem exists_connected_singleton_sliceRange_card_eq_one (α : Type*) [Nonempty α] :
    ∃ (P : Polymatroid α) (e : α),
      P.Connected ∧ P.E.ncard = 1 ∧ e ∈ P.E ∧
        (sliceRange P e).card = 1 ∧ ¬ IsOneSeparation P {e} := by
  obtain ⟨e⟩ := ‹Nonempty α›
  let P := singleton e 1
  have he : e ∈ P.E := mem_singleton e
  have hcard : P.E.ncard = 1 := by simp [P]
  have hconn : P.Connected := connected_of_ncard_le_one (by omega)
  have ha : sliceAlpha P e = 1 := by simp [sliceAlpha_def, P]
  have hb : sliceBeta P e = 1 := by simp [sliceBeta_def, P]
  refine ⟨P, e, hconn, hcard, he, ?_, Connected.not_isOneSeparation hconn {e}⟩
  rw [sliceRange_card, ha, hb]

/-- Counterexample showing `2 ≤ M.E.ncard` is necessary for `|T_e| = 2` in connected matroids:
the single-element free matroid on any nonempty carrier is connected yet has `sliceAlpha = 1` and
`sliceRange` cardinality `1`. -/
theorem exists_ofMatroid_connected_singleton_sliceRange_card_eq_one (α : Type*) [Nonempty α] :
    ∃ (M : Matroid α) (_ : M.Finite) (e : α),
      M.Connected ∧ M.E.ncard = 1 ∧ e ∈ M.E ∧
        sliceAlpha (ofMatroid M) e = 1 ∧ (sliceRange (ofMatroid M) e).card = 1 := by
  obtain ⟨e⟩ := ‹Nonempty α›
  let M : Matroid α := Matroid.freeOn {e}
  have hfin : M.Finite := ⟨finite_singleton e⟩
  have hconn : M.Connected := Matroid.freeOn_singleton_connected e
  have he : e ∈ M.E := by simp [M]
  have hcard : M.E.ncard = 1 := by simp [M]
  have hcompl : (ofMatroid M).E \ {e} = ∅ := by simp [M]
  have hind : M.Indep {e} := Matroid.freeOn_indep_iff.mpr Subset.rfl
  have hrke : M.rk {e} = 1 := by rw [hind.rk_eq_ncard, ncard_singleton]
  have hr : (ofMatroid M).r = 1 := by
    rw [ofMatroid_r, ← Matroid.rk_ground, Matroid.freeOn_ground, hrke]
  have ha : sliceAlpha (ofMatroid M) e = 1 := by
    rw [sliceAlpha_def, hcompl, rk_empty, hr]
  have hb : sliceBeta (ofMatroid M) e = 1 := by
    rw [sliceBeta_def, ofMatroid_rk, hrke]
  refine ⟨M, hfin, e, hconn, hcard, he, ha, ?_⟩
  rw [sliceRange_card, ha, hb]

/-- Non-vacuity witness for proper intermediate slice-projections on any nontrivial carrier `α`. -/
theorem exists_proper_sliceProj (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e : α) (j : ℕ) (b : α → ℕ),
      e ∈ P.E ∧ sliceAlpha P e < j ∧ j < sliceBeta P e ∧ j ∈ sliceRange P e ∧
        b ∈ projBases P e j ∧ b ∈ (sliceProj P e j).bases ∧
        sliceProj P e j ≠ P.delete {e} ∧ sliceProj P e j ≠ P.contract {e} := by
  obtain ⟨P, e, j, b, he, _, hlt1, hlt2, hb, hdel, hcon⟩ :=
    exists_lCompress_proper_slice_bases α
  have hj : j ∈ sliceRange P e :=
    mem_sliceRange_iff.mpr ⟨hlt1.le, hlt2.le⟩
  refine ⟨P, e, j, b, he, hlt1, hlt2, hj, ?_, hb, hdel, hcon⟩
  rwa [← sliceProj_bases_eq_projBases P he hj]

end Witnesses

end Papers.arxiv_2606_22819
