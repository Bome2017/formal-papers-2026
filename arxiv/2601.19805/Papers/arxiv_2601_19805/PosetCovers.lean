module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofía Garzón Mora, Christian Haase,
   "Containments of Tensor Network Varieties", arXiv:2601.19805v1,
   https://arxiv.org/abs/2601.19805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Pairwise.Basic
public import Papers.arxiv_2601_19805.Trees

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Disjoint DOAD Covers, Poset Covering Bounds, and Integer Programming Covers

Combinatorial DOAD-covering theory from Sections 2.4, 3.1, and 5.2 of Sofía Garzón Mora and
Christian Haase, *Containments of Tensor Network Varieties* (`arXiv:2601.19805v1`): DOAD set
interactions, 3-leaf DOAD completeness, Lemma 2.8 and disjoint subcover extraction, the `⌊|L| / 2⌋`
cover bound (Proposition 3.2), `posetCoverBound` and `posetExponent` (Theorem 3.3), and the `{0, 1}`
integer program `IPSolution` (`IP(𝒯, 𝒯')` in Section 5.2).

## Main declarations

* `Papers.arxiv_2601_19805.FullBinaryTree.all_subsets_mem_doadSets_of_card_le_three`,
  `Papers.arxiv_2601_19805.FullBinaryTree.pairwise_disjoint_of_minimal_doad_cover`,
  `Papers.arxiv_2601_19805.FullBinaryTree.exists_disjoint_subcover_of_doad_cover`
* `Papers.arxiv_2601_19805.FullBinaryTree.IsDoadCoverable`,
  `Papers.arxiv_2601_19805.FullBinaryTree.trivial_doad_cover`
* `Papers.arxiv_2601_19805.posetCoverBound`, `Papers.arxiv_2601_19805.posetExponent`,
  `Papers.arxiv_2601_19805.posetCoverBound_covers`,
  `Papers.arxiv_2601_19805.posetExponent_covers`,
  `Papers.arxiv_2601_19805.literalPosetTerm3_le_two`
* `Papers.arxiv_2601_19805.IPSolution`, `Papers.arxiv_2601_19805.IPSolution.doad_cover`,
  `Papers.arxiv_2601_19805.IPSolution.pos_of_three_le_card`,
  `Papers.arxiv_2601_19805.IPSolution.ofDoadCovers`,
  `Papers.arxiv_2601_19805.nonempty_ipSolution_iff`

## Source correspondence & errata

* Section 2.4 (`main.tex` lines 538–563), Proposition 3.2 (`main.tex` lines 706–718), Theorem 3.3
  (`main.tex` lines 739–784), and Section 5.2 (`main.tex` lines 1293–1395).
* Errata note: `𝒯_{≤ ⋁(L \ S)} ∩ 𝒯_{≥ S}` in printed Theorem 3.3 has unique maximum `⋁(L \ S)`
  whenever nonempty (`literalPosetTerm3_le_two`); `posetCoverBound` uses `\ 𝒯_{≥ L \ S}` so that
  `↓v ⊆ S` as in lines 779–781. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_19805

open Function

universe u

private theorem exists_mem_ne_of_one_lt_card {α : Type*} {s : Finset α} (hs : 1 < s.card)
    (r : α) : ∃ x ∈ s, x ≠ r := by
  classical
  by_contra! hall
  have hle := Finset.card_le_card (t := {r}) fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
  simp at hle; omega

namespace FullBinaryTree

variable {L : Type u}

/-! ### Section 2.4: DOAD Set Interactions, 3-Leaf Completeness, and Lemma 2.8 -/

/-- Two anti-descendant sets `↑v, ↑w` cover `L` or are comparable (`main.tex` lines 552–553). -/
theorem union_eq_univ_or_subset_antiDescendantLeaves (T : FullBinaryTree L) (v w : T.Vertex) :
    T.antiDescendantLeaves v ∪ T.antiDescendantLeaves w = Set.univ ∨
      T.antiDescendantLeaves v ⊆ T.antiDescendantLeaves w ∨
      T.antiDescendantLeaves w ⊆ T.antiDescendantLeaves v := by
  rw [T.antiDescendantLeaves_def v, T.antiDescendantLeaves_def w]
  rcases T.disjoint_or_subset_descendantLeaves v w with hdisj | hvw | hwv
  · rw [← Set.compl_inter, hdisj.inter_eq, Set.compl_empty]; exact Or.inl rfl
  · exact Or.inr (Or.inr (Set.compl_subset_compl.mpr hvw))
  · exact Or.inr (Or.inl (Set.compl_subset_compl.mpr hwv))

/-- If `w ≤ v` in `𝒯`, then `↓v ∪ ↑w = L` (`main.tex` lines 554–555). -/
theorem descendantLeaves_union_antiDescendantLeaves_eq_univ (T : FullBinaryTree L) {v w : T.Vertex}
    (hwv : w ≤ v) : T.descendantLeaves v ∪ T.antiDescendantLeaves w = Set.univ := by
  ext ℓ; simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hℓ : ℓ ∈ T.descendantLeaves w
  · exact Or.inl (T.descendantLeaves_mono hwv hℓ)
  · rw [T.antiDescendantLeaves_def]; exact Or.inr hℓ

/-- If `v` and `w` are incomparable in `𝒯`, then `↓v ⊆ ↑w` (`main.tex` lines 556–557). -/
theorem descendantLeaves_subset_antiDescendantLeaves_of_incomparable (T : FullBinaryTree L)
    {v w : T.Vertex} (hvw : ¬ v ≤ w) (hwv : ¬ w ≤ v) :
    T.descendantLeaves v ⊆ T.antiDescendantLeaves w := fun ℓ hℓv ↦
  (T.mem_antiDescendantLeaves_iff w ℓ).mpr fun hℓw ↦
    (T.le_total_of_ge ((T.mem_descendantLeaves_iff v ℓ).mp hℓv) hℓw).elim hvw hwv

/-- `↓v` and `↑w` are disjoint if and only if `v ≤ w` (`main.tex` lines 559–562). -/
theorem disjoint_descendantLeaves_antiDescendantLeaves_iff (T : FullBinaryTree L)
    (v w : T.Vertex) :
    Disjoint (T.descendantLeaves v) (T.antiDescendantLeaves w) ↔ v ≤ w := by
  rw [T.antiDescendantLeaves_def, Set.disjoint_compl_right_iff_subset,
    ← T.le_iff_descendantLeaves_subset]

/-- If `v ≤ w` in `𝒯`, then `↓v` and `↑w` are disjoint (`main.tex` lines 559–562). -/
theorem disjoint_descendantLeaves_antiDescendantLeaves_of_le (T : FullBinaryTree L)
    {v w : T.Vertex} (hvw : v ≤ w) :
    Disjoint (T.descendantLeaves v) (T.antiDescendantLeaves w) :=
  (T.disjoint_descendantLeaves_antiDescendantLeaves_iff v w).mpr hvw

/-- Any two sets `A, B ∈ DOAD(𝒯)` are disjoint, cover `L`, or satisfy `A ⊆ B` or `B ⊆ A`. -/
theorem disjoint_or_union_eq_univ_or_subset_of_mem_doadSets (T : FullBinaryTree L)
    {A B : Set L} (hA : A ∈ T.doadSets) (hB : B ∈ T.doadSets) :
    Disjoint A B ∨ A ∪ B = Set.univ ∨ A ⊆ B ∨ B ⊆ A := by
  rcases (T.mem_doadSets_iff A).mp hA with ⟨v, rfl | rfl⟩ <;>
    rcases (T.mem_doadSets_iff B).mp hB with ⟨w, rfl | rfl⟩
  · exact (T.disjoint_or_subset_descendantLeaves v w).imp id (Or.inr ∘ id)
  · by_cases hvw : v ≤ w
    · exact Or.inl (T.disjoint_descendantLeaves_antiDescendantLeaves_of_le hvw)
    · by_cases hwv : w ≤ v
      · exact Or.inr (Or.inl (T.descendantLeaves_union_antiDescendantLeaves_eq_univ hwv))
      · exact Or.inr (Or.inr (Or.inl
          (T.descendantLeaves_subset_antiDescendantLeaves_of_incomparable hvw hwv)))
  · by_cases hwv : w ≤ v
    · exact Or.inl (T.disjoint_descendantLeaves_antiDescendantLeaves_of_le hwv).symm
    · by_cases hvw : v ≤ w
      · rw [Set.union_comm]
        exact Or.inr (Or.inl (T.descendantLeaves_union_antiDescendantLeaves_eq_univ hvw))
      · exact Or.inr (Or.inr (Or.inr
          (T.descendantLeaves_subset_antiDescendantLeaves_of_incomparable hwv hvw)))
  · exact Or.inr (T.union_eq_univ_or_subset_antiDescendantLeaves v w)

/-- On any leaf set `L` with `|L| ≤ 3`, every subset of `L` belongs to `DOAD(𝒯)` (`main.tex` lines
538–539). -/
theorem all_subsets_mem_doadSets_of_card_le_three [Fintype L] (hL : Fintype.card L ≤ 3)
    (T : FullBinaryTree L) (S : Set L) : S ∈ T.doadSets := by
  classical
  let A : Finset L := Finset.univ.filter (· ∈ S)
  let B : Finset L := Finset.univ.filter (· ∉ S)
  have hsum : A.card + B.card = Fintype.card L := by
    simpa [A, B] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
      (p := (· ∈ S))
  rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ B.card = 1 ∨ B.card = 0) with h0 | h1 | hc1 | hc0
  · have hA := Finset.card_eq_zero.mp h0
    have hempty : S = ∅ := by ext x; simp [A, Finset.ext_iff] at hA; simp [hA x]
    exact hempty ▸ T.antiDescendantLeaves_root ▸ T.antiDescendantLeaves_mem_doadSets T.root
  · obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp h1
    have hsingle : S = {ℓ} := by ext x; simpa [A] using Finset.ext_iff.mp hℓ x
    exact hsingle ▸ T.singleton_mem_doadSets ℓ
  · obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp hc1
    have hsingle : Sᶜ = {ℓ} := by ext x; simpa [B] using Finset.ext_iff.mp hℓ x
    exact (T.compl_mem_doadSets_iff S).mp (hsingle ▸ T.singleton_mem_doadSets ℓ)
  · have hB := Finset.card_eq_zero.mp hc0
    have huniv : S = Set.univ := by ext x; simp [B, Finset.ext_iff] at hB; simp [hB x]
    exact huniv ▸ T.descendantLeaves_root ▸ T.descendantLeaves_mem_doadSets T.root

private theorem exists_disjoint_subfinset_aux {ι : Type*} (T : FullBinaryTree L) {S : Set L}
    (hS : S ≠ Set.univ) (F : ι → Set L) (hF : ∀ i, F i ∈ T.doadSets) :
    ∀ (n : ℕ) (I : Finset ι), I.card = n → S = (⋃ i ∈ I, F i) →
      ∃ J ⊆ I, S = (⋃ i ∈ J, F i) ∧ (J : Set ι).PairwiseDisjoint F := by
  classical
  have herase : ∀ (I : Finset ι) {a b : ι}, b ∈ I → a ≠ b → F a ⊆ F b →
      (⋃ m ∈ I, F m) = ⋃ m ∈ I.erase a, F m := by
    intro I a b hb hab hsub
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun m hm ↦ ?_)
      (Set.iUnion₂_subset fun m hm ↦ Set.subset_biUnion_of_mem (Finset.mem_of_mem_erase hm))
    by_cases hma : m = a
    · subst hma
      exact Set.Subset.trans hsub
        (Set.subset_biUnion_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩))
    · exact Set.subset_biUnion_of_mem (Finset.mem_erase.mpr ⟨hma, hm⟩)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hcard hunion
    by_cases hpd : (I : Set ι).PairwiseDisjoint F
    · exact ⟨I, Finset.Subset.refl I, hunion, hpd⟩
    · simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, not_forall] at hpd
      rcases hpd with ⟨i, hi, j, hj, hij, hndisj⟩
      rcases T.disjoint_or_union_eq_univ_or_subset_of_mem_doadSets (hF i) (hF j) with
        hdisj | huniv | hsub_ij | hsub_ji
      · exact False.elim (hndisj hdisj)
      · exfalso; apply hS; apply Set.eq_univ_of_univ_subset; rw [← huniv, hunion]
        exact Set.union_subset (Set.subset_biUnion_of_mem hi) (Set.subset_biUnion_of_mem hj)
      · obtain ⟨J, hJI, hJu, hJp⟩ := ih (I.erase i).card (hcard ▸ Finset.card_erase_lt_of_mem hi)
          (I.erase i) rfl (hunion.trans (herase I hj hij hsub_ij))
        exact ⟨J, Finset.Subset.trans hJI (Finset.erase_subset i I), hJu, hJp⟩
      · obtain ⟨J, hJI, hJu, hJp⟩ := ih (I.erase j).card (hcard ▸ Finset.card_erase_lt_of_mem hj)
          (I.erase j) rfl (hunion.trans (herase I hi hij.symm hsub_ji))
        exact ⟨J, Finset.Subset.trans hJI (Finset.erase_subset j I), hJu, hJp⟩

/-- **Lemma 2.8** (`lem: disjointdoads`, `main.tex` lines 541–563): if `S ≠ L` is covered by `k`
DOAD sets `S₀, …, S_{k-1}` with `k` minimal, then the `Sᵢ` are pairwise disjoint. -/
theorem pairwise_disjoint_of_minimal_doad_cover (T : FullBinaryTree L) {S : Set L}
    (hS : S ≠ Set.univ) {k : ℕ} (S_cov : Fin k → Set L) (hdoad : ∀ i, S_cov i ∈ T.doadSets)
    (hunion : S = ⋃ i, S_cov i)
    (hmin : ∀ k' < k, ∀ T_cov : Fin k' → Set L, (∀ j, T_cov j ∈ T.doadSets) → S ≠ ⋃ j, T_cov j) :
    Pairwise (Disjoint on S_cov) := by
  obtain ⟨J, hJU, hJu, hJp⟩ := exists_disjoint_subfinset_aux T hS S_cov hdoad
    (Finset.univ : Finset (Fin k)).card Finset.univ rfl (by simpa using hunion)
  have hJeq : J = Finset.univ := by
    by_contra hne
    have hlt : Fintype.card J < k := by
      rw [Fintype.card_coe]; exact lt_of_lt_of_le (Finset.card_lt_card
        (lt_of_le_of_ne hJU hne)) (by simp)
    let e := Fintype.equivFin J
    refine hmin (Fintype.card J) hlt (fun m ↦ S_cov (e.symm m).1) (fun m ↦ hdoad _) ?_
    rw [hJu]; ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨e ⟨i, hi⟩, by simpa using hx⟩,
      fun ⟨m, hx⟩ ↦ ⟨(e.symm m).1, (e.symm m).2, hx⟩⟩
  intro i j hij
  exact hJp (by simp [hJeq]) (by simp [hJeq]) hij

/-- From any finite cover of `S ≠ L` by descendant/anti-descendant sets of `𝒯`, one can extract a
pairwise disjoint subcover (`main.tex` lines 541–563, 594–595). -/
theorem exists_disjoint_subcover_of_doad_cover (T : FullBinaryTree L) {S : Set L}
    (hS : S ≠ Set.univ) {c : ℕ} (v : Fin c → T.Vertex) (useDesc : Fin c → Bool)
    (hcov : S = ⋃ i : Fin c,
      if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)) :
    ∃ I : Finset (Fin c),
      S = (⋃ i ∈ I,
        if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)) ∧
      (I : Set (Fin c)).PairwiseDisjoint
        (fun i ↦ if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)) := by
  let F : Fin c → Set L :=
    fun i ↦ if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i)
  have hF : ∀ i, F i ∈ T.doadSets := fun i ↦ by
    cases h : useDesc i <;>
      simp [F, h, T.descendantLeaves_mem_doadSets, T.antiDescendantLeaves_mem_doadSets]
  obtain ⟨J, _, hJu, hJp⟩ := exists_disjoint_subfinset_aux T hS F hF
    (Finset.univ : Finset (Fin c)).card Finset.univ rfl (by simpa [F] using hcov)
  exact ⟨J, hJu, hJp⟩

/-! ### Finite DOAD Coverability and Proposition 3.2 Combinatorics -/

/-- `S ⊆ L` is a union of at most `c` DOAD sets of `𝒯` (`main.tex` lines 575–576). -/
def IsDoadCoverable (T : FullBinaryTree L) (c : ℕ) (S : Set L) : Prop :=
  ∃ k : ℕ, k ≤ c ∧ ∃ S_cov : Fin k → Set L, (∀ i, S_cov i ∈ T.doadSets) ∧ S = ⋃ i, S_cov i

theorem IsDoadCoverable_def (T : FullBinaryTree L) (c : ℕ) (S : Set L) :
    T.IsDoadCoverable c S ↔
      ∃ k : ℕ, k ≤ c ∧ ∃ S_cov : Fin k → Set L, (∀ i, S_cov i ∈ T.doadSets) ∧ S = ⋃ i, S_cov i :=
  by rfl

/-- `IsDoadCoverable c S` holds iff `S` is a union of `c` chosen descendant/anti-descendant sets. -/
theorem isDoadCoverable_iff_fin_cover (T : FullBinaryTree L) (c : ℕ) (S : Set L) :
    T.IsDoadCoverable c S ↔
      ∃ (v : Fin c → T.Vertex) (useDesc : Fin c → Bool),
        S = ⋃ i : Fin c,
          if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i) := by
  classical
  constructor
  · rintro ⟨k, hkc, S_cov, hdoad, rfl⟩
    have hdoad' := fun i ↦ (T.mem_doadSets_iff (S_cov i)).mp (hdoad i)
    let u : Fin k → T.Vertex := fun i ↦ (hdoad' i).choose
    let v : Fin c → T.Vertex := fun j ↦ if h : j.1 < k then u ⟨j.1, h⟩ else T.root
    let useDesc : Fin c → Bool := fun j ↦
      if h : j.1 < k then decide (S_cov ⟨j.1, h⟩ = T.descendantLeaves (u ⟨j.1, h⟩)) else false
    have hslot : ∀ (j : Fin c) (h : j.1 < k),
        (if useDesc j then T.descendantLeaves (v j) else T.antiDescendantLeaves (v j)) =
          S_cov ⟨j.1, h⟩ := fun j h ↦ by
      by_cases hdesc : S_cov ⟨j.1, h⟩ = T.descendantLeaves (u ⟨j.1, h⟩)
      · simp [v, useDesc, h, hdesc]
      · have hanti := ((hdoad' ⟨j.1, h⟩).choose_spec).resolve_left hdesc
        have hfalse : useDesc j = false := by simp [useDesc, h, hdesc]
        have hv : v j = u ⟨j.1, h⟩ := by simp [v, h]
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hv, hanti.symm]
    refine ⟨v, useDesc, Set.Subset.antisymm (Set.iUnion_subset fun i ↦ ?_)
      (Set.iUnion_subset fun j ↦ ?_)⟩
    · let j : Fin c := ⟨i.1, lt_of_lt_of_le i.2 hkc⟩
      exact (hslot j i.2) ▸ Set.subset_iUnion
        (fun m ↦ if useDesc m then T.descendantLeaves (v m) else T.antiDescendantLeaves (v m)) j
    · by_cases h : j.1 < k
      · rw [hslot j h]; exact Set.subset_iUnion S_cov ⟨j.1, h⟩
      · simp [v, useDesc, h]
  · rintro ⟨v, useDesc, rfl⟩
    refine ⟨c, le_rfl,
      fun i ↦ if useDesc i then T.descendantLeaves (v i) else T.antiDescendantLeaves (v i),
      fun i ↦ ?_, rfl⟩
    cases h : useDesc i <;>
      simp [h, T.descendantLeaves_mem_doadSets, T.antiDescendantLeaves_mem_doadSets]

/-- Monotonicity of `IsDoadCoverable` in the cover-size bound. -/
theorem IsDoadCoverable.mono {T : FullBinaryTree L} {c₁ c₂ : ℕ} {S : Set L}
    (h : T.IsDoadCoverable c₁ S) (hle : c₁ ≤ c₂) : T.IsDoadCoverable c₂ S := by
  rcases h with ⟨k, hkc₁, S_cov, hdoad, hunion⟩; exact ⟨k, le_trans hkc₁ hle, S_cov, hdoad, hunion⟩

/-- The empty leaf set is covered by `0` (hence at most `c`) DOAD sets. -/
@[simp]
theorem isDoadCoverable_empty (T : FullBinaryTree L) (c : ℕ) : T.IsDoadCoverable c ∅ :=
  ⟨0, Nat.zero_le c, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- A nonempty leaf set cannot be covered by `0` DOAD sets. -/
theorem not_isDoadCoverable_zero_of_nonempty (T : FullBinaryTree L) {S : Set L}
    (hS : S.Nonempty) : ¬ T.IsDoadCoverable 0 S := by
  rintro ⟨k, hk, S_cov, _, hunion⟩
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
  obtain ⟨x, hx⟩ := hS; rw [hunion] at hx; simp at hx

/-- Any single DOAD set is covered by at most `c` DOAD sets whenever `1 ≤ c`. -/
theorem isDoadCoverable_of_mem_doadSets {T : FullBinaryTree L} {S : Set L} (hS : S ∈ T.doadSets)
    {c : ℕ} (hc : 1 ≤ c) : T.IsDoadCoverable c S :=
  ⟨1, hc, fun _ ↦ S, fun _ ↦ hS, by ext x; simp⟩

/-- Union of a `c₁`-coverable leaf set and a `c₂`-coverable leaf set is `(c₁ + c₂)`-coverable. -/
theorem IsDoadCoverable.union {T : FullBinaryTree L} {c₁ c₂ : ℕ} {S₁ S₂ : Set L}
    (h₁ : T.IsDoadCoverable c₁ S₁) (h₂ : T.IsDoadCoverable c₂ S₂) :
    T.IsDoadCoverable (c₁ + c₂) (S₁ ∪ S₂) := by
  rcases h₁ with ⟨k₁, hk₁, F₁, hF₁, rfl⟩; rcases h₂ with ⟨k₂, hk₂, F₂, hF₂, rfl⟩
  let F : Fin (k₁ + k₂) → Set L := fun m ↦
    if h : m.1 < k₁ then F₁ ⟨m.1, h⟩ else F₂ ⟨m.1 - k₁, by omega⟩
  refine ⟨k₁ + k₂, Nat.add_le_add hk₁ hk₂, F, fun m ↦ ?_, Set.Subset.antisymm ?_ ?_⟩
  · by_cases h : m.1 < k₁ <;> simp [F, h, hF₁, hF₂]
  · refine Set.union_subset (Set.iUnion_subset fun i ↦ ?_) (Set.iUnion_subset fun j ↦ ?_)
    · let m : Fin (k₁ + k₂) := ⟨i.1, by omega⟩
      have hm : F m = F₁ i := by simp [F, m, i.2]
      exact hm ▸ Set.subset_iUnion F m
    · let m : Fin (k₁ + k₂) := ⟨k₁ + j.1, by omega⟩
      have hnlt : ¬ (k₁ + j.1 < k₁) := by omega
      have hm : F m = F₂ j := by simp [F, m, hnlt]
      exact hm ▸ Set.subset_iUnion F m
  · refine Set.iUnion_subset fun m ↦ ?_
    by_cases h : m.1 < k₁ <;> simp only [F, h, ↓reduceDIte]
    · exact Set.subset_union_of_subset_left (Set.subset_iUnion F₁ ⟨m.1, h⟩) _
    · exact Set.subset_union_of_subset_right (Set.subset_iUnion F₂ ⟨m.1 - k₁, by omega⟩) _

private theorem isDoadCoverable_biUnion_finset {ι : Type*} (T : FullBinaryTree L) (A : Finset ι)
    (f : ι → Set L) (hf : ∀ a ∈ A, f a ∈ T.doadSets) :
    T.IsDoadCoverable A.card (⋃ a ∈ A, f a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a B haB ih =>
    have h1 := T.isDoadCoverable_of_mem_doadSets (hf a (Finset.mem_insert_self a B)) le_rfl
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (⋃ x ∈ insert a B, f x) = f a ∪ ⋃ x ∈ B, f x := by ext x; simp
    exact heq ▸ (h1.union h2).mono (by simp [haB]; omega)

/-- Either `S` or `Sᶜ` is covered by at most `⌊|L| / 2⌋` singleton DOAD sets of `𝒯`. -/
theorem isDoadCoverable_or_compl_half_card [Fintype L] (T : FullBinaryTree L) (S : Set L) :
    T.IsDoadCoverable (Fintype.card L / 2) S ∨ T.IsDoadCoverable (Fintype.card L / 2) Sᶜ := by
  classical
  let A : Finset L := Finset.univ.filter (· ∈ S)
  let B : Finset L := Finset.univ.filter (· ∉ S)
  have hsum : A.card + B.card = Fintype.card L := by
    simpa [A, B] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
      (p := (· ∈ S))
  have hA : S = ⋃ ℓ ∈ A, ({ℓ} : Set L) := by ext x; simp [A]
  have hB : Sᶜ = ⋃ ℓ ∈ B, ({ℓ} : Set L) := by ext x; simp [B]
  by_cases hle : A.card ≤ Fintype.card L / 2
  · exact Or.inl ((hA ▸ isDoadCoverable_biUnion_finset T A _
      fun ℓ _ ↦ T.singleton_mem_doadSets ℓ).mono hle)
  · exact Or.inr ((hB ▸ isDoadCoverable_biUnion_finset T B _
      fun ℓ _ ↦ T.singleton_mem_doadSets ℓ).mono (by omega))

/-- Combinatorial core of **Proposition 3.2** (`prop:trivial-exponent`, `main.tex` lines 706–718):
for every vertex `v'` of `𝒯'`, either `↓^{𝒯'} v'` or `↑_{𝒯'} v'` is a union of at most `⌊|L| / 2⌋`
DOAD sets of `𝒯`. -/
theorem trivial_doad_cover [Fintype L] (T T' : FullBinaryTree L) (v' : T'.Vertex) :
    T.IsDoadCoverable (Fintype.card L / 2) (T'.descendantLeaves v') ∨
      T.IsDoadCoverable (Fintype.card L / 2) (T'.antiDescendantLeaves v') :=
  T'.antiDescendantLeaves_def v' ▸ T.isDoadCoverable_or_compl_half_card (T'.descendantLeaves v')

/-- The finite set `{v ∈ 𝒱(𝒯) | ℓ ∈ ↓^𝒯 v}` of vertices whose descendant set contains `ℓ`. -/
noncomputable def verticesWithDescendantLeaf (T : FullBinaryTree L) (ℓ : L) : Finset T.Vertex :=
  T.ancestorsOfLeaves {ℓ}

@[simp]
theorem mem_verticesWithDescendantLeaf_iff (T : FullBinaryTree L) (ℓ : L) (v : T.Vertex) :
    v ∈ T.verticesWithDescendantLeaf ℓ ↔ ℓ ∈ T.descendantLeaves v := by
  simp [verticesWithDescendantLeaf]

/-- The finite set `{v ∈ 𝒱(𝒯) | ℓ ∈ ↑_𝒯 v}` of vertices whose anti-descendant set contains `ℓ`. -/
noncomputable def verticesWithAntiDescendantLeaf (T : FullBinaryTree L) (ℓ : L) :
    Finset T.Vertex :=
  Finset.univ \ T.ancestorsOfLeaves {ℓ}

@[simp]
theorem mem_verticesWithAntiDescendantLeaf_iff (T : FullBinaryTree L) (ℓ : L) (v : T.Vertex) :
    v ∈ T.verticesWithAntiDescendantLeaf ℓ ↔ ℓ ∈ T.antiDescendantLeaves v := by
  simp [verticesWithAntiDescendantLeaf]

end FullBinaryTree

/-! ### Section 3.1: Poset Covering Bounds (Theorem 3.3 Combinatorics) -/

private theorem finset_exists_maximal {α : Type*} [PartialOrder α] {s : Finset α}
    (hs : s.Nonempty) : ∃ m ∈ s, ∀ y ∈ s, m ≤ y → m = y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, Finset.mem_singleton_self a, fun y hy _ ↦ (Finset.mem_singleton.mp hy).symm⟩
    · obtain ⟨m, hmt, hmax⟩ := ih hne
      by_cases hma : m ≤ a
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy hay ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · rfl
        · have hmy := hmax y hyt (le_trans hma hay); subst hmy; exact le_antisymm hay hma
      · refine ⟨m, Finset.mem_insert_of_mem hmt, fun y hy hmy ↦ ?_⟩
        exact (Finset.mem_insert.mp hy).elim (fun hya ↦ False.elim (hma (hya ▸ hmy)))
          (fun hyt ↦ hmax y hyt hmy)

private theorem finset_exists_le_maximal {α : Type*} [PartialOrder α] {P : Finset α} {a : α}
    (ha : a ∈ P) : ∃ m ∈ P, a ≤ m ∧ ∀ y ∈ P, m ≤ y → m = y := by
  classical
  obtain ⟨m, hm_mem, hm_max⟩ :=
    finset_exists_maximal (s := P.filter fun u ↦ a ≤ u) ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
  obtain ⟨hmP, ham⟩ := Finset.mem_filter.mp hm_mem
  exact ⟨m, hmP, ham, fun y hyP hmy ↦
    hm_max y (Finset.mem_filter.mpr ⟨hyP, le_trans ham hmy⟩) hmy⟩

/-- Repaired four-way poset DOAD-covering bound for `S ⊆ L` in `𝒯` (Theorem 3.3 summand,
`main.tex` lines 743–783; see `README.md#formalization-notes`). -/
noncomputable def posetCoverBound {L : Type u} (T : FullBinaryTree L) (S : Set L) : ℕ :=
  min
    (min (numMaxima (Finset.univ \ T.ancestorsOfLeaves S))
         (numMaxima (Finset.univ \ T.ancestorsOfLeaves Sᶜ)))
    (min (numMaxima (T.descendantsBelow (T.lca Sᶜ) \ T.ancestorsOfLeaves Sᶜ) + 1)
         (numMaxima (T.descendantsBelow (T.lca S) \ T.ancestorsOfLeaves S) + 1))

theorem posetCoverBound_def {L : Type u} (T : FullBinaryTree L) (S : Set L) :
    posetCoverBound T S =
      min
        (min (numMaxima (Finset.univ \ T.ancestorsOfLeaves S))
             (numMaxima (Finset.univ \ T.ancestorsOfLeaves Sᶜ)))
        (min (numMaxima (T.descendantsBelow (T.lca Sᶜ) \ T.ancestorsOfLeaves Sᶜ) + 1)
             (numMaxima (T.descendantsBelow (T.lca S) \ T.ancestorsOfLeaves S) + 1)) := by rfl

/-- `posetCoverBound` is invariant under complementation `S ↦ Sᶜ`. -/
@[simp]
theorem posetCoverBound_compl {L : Type u} (T : FullBinaryTree L) (S : Set L) :
    posetCoverBound T Sᶜ = posetCoverBound T S := by
  simp only [posetCoverBound, compl_compl]
  rw [Nat.min_comm (numMaxima (Finset.univ \ T.ancestorsOfLeaves Sᶜ)),
    Nat.min_comm (numMaxima (T.descendantsBelow (T.lca S) \ T.ancestorsOfLeaves S) + 1)]

private theorem exists_cover_by_maxima {L : Type u} (T : FullBinaryTree L) (P : Finset T.Vertex)
    (B A : Set L) (hsub : ∀ v ∈ P, T.descendantLeaves v ⊆ A)
    (hleaf : ∀ ℓ ∈ B, T.leafVertex ℓ ∈ P) :
    ∃ U : Set L, B ⊆ U ∧ U ⊆ A ∧ T.IsDoadCoverable (numMaxima P) U := by
  classical
  let M : Finset T.Vertex := P.filter fun x ↦ ∀ y ∈ P, x ≤ y → x = y
  refine ⟨⋃ m ∈ M, T.descendantLeaves m, fun ℓ hℓ ↦ ?_,
    Set.iUnion₂_subset fun m hm ↦ hsub m (Finset.mem_filter.mp hm).1, ?_⟩
  · obtain ⟨m, hmP, hle, hmax⟩ := finset_exists_le_maximal (hleaf ℓ hℓ)
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hmP, hmax⟩)
      ((T.mem_descendantLeaves_iff m ℓ).mpr hle)
  · rw [numMaxima_eq_card_filter P]
    exact FullBinaryTree.isDoadCoverable_biUnion_finset T M T.descendantLeaves
      fun m _ ↦ T.descendantLeaves_mem_doadSets m

private theorem cover_compl_by_outside_ancestors {L : Type u} (T : FullBinaryTree L) (S : Set L) :
    T.IsDoadCoverable (numMaxima (Finset.univ \ T.ancestorsOfLeaves S)) Sᶜ := by
  obtain ⟨U, hBU, hUA, hcov⟩ := exists_cover_by_maxima T (Finset.univ \ T.ancestorsOfLeaves S) Sᶜ Sᶜ
    (fun v hv s hsv ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, T.mem_ancestorsOfLeaves_iff,
        not_exists, not_and] at hv
      exact fun hsS ↦ hv s hsS ((T.mem_descendantLeaves_iff v s).mp hsv))
    (fun ℓ (hℓ : ℓ ∉ S) ↦ by simp [hℓ])
  exact Set.Subset.antisymm hUA hBU ▸ hcov

private theorem cover_by_lca_compl_and_below {L : Type u} (T : FullBinaryTree L) (S : Set L) :
    T.IsDoadCoverable
      (numMaxima (T.descendantsBelow (T.lca Sᶜ) \ T.ancestorsOfLeaves Sᶜ) + 1) S := by
  classical
  let w := T.lca Sᶜ
  have hanti : T.antiDescendantLeaves w ⊆ S := by
    rw [T.antiDescendantLeaves_def]
    simpa [compl_compl] using Set.compl_subset_compl.mpr (T.subset_descendantLeaves_lca Sᶜ)
  obtain ⟨U, hBU, hUS, hcov⟩ := exists_cover_by_maxima T
    (T.descendantsBelow w \ T.ancestorsOfLeaves Sᶜ) (S ∩ T.descendantLeaves w) S
    (fun v hv s hsv ↦ by
      simp only [Finset.mem_sdiff, T.mem_ancestorsOfLeaves_iff, Set.mem_compl_iff, not_exists,
        not_and] at hv
      exact by_contra fun hs ↦ hv.2 s hs ((T.mem_descendantLeaves_iff v s).mp hsv))
    (fun ℓ ⟨hℓS, hℓw⟩ ↦ by
      simp [((T.mem_descendantLeaves_iff w ℓ).mp hℓw), hℓS])
  have heq : U ∪ T.antiDescendantLeaves w = S := Set.Subset.antisymm (Set.union_subset hUS hanti)
    fun ℓ hℓS ↦ if hℓw : ℓ ∈ T.descendantLeaves w then Or.inl (hBU ⟨hℓS, hℓw⟩)
      else Or.inr ((T.antiDescendantLeaves_def w).symm ▸ hℓw)
  have hcov' := hcov.union
    (T.isDoadCoverable_of_mem_doadSets (T.antiDescendantLeaves_mem_doadSets w) le_rfl)
  rwa [heq] at hcov'

/-- Combinatorial covering guarantee of **Theorem 3.3** (`main.tex` lines 760–783): for every
`S ⊆ L`, either `S` or `Sᶜ` is a union of at most `posetCoverBound T S` DOAD sets of `𝒯`. -/
theorem posetCoverBound_covers {L : Type u} (T : FullBinaryTree L) (S : Set L) :
    T.IsDoadCoverable (posetCoverBound T S) S ∨ T.IsDoadCoverable (posetCoverBound T S) Sᶜ := by
  have h1 := cover_compl_by_outside_ancestors T S
  have h2 : T.IsDoadCoverable (numMaxima (Finset.univ \ T.ancestorsOfLeaves Sᶜ)) S := by
    simpa [compl_compl] using cover_compl_by_outside_ancestors T Sᶜ
  have h3 := cover_by_lca_compl_and_below T S
  have h4 : T.IsDoadCoverable
      (numMaxima (T.descendantsBelow (T.lca S) \ T.ancestorsOfLeaves S) + 1) Sᶜ := by
    simpa [compl_compl] using cover_by_lca_compl_and_below T Sᶜ
  have hmin : posetCoverBound T S = numMaxima (Finset.univ \ T.ancestorsOfLeaves S) ∨
      posetCoverBound T S = numMaxima (Finset.univ \ T.ancestorsOfLeaves Sᶜ) ∨
      posetCoverBound T S = numMaxima (T.descendantsBelow (T.lca Sᶜ) \ T.ancestorsOfLeaves Sᶜ) + 1 ∨
      posetCoverBound T S = numMaxima (T.descendantsBelow (T.lca S) \ T.ancestorsOfLeaves S) + 1 :=
    by rw [posetCoverBound_def]; omega
  rcases hmin with h | h | h | h <;> rw [h]
  · exact Or.inr h1
  · exact Or.inl h2
  · exact Or.inl h3
  · exact Or.inr h4

/-- For any nontrivial subset `S ⊆ L` (`S.Nonempty` and `Sᶜ.Nonempty`),
`1 ≤ posetCoverBound T S`. -/
theorem one_le_posetCoverBound {L : Type u} (T : FullBinaryTree L) {S : Set L}
    (hS₁ : S.Nonempty) (hS₂ : Sᶜ.Nonempty) : 1 ≤ posetCoverBound T S := by
  by_contra hlt; have h0 : posetCoverBound T S = 0 := by omega
  rcases posetCoverBound_covers T S with hcov | hcov <;> rw [h0] at hcov
  · exact T.not_isDoadCoverable_zero_of_nonempty hS₁ hcov
  · exact T.not_isDoadCoverable_zero_of_nonempty hS₂ hcov

/-- Repaired poset containment exponent `ℰ_{𝒯, 𝒯'}` of **Theorem 3.3** (`main.tex` lines 740–756):
the maximum of `posetCoverBound T (↓^{𝒯'} v')` over non-root vertices `v' ≠ 𝕣(𝒯')`. -/
noncomputable def posetExponent {L : Type u} (T T' : FullBinaryTree L) : ℕ :=
  (Finset.univ.filter (· ≠ T'.root)).sup fun v' ↦ posetCoverBound T (T'.descendantLeaves v')

theorem posetExponent_def {L : Type u} (T T' : FullBinaryTree L) :
    posetExponent T T' =
      (Finset.univ.filter (· ≠ T'.root)).sup fun v' ↦ posetCoverBound T (T'.descendantLeaves v') :=
  by rfl

/-- Every nontrivial `S ∈ DOAD(𝒯')` satisfies `posetCoverBound T S ≤ posetExponent T T'`. -/
theorem posetCoverBound_le_posetExponent_of_mem_doadSets {L : Type u} (T T' : FullBinaryTree L)
    {S : Set L} (hS : S ∈ T'.doadSets) (hne : S.Nonempty) (hproper : S ≠ Set.univ) :
    posetCoverBound T S ≤ posetExponent T T' := by
  rcases (T'.mem_doadSets_iff S).mp hS with ⟨v', rfl | rfl⟩
  · have hv' : v' ≠ T'.root := fun hr ↦ hproper (hr ▸ T'.descendantLeaves_root)
    exact Finset.le_sup (f := fun u ↦ posetCoverBound T (T'.descendantLeaves u))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'⟩)
  · have hv' : v' ≠ T'.root := by
      intro hr; rw [hr, T'.antiDescendantLeaves_root] at hne; exact Set.not_nonempty_empty hne
    rw [T'.antiDescendantLeaves_def, posetCoverBound_compl]
    exact Finset.le_sup (f := fun u ↦ posetCoverBound T (T'.descendantLeaves u))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'⟩)

/-- Bounding `posetExponent T T'` is equivalent to bounding `posetCoverBound T S` over all
nontrivial `S ∈ DOAD(𝒯')` (`main.tex` line 756). -/
theorem posetExponent_le_iff {L : Type u} (T T' : FullBinaryTree L) (b : ℕ) :
    posetExponent T T' ≤ b ↔
      ∀ S ∈ T'.doadSets, S.Nonempty → S ≠ Set.univ → posetCoverBound T S ≤ b := by
  refine ⟨fun hle S hS hne hprop ↦
    le_trans (posetCoverBound_le_posetExponent_of_mem_doadSets T T' hS hne hprop) hle,
    fun hall ↦ ?_⟩
  rw [posetExponent_def, Finset.sup_le_iff]; intro v' hv'
  exact hall (T'.descendantLeaves v') (T'.descendantLeaves_mem_doadSets v')
    (T'.descendantLeaves_nonempty v')
    (T'.descendantLeaves_ne_univ_of_ne_root (Finset.mem_filter.mp hv').2)

/-- When `2 ≤ |L|`, `posetExponent T T'` is the maximum of `posetCoverBound T S` over all
nontrivial `S ∈ DOAD(𝒯')` (`main.tex` lines 743–756). -/
theorem isGreatest_posetExponent {L : Type u} [Fintype L] (hL : 2 ≤ Fintype.card L)
    (T T' : FullBinaryTree L) :
    IsGreatest (posetCoverBound T '' {S : Set L | S ∈ T'.doadSets ∧ S.Nonempty ∧ S ≠ Set.univ})
      (posetExponent T T') := by
  have hcard : 1 < (Finset.univ : Finset T'.Vertex).card := by
    rw [Finset.card_univ, T'.card_vertex_eq]; omega
  obtain ⟨u₀, _, hu₀⟩ := exists_mem_ne_of_one_lt_card hcard T'.root
  obtain ⟨v', hv'_mem, hv'_sup⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter (· ≠ T'.root))
    ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩⟩
    (fun u ↦ posetCoverBound T (T'.descendantLeaves u))
  have hv'_ne : v' ≠ T'.root := (Finset.mem_filter.mp hv'_mem).2
  refine ⟨⟨T'.descendantLeaves v', ⟨T'.descendantLeaves_mem_doadSets v',
    T'.descendantLeaves_nonempty v', T'.descendantLeaves_ne_univ_of_ne_root hv'_ne⟩, ?_⟩, ?_⟩
  · rw [posetExponent_def, hv'_sup]
  · rintro _ ⟨S, ⟨hSdoad, hSne, hSprop⟩, rfl⟩
    exact posetCoverBound_le_posetExponent_of_mem_doadSets T T' hSdoad hSne hSprop

/-- For every vertex `v'` of `𝒯'`, either `↓^{𝒯'} v'` or `↑_{𝒯'} v'` is covered by at most
`posetExponent T T'` DOAD sets of `𝒯` (`main.tex` lines 760–765). -/
theorem posetExponent_covers {L : Type u} (T T' : FullBinaryTree L) (v' : T'.Vertex) :
    T.IsDoadCoverable (posetExponent T T') (T'.descendantLeaves v') ∨
      T.IsDoadCoverable (posetExponent T T') (T'.antiDescendantLeaves v') := by
  by_cases hv' : v' = T'.root
  · subst hv'; rw [T'.antiDescendantLeaves_root]; exact Or.inr (T.isDoadCoverable_empty _)
  · have hle : posetCoverBound T (T'.descendantLeaves v') ≤ posetExponent T T' :=
      Finset.le_sup (f := fun u ↦ posetCoverBound T (T'.descendantLeaves u))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'⟩)
    rw [T'.antiDescendantLeaves_def]
    exact (posetCoverBound_covers T (T'.descendantLeaves v')).imp (·.mono hle) (·.mono hle)

/-- Whenever `2 ≤ |L|`, `1 ≤ posetExponent T T'`. -/
theorem one_le_posetExponent {L : Type u} [Fintype L] (hL : 2 ≤ Fintype.card L)
    (T T' : FullBinaryTree L) : 1 ≤ posetExponent T T' := by
  obtain ⟨⟨S, ⟨_, hSne, hSprop⟩, hSeq⟩, _⟩ := isGreatest_posetExponent hL T T'
  exact hSeq ▸ one_le_posetCoverBound T hSne (Set.nonempty_compl.mpr hSprop)

/-- Literal third summand `m(𝒯_{≤ ⋁(L \ S)} ∩ 𝒯_{≥ S}) + 1` printed in Theorem 3.3 (`main.tex`
lines 749–750). -/
noncomputable def literalPosetTerm3 {L : Type u} (T : FullBinaryTree L) (S : Set L) : ℕ :=
  numMaxima (T.descendantsBelow (T.lca Sᶜ) ∩ T.ancestorsOfLeaves S) + 1

theorem literalPosetTerm3_def {L : Type u} (T : FullBinaryTree L) (S : Set L) :
    literalPosetTerm3 T S =
      numMaxima (T.descendantsBelow (T.lca Sᶜ) ∩ T.ancestorsOfLeaves S) + 1 := by rfl

/-- For every `𝒯` and `S ⊆ L`, `literalPosetTerm3 T S ≤ 2` since `⋁(L \ S)` is the greatest element
of `𝒯_{≤ ⋁(L \ S)} ∩ 𝒯_{≥ S}` whenever nonempty. -/
theorem literalPosetTerm3_le_two {L : Type u} (T : FullBinaryTree L) (S : Set L) :
    literalPosetTerm3 T S ≤ 2 := by
  classical
  let w : T.Vertex := T.lca Sᶜ
  let P : Finset T.Vertex := T.descendantsBelow w ∩ T.ancestorsOfLeaves S
  have hsub : (P.filter fun x ↦ ∀ y ∈ P, x ≤ y → x = y) ⊆ {w} := fun x hx ↦ by
    obtain ⟨hxP, hmax⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxw, hxS⟩ := Finset.mem_inter.mp hxP
    have hle_w := (T.mem_descendantsBelow_iff w x).mp hxw
    obtain ⟨s, hsS, hsx⟩ := (T.mem_ancestorsOfLeaves_iff S x).mp hxS
    exact Finset.mem_singleton.mpr (hmax w (Finset.mem_inter.mpr
      ⟨(T.mem_descendantsBelow_iff w w).mpr le_rfl,
       (T.mem_ancestorsOfLeaves_iff S w).mpr ⟨s, hsS, le_trans hsx hle_w⟩⟩) hle_w)
  have hcard : numMaxima P ≤ 1 := by
    rw [numMaxima_eq_card_filter P]; exact le_trans (Finset.card_le_card hsub) (by simp)
  rw [literalPosetTerm3_def]; exact Nat.add_le_add_right hcard 1

/-! ### Section 5.2: Integer Linear Programming Formulation `IP(𝒯, 𝒯')` -/

/-- A feasible `{0, 1}` solution to `(IP(𝒯, 𝒯'))` at objective value `c` (`main.tex` lines
1297–1392). -/
structure IPSolution {L : Type u} (T T' : FullBinaryTree L) (c : ℕ) where
  /-- Indicator `x̲^w_v` of using `↓^𝒯 v` in the cover of `↓^{𝒯'} w`. -/
  xUnder : T'.Vertex → T.Vertex → ℕ
  /-- Indicator `x̅^w_v` of using `↓^𝒯 v` in the cover of `↑_{𝒯'} w`. -/
  xOver : T'.Vertex → T.Vertex → ℕ
  /-- Indicator `y̲^w_v` of using `↑_𝒯 v` in the cover of `↓^{𝒯'} w`. -/
  yUnder : T'.Vertex → T.Vertex → ℕ
  /-- Indicator `y̅^w_v` of using `↑_𝒯 v` in the cover of `↑_{𝒯'} w`. -/
  yOver : T'.Vertex → T.Vertex → ℕ
  /-- Indicator `z̲^w` of covering `↓^{𝒯'} w`. -/
  zUnder : T'.Vertex → ℕ
  /-- Indicator `z̅^w` of covering `↑_{𝒯'} w`. -/
  zOver : T'.Vertex → ℕ
  /-- Binary domain `x̲^w_v ∈ {0, 1}` for `w ∈ 𝒩(𝒯')`. -/
  xUnder_mem : ∀ w ∈ T'.nodes, ∀ v : T.Vertex, xUnder w v ∈ ({0, 1} : Set ℕ)
  /-- Binary domain `x̅^w_v ∈ {0, 1}` for `w ∈ 𝒩(𝒯')`. -/
  xOver_mem : ∀ w ∈ T'.nodes, ∀ v : T.Vertex, xOver w v ∈ ({0, 1} : Set ℕ)
  /-- Binary domain `y̲^w_v ∈ {0, 1}` for `w ∈ 𝒩(𝒯')`. -/
  yUnder_mem : ∀ w ∈ T'.nodes, ∀ v : T.Vertex, yUnder w v ∈ ({0, 1} : Set ℕ)
  /-- Binary domain `y̅^w_v ∈ {0, 1}` for `w ∈ 𝒩(𝒯')`. -/
  yOver_mem : ∀ w ∈ T'.nodes, ∀ v : T.Vertex, yOver w v ∈ ({0, 1} : Set ℕ)
  /-- Binary domain `z̲^w ∈ {0, 1}` for `w ∈ 𝒩(𝒯')`. -/
  zUnder_mem : ∀ w ∈ T'.nodes, zUnder w ∈ ({0, 1} : Set ℕ)
  /-- Binary domain `z̅^w ∈ {0, 1}` for `w ∈ 𝒩(𝒯')`. -/
  zOver_mem : ∀ w ∈ T'.nodes, zOver w ∈ ({0, 1} : Set ℕ)
  /-- Zero-fixing `x̲^w_v = 0` when `↓^𝒯 v ⊈ ↓^{𝒯'} w` (`main.tex` lines 1348–1349). -/
  xUnder_eq_zero : ∀ w ∈ T'.nodes, ∀ v : T.Vertex,
    ¬ T.descendantLeaves v ⊆ T'.descendantLeaves w → xUnder w v = 0
  /-- Zero-fixing `x̅^w_v = 0` when `↓^𝒯 v ⊈ ↑_{𝒯'} w` (`main.tex` lines 1350–1351). -/
  xOver_eq_zero : ∀ w ∈ T'.nodes, ∀ v : T.Vertex,
    ¬ T.descendantLeaves v ⊆ T'.antiDescendantLeaves w → xOver w v = 0
  /-- Zero-fixing `y̲^w_v = 0` when `↑_𝒯 v ⊈ ↓^{𝒯'} w` (`main.tex` lines 1352–1353). -/
  yUnder_eq_zero : ∀ w ∈ T'.nodes, ∀ v : T.Vertex,
    ¬ T.antiDescendantLeaves v ⊆ T'.descendantLeaves w → yUnder w v = 0
  /-- Zero-fixing `y̅^w_v = 0` when `↑_𝒯 v ⊈ ↑_{𝒯'} w` (`main.tex` lines 1354–1355). -/
  yOver_eq_zero : ∀ w ∈ T'.nodes, ∀ v : T.Vertex,
    ¬ T.antiDescendantLeaves v ⊆ T'.antiDescendantLeaves w → yOver w v = 0
  /-- Selection constraint `z̲^w + z̅^w ≥ 1` for `w ∈ 𝒩(𝒯')` (`main.tex` lines 1363–1364). -/
  one_le_zUnder_add_zOver : ∀ w ∈ T'.nodes, 1 ≤ zUnder w + zOver w
  /-- Leaf-covering constraint for `↓^{𝒯'} w` (`main.tex` lines 1368–1373). -/
  cover_desc : ∀ w ∈ T'.nodes, ∀ ℓ ∈ T'.descendantLeaves w,
    zUnder w ≤ (∑ v ∈ T.verticesWithDescendantLeaf ℓ, xUnder w v) +
      ∑ v ∈ T.verticesWithAntiDescendantLeaf ℓ, yUnder w v
  /-- Leaf-covering constraint for `↑_{𝒯'} w` (`main.tex` lines 1377–1381). -/
  cover_antiDesc : ∀ w ∈ T'.nodes, ∀ ℓ ∈ T'.antiDescendantLeaves w,
    zOver w ≤ (∑ v ∈ T.verticesWithDescendantLeaf ℓ, xOver w v) +
      ∑ v ∈ T.verticesWithAntiDescendantLeaf ℓ, yOver w v
  /-- Cardinality bound `∑_v (x̲^w_v + y̲^w_v) ≤ c` (`main.tex` lines 1385–1387). -/
  sum_under_le : ∀ w ∈ T'.nodes, ∑ v : T.Vertex, (xUnder w v + yUnder w v) ≤ c
  /-- Cardinality bound `∑_v (x̅^w_v + y̅^w_v) ≤ c` (`main.tex` lines 1388–1390). -/
  sum_over_le : ∀ w ∈ T'.nodes, ∑ v : T.Vertex, (xOver w v + yOver w v) ≤ c

namespace IPSolution

variable {L : Type u}

private theorem sum_binary_eq_card_filter {α : Type*} [Fintype α] (f : α → ℕ)
    (hf : ∀ a, f a ∈ ({0, 1} : Set ℕ)) [DecidablePred fun a ↦ f a = 1] :
    ∑ a : α, f a = (Finset.univ.filter fun a ↦ f a = 1).card := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ f a = 1)]
  have h1 : ∑ a ∈ Finset.univ.filter (fun a ↦ f a = 1), f a =
      (Finset.univ.filter fun a ↦ f a = 1).card := by
    trans ∑ _a ∈ Finset.univ.filter (fun a ↦ f a = 1), 1
    · exact Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2
    · simp
  have h0 : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ f a = 1), f a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ (hf a).elim id fun h1 ↦
      False.elim ((Finset.mem_filter.mp ha).2 (Set.mem_singleton_iff.mp h1))
  omega

private theorem isDoadCoverable_of_binary_weights (T : FullBinaryTree L) {S : Set L} {c : ℕ}
    (x y : T.Vertex → ℕ) (hx : ∀ v, x v ∈ ({0, 1} : Set ℕ)) (hy : ∀ v, y v ∈ ({0, 1} : Set ℕ))
    (hx0 : ∀ v, ¬ T.descendantLeaves v ⊆ S → x v = 0)
    (hy0 : ∀ v, ¬ T.antiDescendantLeaves v ⊆ S → y v = 0)
    (hcov : ∀ ℓ ∈ S, 1 ≤ (∑ v ∈ T.verticesWithDescendantLeaf ℓ, x v) +
      ∑ v ∈ T.verticesWithAntiDescendantLeaf ℓ, y v)
    (hsum : ∑ v : T.Vertex, (x v + y v) ≤ c) :
    T.IsDoadCoverable c S := by
  let A : Finset T.Vertex := Finset.univ.filter fun v ↦ x v = 1
  let B : Finset T.Vertex := Finset.univ.filter fun v ↦ y v = 1
  have hcard : A.card + B.card ≤ c := by
    rw [← sum_binary_eq_card_filter x hx, ← sum_binary_eq_card_filter y hy,
      ← Finset.sum_add_distrib]; exact hsum
  have hunion : S = (⋃ v ∈ A, T.descendantLeaves v) ∪ ⋃ v ∈ B, T.antiDescendantLeaves v :=
    Set.Subset.antisymm
      (fun ℓ hℓ ↦ by
        have hpos := hcov ℓ hℓ
        by_cases hsumA : ∑ v ∈ T.verticesWithDescendantLeaf ℓ, x v = 0
        · obtain ⟨v, hv_mem, hvy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
            ∑ v ∈ T.verticesWithAntiDescendantLeaf ℓ, y v ≠ 0)
          have hyv1 := (hy v).elim (fun h0 ↦ False.elim (hvy h0)) Set.mem_singleton_iff.mp
          exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hyv1⟩)
            ((T.mem_verticesWithAntiDescendantLeaf_iff ℓ v).mp hv_mem))
        · obtain ⟨v, hv_mem, hvx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumA
          have hxv1 := (hx v).elim (fun h0 ↦ False.elim (hvx h0)) Set.mem_singleton_iff.mp
          exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxv1⟩)
            ((T.mem_verticesWithDescendantLeaf_iff ℓ v).mp hv_mem)))
      (Set.union_subset
        (Set.iUnion₂_subset fun v hv ↦ by
          by_contra hnsub; have := (Finset.mem_filter.mp hv).2; have := hx0 v hnsub; omega)
        (Set.iUnion₂_subset fun v hv ↦ by
          by_contra hnsub; have := (Finset.mem_filter.mp hv).2; have := hy0 v hnsub; omega))
  exact hunion ▸ ((FullBinaryTree.isDoadCoverable_biUnion_finset T A T.descendantLeaves
    fun v _ ↦ T.descendantLeaves_mem_doadSets v).union
    (FullBinaryTree.isDoadCoverable_biUnion_finset T B T.antiDescendantLeaves
      fun v _ ↦ T.antiDescendantLeaves_mem_doadSets v)).mono hcard

/-- Any feasible solution to `(IP(𝒯, 𝒯'))` with `c > 0` yields a size-`c` DOAD cover of `↓^{𝒯'} v'`
or `↑_{𝒯'} v'` at every vertex `v'` of `𝒯'` (`main.tex` lines 1394–1395). -/
theorem doad_cover {T T' : FullBinaryTree L} {c : ℕ} (sol : IPSolution T T' c) (hc : 0 < c)
    (v' : T'.Vertex) :
    T.IsDoadCoverable c (T'.descendantLeaves v') ∨
      T.IsDoadCoverable c (T'.antiDescendantLeaves v') := by
  have hv' : v' ∈ T'.nodes ∪ T'.leafVertices := by
    rw [T'.nodes_union_leafVertices]; exact Finset.mem_univ v'
  rcases Finset.mem_union.mp hv' with hw | hleaf
  · have hz := sol.one_le_zUnder_add_zOver v' hw
    rcases sol.zUnder_mem v' hw with hz0 | hz1
    · have hzOver1 := (sol.zOver_mem v' hw).elim (fun h0 ↦ by omega) Set.mem_singleton_iff.mp
      refine Or.inr (isDoadCoverable_of_binary_weights T (sol.xOver v') (sol.yOver v')
        (sol.xOver_mem v' hw) (sol.yOver_mem v' hw) (sol.xOver_eq_zero v' hw)
        (sol.yOver_eq_zero v' hw) (fun ℓ hℓ ↦ ?_) (sol.sum_over_le v' hw))
      simpa [hzOver1] using sol.cover_antiDesc v' hw ℓ hℓ
    · have hzUnder1 := Set.mem_singleton_iff.mp hz1
      refine Or.inl (isDoadCoverable_of_binary_weights T (sol.xUnder v') (sol.yUnder v')
        (sol.xUnder_mem v' hw) (sol.yUnder_mem v' hw) (sol.xUnder_eq_zero v' hw)
        (sol.yUnder_eq_zero v' hw) (fun ℓ hℓ ↦ ?_) (sol.sum_under_le v' hw))
      simpa [hzUnder1] using sol.cover_desc v' hw ℓ hℓ
  · let ℓ : L := T'.leafEquivFinset.symm ⟨v', hleaf⟩
    have hv'_eq : v' = T'.leafVertex ℓ := by
      have h := T'.coe_leafEquivFinset_apply ℓ; rw [Equiv.apply_symm_apply] at h; exact h
    rw [hv'_eq, T'.descendantLeaves_leafVertex]
    exact Or.inl (T.isDoadCoverable_of_mem_doadSets (T.singleton_mem_doadSets ℓ) hc)

/-- Whenever `3 ≤ |L|`, every feasible `IPSolution T T' c` automatically satisfies `0 < c`. -/
theorem pos_of_three_le_card [Fintype L] (hL : 3 ≤ Fintype.card L) {T T' : FullBinaryTree L}
    {c : ℕ} (sol : IPSolution T T' c) : 0 < c := by
  have hnodes : 1 < T'.nodes.card := by have hn := T'.card_nodes_eq_card_sub_one; omega
  obtain ⟨w, hw_nodes, hw_ne⟩ := exists_mem_ne_of_one_lt_card hnodes T'.root
  have hbound : ∀ (x y : T.Vertex → ℕ) (ℓ : L),
      (∑ v ∈ T.verticesWithDescendantLeaf ℓ, x v) +
        ∑ v ∈ T.verticesWithAntiDescendantLeaf ℓ, y v ≤ ∑ v : T.Vertex, (x v + y v) := by
    intro x y ℓ; rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have hz := sol.one_le_zUnder_add_zOver w hw_nodes
  by_cases hzUnder : 1 ≤ sol.zUnder w
  · obtain ⟨ℓ, hℓ⟩ := T'.descendantLeaves_nonempty w
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans hzUnder (le_trans
      (sol.cover_desc w hw_nodes ℓ hℓ) (le_trans (hbound _ _ ℓ) (sol.sum_under_le w hw_nodes))))
  · obtain ⟨ℓ, hℓ⟩ := T'.antiDescendantLeaves_nonempty_of_ne_root hw_ne
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans (by omega : 1 ≤ sol.zOver w) (le_trans
      (sol.cover_antiDesc w hw_nodes ℓ hℓ) (le_trans (hbound _ _ ℓ) (sol.sum_over_le w hw_nodes))))

/-- For `3 ≤ |L|`, any feasible `IPSolution T T' c` yields a size-`c` DOAD cover at every vertex. -/
theorem doad_cover_of_three_le_card [Fintype L] (hL : 3 ≤ Fintype.card L)
    {T T' : FullBinaryTree L} {c : ℕ} (sol : IPSolution T T' c) (v' : T'.Vertex) :
    T.IsDoadCoverable c (T'.descendantLeaves v') ∨
      T.IsDoadCoverable c (T'.antiDescendantLeaves v') :=
  sol.doad_cover (sol.pos_of_three_le_card hL) v'

private noncomputable def gatedWeights (T : FullBinaryTree L) (c : ℕ) (S : Set L) (P : Prop)
    (hP : P → T.IsDoadCoverable c S) : (T.Vertex → ℕ) × (T.Vertex → ℕ) × ℕ := by
  classical
  exact if h : P then
    let hfin := (T.isDoadCoverable_iff_fin_cover c S).mp (hP h)
    let v := hfin.choose; let b := hfin.choose_spec.choose
    (fun u ↦ if ∃ i : Fin c, b i = true ∧ v i = u then 1 else 0,
     fun u ↦ if ∃ i : Fin c, b i = false ∧ v i = u then 1 else 0, 1)
  else (fun _ ↦ 0, fun _ ↦ 0, 0)

private theorem gatedWeights_spec (T : FullBinaryTree L) (c : ℕ) (S : Set L) (P : Prop)
    (hP : P → T.IsDoadCoverable c S) [Decidable P] :
    let g := gatedWeights T c S P hP
    (∀ u, g.1 u ∈ ({0, 1} : Set ℕ)) ∧ (∀ u, g.2.1 u ∈ ({0, 1} : Set ℕ)) ∧
    g.2.2 ∈ ({0, 1} : Set ℕ) ∧ (g.2.2 = if P then 1 else 0) ∧
    (∀ u, ¬ T.descendantLeaves u ⊆ S → g.1 u = 0) ∧
    (∀ u, ¬ T.antiDescendantLeaves u ⊆ S → g.2.1 u = 0) ∧
    (∀ ℓ ∈ S, g.2.2 ≤ (∑ u ∈ T.verticesWithDescendantLeaf ℓ, g.1 u) +
      ∑ u ∈ T.verticesWithAntiDescendantLeaf ℓ, g.2.1 u) ∧
    (∑ u : T.Vertex, (g.1 u + g.2.1 u) ≤ c) := by
  classical
  by_cases h : P
  · let hfin := (T.isDoadCoverable_iff_fin_cover c S).mp (hP h)
    let v : Fin c → T.Vertex := hfin.choose; let b : Fin c → Bool := hfin.choose_spec.choose
    have hS_eq := hfin.choose_spec.choose_spec
    let x : T.Vertex → ℕ := fun u ↦ if ∃ i : Fin c, b i = true ∧ v i = u then 1 else 0
    let y : T.Vertex → ℕ := fun u ↦ if ∃ i : Fin c, b i = false ∧ v i = u then 1 else 0
    have hg : gatedWeights T c S P hP = (x, y, 1) := by simp [gatedWeights, h, v, b, x, y]
    rw [hg]; dsimp only
    have hx_mem : ∀ u, x u ∈ ({0, 1} : Set ℕ) := fun u ↦ by
      by_cases hp : ∃ i : Fin c, b i = true ∧ v i = u <;> simp [x, hp]
    have hy_mem : ∀ u, y u ∈ ({0, 1} : Set ℕ) := fun u ↦ by
      by_cases hp : ∃ i : Fin c, b i = false ∧ v i = u <;> simp [y, hp]
    have hcard_ind : ∀ (val : Bool) (w : T.Vertex → ℕ),
        (∀ u, w u = 1 → ∃ i : Fin c, b i = val ∧ v i = u) →
        (Finset.univ.filter fun u ↦ w u = 1).card ≤
          (Finset.univ.filter fun i : Fin c ↦ b i = val).card := fun val w hw ↦ by
      refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun i ↦ b i = val).image v)
        fun u hu ↦ ?_) Finset.card_image_le
      obtain ⟨i, hib, rfl⟩ := hw u (Finset.mem_filter.mp hu).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hib⟩, rfl⟩
    refine ⟨hx_mem, hy_mem, by simp, by simp [h], ?_, ?_, ?_, ?_⟩
    · intro u hnsub; by_contra hne
      have hex : ∃ i : Fin c, b i = true ∧ v i = u := by by_contra hn; simp [x, hn] at hne
      obtain ⟨i, hib, rfl⟩ := hex
      exact hnsub (hS_eq ▸ Set.Subset.trans (by simp [v, b, hib]) (Set.subset_iUnion _ i))
    · intro u hnsub; by_contra hne
      have hex : ∃ i : Fin c, b i = false ∧ v i = u := by by_contra hn; simp [y, hn] at hne
      obtain ⟨i, hib, rfl⟩ := hex
      exact hnsub (hS_eq ▸ Set.Subset.trans (by simp [v, b, hib]) (Set.subset_iUnion _ i))
    · intro ℓ hℓ; rw [hS_eq, Set.mem_iUnion] at hℓ; obtain ⟨i, hi⟩ := hℓ
      cases hb : b i
      · simp only [b, hb, Bool.false_eq_true, ↓reduceIte] at hi
        have hex : ∃ j : Fin c, b j = false ∧ v j = v i := ⟨i, hb, rfl⟩
        have hy1 : y (v i) = 1 := by simp [y, hex]
        have hle := Finset.single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _)
          ((T.mem_verticesWithAntiDescendantLeaf_iff ℓ (v i)).mpr hi)
        omega
      · simp only [b, hb, ↓reduceIte] at hi
        have hex : ∃ j : Fin c, b j = true ∧ v j = v i := ⟨i, hb, rfl⟩
        have hx1 : x (v i) = 1 := by simp [x, hex]
        have hle := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _)
          ((T.mem_verticesWithDescendantLeaf_iff ℓ (v i)).mpr hi)
        omega
    · rw [Finset.sum_add_distrib, sum_binary_eq_card_filter x hx_mem,
        sum_binary_eq_card_filter y hy_mem]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c)))
        (p := fun i ↦ b i = true)
      have hfalse_eq : (Finset.univ.filter fun i : Fin c ↦ ¬ b i = true) =
          Finset.univ.filter fun i : Fin c ↦ b i = false := by ext i; cases b i <;> simp
      rw [hfalse_eq, Finset.card_univ, Fintype.card_fin] at hpart
      have hcx := hcard_ind true x fun u hu ↦ by by_contra hn; simp [x, hn] at hu
      have hcy := hcard_ind false y fun u hu ↦ by by_contra hn; simp [y, hn] at hu
      omega
  · have hg : gatedWeights T c S P hP = (fun _ ↦ 0, fun _ ↦ 0, 0) := by simp [gatedWeights, h]
    rw [hg]; simp [h]

/-- Construct a feasible solution to `(IP(𝒯, 𝒯'))` at objective value `c` from size-`c` DOAD
covers of `↓^{𝒯'} w` or `↑_{𝒯'} w` at every `w ∈ 𝒩(𝒯')` (`main.tex` lines 1297–1392). -/
noncomputable def ofDoadCovers (T T' : FullBinaryTree L) (c : ℕ)
    (hcov : ∀ w ∈ T'.nodes,
      T.IsDoadCoverable c (T'.descendantLeaves w) ∨
        T.IsDoadCoverable c (T'.antiDescendantLeaves w)) :
    IPSolution T T' c := by
  classical
  let gU := fun w : T'.Vertex ↦ gatedWeights T c (T'.descendantLeaves w)
    (w ∈ T'.nodes ∧ T.IsDoadCoverable c (T'.descendantLeaves w)) And.right
  let gO := fun w : T'.Vertex ↦ gatedWeights T c (T'.antiDescendantLeaves w)
    (w ∈ T'.nodes ∧ ¬ T.IsDoadCoverable c (T'.descendantLeaves w))
    fun ⟨hw, hnd⟩ ↦ (hcov w hw).resolve_left hnd
  have hsU := fun w ↦ gatedWeights_spec T c (T'.descendantLeaves w)
    (w ∈ T'.nodes ∧ T.IsDoadCoverable c (T'.descendantLeaves w)) And.right
  have hsO := fun w ↦ gatedWeights_spec T c (T'.antiDescendantLeaves w)
    (w ∈ T'.nodes ∧ ¬ T.IsDoadCoverable c (T'.descendantLeaves w))
    fun ⟨hw, hnd⟩ ↦ (hcov w hw).resolve_left hnd
  exact
    { xUnder := fun w v ↦ (gU w).1 v, xOver := fun w v ↦ (gO w).1 v
      yUnder := fun w v ↦ (gU w).2.1 v, yOver := fun w v ↦ (gO w).2.1 v
      zUnder := fun w ↦ (gU w).2.2, zOver := fun w ↦ (gO w).2.2
      xUnder_mem := fun w _ v ↦ (hsU w).1 v, xOver_mem := fun w _ v ↦ (hsO w).1 v
      yUnder_mem := fun w _ v ↦ (hsU w).2.1 v, yOver_mem := fun w _ v ↦ (hsO w).2.1 v
      zUnder_mem := fun w _ ↦ (hsU w).2.2.1, zOver_mem := fun w _ ↦ (hsO w).2.2.1
      xUnder_eq_zero := fun w _ v h ↦ (hsU w).2.2.2.2.1 v h
      xOver_eq_zero := fun w _ v h ↦ (hsO w).2.2.2.2.1 v h
      yUnder_eq_zero := fun w _ v h ↦ (hsU w).2.2.2.2.2.1 v h
      yOver_eq_zero := fun w _ v h ↦ (hsO w).2.2.2.2.2.1 v h
      one_le_zUnder_add_zOver := fun w hw ↦ by
        rw [(hsU w).2.2.2.1, (hsO w).2.2.2.1]
        by_cases hd : T.IsDoadCoverable c (T'.descendantLeaves w) <;> simp [hw, hd]
      cover_desc := fun w _ ℓ hℓ ↦ (hsU w).2.2.2.2.2.2.1 ℓ hℓ
      cover_antiDesc := fun w _ ℓ hℓ ↦ (hsO w).2.2.2.2.2.2.1 ℓ hℓ
      sum_under_le := fun w _ ↦ (hsU w).2.2.2.2.2.2.2
      sum_over_le := fun w _ ↦ (hsO w).2.2.2.2.2.2.2 }

end IPSolution

/-- For `c > 0`, `(IP(𝒯, 𝒯'))` is feasible at objective value `c` iff every vertex `v'` of `𝒯'`
has `↓^{𝒯'} v'` or `↑_{𝒯'} v'` covered by at most `c` DOAD sets of `𝒯` (`main.tex` lines
1297–1395). -/
theorem nonempty_ipSolution_iff {L : Type u} (T T' : FullBinaryTree L) {c : ℕ} (hc : 0 < c) :
    Nonempty (IPSolution T T' c) ↔
      ∀ v' : T'.Vertex,
        T.IsDoadCoverable c (T'.descendantLeaves v') ∨
          T.IsDoadCoverable c (T'.antiDescendantLeaves v') :=
  ⟨fun ⟨sol⟩ v' ↦ sol.doad_cover hc v', fun h ↦ ⟨IPSolution.ofDoadCovers T T' c fun w _ ↦ h w⟩⟩

/-- When `3 ≤ |L|`, `(IP(𝒯, 𝒯'))` is feasible at objective value `c` iff every vertex `v'` of `𝒯'`
has `↓^{𝒯'} v'` or `↑_{𝒯'} v'` covered by at most `c` DOAD sets of `𝒯`. -/
theorem nonempty_ipSolution_iff_of_three_le_card {L : Type u} [Fintype L]
    (hL : 3 ≤ Fintype.card L) (T T' : FullBinaryTree L) (c : ℕ) :
    Nonempty (IPSolution T T' c) ↔
      ∀ v' : T'.Vertex,
        T.IsDoadCoverable c (T'.descendantLeaves v') ∨
          T.IsDoadCoverable c (T'.antiDescendantLeaves v') :=
  ⟨fun ⟨sol⟩ v' ↦ sol.doad_cover_of_three_le_card hL v',
    fun h ↦ ⟨IPSolution.ofDoadCovers T T' c fun w _ ↦ h w⟩⟩

end Papers.arxiv_2601_19805
