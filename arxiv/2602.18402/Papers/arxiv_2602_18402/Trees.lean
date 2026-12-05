module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos Dúcz, Anna Gujgiczer, "Domination
   and packing in graphs", arXiv:2602.18402, https://arxiv.org/abs/2602.18402. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Packing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Equality of Domination and Packing Numbers on Trees

Formalization of Section 5 of Ákos Dúcz and Anna Gujgiczer, *Domination and packing in graphs*
(`arXiv:2602.18402`), verified under standard Lean axioms.

## Main declarations

- `treeParent`: rooted parent map on a tree `T` sending `v₀` to `v₀` and every other vertex `w` to
  the first vertex after `w` along the unique path from `w` to `v₀`.
- `eq_treeParent_or_treeParent_eq_of_adj` and
  `eq_treeParent_or_treeParent_treeParent_of_edist_le_two`: structural characterization of edges
  and distance-at-most-`2` pairs relative to `treeParent`.
- `isDominatingSet_image_treeParent_of_max_dist_sum`: for any maximum `2`-packing `P` of a finite
  tree `T` maximizing the sum of distances `∑_{p ∈ P} dist_T(v₀, p)` to a root `v₀`, the parent
  image `{parent(p) | p ∈ P}` dominates `T`.
- `dominationNumber_eq_packingNumber_of_isTree`: `γ(T) = ρ(T)` for every finite tree `T`.

## Source correspondence

- `main.tex` (Section 5, lines 425–439):
  - Theorem 5.1 (`main.tex:430-438`): `treeParent`,
    `eq_treeParent_or_treeParent_eq_of_adj`,
    `eq_treeParent_or_treeParent_treeParent_of_edist_le_two`,
    `isDominatingSet_image_treeParent_of_max_dist_sum`,
    `dominationNumber_eq_packingNumber_of_isTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18402

open SimpleGraph

section RootedTreeParent

variable {V : Type*} {T : SimpleGraph V}

private noncomputable def treePathToRoot (hT : T.IsTree) (w v₀ : V) : T.Walk w v₀ :=
  (hT.existsUnique_path w v₀).choose

private lemma treePathToRoot_isPath (hT : T.IsTree) (w v₀ : V) :
    (treePathToRoot hT w v₀).IsPath :=
  (hT.existsUnique_path w v₀).choose_spec.1

private lemma eq_treePathToRoot_of_isPath (hT : T.IsTree) {w v₀ : V} {p : T.Walk w v₀}
    (hp : p.IsPath) : p = treePathToRoot hT w v₀ :=
  (hT.existsUnique_path w v₀).choose_spec.2 p hp

private lemma treePathToRoot_length_eq_dist (hT : T.IsTree) (w v₀ : V) :
    (treePathToRoot hT w v₀).length = T.dist v₀ w := by
  obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist w v₀
  rw [← eq_treePathToRoot_of_isPath hT hq_path, hq_len, dist_comm]

/-- Rooted parent map on a tree `T` with respect to root `v₀`: maps `v₀` to `v₀`, and maps every
other vertex `w` to the first vertex after `w` along the unique path in `T` from `w` to `v₀`. -/
noncomputable def treeParent (hT : T.IsTree) (v₀ w : V) : V :=
  (treePathToRoot hT w v₀).getVert 1

theorem treeParent_def (hT : T.IsTree) (v₀ w : V) :
    treeParent hT v₀ w = ((hT.existsUnique_path w v₀).choose).getVert 1 := by
  rfl

/-- At the root `v₀`, `treeParent` fixes `v₀`. -/
@[simp]
theorem treeParent_root (hT : T.IsTree) (v₀ : V) : treeParent hT v₀ v₀ = v₀ := by
  have hnil : (Walk.nil : T.Walk v₀ v₀) = treePathToRoot hT v₀ v₀ :=
    eq_treePathToRoot_of_isPath hT Walk.IsPath.nil
  rw [treeParent, ← hnil]
  rfl

/-- Every non-root vertex `w ≠ v₀` in a tree `T` is adjacent to `treeParent hT v₀ w`, and its
distance to `v₀` decreases by `1` upon stepping to `treeParent hT v₀ w`. -/
theorem adj_and_dist_treeParent_of_ne (hT : T.IsTree) {v₀ w : V} (hw : w ≠ v₀) :
    T.Adj w (treeParent hT v₀ w) ∧ T.dist v₀ w = T.dist v₀ (treeParent hT v₀ w) + 1 := by
  have hp_path : (treePathToRoot hT w v₀).IsPath := treePathToRoot_isPath hT w v₀
  have hp_len : (treePathToRoot hT w v₀).length = T.dist v₀ w :=
    treePathToRoot_length_eq_dist hT w v₀
  rcases hp_def : treePathToRoot hT w v₀ with _ | @⟨_, u, _, hadj, q⟩
  · exact absurd rfl hw
  · rw [hp_def] at hp_path hp_len
    have hparent : treeParent hT v₀ w = u := by
      simp [treeParent, hp_def, Walk.getVert_cons _ _ one_ne_zero]
    have hq_path : q.IsPath := ((Walk.cons_isPath_iff hadj q).mp hp_path).1
    have hq_eq : q = treePathToRoot hT u v₀ := eq_treePathToRoot_of_isPath hT hq_path
    have hq_len : q.length = T.dist v₀ u := by
      rw [hq_eq, treePathToRoot_length_eq_dist]
    rw [hparent]
    refine ⟨hadj, ?_⟩
    rw [← hp_len, Walk.length_cons, hq_len]

theorem adj_treeParent_of_ne (hT : T.IsTree) {v₀ w : V} (hw : w ≠ v₀) :
    T.Adj w (treeParent hT v₀ w) :=
  (adj_and_dist_treeParent_of_ne hT hw).1

theorem dist_eq_dist_treeParent_add_one (hT : T.IsTree) {v₀ w : V} (hw : w ≠ v₀) :
    T.dist v₀ w = T.dist v₀ (treeParent hT v₀ w) + 1 :=
  (adj_and_dist_treeParent_of_ne hT hw).2

theorem dist_treeParent_lt (hT : T.IsTree) {v₀ w : V} (hw : w ≠ v₀) :
    T.dist v₀ (treeParent hT v₀ w) < T.dist v₀ w := by
  have h := dist_eq_dist_treeParent_add_one hT hw
  omega

/-- Every vertex `w` lies in the closed neighborhood of `treeParent hT v₀ w`. -/
theorem self_mem_closedNeighborSet_treeParent (hT : T.IsTree) (v₀ w : V) :
    w ∈ T.closedNeighborSet (treeParent hT v₀ w) := by
  rcases eq_or_ne w v₀ with rfl | hw
  · simp
  · exact (T.mem_closedNeighborSet _ w).mpr (Or.inr (adj_treeParent_of_ne hT hw).symm)

/-- Tree-edge orientation dichotomy toward the root `v₀`: for every edge `w — u` of `T`, either
`u = parent(w)` (with `w ≠ v₀`) or `w = parent(u)` (with `u ≠ v₀`). -/
theorem eq_treeParent_or_treeParent_eq_of_adj (hT : T.IsTree) (v₀ : V) {w u : V}
    (hadj : T.Adj w u) :
    (w ≠ v₀ ∧ u = treeParent hT v₀ w) ∨ (u ≠ v₀ ∧ w = treeParent hT v₀ u) := by
  classical
  set q := treePathToRoot hT u v₀ with hq_def
  have hq_path : q.IsPath := treePathToRoot_isPath hT u v₀
  by_cases hw : w ∈ q.support
  · right
    have hu_ne : u ≠ v₀ := by
      rintro rfl
      have hnil : (Walk.nil : T.Walk u u) = q :=
        eq_treePathToRoot_of_isPath hT Walk.IsPath.nil
      rw [← hnil] at hw
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact hadj.ne hw
    have htake_path : (q.takeUntil w hw).IsPath := hq_path.takeUntil hw
    have hedge_path : (Walk.cons hadj.symm Walk.nil).IsPath := by
      simp [Walk.cons_isPath_iff, hadj.ne.symm]
    have htake_eq : q.takeUntil w hw = Walk.cons hadj.symm Walk.nil :=
      (hT.existsUnique_path u w).unique htake_path hedge_path
    have hq_split : q = Walk.cons hadj.symm (q.dropUntil w hw) := by
      have hspec := q.take_spec hw
      rw [htake_eq] at hspec
      simpa using hspec.symm
    refine ⟨hu_ne, ?_⟩
    rw [treeParent, ← hq_def, hq_split]
    simp [Walk.getVert_cons _ _ one_ne_zero]
  · left
    have hw_ne : w ≠ v₀ := by
      rintro rfl
      exact hw q.end_mem_support
    have hcons_path : (Walk.cons hadj q).IsPath := hq_path.cons hw
    have hcons_eq : Walk.cons hadj q = treePathToRoot hT w v₀ :=
      eq_treePathToRoot_of_isPath hT hcons_path
    refine ⟨hw_ne, ?_⟩
    simp [treeParent, ← hcons_eq, Walk.getVert_cons _ _ one_ne_zero]

/-- If `edist_T(p, w) ≤ 2` and `w` is not dominated by `parent(p)`, then `p` is forced to be
either `parent(w)` or `parent(parent(w))` (with `w ≠ v₀`, and `parent(w) ≠ v₀` in the second
case). -/
theorem eq_treeParent_or_treeParent_treeParent_of_edist_le_two (hT : T.IsTree) {v₀ p w : V}
    (hedist : T.edist p w ≤ 2) (hndom : w ∉ T.closedNeighborSet (treeParent hT v₀ p)) :
    (w ≠ v₀ ∧ p = treeParent hT v₀ w) ∨
      (w ≠ v₀ ∧ treeParent hT v₀ w ≠ v₀ ∧ p = treeParent hT v₀ (treeParent hT v₀ w)) := by
  have hp_ne_w : p ≠ w := by
    rintro rfl
    exact hndom (self_mem_closedNeighborSet_treeParent hT v₀ p)
  by_cases hadj_pw : T.Adj p w
  · rcases eq_treeParent_or_treeParent_eq_of_adj hT v₀ hadj_pw.symm with ⟨hw_ne, hpeq⟩ | ⟨_, hweq⟩
    · exact Or.inl ⟨hw_ne, hpeq⟩
    · exfalso
      apply hndom
      rw [← hweq]
      exact T.self_mem_closedNeighborSet w
  · have hcommon : (T.commonNeighbors p w).Nonempty := by
      by_contra hno
      rw [Set.not_nonempty_iff_eq_empty] at hno
      have hgt : (2 : ℕ∞) < T.edist p w :=
        two_lt_edist_iff.mpr ⟨hp_ne_w, hadj_pw, hno⟩
      exact not_lt_of_ge hedist hgt
    obtain ⟨u, hu⟩ := hcommon
    rw [mem_commonNeighbors] at hu
    rcases hu with ⟨hadj_pu, hadj_wu⟩
    rcases eq_treeParent_or_treeParent_eq_of_adj hT v₀ hadj_pu.symm with ⟨hu_ne, hpeq⟩ | ⟨_, hueq⟩
    · rcases eq_treeParent_or_treeParent_eq_of_adj hT v₀ hadj_wu with
        ⟨hw_ne, hueq'⟩ | ⟨_, hweq⟩
      · refine Or.inr ⟨hw_ne, ?_, ?_⟩
        · rwa [← hueq']
        · rw [← hueq', hpeq]
      · exact absurd (hpeq.trans hweq.symm) hp_ne_w
    · exfalso
      apply hndom
      rw [← hueq]
      exact (T.mem_closedNeighborSet u w).mpr (Or.inr hadj_wu.symm)

end RootedTreeParent

section TreeDominationEqPacking

variable {V : Type*} [Fintype V]

/-- For any maximum-cardinality `2`-packing `P` of a finite tree `T` that maximizes the total root
distance `∑_{p ∈ P} dist_T(v₀, p)` among maximum-cardinality `2`-packings, the parent set
`{parent(p) | p ∈ P}` dominates `T`. -/
theorem isDominatingSet_image_treeParent_of_max_dist_sum {T : SimpleGraph V} (hT : T.IsTree)
    (v₀ : V) {P : Finset V} [DecidableEq V] (hP : T.IsTwoPacking (P : Set V))
    (hcard : P.card = T.packingNumber)
    (hmax : ∀ P' : Finset V, T.IsTwoPacking (P' : Set V) → P'.card = T.packingNumber →
      ∑ p ∈ P', T.dist v₀ p ≤ ∑ p ∈ P, T.dist v₀ p) :
    T.IsDominatingSet ((P.image (treeParent hT v₀) : Finset V) : Set V) := by
  rw [isDominatingSet_iff]
  intro w hw
  by_contra! hnone
  have hndom : ∀ p ∈ P, w ∉ T.closedNeighborSet (treeParent hT v₀ p) := by
    intro p hp hmem
    have hmem_im : treeParent hT v₀ p ∈ (P.image (treeParent hT v₀) : Finset V) :=
      Finset.mem_image_of_mem _ hp
    rcases (T.mem_closedNeighborSet _ w).mp hmem with rfl | hadj
    · exact hw (Finset.mem_coe.mpr hmem_im)
    · exact hnone (treeParent hT v₀ p) (Finset.mem_coe.mpr hmem_im) hadj.symm
  have hwP : w ∉ P := fun hw_in ↦
    hndom w hw_in (self_mem_closedNeighborSet_treeParent hT v₀ w)
  have hnot_ins : ¬ T.IsTwoPacking ((insert w P : Finset V) : Set V) := by
    intro hP_ins
    have hle := T.le_packingNumber_of_isTwoPacking hP_ins
    rw [Finset.card_insert_of_notMem hwP, hcard] at hle
    omega
  have hex_close : ∃ p ∈ P, ¬ Disjoint (T.closedNeighborSet p) (T.closedNeighborSet w) := by
    by_contra! hall
    apply hnot_ins
    rw [Finset.coe_insert, isTwoPacking_iff]
    intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hxP
    · rcases Set.mem_insert_iff.mp hy with rfl | hyP
      · exact absurd rfl hxy
      · exact (hall y hyP).symm
    · rcases Set.mem_insert_iff.mp hy with rfl | hyP
      · exact hall x hxP
      · exact (isTwoPacking_iff T (P : Set V)).mp hP hxP hyP hxy
  obtain ⟨pw, hpw_mem, hpw_ndisj⟩ := hex_close
  have hclose_cases : ∀ q ∈ P, ¬ Disjoint (T.closedNeighborSet q) (T.closedNeighborSet w) →
      (w ≠ v₀ ∧ q = treeParent hT v₀ w) ∨
        (w ≠ v₀ ∧ treeParent hT v₀ w ≠ v₀ ∧ q = treeParent hT v₀ (treeParent hT v₀ w)) := by
    intro q hq hq_ndisj
    have hqw_ne : q ≠ w := fun h ↦ hwP (h ▸ hq)
    have hedist_le : T.edist q w ≤ 2 := by
      by_contra hgt
      have h3 : (3 : ℕ∞) ≤ T.edist q w := by
        have h23 : (2 : ℕ∞) + 1 = 3 := by norm_num
        rw [← h23, ENat.add_one_le_iff (by simp)]
        exact not_le.mp hgt
      exact hq_ndisj ((T.disjoint_closedNeighborSet_iff_three_le_edist hqw_ne).mpr h3)
    exact eq_treeParent_or_treeParent_treeParent_of_edist_le_two hT hedist_le (hndom q hq)
  have huniq : ∀ q ∈ P, ¬ Disjoint (T.closedNeighborSet q) (T.closedNeighborSet w) → q = pw := by
    intro q hq hq_ndisj
    have hq_or := hclose_cases q hq hq_ndisj
    have hpw_or := hclose_cases pw hpw_mem hpw_ndisj
    have hadj_parents : ∀ (h1 : treeParent hT v₀ w ≠ v₀),
        ¬ (treeParent hT v₀ w ∈ P ∧ treeParent hT v₀ (treeParent hT v₀ w) ∈ P) := by
      intro h1 ⟨hm1, hm2⟩
      have hadj := adj_treeParent_of_ne hT h1
      exact hP.isIndepSet hm1 hm2 hadj.ne hadj
    rcases hq_or with ⟨_, rfl⟩ | ⟨_, h1, rfl⟩ <;>
      rcases hpw_or with ⟨_, hpw_eq⟩ | ⟨_, h2, hpw_eq⟩
    · exact hpw_eq.symm
    · exact absurd ⟨hq, hpw_eq ▸ hpw_mem⟩ (hadj_parents h2)
    · exact absurd ⟨hpw_eq ▸ hpw_mem, hq⟩ (hadj_parents h1)
    · exact hpw_eq.symm
  have hdist_lt : T.dist v₀ pw < T.dist v₀ w := by
    rcases hclose_cases pw hpw_mem hpw_ndisj with ⟨hw_ne, rfl⟩ | ⟨hw_ne, h1, rfl⟩
    · exact dist_treeParent_lt hT hw_ne
    · exact (dist_treeParent_lt hT h1).trans (dist_treeParent_lt hT hw_ne)
  let P' : Finset V := insert w (P.erase pw)
  have hw_notMem_erase : w ∉ P.erase pw := fun hm ↦ hwP (Finset.mem_of_mem_erase hm)
  have hP'_pack : T.IsTwoPacking (P' : Set V) := by
    rw [Finset.coe_insert, isTwoPacking_iff]
    intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hx_er
    · rcases Set.mem_insert_iff.mp hy with rfl | hy_er
      · exact absurd rfl hxy
      · rw [Finset.mem_coe, Finset.mem_erase] at hy_er
        by_contra hnd
        exact hy_er.1 (huniq y hy_er.2 fun hd ↦ hnd hd.symm)
    · rcases Set.mem_insert_iff.mp hy with rfl | hy_er
      · rw [Finset.mem_coe, Finset.mem_erase] at hx_er
        by_contra hnd
        exact hx_er.1 (huniq x hx_er.2 hnd)
      · exact (isTwoPacking_iff T (P : Set V)).mp hP
          (Finset.mem_of_mem_erase hx_er) (Finset.mem_of_mem_erase hy_er) hxy
  have hP'_card : P'.card = T.packingNumber := by
    rw [Finset.card_insert_of_notMem hw_notMem_erase, Finset.card_erase_of_mem hpw_mem, hcard]
    have hpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨pw, hpw_mem⟩
    rw [← hcard]
    omega
  have hsum_gt : ∑ p ∈ P, T.dist v₀ p < ∑ p ∈ P', T.dist v₀ p := by
    have hsum_P : ∑ p ∈ P, T.dist v₀ p =
        T.dist v₀ pw + ∑ p ∈ P.erase pw, T.dist v₀ p :=
      (Finset.add_sum_erase P (fun p ↦ T.dist v₀ p) hpw_mem).symm
    have hsum_P' : ∑ p ∈ P', T.dist v₀ p =
        T.dist v₀ w + ∑ p ∈ P.erase pw, T.dist v₀ p :=
      Finset.sum_insert hw_notMem_erase
    omega
  exact not_lt_of_ge (hmax P' hP'_pack hP'_card) hsum_gt

/-- For every finite tree `T`, the domination number equals the packing number: `γ(T) = ρ(T)`. -/
theorem dominationNumber_eq_packingNumber_of_isTree {T : SimpleGraph V} (hT : T.IsTree) :
    T.dominationNumber = T.packingNumber := by
  classical
  refine le_antisymm ?_ T.packingNumber_le_dominationNumber
  obtain ⟨v₀⟩ := hT.connected.nonempty
  let OptPackings : Finset (Finset V) :=
    Finset.univ.filter fun P : Finset V ↦
      T.IsTwoPacking (P : Set V) ∧ P.card = T.packingNumber
  have hOpt_ne : OptPackings.Nonempty := by
    obtain ⟨P₀, hP₀, hcard₀⟩ := T.exists_isTwoPacking_card_eq_packingNumber
    exact ⟨P₀, Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, hP₀, hcard₀⟩⟩
  obtain ⟨P, hP_mem, hP_max⟩ :=
    OptPackings.exists_max_image (fun Q : Finset V ↦ ∑ p ∈ Q, T.dist v₀ p) hOpt_ne
  obtain ⟨_, hP_pack, hP_card⟩ := Finset.mem_filter.mp hP_mem
  have hdom : T.IsDominatingSet ((P.image (treeParent hT v₀) : Finset V) : Set V) :=
    isDominatingSet_image_treeParent_of_max_dist_sum hT v₀ hP_pack hP_card fun P' hP' hc' ↦
      hP_max P' (Finset.mem_filter.mpr ⟨Finset.mem_univ P', hP', hc'⟩)
  calc
    T.dominationNumber ≤ (P.image (treeParent hT v₀)).card :=
      T.dominationNumber_le_of_isDominatingSet hdom
    _ ≤ P.card := Finset.card_image_le
    _ = T.packingNumber := hP_card

end TreeDominationEqPacking

end Papers.arxiv_2602_18402
