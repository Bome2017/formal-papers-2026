module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.Defs
public import Papers.arxiv_2608_06073.RootBipartite
import PaperLib.Combinatorics.Digraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Maximum-Outdegree Root and Shallow Spanning Claw (`arXiv:2608.06073`)

Constructs spanning claws from branch-tail lists (`clawOfBranchTails`), establishes basic
maximum-outdegree and subset Hall-expansion bounds for finite tournaments, and formalizes the
shallow spanning claw lemma at a maximum-outdegree vertex from Jiangdong
Ai and Yongxin Lan, *Improved Bounds for Unavoidable Claws in Tournaments*
(`final3__2_.tex`, `arXiv:2608.06073`).

## Main declarations

- `Papers.arxiv_2608_06073.clawOfBranchTails`: reusable builder converting disjoint
  branch-tail lists covering `V \ ({w} ∪ P₀)` into a spanning claw copy rooted at `w`.
- `Papers.arxiv_2608_06073.exists_maxOutDegree`: existence of a maximum-outdegree vertex in a
  nonempty finite digraph.
- `Papers.arxiv_2608_06073.two_mul_outDegree_ge_of_maxOutDegree`: lower bound `N ≤ 2 * d⁺(v)`
  for a maximum-outdegree vertex `v` in an `(N + 1)`-vertex tournament.
- `Papers.arxiv_2608_06073.forall_card_le_two_mul_rootParents_of_maxOutDegree`: expansion
  bound `|Z| ≤ 2 * |Γ(Z)|` for subsets `Z ⊆ N⁻(v)` at a maximum-outdegree vertex `v`.
- `Papers.arxiv_2608_06073.exists_spanning_claw_of_capacityTwo_map`: builds a shallow spanning
  claw with branch lengths in `{1, 2, 3}` from any capacity-two parent map at `v`.
- `Papers.arxiv_2608_06073.exists_spanning_shallow_claw_at_maxOutDegree`: formalization of
   at any maximum-outdegree vertex `v`.

## Source correspondence

- `final3__2_.tex`:
  - Section 3 (, , lines 137–147):
    `forall_card_le_two_mul_rootParents_of_maxOutDegree`,
    `exists_spanning_claw_of_capacityTwo_map`,
    `exists_spanning_shallow_claw_at_maxOutDegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06073

open Finset

/-! ### 1. Reusable Spanning Claw Builder from Branch Tails -/

/-- Build a spanning claw copy `(clawDigraph μ).Copy T` rooted at `w` from a set `P₀` of
out-neighbors of `w` and pairwise disjoint branch tails `children p` whose chains cover `V`. -/
theorem clawOfBranchTails {V : Type*} [Fintype V] {T : Digraph V} {N : ℕ}
    (hcard : Fintype.card V = N + 1) (w : V) (P₀ : Finset V)
    (hw_out : ∀ p ∈ P₀, T.Adj w p) (children : P₀ → List V) (hw_notMem : w ∉ P₀)
    (hchain : ∀ p : P₀, (p.1 :: children p).IsChain T.Adj)
    (hnodup : ∀ p : P₀, (children p).Nodup)
    (hdisj_root : ∀ p : P₀, w ∉ children p)
    (hdisj_P₀ : ∀ p : P₀, ∀ q ∈ P₀, q ∉ children p)
    (hdisj_pair : ∀ p₁ p₂ : P₀, p₁ ≠ p₂ → ∀ x, x ∈ children p₁ → x ∉ children p₂)
    (hcover : ∀ v : V, v = w ∨ v ∈ P₀ ∨ ∃ p : P₀, v ∈ children p) :
    ∃ (μ : Nat.Partition N) (g : (clawDigraph μ).Copy T),
      g none = w ∧
      μ.parts = Finset.univ.val.map (fun p : P₀ ↦ 1 + (children p).length) ∧
      μ.parts.card = P₀.card := by
  classical
  let ps : List P₀ := (Finset.univ : Finset P₀).toList
  have hps_nodup : ps.Nodup := Finset.nodup_toList _
  have hps_mem : ∀ p : P₀, p ∈ ps := fun p ↦ Finset.mem_toList.mpr (Finset.mem_univ p)
  have hps_coe : (ps : Multiset P₀) = (Finset.univ : Finset P₀).val := Finset.coe_toList _
  let L : List ℕ := ps.map (fun p : P₀ ↦ 1 + (children p).length)
  have hL_len : L.length = ps.length := List.length_map _
  have hL_get : ∀ i : Fin L.length,
      L[i] = 1 + (children (ps[i.1]'(hL_len ▸ i.2))).length := by
    intro i
    simp [L]
  let branch : (i : Fin L.length) → Fin L[i] → V := fun i j ↦
    let p : P₀ := ps[i.1]'(hL_len ▸ i.2)
    (p.1 :: children p)[j.1]'(by
      have hj : j.1 < 1 + (children p).length := Nat.lt_of_lt_of_eq j.2 (hL_get i)
      rw [List.length_cons]
      omega)
  have hr : ∀ i j, branch i j ≠ w := by
    intro i j hw
    let p : P₀ := ps[i.1]'(hL_len ▸ i.2)
    have hmem : branch i j ∈ p.1 :: children p := List.getElem_mem _
    rw [hw] at hmem
    rcases List.mem_cons.mp hmem with hwp | hwc
    · exact hw_notMem (hwp ▸ p.2)
    · exact hdisj_root p hwc
  have hinj : Function.Injective fun q : Σ i : Fin L.length, Fin L[i] ↦ branch q.1 q.2 := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    let p₁ : P₀ := ps[i₁.1]'(hL_len ▸ i₁.2)
    let p₂ : P₀ := ps[i₂.1]'(hL_len ▸ i₂.2)
    rcases j₁ with ⟨_ | k₁, hk₁⟩ <;> rcases j₂ with ⟨_ | k₂, hk₂⟩
    · have hp : p₁ = p₂ := Subtype.ext h
      have hi12 : i₁.1 = i₂.1 := (hps_nodup.getElem_inj_iff).mp hp
      have hi : i₁ = i₂ := Fin.ext hi12
      subst hi
      rfl
    · have hk₂' : k₂ < (children p₂).length := by
        rw [hL_get i₂] at hk₂
        change k₂ + 1 < 1 + (children p₂).length at hk₂
        omega
      have hmem : p₁.1 ∈ children p₂ := by
        have h' : p₁.1 = (children p₂)[k₂]'hk₂' := h
        exact h' ▸ List.getElem_mem _
      exact (hdisj_P₀ p₂ p₁.1 p₁.2 hmem).elim
    · have hk₁' : k₁ < (children p₁).length := by
        rw [hL_get i₁] at hk₁
        change k₁ + 1 < 1 + (children p₁).length at hk₁
        omega
      have hmem : p₂.1 ∈ children p₁ := by
        have h' : p₂.1 = (children p₁)[k₁]'hk₁' := h.symm
        exact h' ▸ List.getElem_mem _
      exact (hdisj_P₀ p₁ p₂.1 p₂.2 hmem).elim
    · have hk₁' : k₁ < (children p₁).length := by
        rw [hL_get i₁] at hk₁
        change k₁ + 1 < 1 + (children p₁).length at hk₁
        omega
      have hk₂' : k₂ < (children p₂).length := by
        rw [hL_get i₂] at hk₂
        change k₂ + 1 < 1 + (children p₂).length at hk₂
        omega
      have h' : (children p₁)[k₁]'hk₁' = (children p₂)[k₂]'hk₂' := h
      by_cases hi12 : i₁.1 = i₂.1
      · have hi : i₁ = i₂ := Fin.ext hi12
        subst hi
        have hk12 : k₁ = k₂ := ((hnodup p₁).getElem_inj_iff).mp h'
        subst hk12
        rfl
      · have hp12 : p₁ ≠ p₂ := fun hp ↦ hi12 ((hps_nodup.getElem_inj_iff).mp hp)
        have hmem₁ : (children p₁)[k₁]'hk₁' ∈ children p₁ := List.getElem_mem _
        have hmem₂ : (children p₁)[k₁]'hk₁' ∈ children p₂ := h' ▸ List.getElem_mem _
        exact (hdisj_pair p₁ p₂ hp12 _ hmem₁ hmem₂).elim
  have hroot : ∀ (i : Fin L.length) (h0 : 0 < L[i]), T.Adj w (branch i ⟨0, h0⟩) := by
    intro i _
    let p : P₀ := ps[i.1]'(hL_len ▸ i.2)
    exact hw_out p.1 p.2
  have hstep : ∀ (i : Fin L.length) (j : ℕ) (hj1 : j + 1 < L[i]),
      T.Adj (branch i ⟨j, Nat.lt_of_succ_lt hj1⟩) (branch i ⟨j + 1, hj1⟩) := by
    intro i j hj1
    let p : P₀ := ps[i.1]'(hL_len ▸ i.2)
    have hch := List.isChain_iff_getElem.mp (hchain p)
    have hj_len : j + 1 < (p.1 :: children p).length := by
      rw [hL_get i] at hj1
      change j + 1 < 1 + (children p).length at hj1
      rw [List.length_cons]
      omega
    exact hch j hj_len
  let f : (clawOfList L).Copy T := clawOfListCopyOfBranches w branch hr hinj hroot hstep
  have hf_surj : Function.Surjective f := by
    intro v
    rcases hcover v with rfl | hvP | ⟨p, hvp⟩
    · exact ⟨none, rfl⟩
    · let p : P₀ := ⟨v, hvP⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (hps_mem p)
      let i : Fin L.length := ⟨idx, hL_len.symm ▸ hidx⟩
      have h0 : 0 < L[i] := by rw [hL_get i]; omega
      refine ⟨some ⟨i, ⟨0, h0⟩⟩, ?_⟩
      change branch i ⟨0, h0⟩ = v
      dsimp [branch]
      exact congrArg Subtype.val hget
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (hps_mem p)
      obtain ⟨k, hk, hkget⟩ := List.mem_iff_getElem.mp hvp
      let i : Fin L.length := ⟨idx, hL_len.symm ▸ hidx⟩
      have hlen_p : ps[i.1]'(hL_len ▸ i.2) = p := hget
      have hk1 : k + 1 < L[i] := by
        rw [hL_get i, hlen_p]
        omega
      refine ⟨some ⟨i, ⟨k + 1, hk1⟩⟩, ?_⟩
      change branch i ⟨k + 1, hk1⟩ = v
      dsimp [branch]
      have hsub : ∀ {q₁ q₂ : P₀} (hq : q₁ = q₂) (j : ℕ)
          (hj₁ : j < (children q₁).length) (hj₂ : j < (children q₂).length),
          (children q₁)[j]'hj₁ = (children q₂)[j]'hj₂ := by
        rintro q₁ _ rfl j _ _
        rfl
      rw [hsub hlen_p k _ hk, hkget]
  have hcard_claw : Fintype.card (ClawVertex L) = Fintype.card V :=
    Fintype.card_of_bijective ⟨f.injective, hf_surj⟩
  have hLsum : L.sum = N := by
    rw [card_clawVertex, hcard] at hcard_claw
    omega
  have hLsum_ms : (L : Multiset ℕ).sum = N := by simpa using hLsum
  let μ : Nat.Partition N := Nat.Partition.ofSums N (L : Multiset ℕ) hLsum_ms
  have hparts_L : μ.parts = (L : Multiset ℕ) := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr]
    intro a ha
    rw [Multiset.mem_coe] at ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    omega
  have hparts : μ.parts = Finset.univ.val.map (fun p : P₀ ↦ 1 + (children p).length) := by
    rw [hparts_L]
    change (ps.map (fun p : P₀ ↦ 1 + (children p).length) : Multiset ℕ) = _
    rw [← Multiset.map_coe, hps_coe]
  have hcard_parts : μ.parts.card = P₀.card := by
    rw [hparts, Multiset.card_map]
    change (Finset.univ : Finset P₀).card = P₀.card
    rw [Finset.card_univ, Fintype.card_coe]
  exact ⟨μ, clawDigraphCopyOfPerm hparts_L f, clawDigraphCopyOfPerm_none hparts_L f, hparts,
    hcard_parts⟩

/-! ### 2. Maximum-Outdegree Tournament Bounds -/

/-- Every nonempty finite digraph has a vertex of maximum outdegree. -/
theorem exists_maxOutDegree {V : Type*} [Fintype V] [Nonempty V] (T : Digraph V) :
    ∃ v : V, ∀ u : V, T.outDegree u ≤ T.outDegree v := by
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V) T.outDegree
    Finset.univ_nonempty
  exact ⟨v, fun u ↦ hv u (Finset.mem_univ u)⟩

/-- In an `(N + 1)`-vertex tournament, any maximum-outdegree vertex `v` satisfies
`N ≤ 2 * T.outDegree v`. -/
theorem two_mul_outDegree_ge_of_maxOutDegree {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {N : ℕ} (hcard : Fintype.card V = N + 1)
    {v : V} (hv : ∀ u : V, T.outDegree u ≤ T.outDegree v) :
    N ≤ 2 * T.outDegree v := by
  have hsum_eq : ∑ u : V, T.outDegree u = (Fintype.card V).choose 2 := by
    rw [Digraph.sum_outDegree_eq_arcCount, hT.arcCount_eq_choose_two]
  have htwo_choose : 2 * (N + 1).choose 2 = (N + 1) * N := by
    rw [Nat.choose_two_right]
    have hmul : (N + 1) * (N + 1 - 1) = (N + 1) * N := by simp
    rw [hmul]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (N + 1)).two_dvd
  have hsum_le : ∑ u : V, T.outDegree u ≤ (N + 1) * T.outDegree v := by
    calc ∑ u : V, T.outDegree u
      _ ≤ ∑ _u : V, T.outDegree v := Finset.sum_le_sum fun u _ ↦ hv u
      _ = Fintype.card V * T.outDegree v := by simp
      _ = (N + 1) * T.outDegree v := by rw [hcard]
  have hmul_le : (N + 1) * N ≤ (N + 1) * (2 * T.outDegree v) := by
    calc (N + 1) * N
      _ = 2 * (N + 1).choose 2 := htwo_choose.symm
      _ = 2 * (Fintype.card V).choose 2 := by rw [hcard]
      _ = 2 * ∑ u : V, T.outDegree u := by rw [hsum_eq]
      _ ≤ 2 * ((N + 1) * T.outDegree v) := Nat.mul_le_mul_left 2 hsum_le
      _ = (N + 1) * (2 * T.outDegree v) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_le (Nat.succ_pos N)

/-- At a maximum-outdegree vertex `v` of a finite tournament, every `Z ⊆ rootInFinset T v`
satisfies `Z.card ≤ 2 * (rootParents T v Z).card`. -/
theorem forall_card_le_two_mul_rootParents_of_maxOutDegree {V : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) {v : V}
    (hv : ∀ u : V, T.outDegree u ≤ T.outDegree v) :
    ∀ Z ⊆ rootInFinset T v, Z.card ≤ 2 * (rootParents T v Z).card := by
  classical
  intro Z hZ
  by_cases hZ_empty : Z = ∅
  · subst hZ_empty
    simp
  have hZ_pos : 0 < Z.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hZ_empty)
  let A : Finset V := rootParents T v Z
  let B : Finset V := rootOutFinset T v \ A
  have hA_sub : A ⊆ rootOutFinset T v := rootParents_subset_rootOutFinset T v Z
  have hAB_card : A.card + B.card = T.outDegree v := by
    have h := Finset.card_sdiff_add_card_eq_card hA_sub
    rw [card_rootOutFinset] at h
    dsimp [B]
    omega
  have hsum_upper : ∑ z ∈ Z, T.outDegree z ≤ Z.card * (A.card + B.card) := by
    calc ∑ z ∈ Z, T.outDegree z
      _ ≤ ∑ _z ∈ Z, T.outDegree v := Finset.sum_le_sum fun z _ ↦ hv z
      _ = Z.card * T.outDegree v := by simp
      _ = Z.card * (A.card + B.card) := by rw [hAB_card]
  have hv_notMem_B : v ∉ B := fun hvB ↦
    notMem_rootOutFinset_self hT.isLoopless v (Finset.sdiff_subset hvB)
  have hdisj_BZ : Disjoint B Z :=
    (disjoint_rootOutFinset_rootInFinset hT.isOriented v).mono Finset.sdiff_subset hZ
  have hdeg_lower : ∀ z ∈ Z,
      1 + B.card + (Z.filter fun w ↦ T.Adj z w).card ≤ T.outDegree z := by
    intro z hz
    let Sz : Finset V := insert v B ∪ (Z.filter fun w ↦ T.Adj z w)
    have hSz_sub : Sz ⊆ rootOutFinset T z := by
      intro x hx
      rw [mem_rootOutFinset]
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_insert.mp hx1 with rfl | hxB
        · exact mem_rootInFinset.mp (hZ hz)
        · have hxOut : T.Adj v x := mem_rootOutFinset.mp (Finset.sdiff_subset hxB)
          have hxNotA : x ∉ A := (Finset.mem_sdiff.mp hxB).2
          have hxNotAdj : ¬ T.Adj x z := by
            intro hxz
            exact hxNotA (mem_rootParents.mpr ⟨hxOut, z, hz, hxz⟩)
          have hne : x ≠ z := by
            intro heq
            subst heq
            exact Finset.disjoint_left.mp hdisj_BZ hxB hz
          exact (hT.adj_iff_not_adj hne.symm).mpr hxNotAdj
      · exact (Finset.mem_filter.mp hx2).2
    have hdisj_Sz : Disjoint (insert v B) (Z.filter fun w ↦ T.Adj z w) := by
      rw [Finset.disjoint_insert_left]
      refine ⟨?_, hdisj_BZ.mono_right (Finset.filter_subset _ _)⟩
      intro hvF
      exact notMem_rootInFinset_self hT.isLoopless v (hZ (Finset.mem_filter.mp hvF).1)
    have hSz_card : Sz.card = 1 + B.card + (Z.filter fun w ↦ T.Adj z w).card := by
      rw [Finset.card_union_of_disjoint hdisj_Sz, Finset.card_insert_of_notMem hv_notMem_B]
      omega
    have hle := Finset.card_le_card hSz_sub
    rw [card_rootOutFinset, hSz_card] at hle
    exact hle
  have hsum_lower : Z.card * (1 + B.card) + ∑ z ∈ Z, (Z.filter fun w ↦ T.Adj z w).card ≤
      ∑ z ∈ Z, T.outDegree z := by
    calc Z.card * (1 + B.card) + ∑ z ∈ Z, (Z.filter fun w ↦ T.Adj z w).card
      _ = (∑ _z ∈ Z, (1 + B.card)) + ∑ z ∈ Z, (Z.filter fun w ↦ T.Adj z w).card := by simp
      _ = ∑ z ∈ Z, (1 + B.card + (Z.filter fun w ↦ T.Adj z w).card) := by
        rw [← Finset.sum_add_distrib]
      _ ≤ ∑ z ∈ Z, T.outDegree z := Finset.sum_le_sum hdeg_lower
  let Tind : Digraph (Z : Set V) := T.induce (Z : Set V)
  have hTind : Tind.IsTournament := hT.induce (Z : Set V)
  have hcardZ : Fintype.card (Z : Set V) = Z.card := Fintype.card_coe Z
  have harc_ind : Tind.arcCount = Z.card.choose 2 := by
    rw [hTind.arcCount_eq_choose_two, hcardZ]
  have hdeg_ind : ∀ z : (Z : Set V),
      Tind.outDegree z = (Z.filter fun w ↦ T.Adj z.1 w).card := by
    intro z
    rw [Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨w.2, Digraph.induce_adj.mp (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      obtain ⟨hwZ, hzw⟩ := Finset.mem_filter.mp hw
      exact ⟨⟨w, hwZ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Digraph.induce_adj.mpr hzw⟩, rfl⟩
  have hinternal : ∑ z ∈ Z, (Z.filter fun w ↦ T.Adj z w).card = Z.card.choose 2 := by
    calc ∑ z ∈ Z, (Z.filter fun w ↦ T.Adj z w).card
      _ = ∑ z : (Z : Set V), (Z.filter fun w ↦ T.Adj z.1 w).card := by
        symm
        exact Finset.sum_coe_sort Z fun z ↦ (Z.filter fun w ↦ T.Adj z w).card
      _ = ∑ z : (Z : Set V), Tind.outDegree z := by
        refine Finset.sum_congr rfl fun z _ ↦ (hdeg_ind z).symm
      _ = Tind.arcCount := Digraph.sum_outDegree_eq_arcCount Tind
      _ = Z.card.choose 2 := harc_ind
  have htwo_choose : 2 * Z.card.choose 2 = Z.card * (Z.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self Z.card).two_dvd
  have hineq : 2 * (Z.card * (1 + B.card)) + Z.card * (Z.card - 1) ≤
      2 * (Z.card * (A.card + B.card)) := by
    calc 2 * (Z.card * (1 + B.card)) + Z.card * (Z.card - 1)
      _ = 2 * (Z.card * (1 + B.card)) + 2 * Z.card.choose 2 := by rw [htwo_choose]
      _ = 2 * (Z.card * (1 + B.card) + Z.card.choose 2) := (Nat.mul_add 2 _ _).symm
      _ = 2 * (Z.card * (1 + B.card) + ∑ z ∈ Z, (Z.filter fun w ↦ T.Adj z w).card) := by
        rw [hinternal]
      _ ≤ 2 * ∑ z ∈ Z, T.outDegree z := Nat.mul_le_mul_left 2 hsum_lower
      _ ≤ 2 * (Z.card * (A.card + B.card)) := Nat.mul_le_mul_left 2 hsum_upper
  have hmul_sub : Z.card * (Z.card - 1) + Z.card = Z.card * Z.card := by
    cases hZc : Z.card with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  have hstep1 : Z.card * (Z.card + 1) ≤ Z.card * (2 * A.card) := by
    have h1 : Z.card * (Z.card + 1) + 2 * (Z.card * B.card) =
        2 * (Z.card * (1 + B.card)) + Z.card * (Z.card - 1) := by
      calc Z.card * (Z.card + 1) + 2 * (Z.card * B.card)
        _ = Z.card * Z.card + Z.card + 2 * (Z.card * B.card) := by ring
        _ = (Z.card * (Z.card - 1) + Z.card) + Z.card + 2 * (Z.card * B.card) := by
          rw [hmul_sub]
        _ = 2 * (Z.card * (1 + B.card)) + Z.card * (Z.card - 1) := by ring
    have h2 : Z.card * (2 * A.card) + 2 * (Z.card * B.card) =
        2 * (Z.card * (A.card + B.card)) := by ring
    omega
  have hstep2 : Z.card + 1 ≤ 2 * A.card := Nat.le_of_mul_le_mul_left hstep1 hZ_pos
  dsimp [A] at hstep2
  omega

/-! ### 3. Shallow Spanning Claws from Capacity-Two Maps -/

private noncomputable def fiberChildren {V : Type*} [Fintype V] {T : Digraph V}
    {v : V} (f : rootInFinset T v → rootOutFinset T v) (p : rootOutFinset T v) : List V := by
  classical
  exact match (rootFiber f p).toList with
    | [] => []
    | [q] => [q.1]
    | [q₁, q₂] => if T.Adj q₁.1 q₂.1 then [q₁.1, q₂.1] else [q₂.1, q₁.1]
    | l => l.map Subtype.val

private lemma length_fiberChildren_eq_card {V : Type*} [Fintype V] {T : Digraph V}
    {v : V} (f : rootInFinset T v → rootOutFinset T v) (p : rootOutFinset T v) :
    (fiberChildren f p).length = (rootFiber f p).card := by
  classical
  unfold fiberChildren
  have hlen : (rootFiber f p).toList.length = (rootFiber f p).card := Finset.length_toList _
  rw [← hlen]
  rcases (rootFiber f p).toList with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, t⟩⟩⟩
  · rfl
  · rfl
  · dsimp only
    split_ifs <;> rfl
  · simp

private lemma mem_fiberChildren_iff {V : Type*} [Fintype V] {T : Digraph V}
    {v : V} (f : rootInFinset T v → rootOutFinset T v) (p : rootOutFinset T v) (x : V) :
    x ∈ fiberChildren f p ↔ ∃ q ∈ rootFiber f p, q.1 = x := by
  classical
  unfold fiberChildren
  have hmem : ∀ q : rootInFinset T v, q ∈ (rootFiber f p).toList ↔ q ∈ rootFiber f p :=
    fun q ↦ Finset.mem_toList
  rcases h : (rootFiber f p).toList with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, t⟩⟩⟩
  · constructor
    · intro hx
      cases hx
    · rintro ⟨q, hq, _⟩
      have hq' := (hmem q).mpr hq
      rw [h] at hq'
      cases hq'
  · constructor
    · intro hx
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨q₁, (hmem q₁).mp (h ▸ List.mem_cons_self), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' := (hmem q).mpr hq
      rw [h, List.mem_singleton] at hq'
      subst hq'
      exact List.mem_singleton.mpr rfl
  · constructor
    · intro hx
      dsimp only at hx
      split_ifs at hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨q₁, (hmem q₁).mp (h ▸ List.mem_cons_self), rfl⟩
        · rcases List.mem_singleton.mp hx' with rfl
          exact ⟨q₂, (hmem q₂).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨q₂, (hmem q₂).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
        · rcases List.mem_singleton.mp hx' with rfl
          exact ⟨q₁, (hmem q₁).mp (h ▸ List.mem_cons_self), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' := (hmem q).mpr hq
      rw [h] at hq'
      dsimp only
      split_ifs <;> rcases List.mem_cons.mp hq' with rfl | hq''
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp hq'' with rfl
        exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
      · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
      · rcases List.mem_singleton.mp hq'' with rfl
        exact List.mem_cons_self
  · simp only [List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, (hmem q).mp (h ▸ hq), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, h ▸ (hmem q).mpr hq, rfl⟩

private lemma nodup_fiberChildren {V : Type*} [Fintype V] {T : Digraph V}
    {v : V} (f : rootInFinset T v → rootOutFinset T v)
    (hf_load : ∀ p : rootOutFinset T v, (rootFiber f p).card ≤ 2)
    (p : rootOutFinset T v) :
    (fiberChildren f p).Nodup := by
  classical
  unfold fiberChildren
  have hnd : (rootFiber f p).toList.Nodup := Finset.nodup_toList _
  have hlen : (rootFiber f p).toList.length ≤ 2 := by
    rw [Finset.length_toList]
    exact hf_load p
  rcases h : (rootFiber f p).toList with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, t⟩⟩⟩
  · exact List.nodup_nil
  · exact List.nodup_singleton _
  · rw [h] at hnd
    have hne : q₁ ≠ q₂ := by
      intro heq
      subst heq
      simp at hnd
    have hne' : q₁.1 ≠ q₂.1 := fun heq ↦ hne (Subtype.ext heq)
    dsimp only
    split_ifs
    · exact List.nodup_cons.mpr ⟨by simp [hne'], List.nodup_singleton _⟩
    · exact List.nodup_cons.mpr ⟨by simp [hne'.symm], List.nodup_singleton _⟩
  · rw [h] at hlen
    simp at hlen

private lemma isChain_fiberChildren {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {v : V} (f : rootInFinset T v → rootOutFinset T v)
    (hf_adj : ∀ q : rootInFinset T v, T.Adj (f q).1 q.1)
    (hf_load : ∀ p : rootOutFinset T v, (rootFiber f p).card ≤ 2)
    (p : rootOutFinset T v) :
    (p.1 :: fiberChildren f p).IsChain T.Adj := by
  classical
  unfold fiberChildren
  have hnd : (rootFiber f p).toList.Nodup := Finset.nodup_toList _
  have hmem : ∀ q : rootInFinset T v, q ∈ (rootFiber f p).toList → T.Adj p.1 q.1 := by
    intro q hq
    have hfq : f q = p := (mem_rootFiber f p q).mp (Finset.mem_toList.mp hq)
    simpa [hfq] using hf_adj q
  have hlen : (rootFiber f p).toList.length ≤ 2 := by
    rw [Finset.length_toList]
    exact hf_load p
  rcases h : (rootFiber f p).toList with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, t⟩⟩⟩
  · exact List.isChain_singleton _
  · have hq₁ : T.Adj p.1 q₁.1 := hmem q₁ (h ▸ List.mem_cons_self)
    exact List.isChain_cons_cons.mpr ⟨hq₁, List.isChain_singleton _⟩
  · have hq₁ : T.Adj p.1 q₁.1 := hmem q₁ (h ▸ List.mem_cons_self)
    have hq₂ : T.Adj p.1 q₂.1 := hmem q₂ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [h] at hnd
    have hne : q₁ ≠ q₂ := by
      intro heq
      subst heq
      simp at hnd
    have hne' : q₁.1 ≠ q₂.1 := fun heq ↦ hne (Subtype.ext heq)
    dsimp only
    split_ifs with hadj
    · exact List.isChain_cons_cons.mpr ⟨hq₁, List.isChain_cons_cons.mpr ⟨hadj,
        List.isChain_singleton _⟩⟩
    · have hadj' : T.Adj q₂.1 q₁.1 := (hT.adj_iff_not_adj hne'.symm).mpr hadj
      exact List.isChain_cons_cons.mpr ⟨hq₂, List.isChain_cons_cons.mpr ⟨hadj',
        List.isChain_singleton _⟩⟩
  · rw [h] at hlen
    simp at hlen

/-- Given a capacity-two assignment `f : N⁻(v) → N⁺(v)` along `T.Adj` in an `(N + 1)`-vertex
tournament `T`, build a spanning claw rooted at `v` with branch lengths in `{1, 2, 3}`,
`d⁺(v)` branches in total, and as many branches of length `3` as load-`2` parents. -/
theorem exists_spanning_claw_of_capacityTwo_map {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {N : ℕ} (hcard : Fintype.card V = N + 1) (v : V)
    (f : rootInFinset T v → rootOutFinset T v)
    (hf_adj : ∀ q : rootInFinset T v, T.Adj (f q).1 q.1)
    (hf_load : ∀ p : rootOutFinset T v, (rootFiber f p).card ≤ 2) :
    ∃ (μ : Nat.Partition N) (g : (clawDigraph μ).Copy T),
      g none = v ∧
      (∀ a ∈ μ.parts, a ≤ 3) ∧
      μ.parts.count 3 = (@Finset.filter (rootOutFinset T v)
        (fun u ↦ (rootFiber f u).card = 2) (Classical.decPred _) Finset.univ).card ∧
      μ.parts.card = T.outDegree v := by
  classical
  let P₀ : Finset V := rootOutFinset T v
  have hw_out : ∀ p ∈ P₀, T.Adj v p := fun _ hp ↦ mem_rootOutFinset.mp hp
  have hw_notMem : v ∉ P₀ := notMem_rootOutFinset_self hT.isLoopless v
  let children : P₀ → List V := fiberChildren f
  have hchain : ∀ p : P₀, (p.1 :: children p).IsChain T.Adj :=
    isChain_fiberChildren hT f hf_adj hf_load
  have hnodup : ∀ p : P₀, (children p).Nodup := nodup_fiberChildren f hf_load
  have hdisj_root : ∀ p : P₀, v ∉ children p := by
    intro p hv_mem
    obtain ⟨q, _, hqv⟩ := (mem_fiberChildren_iff f p v).mp hv_mem
    exact notMem_rootInFinset_self hT.isLoopless v (by simpa [hqv] using q.2)
  have hdisj_P₀ : ∀ p : P₀, ∀ q ∈ P₀, q ∉ children p := by
    intro p q hqP hq_mem
    obtain ⟨r, _, hrq⟩ := (mem_fiberChildren_iff f p q).mp hq_mem
    exact Finset.disjoint_left.mp (disjoint_rootOutFinset_rootInFinset hT.isOriented v) hqP
      (by simpa [hrq] using r.2)
  have hdisj_pair : ∀ p₁ p₂ : P₀, p₁ ≠ p₂ → ∀ x, x ∈ children p₁ → x ∉ children p₂ := by
    intro p₁ p₂ hp12 x hx₁ hx₂
    obtain ⟨q₁, hq₁, rfl⟩ := (mem_fiberChildren_iff f p₁ x).mp hx₁
    obtain ⟨q₂, hq₂, hqeq⟩ := (mem_fiberChildren_iff f p₂ q₁.1).mp hx₂
    have hq12 : q₂ = q₁ := Subtype.ext hqeq
    have hp_eq : p₁ = p₂ := by
      rw [← (mem_rootFiber f p₁ q₁).mp hq₁, ← (mem_rootFiber f p₂ q₂).mp hq₂, hq12]
    exact hp12 hp_eq
  have hcover : ∀ u : V, u = v ∨ u ∈ P₀ ∨ ∃ p : P₀, u ∈ children p := by
    intro u
    by_cases huv : u = v
    · exact .inl huv
    · rcases mem_rootOutFinset_or_mem_rootInFinset hT huv with huOut | huIn
      · exact .inr (.inl huOut)
      · refine .inr (.inr ⟨f ⟨u, huIn⟩, (mem_fiberChildren_iff f (f ⟨u, huIn⟩) u).mpr ?_⟩)
        exact ⟨⟨u, huIn⟩, (mem_rootFiber f (f ⟨u, huIn⟩) ⟨u, huIn⟩).mpr rfl, rfl⟩
  obtain ⟨μ, g, hg_root, hparts, hcard_parts⟩ :=
    clawOfBranchTails hcard v P₀ hw_out children hw_notMem hchain hnodup hdisj_root hdisj_P₀
      hdisj_pair hcover
  refine ⟨μ, g, hg_root, ?_, ?_, ?_⟩
  · intro a ha
    rw [hparts, Multiset.mem_map] at ha
    obtain ⟨p, _, rfl⟩ := ha
    change 1 + (fiberChildren f p).length ≤ 3
    rw [length_fiberChildren_eq_card]
    have hle := hf_load p
    omega
  · rw [hparts, Multiset.count_map]
    have hfin : (Finset.univ : Finset P₀).filter
        (fun p : P₀ ↦ 3 = 1 + (children p).length) =
        @Finset.filter (rootOutFinset T v) (fun u ↦ (rootFiber f u).card = 2)
          (Classical.decPred _) Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change 3 = 1 + (fiberChildren f u).length ↔ (rootFiber f u).card = 2
      rw [length_fiberChildren_eq_card]
      omega
    change (Multiset.filter (fun p : P₀ ↦ 3 = 1 + (children p).length)
      (Finset.univ : Finset P₀).val).card = _
    rw [← Finset.filter_val]
    exact congrArg Finset.card hfin
  · rw [hcard_parts, card_rootOutFinset]

/-- **Lemma**: If `v` is a maximum-outdegree vertex in an `(N + 1)`-vertex
tournament `T`, then `T` contains a spanning claw rooted at `v` with all branch lengths in
`{1, 2, 3}`, `T.outDegree v` branches in total, and `rootDeficiency T v` branches of length `3`. -/
theorem exists_spanning_shallow_claw_at_maxOutDegree {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {N : ℕ} (hcard : Fintype.card V = N + 1) {v : V}
    (hv : ∀ u : V, T.outDegree u ≤ T.outDegree v) :
    ∃ (μ : Nat.Partition N) (g : (clawDigraph μ).Copy T),
      g none = v ∧
      (∀ a ∈ μ.parts, a ≤ 3) ∧
      μ.parts.count 3 = rootDeficiency T v ∧
      μ.parts.card = T.outDegree v := by
  have hHall : ∀ Y ⊆ rootInFinset T v, Y.card ≤ 2 * (rootParents T v Y).card :=
    forall_card_le_two_mul_rootParents_of_maxOutDegree hT hv
  obtain ⟨f, hf_adj, hf_load, hf_cnt2, _⟩ := exists_capacityTwo_map_at_root T v hHall
  obtain ⟨μ, g, hg_root, hle3, hcnt3, hcard_parts⟩ :=
    exists_spanning_claw_of_capacityTwo_map hT hcard v f hf_adj hf_load
  exact ⟨μ, g, hg_root, hle3, hcnt3.trans hf_cnt2, hcard_parts⟩

end Papers.arxiv_2608_06073
