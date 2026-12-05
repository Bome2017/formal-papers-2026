module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sena Das, Sagnik Sen, "On identifying
   codes on oriented graphs", arXiv:2608.26593 (v1), https://arxiv.org/abs/2608.26593v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_2608_26593.Hardness

import PaperLib.Combinatorics.GraphMinor.NiceTreeDecomp
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Partial $2$-Trees, Bounded-Degree Graphs, and Isolated-Vertex Invariance

This module formalizes the characterization of bounded treewidth (`SimpleGraph.HasTreewidthLe k`,
equivalently partial $k$-trees) via chordal supergraphs admitting a perfect elimination ordering of
bounded forward degree, proves that every finite graph of maximum degree at most $2$ (in particular
every $2$-regular graph) is a partial $2$-tree (`HasTreewidthLe 2`), and establishes invariance of
`HasTreewidthLe k` between `I.codeSubgraph` and `I.codeSpanningGraph`.

## Main declarations

- **Perfect-elimination forward-degree characterization**:
  `forwardNbrFinset`, `forwardNbrFinset_def`, `mem_forwardNbrFinset_iff`,
  `hasTreewidthLe_iff_exists_peo_forwardDeg_le`,
  `hasTreewidthLe_fin_iff_exists_perm_peo_forwardDeg_le`.
- **Graphs of maximum degree at most $2$ and isolated-vertex invariance**:
  `hasTreewidthLe_two_of_forall_ncard_neighborSet_le_two`,
  `hasTreewidthLe_two_of_forall_degree_le_two`,
  `IsCodeRegularOfDegree.hasTreewidthLe_two_codeSubgraph`,
  `hasTreewidthLe_codeSubgraph_iff_codeSpanningGraph`.

## Source correspondence

- `IsIDCode_v5__1_.tex`: Section 1 (lines 217--219), partial
  $2$-tree consequence of $\mathcal{F}_2$- and $\mathcal{B}_2$-\textsc{Id-Code}
  $\mathrm{NP}$-hardness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Finset Function

/-! ### Section 1: Perfect Elimination Orderings and Forward-Degree Characterization -/

section PEOForwardDegree

/-- The finset of later-ordered neighbors `{j : Fin m | i < j ∧ G.Adj (σ i) (σ j)}` of vertex
`σ i` with respect to an ordering `σ : Fin m ≃ V`. -/
noncomputable def forwardNbrFinset {V : Type*} (G : SimpleGraph V) {m : ℕ} (σ : Fin m ≃ V)
    (i : Fin m) : Finset (Fin m) :=
  let _ := Classical.decRel G.Adj
  Finset.univ.filter fun j ↦ i < j ∧ G.Adj (σ i) (σ j)

/-- Definitional unfolding of `forwardNbrFinset`. -/
lemma forwardNbrFinset_def {V : Type*} (G : SimpleGraph V) {m : ℕ} (σ : Fin m ≃ V) (i : Fin m) :
    forwardNbrFinset G σ i =
      (let _ := Classical.decRel G.Adj
       Finset.univ.filter fun j ↦ i < j ∧ G.Adj (σ i) (σ j)) := rfl

/-- Membership characterization for `forwardNbrFinset`. -/
theorem mem_forwardNbrFinset_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} {σ : Fin m ≃ V}
    {i j : Fin m} : j ∈ forwardNbrFinset G σ i ↔ i < j ∧ G.Adj (σ i) (σ j) := by
  classical simp [forwardNbrFinset_def]

/-- A finite simple graph `G` has treewidth at most `k` (`G.HasTreewidthLe k`) if and only if
there exist a supergraph `G' ≥ G` and a perfect elimination ordering `σ` of `G'` in which every
vertex has at most `k` later-ordered neighbors. -/
theorem hasTreewidthLe_iff_exists_peo_forwardDeg_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} :
    G.HasTreewidthLe k ↔
      ∃ (G' : SimpleGraph V) (σ : Fin (Fintype.card V) ≃ V),
        G ≤ G' ∧ G'.IsPerfectElimination σ ∧
          ∀ i : Fin (Fintype.card V), (forwardNbrFinset G' σ i).card ≤ k := by
  classical
  rw [SimpleGraph.hasTreewidthLe_iff_exists_isChordal_supergraph]
  constructor
  · rintro ⟨G', hle, hch, hcl⟩
    obtain ⟨σ, hpeo⟩ := SimpleGraph.isChordal_iff_exists_isPerfectElimination.mp hch
    refine ⟨G', σ, hle, hpeo, fun i ↦ ?_⟩
    let S : Finset V := insert (σ i) ((forwardNbrFinset G' σ i).image σ)
    have hS_cl : G'.IsClique (S : Set V) := by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      refine ⟨?_, fun w hw hne ↦ ?_⟩
      · intro w₁ hw₁ w₂ hw₂ hne
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe,
          mem_forwardNbrFinset_iff] at hw₁ hw₂
        rcases hw₁ with ⟨j₁, ⟨hj₁_lt, hadj₁⟩, rfl⟩
        rcases hw₂ with ⟨j₂, ⟨hj₂_lt, hadj₂⟩, rfl⟩
        exact hpeo hj₁_lt hj₂_lt (fun h ↦ hne (congrArg σ h)) hadj₁ hadj₂
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe,
          mem_forwardNbrFinset_iff] at hw
        rcases hw with ⟨j, ⟨_, hadj⟩, rfl⟩
        exact hadj
    have hnot : σ i ∉ (forwardNbrFinset G' σ i).image σ := by
      simp only [Finset.mem_image, mem_forwardNbrFinset_iff, not_exists, not_and]
      intro j hj
      exact fun heq ↦ hj.1.ne (σ.injective heq).symm
    have hcard : S.card = (forwardNbrFinset G' σ i).card + 1 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ σ.injective]
    have hle_cl : S.card ≤ G'.cliqueNum := hS_cl.card_le_cliqueNum
    omega
  · rintro ⟨G', σ, hle, hpeo, hdeg⟩
    refine ⟨G', hle, SimpleGraph.isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, hpeo⟩, ?_⟩
    obtain ⟨S, hS⟩ := G'.exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    by_cases hSne : S.Nonempty
    · let T : Finset (Fin (Fintype.card V)) := S.image σ.symm
      have hTne : T.Nonempty := hSne.image σ.symm
      let i₀ : Fin (Fintype.card V) := T.min' hTne
      have hi₀_mem : σ i₀ ∈ S := by
        rcases Finset.mem_image.mp (T.min'_mem hTne) with ⟨v, hvS, hvi⟩
        have hvv : σ i₀ = v := by
          dsimp only [i₀]
          rw [← hvi, Equiv.apply_symm_apply]
        rwa [hvv]
      have hsub : (S.erase (σ i₀)).image σ.symm ⊆ forwardNbrFinset G' σ i₀ := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨v, hv, rfl⟩
        rw [Finset.mem_erase] at hv
        rw [mem_forwardNbrFinset_iff]
        have hle_i₀ : i₀ ≤ σ.symm v :=
          T.min'_le (σ.symm v) (Finset.mem_image_of_mem σ.symm hv.2)
        have hne_i₀ : i₀ ≠ σ.symm v := fun heq ↦ hv.1 (by
          have h1 : σ i₀ = σ (σ.symm v) := congrArg σ heq
          dsimp only [i₀] at h1 ⊢
          rw [Equiv.apply_symm_apply] at h1
          exact h1.symm)
        refine ⟨lt_of_le_of_ne hle_i₀ hne_i₀, ?_⟩
        simpa [Equiv.apply_symm_apply] using hS.isClique hi₀_mem hv.2 (Ne.symm hv.1)
      have hcard_erase : (S.erase (σ i₀)).card ≤ k := by
        calc (S.erase (σ i₀)).card
          _ = ((S.erase (σ i₀)).image σ.symm).card :=
            (Finset.card_image_of_injective _ σ.symm.injective).symm
          _ ≤ (forwardNbrFinset G' σ i₀).card := Finset.card_le_card hsub
          _ ≤ k := hdeg i₀
      have hcard_S : S.card = (S.erase (σ i₀)).card + 1 :=
        (Finset.card_erase_add_one hi₀_mem).symm
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
      exact Nat.zero_le _

/-- Specialization of `hasTreewidthLe_iff_exists_peo_forwardDeg_le` to `SimpleGraph (Fin m)`
with permutations `σ : Equiv.Perm (Fin m)`. -/
theorem hasTreewidthLe_fin_iff_exists_perm_peo_forwardDeg_le {m k : ℕ}
    {G : SimpleGraph (Fin m)} :
    G.HasTreewidthLe k ↔
      ∃ (G' : SimpleGraph (Fin m)) (σ : Equiv.Perm (Fin m)),
        G ≤ G' ∧ G'.IsPerfectElimination (σ : Fin m ≃ Fin m) ∧
          ∀ i : Fin m, (forwardNbrFinset G' (σ : Fin m ≃ Fin m) i).card ≤ k := by
  rw [hasTreewidthLe_iff_exists_peo_forwardDeg_le]
  let fc : Fin (Fintype.card (Fin m)) ≃ Fin m := finCongr (Fintype.card_fin m)
  have hfc_mono : StrictMono fc := fun _ _ h ↦ h
  have hfc_symm_mono : StrictMono fc.symm := fun _ _ h ↦ h
  constructor
  · rintro ⟨G', σ, hle, hpeo, hdeg⟩
    refine ⟨G', fc.symm.trans σ, hle, fun i j k hij hik hjk hadj₁ hadj₂ ↦ ?_, fun i ↦ ?_⟩
    · exact hpeo (hfc_symm_mono hij) (hfc_symm_mono hik)
        (fun h ↦ hjk (fc.symm.injective h)) hadj₁ hadj₂
    · have hsub : (forwardNbrFinset G' (fc.symm.trans σ) i).image fc.symm ⊆
          forwardNbrFinset G' σ (fc.symm i) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
        rw [mem_forwardNbrFinset_iff] at hj' ⊢
        exact ⟨hfc_symm_mono hj'.1, hj'.2⟩
      calc (forwardNbrFinset G' (fc.symm.trans σ) i).card
        _ = ((forwardNbrFinset G' (fc.symm.trans σ) i).image fc.symm).card :=
          (Finset.card_image_of_injective _ fc.symm.injective).symm
        _ ≤ (forwardNbrFinset G' σ (fc.symm i)).card := Finset.card_le_card hsub
        _ ≤ k := hdeg (fc.symm i)
  · rintro ⟨G', σ, hle, hpeo, hdeg⟩
    refine ⟨G', fc.trans σ, hle, fun i j k hij hik hjk hadj₁ hadj₂ ↦ ?_, fun i ↦ ?_⟩
    · exact hpeo (hfc_mono hij) (hfc_mono hik) (fun h ↦ hjk (fc.injective h)) hadj₁ hadj₂
    · have hsub : (forwardNbrFinset G' (fc.trans σ) i).image fc ⊆
          forwardNbrFinset G' σ (fc i) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
        rw [mem_forwardNbrFinset_iff] at hj' ⊢
        exact ⟨hfc_mono hj'.1, hj'.2⟩
      calc (forwardNbrFinset G' (fc.trans σ) i).card
        _ = ((forwardNbrFinset G' (fc.trans σ) i).image fc).card :=
          (Finset.card_image_of_injective _ fc.injective).symm
        _ ≤ (forwardNbrFinset G' σ (fc i)).card := Finset.card_le_card hsub
        _ ≤ k := hdeg (fc i)

end PEOForwardDegree

/-! ### Section 2: Maximum Degree at Most $2$ Implies Treewidth at Most $2$ -/

section BoundedDegreeTreewidth

private lemma peo_lift_from_compl {V : Type*} {m : ℕ} (v₀ : V)
    (G : SimpleGraph V) (G'' : SimpleGraph {x : V // x ≠ v₀})
    (τ : Fin m ≃ {x : V // x ≠ v₀}) (hτ : G''.IsPerfectElimination τ)
    (hdeg'' : ∀ i : Fin m, (forwardNbrFinset G'' τ i).card ≤ 2)
    (S₀ : Finset {x : V // x ≠ v₀}) (hS₀_card : S₀.card ≤ 2)
    (hG_inc : ∀ x : {x : V // x ≠ v₀}, G.Adj v₀ x.1 → x ∈ S₀)
    (hG_rem : ∀ x y : {x : V // x ≠ v₀}, G.Adj x.1 y.1 → G''.Adj x y)
    (hS₀_cl : ∀ x ∈ S₀, ∀ y ∈ S₀, x ≠ y → G''.Adj x y) :
    ∃ (G' : SimpleGraph V) (σ : Fin (m + 1) ≃ V),
      G ≤ G' ∧ G'.IsPerfectElimination σ ∧
        ∀ i : Fin (m + 1), (forwardNbrFinset G' σ i).card ≤ 2 := by
  classical
  let V' := {x : V // x ≠ v₀}
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦
        if ha : a = v₀ then if hb : b = v₀ then False else ⟨b, hb⟩ ∈ S₀
        else if hb : b = v₀ then ⟨a, ha⟩ ∈ S₀
        else G''.Adj ⟨a, ha⟩ ⟨b, hb⟩
      symm := ⟨fun a b h ↦ by
        by_cases ha : a = v₀ <;> by_cases hb : b = v₀
        · simp [ha, hb] at h
        · simpa [ha, hb] using h
        · simpa [ha, hb] using h
        · simp only [ha, hb, ↓reduceDIte] at h ⊢; exact h.symm⟩
      loopless := ⟨fun a h ↦ by by_cases ha : a = v₀ <;> simp [ha] at h⟩ }
  let eOpt : Option V' ≃ V :=
    { toFun := fun o ↦ o.elim v₀ Subtype.val
      invFun := fun w ↦ if hw : w = v₀ then none else some ⟨w, hw⟩
      left_inv := fun
        | none => by simp
        | some u => by simp [u.2]
      right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
  let σ : Fin (m + 1) ≃ V := (finSuccEquiv m).trans ((Equiv.optionCongr τ).trans eOpt)
  have hσ0 : σ 0 = v₀ := by simp [σ, eOpt]
  have hσs : ∀ i : Fin m, σ i.succ = (τ i).1 := fun i ↦ by simp [σ, eOpt]
  have hadj_v₀ : ∀ (i : Fin m), G'.Adj v₀ (τ i).1 ↔ τ i ∈ S₀ := fun i ↦ by
    simp [G', (τ i).2]
  have hadj_sub : ∀ (i j : Fin m), G'.Adj (τ i).1 (τ j).1 ↔ G''.Adj (τ i) (τ j) := fun i j ↦ by
    simp [G', (τ i).2, (τ j).2]
  refine ⟨G', σ, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = v₀ <;> by_cases hb : b = v₀
    · subst ha hb; exact (G.loopless.irrefl _ hab).elim
    · subst ha; simpa [G', hb] using hG_inc ⟨b, hb⟩ hab
    · subst hb; simpa [G', ha] using hG_inc ⟨a, ha⟩ hab.symm
    · simpa [G', ha, hb] using hG_rem ⟨a, ha⟩ ⟨b, hb⟩ hab
  · intro i j k hij hik hjk hadj₁ hadj₂
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j' =>
        cases k using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hik).elim
        | succ k' =>
          rw [hσ0, hσs] at hadj₁ hadj₂
          rw [hσs, hσs, hadj_sub]
          exact hS₀_cl (τ j') ((hadj_v₀ j').mp hadj₁) (τ k') ((hadj_v₀ k').mp hadj₂)
            (fun h ↦ hjk (congrArg Fin.succ (τ.injective h)))
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j' =>
        cases k using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hik).elim
        | succ k' =>
          rw [hσs, hσs, hadj_sub] at hadj₁ hadj₂
          rw [hσs, hσs, hadj_sub]
          exact hτ (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hik)
            (fun h ↦ hjk (congrArg Fin.succ h)) hadj₁ hadj₂
  · intro i
    cases i using Fin.cases with
    | zero =>
      let emb : V' ↪ Fin (m + 1) :=
        ⟨fun x ↦ (τ.symm x).succ, fun a b h ↦ τ.symm.injective (Fin.succ_inj.mp h)⟩
      have hsub : forwardNbrFinset G' σ 0 ⊆ S₀.map emb := by
        intro j hj
        rw [mem_forwardNbrFinset_iff] at hj
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hj.1).elim
        | succ j' =>
          rw [hσ0, hσs, hadj_v₀] at hj
          refine Finset.mem_map.mpr ⟨τ j', hj.2, ?_⟩
          change (τ.symm (τ j')).succ = j'.succ
          rw [Equiv.symm_apply_apply]
      calc (forwardNbrFinset G' σ 0).card
        _ ≤ (S₀.map emb).card := Finset.card_le_card hsub
        _ = S₀.card := Finset.card_map emb
        _ ≤ 2 := hS₀_card
    | succ i' =>
      let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
      have hsub : forwardNbrFinset G' σ i'.succ ⊆ (forwardNbrFinset G'' τ i').map emb := by
        intro j hj
        rw [mem_forwardNbrFinset_iff] at hj
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hj.1).elim
        | succ j' =>
          rw [hσs, hσs, hadj_sub] at hj
          exact Finset.mem_map.mpr ⟨j', mem_forwardNbrFinset_iff.mpr
            ⟨Fin.succ_lt_succ_iff.mp hj.1, hj.2⟩, rfl⟩
      calc (forwardNbrFinset G' σ i'.succ).card
        _ ≤ ((forwardNbrFinset G'' τ i').map emb).card := Finset.card_le_card hsub
        _ = (forwardNbrFinset G'' τ i').card := Finset.card_map emb
        _ ≤ 2 := hdeg'' i'

private lemma ncard_neighborSet_add_edge_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 2) {v₀ u w : V} (hvu : G.Adj v₀ u)
    (hu : u ≠ v₀) (hw : w ≠ v₀) (huw : u ≠ w) :
    let H : SimpleGraph {x : V // x ≠ v₀} :=
      { Adj := fun x y ↦ G.Adj x.1 y.1 ∨ (x = ⟨u, hu⟩ ∧ y = ⟨w, hw⟩) ∨ (x = ⟨w, hw⟩ ∧ y = ⟨u, hu⟩)
        symm := ⟨fun _ _ h ↦ h.elim (fun ha ↦ Or.inl ha.symm) fun h ↦
          Or.inr (h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩
        loopless := ⟨fun x hx ↦ hx.elim (fun ha ↦ G.loopless.irrefl x.1 ha) fun h ↦
          h.elim (fun h1 ↦ huw (congrArg Subtype.val (h1.1.symm.trans h1.2)))
            fun h2 ↦ huw.symm (congrArg Subtype.val (h2.1.symm.trans h2.2))⟩ }
    (H.neighborSet ⟨u, hu⟩).ncard ≤ 2 := by
  classical
  intro H
  let N_ind : Set {x : V // x ≠ v₀} := (G.induce {v₀}ᶜ).neighborSet ⟨u, hu⟩
  have hv₀_notMem : v₀ ∉ Subtype.val '' N_ind := by
    rintro ⟨⟨z, hz⟩, _, hzv⟩; exact hz hzv
  have himg_sub : insert v₀ (Subtype.val '' N_ind) ⊆ G.neighborSet u := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨⟨z', _⟩, hz', rfl⟩
    · exact hvu.symm
    · exact hz'
  have hle_two : (insert v₀ (Subtype.val '' N_ind)).ncard ≤ 2 :=
    (Set.ncard_le_ncard himg_sub (Set.toFinite _)).trans (hdeg u)
  rw [Set.ncard_insert_of_notMem hv₀_notMem (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective] at hle_two
  have hH_sub : H.neighborSet ⟨u, hu⟩ ⊆ insert ⟨w, hw⟩ N_ind := by
    rintro y hy
    rcases hy with hadj | ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact Set.mem_insert_of_mem _ hadj
    · exact Set.mem_insert _ _
    · exact absurd (congrArg Subtype.val h1) huw
  exact (Set.ncard_le_ncard hH_sub (Set.toFinite _)).trans
    ((Set.ncard_insert_le _ _).trans (by omega))

private lemma exists_peo_forwardDeg_le_two_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ G : SimpleGraph V, (∀ v : V, (G.neighborSet v).ncard ≤ 2) →
        ∃ (G' : SimpleGraph V) (σ : Fin n ≃ V),
          G ≤ G' ∧ G'.IsPerfectElimination σ ∧ ∀ i : Fin n, (forwardNbrFinset G' σ i).card ≤ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ hn G hdeg
    classical
    by_cases hn3 : n ≤ 3
    · let σ : Fin n ≃ V := (finCongr hn.symm).trans (Fintype.equivFin V).symm
      refine ⟨⊤, σ, le_top, fun i j k _ _ hjk _ _ ↦ ?_, fun i ↦ ?_⟩
      · exact (SimpleGraph.top_adj _ _).mpr (σ.injective.ne hjk)
      · have hsub : forwardNbrFinset (⊤ : SimpleGraph V) σ i ⊆ Finset.univ.erase i := fun j hj ↦
          Finset.mem_erase.mpr ⟨(mem_forwardNbrFinset_iff.mp hj).1.ne', Finset.mem_univ j⟩
        have hcard : (Finset.univ.erase i).card ≤ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        exact (Finset.card_le_card hsub).trans hcard
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm_lt : m < m + 1 := Nat.lt_succ_self m
      by_cases hlow : ∃ v₀ : V, (G.neighborSet v₀).ncard ≤ 1
      · obtain ⟨v₀, hv₀⟩ := hlow
        let V' := {x : V // x ≠ v₀}
        have hcard' : Fintype.card V' = m := by
          have h1 : Fintype.card V' = Fintype.card V - 1 := by
            simp [V']
          omega
        let H : SimpleGraph V' := G.induce {v₀}ᶜ
        have hdegH : ∀ x : V', (H.neighborSet x).ncard ≤ 2 := fun x ↦ by
          have himg : Subtype.val '' H.neighborSet x ⊆ G.neighborSet x.1 := by
            rintro _ ⟨y, hy, rfl⟩; exact hy
          calc (H.neighborSet x).ncard
            _ = (Subtype.val '' H.neighborSet x).ncard :=
              (Set.ncard_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (G.neighborSet x.1).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
            _ ≤ 2 := hdeg x.1
        obtain ⟨G'', τ, hHG'', hτ, hdeg''⟩ := ih m hm_lt hcard' H hdegH
        let S₀ : Finset V' := Finset.univ.filter fun x : V' ↦ G.Adj v₀ x.1
        have hS₀_card : S₀.card ≤ 1 := by
          have himg : (S₀.image Subtype.val : Set V) ⊆ G.neighborSet v₀ := by
            intro z hz
            rcases Finset.mem_coe.mp hz |> Finset.mem_image.mp with ⟨x, hx, rfl⟩
            exact (Finset.mem_filter.mp hx).2
          have hnc : (S₀.image Subtype.val : Set V).ncard ≤ 1 :=
            (Set.ncard_le_ncard himg (Set.toFinite _)).trans hv₀
          rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective] at hnc
          exact hnc
        exact peo_lift_from_compl v₀ G G'' τ hτ hdeg'' S₀ (hS₀_card.trans (by decide))
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
          (fun _ _ hadj ↦ hHG'' hadj)
          fun x hx y hy hxy ↦ absurd (Finset.card_le_one.mp hS₀_card x hx y hy) hxy
      · push Not at hlow
        have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        let v₀ : V := Classical.arbitrary V
        have hv₀_eq : (G.neighborSet v₀).ncard = 2 :=
          le_antisymm (hdeg v₀) (hlow v₀)
        have hT₀_card : (G.neighborSet v₀).toFinset.card = 2 := by
          rw [← Set.ncard_eq_toFinset_card' (G.neighborSet v₀), hv₀_eq]
        obtain ⟨u, w, huw, hT₀⟩ := Finset.card_eq_two.mp hT₀_card
        have hadj_vu : G.Adj v₀ u := by
          have hmem : u ∈ (G.neighborSet v₀).toFinset := by rw [hT₀]; simp
          exact (Set.mem_toFinset.mp hmem)
        have hadj_vw : G.Adj v₀ w := by
          have hmem : w ∈ (G.neighborSet v₀).toFinset := by rw [hT₀]; simp
          exact (Set.mem_toFinset.mp hmem)
        have hu : u ≠ v₀ := hadj_vu.ne'
        have hw : w ≠ v₀ := hadj_vw.ne'
        let V' := {x : V // x ≠ v₀}
        let u' : V' := ⟨u, hu⟩
        let w' : V' := ⟨w, hw⟩
        have hcard' : Fintype.card V' = m := by
          have h1 : Fintype.card V' = Fintype.card V - 1 := by
            simp [V']
          omega
        let H : SimpleGraph V' :=
          { Adj := fun x y ↦ G.Adj x.1 y.1 ∨ (x = u' ∧ y = w') ∨ (x = w' ∧ y = u')
            symm := ⟨fun _ _ h ↦ h.elim (fun ha ↦ Or.inl ha.symm) fun h ↦
              Or.inr (h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩
            loopless := ⟨fun x hx ↦ hx.elim (fun ha ↦ G.loopless.irrefl x.1 ha) fun h ↦
              h.elim (fun h1 ↦ huw (congrArg Subtype.val (h1.1.symm.trans h1.2)))
                fun h2 ↦ huw.symm (congrArg Subtype.val (h2.1.symm.trans h2.2))⟩ }
        have hdegH : ∀ x : V', (H.neighborSet x).ncard ≤ 2 := fun x ↦ by
          by_cases hxu : x = u'
          · subst hxu; exact ncard_neighborSet_add_edge_le hdeg hadj_vu hu hw huw
          · by_cases hxw : x = w'
            · subst hxw
              simpa [H, or_comm, or_left_comm, or_assoc] using
                ncard_neighborSet_add_edge_le hdeg hadj_vw hw hu huw.symm
            · have heq : H.neighborSet x = (G.induce {v₀}ᶜ).neighborSet x := by
                ext y; simp [H, hxu, hxw]; rfl
              rw [heq]
              have himg : Subtype.val '' (G.induce {v₀}ᶜ).neighborSet x ⊆ G.neighborSet x.1 := by
                rintro _ ⟨y, hy, rfl⟩; exact hy
              calc ((G.induce {v₀}ᶜ).neighborSet x).ncard
                _ = (Subtype.val '' (G.induce {v₀}ᶜ).neighborSet x).ncard :=
                  (Set.ncard_image_of_injective _ Subtype.val_injective).symm
                _ ≤ (G.neighborSet x.1).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
                _ ≤ 2 := hdeg x.1
        obtain ⟨G'', τ, hHG'', hτ, hdeg''⟩ := ih m hm_lt hcard' H hdegH
        refine peo_lift_from_compl v₀ G G'' τ hτ hdeg'' {u', w'} Finset.card_le_two
          (fun x hx ↦ ?_) (fun x y hadj ↦ hHG'' (Or.inl hadj)) fun x hx y hy hxy ↦ ?_
        · have hxmem : x.1 ∈ (G.neighborSet v₀).toFinset := Set.mem_toFinset.mpr hx
          rw [hT₀, Finset.mem_insert, Finset.mem_singleton] at hxmem
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hxmem with heq | heq
          · exact Or.inl (Subtype.ext heq)
          · exact Or.inr (Subtype.ext heq)
        · rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hHG'' (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact hHG'' (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact (hxy rfl).elim

/-- Every finite simple graph `G` in which every vertex has neighborhood size at most $2$ has
treewidth at most $2$ (`G.HasTreewidthLe 2`, i.e., is a partial $2$-tree). -/
theorem hasTreewidthLe_two_of_forall_ncard_neighborSet_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 2) : G.HasTreewidthLe 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨G', σ, hle, hpeo, hfwd⟩ :=
    exists_peo_forwardDeg_le_two_aux (Fintype.card V) rfl G hdeg
  exact hasTreewidthLe_iff_exists_peo_forwardDeg_le.mpr ⟨G', σ, hle, hpeo, hfwd⟩

/-- Every finite simple graph `G` of maximum degree at most $2$ (`∀ v, G.degree v ≤ 2`) has
treewidth at most $2$ (`G.HasTreewidthLe 2`, i.e., is a partial $2$-tree). -/
theorem hasTreewidthLe_two_of_forall_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2) :
    G.HasTreewidthLe 2 :=
  hasTreewidthLe_two_of_forall_ncard_neighborSet_le_two fun v ↦ by
    rw [SimpleGraph.ncard_neighborSet]; exact hdeg v

/-- If `I : IdCodeInstance` has $2$-regular code-induced subgraph $G[C]$, then `I.codeSubgraph`
has treewidth at most $2$ (`I.codeSubgraph.HasTreewidthLe 2`). -/
theorem IsCodeRegularOfDegree.hasTreewidthLe_two_codeSubgraph {I : IdCodeInstance}
    (hreg : I.IsCodeRegularOfDegree 2) : I.codeSubgraph.HasTreewidthLe 2 := by
  classical
  have hreg' := IdCodeInstance.isCodeRegularOfDegree_iff.mp hreg
  convert hasTreewidthLe_two_of_forall_degree_le_two fun v ↦ le_of_eq (hreg' v)

/-- Adding isolated non-codeword vertices does not change treewidth:
`I.codeSubgraph.HasTreewidthLe k` if and only if `I.codeSpanningGraph.HasTreewidthLe k`. -/
theorem hasTreewidthLe_codeSubgraph_iff_codeSpanningGraph (I : IdCodeInstance) (k : ℕ) :
    I.codeSubgraph.HasTreewidthLe k ↔ I.codeSpanningGraph.HasTreewidthLe k := by
  classical
  let isoSub : I.codeSubgraph ≃g I.codeSpanningGraph.induce I.codeSet :=
    { toEquiv := Equiv.refl I.code
      map_rel_iff' := @fun u v ↦ by
        change
          (u.1 ∈ I.code ∧ v.1 ∈ I.code ∧ I.graph.Adj u.1 v.1) ↔
            I.graph.Adj u.1 v.1
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨u.2, v.2, h⟩⟩ }
  constructor
  · intro htw
    rw [SimpleGraph.hasTreewidthLe_iff_exists_isChordal_supergraph] at htw ⊢
    rcases htw with ⟨G', hle', hch', hcl'⟩
    let H' : SimpleGraph (Fin I.numVerts) :=
      { Adj := fun u v ↦ ∃ hu : u ∈ I.code, ∃ hv : v ∈ I.code, G'.Adj ⟨u, hu⟩ ⟨v, hv⟩
        symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨hu, _, hadj⟩ ↦ G'.loopless.irrefl ⟨_, hu⟩ hadj⟩ }
    have hleH : I.codeSpanningGraph ≤ H' := fun u v ⟨hu, hv, hadj⟩ ↦ ⟨hu, hv, hle' hadj⟩
    let isoSum : H' ≃g G' ⊕g (⊥ : SimpleGraph {u : Fin I.numVerts // u ∉ I.code}) :=
      { toEquiv :=
          { toFun := fun u ↦ if hu : u ∈ I.code then Sum.inl ⟨u, hu⟩ else Sum.inr ⟨u, hu⟩
            invFun := Sum.elim Subtype.val Subtype.val
            left_inv := fun u ↦ by by_cases hu : u ∈ I.code <;> simp [hu]
            right_inv := by
              rintro (⟨u, hu⟩ | ⟨u, hu⟩) <;> simp [hu] }
        map_rel_iff' := @fun x y ↦ by
          by_cases hx : x ∈ I.code <;> by_cases hy : y ∈ I.code
          · simp [H', hx, hy]
          · simp [H', hx, hy]
          · simp [H', hx, hy]
          · simp [H', hx, hy] }
    have hchH : H'.IsChordal := isoSum.isChordal_iff.mpr (hch'.sum SimpleGraph.isChordal_bot)
    refine ⟨H', hleH, hchH, ?_⟩
    obtain ⟨S, hS⟩ := H'.exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    by_cases hS1 : S.card ≤ 1
    · omega
    · have hge2 : 2 ≤ S.card := by omega
      have hS_sub : ∀ u ∈ S, u ∈ I.code := fun u hu ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hge2
        by_cases hua : u = a
        · subst hua; exact (hS.isClique ha hb hab).1
        · exact (hS.isClique hu ha hua).1
      let emb : {x : Fin I.numVerts // x ∈ S} → I.code := fun u ↦ ⟨u.1, hS_sub u.1 u.2⟩
      have hemb_inj : Function.Injective emb := fun a b h ↦ by
        have hval : (emb a).1 = (emb b).1 := congrArg Subtype.val h
        exact Subtype.ext hval
      let T : Finset I.code := S.attach.map ⟨emb, hemb_inj⟩
      have hT_cl : G'.IsClique (T : Set I.code) := by
        intro a ha b hb hab
        rcases Finset.mem_coe.mp ha |> Finset.mem_map.mp with ⟨⟨x, hx⟩, _, rfl⟩
        rcases Finset.mem_coe.mp hb |> Finset.mem_map.mp with ⟨⟨y, hy⟩, _, rfl⟩
        have hne : x ≠ y := fun h ↦ hab (Subtype.ext h)
        exact (hS.isClique hx hy hne).2.2
      have hT_card : T.card = S.card := by simp [T]
      exact hT_card ▸ hT_cl.card_le_cliqueNum.trans hcl'
  · intro htw
    exact isoSub.hasTreewidthLe_iff.mpr (htw.induce I.codeSet)

end BoundedDegreeTreewidth

end Papers.arxiv_2608_26593
