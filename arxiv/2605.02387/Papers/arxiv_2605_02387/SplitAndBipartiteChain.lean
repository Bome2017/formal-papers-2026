module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Papers.arxiv_2605_02387.BfsSearch

/-!
# Section 2: Star, Split, and Bipartite Chain Graphs via `maxBFS` and `minBFS`

This module formalizes Section 2 (`\label{aperitif}`, `main.tex:172-384`) of
Bui-Xuan–Habib–de Montgolfier–Torfs:

- **Star and split graph characterizations** (Damaschke 1990) and **Proposition (L178)**
  (`isStarGraph_iff_maxBFS_mirror_avoids`, `isSplit_iff_maxBFS_mirror_avoids`): the reverse
  (mirror) of any `maxBFS` ordering avoids the left (resp. right) pattern of Figure 2 iff `G`
  is a star (resp. split graph).
- **Bipartite chain graphs** (`IsBipartiteChain`), their nested-neighborhood bipartition
  characterization (`isBipartiteChain_iff_exists_isNestedBipartition`), **Proposition 3**
  (`\label{autrespatterns}`, `isBipartiteChain_iff_exists_avoidsBipChainPatterns`),
  **Claim 1** (`\label{consecutifs}`, `exists_bipartition_consecutive_of_minBFS_compl`),
  **Claim 2** (`\label{simpli}`, `isPerfectElimination_compl_of_minBFS_compl`), and
  **Theorem 1** (`\label{bipchainprop}`, `isBipartiteChain_iff_minBFS_compl_avoids`).
- Non-vacuity witnesses, including the 6-vertex bipartite chain graph of Figure 4
  (`\label{2-chainG}`).
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section StarAndSplit

variable {V : Type*}

/-- A simple graph `G` is a star graph (`main.tex:176`) if it is a split graph in which at most
one vertex has at least two neighbors. -/
def IsStarGraph (G : SimpleGraph V) : Prop :=
  G.IsSplit ∧
    ∀ u v : V,
      (∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj u w₁ ∧ G.Adj u w₂) →
      (∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂) →
      u = v

/-- Every star graph is a split graph. -/
theorem IsStarGraph.isSplit {G : SimpleGraph V} (h : IsStarGraph G) : G.IsSplit := h.1

/-- On a nonempty vertex set, `G` is a star graph iff there exists a center vertex incident to
every edge of `G`. -/
theorem isStarGraph_iff_exists_center [Nonempty V] (G : SimpleGraph V) :
    IsStarGraph G ↔ ∃ c : V, ∀ u v : V, G.Adj u v → u = c ∨ v = c := by
  constructor
  · rintro ⟨⟨K, I, hKI⟩, huniq⟩
    by_cases hK : K.Nonempty
    · obtain ⟨a, ha⟩ := hK
      by_cases hK2 : ∃ b ∈ K, b ≠ a
      · obtain ⟨b, hb, hba⟩ := hK2
        by_cases hK3 : ∃ c ∈ K, c ≠ a ∧ c ≠ b
        · obtain ⟨c, hc, hca, hcb⟩ := hK3
          have ha2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ G.Adj a w₁ ∧ G.Adj a w₂ :=
            ⟨b, c, hcb.symm, hKI.isClique ha hb hba.symm, hKI.isClique ha hc hca.symm⟩
          have hb2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ G.Adj b w₁ ∧ G.Adj b w₂ :=
            ⟨a, c, hca.symm, hKI.isClique hb ha hba, hKI.isClique hb hc hcb.symm⟩
          exact (hba (huniq b a hb2 ha2)).elim
        · push Not at hK3
          have hKsub : ∀ x ∈ K, x = a ∨ x = b := fun x hx ↦ by
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr (hK3 x hx hxa)
          by_cases haI : ∃ x ∈ I, G.Adj a x
          · refine ⟨a, fun u v huv ↦ ?_⟩
            by_contra hneither
            push Not at hneither
            have hne_a_u : u ≠ a := hneither.1
            have hne_a_v : v ≠ a := hneither.2
            rcases hKI.mem_or_mem u with huK | huI <;> rcases hKI.mem_or_mem v with hvK | hvI
            · have hu_b := (hKsub u huK).resolve_left hne_a_u
              have hv_b := (hKsub v hvK).resolve_left hne_a_v
              exact huv.ne (hu_b.trans hv_b.symm)
            · have hu_b : u = b := (hKsub u huK).resolve_left hne_a_u
              obtain ⟨x, hxI, hax⟩ := haI
              have hxb : x ≠ b := fun h ↦ Set.disjoint_left.mp hKI.disjoint hb (h ▸ hxI)
              have ha2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ G.Adj a w₁ ∧ G.Adj a w₂ :=
                ⟨b, x, hxb.symm, hKI.isClique ha hb hba.symm, hax⟩
              have hb2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ G.Adj b w₁ ∧ G.Adj b w₂ :=
                ⟨a, v, hne_a_v.symm, hKI.isClique hb ha hba, hu_b ▸ huv⟩
              exact hba (huniq b a hb2 ha2)
            · have hv_b : v = b := (hKsub v hvK).resolve_left hne_a_v
              obtain ⟨x, hxI, hax⟩ := haI
              have hxb : x ≠ b := fun h ↦ Set.disjoint_left.mp hKI.disjoint hb (h ▸ hxI)
              have ha2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ G.Adj a w₁ ∧ G.Adj a w₂ :=
                ⟨b, x, hxb.symm, hKI.isClique ha hb hba.symm, hax⟩
              have hb2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ G.Adj b w₁ ∧ G.Adj b w₂ :=
                ⟨a, u, hne_a_u.symm, hKI.isClique hb ha hba, hv_b ▸ huv.symm⟩
              exact hba (huniq b a hb2 ha2)
            · exact hKI.isIndepSet huI hvI huv.ne huv
          · push Not at haI
            refine ⟨b, fun u v huv ↦ ?_⟩
            rcases hKI.mem_or_mem u with huK | huI <;> rcases hKI.mem_or_mem v with hvK | hvI
            · rcases hKsub u huK with rfl | rfl
              · exact Or.inr ((hKsub v hvK).resolve_left huv.ne.symm)
              · exact Or.inl rfl
            · rcases hKsub u huK with rfl | rfl
              · exact (haI v hvI huv).elim
              · exact Or.inl rfl
            · rcases hKsub v hvK with rfl | rfl
              · exact (haI u huI huv.symm).elim
              · exact Or.inr rfl
            · exact (hKI.isIndepSet huI hvI huv.ne huv).elim
      · push Not at hK2
        refine ⟨a, fun u v huv ↦ ?_⟩
        rcases hKI.mem_or_mem u with huK | huI
        · exact Or.inl (hK2 u huK)
        · rcases hKI.mem_or_mem v with hvK | hvI
          · exact Or.inr (hK2 v hvK)
          · exact (hKI.isIndepSet huI hvI huv.ne huv).elim
    · refine ⟨Classical.arbitrary V, fun u v huv ↦ ?_⟩
      have huI : u ∈ I := (hKI.mem_or_mem u).resolve_left fun h ↦ hK ⟨u, h⟩
      have hvI : v ∈ I := (hKI.mem_or_mem v).resolve_left fun h ↦ hK ⟨v, h⟩
      exact (hKI.isIndepSet huI hvI huv.ne huv).elim
  · rintro ⟨c, hc⟩
    refine ⟨?_, ?_⟩
    · refine isSplit_iff_exists_isClique_isIndepSet_compl.mpr ⟨{c}, ?_, ?_⟩
      · simp
      · intro u hu v hv _ huv
        rcases hc u v huv with rfl | rfl
        · exact hu rfl
        · exact hv rfl
    · intro u v ⟨w₁, w₂, hne1, hu1, hu2⟩ ⟨z₁, z₂, hne2, hv1, hv2⟩
      have hu_eq : u = c := by
        by_contra huc
        have h1 : w₁ = c := (hc u w₁ hu1).resolve_left huc
        have h2 : w₂ = c := (hc u w₂ hu2).resolve_left huc
        exact hne1 (h1.trans h2.symm)
      have hv_eq : v = c := by
        by_contra hvc
        have h1 : z₁ = c := (hc v z₁ hv1).resolve_left hvc
        have h2 : z₂ = c := (hc v z₂ hv2).resolve_left hvc
        exact hne2 (h1.trans h2.symm)
      exact hu_eq.trans hv_eq.symm

/-- Damaschke's forbidden-pattern characterization of star graphs (`main.tex:177`, Fig. 2 left). -/
theorem isStarGraph_iff_exists_avoidsStarPattern [Fintype V] (G : SimpleGraph V) :
    IsStarGraph G ↔ ∃ σ : Fin (Fintype.card V) ≃ V, AvoidsStarPattern G σ := by
  classical
  by_cases hV : Nonempty V
  · constructor
    · intro hStar
      obtain ⟨c, hc⟩ := (isStarGraph_iff_exists_center G).mp hStar
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      let e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
      let σ : Fin (Fintype.card V) ≃ V := (Equiv.swap (e0.symm c) last).trans e0
      have hσ_last : σ last = c := by simp [σ]
      refine ⟨σ, avoidsStarPattern_iff.mpr fun i j k hij hjk hadj ↦ ?_⟩
      rcases hc (σ i) (σ j) hadj with hi | hj
      · have hil : i = last := σ.injective (hi.trans hσ_last.symm)
        have hlt : i.val < k.val := lt_trans hij hjk
        have hklt : k.val < Fintype.card V := k.isLt
        rw [hil] at hlt
        simp only [last] at hlt
        omega
      · have hjl : j = last := σ.injective (hj.trans hσ_last.symm)
        have hjk' : j.val < k.val := hjk
        have hklt : k.val < Fintype.card V := k.isLt
        rw [hjl] at hjk'
        simp only [last] at hjk'
        omega
    · rintro ⟨σ, hσ⟩
      rw [avoidsStarPattern_iff] at hσ
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
      refine (isStarGraph_iff_exists_center G).mpr ⟨σ last, fun u v huv ↦ ?_⟩
      set i := σ.symm u
      set j := σ.symm v
      have huv' : G.Adj (σ i) (σ j) := by simpa [i, j] using huv
      rcases lt_trichotomy i j with hij | heq | hji
      · right
        have hj_last : j = last := by
          by_contra hne
          have hlt : j < last := lt_of_le_of_ne (Nat.le_sub_one_of_lt j.isLt) hne
          exact hσ hij hlt huv'
        simpa [j, hj_last] using (Equiv.apply_symm_apply σ v).symm
      · exact (huv'.ne (congrArg σ heq)).elim
      · left
        have hi_last : i = last := by
          by_contra hne
          have hlt : i < last := lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) hne
          exact hσ hji hlt huv'.symm
        simpa [i, hi_last] using (Equiv.apply_symm_apply σ u).symm
  · have hEmp : IsEmpty V := not_nonempty_iff.mp hV
    constructor
    · intro _
      refine ⟨(Fintype.equivFin V).symm, avoidsStarPattern_iff.mpr fun i ↦ ?_⟩
      exact (hEmp.false ((Fintype.equivFin V).symm i)).elim
    · intro _
      refine ⟨⟨∅, Set.univ, ?_⟩, fun u ↦ (hEmp.false u).elim⟩
      refine ⟨Set.empty_disjoint _, Set.empty_union _, by simp,
        fun u ↦ (hEmp.false u).elim⟩

/-- Damaschke's forbidden-pattern characterization of split graphs (`main.tex:177`, Fig. 2
right). -/
theorem isSplit_iff_exists_avoidsSplitPattern [Fintype V] (G : SimpleGraph V) :
    G.IsSplit ↔ ∃ σ : Fin (Fintype.card V) ≃ V, AvoidsSplitPattern G σ := by
  classical
  constructor
  · rintro ⟨K, I, hKI⟩
    let e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let lI : List V := (priorityList e0).filter (fun v ↦ decide (v ∈ I))
    let lK : List V := (priorityList e0).filter (fun v ↦ decide (v ∈ K))
    let l : List V := lI ++ lK
    have hl_nd : l.Nodup := by
      rw [List.nodup_append]
      refine ⟨(nodup_priorityList e0).filter _, (nodup_priorityList e0).filter _,
        fun a ha b hb hab ↦ ?_⟩
      subst hab
      have haI : a ∈ I := by simpa using (List.mem_filter.mp ha).2
      have haK : a ∈ K := by simpa using (List.mem_filter.mp hb).2
      exact Set.disjoint_left.mp hKI.disjoint haK haI
    have hl_mem : ∀ v : V, v ∈ l := fun v ↦ by
      rcases hKI.mem_or_mem v with hvK | hvI
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨mem_priorityList e0 v, by simpa⟩)
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem_priorityList e0 v, by simpa⟩)
    have hl_len : l.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hl_nd]
      have : l.toFinset = Finset.univ := by ext v; simp [hl_mem v]
      rw [this, Finset.card_univ]
    let σ : Fin (Fintype.card V) ≃ V := listToEquiv l hl_len hl_nd hl_mem
    have hσ_get : ∀ (t : Fin (Fintype.card V)) (ht : t.val < l.length), σ t = l[t.val]'ht :=
      fun _ _ ↦ rfl
    have hmem_I_of_lt : ∀ t : Fin (Fintype.card V), t.val < lI.length → σ t ∈ I := fun t ht ↦ by
      have ht_l : t.val < l.length := by rw [hl_len]; exact t.isLt
      rw [hσ_get t ht_l, show l[t.val]'ht_l = lI[t.val]'ht from List.getElem_append_left ht]
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem ht)).2
    have hmem_K_of_ge : ∀ t : Fin (Fintype.card V), lI.length ≤ t.val → σ t ∈ K := fun t ht ↦ by
      have ht_l : t.val < l.length := by rw [hl_len]; exact t.isLt
      have hlt_k : t.val - lI.length < lK.length := by
        have : lI.length + lK.length = Fintype.card V := by simpa [l] using hl_len
        omega
      rw [hσ_get t ht_l,
        show l[t.val]'ht_l = lK[t.val - lI.length]'hlt_k from List.getElem_append_right ht]
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hlt_k)).2
    refine ⟨σ, avoidsSplitPattern_iff.mpr fun i j k hij hjk hab ↦ ?_⟩
    have hj_ge : lI.length ≤ j.val := by
      by_contra hlt
      push Not at hlt
      exact hKI.isIndepSet (hmem_I_of_lt i (lt_trans hij hlt)) (hmem_I_of_lt j hlt) hab.ne hab
    have hk_ge : lI.length ≤ k.val := le_trans hj_ge (le_of_lt hjk)
    exact hKI.isClique (hmem_K_of_ge j hj_ge) (hmem_K_of_ge k hk_ge)
      (σ.injective.ne (ne_of_lt hjk))
  · rintro ⟨σ, hσ⟩
    rw [avoidsSplitPattern_iff] at hσ
    let K : Set V := {v | ∃ j : Fin (Fintype.card V), j < σ.symm v ∧ G.Adj (σ j) v}
    refine isSplit_iff_exists_isClique_isIndepSet_compl.mpr ⟨K, ?_, ?_⟩
    · intro u hu v hv huv
      rcases lt_trichotomy (σ.symm u) (σ.symm v) with hlt | heq | hgt
      · obtain ⟨a, hau, hadj⟩ := hu
        have hadj' : G.Adj (σ a) (σ (σ.symm u)) := by simpa using hadj
        simpa using hσ hau hlt hadj'
      · exact (huv (σ.symm.injective heq)).elim
      · obtain ⟨a, hav, hadj⟩ := hv
        have hadj' : G.Adj (σ a) (σ (σ.symm v)) := by simpa using hadj
        exact (by simpa using hσ hav hgt hadj' : G.Adj v u).symm
    · intro u hu v hv huv hadj
      rcases lt_trichotomy (σ.symm u) (σ.symm v) with hlt | heq | hgt
      · exact hv ⟨σ.symm u, hlt, by simpa using hadj⟩
      · exact huv (σ.symm.injective heq)
      · exact hu ⟨σ.symm v, hgt, by simpa using hadj.symm⟩

/-- Degree-separation lemma for split graphs: every finite non-complete split graph with at least
one edge admits a split partition `(K, I)` with `K` nonempty such that every vertex in `K` has
strictly larger degree than every vertex in `I`. -/
private lemma exists_strict_degree_splitPartition [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hSplit : G.IsSplit)
    (hedge : ∃ u v : V, G.Adj u v) :
    ∃ K I : Set V, G.IsSplitPartition K I ∧ K.Nonempty ∧
      ∀ k ∈ K, ∀ x ∈ I, G.degree x < G.degree k := by
  classical
  let S : Finset (Finset V) :=
    Finset.univ.filter (fun K ↦ G.IsSplitPartition (K : Set V) ((K : Set V)ᶜ))
  have hS : S.Nonempty := by
    obtain ⟨K, hK, hI⟩ := isSplit_iff_exists_isClique_isIndepSet_compl.mp hSplit
    refine ⟨K.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [isSplitPartition_compl_right_iff]
    simpa [Set.coe_toFinset] using ⟨hK, hI⟩
  obtain ⟨Kf, hKf_mem, hKf_max⟩ := Finset.exists_max_image S Finset.card hS
  have hpart : G.IsSplitPartition (Kf : Set V) ((Kf : Set V)ᶜ) :=
    (Finset.mem_filter.mp hKf_mem).2
  have hKf_ne : Kf.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨u, v, huv⟩ := hedge
    have hu : u ∈ (Kf : Set V)ᶜ := by simp [hemp]
    have hv : v ∈ (Kf : Set V)ᶜ := by simp [hemp]
    exact hpart.isIndepSet hu hv huv.ne huv
  have hdeg_K : ∀ k ∈ Kf, Kf.card - 1 ≤ G.degree k := by
    intro k hk
    have hsub : Kf.erase k ⊆ G.neighborFinset k := by
      intro w hw
      rw [Finset.mem_erase] at hw
      rw [SimpleGraph.mem_neighborFinset]
      exact hpart.isClique hk hw.2 hw.1.symm
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hk, G.card_neighborFinset_eq_degree] at this
    exact this
  have hdeg_I : ∀ x, x ∉ Kf → G.degree x ≤ Kf.card - 1 := by
    intro x hx
    have hsub : G.neighborFinset x ⊆ Kf := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      by_contra hwK
      exact hpart.isIndepSet (by simpa using hx) (by simpa using hwK) hw.ne hw
    have hssub : G.neighborFinset x ⊂ Kf := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub, fun heq ↦ ?_⟩
      let Kf' := insert x Kf
      have hpart' : G.IsSplitPartition (Kf' : Set V) ((Kf' : Set V)ᶜ) := by
        rw [isSplitPartition_compl_right_iff]
        refine ⟨?_, hpart.isIndepSet.mono (fun w hw ↦ by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, not_or, Kf'] at hw
          exact hw.2)⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Kf'] at ha hb
        rcases ha with rfl | haK <;> rcases hb with rfl | hbK
        · exact (hab rfl).elim
        · exact (SimpleGraph.mem_neighborFinset G a b).mp (heq ▸ hbK)
        · exact ((SimpleGraph.mem_neighborFinset G b a).mp (heq ▸ haK)).symm
        · exact hpart.isClique haK hbK hab
      have hmem' : Kf' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart'⟩
      have hle := hKf_max Kf' hmem'
      rw [Finset.card_insert_of_notMem hx] at hle
      omega
    have hlt := Finset.card_lt_card hssub
    rw [G.card_neighborFinset_eq_degree] at hlt
    omega
  by_cases hstrict : ∀ k ∈ Kf, ∀ x, x ∉ Kf → G.degree x < G.degree k
  · exact ⟨(Kf : Set V), (Kf : Set V)ᶜ, hpart, hKf_ne, fun k hk x hx ↦ hstrict k hk x hx⟩
  · push Not at hstrict
    obtain ⟨k₀, hk₀, x₀, hx₀, hle0⟩ := hstrict
    have hk₀_deg : G.degree k₀ = Kf.card - 1 := by
      have := hdeg_K k₀ hk₀
      have := hdeg_I x₀ hx₀
      omega
    have hx₀_deg : G.degree x₀ = Kf.card - 1 := by
      have := hdeg_K k₀ hk₀
      have := hdeg_I x₀ hx₀
      omega
    have hk₀_nbrs : G.neighborFinset k₀ = Kf.erase k₀ := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        by_contra hnot
        have hsub : Kf.erase k₀ ⊆ G.neighborFinset k₀ := by
          intro z hz
          rw [Finset.mem_erase] at hz
          exact (SimpleGraph.mem_neighborFinset G k₀ z).mpr (hpart.isClique hk₀ hz.2 hz.1.symm)
        have hssub : Kf.erase k₀ ⊂ G.neighborFinset k₀ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnot (h ▸ hw)⟩
        have hlt := Finset.card_lt_card hssub
        rw [Finset.card_erase_of_mem hk₀, G.card_neighborFinset_eq_degree] at hlt
        omega
      · rw [Finset.card_erase_of_mem hk₀, G.card_neighborFinset_eq_degree, hk₀_deg]
    have hx₀_nbrs : G.neighborFinset x₀ = Kf.erase k₀ := by
      have hsub : G.neighborFinset x₀ ⊆ Kf.erase k₀ := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hwK : w ∈ Kf := by
          by_contra hwK
          exact hpart.isIndepSet (by simpa using hx₀) (by simpa using hwK) hw.ne hw
        have hwk₀ : w ≠ k₀ := by
          intro heq
          have : x₀ ∈ G.neighborFinset k₀ :=
            (SimpleGraph.mem_neighborFinset G k₀ x₀).mpr (heq ▸ hw.symm)
          rw [hk₀_nbrs, Finset.mem_erase] at this
          exact hx₀ this.2
        exact Finset.mem_erase.mpr ⟨hwk₀, hwK⟩
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem hk₀, G.card_neighborFinset_eq_degree, hx₀_deg])
    have hKf_ge2 : 2 ≤ Kf.card := by
      by_contra hlt
      have hcard1 : Kf.card = 1 := by
        have := Finset.card_pos.mpr hKf_ne
        omega
      have hsub : Kf = {k₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hk₀, fun z hz ↦ by
        by_contra hne
        have : 2 ≤ Kf.card := Finset.one_lt_card.mpr ⟨k₀, hk₀, z, hz, Ne.symm hne⟩
        omega⟩
      obtain ⟨u, v, huv⟩ := hedge
      rcases hpart.mem_or_mem u with huK | huI <;> rcases hpart.mem_or_mem v with hvK | hvI
      · rw [Finset.mem_coe, hsub, Finset.mem_singleton] at huK hvK
        exact huv.ne (huK.trans hvK.symm)
      · rw [Finset.mem_coe, hsub, Finset.mem_singleton] at huK
        have : v ∈ G.neighborFinset k₀ := (SimpleGraph.mem_neighborFinset G k₀ v).mpr (huK ▸ huv)
        rw [hk₀_nbrs, hsub] at this
        simp at this
      · rw [Finset.mem_coe, hsub, Finset.mem_singleton] at hvK
        have : u ∈ G.neighborFinset k₀ :=
          (SimpleGraph.mem_neighborFinset G k₀ u).mpr (hvK ▸ huv.symm)
        rw [hk₀_nbrs, hsub] at this
        simp at this
      · exact hpart.isIndepSet huI hvI huv.ne huv
    let K' : Finset V := Kf.erase k₀
    have hK'_ne : K'.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hk₀]
      omega
    have hpart' : G.IsSplitPartition (K' : Set V) ((K' : Set V)ᶜ) := by
      rw [isSplitPartition_compl_right_iff]
      refine ⟨hpart.isClique.subset (fun w hw ↦ (Finset.mem_erase.mp hw).2), ?_⟩
      intro a ha b hb hab hadj
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_erase, not_and, K'] at ha hb
      by_cases haK : a ∈ Kf
      · have hak₀ : a = k₀ := by by_contra hne; exact ha hne haK
        have hb_mem : b ∈ G.neighborFinset k₀ :=
          (SimpleGraph.mem_neighborFinset G k₀ b).mpr (hak₀ ▸ hadj)
        rw [hk₀_nbrs] at hb_mem
        exact hb (Finset.mem_erase.mp hb_mem).1 (Finset.mem_erase.mp hb_mem).2
      · by_cases hbK : b ∈ Kf
        · have hbk₀ : b = k₀ := by by_contra hne; exact hb hne hbK
          have ha_mem : a ∈ G.neighborFinset k₀ :=
            (SimpleGraph.mem_neighborFinset G k₀ a).mpr (hbk₀ ▸ hadj.symm)
          rw [hk₀_nbrs] at ha_mem
          exact haK (Finset.mem_erase.mp ha_mem).2
        · exact hpart.isIndepSet (by simpa using haK) (by simpa using hbK) hab hadj
    refine ⟨(K' : Set V), (K' : Set V)ᶜ, hpart', hK'_ne, fun k hk x hx ↦ ?_⟩
    have hk_in_K' : k ∈ K' := hk
    have hk_deg : Kf.card ≤ G.degree k := by
      have hsub : insert x₀ (Kf.erase k) ⊆ G.neighborFinset k := by
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with heq | hw'
        · rw [heq]
          exact (SimpleGraph.mem_neighborFinset G k x₀).mpr
            (((SimpleGraph.mem_neighborFinset G x₀ k).mp (hx₀_nbrs.symm ▸ hk_in_K')).symm)
        · rw [Finset.mem_erase] at hw'
          exact (SimpleGraph.mem_neighborFinset G k w).mpr
            (hpart.isClique (Finset.mem_erase.mp hk_in_K').2 hw'.2 hw'.1.symm)
      have hx₀_not : x₀ ∉ Kf.erase k := fun h ↦ hx₀ (Finset.mem_erase.mp h).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hx₀_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mp hk_in_K').2,
        G.card_neighborFinset_eq_degree] at hle
      omega
    have hx_deg : G.degree x ≤ Kf.card - 1 := by
      by_cases hxK : x ∈ Kf
      · have hxk₀ : x = k₀ := by
          by_contra hne
          exact hx (Finset.mem_erase.mpr ⟨hne, hxK⟩)
        rw [hxk₀, hk₀_deg]
      · exact hdeg_I x hxK
    omega

/-- **Proposition 2 (Split half)** (`main.tex:178-185`): let `τ` be any `maxBFS` ordering of `G`.
Then `mirrorOrder τ` avoids the right pattern of Figure 2 iff `G` is a split graph. -/
theorem isSplit_iff_maxBFS_mirror_avoids [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {τ : Fin (Fintype.card V) ≃ V} (hτ : IsMaxBFSOrdering G τ) :
    AvoidsSplitPattern G (mirrorOrder τ) ↔ G.IsSplit := by
  constructor
  · intro h
    exact (isSplit_iff_exists_avoidsSplitPattern G).mpr ⟨mirrorOrder τ, h⟩
  · intro hSplit
    rw [avoidsSplitPattern_iff]
    by_cases hedge : ∃ u v : V, G.Adj u v
    · obtain ⟨π, hπ, rfl⟩ := isMaxBFSOrdering_iff.mp hτ
      obtain ⟨K, I, hKI, ⟨k₁, hk₁⟩, hdeg⟩ :=
        exists_strict_degree_splitPartition G hSplit hedge
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨k₁⟩
      let z0 : Fin (Fintype.card V) := ⟨0, hpos⟩
      have h0K : bfsEquiv G π z0 ∈ K := by
        by_contra h0nK
        have h0I : bfsEquiv G π z0 ∈ I := (hKI.mem_or_mem _).resolve_left h0nK
        have hroot : π.symm (bfsEquiv G π z0) ≤ π.symm k₁ := by
          have := bfsEquiv_root_priority G π (i := z0) (j := (bfsEquiv G π).symm k₁)
            (Nat.zero_le _) (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
          simpa using this
        have hle : G.degree k₁ ≤ G.degree (bfsEquiv G π z0) := by
          have h := hπ.antitone hroot
          rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
        exact not_lt_of_ge hle (hdeg k₁ hk₁ _ h0I)
      have hK_before_I : ∀ i j : Fin (Fintype.card V),
          i < j → bfsEquiv G π i ∈ I → bfsEquiv G π j ∈ K → False := by
        intro i j hij hiI hjK
        have hi0 : z0 < i := by
          rcases eq_or_lt_of_le (show z0 ≤ i from Nat.zero_le i.val) with heq | hlt
          · exact (Set.disjoint_left.mp hKI.disjoint h0K (heq ▸ hiI)).elim
          · exact hlt
        have h0j_adj : G.Adj (bfsEquiv G π z0) (bfsEquiv G π j) :=
          hKI.isClique h0K hjK ((bfsEquiv G π).injective.ne (ne_of_lt (lt_trans hi0 hij)))
        by_cases h0i_adj : G.Adj (bfsEquiv G π z0) (bfsEquiv G π i)
        · have htie := bfsEquiv_tiebreak G π hi0 hij h0i_adj h0j_adj
            (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
            (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
          have hle : G.degree (bfsEquiv G π j) ≤ G.degree (bfsEquiv G π i) := by
            have h := hπ.antitone (le_of_lt htie)
            rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
          exact not_lt_of_ge hle (hdeg _ hjK _ hiI)
        · obtain ⟨d, hd0, _⟩ := bfsEquiv_fourPoint G π hi0 hij h0j_adj h0i_adj
          exact Nat.not_lt_zero d.val hd0
      intro i j k hij hjk hab
      let i' := Fin.rev i
      let j' := Fin.rev j
      let k' := Fin.rev k
      have hkj' : k' < j' := Fin.rev_lt_rev.mpr hjk
      have hji' : j' < i' := Fin.rev_lt_rev.mpr hij
      have hji_adj : G.Adj (bfsEquiv G π j') (bfsEquiv G π i') := hab.symm
      have hj'K : bfsEquiv G π j' ∈ K := by
        by_contra hj'nK
        have hj'I : bfsEquiv G π j' ∈ I := (hKI.mem_or_mem _).resolve_left hj'nK
        rcases hKI.mem_or_mem (bfsEquiv G π i') with hi'K | hi'I
        · exact hK_before_I j' i' hji' hj'I hi'K
        · exact hKI.isIndepSet hj'I hi'I hji_adj.ne hji_adj
      have hk'K : bfsEquiv G π k' ∈ K := by
        by_contra hk'nK
        exact hK_before_I k' j' hkj' ((hKI.mem_or_mem _).resolve_left hk'nK) hj'K
      exact hKI.isClique hj'K hk'K ((bfsEquiv G π).injective.ne (ne_of_gt hkj'))
    · push Not at hedge
      intro i j k _ _ hab
      exact (hedge _ _ hab).elim

/-- **Proposition 2 (Star half)** (`main.tex:178-185`): let `τ` be any `maxBFS` ordering of `G`.
Then `mirrorOrder τ` avoids the left pattern of Figure 2 iff `G` is a star graph. -/
theorem isStarGraph_iff_maxBFS_mirror_avoids [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {τ : Fin (Fintype.card V) ≃ V} (hτ : IsMaxBFSOrdering G τ) :
    AvoidsStarPattern G (mirrorOrder τ) ↔ IsStarGraph G := by
  constructor
  · intro h
    exact (isStarGraph_iff_exists_avoidsStarPattern G).mpr ⟨mirrorOrder τ, h⟩
  · intro hStar
    rw [avoidsStarPattern_iff]
    by_cases hedge : ∃ u v : V, G.Adj u v
    · obtain ⟨u₀, v₀, huv₀⟩ := hedge
      have : Nonempty V := ⟨u₀⟩
      obtain ⟨c, hc⟩ := (isStarGraph_iff_exists_center G).mp hStar
      obtain ⟨π, hπ, rfl⟩ := isMaxBFSOrdering_iff.mp hτ
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      let z0 : Fin (Fintype.card V) := ⟨0, hpos⟩
      have hdeg_le1 : ∀ w : V, w ≠ c → G.degree w ≤ 1 := by
        intro w hwc
        have hsub : G.neighborFinset w ⊆ {c} := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz
          rw [Finset.mem_singleton]
          exact (hc w z hz).resolve_left hwc
        have := Finset.card_le_card hsub
        simpa [G.card_neighborFinset_eq_degree] using this
      have hdeg_c_pos : 1 ≤ G.degree c := by
        rcases hc u₀ v₀ huv₀ with rfl | rfl
        · exact Finset.card_pos.mpr ⟨v₀, (SimpleGraph.mem_neighborFinset G u₀ v₀).mpr huv₀⟩
        · exact Finset.card_pos.mpr ⟨u₀, (SimpleGraph.mem_neighborFinset G v₀ u₀).mpr huv₀.symm⟩
      intro i j k hij hjk hadj
      let i' := Fin.rev i
      let j' := Fin.rev j
      let k' := Fin.rev k
      have hkj' : k' < j' := Fin.rev_lt_rev.mpr hjk
      have hji' : j' < i' := Fin.rev_lt_rev.mpr hij
      have hji_adj : G.Adj (bfsEquiv G π j') (bfsEquiv G π i') := hadj.symm
      by_cases hdeg2 : 2 ≤ G.degree c
      · have h0c : bfsEquiv G π z0 = c := by
          by_contra hne
          have hroot : π.symm (bfsEquiv G π z0) ≤ π.symm c := by
            have := bfsEquiv_root_priority G π (i := z0) (j := (bfsEquiv G π).symm c)
              (Nat.zero_le _) (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
            simpa using this
          have hle : G.degree c ≤ G.degree (bfsEquiv G π z0) := by
            have h := hπ.antitone hroot
            rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
          have := hdeg_le1 (bfsEquiv G π z0) hne
          omega
        have hj'ne : bfsEquiv G π j' ≠ c := by
          rw [← h0c]
          exact (bfsEquiv G π).injective.ne (ne_of_gt (lt_of_le_of_lt (Nat.zero_le k'.val) hkj'))
        have hi'ne : bfsEquiv G π i' ≠ c := by
          rw [← h0c]
          exact (bfsEquiv G π).injective.ne
            (ne_of_gt (lt_trans (lt_of_le_of_lt (Nat.zero_le k'.val) hkj') hji'))
        rcases hc _ _ hji_adj with h | h
        · exact hj'ne h
        · exact hi'ne h
      · have hdeg_c1 : G.degree c = 1 := by omega
        obtain ⟨d₀, hd₀_mem⟩ := Finset.card_pos.mp
          (show 0 < (G.neighborFinset c).card by rw [G.card_neighborFinset_eq_degree]; omega)
        have huniq_edge : ∀ a b : V, G.Adj a b → (a = c ∧ b = d₀) ∨ (a = d₀ ∧ b = c) := by
          intro a b hab
          have hnbr_c : G.neighborFinset c = {d₀} := by
            apply Finset.eq_of_subset_of_card_le
            · intro w hw
              by_contra hne
              rw [Finset.mem_singleton] at hne
              have : 2 ≤ (G.neighborFinset c).card :=
                Finset.one_lt_card.mpr ⟨d₀, hd₀_mem, w, hw, Ne.symm hne⟩
              rw [G.card_neighborFinset_eq_degree] at this
              omega
            · simp [G.card_neighborFinset_eq_degree, hdeg_c1]
          rcases hc a b hab with rfl | rfl
          · left
            refine ⟨rfl, ?_⟩
            have : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b).mpr hab
            rwa [hnbr_c, Finset.mem_singleton] at this
          · right
            refine ⟨?_, rfl⟩
            have : a ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm
            rwa [hnbr_c, Finset.mem_singleton] at this
        have hdeg0_other : ∀ w : V, w ≠ c → w ≠ d₀ → G.degree w = 0 := by
          intro w hwc hwd
          rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz
          rcases huniq_edge w z hz with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hwc rfl
          · exact hwd rfl
        have h0_in : bfsEquiv G π z0 = c ∨ bfsEquiv G π z0 = d₀ := by
          by_contra hneither
          push Not at hneither
          have hroot : π.symm (bfsEquiv G π z0) ≤ π.symm c := by
            have := bfsEquiv_root_priority G π (i := z0) (j := (bfsEquiv G π).symm c)
              (Nat.zero_le _) (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
            simpa using this
          have hle : G.degree c ≤ G.degree (bfsEquiv G π z0) := by
            have h := hπ.antitone hroot
            rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
          rw [hdeg0_other _ hneither.1 hneither.2] at hle
          omega
        rcases huniq_edge _ _ hji_adj with ⟨hj'c, hi'd⟩ | ⟨hj'd, hi'c⟩
        · rcases h0_in with h0c | h0d
          · have heq : z0 = j' := (bfsEquiv G π).injective (h0c.trans hj'c.symm)
            have hlt : k'.val < j'.val := hkj'
            rw [← heq] at hlt
            exact Nat.not_lt_zero k'.val hlt
          · have heq : z0 = i' := (bfsEquiv G π).injective (h0d.trans hi'd.symm)
            have hlt : j'.val < i'.val := hji'
            rw [← heq] at hlt
            exact Nat.not_lt_zero j'.val hlt
        · rcases h0_in with h0c | h0d
          · have heq : z0 = i' := (bfsEquiv G π).injective (h0c.trans hi'c.symm)
            have hlt : j'.val < i'.val := hji'
            rw [← heq] at hlt
            exact Nat.not_lt_zero j'.val hlt
          · have heq : z0 = j' := (bfsEquiv G π).injective (h0d.trans hj'd.symm)
            have hlt : k'.val < j'.val := hkj'
            rw [← heq] at hlt
            exact Nat.not_lt_zero k'.val hlt
    · push Not at hedge
      intro i j k _ _ hadj
      exact hedge _ _ hadj

end StarAndSplit

section BipartiteChain

variable {V : Type*}

/-- A bipartite chain graph (`main.tex:223`) is a `2K₂`-free bipartite graph. -/
def IsBipartiteChain (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ IsEmpty (twoK2Graph ↪g G)

theorem isBipartiteChain_iff {G : SimpleGraph V} :
    IsBipartiteChain G ↔ G.IsBipartite ∧ IsEmpty (twoK2Graph ↪g G) :=
  Iff.rfl

/-- A bipartition `(A, B)` of `G` with nested neighborhoods (`main.tex:224`): `A` and `B`
partition `V` into two independent sets such that neighborhoods of vertices in `A` are totally
ordered by inclusion. -/
def IsNestedBipartition (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = Set.univ ∧ G.IsIndepSet A ∧ G.IsIndepSet B ∧
    ∀ a₁ ∈ A, ∀ a₂ ∈ A, G.neighborSet a₁ ⊆ G.neighborSet a₂ ∨ G.neighborSet a₂ ⊆ G.neighborSet a₁

theorem isNestedBipartition_iff {G : SimpleGraph V} {A B : Set V} :
    IsNestedBipartition G A B ↔
      Disjoint A B ∧ A ∪ B = Set.univ ∧ G.IsIndepSet A ∧ G.IsIndepSet B ∧
        ∀ a₁ ∈ A, ∀ a₂ ∈ A,
          G.neighborSet a₁ ⊆ G.neighborSet a₂ ∨ G.neighborSet a₂ ⊆ G.neighborSet a₁ :=
  Iff.rfl

/-- In a nested bipartition `(A, B)`, the neighborhoods of vertices in `B` are also totally
ordered by inclusion (`main.tex:224`). -/
theorem IsNestedBipartition.nested_right {G : SimpleGraph V} {A B : Set V}
    (h : IsNestedBipartition G A B) :
    ∀ b₁ ∈ B, ∀ b₂ ∈ B,
      G.neighborSet b₁ ⊆ G.neighborSet b₂ ∨ G.neighborSet b₂ ⊆ G.neighborSet b₁ := by
  intro b₁ hb₁ b₂ hb₂
  by_contra hnot
  push Not at hnot
  obtain ⟨a₁, ha₁_b₁, ha₁_nb₂⟩ := Set.not_subset.mp hnot.1
  obtain ⟨a₂, ha₂_b₂, ha₂_nb₁⟩ := Set.not_subset.mp hnot.2
  have ha₁A : a₁ ∈ A := (Set.eq_univ_iff_forall.mp h.2.1 a₁).resolve_right fun ha₁B ↦
    h.2.2.2.1 hb₁ ha₁B ha₁_b₁.ne ha₁_b₁
  have ha₂A : a₂ ∈ A := (Set.eq_univ_iff_forall.mp h.2.1 a₂).resolve_right fun ha₂B ↦
    h.2.2.2.1 hb₂ ha₂B ha₂_b₂.ne ha₂_b₂
  rcases h.2.2.2.2 a₁ ha₁A a₂ ha₂A with h12 | h21
  · exact ha₂_nb₁ (h12 ha₁_b₁.symm).symm
  · exact ha₁_nb₂ (h21 ha₂_b₂.symm).symm

/-- Neighborhood-inclusion characterization of bipartite chain graphs (`main.tex:224`): `G` is a
bipartite chain graph iff it admits a nested bipartition `(A, B)`. -/
theorem isBipartiteChain_iff_exists_isNestedBipartition (G : SimpleGraph V) :
    IsBipartiteChain G ↔ ∃ A B : Set V, IsNestedBipartition G A B := by
  constructor
  · rintro ⟨⟨c⟩, h2k2⟩
    let A : Set V := {v | c v = 0}
    let B : Set V := {v | c v = 1}
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun v hvA hvB ↦ by
      simp [A, B] at hvA hvB; omega
    have hunion : A ∪ B = Set.univ := by
      ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A, B]
      have := (c v).isLt
      omega
    have hIA : G.IsIndepSet A := fun u hu v hv _ huv ↦ by
      have hne := c.valid huv
      simp only [Set.mem_ofPred_eq, A] at hu hv
      exact hne (hu.trans hv.symm)
    have hIB : G.IsIndepSet B := fun u hu v hv _ huv ↦ by
      have hne := c.valid huv
      simp only [Set.mem_ofPred_eq, B] at hu hv
      exact hne (hu.trans hv.symm)
    refine ⟨A, B, hdisj, hunion, hIA, hIB, fun a₁ ha₁ a₂ ha₂ ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨b₁, hb₁_1, hb₁_n2⟩ := Set.not_subset.mp hnot.1
    obtain ⟨b₂, hb₂_2, hb₂_n1⟩ := Set.not_subset.mp hnot.2
    have hb₁B : b₁ ∈ B := (Set.eq_univ_iff_forall.mp hunion b₁).resolve_left fun h ↦
      hIA ha₁ h hb₁_1.ne hb₁_1
    have hb₂B : b₂ ∈ B := (Set.eq_univ_iff_forall.mp hunion b₂).resolve_left fun h ↦
      hIA ha₂ h hb₂_2.ne hb₂_2
    have ha12 : a₁ ≠ a₂ := fun h ↦ hb₁_n2 (h ▸ hb₁_1)
    have hb12 : b₁ ≠ b₂ := fun h ↦ hb₂_n1 (h ▸ hb₁_1)
    have hab11 : a₁ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ hb₁B)
    have hab12 : a₁ ≠ b₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ hb₂B)
    have hab21 : a₂ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdisj ha₂ (h ▸ hb₁B)
    have hab22 : a₂ ≠ b₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₂ (h ▸ hb₂B)
    let f : Fin 2 ⊕ Fin 2 → V
      | .inl 0 => a₁
      | .inl 1 => b₁
      | .inr 0 => a₂
      | .inr 1 => b₂
    have hf_inj : Function.Injective f := by
      rintro (x | x) (y | y) hxy <;> fin_cases x <;> fin_cases y <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, f] at hxy ⊢ <;>
        first | exact (ha12 hxy).elim | exact (ha12 hxy.symm).elim
              | exact (hb12 hxy).elim | exact (hb12 hxy.symm).elim
              | exact (hab11 hxy).elim | exact (hab11 hxy.symm).elim
              | exact (hab12 hxy).elim | exact (hab12 hxy.symm).elim
              | exact (hab21 hxy).elim | exact (hab21 hxy.symm).elim
              | exact (hab22 hxy).elim | exact (hab22 hxy.symm).elim
    have hf_adj : ∀ u w, G.Adj (f u) (f w) ↔ twoK2Graph.Adj u w := by
      rintro (x | x) (y | y) <;> fin_cases x <;> fin_cases y <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, f,
          twoK2Graph_adj_inl, twoK2Graph_adj_inr, not_twoK2Graph_adj_inl_inr,
          not_twoK2Graph_adj_inr_inl, SimpleGraph.irrefl, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, iff_true, iff_false]
      · exact hb₁_1
      · exact hb₁_1.symm
      · exact hIA ha₁ ha₂ ha12
      · exact hb₂_n1
      · exact fun h ↦ hb₁_n2 h.symm
      · exact hIB hb₁B hb₂B hb12
      · exact hIA ha₂ ha₁ ha12.symm
      · exact hb₁_n2
      · exact fun h ↦ hb₂_n1 h.symm
      · exact hIB hb₂B hb₁B hb12.symm
      · exact hb₂_2
      · exact hb₂_2.symm
    exact h2k2.false ⟨⟨f, hf_inj⟩, hf_adj _ _⟩
  · rintro ⟨A, B, hdisj, hunion, hIA, hIB, hnest⟩
    refine ⟨?_, ⟨fun emb ↦ ?_⟩⟩
    · refine (isBipartite_iff_exists_isBipartiteWith).mpr ⟨A, B, hdisj, fun {u v} huv ↦ ?_⟩
      rcases Set.eq_univ_iff_forall.mp hunion u with huA | huB <;>
        rcases Set.eq_univ_iff_forall.mp hunion v with hvA | hvB
      · exact (hIA huA hvA huv.ne huv).elim
      · exact Or.inl ⟨huA, hvB⟩
      · exact Or.inr ⟨huB, hvA⟩
      · exact (hIB huB hvB huv.ne huv).elim
    · have hadj1 : G.Adj (emb (.inl 0)) (emb (.inl 1)) :=
        emb.map_adj_iff.mpr (SimpleGraph.twoK2Graph_adj_inl.mpr (by decide))
      have hadj2 : G.Adj (emb (.inr 0)) (emb (.inr 1)) :=
        emb.map_adj_iff.mpr (SimpleGraph.twoK2Graph_adj_inr.mpr (by decide))
      have hne_cross : ∀ i j : Fin 2, ¬ G.Adj (emb (.inl i)) (emb (.inr j)) := fun i j h ↦
        SimpleGraph.not_twoK2Graph_adj_inl_inr i j (emb.map_adj_iff.mp h)
      have extract_pair : ∀ (x y : V), G.Adj x y →
          ∃ a ∈ A, ∃ b ∈ B, (a = x ∧ b = y) ∨ (a = y ∧ b = x) := fun x y hxy ↦ by
        rcases Set.eq_univ_iff_forall.mp hunion x with hxA | hxB <;>
          rcases Set.eq_univ_iff_forall.mp hunion y with hyA | hyB
        · exact (hIA hxA hyA hxy.ne hxy).elim
        · exact ⟨x, hxA, y, hyB, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨y, hyA, x, hxB, Or.inr ⟨rfl, rfl⟩⟩
        · exact (hIB hxB hyB hxy.ne hxy).elim
      obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := extract_pair _ _ hadj1
      obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := extract_pair _ _ hadj2
      have h1_adj : G.Adj a₁ b₁ := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj1
        · exact hadj1.symm
      have h2_adj : G.Adj a₂ b₂ := by
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj2
        · exact hadj2.symm
      have hn12 : ¬ G.Adj a₁ b₂ := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_cross 0 1
        · exact hne_cross 0 0
        · exact hne_cross 1 1
        · exact hne_cross 1 0
      have hn21 : ¬ G.Adj a₂ b₁ := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun h ↦ hne_cross 1 0 h.symm
        · exact fun h ↦ hne_cross 1 1 h.symm
        · exact fun h ↦ hne_cross 0 0 h.symm
        · exact fun h ↦ hne_cross 0 1 h.symm
      rcases hnest a₁ ha₁ a₂ ha₂ with hsub | hsub
      · exact hn21 (hsub h1_adj)
      · exact hn12 (hsub h2_adj)

/-- **Proposition 3** (`\label{autrespatterns}`, `main.tex:264-266`, Feuilloley–Habib 2021):
a finite graph `G` is a bipartite chain graph iff it admits a total ordering of its vertices
avoiding the two patterns of Figure 3. -/
theorem isBipartiteChain_iff_exists_avoidsBipChainPatterns [Fintype V] (G : SimpleGraph V) :
    IsBipartiteChain G ↔
      ∃ σ : Fin (Fintype.card V) ≃ V, AvoidsBipChainLeft G σ ∧ AvoidsBipChainRight G σ := by
  classical
  constructor
  · intro hBC
    obtain ⟨A, B, hnest⟩ := (isBipartiteChain_iff_exists_isNestedBipartition G).mp hBC
    obtain ⟨π, hπ⟩ := exists_isNonIncreasingDegree G
    let lA : List V := (priorityList π).filter (fun v ↦ decide (v ∈ A))
    let lB : List V := (priorityList π).filter (fun v ↦ decide (v ∈ B))
    let l : List V := lA ++ lB
    have hl_nd : l.Nodup := by
      rw [List.nodup_append]
      refine ⟨(nodup_priorityList π).filter _, (nodup_priorityList π).filter _,
        fun a ha b hb hab ↦ ?_⟩
      subst hab
      have haA : a ∈ A := by simpa using (List.mem_filter.mp ha).2
      have haB : a ∈ B := by simpa using (List.mem_filter.mp hb).2
      exact Set.disjoint_left.mp hnest.1 haA haB
    have hl_mem : ∀ v : V, v ∈ l := fun v ↦ by
      rcases Set.eq_univ_iff_forall.mp hnest.2.1 v with hvA | hvB
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem_priorityList π v, by simpa⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨mem_priorityList π v, by simpa⟩)
    have hl_len : l.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hl_nd]
      have : l.toFinset = Finset.univ := by ext v; simp [hl_mem v]
      rw [this, Finset.card_univ]
    let σ : Fin (Fintype.card V) ≃ V := listToEquiv l hl_len hl_nd hl_mem
    have hσ_get : ∀ (t : Fin (Fintype.card V)) (ht : t.val < l.length), σ t = l[t.val]'ht :=
      fun _ _ ↦ rfl
    have hmemA_of_lt : ∀ t : Fin (Fintype.card V), t.val < lA.length → σ t ∈ A := fun t ht ↦ by
      have ht_l : t.val < l.length := by rw [hl_len]; exact t.isLt
      rw [hσ_get t ht_l, show l[t.val]'ht_l = lA[t.val]'ht from List.getElem_append_left ht]
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem ht)).2
    have hmemB_of_ge : ∀ t : Fin (Fintype.card V), lA.length ≤ t.val → σ t ∈ B := fun t ht ↦ by
      have ht_l : t.val < l.length := by rw [hl_len]; exact t.isLt
      have hlt_b : t.val - lA.length < lB.length := by
        have : lA.length + lB.length = Fintype.card V := by simpa [l] using hl_len
        omega
      rw [hσ_get t ht_l,
        show l[t.val]'ht_l = lB[t.val - lA.length]'hlt_b from List.getElem_append_right ht]
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hlt_b)).2
    have hA_deg : ∀ i j : Fin (Fintype.card V),
        i < j → j.val < lA.length → G.degree (σ j) ≤ G.degree (σ i) := by
      intro i j hij hjA
      have hiA : i.val < lA.length := lt_trans hij hjA
      have hi_l : i.val < l.length := by rw [hl_len]; exact i.isLt
      have hj_l : j.val < l.length := by rw [hl_len]; exact j.isLt
      have hget_i : σ i = lA[i.val]'hiA := by
        rw [hσ_get i hi_l]; exact List.getElem_append_left hiA
      have hget_j : σ j = lA[j.val]'hjA := by
        rw [hσ_get j hj_l]; exact List.getElem_append_left hjA
      have hndA : lA.Nodup := (nodup_priorityList π).filter _
      have hidx_i : lA.idxOf (σ i) = i.val := by
        rw [hget_i]
        have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem hiA)
        exact (List.Nodup.getElem_inj_iff hndA).mp (List.getElem_idxOf hlt)
      have hidx_j : lA.idxOf (σ j) = j.val := by
        rw [hget_j]
        have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem hjA)
        exact (List.Nodup.getElem_inj_iff hndA).mp (List.getElem_idxOf hlt)
      have hpri : π.symm (σ i) < π.symm (σ j) :=
        priority_lt_of_sublist_idxOf_lt List.filter_sublist
          (hget_i ▸ List.getElem_mem hiA) (hget_j ▸ List.getElem_mem hjA)
          (by rw [hidx_i, hidx_j]; exact hij)
      have h := hπ.antitone (le_of_lt hpri)
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    refine ⟨σ, avoidsBipChainLeft_iff.mpr fun i j k hij hjk hab hbc ↦ ?_,
      avoidsBipChainRight_iff.mpr fun i j k hij hjk hnij hnik hbc ↦ ?_⟩
    · by_cases hjA : j.val < lA.length
      · exact hnest.2.2.1 (hmemA_of_lt i (lt_trans hij hjA)) (hmemA_of_lt j hjA) hab.ne hab
      · push Not at hjA
        exact hnest.2.2.2.1 (hmemB_of_ge j hjA) (hmemB_of_ge k (le_trans hjA (le_of_lt hjk)))
          hbc.ne hbc
    · have hjA : j.val < lA.length := by
        by_contra hjB
        push Not at hjB
        exact hnest.2.2.2.1 (hmemB_of_ge j hjB) (hmemB_of_ge k (le_trans hjB (le_of_lt hjk)))
          hbc.ne hbc
      have hiA : i.val < lA.length := lt_trans hij hjA
      have hdeg := hA_deg i j hij hjA
      have hsub : G.neighborSet (σ j) ⊆ G.neighborSet (σ i) := by
        rcases hnest.2.2.2.2 (σ i) (hmemA_of_lt i hiA) (σ j) (hmemA_of_lt j hjA) with h12 | h21
        · have hsubf : G.neighborFinset (σ i) ⊆ G.neighborFinset (σ j) := fun w hw ↦
            (SimpleGraph.mem_neighborFinset G _ _).mpr
              (h12 ((SimpleGraph.mem_neighborFinset G _ _).mp hw))
          have heq := Finset.eq_of_subset_of_card_le hsubf (by
            simpa [G.card_neighborFinset_eq_degree] using hdeg)
          intro w hw
          exact (SimpleGraph.mem_neighborFinset G _ _).mp
            (heq ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hw)
        · exact h21
      exact hnik (hsub hbc)
  · rintro ⟨σ, hL, hR⟩
    rw [avoidsBipChainLeft_iff] at hL
    rw [avoidsBipChainRight_iff] at hR
    let A : Set V := {v | ∃ j : Fin (Fintype.card V), σ.symm v < j ∧ G.Adj v (σ j)}
    let B : Set V := Aᶜ
    refine (isBipartiteChain_iff_exists_isNestedBipartition G).mpr ⟨A, B, ?_⟩
    have hIA : G.IsIndepSet A := by
      intro u hu v hv huv hadj
      rcases lt_trichotomy (σ.symm u) (σ.symm v) with hlt | heq | hgt
      · obtain ⟨k, hvk, hvk_adj⟩ := hv
        exact hL hlt hvk (by simpa using hadj) (by simpa using hvk_adj)
      · exact huv (σ.symm.injective heq)
      · obtain ⟨k, huk, huk_adj⟩ := hu
        exact hL hgt huk (by simpa using hadj.symm) (by simpa using huk_adj)
    have hIB : G.IsIndepSet B := by
      intro u hu v hv huv hadj
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, A] at hu hv
      rcases lt_trichotomy (σ.symm u) (σ.symm v) with hlt | heq | hgt
      · exact hu ⟨σ.symm v, hlt, by simpa using hadj⟩
      · exact huv (σ.symm.injective heq)
      · exact hv ⟨σ.symm u, hgt, by simpa using hadj.symm⟩
    refine ⟨disjoint_compl_right, Set.union_compl_self A, hIA, hIB, fun a₁ ha₁ a₂ ha₂ ↦ ?_⟩
    have hstep : ∀ u ∈ A, ∀ v ∈ A, σ.symm u < σ.symm v →
        G.neighborSet v ⊆ G.neighborSet u := by
      intro u hu v hv huv w hw
      have hvw : σ.symm v < σ.symm w := by
        rcases lt_trichotomy (σ.symm v) (σ.symm w) with hlt | heq | hgt
        · exact hlt
        · exact (hw.ne (σ.symm.injective heq)).elim
        · have hwA : w ∈ A := ⟨σ.symm v, hgt, by simpa using hw.symm⟩
          exact (hIA hv hwA hw.ne hw).elim
      have hadj_vw : G.Adj (σ (σ.symm v)) (σ (σ.symm w)) := by simpa using hw
      have huv_ne : u ≠ v := fun h ↦ ne_of_lt huv (congrArg σ.symm h)
      have hnuv : ¬ G.Adj (σ (σ.symm u)) (σ (σ.symm v)) := by
        simpa using hIA hu hv huv_ne
      by_contra hnuw
      have hnuw' : ¬ G.Adj (σ (σ.symm u)) (σ (σ.symm w)) := by simpa using hnuw
      exact hR huv hvw hnuv hnuw' hadj_vw
    rcases lt_trichotomy (σ.symm a₁) (σ.symm a₂) with hlt | heq | hgt
    · exact Or.inr (hstep a₁ ha₁ a₂ ha₂ hlt)
    · rw [σ.symm.injective heq]; exact Or.inl Set.Subset.rfl
    · exact Or.inl (hstep a₂ ha₂ a₁ ha₁ hgt)

/-- **Claim 1** (`\label{consecutifs}`, `main.tex:284-297`): if `G` is a finite bipartite chain
graph and `τ` is a `minBFS` ordering of `Gᶜ`, then there exists a nested bipartition `(A, B)` of
`G` in which all vertices of `A` precede all vertices of `B` in `τ` (in particular, both `A` and
`B` are consecutive blocks in `τ`). -/
theorem exists_bipartition_consecutive_of_minBFS_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel Gᶜ.Adj]
    (hBC : IsBipartiteChain G) {τ : Fin (Fintype.card V) ≃ V} (hτ : IsMinBFSOrdering Gᶜ τ) :
    ∃ A B : Set V, IsNestedBipartition G A B ∧
      ∀ i j : Fin (Fintype.card V), τ i ∈ B → τ j ∈ A → j < i := by
  classical
  by_cases hedge : ∃ u v : V, G.Adj u v
  · obtain ⟨u₀, v₀, huv₀⟩ := hedge
    have : Nonempty V := ⟨u₀⟩
    obtain ⟨π, hπ, rfl⟩ := isMinBFSOrdering_iff.mp hτ
    have hπG : IsNonIncreasingDegree G π := (isNonDecreasingDegree_compl_iff G π).mp hπ
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    let z0 : Fin (Fintype.card V) := ⟨0, hpos⟩
    let vstart : V := bfsEquiv Gᶜ π z0
    have hvstart_max : ∀ w : V, G.degree w ≤ G.degree vstart := fun w ↦ by
      have hroot : π.symm vstart ≤ π.symm w := by
        have := bfsEquiv_root_priority Gᶜ π (i := z0) (j := (bfsEquiv Gᶜ π).symm w)
          (Nat.zero_le _) (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
        simpa [vstart] using this
      have h := hπG.antitone hroot
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    have hvstart_deg_pos : 1 ≤ G.degree vstart := by
      have h1 : 1 ≤ G.degree u₀ :=
        Finset.card_pos.mpr ⟨v₀, (SimpleGraph.mem_neighborFinset G u₀ v₀).mpr huv₀⟩
      exact le_trans h1 (hvstart_max u₀)
    let S : Finset (Finset V) :=
      Finset.univ.filter (fun Bf ↦
        vstart ∉ Bf ∧ IsNestedBipartition G ((Bf : Set V)ᶜ) (Bf : Set V))
    have hS : S.Nonempty := by
      obtain ⟨A₀, B₀, hnest₀⟩ := (isBipartiteChain_iff_exists_isNestedBipartition G).mp hBC
      rcases Set.eq_univ_iff_forall.mp hnest₀.2.1 vstart with hvA | hvB
      · refine ⟨B₀.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · simp [Set.disjoint_left.mp hnest₀.1 hvA]
        · have hcompl : ((B₀.toFinset : Set V)ᶜ) = A₀ := by
            ext x; simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_toFinset]
            exact ⟨fun hx ↦ (Set.eq_univ_iff_forall.mp hnest₀.2.1 x).resolve_right hx,
              fun hx ↦ Set.disjoint_left.mp hnest₀.1 hx⟩
          rw [hcompl, Set.coe_toFinset]
          exact hnest₀
      · refine ⟨A₀.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · simp [Set.disjoint_right.mp hnest₀.1 hvB]
        · have hcompl : ((A₀.toFinset : Set V)ᶜ) = B₀ := by
            ext x; simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_toFinset]
            exact ⟨fun hx ↦ (Set.eq_univ_iff_forall.mp hnest₀.2.1 x).resolve_left hx,
              fun hx ↦ Set.disjoint_right.mp hnest₀.1 hx⟩
          rw [hcompl, Set.coe_toFinset]
          exact ⟨hnest₀.1.symm, by rw [Set.union_comm]; exact hnest₀.2.1,
            hnest₀.2.2.2.1, hnest₀.2.2.1, hnest₀.nested_right⟩
    obtain ⟨Bf, hBf_mem, hBf_max⟩ := Finset.exists_max_image S Finset.card hS
    obtain ⟨hvstart_nB, hnest⟩ := (Finset.mem_filter.mp hBf_mem).2
    let A : Set V := (Bf : Set V)ᶜ
    let B : Set V := (Bf : Set V)
    have hvstart_A : vstart ∈ A := by simpa [A] using hvstart_nB
    have hA_deg_pos : ∀ a ∈ A, 1 ≤ G.degree a := by
      intro a ha
      by_contra h0
      have hdeg0 : G.degree a = 0 := by omega
      have hane : a ≠ vstart := fun h ↦ by subst h; omega
      have ha_nB : a ∉ Bf := ha
      let Bf' := insert a Bf
      have ha_nadj : ∀ w, ¬ G.Adj a w := fun w haw ↦ by
        have : 1 ≤ G.degree a :=
          Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G a w).mpr haw⟩
        omega
      have hnest' : IsNestedBipartition G ((Bf' : Set V)ᶜ) (Bf' : Set V) := by
        refine ⟨disjoint_compl_left, Set.compl_union_self _, ?_, ?_, ?_⟩
        · exact hnest.2.2.1.mono fun x hx ↦ by
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, not_or, Bf'] at hx
            exact hx.2
        · intro x hx y hy hxy hadj
          simp only [Finset.mem_coe, Finset.mem_insert, Bf'] at hx hy
          rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
          · exact hxy rfl
          · exact ha_nadj y hadj
          · exact ha_nadj x hadj.symm
          · exact hnest.2.2.2.1 hxB hyB hxy hadj
        · intro a₁ ha₁ a₂ ha₂
          have ha₁' : a₁ ∈ A := fun h ↦ ha₁ (Finset.mem_insert_of_mem h)
          have ha₂' : a₂ ∈ A := fun h ↦ ha₂ (Finset.mem_insert_of_mem h)
          exact hnest.2.2.2.2 a₁ ha₁' a₂ ha₂'
      have hmem' : Bf' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [Bf', hane.symm, hvstart_nB], hnest'⟩
      have hle := hBf_max Bf' hmem'
      rw [Finset.card_insert_of_notMem ha_nB] at hle
      omega
    have hA_sub_vstart : ∀ a ∈ A, G.neighborSet a ⊆ G.neighborSet vstart := by
      intro a ha
      rcases hnest.2.2.2.2 a ha vstart hvstart_A with h12 | h21
      · exact h12
      · have hsubf : G.neighborFinset vstart ⊆ G.neighborFinset a := fun w hw ↦
          (SimpleGraph.mem_neighborFinset G _ _).mpr
            (h21 ((SimpleGraph.mem_neighborFinset G _ _).mp hw))
        have heq := Finset.eq_of_subset_of_card_le hsubf (by
          simpa [G.card_neighborFinset_eq_degree] using hvstart_max a)
        intro w hw
        exact (SimpleGraph.mem_neighborFinset G _ _).mp
          (heq ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hw)
    have hB_compl_deg0 : ∀ b ∈ B, Gᶜ.Adj vstart b → G.degree b = 0 := by
      intro b hb hcvb
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases Set.eq_univ_iff_forall.mp hnest.2.1 w with hwA | hwB
      · exact hcvb.2 (hA_sub_vstart w hwA hw.symm)
      · exact hnest.2.2.2.1 hb hwB hw.ne hw
    refine ⟨A, B, hnest, fun i j hiB hjA ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hij
    · subst heq
      exact Set.disjoint_left.mp hnest.1 hjA hiB
    · have hi0 : z0 < i := by
        rcases eq_or_lt_of_le (show z0 ≤ i from Nat.zero_le i.val) with heq | hlt
        · rw [← heq] at hiB
          exact (Set.disjoint_left.mp hnest.1 hvstart_A hiB).elim
        · exact hlt
      have h0j_adj : Gᶜ.Adj (bfsEquiv Gᶜ π z0) (bfsEquiv Gᶜ π j) :=
        ⟨(bfsEquiv Gᶜ π).injective.ne (ne_of_lt (lt_trans hi0 hij)),
          fun hadj ↦ hnest.2.2.1 hvstart_A hjA hadj.ne hadj⟩
      by_cases h0i_adj : Gᶜ.Adj (bfsEquiv Gᶜ π z0) (bfsEquiv Gᶜ π i)
      · have htie := bfsEquiv_tiebreak Gᶜ π hi0 hij h0i_adj h0j_adj
          (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
          (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
        have hle : G.degree (bfsEquiv Gᶜ π j) ≤ G.degree (bfsEquiv Gᶜ π i) := by
          have h := hπG.antitone (le_of_lt htie)
          rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
        have hi0deg := hB_compl_deg0 _ hiB h0i_adj
        have hjpos := hA_deg_pos _ hjA
        omega
      · obtain ⟨d, hd0, _⟩ := bfsEquiv_fourPoint Gᶜ π hi0 hij h0j_adj h0i_adj
        exact Nat.not_lt_zero d.val hd0
  · push Not at hedge
    refine ⟨Set.univ, ∅, ?_, fun _ _ hiB _ ↦ hiB.elim⟩
    refine ⟨Set.disjoint_empty _, Set.union_empty _, ?_, ?_, ?_⟩
    · intro u _ v _ _ hadj; exact hedge u v hadj
    · simp
    · intro a₁ _ a₂ _; left; intro w hw; exact (hedge a₁ w hw).elim

/-- **Claim 2** (`\label{simpli}`, `main.tex:305-322`): if `G` is a finite bipartite chain graph
and `τ` is a `minBFS` ordering of `Gᶜ`, then `τ` is a simplicial elimination scheme (perfect
elimination ordering) of `Gᶜ`. -/
theorem isPerfectElimination_compl_of_minBFS_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel Gᶜ.Adj]
    (hBC : IsBipartiteChain G) {τ : Fin (Fintype.card V) ≃ V} (hτ : IsMinBFSOrdering Gᶜ τ) :
    Gᶜ.IsPerfectElimination τ := by
  classical
  rw [← avoidsBipChainRight_iff_isPerfectElimination_compl, avoidsBipChainRight_iff]
  obtain ⟨A, B, hnest, hAB⟩ := exists_bipartition_consecutive_of_minBFS_compl G hBC hτ
  obtain ⟨π, hπ, rfl⟩ := isMinBFSOrdering_iff.mp hτ
  have hπG : IsNonIncreasingDegree G π := (isNonDecreasingDegree_compl_iff G π).mp hπ
  intro i j k hij hjk _ hnik hbc
  have hjA : bfsEquiv Gᶜ π j ∈ A := by
    by_contra hjB
    have hjB' : bfsEquiv Gᶜ π j ∈ B := (Set.eq_univ_iff_forall.mp hnest.2.1 _).resolve_left hjB
    rcases Set.eq_univ_iff_forall.mp hnest.2.1 (bfsEquiv Gᶜ π k) with hkA | hkB
    · exact not_lt_of_gt hjk (hAB j k hjB' hkA)
    · exact hnest.2.2.2.1 hjB' hkB hbc.ne hbc
  have hiA : bfsEquiv Gᶜ π i ∈ A := by
    by_contra hiB
    have hiB' : bfsEquiv Gᶜ π i ∈ B := (Set.eq_univ_iff_forall.mp hnest.2.1 _).resolve_left hiB
    exact not_lt_of_gt hij (hAB i j hiB' hjA)
  have hpos : 0 < Fintype.card V := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let z0 : Fin (Fintype.card V) := ⟨0, hpos⟩
  have hdeg_le : G.degree (bfsEquiv Gᶜ π j) ≤ G.degree (bfsEquiv Gᶜ π i) := by
    rcases eq_or_lt_of_le (show z0 ≤ i from Nat.zero_le i.val) with heq | hi0
    · have hroot : π.symm (bfsEquiv Gᶜ π i) ≤ π.symm (bfsEquiv Gᶜ π j) :=
        bfsEquiv_root_priority Gᶜ π (le_of_lt hij) (fun d hd ↦ by
          rw [← heq] at hd
          exact (Nat.not_lt_zero d.val hd).elim)
      have h := hπG.antitone hroot
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    · have h0A : bfsEquiv Gᶜ π z0 ∈ A := by
        by_contra h0B
        have h0B' : bfsEquiv Gᶜ π z0 ∈ B :=
          (Set.eq_univ_iff_forall.mp hnest.2.1 _).resolve_left h0B
        exact not_lt_of_gt hi0 (hAB z0 i h0B' hiA)
      have h0i : Gᶜ.Adj (bfsEquiv Gᶜ π z0) (bfsEquiv Gᶜ π i) :=
        ⟨(bfsEquiv Gᶜ π).injective.ne (ne_of_lt hi0),
          fun h ↦ hnest.2.2.1 h0A hiA h.ne h⟩
      have h0j : Gᶜ.Adj (bfsEquiv Gᶜ π z0) (bfsEquiv Gᶜ π j) :=
        ⟨(bfsEquiv Gᶜ π).injective.ne (ne_of_lt (lt_trans hi0 hij)),
          fun h ↦ hnest.2.2.1 h0A hjA h.ne h⟩
      have htie := bfsEquiv_tiebreak Gᶜ π hi0 hij h0i h0j
        (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
        (fun d hd ↦ (Nat.not_lt_zero d.val hd).elim)
      have h := hπG.antitone (le_of_lt htie)
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  have hsub : G.neighborSet (bfsEquiv Gᶜ π j) ⊆ G.neighborSet (bfsEquiv Gᶜ π i) := by
    rcases hnest.2.2.2.2 _ hiA _ hjA with h12 | h21
    · have hsubf : G.neighborFinset (bfsEquiv Gᶜ π i) ⊆ G.neighborFinset (bfsEquiv Gᶜ π j) :=
        fun w hw ↦ (SimpleGraph.mem_neighborFinset G _ _).mpr
          (h12 ((SimpleGraph.mem_neighborFinset G _ _).mp hw))
      have heq := Finset.eq_of_subset_of_card_le hsubf (by
        simpa [G.card_neighborFinset_eq_degree] using hdeg_le)
      intro w hw
      exact (SimpleGraph.mem_neighborFinset G _ _).mp
        (heq ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hw)
    · exact h21
  exact hnik (hsub hbc)

/-- **Theorem 1** (`\label{bipchainprop}`, `main.tex:269-327`): let `τ` be any `minBFS` ordering
of `Gᶜ`. Then `τ` avoids the two forbidden patterns of Figure 3 iff `G` is a bipartite chain
graph. -/
theorem isBipartiteChain_iff_minBFS_compl_avoids [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel Gᶜ.Adj]
    {τ : Fin (Fintype.card V) ≃ V} (hτ : IsMinBFSOrdering Gᶜ τ) :
    (AvoidsBipChainLeft G τ ∧ AvoidsBipChainRight G τ) ↔ IsBipartiteChain G := by
  constructor
  · intro h
    exact (isBipartiteChain_iff_exists_avoidsBipChainPatterns G).mpr ⟨τ, h⟩
  · intro hBC
    refine ⟨?_, avoidsBipChainRight_iff_isPerfectElimination_compl.mpr
      (isPerfectElimination_compl_of_minBFS_compl G hBC hτ)⟩
    obtain ⟨A, B, hnest, hAB⟩ := exists_bipartition_consecutive_of_minBFS_compl G hBC hτ
    rw [avoidsBipChainLeft_iff]
    intro i j k hij hjk hab hbc
    rcases Set.eq_univ_iff_forall.mp hnest.2.1 (τ j) with hjA | hjB
    · rcases Set.eq_univ_iff_forall.mp hnest.2.1 (τ i) with hiA | hiB
      · exact hnest.2.2.1 hiA hjA hab.ne hab
      · exact not_lt_of_gt hij (hAB i j hiB hjA)
    · rcases Set.eq_univ_iff_forall.mp hnest.2.1 (τ k) with hkA | hkB
      · exact not_lt_of_gt hjk (hAB j k hjB hkA)
      · exact hnest.2.2.2.1 hjB hkB hbc.ne hbc

end BipartiteChain

section Witnesses

/-- Non-vacuity witness for **Theorem 1** (`\label{bipchainprop}`): the 6-vertex bipartite chain
graph of Figure 4 (`\label{2-chainG}`, `main.tex:328-379`), with `A = {0, 1, 2}` (`a, b, c`) and
`B = {3, 4, 5}` (`1, 2, 3`) and edges `0~{3,4,5}, 1~{4,5}, 2~{5}`. -/
@[expose] def figure4BipChainGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 3 ∧ 3 ≤ v.val ∧ u.val + 3 ≤ v.val) ∨
    (v.val < 3 ∧ 3 ≤ u.val ∧ v.val + 3 ≤ u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance instDecidableRelFigure4BipChainGraph : DecidableRel figure4BipChainGraph.Adj := by
  intro u v
  change Decidable ((u.val < 3 ∧ 3 ≤ v.val ∧ u.val + 3 ≤ v.val) ∨
    (v.val < 3 ∧ 3 ≤ u.val ∧ v.val + 3 ≤ u.val))
  infer_instance

/-- The 6-vertex graph of Figure 4 is a bipartite chain graph and admits a `minBFS` ordering of
its complement avoiding both patterns of Figure 3. -/
theorem witness_figure4_bipartiteChain :
    IsBipartiteChain figure4BipChainGraph ∧
      ∃ τ : Fin (Fintype.card (Fin 6)) ≃ Fin 6,
        IsMinBFSOrdering figure4BipChainGraphᶜ τ ∧
        AvoidsBipChainLeft figure4BipChainGraph τ ∧
        AvoidsBipChainRight figure4BipChainGraph τ := by
  have hBC : IsBipartiteChain figure4BipChainGraph := by
    rw [isBipartiteChain_iff_exists_isNestedBipartition]
    refine ⟨{v : Fin 6 | v.val < 3}, {v : Fin 6 | 3 ≤ v.val}, ?_, ?_, ?_, ?_, ?_⟩
    · exact Set.disjoint_left.mpr fun v h1 h2 ↦ by simp at h1 h2; omega
    · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    · intro u hu v hv _ huv; simp only [Set.mem_ofPred_eq] at hu hv; rcases huv with h | h <;> omega
    · intro u hu v hv _ huv; simp only [Set.mem_ofPred_eq] at hu hv; rcases huv with h | h <;> omega
    · intro a₁ ha₁ a₂ ha₂
      simp only [Set.mem_ofPred_eq] at ha₁ ha₂
      by_cases h : a₁.val ≤ a₂.val
      · right; intro w hw; rcases hw with ⟨_, h1, h2⟩ | ⟨_, _, _⟩
        · exact Or.inl ⟨ha₁, h1, by omega⟩
        · omega
      · left; intro w hw; rcases hw with ⟨_, h1, h2⟩ | ⟨_, _, _⟩
        · exact Or.inl ⟨ha₂, h1, by omega⟩
        · omega
  obtain ⟨π, hπ⟩ := exists_isNonDecreasingDegree figure4BipChainGraphᶜ
  let τ := bfsEquiv figure4BipChainGraphᶜ π
  have hτ : IsMinBFSOrdering figure4BipChainGraphᶜ τ := isMinBFSOrdering_iff.mpr ⟨π, hπ, rfl⟩
  exact ⟨hBC, τ, hτ, (isBipartiteChain_iff_minBFS_compl_avoids figure4BipChainGraph hτ).mpr hBC⟩

end Witnesses

end Papers.arxiv_2605_02387
