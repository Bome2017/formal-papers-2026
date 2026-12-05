module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Baligacs, Bartłomiej Bosek, Paweł
   Putra, Marek Sokołowski, Anna Zych-Pawlewicz, "A tight lower bound for malicious online
   bipartite matching with limited recourse budget", arXiv:2608.22524,
   https://arxiv.org/abs/2608.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22524.HighGirthGraph
public import Papers.arxiv_2608_22524.IncidenceLowerBound
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight `Ω(n log² n)` Lower Bound for Malicious Online Bipartite Matching (Theorem 1)

This module combines Propositions 2 and 3 (`prop:matching_instance` and `prop:construction_G`) of
Baligács, Bosek, Putra, Sokołowski, and Zych-Pawlewicz (`arXiv:2608.22524`) to prove the main
result (Theorem 1 / `thm:lowerbound`) together with the subcubic degree remark:

## Main results

- `incidenceBipartiteGraph_subcubic`: for any Hamiltonian graph `G` whose chord set forms a
  matching, the bipartite incidence graph `incidenceBipartiteGraph G H` is subcubic (max degree 3).
- `thm_lowerbound_subcubic`: for infinitely many `n`, there exists a subcubic instance of
  Malicious Online Bipartite Matching with Recourse on `n` servers and `n` clients on which every
  valid execution incurs total recourse at least `c * n * (log₂ n)²`.
- `thm_lowerbound`: Theorem 1 (`thm:lowerbound`) on `Fin n` servers and `Fin n` clients.
- `thm_lowerbound_algorithms`: direct formulation quantifying over all `MaliciousAlgorithm`s.
-/

public section

namespace Papers.arxiv_2608_22524

open Finset SimpleGraph
open scoped symmDiff

/-! ### Relabeling instances along vertex bijections -/

private theorem card_symmDiff_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (A B : Finset α) :
    (A.image f ∆ B.image f).card = (A ∆ B).card := by
  have heq : A.image f ∆ B.image f = (A ∆ B).image f := by
    ext y
    simp only [Finset.mem_symmDiff, Finset.mem_image]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, hnb⟩ | ⟨⟨b, hb, rfl⟩, hna⟩)
      · exact ⟨a, Or.inl ⟨ha, fun hb ↦ hnb ⟨a, hb, rfl⟩⟩, rfl⟩
      · exact ⟨b, Or.inr ⟨hb, fun ha ↦ hna ⟨b, ha, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩, rfl⟩
      · left; exact ⟨⟨x, hxA, rfl⟩, fun ⟨y, hyB, hyx⟩ ↦ hxB (hf hyx ▸ hyB)⟩
      · right; exact ⟨⟨x, hxB, rfl⟩, fun ⟨y, hyA, hyx⟩ ↦ hxA (hf hyx ▸ hyA)⟩
  rw [heq, Finset.card_image_of_injective _ hf]

/-- Transport a `MaliciousInstance S C` along bijections `eS : S ≃ S'` and `eC : C ≃ C'`. -/
private def relabelInstance {S C S' C' : Type*}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    [Fintype S'] [Fintype C'] [DecidableEq S'] [DecidableEq C']
    (inst : MaliciousInstance S C) (eS : S ≃ S') (eC : C ≃ C') :
    MaliciousInstance S' C' := by
  let B' : BipartiteGraph S' C' := ⟨fun s' c' ↦ inst.graph.adj (eS.symm s') (eC.symm c')⟩
  have hcard : Fintype.card C' = Fintype.card C := Fintype.card_congr eC.symm
  let tEquiv : Fin (Fintype.card C') ≃ Fin (Fintype.card C) := finCongr hcard
  let order' : Fin (Fintype.card C') ≃ C' := tEquiv.trans (inst.order.trans eC)
  let fPair : S × C ≃ S' × C' := Equiv.prodCongr eS eC
  have hrev : ∀ (k : ℕ) (c' : C'),
      c' ∈ revealedClients order' k ↔ eC.symm c' ∈ revealedClients inst.order k := by
    intro k c'
    rw [mem_revealedClients, mem_revealedClients]
    have hsym : (order'.symm c').val = (inst.order.symm (eC.symm c')).val := by
      dsimp only [order', tEquiv, Equiv.symm_trans_apply]
      rfl
    rw [hsym]
  have hmatch_iff : ∀ (k : ℕ) (M : Finset (S × C)),
      IsMatching (prefixGraph inst.graph inst.order k) M ↔
        IsMatching (prefixGraph B' order' k) (M.image fPair) := by
    intro k M
    constructor
    · intro hM
      refine IsMatching.mk (fun p' hp' ↦ ?_) (fun p₁ h₁ p₂ h₂ hfst ↦ ?_)
        (fun p₁ h₁ p₂ h₂ hsnd ↦ ?_)
      · rcases Finset.mem_image.mp hp' with ⟨⟨s, c⟩, hsc, rfl⟩
        have hadj := hM.adj_of_mem_pair hsc
        rw [prefixGraph_eq_restrictClients, BipartiteGraph.restrictClients_adj] at hadj ⊢
        refine ⟨(hrev k (eC c)).mpr (by simpa using hadj.1), ?_⟩
        simpa [B', fPair] using hadj.2
      · rcases Finset.mem_image.mp h₁ with ⟨⟨s₁, c₁⟩, h1, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨⟨s₂, c₂⟩, h2, rfl⟩
        have hs : s₁ = s₂ := eS.injective hfst
        have hc := hM.eq_right_of_fst_eq h1 h2 hs
        exact congrArg eC hc
      · rcases Finset.mem_image.mp h₁ with ⟨⟨s₁, c₁⟩, h1, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨⟨s₂, c₂⟩, h2, rfl⟩
        have hc : c₁ = c₂ := eC.injective hsnd
        have hs := hM.eq_left_of_snd_eq h1 h2 hc
        exact congrArg eS hs
    · intro hM'
      refine IsMatching.mk (fun p hp ↦ ?_) (fun p₁ h₁ p₂ h₂ hfst ↦ ?_)
        (fun p₁ h₁ p₂ h₂ hsnd ↦ ?_)
      · have hadj := hM'.adj_of_mem_pair (Finset.mem_image_of_mem fPair hp)
        rw [prefixGraph_eq_restrictClients, BipartiteGraph.restrictClients_adj] at hadj ⊢
        have h1 := (hrev k (eC p.2)).mp hadj.1
        simpa [B', fPair] using And.intro h1 hadj.2
      · have h := hM'.eq_right_of_fst_eq (Finset.mem_image_of_mem fPair h₁)
          (Finset.mem_image_of_mem fPair h₂) (congrArg eS hfst)
        exact eC.injective h
      · have h := hM'.eq_left_of_snd_eq (Finset.mem_image_of_mem fPair h₁)
          (Finset.mem_image_of_mem fPair h₂) (congrArg eC hsnd)
        exact eS.injective h
  have hmax_iff : ∀ (k : ℕ) (M : Finset (S × C)),
      IsMaxMatching (prefixGraph inst.graph inst.order k) M ↔
        IsMaxMatching (prefixGraph B' order' k) (M.image fPair) := by
    intro k M
    constructor
    · intro hM
      refine IsMaxMatching.mk ((hmatch_iff k M).mp hM.isMatching) fun M' hM' ↦ ?_
      let M₀ : Finset (S × C) := M'.image fPair.symm
      have hM₀_img : M₀.image fPair = M' := by
        ext x; simp only [M₀, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨fPair.symm x, ⟨x, hx, rfl⟩, by simp⟩
      have hM₀_match : IsMatching (prefixGraph inst.graph inst.order k) M₀ :=
        (hmatch_iff k M₀).mpr (hM₀_img ▸ hM')
      calc
        M'.card = M₀.card := (Finset.card_image_of_injective M' fPair.symm.injective).symm
        _ ≤ M.card := hM.card_le hM₀_match
        _ = (M.image fPair).card := (Finset.card_image_of_injective M fPair.injective).symm
    · intro hM'
      refine IsMaxMatching.mk ((hmatch_iff k M).mpr hM'.isMatching) fun M₁ hM₁ ↦ ?_
      calc
        M₁.card = (M₁.image fPair).card := (Finset.card_image_of_injective M₁ fPair.injective).symm
        _ ≤ (M.image fPair).card := hM'.card_le ((hmatch_iff k M₁).mp hM₁)
        _ = M.card := Finset.card_image_of_injective M fPair.injective
  refine
    { graph := B'
      order := order'
      presented := fun t ↦ (inst.presented (tEquiv t)).image fPair
      presented_isMax := fun t ↦ by
        have hval : (tEquiv t).val = t.val := rfl
        have h := inst.presented_isMax (tEquiv t)
        rw [hval] at h
        exact (hmax_iff t.val _).mp h }

private theorem relabelInstance_totalRecourse_eq {S C S' C' : Type*}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    [Fintype S'] [Fintype C'] [DecidableEq S'] [DecidableEq C']
    (inst : MaliciousInstance S C) (eS : S ≃ S') (eC : C ≃ C')
    (exec' : ValidExecution (relabelInstance inst eS eC)) :
    ∃ exec : ValidExecution inst,
      inst.totalRecourse exec = (relabelInstance inst eS eC).totalRecourse exec' := by
  let fPair : S × C ≃ S' × C' := Equiv.prodCongr eS eC
  have hcard : Fintype.card C' = Fintype.card C := Fintype.card_congr eC.symm
  let tEquiv : Fin (Fintype.card C') ≃ Fin (Fintype.card C) := finCongr hcard
  let inst' := relabelInstance inst eS eC
  let chosen : Fin (Fintype.card C) → Finset (S × C) := fun t ↦
    (exec'.chosen (tEquiv.symm t)).image fPair.symm
  have hrev : ∀ (k : ℕ) (c' : C'),
      c' ∈ revealedClients inst'.order k ↔ eC.symm c' ∈ revealedClients inst.order k := by
    intro k c'
    rw [mem_revealedClients, mem_revealedClients]
    have hsym : (inst'.order.symm c').val = (inst.order.symm (eC.symm c')).val := rfl
    rw [hsym]
  have hmatch_iff : ∀ (k : ℕ) (M : Finset (S × C)),
      IsMatching (prefixGraph inst.graph inst.order k) M ↔
        IsMatching (prefixGraph inst'.graph inst'.order k) (M.image fPair) := by
    intro k M
    constructor
    · intro hM
      refine IsMatching.mk (fun p' hp' ↦ ?_) (fun p₁ h₁ p₂ h₂ hfst ↦ ?_)
        (fun p₁ h₁ p₂ h₂ hsnd ↦ ?_)
      · rcases Finset.mem_image.mp hp' with ⟨⟨s, c⟩, hsc, rfl⟩
        have hadj := hM.adj_of_mem_pair hsc
        rw [prefixGraph_eq_restrictClients, BipartiteGraph.restrictClients_adj] at hadj ⊢
        refine ⟨(hrev k (eC c)).mpr (by simpa using hadj.1), ?_⟩
        simpa [inst', relabelInstance, fPair] using hadj.2
      · rcases Finset.mem_image.mp h₁ with ⟨⟨s₁, c₁⟩, h1, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨⟨s₂, c₂⟩, h2, rfl⟩
        exact congrArg eC (hM.eq_right_of_fst_eq h1 h2 (eS.injective hfst))
      · rcases Finset.mem_image.mp h₁ with ⟨⟨s₁, c₁⟩, h1, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨⟨s₂, c₂⟩, h2, rfl⟩
        exact congrArg eS (hM.eq_left_of_snd_eq h1 h2 (eC.injective hsnd))
    · intro hM'
      refine IsMatching.mk (fun p hp ↦ ?_) (fun p₁ h₁ p₂ h₂ hfst ↦ ?_)
        (fun p₁ h₁ p₂ h₂ hsnd ↦ ?_)
      · have hadj := hM'.adj_of_mem_pair (Finset.mem_image_of_mem fPair hp)
        rw [prefixGraph_eq_restrictClients, BipartiteGraph.restrictClients_adj] at hadj ⊢
        have h1 := (hrev k (eC p.2)).mp hadj.1
        simpa [inst', relabelInstance, fPair] using And.intro h1 hadj.2
      · exact eC.injective (hM'.eq_right_of_fst_eq (Finset.mem_image_of_mem fPair h₁)
          (Finset.mem_image_of_mem fPair h₂) (congrArg eS hfst))
      · exact eS.injective (hM'.eq_left_of_snd_eq (Finset.mem_image_of_mem fPair h₁)
          (Finset.mem_image_of_mem fPair h₂) (congrArg eC hsnd))
  have himg_cancel : ∀ M' : Finset (S' × C'), (M'.image fPair.symm).image fPair = M' := by
    intro M'; ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
    · intro hx; exact ⟨fPair.symm x, ⟨x, hx, rfl⟩, by simp⟩
  let exec : ValidExecution inst :=
    { chosen := chosen
      chosen_isMax := fun t ↦ by
        have hval : (tEquiv.symm t).val = t.val := rfl
        have hmax' := exec'.chosen_isMax (tEquiv.symm t)
        rw [hval] at hmax'
        refine IsMaxMatching.mk ((hmatch_iff (t.val + 1) _).mpr ?_) fun M₁ hM₁ ↦ ?_
        · rw [himg_cancel]; exact hmax'.isMatching
        · calc
            M₁.card = (M₁.image fPair).card :=
              (Finset.card_image_of_injective M₁ fPair.injective).symm
            _ ≤ (exec'.chosen (tEquiv.symm t)).card :=
              hmax'.card_le ((hmatch_iff (t.val + 1) M₁).mp hM₁)
            _ = (chosen t).card :=
              (Finset.card_image_of_injective _ fPair.symm.injective).symm }
  refine ⟨exec, ?_⟩
  rw [MaliciousInstance.totalRecourse_eq, MaliciousInstance.totalRecourse_eq]
  rw [← Equiv.sum_comp tEquiv.symm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [MaliciousInstance.stepRecourse_eq, MaliciousInstance.stepRecourse_eq]
  have hpres_eq : inst'.presented (tEquiv.symm t) = (inst.presented t).image fPair := by
    simp [inst', relabelInstance, fPair, tEquiv]
  rw [hpres_eq]
  have hmatch_eq : exec'.chosen (tEquiv.symm t) = (exec.chosen t).image fPair :=
    (himg_cancel _).symm
  rw [hmatch_eq]
  exact (card_symmDiff_image fPair.injective (inst.presented t) (exec.chosen t)).symm

private def relabelInstanceGraphIso {S C S' C' : Type*}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    [Fintype S'] [Fintype C'] [DecidableEq S'] [DecidableEq C']
    (inst : MaliciousInstance S C) (eS : S ≃ S') (eC : C ≃ C') :
    inst.graph.toSimpleGraph ≃g (relabelInstance inst eS eC).graph.toSimpleGraph where
  toEquiv := Equiv.sumCongr eS eC
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [relabelInstance]

/-! ### Subcubicity of the incidence bipartite graph -/

/-- Whenever `G` has a Hamiltonian cycle `H` whose chords `chordFinset G H` form a matching,
the constructed bipartite graph `incidenceBipartiteGraph G H` is subcubic (every vertex has
degree at most `3`). -/
theorem incidenceBipartiteGraph_subcubic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {H : G.Walk a a}
    (hH : H.IsHamiltonianCycle)
    (hmatch : IsEdgeMatching (chordFinset G H : Set (Sym2 V))) :
    ∀ x : G.edgeFinset ⊕ (V ⊕ chordFinset G H),
      have := Classical.decRel (incidenceBipartiteGraph G H).toSimpleGraph.Adj
      (incidenceBipartiteGraph G H).toSimpleGraph.degree x ≤ 3 := by
  classical
  let B := incidenceBipartiteGraph G H
  let BG := B.toSimpleGraph
  intro x
  have hcongr : (have := Classical.decRel BG.Adj; BG.degree x) = BG.degree x := by congr 1
  change (have := Classical.decRel BG.Adj; BG.degree x) ≤ 3
  rw [hcongr, ← SimpleGraph.card_neighborFinset_eq_degree]
  cases x with
  | inl s =>
    let Vnbr : Finset (G.edgeFinset ⊕ (V ⊕ chordFinset G H)) :=
      s.val.toFinset.image (fun v ↦ Sum.inr (Sum.inl v))
    let Cnbr : Finset (G.edgeFinset ⊕ (V ⊕ chordFinset G H)) :=
      if hs : s.val ∈ chordFinset G H then {Sum.inr (Sum.inr ⟨s.val, hs⟩)} else ∅
    have hsub : BG.neighborFinset (Sum.inl s) ⊆ Vnbr ∪ Cnbr := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | inl _ => simp [BG] at hy
      | inr c =>
        have hadj : B.adj s c := by simpa [BG] using hy
        cases c with
        | inl v =>
          rw [mem_union]; left
          have hvs : v ∈ s.val := (incidenceBipartiteGraph_adj_inl G H s v).mp hadj
          exact mem_image.mpr ⟨v, Sym2.mem_toFinset.mpr hvs, rfl⟩
        | inr d =>
          rw [mem_union]; right
          have hsd : s.val = d.val := (incidenceBipartiteGraph_adj_inr G H s d).mp hadj
          have hs_mem : s.val ∈ chordFinset G H := hsd ▸ d.property
          simp only [Cnbr, hs_mem, ↓reduceDIte, mem_singleton]
          congr 2
          exact Subtype.ext hsd.symm
    have hnd : ¬ s.val.IsDiag := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp s.2)
    have hV_card : Vnbr.card ≤ 2 := by
      calc
        Vnbr.card ≤ s.val.toFinset.card := Finset.card_image_le
        _ = 2 := Sym2.card_toFinset_of_not_isDiag s.val hnd
    have hC_card : Cnbr.card ≤ 1 := by
      dsimp only [Cnbr]; split_ifs <;> simp
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  | inr c =>
    cases c with
    | inl v =>
      obtain ⟨_, _, _, hedges⟩ := cycleNext_spec H hH
      let nxt := cycleNext H hH
      let Hnbr : Finset (G.edgeFinset ⊕ (V ⊕ chordFinset G H)) :=
        (BG.neighborFinset (Sum.inr (Sum.inl v))).filter fun y ↦
          match y with
          | Sum.inl s => s.val ∈ H.edges
          | Sum.inr _ => False
      let Dnbr : Finset (G.edgeFinset ⊕ (V ⊕ chordFinset G H)) :=
        (BG.neighborFinset (Sum.inr (Sum.inl v))).filter fun y ↦
          match y with
          | Sum.inl s => s.val ∈ chordFinset G H
          | Sum.inr _ => False
      have hsub : BG.neighborFinset (Sum.inr (Sum.inl v)) ⊆ Hnbr ∪ Dnbr := by
        intro y hy
        rw [mem_union]
        have hy' : BG.Adj (Sum.inr (Sum.inl v)) y := by
          rwa [SimpleGraph.mem_neighborFinset] at hy
        cases y with
        | inr _ => simp [BG] at hy'
        | inl s =>
          by_cases hHmem : s.val ∈ H.edges
          · left; exact mem_filter.mpr ⟨hy, hHmem⟩
          · right
            refine mem_filter.mpr ⟨hy, ?_⟩
            dsimp only
            rw [mem_chordFinset]
            exact ⟨SimpleGraph.mem_edgeFinset.mp s.2, hHmem⟩
      have hH_card : Hnbr.card ≤ 2 := by
        let f : G.edgeFinset ⊕ (V ⊕ chordFinset G H) → Sym2 V := fun y ↦
          match y with
          | Sum.inl s => s.val
          | Sum.inr _ => s(v, v)
        have hsub_img : Hnbr.image f ⊆ {s(v, nxt v), s(v, nxt.symm v)} := by
          intro e he
          rcases mem_image.mp he with ⟨y, hy, rfl⟩
          obtain ⟨hy_nbr, hy_H⟩ := mem_filter.mp hy
          cases y with
          | inr _ => simp at hy_H
          | inl s =>
            have hy_adj : BG.Adj (Sum.inr (Sum.inl v)) (Sum.inl s) := by
              rwa [SimpleGraph.mem_neighborFinset] at hy_nbr
            have hvs : v ∈ s.val := by simpa [BG, B] using hy_adj
            obtain ⟨w, hsw⟩ : ∃ w, s.val = s(v, w) := Sym2.mem_iff_exists.mp hvs
            dsimp only at hy_H
            rw [hsw] at hy_H
            rcases (hedges v w).mp hy_H with rfl | hprev
            · simp [f, hsw, nxt]
            · have hw : w = nxt.symm v := (Equiv.eq_symm_apply nxt).mpr hprev.symm
              simp [f, hsw, hw, nxt]
        have hinj : Set.InjOn f Hnbr := by
          intro y₁ hy₁ y₂ hy₂ heq
          obtain ⟨_, h1⟩ := mem_filter.mp hy₁
          obtain ⟨_, h2⟩ := mem_filter.mp hy₂
          cases y₁ with
          | inr _ => simp at h1
          | inl s₁ =>
            cases y₂ with
            | inr _ => simp at h2
            | inl s₂ =>
              exact congrArg Sum.inl (Subtype.ext heq)
        calc
          Hnbr.card = (Hnbr.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ({s(v, nxt v), s(v, nxt.symm v)} : Finset (Sym2 V)).card :=
            Finset.card_le_card hsub_img
          _ ≤ 2 := Finset.card_le_two
      have hD_card : Dnbr.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro y₁ hy₁ y₂ hy₂
        obtain ⟨hy₁_nbr, h1⟩ := mem_filter.mp hy₁
        obtain ⟨hy₂_nbr, h2⟩ := mem_filter.mp hy₂
        cases y₁ with
        | inr _ => simp at h1
        | inl s₁ =>
          cases y₂ with
          | inr _ => simp at h2
          | inl s₂ =>
            have h1_adj : BG.Adj (Sum.inr (Sum.inl v)) (Sum.inl s₁) := by
              rwa [SimpleGraph.mem_neighborFinset] at hy₁_nbr
            have h2_adj : BG.Adj (Sum.inr (Sum.inl v)) (Sum.inl s₂) := by
              rwa [SimpleGraph.mem_neighborFinset] at hy₂_nbr
            have hv₁ : v ∈ s₁.val := by simpa [BG, B] using h1_adj
            have hv₂ : v ∈ s₂.val := by simpa [BG, B] using h2_adj
            have heq := hmatch.eq_of_mem h1 h2 hv₁ hv₂
            exact congrArg Sum.inl (Subtype.ext heq)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    | inr d =>
      have hsub : BG.neighborFinset (Sum.inr (Sum.inr d)) ⊆ {Sum.inl (chordServer d)} := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        cases y with
        | inr _ => simp [BG] at hy
        | inl s =>
          have hsd : s.val = d.val := by simpa [BG, B] using hy
          rw [mem_singleton]
          exact congrArg Sum.inl (Subtype.ext (hsd.trans (chordServer_val d).symm))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega

/-! ### Helpers: degree preservation under relabeling and girth monotonicity -/

private theorem relabelInstance_degree_le {S₁ C₁ S₂ C₂ : Type*}
    [Fintype S₁] [Fintype C₁] [DecidableEq S₁] [DecidableEq C₁]
    [Fintype S₂] [Fintype C₂] [DecidableEq S₂] [DecidableEq C₂]
    (inst₀ : MaliciousInstance S₁ C₁) (eS : S₁ ≃ S₂) (eC : C₁ ≃ C₂)
    {k : ℕ}
    (hdeg : ∀ x : S₁ ⊕ C₁,
      have := Classical.decRel inst₀.graph.toSimpleGraph.Adj
      inst₀.graph.toSimpleGraph.degree x ≤ k) :
    ∀ v : S₂ ⊕ C₂,
      have := Classical.decRel (relabelInstance inst₀ eS eC).graph.toSimpleGraph.Adj
      (relabelInstance inst₀ eS eC).graph.toSimpleGraph.degree v ≤ k := by
  classical
  intro v
  let iso := relabelInstanceGraphIso inst₀ eS eC
  have h1 :
      (have := Classical.decRel (relabelInstance inst₀ eS eC).graph.toSimpleGraph.Adj;
        (relabelInstance inst₀ eS eC).graph.toSimpleGraph.degree v ≤ k) ↔
      (relabelInstance inst₀ eS eC).graph.toSimpleGraph.degree (iso (iso.symm v)) ≤ k := by
    rw [iso.apply_symm_apply]
  have h2 :
      (have := Classical.decRel inst₀.graph.toSimpleGraph.Adj;
        inst₀.graph.toSimpleGraph.degree (iso.symm v) ≤ k) ↔
      inst₀.graph.toSimpleGraph.degree (iso.symm v) ≤ k := by
    convert Iff.rfl
  rw [h1, iso.degree_eq (iso.symm v)]
  exact h2.mp (hdeg (iso.symm v))

private theorem girth_le_of_le_of_not_isAcyclic {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (hnot : ¬ G₁.IsAcyclic) : G₂.girth ≤ G₁.girth := by
  obtain ⟨w, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hnot
  have hc₂ : (c.mapLe hle).IsCycle := hc.mapLe hle
  have hle₂ : G₂.girth ≤ (c.mapLe hle).length := hc₂.girth_le_length
  have hlen_eq : (c.mapLe hle).length = c.length := SimpleGraph.Walk.length_map _ _
  omega

private theorem lowerbound_algebra {α β S R : ℝ} {L k n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hL4 : 4 ≤ L)
    (hLceil : 12 / (α * β) ≤ (L : ℝ))
    (h2k_le_N : 2 * k ≤ 2 ^ L) (hn_eq : n = 2 ^ L + k)
    (hsum : α * β * ((2 ^ L : ℕ) : ℝ) * ((L * (L - 1) : ℕ) : ℝ) / 2 ≤ S)
    (hrec : S - 5 * (k : ℝ) ≤ R) :
    α * β / 16 * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤ R := by
  set N := 2 ^ L
  have hN_pos : 0 < N := Nat.two_pow_pos L
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have h2k_real : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2k_le_N
  have hn_le_2N : (n : ℝ) ≤ 2 * (N : ℝ) := by
    have hnat : n ≤ 2 * N := by omega
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    exact Real.logb_nonneg (by norm_num) h1n
  have hlog_le : Real.logb 2 (n : ℝ) ≤ (L : ℝ) + 1 := by
    have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
      have hnat : n ≤ 2 ^ (L + 1) := by
        have : 2 ^ (L + 1) = 2 * N := by rw [Nat.pow_succ]; ring
        omega
      exact_mod_cast hnat
    calc
      Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (L + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) hn_pos hn_le_pow
      _ = ((L + 1 : ℕ) : ℝ) * Real.logb 2 2 := Real.logb_pow 2 2 (L + 1)
      _ = (L : ℝ) + 1 := by rw [Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  have hlog_sq_le : (Real.logb 2 (n : ℝ)) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ hlog_nonneg hlog_le 2
  have hL_real : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
  have htri_cast : ((L * (L - 1) : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hαβ_pos : 0 < α * β := mul_pos hα hβ
  have habL : 12 ≤ α * β * (L : ℝ) := (div_le_iff₀ hαβ_pos).mp hLceil |> fun h ↦ by linarith
  have hquad : (L : ℝ) / 4 ≤ (L : ℝ) * ((L : ℝ) - 1) / 2 - ((L : ℝ) + 1) ^ 2 / 8 := by
    nlinarith
  have hcoeff : α * β / 8 * ((L : ℝ) + 1) ^ 2 + 5 / 2 ≤
      α * β * ((L : ℝ) * ((L : ℝ) - 1)) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hquad (le_of_lt hαβ_pos)
    nlinarith
  have hfinal1 : α * β / 8 * (N : ℝ) * ((L : ℝ) + 1) ^ 2 ≤ R := by
    have hstep := mul_le_mul_of_nonneg_left hcoeff hN_nonneg
    rw [htri_cast] at hsum
    nlinarith
  have hfinal2 : α * β / 16 * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤
      α * β / 8 * (N : ℝ) * ((L : ℝ) + 1) ^ 2 := by
    calc
      α * β / 16 * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2
          ≤ α * β / 16 * (2 * (N : ℝ)) * ((L : ℝ) + 1) ^ 2 := by gcongr
      _ = α * β / 8 * (N : ℝ) * ((L : ℝ) + 1) ^ 2 := by ring
  linarith

/-! ### Main lower bound (Theorem 1 / `thm:lowerbound`) -/

/-- **Theorem 1 (`thm:lowerbound`, subcubic form)**: There exists a universal constant `c > 0`
such that for infinitely many `n ∈ ℕ`, there exists a subcubic instance (maximum vertex degree at
most `3`) of Malicious Online Bipartite Matching with Recourse on `n` servers and `n` clients on
which every valid execution incurs total recourse at least `c * n * (log₂ n)²`. -/
theorem thm_lowerbound_subcubic :
    ∃ c : ℝ, 0 < c ∧
      ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
        ∃ inst : MaliciousInstance (Fin n) (Fin n),
          (∀ v : Fin n ⊕ Fin n,
            have := Classical.decRel inst.graph.toSimpleGraph.Adj
            inst.graph.toSimpleGraph.degree v ≤ 3) ∧
          ∀ exec : ValidExecution inst,
            c * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (inst.totalRecourse exec : ℝ) := by
  classical
  obtain ⟨α, β, hα, hβ, hconst⟩ := prop_construction_G
  refine ⟨α * β / 16, by positivity, ?_⟩
  intro N₀
  -- Choose `L` sufficiently large that `2 ^ L ≥ N₀`, `L ≥ 4`, and the `-5k` term is absorbed.
  let L : ℕ := max (max 4 (Nat.ceil (12 / (α * β)) + 1)) N₀
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL2 : 2 ≤ L := by omega
  have hLN₀ : N₀ ≤ L := le_max_right _ _
  have hLceil : 12 / (α * β) ≤ (L : ℝ) := by
    have h1 : Nat.ceil (12 / (α * β)) ≤ L := by
      have := le_trans (le_max_right 4 (Nat.ceil (12 / (α * β)) + 1)) (le_max_left _ N₀)
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨G, instDec, a, H, F, hH, hmatch, hdisj, hbiUnion, hcardF, hgirthF⟩ := hconst L hL2
  let _ : DecidableRel G.Adj := instDec
  let N := 2 ^ L
  set k := (chordFinset G H).card
  set n := G.edgeFinset.card
  -- `k ≤ N / 2` because the chords form a matching on `N = 2 ^ L` vertices.
  have h2k_le_N : 2 * k ≤ N := by
    have hdisj_v : Set.PairwiseDisjoint (chordFinset G H : Set (Sym2 (Fin N))) Sym2.toFinset := by
      intro e₁ h₁ e₂ h₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne (hmatch.eq_of_mem h₁ h₂ (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂))
    have hcard_biUnion : ((chordFinset G H).biUnion Sym2.toFinset).card = 2 * k := by
      rw [Finset.card_biUnion hdisj_v]
      calc
        ∑ e ∈ chordFinset G H, e.toFinset.card
            = ∑ _e ∈ chordFinset G H, 2 := Finset.sum_congr rfl fun e he ↦
              Sym2.card_toFinset_of_not_isDiag e
                (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp
                  (chordFinset_subset_edgeFinset G H he)))
        _ = 2 * k := by simp [k, mul_comm]
    have hle : ((chordFinset G H).biUnion Sym2.toFinset).card ≤ Fintype.card (Fin N) :=
      Finset.card_le_univ _
    rw [hcard_biUnion, Fintype.card_fin] at hle
    exact hle
  have hn_eq : n = N + k := by
    simpa [n, N, k] using card_edgeFinset_eq_card_add_card_chordFinset G hH
  have hN_ge_L : L ≤ N := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hn_ge_N₀ : N₀ ≤ n := by omega
  -- Order the chords in decreasing order of partition index `F_{L-1}, F_{L-2}, ..., F_1`.
  have hpart_ex : ∀ c : chordFinset G H, ∃ i : Fin (L - 1), c.val ∈ F i := by
    intro c
    have hmem : c.val ∈ Finset.univ.biUnion F := by rw [hbiUnion]; exact c.property
    rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let partOf : chordFinset G H → Fin (L - 1) := fun c ↦ (hpart_ex c).choose
  have hpartOf_mem : ∀ c : chordFinset G H, c.val ∈ F (partOf c) := fun c ↦ (hpart_ex c).choose_spec
  have hpartOf_eq : ∀ (c : chordFinset G H) (i : Fin (L - 1)), c.val ∈ F i → partOf c = i := by
    intro c i hi
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (hpartOf_mem c) hi
  let cEquiv : chordFinset G H ≃ Fin k := (Fintype.equivFin (chordFinset G H)).trans
    (finCongr (Fintype.card_coe _))
  let key : chordFinset G H → ℕ := fun c ↦ L - 1 - (partOf c).val
  let lexRank : chordFinset G H → ℕ := fun c ↦ key c * (k + 1) + (cEquiv c).val
  have hlex_inj : Function.Injective lexRank := by
    intro c₁ c₂ h
    have hmod : lexRank c₁ % (k + 1) = lexRank c₂ % (k + 1) := congrArg (· % (k + 1)) h
    dsimp only [lexRank] at hmod
    rw [mul_comm (key c₁), Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := (cEquiv c₁).isLt; omega),
      mul_comm (key c₂), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by have := (cEquiv c₂).isLt; omega)] at hmod
    exact cEquiv.injective (Fin.ext hmod)
  let rankSet : Finset ℕ := Finset.univ.image lexRank
  have hrank_card : rankSet.card = k := by
    rw [Finset.card_image_of_injective _ hlex_inj, Finset.card_univ, Fintype.card_coe]
  let ordIso : Fin k ≃o rankSet := rankSet.orderIsoOfFin hrank_card
  let fRank : chordFinset G H ≃ rankSet :=
    Equiv.ofBijective (fun c : chordFinset G H ↦
      (⟨lexRank c, mem_image_of_mem lexRank (mem_univ c)⟩ : rankSet))
      ⟨fun c₁ c₂ h ↦ hlex_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases mem_image.mp hy with ⟨c, _, rfl⟩
        exact ⟨c, rfl⟩⟩
  let d : Fin k ≃ chordFinset G H := ordIso.toEquiv.trans fRank.symm
  have hd_rank : ∀ j : Fin k, lexRank (d j) = (ordIso j).val := by
    intro j
    exact congrArg Subtype.val (fRank.apply_symm_apply (ordIso j))
  have hd_mono_key : ∀ {j₁ j₂ : Fin k}, partOf (d j₂) < partOf (d j₁) → j₁.val < j₂.val := by
    intro j₁ j₂ hlt
    have hkey_lt : key (d j₁) < key (d j₂) := by
      dsimp only [key]
      have h1 := (partOf (d j₁)).isLt
      have h2 := (partOf (d j₂)).isLt
      have hlt' : (partOf (d j₂)).val < (partOf (d j₁)).val := hlt
      omega
    have hlex_lt : lexRank (d j₁) < lexRank (d j₂) := by
      dsimp only [lexRank]
      have h1 := (cEquiv (d j₁)).isLt
      nlinarith
    rw [hd_rank j₁, hd_rank j₂] at hlex_lt
    have hord_lt : ordIso j₁ < ordIso j₂ := Subtype.mk_lt_mk.mpr hlex_lt
    exact ordIso.lt_iff_lt.mp hord_lt
  -- Apply `prop_matching_instance` to `(G, H, d)`.
  obtain ⟨inst₀, hinst₀_graph, hcardS, hcardC, hrec₀⟩ := prop_matching_instance G hH d
  let eS : G.edgeFinset ≃ Fin n :=
    (Fintype.equivFin G.edgeFinset).trans (finCongr hcardS)
  let eC : (Fin N ⊕ chordFinset G H) ≃ Fin n :=
    (Fintype.equivFin (Fin N ⊕ chordFinset G H)).trans (finCongr hcardC)
  let inst := relabelInstance inst₀ eS eC
  refine ⟨n, hn_ge_N₀, inst, ?_, ?_⟩
  · -- Subcubicity of `inst` via `incidenceBipartiteGraph_subcubic` and graph isomorphism.
    exact relabelInstance_degree_le inst₀ eS eC (fun x ↦ by
      rw [hinst₀_graph]
      exact incidenceBipartiteGraph_subcubic G hH hmatch x)
  · -- Recourse lower bound for every `exec : ValidExecution inst`.
    intro exec
    obtain ⟨exec₀, hrec_eq⟩ := relabelInstance_totalRecourse_eq inst₀ eS eC exec
    have hprop := hrec₀ exec₀
    rw [hrec_eq] at hprop
    -- For each `j : Fin k` with `i = partOf (d j)`, bound `girth(G - {d l | l < j})` from below
    -- by `girth(H ∪ ⋃_{r ≤ i} F_r) ≥ β * (i + 1) * 2 ^ (L - (i + 1))`.
    have hgirth_step : ∀ j : Fin k,
        let i := partOf (d j)
        β * ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L - (i.val + 1)) ≤
          ((G.deleteEdges
            (((Finset.univ.filter fun l : Fin k ↦ l.val < j.val).image
              (fun l ↦ (d l).val) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))).girth : ℝ) := by
      intro j
      dsimp only
      set i := partOf (d j)
      let prevSet : Finset (Sym2 (Fin N)) :=
        (Finset.univ.filter fun l : Fin k ↦ l.val < j.val).image (fun l ↦ (d l).val)
      let G' := G.deleteEdges (prevSet : Set (Sym2 (Fin N)))
      let G_pref := SimpleGraph.fromEdgeSet (H.edges.toFinset : Set (Sym2 (Fin N))) ⊔
        SimpleGraph.fromEdgeSet
          (((Finset.univ.filter fun r : Fin (L - 1) ↦ r.val ≤ i.val).biUnion F :
            Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))
      have hG'_le : G' ≤ G_pref := by
        intro u v huv
        rw [SimpleGraph.deleteEdges_adj] at huv
        obtain ⟨hGuv, hnot_prev⟩ := huv
        by_cases hHuv : s(u, v) ∈ H.edges
        · left
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr hHuv), hGuv.ne⟩
        · right
          have hch_mem : s(u, v) ∈ chordFinset G H :=
            (mem_chordFinset G H).mpr ⟨hGuv, hHuv⟩
          let ch : chordFinset G H := ⟨s(u, v), hch_mem⟩
          let r := partOf ch
          have hr_le : r.val ≤ i.val := by
            by_contra hgt
            push Not at hgt
            have hlt : i < r := hgt
            have hl_lt : (d.symm ch).val < j.val := by
              have hdj : partOf (d j) = i := rfl
              have hdl : partOf (d (d.symm ch)) = r := by simp [r]
              exact hd_mono_key (by rwa [hdj, hdl])
            apply hnot_prev
            rw [Finset.mem_coe]
            exact mem_image.mpr ⟨d.symm ch, mem_filter.mpr ⟨mem_univ _, hl_lt⟩, by simp [ch]⟩
          rw [SimpleGraph.fromEdgeSet_adj]
          refine ⟨Finset.mem_coe.mpr ?_, hGuv.ne⟩
          exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr_le⟩, hpartOf_mem ch⟩
      have hH_le_G' : ∀ e ∈ H.edges, e ∈ G'.edgeSet := by
        intro e he
        rw [SimpleGraph.edgeSet_deleteEdges]
        refine ⟨H.edges_subset_edgeSet he, ?_⟩
        intro hmem
        rcases mem_image.mp (Finset.mem_coe.mp hmem) with ⟨l, _, hval⟩
        have hch := (mem_chordFinset G H).mp (d l).property
        exact hch.2 (hval.symm ▸ he)
      have hG'_not_acyc : ¬ G'.IsAcyclic := fun hacyc ↦
        hacyc (H.transfer G' hH_le_G') (hH.isCycle.transfer hH_le_G')
      have hle_girth : G_pref.girth ≤ G'.girth :=
        girth_le_of_le_of_not_isAcyclic hG'_le hG'_not_acyc
      exact (hgirthF i).trans (Nat.cast_le.mpr hle_girth)
    -- Sum `hgirth_step` over `j : Fin k`, grouped by fiber `partOf (d j) = i`.
    have hsum_fiber :
        ∑ i : Fin (L - 1),
          ((F i).card : ℝ) * (β * ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L - (i.val + 1))) =
        ∑ j : Fin k,
          β * (((partOf (d j)).val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L - ((partOf (d j)).val + 1)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin k ↦ partOf (d j))
        (t := Finset.univ) (fun _ _ ↦ mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfib_card : (Finset.univ.filter fun j : Fin k ↦ partOf (d j) = i).card = (F i).card := by
        have himg : ((Finset.univ.filter fun j : Fin k ↦ partOf (d j) = i).image
            (fun j ↦ (d j).val)) = F i := by
          ext e
          simp only [mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact hj ▸ hpartOf_mem (d j)
          · intro he
            have he_ch : e ∈ chordFinset G H := by
              rw [← hbiUnion]; exact mem_biUnion.mpr ⟨i, mem_univ _, he⟩
            let ch : chordFinset G H := ⟨e, he_ch⟩
            refine ⟨d.symm ch, ?_, by simp [ch]⟩
            simpa using hpartOf_eq ch i he
        have hinj : Function.Injective (fun j : Fin k ↦ (d j).val) :=
          Subtype.val_injective.comp d.injective
        rw [← himg, Finset.card_image_of_injective _ hinj]
      rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(mem_filter.mp hj).2]), Finset.sum_const,
        hfib_card, nsmul_eq_mul]
    have hsum_lb1 :
        α * β * (N : ℝ) * ((L * (L - 1) : ℕ) : ℝ) / 2 ≤
          ∑ j : Fin k,
            ((G.deleteEdges
              (((Finset.univ.filter fun l : Fin k ↦ l.val < j.val).image
                (fun l ↦ (d l).val) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))).girth : ℝ) := by
      have htri : ∑ i : Fin (L - 1), ((i.val + 1 : ℕ) : ℝ) = ((L * (L - 1) : ℕ) : ℝ) / 2 := by
        have hnat : 2 * ∑ i : Fin (L - 1), (i.val + 1) = L * (L - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ m + 1)]
          have hsum_id : ∀ m : ℕ, 2 * ∑ r ∈ Finset.range m, (r + 1) = m * (m + 1) := by
            intro m
            induction m with
            | zero => simp
            | succ r ih =>
              rw [Finset.sum_range_succ, mul_add, ih]
              ring
          have := hsum_id (L - 1)
          rw [show L - 1 + 1 = L by omega] at this
          linarith
        have hcast : 2 * ∑ i : Fin (L - 1), ((i.val + 1 : ℕ) : ℝ) = ((L * (L - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      calc
        α * β * (N : ℝ) * ((L * (L - 1) : ℕ) : ℝ) / 2
            = α * β * (N : ℝ) * ∑ i : Fin (L - 1), ((i.val + 1 : ℕ) : ℝ) := by
              rw [htri]; ring
        _ = ∑ i : Fin (L - 1),
              (α * (2 : ℝ) ^ (i.val + 1)) *
                (β * ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L - (i.val + 1))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hpow : (2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (L - (i.val + 1)) = (N : ℝ) := by
                rw [← pow_add, show i.val + 1 + (L - (i.val + 1)) = L by omega]
                simp [N]
              calc
                α * β * (N : ℝ) * ((i.val + 1 : ℕ) : ℝ)
                    = α * β * ((2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (L - (i.val + 1))) *
                        ((i.val + 1 : ℕ) : ℝ) := by rw [hpow]
                _ = (α * (2 : ℝ) ^ (i.val + 1)) *
                      (β * ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L - (i.val + 1))) := by ring
        _ ≤ ∑ i : Fin (L - 1),
              ((F i).card : ℝ) * (β * ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L - (i.val + 1))) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (hcardF i) (by positivity)
        _ = ∑ j : Fin k,
              β * (((partOf (d j)).val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L - ((partOf (d j)).val + 1)) :=
              hsum_fiber
        _ ≤ ∑ j : Fin k,
              ((G.deleteEdges
                (((Finset.univ.filter fun l : Fin k ↦ l.val < j.val).image
                  (fun l ↦ (d l).val) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))).girth :
                ℝ) := Finset.sum_le_sum fun j _ ↦ hgirth_step j
    have hprop_real :
        (∑ j : Fin k,
          ((G.deleteEdges
            (((Finset.univ.filter fun l : Fin k ↦ l.val < j.val).image
              (fun l ↦ (d l).val) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))).girth : ℝ)) -
          5 * (k : ℝ) ≤ (inst.totalRecourse exec : ℝ) := by
      have hcast : ((∑ j : Fin k,
          ((G.deleteEdges
            (((Finset.univ.filter fun l : Fin k ↦ l.val < j.val).image
              (fun l ↦ (d l).val) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))).girth : ℤ)) -
          5 * (k : ℤ) : ℝ) ≤ ((inst.totalRecourse exec : ℤ) : ℝ) := by
        exact_mod_cast hprop
      simpa using hcast
    exact lowerbound_algebra hα hβ hL4 hLceil h2k_le_N hn_eq hsum_lb1 hprop_real

/-- **Theorem 1 (`thm:lowerbound`)**: For infinitely many `n ∈ ℕ`, there exists an instance of
Malicious Online Bipartite Matching with Recourse on `n` servers and `n` clients on which every
valid execution incurs total recourse at least `Ω(n log² n)`. -/
theorem thm_lowerbound :
    ∃ c : ℝ, 0 < c ∧
      ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
        ∃ inst : MaliciousInstance (Fin n) (Fin n),
          ∀ exec : ValidExecution inst,
            c * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (inst.totalRecourse exec : ℝ) := by
  obtain ⟨c, hc, h⟩ := thm_lowerbound_subcubic
  refine ⟨c, hc, fun N₀ ↦ ?_⟩
  obtain ⟨n, hn, inst, _, hrec⟩ := h N₀
  exact ⟨n, hn, inst, hrec⟩

/-- **Theorem 1 (`thm:lowerbound`, algorithm form)**: For infinitely many `n ∈ ℕ`, there exists
an instance of Malicious Online Bipartite Matching with Recourse on `n` servers and `n` clients
on which every algorithm `MaliciousAlgorithm (Fin n) (Fin n)` incurs total recourse at least
`Ω(n log² n)`. -/
theorem thm_lowerbound_algorithms :
    ∃ c : ℝ, 0 < c ∧
      ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
        ∃ inst : MaliciousInstance (Fin n) (Fin n),
          ∀ alg : MaliciousAlgorithm (Fin n) (Fin n),
            c * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (inst.totalRecourse (alg.run inst) : ℝ) := by
  obtain ⟨c, hc, h⟩ := thm_lowerbound
  refine ⟨c, hc, fun N₀ ↦ ?_⟩
  obtain ⟨n, hn, inst, hrec⟩ := h N₀
  exact ⟨n, hn, inst, fun alg ↦ hrec (alg.run inst)⟩

end Papers.arxiv_2608_22524
