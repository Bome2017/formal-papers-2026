module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11207.PathCycleIso
public import Papers.arxiv_2611_11207.StructureClass

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith

/-!
# Necessity Subdivision Step for Large Nontrivial Blocks

This module proves that if `G ∈ \mathcal{J}_k` (`k ≥ 3`) and `B` is a nontrivial block of `G`
with `k < B.ncard`, then `B` is a $k$-subdivision `IsSub G B k H` of some multigraph `H` whose
vertex set contains `cutVerticesIn G B`, and combines this with `necessity_small_block` to
conclude `InClassJ G k → InClassH G k`.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 3 (lines 341–354,
  subdivision structure of nontrivial blocks with `|V(B)| > k` and completion of necessity),
  `arXiv:2611.11207v1`.

-/

namespace Papers.arxiv_2611_11207

open SimpleGraph
open scoped Graph

public section

/-! ### Cycle Walk and Chordlessness Helpers -/

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (m : Fin n) :
    (cycleGraph n).degree m = 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [← (cycleGraphShiftEquiv hn m).degree_eq m, cycleGraphShiftEquiv_apply, sub_self,
    ← (cycleGraph n).card_neighborFinset_eq_degree]
  have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsub : (cycleGraph n).neighborFinset 0 = {⟨n - 1, by omega⟩, ⟨1, by omega⟩} := by
    ext z
    rw [mem_neighborFinset, cycleGraph_adj', Finset.mem_insert, Finset.mem_singleton]
    have hz := z.isLt
    by_cases hz0 : z = 0
    · subst hz0; simp [Fin.ext_iff]; omega
    · have h0lt : (0 : Fin n) < z := Fin.pos_iff_ne_zero.mpr hz0
      rw [Fin.coe_sub_iff_lt.mpr h0lt, Fin.coe_sub_iff_le.mpr (Fin.zero_le z)]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.ext_iff]
      omega
  rw [hsub, Finset.card_pair hne]

private lemma mem_edges_iff_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : Sym2 V) :
    e ∈ p.edges ↔ ∃ i < p.length, e = s(p.getVert i, p.getVert (i + 1)) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [Walk.edges_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨i + 1, by simp [hi], by simp⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · exact Or.inl (by simp)
      · exact Or.inr ⟨i, by simpa using hi, by simp⟩

private lemma cycle_getVert_injective {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    Function.Injective (fun s : Fin c.length ↦ c.getVert s.1) := by
  intro s₁ s₂ heq
  apply Fin.ext
  by_contra hne
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  have h_aux : ∀ a b : Fin c.length, a.1 < b.1 → c.getVert a.1 = c.getVert b.1 → False := by
    intro a b hab hget
    rcases eq_or_lt_of_le (Nat.zero_le a.1) with ha0 | ha0
    · have ha0' : a.1 = 0 := ha0.symm
      have hget' : c.getVert b.1 = c.getVert c.length := by
        rw [← hget, ha0', Walk.getVert_zero, Walk.getVert_length]
      have hb_tail : b.1 - 1 < c.support.tail.length := by rw [hlen_tail]; omega
      have hc_tail : c.length - 1 < c.support.tail.length := by rw [hlen_tail]; omega
      have h1 : c.support.tail[b.1 - 1] = c.getVert b.1 := by
        rw [List.getElem_tail, ← c.getVert_eq_support_getElem (by omega)]; congr 1; omega
      have h2 : c.support.tail[c.length - 1] = c.getVert c.length := by
        rw [List.getElem_tail, ← c.getVert_eq_support_getElem (by omega)]; congr 1; omega
      have hidx_eq : b.1 - 1 = c.length - 1 :=
        (hc.support_nodup.getElem_inj_iff).mp (h1.trans (hget'.trans h2.symm))
      omega
    · have ha_tail : a.1 - 1 < c.support.tail.length := by rw [hlen_tail]; omega
      have hb_tail : b.1 - 1 < c.support.tail.length := by rw [hlen_tail]; omega
      have h1 : c.support.tail[a.1 - 1] = c.getVert a.1 := by
        rw [List.getElem_tail, ← c.getVert_eq_support_getElem (by omega)]; congr 1; omega
      have h2 : c.support.tail[b.1 - 1] = c.getVert b.1 := by
        rw [List.getElem_tail, ← c.getVert_eq_support_getElem (by omega)]; congr 1; omega
      have hidx_eq : a.1 - 1 = b.1 - 1 :=
        (hc.support_nodup.getElem_inj_iff).mp (h1.trans (hget.trans h2.symm))
      omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h_aux s₁ s₂ hlt heq
  · exact h_aux s₂ s₁ hlt heq.symm

private lemma cycle_adj_getVert_succ {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) (s : Fin c.length) :
    G.Adj (c.getVert s.1) (c.getVert (s + ⟨1, by have := hc.three_le_length; omega⟩).1) := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have hadj := c.adj_getVert_succ s.isLt
  have hs_val : (s + ⟨1, by omega⟩ : Fin c.length).1 = (s.1 + 1) % c.length :=
    Fin.val_add _ _
  by_cases hlast : s.1 + 1 = c.length
  · have hs1 : (s + ⟨1, by omega⟩ : Fin c.length).1 = 0 := by rw [hs_val, hlast, Nat.mod_self]
    have h_end : c.getVert (s.1 + 1) = c.getVert 0 := by
      rw [hlast, Walk.getVert_length, Walk.getVert_zero]
    rw [hs1]; exact h_end ▸ hadj
  · have hs1 : (s + ⟨1, by omega⟩ : Fin c.length).1 = s.1 + 1 := by
      rw [hs_val, Nat.mod_eq_of_lt (by omega)]
    rw [hs1]; exact hadj

private lemma cycle_walk_arc {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) (s : Fin c.length) (len : ℕ) (hlen : len < c.length) :
    ∃ p : G.Walk (c.getVert s.1) (c.getVert (s + ⟨len, by omega⟩ : Fin c.length).1),
      p.IsPath ∧ p.length = len ∧
      ∀ z ∈ p.support, ∃ (t : ℕ) (ht : t ≤ len),
        z = c.getVert (s + ⟨t, by omega⟩ : Fin c.length).1 := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have hinj := cycle_getVert_injective hc
  induction len with
  | zero =>
    have h0 : (⟨0, by omega⟩ : Fin c.length) = 0 := Fin.ext rfl
    refine ⟨Walk.nil.copy rfl (by rw [h0, add_zero]),
      (Walk.isPath_copy _ _ _).mpr Walk.IsPath.nil, (Walk.length_copy _ _ _).trans rfl,
      fun z hz ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_rfl, by simp [h0, hz]⟩
  | succ len ih =>
    obtain ⟨p, hp, hplen, hpsupp⟩ := ih (by omega)
    have hadj := cycle_adj_getVert_succ hc (s + ⟨len, by omega⟩)
    have hidx_eq : (s + ⟨len, by omega⟩ : Fin c.length) + ⟨1, by omega⟩ =
        s + ⟨len + 1, hlen⟩ := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add, Fin.val_add]
      simp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    let p' : G.Walk (c.getVert (s + ⟨len + 1, hlen⟩).1) (c.getVert s.1) :=
      Walk.cons (hidx_eq ▸ hadj.symm) p.reverse
    have hp'_path : p'.IsPath := by
      refine Walk.IsPath.cons hp.reverse fun hmem ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      obtain ⟨t, ht, hteq⟩ := hpsupp _ hmem
      have hfin : (s + ⟨len + 1, hlen⟩ : Fin c.length) = s + ⟨t, by omega⟩ := hinj hteq
      have hsub : (⟨len + 1, hlen⟩ : Fin c.length) = ⟨t, by omega⟩ := add_left_cancel hfin
      have := congrArg Fin.val hsub
      dsimp at this
      omega
    refine ⟨p'.reverse.copy rfl rfl, (Walk.isPath_copy _ _ _).mpr hp'_path.reverse, by
      simp [p', hplen], fun z hz ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse, Walk.support_cons,
      List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨len + 1, le_rfl, rfl⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hz
      obtain ⟨t, ht, htz⟩ := hpsupp z hz
      exact ⟨t, by omega, htz⟩

private lemma cycle_iso_cycleGraph_getVert {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    ∃ ψ : cycleGraph c.length ≃g c.toSubgraph.coe,
      ∀ s : Fin c.length, (ψ s).1 = c.getVert s.1 := by
  classical
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have hinj := cycle_getVert_injective hc
  have hmem_v : ∀ s : Fin c.length, c.getVert s.1 ∈ c.toSubgraph.verts := fun s ↦ by
    rw [Walk.mem_verts_toSubgraph]
    exact Walk.getVert_mem_support c s.1
  have hsurj : ∀ z : c.toSubgraph.verts, ∃ s : Fin c.length, c.getVert s.1 = z.1 := by
    intro z
    have hz := (Walk.mem_verts_toSubgraph c).mp z.2
    rw [Walk.mem_support_iff_exists_getVert] at hz
    obtain ⟨i, hiz, hi_le⟩ := hz
    rcases eq_or_lt_of_le hi_le with rfl | hi_lt
    · have h0_len : c.getVert 0 = c.getVert c.length := by
        rw [Walk.getVert_zero, Walk.getVert_length]
      exact ⟨⟨0, by omega⟩, h0_len.trans hiz⟩
    · exact ⟨⟨i, hi_lt⟩, hiz⟩
  let toF : Fin c.length → c.toSubgraph.verts := fun s ↦ ⟨c.getVert s.1, hmem_v s⟩
  let invF : c.toSubgraph.verts → Fin c.length := fun z ↦ (hsurj z).choose
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun s ↦ hinj (hsurj (toF s)).choose_spec
    right_inv := fun z ↦ Subtype.ext (hsurj z).choose_spec
    map_rel_iff' := fun {s₁ s₂} ↦ by
      change c.toSubgraph.Adj (c.getVert s₁.1) (c.getVert s₂.1) ↔ (cycleGraph c.length).Adj s₁ s₂
      rw [← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet,
        mem_edges_iff_getVert, cycleGraph_adj']
      constructor
      · rintro ⟨t, ht, heq⟩
        have ht1 : c.getVert (t + 1) = c.getVert (⟨t, ht⟩ + (1 : Fin c.length)).1 := by
          have hs_val : (⟨t, ht⟩ + (1 : Fin c.length) : Fin c.length).1 = (t + 1) % c.length := by
            rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
          by_cases hlast : t + 1 = c.length
          · rw [hs_val, hlast, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]
          · rw [hs_val, Nat.mod_eq_of_lt (by omega)]
        rw [ht1, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 : s₁ = ⟨t, ht⟩ := hinj h1
          have e2 : s₂ = ⟨t, ht⟩ + 1 := hinj h2
          right; rw [e1, e2, add_sub_cancel_left]
          simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
        · have e1 : s₂ = ⟨t, ht⟩ := hinj h2
          have e2 : s₁ = ⟨t, ht⟩ + 1 := hinj h1
          left; rw [e1, e2, add_sub_cancel_left]
          simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
      · rintro (h | h)
        · have heq : s₁ = s₂ + 1 := by
            have h1 : s₁ - s₂ = 1 :=
              Fin.ext (by simp [h, Nat.mod_eq_of_lt (by omega : 1 < c.length)])
            calc s₁ = s₂ + (s₁ - s₂) := (add_sub_cancel s₂ s₁).symm
              _ = s₂ + 1 := by rw [h1]
          refine ⟨s₂.1, s₂.isLt, ?_⟩
          have hs_val : (s₂ + (1 : Fin c.length)).1 = (s₂.1 + 1) % c.length := by
            rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
          by_cases hlast : s₂.1 + 1 = c.length
          · have h0 : (s₂ + 1).1 = 0 := by rw [hs_val, hlast, Nat.mod_self]
            have h0_len : c.getVert 0 = c.getVert (s₂.1 + 1) := by
              rw [Walk.getVert_zero, hlast, Walk.getVert_length]
            rw [heq, h0, h0_len, Sym2.eq_swap]
          · have h1 : (s₂ + 1).1 = s₂.1 + 1 := by rw [hs_val, Nat.mod_eq_of_lt (by omega)]
            rw [heq, h1, Sym2.eq_swap]
        · have heq : s₂ = s₁ + 1 := by
            have h1 : s₂ - s₁ = 1 :=
              Fin.ext (by simp [h, Nat.mod_eq_of_lt (by omega : 1 < c.length)])
            calc s₂ = s₁ + (s₂ - s₁) := (add_sub_cancel s₁ s₂).symm
              _ = s₁ + 1 := by rw [h1]
          refine ⟨s₁.1, s₁.isLt, ?_⟩
          have hs_val : (s₁ + (1 : Fin c.length)).1 = (s₁.1 + 1) % c.length := by
            rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
          by_cases hlast : s₁.1 + 1 = c.length
          · have h0 : (s₁ + 1).1 = 0 := by rw [hs_val, hlast, Nat.mod_self]
            have h0_len : c.getVert 0 = c.getVert (s₁.1 + 1) := by
              rw [Walk.getVert_zero, hlast, Walk.getVert_length]
            rw [heq, h0, h0_len]
          · have h1 : (s₁ + 1).1 = s₁.1 + 1 := by rw [hs_val, Nat.mod_eq_of_lt (by omega)]
            rw [heq, h1] }, fun _ ↦ rfl⟩

/-- Every cycle in a nontrivial block `B` of order `> k` in `G ∈ \mathcal{J}_k` has length
divisible by `k` and is chordless in `G.induce B`. -/
theorem cycle_dvd_and_chordless_of_inClassJ {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard) {u₀ : ↥B} {c : (G.induce B).Walk u₀ u₀} (hc : c.IsCycle) :
    k ∣ c.length ∧
      ∀ x ∈ c.support, ∀ y ∈ c.support, (G.induce B).Adj x y → c.toSubgraph.Adj x y := by
  have hclen : k ≤ c.length := by
    by_contra hlt
    push Not at hlt
    have hle := claim2_ncard_le_of_exists_cycle_lt hk hG hB ⟨u₀, c, hc, hlt⟩
    omega
  have hcG : (c.map (Embedding.induce B).toHom).IsCycle := hc.map Subtype.coe_injective
  have hdvd : k ∣ c.length := by
    rw [← Walk.length_map (Embedding.induce B).toHom c] at hclen ⊢
    exact cycle_length_dvd_of_inClassJ hk hG hcG hclen
  refine ⟨hdvd, fun x hx y hy hxy ↦ ?_⟩
  by_contra hnot_adj
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  rw [Walk.mem_support_iff_exists_getVert] at hx hy
  obtain ⟨i, hix, hi_le⟩ := hx
  obtain ⟨j, hjy, hj_le⟩ := hy
  let i' : Fin c.length := ⟨i % c.length, Nat.mod_lt _ (by omega)⟩
  let j' : Fin c.length := ⟨j % c.length, Nat.mod_lt _ (by omega)⟩
  have hi'x : c.getVert i'.1 = x := by
    rcases eq_or_lt_of_le hi_le with rfl | hi_lt
    · dsimp [i']; rw [Nat.mod_self, Walk.getVert_zero, ← Walk.getVert_length c, hix]
    · dsimp [i']; rw [Nat.mod_eq_of_lt hi_lt, hix]
  have hj'y : c.getVert j'.1 = y := by
    rcases eq_or_lt_of_le hj_le with rfl | hj_lt
    · dsimp [j']; rw [Nat.mod_self, Walk.getVert_zero, ← Walk.getVert_length c, hjy]
    · dsimp [j']; rw [Nat.mod_eq_of_lt hj_lt, hjy]
  have hij' : i' ≠ j' := fun h ↦ hxy.ne (hi'x.symm.trans ((congrArg (fun t : Fin c.length ↦
    c.getVert t.1) h).trans hj'y))
  let d₁ := (j' - i').1
  let d₂ := (i' - j').1
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0
    have : d₁ = 0 := by omega
    exact hij' (sub_eq_zero.mp (Fin.ext (by simpa [d₁] using this))).symm
  have hd₂_pos : 1 ≤ d₂ := by
    by_contra h0
    have : d₂ = 0 := by omega
    exact hij' (sub_eq_zero.mp (Fin.ext (by simpa [d₂] using this)))
  have hd_sum : d₁ + d₂ = c.length := by
    dsimp [d₁, d₂]
    by_cases hle : i' ≤ j'
    · rw [Fin.coe_sub_iff_le.mpr hle, Fin.coe_sub_iff_lt.mpr (lt_of_le_of_ne hle hij')]
      have := i'.isLt; have := j'.isLt; have : i'.1 ≤ j'.1 := hle; omega
    · have hji : j' < i' := lt_of_not_ge hle
      rw [Fin.coe_sub_iff_lt.mpr hji, Fin.coe_sub_iff_le.mpr hji.le]
      have := i'.isLt; have := j'.isLt; have : j'.1 < i'.1 := hji; omega
  have hd₁_ge2 : 2 ≤ d₁ := by
    by_contra hlt
    have hd1 : d₁ = 1 := by omega
    have hsub1 : j' - i' = 1 := Fin.ext (by
      change d₁ = (1 : Fin c.length).val
      rw [hd1, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)])
    have hidx : (i' + 1 : Fin c.length) = j' := by rw [← hsub1, add_sub_cancel]
    have hsub_c : c.toSubgraph.Adj (c.getVert i'.1) (c.getVert (i'.1 + 1)) := by
      rw [← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, mem_edges_iff_getVert]
      exact ⟨i'.1, i'.isLt, rfl⟩
    have hidx_val : (i'.1 + 1) % c.length = j'.1 := by
      simpa [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < c.length)] using
        congrArg Fin.val hidx
    by_cases hlast : i'.1 + 1 = c.length
    · have hj0 : j'.1 = 0 := by rw [hlast, Nat.mod_self] at hidx_val; exact hidx_val.symm
      have hj_len : c.getVert j'.1 = c.getVert (i'.1 + 1) := by
        rw [hj0, hlast, Walk.getVert_zero, Walk.getVert_length]
      rw [hi'x, ← hj_len, hj'y] at hsub_c
      exact hnot_adj hsub_c
    · have hj_eq : j'.1 = i'.1 + 1 := by
        rw [Nat.mod_eq_of_lt (by omega)] at hidx_val; exact hidx_val.symm
      rw [hi'x, ← hj_eq, hj'y] at hsub_c
      exact hnot_adj hsub_c
  have hd₂_ge2 : 2 ≤ d₂ := by
    by_contra hlt
    have hd2 : d₂ = 1 := by omega
    have hsub1 : i' - j' = 1 := Fin.ext (by
      change d₂ = (1 : Fin c.length).val
      rw [hd2, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)])
    have hidx : (j' + 1 : Fin c.length) = i' := by rw [← hsub1, add_sub_cancel]
    have hsub_c : c.toSubgraph.Adj (c.getVert j'.1) (c.getVert (j'.1 + 1)) := by
      rw [← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, mem_edges_iff_getVert]
      exact ⟨j'.1, j'.isLt, rfl⟩
    have hidx_val : (j'.1 + 1) % c.length = i'.1 := by
      simpa [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < c.length)] using
        congrArg Fin.val hidx
    by_cases hlast : j'.1 + 1 = c.length
    · have hi0 : i'.1 = 0 := by rw [hlast, Nat.mod_self] at hidx_val; exact hidx_val.symm
      have hi_len : c.getVert i'.1 = c.getVert (j'.1 + 1) := by
        rw [hi0, hlast, Walk.getVert_zero, Walk.getVert_length]
      rw [hj'y, ← hi_len, hi'x] at hsub_c
      exact hnot_adj hsub_c.symm
    · have hi_eq : i'.1 = j'.1 + 1 := by
        rw [Nat.mod_eq_of_lt (by omega)] at hidx_val; exact hidx_val.symm
      rw [hj'y, ← hi_eq, hi'x] at hsub_c
      exact hnot_adj hsub_c.symm
  obtain ⟨p₁, hp₁, hp₁_len, _⟩ := cycle_walk_arc hc i' d₁ (by omega)
  obtain ⟨p₂, hp₂, hp₂_len, _⟩ := cycle_walk_arc hc j' d₂ (by omega)
  have h1_eq : i' + ⟨d₁, by omega⟩ = j' := by
    have : (⟨d₁, by omega⟩ : Fin c.length) = j' - i' := Fin.ext rfl
    rw [this]; exact add_sub_cancel i' j'
  have h2_eq : j' + ⟨d₂, by omega⟩ = i' := by
    have : (⟨d₂, by omega⟩ : Fin c.length) = i' - j' := Fin.ext rfl
    rw [this]; exact add_sub_cancel j' i'
  let q₁ : (G.induce B).Walk x y := p₁.copy hi'x (by rw [h1_eq, hj'y])
  let q₂ : (G.induce B).Walk y x := p₂.copy hj'y (by rw [h2_eq, hi'x])
  have hq₁ : q₁.IsPath := (Walk.isPath_copy _ _ _).mpr hp₁
  have hq₂ : q₂.IsPath := (Walk.isPath_copy _ _ _).mpr hp₂
  have hq₁_len : q₁.length = d₁ := (Walk.length_copy _ _ _).trans hp₁_len
  have hq₂_len : q₂.length = d₂ := (Walk.length_copy _ _ _).trans hp₂_len
  let cyc₁ : (G.induce B).Walk y y := Walk.cons hxy.symm q₁
  let cyc₂ : (G.induce B).Walk x x := Walk.cons hxy q₂
  have hcyc₁ : cyc₁.IsCycle := by
    rw [Walk.cons_isCycle_iff q₁ hxy.symm]
    refine ⟨hq₁, fun hmem ↦ ?_⟩
    rw [mem_edges_iff_getVert] at hmem
    obtain ⟨m, hm, hm_eq⟩ := hmem
    rw [Sym2.eq_iff] at hm_eq
    have hq₁_0 : q₁.getVert 0 = x := Walk.getVert_zero q₁
    have hq₁_end : q₁.getVert q₁.length = y := Walk.getVert_length q₁
    rcases hm_eq with ⟨hy_m, _⟩ | ⟨hy_m1, hx_m⟩
    · have hm_end : m = q₁.length :=
        hq₁.getVert_injOn (by simp; omega) (by simp) (by rw [← hy_m, hq₁_end])
      omega
    · have hm0 : m = 0 :=
        hq₁.getVert_injOn (by simp; omega) (by simp) (by rw [← hx_m, hq₁_0])
      have hm1 : m + 1 = q₁.length :=
        hq₁.getVert_injOn (by simp; omega) (by simp) (by rw [← hy_m1, hq₁_end])
      omega
  have hcyc₂ : cyc₂.IsCycle := by
    rw [Walk.cons_isCycle_iff q₂ hxy]
    refine ⟨hq₂, fun hmem ↦ ?_⟩
    rw [mem_edges_iff_getVert] at hmem
    obtain ⟨m, hm, hm_eq⟩ := hmem
    rw [Sym2.eq_iff] at hm_eq
    have hq₂_0 : q₂.getVert 0 = y := Walk.getVert_zero q₂
    have hq₂_end : q₂.getVert q₂.length = x := Walk.getVert_length q₂
    rcases hm_eq with ⟨hx_m, _⟩ | ⟨hx_m1, hy_m⟩
    · have hm_end : m = q₂.length :=
        hq₂.getVert_injOn (by simp; omega) (by simp) (by rw [← hx_m, hq₂_end])
      omega
    · have hm0 : m = 0 :=
        hq₂.getVert_injOn (by simp; omega) (by simp) (by rw [← hy_m, hq₂_0])
      have hm1 : m + 1 = q₂.length :=
        hq₂.getVert_injOn (by simp; omega) (by simp) (by rw [← hx_m1, hq₂_end])
      omega
  have hlen_cyc₁ : k ≤ cyc₁.length := by
    by_contra hlt
    push Not at hlt
    have := claim2_ncard_le_of_exists_cycle_lt hk hG hB ⟨y, cyc₁, hcyc₁, hlt⟩
    omega
  have hlen_cyc₂ : k ≤ cyc₂.length := by
    by_contra hlt
    push Not at hlt
    have := claim2_ncard_le_of_exists_cycle_lt hk hG hB ⟨x, cyc₂, hcyc₂, hlt⟩
    omega
  have hdvd₁ : k ∣ d₁ + 1 := by
    have hlen1 : cyc₁.length = d₁ + 1 := by simp [cyc₁, hq₁_len]
    have hcyc₁G : (cyc₁.map (Embedding.induce B).toHom).IsCycle :=
      hcyc₁.map (f := (Embedding.induce B).toHom) Subtype.coe_injective
    have h1 := cycle_length_dvd_of_inClassJ hk hG hcyc₁G
      (by rw [Walk.length_map]; exact hlen_cyc₁)
    rwa [Walk.length_map, hlen1] at h1
  have hdvd₂ : k ∣ d₂ + 1 := by
    have hlen2 : cyc₂.length = d₂ + 1 := by simp [cyc₂, hq₂_len]
    have hcyc₂G : (cyc₂.map (Embedding.induce B).toHom).IsCycle :=
      hcyc₂.map (f := (Embedding.induce B).toHom) Subtype.coe_injective
    have h2 := cycle_length_dvd_of_inClassJ hk hG hcyc₂G
      (by rw [Walk.length_map]; exact hlen_cyc₂)
    rwa [Walk.length_map, hlen2] at h2
  have hdvd_sum : k ∣ (d₁ + 1) + (d₂ + 1) := Nat.dvd_add hdvd₁ hdvd₂
  have hsum_eq : (d₁ + 1) + (d₂ + 1) = c.length + 2 := by omega
  rw [hsum_eq] at hdvd_sum
  have hdvd2 : k ∣ 2 := (Nat.dvd_add_right hdvd).mp hdvd_sum
  have hle2 : k ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  omega

/-- A vertex `u` on a chordless cycle `c` in `B` with `3 ≤ (G.neighborSet u.1).ncard` has a
neighbor in `G` outside `(c.map (Embedding.induce B).toHom).support`. -/
theorem exists_neighbor_notMem_support_of_three_le_degree {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V}
    (hB : IsNontrivialBlock G B) (hBk : k < B.ncard) {u₀ : ↥B}
    {c : (G.induce B).Walk u₀ u₀} (hc : c.IsCycle) {u : ↥B} (hu : u ∈ c.support)
    (hdeg : 3 ≤ (G.neighborSet u.1).ncard) :
    ∃ w ∉ (c.map (Embedding.induce B).toHom).support, G.Adj u.1 w := by
  classical
  let _ : Fintype (G.neighborSet u.1) := Fintype.ofFinite _
  let _ : Fintype (c.toSubgraph.coe.neighborSet ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩) :=
    Fintype.ofFinite _
  have hchord := (cycle_dvd_and_chordless_of_inClassJ hk hG hB hBk hc).2
  have hdeg_c :
      (c.toSubgraph.coe.neighborFinset ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩).card = 2 := by
    obtain ⟨eIso⟩ := isCycle_nonempty_iso_cycleGraph hc
    rw [c.toSubgraph.coe.card_neighborFinset_eq_degree]
    have h1 := eIso.degree_eq ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩
    have h2 := cycleGraph_degree_eq_two hc.three_le_length
      (eIso ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩)
    omega
  let S_c : Finset V :=
    (c.toSubgraph.coe.neighborFinset ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩).image
      (fun x ↦ x.1.1)
  have hS_c_card : S_c.card = 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.ext h)), hdeg_c]
  have hne : (G.neighborFinset u.1 \ S_c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : G.neighborFinset u.1 ⊆ S_c := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    have hcard_u : (G.neighborFinset u.1).card = (G.neighborSet u.1).ncard := by
      rw [← Set.ncard_coe_finset, coe_neighborFinset]
    omega
  obtain ⟨w, hw⟩ := hne
  rw [Finset.mem_sdiff, mem_neighborFinset] at hw
  refine ⟨w, fun hmem ↦ ?_, hw.1⟩
  rw [Walk.support_map, List.mem_map] at hmem
  obtain ⟨z, hz, rfl⟩ := hmem
  have hadj_B : (G.induce B).Adj u z := hw.1
  have hadj_c : c.toSubgraph.Adj u z := hchord u hu z hz hadj_B
  apply hw.2
  rw [Finset.mem_image]
  exact ⟨⟨z, (Walk.mem_verts_toSubgraph c).mpr hz⟩,
    (c.toSubgraph.coe.mem_neighborFinset
      ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩
      ⟨z, (Walk.mem_verts_toSubgraph c).mpr hz⟩).mpr hadj_c, rfl⟩

/-! ### Case A: `G.induce B` is 2-regular -/

private lemma two_reg_cycle_exists {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hreg : ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)], (G.induce B).degree v = 2)
    (n : ℕ) (hn : Nat.card ↥B = n) (hn3 : 3 ≤ n) (φ₀ : G.induce B ≃g cycleGraph n) :
    ∃ c : (G.induce B).Walk (φ₀.symm ⟨0, by omega⟩) (φ₀.symm ⟨0, by omega⟩),
      c.IsCycle ∧ c.length = n ∧ ∀ z : ↥B, z ∈ c.toSubgraph.verts ∧
        c.toSubgraph = ⊤ := by
  have hpath_arc : ∀ (m : ℕ) (hm : m < n),
      ∃ p : (cycleGraph n).Walk ⟨0, by omega⟩ ⟨m, hm⟩,
        p.IsPath ∧ p.length = m ∧ ∀ z ∈ p.support, z.1 ≤ m := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨Walk.nil, Walk.IsPath.nil, rfl, fun z hz ↦ ?_⟩
      rw [Walk.support_nil, List.mem_singleton] at hz; simp [hz]
    | succ m ih =>
      intro hm
      obtain ⟨p, hp, hplen, hpsupp⟩ := ih (by omega)
      have hadj : (cycleGraph n).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
        rw [cycleGraph_adj']; right
        rw [Fin.coe_sub_iff_le.mpr (by change m ≤ m + 1; omega)]
        simp
      have hnot : (⟨m + 1, hm⟩ : Fin n) ∉ p.support := fun hmem ↦ by
        have hle := hpsupp _ hmem; dsimp at hle; omega
      refine ⟨p.concat hadj, hp.concat hnot hadj, by simp [hplen], fun z hz ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact Nat.le_succ_of_le (hpsupp z hz)
      · rfl
  obtain ⟨p, hp, hplen, _⟩ := hpath_arc (n - 1) (by omega)
  have hadj_end : (cycleGraph n).Adj ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
    rw [cycleGraph_adj']; right
    have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by change 0 < n - 1; omega
    rw [Fin.coe_sub_iff_lt.mpr hlt]; simp; omega
  have hedg_not : s(⟨n - 1, by omega⟩, ⟨0, by omega⟩) ∉ p.edges := by
    intro hmem
    rw [mem_edges_iff_getVert] at hmem
    obtain ⟨t, ht, hteq⟩ := hmem
    rw [Sym2.eq_iff] at hteq
    have hp0 : p.getVert 0 = ⟨0, by omega⟩ := Walk.getVert_zero p
    have hpend : p.getVert p.length = ⟨n - 1, by omega⟩ := Walk.getVert_length p
    rcases hteq with ⟨hn_m, _⟩ | ⟨hn_m1, h0_m⟩
    · have ht_end : t = p.length :=
        hp.getVert_injOn (by simp; omega) (by simp) (by rw [← hn_m, hpend])
      omega
    · have ht_0 : t = 0 :=
        hp.getVert_injOn (by simp; omega) (by simp) (by rw [← h0_m, hp0])
      have ht_end : t + 1 = p.length :=
        hp.getVert_injOn (by simp; omega) (by simp) (by rw [← hn_m1, hpend])
      omega
  let cycC : (cycleGraph n).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    Walk.cons hadj_end.symm p.reverse
  have hcycC : cycC.IsCycle := by
    rw [Walk.cons_isCycle_iff p.reverse hadj_end.symm]
    refine ⟨hp.reverse, fun hmem ↦ hedg_not ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse] at hmem
    rwa [Sym2.eq_swap] at hmem
  let cycB := cycC.map φ₀.symm.toHom
  have hcycB : cycB.IsCycle := hcycC.map φ₀.symm.injective
  have hcycB_len : cycB.length = n := by
    rw [Walk.length_map, Walk.length_cons, Walk.length_reverse, hplen]; omega
  classical
  have hverts : ∀ z : ↥B, z ∈ cycB.toSubgraph.verts := fun z ↦ by
    rw [Walk.mem_verts_toSubgraph]
    let _ : Fintype ↥B := Fintype.ofFinite _
    have hlen_tail : cycB.support.tail.length = Fintype.card ↥B := by
      rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel, hcycB_len,
        ← hn, ← Nat.card_eq_fintype_card]
    have hcard_fin : cycB.support.tail.toFinset.card = Fintype.card ↥B := by
      rw [List.toFinset_card_of_nodup hcycB.support_nodup, hlen_tail]
    have huniv : cycB.support.tail.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard_fin
    have hz_tail : z ∈ cycB.support.tail := by
      rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ z
    exact List.mem_of_mem_tail hz_tail
  have htop : cycB.toSubgraph = ⊤ := by
    refine Subgraph.ext (Set.ext fun z ↦ by
      simp only [Subgraph.verts_top, Set.mem_univ, iff_true]
      exact hverts z) (funext₂ fun a b ↦ propext ?_)
    simp only [Subgraph.top_adj]
    refine ⟨cycB.toSubgraph.adj_sub, fun hab ↦ ?_⟩
    let S_c : Set ↥B := Subtype.val '' (cycB.toSubgraph.coe.neighborSet ⟨a, hverts a⟩)
    have hsub : S_c ⊆ (G.induce B).neighborSet a := by
      rintro z ⟨z', hz', rfl⟩
      exact cycB.toSubgraph.adj_sub ((cycB.toSubgraph.coe.mem_neighborSet _ _).mp hz')
    have hcard_Sc : S_c.ncard = 2 := by
      dsimp [S_c]
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective]
      obtain ⟨eC⟩ := isCycle_nonempty_iso_cycleGraph hcycB
      let _ : Fintype (cycB.toSubgraph.coe.neighborSet ⟨a, hverts a⟩) := Fintype.ofFinite _
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      have heq_f : (Set.toFinite (cycB.toSubgraph.coe.neighborSet ⟨a, hverts a⟩)).toFinset =
          cycB.toSubgraph.coe.neighborFinset ⟨a, hverts a⟩ := by
        ext x; simp
      rw [heq_f, cycB.toSubgraph.coe.card_neighborFinset_eq_degree]
      have h1 := eC.degree_eq ⟨a, hverts a⟩
      have h2 := cycleGraph_degree_eq_two hcycB.three_le_length (eC ⟨a, hverts a⟩)
      omega
    have hcard_G : ((G.induce B).neighborSet a).ncard = 2 := by
      let _ : Fintype ((G.induce B).neighborSet a) := Fintype.ofFinite _
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      have heq_f : (Set.toFinite ((G.induce B).neighborSet a)).toFinset =
          (G.induce B).neighborFinset a := by
        ext x; simp
      rw [heq_f, (G.induce B).card_neighborFinset_eq_degree]
      exact @hreg a (Fintype.ofFinite _)
    have heq : S_c = (G.induce B).neighborSet a :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hb_in : b ∈ S_c := heq.symm ▸ hab
    obtain ⟨b', hb', rfl⟩ := hb_in
    exact (cycB.toSubgraph.coe.mem_neighborSet _ _).mp hb'
  exact ⟨cycB, hcycB, hcycB_len, fun z ↦ ⟨hverts z, htop⟩⟩

private lemma two_reg_res_eq {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : InClassJ G k) {B : Set V} {n p : ℕ} (hn_ge2k : 2 * k ≤ n) (hp_mul : n = k * p)
    (φ₀ : G.induce B ≃g cycleGraph n) {u₀_c : ↥B} {cycB : (G.induce B).Walk u₀_c u₀_c}
    (hcycB : cycB.IsCycle) (hcycB_len : cycB.length = n)
    (hcycB_prop : ∀ z : ↥B, z ∈ cycB.toSubgraph.verts ∧ cycB.toSubgraph = ⊤)
    (R_B : Set ↥B) (hR_def : R_B = {u : ↥B | ∃ w ∉ B, G.Adj u.1 w}) :
    ∃ i₀ < k, ∀ u ∈ R_B, (φ₀ u).1 % k = i₀ := by
  subst hR_def
  by_cases hne : ({u : ↥B | ∃ w ∉ B, G.Adj u.1 w} : Set ↥B).Nonempty
  · obtain ⟨u₀, w₀, hw₀B, hu₀w₀⟩ := hne
    refine ⟨(φ₀ u₀).1 % k, Nat.mod_lt _ (by omega), fun u ⟨w, hwB, huw⟩ ↦ ?_⟩
    by_cases hu : u = u₀
    · subst hu; rfl
    · let cycG := cycB.map (Embedding.induce B).toHom
      have hcycG : cycG.IsCycle := hcycB.map Subtype.coe_injective
      have hcyc_top : cycB.toSubgraph = ⊤ := (hcycB_prop u₀).2
      have hsupp : ∀ z : ↥B, z.1 ∈ cycG.support := fun z ↦ by
        rw [Walk.support_map, List.mem_map]
        exact ⟨z, (Walk.mem_verts_toSubgraph cycB).mp (hcycB_prop z).1, rfl⟩
      have hlen_pk : cycG.length = p * k := by rw [Walk.length_map, hcycB_len, hp_mul, mul_comm]
      have hp1 : 1 ≤ p := by
        by_contra h0; have : p = 0 := by omega
        rw [this, mul_zero] at hp_mul; omega
      let φ_pk : G.induce B ≃g cycleGraph (p * k) := by
        have hnpk : n = p * k := by rw [hp_mul, mul_comm]
        exact hnpk ▸ φ₀
      let eCG : cycG.toSubgraph.coe ≃g cycleGraph (p * k) :=
        { toFun := fun z ↦ φ_pk ⟨z.1, by
            have hz := (Walk.mem_verts_toSubgraph cycG).mp z.2
            rw [Walk.support_map, List.mem_map] at hz
            obtain ⟨b, _, hbz⟩ := hz
            exact hbz ▸ b.2⟩
          invFun := fun i ↦ ⟨(φ_pk.symm i).1, (Walk.mem_verts_toSubgraph cycG).mpr (hsupp _)⟩
          left_inv := fun z ↦ Subtype.ext (by
            change (φ_pk.symm (φ_pk ⟨z.1, _⟩)).1 = z.1
            rw [φ_pk.symm_apply_apply])
          right_inv := fun i ↦ by dsimp; rw [φ_pk.apply_symm_apply]
          map_rel_iff' := fun {a b} ↦ by
            have ha_v : a.1 ∈ B := by
              have hz := (Walk.mem_verts_toSubgraph cycG).mp a.2
              rw [Walk.support_map, List.mem_map] at hz
              obtain ⟨x, _, hxz⟩ := hz; exact hxz ▸ x.2
            have hb_v : b.1 ∈ B := by
              have hz := (Walk.mem_verts_toSubgraph cycG).mp b.2
              rw [Walk.support_map, List.mem_map] at hz
              obtain ⟨x, _, hxz⟩ := hz; exact hxz ▸ x.2
            have h1 : cycG.toSubgraph.coe.Adj a b ↔
                (G.induce B).Adj ⟨a.1, ha_v⟩ ⟨b.1, hb_v⟩ := by
              constructor
              · intro h; exact cycG.toSubgraph.adj_sub h
              · intro h
                have hc_adj : cycB.toSubgraph.Adj ⟨a.1, ha_v⟩ ⟨b.1, hb_v⟩ := by
                  rw [hcyc_top]; exact h
                rw [← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at hc_adj
                change cycG.toSubgraph.Adj a.1 b.1
                rw [← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet,
                  Walk.edges_map, List.mem_map]
                exact ⟨s(⟨a.1, ha_v⟩, ⟨b.1, hb_v⟩), hc_adj, rfl⟩
            rw [h1, ← φ_pk.map_rel_iff]
            rfl }
      have hmod := cycle_iso_mod_eq_of_inClassJ hk hp1 hG hcycG hlen_pk eCG
        (hsupp u) (hsupp u₀) (fun h ↦ hu (Subtype.ext h))
        ⟨w, fun hw ↦ by
          rw [Walk.support_map, List.mem_map] at hw
          obtain ⟨z, _, hze⟩ := hw
          exact hwB (hze ▸ z.2), huw⟩
        ⟨w₀, fun hw₀ ↦ by
          rw [Walk.support_map, List.mem_map] at hw₀
          obtain ⟨z, _, hze⟩ := hw₀
          exact hw₀B (hze ▸ z.2), hu₀w₀⟩
      have hnpk : n = p * k := by rw [hp_mul, mul_comm]
      have hcongr : ∀ z : ↥B, (φ_pk z).1 = (φ₀ z).1 := fun z ↦ by
        subst hnpk; rfl
      change (φ_pk u).1 % k = (φ_pk u₀).1 % k at hmod
      rw [hcongr u, hcongr u₀] at hmod
      exact hmod
  · exact ⟨0, by omega, fun u hu ↦ (hne ⟨u, hu⟩).elim⟩

private lemma two_reg_build_isSub {V : Type*} {G : SimpleGraph V} {k n p : ℕ}
    (hk : 3 ≤ k) (hp2 : 2 ≤ p) (hp_mul : n = k * p) {B : Set V}
    (φ : G.induce B ≃g cycleGraph n)
    (hcut_sub : cutVerticesIn G B ⊆ {v : V | ∃ hvB : v ∈ B, (φ ⟨v, hvB⟩).1 % k = 0}) :
    ∃ H : Graph V V, IsSub G B k H ∧ ∀ x ∈ cutVerticesIn G B, x ∈ V(H) := by
  have hn3 : 3 ≤ n := by rw [hp_mul]; nlinarith
  let vertAt (j : ℕ) : ↥B := φ.symm ⟨(j * k) % n, Nat.mod_lt _ (by omega)⟩
  have hidx_lt : ∀ j : ℕ, j < p → j * k < n := fun j hj ↦ by
    rw [hp_mul, mul_comm k p]; exact Nat.mul_lt_mul_of_pos_right hj (by omega)
  let VH : Set V := {v : V | ∃ j : Fin p, v = (vertAt j.1).1}
  let H₀ : Graph V (Fin p) :=
    { vertexSet := VH
      edgeSet := Set.univ
      IsLink := fun e u v ↦
        (u = (vertAt e.1).1 ∧ v = (vertAt ((e.1 + 1) % p)).1) ∨
        (u = (vertAt ((e.1 + 1) % p)).1 ∧ v = (vertAt e.1).1)
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun _ ↦ ⟨(vertAt e.1).1, (vertAt ((e.1 + 1) % p)).1, Or.inl ⟨rfl, rfl⟩⟩,
         fun _ ↦ Set.mem_univ _⟩
      left_mem_of_isLink := fun e _ _ h ↦ by
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨e, rfl⟩
        · exact ⟨⟨(e.1 + 1) % p, Nat.mod_lt _ (by omega)⟩, rfl⟩ }
  have h_piece_lt : ∀ (e : E(H₀)) (t : ℕ), t < k - 1 → e.1.1 * k + 1 + t < n := fun e t ht ↦ by
    have h1 : e.1.1 * k + k ≤ p * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k e.1.2
    rw [mul_comm p k] at h1; rw [hp_mul]; omega
  let pieces (e : E(H₀)) : Set V :=
    {v : V | ∃ (t : ℕ) (ht : t < k - 1),
      v = (φ.symm ⟨e.1.1 * k + 1 + t, h_piece_lt e t ht⟩).1}
  let ep (e : E(H₀)) : V × V := ((vertAt e.1.1).1, (vertAt ((e.1.1 + 1) % p)).1)
  let att (e : E(H₀)) : V × V :=
    ((φ.symm ⟨e.1.1 * k + 1, by have := h_piece_lt e 0 (by omega); omega⟩).1,
     (φ.symm ⟨e.1.1 * k + k - 1, by have := h_piece_lt e (k - 2) (by omega); omega⟩).1)
  have hsub₀ : IsSub G B k H₀ := by
    refine (isSub_def G B k H₀).mpr ⟨hk, ?_, pieces, ep, att, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro v ⟨j, rfl⟩; exact (vertAt j.1).2
    · intro e v ⟨t, ht, hv⟩
      subst hv
      refine ⟨(φ.symm _).2, ?_⟩
      rintro ⟨j, hj⟩
      have h1 := congrArg (fun x : ↥B ↦ (φ x).1) (Subtype.ext hj)
      simp only [vertAt, RelIso.apply_symm_apply, Fin.val_mk] at h1
      rw [Nat.mod_eq_of_lt (hidx_lt j.1 j.2)] at h1
      have hmod1 : (e.1.1 * k + 1 + t) % k = 1 + t := by
        rw [show e.1.1 * k + 1 + t = (1 + t) + e.1.1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have heq_m := congrArg (· % k) h1
      rw [hmod1, Nat.mul_mod_left] at heq_m
      omega
    · intro e
      let f : Fin (k - 1) → V := fun t ↦
        (φ.symm ⟨e.1.1 * k + 1 + t.1, h_piece_lt e t.1 t.2⟩).1
      have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
        have := congrArg (fun x : ↥B ↦ (φ x).1) (Subtype.ext h)
        simp only [RelIso.apply_symm_apply, Fin.val_mk] at this
        exact Fin.ext (by omega)
      have hf_img : pieces e = Set.range f := by
        ext v
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
        · rintro ⟨⟨t, ht⟩, rfl⟩; exact ⟨t, ht, rfl⟩
      rw [hf_img]
      exact ⟨Set.toFinite _, by rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]⟩
    · intro e
      have h1 : (att e).1 ∈ pieces e := ⟨0, by omega, by simp [att]⟩
      have h2 : (att e).2 ∈ pieces e := ⟨k - 2, by omega, by simp only [att]; congr 3; omega⟩
      let ψ : pathGraph (k - 1) ≃g G.induce (pieces e) :=
        { toFun := fun t ↦ ⟨(φ.symm ⟨e.1.1 * k + 1 + t.1, h_piece_lt e t.1 t.2⟩).1,
            ⟨t.1, t.2, rfl⟩⟩
          invFun := fun v ↦ ⟨v.2.choose, v.2.choose_spec.1⟩
          left_inv := fun t ↦ Fin.ext (by
            let v : pieces e := ⟨(φ.symm ⟨e.1.1 * k + 1 + t.1, h_piece_lt e t.1 t.2⟩).1,
              ⟨t.1, t.2, rfl⟩⟩
            have hspec := v.2.choose_spec.2
            change (φ.symm ⟨e.1.1 * k + 1 + t.1, h_piece_lt e t.1 t.2⟩).1 =
              (φ.symm ⟨e.1.1 * k + 1 + v.2.choose,
                h_piece_lt e v.2.choose v.2.choose_spec.1⟩).1 at hspec
            have h := congrArg (fun x : ↥B ↦ (φ x).1) (Subtype.ext hspec)
            simp only [RelIso.apply_symm_apply, Fin.val_mk] at h
            change v.2.choose = t.1
            omega)
          right_inv := fun v ↦ Subtype.ext v.2.choose_spec.2.symm
          map_rel_iff' := fun {t₁ t₂} ↦ by
            let u₁ := φ.symm ⟨e.1.1 * k + 1 + t₁.1, h_piece_lt e t₁.1 t₁.2⟩
            let u₂ := φ.symm ⟨e.1.1 * k + 1 + t₂.1, h_piece_lt e t₂.1 t₂.2⟩
            have h_adj : G.Adj u₁.1 u₂.1 ↔ (G.induce B).Adj u₁ u₂ := Iff.rfl
            change G.Adj u₁.1 u₂.1 ↔ (pathGraph (k - 1)).Adj t₁ t₂
            rw [h_adj, ← φ.map_rel_iff]
            simp only [u₁, u₂, RelIso.apply_symm_apply, cycleGraph_adj', pathGraph_adj]
            have ht1 : t₁.1 < k - 1 := t₁.2
            have ht2 : t₂.1 < k - 1 := t₂.2
            have hlt1 : e.1.1 * k + 1 + t₁.1 < n := h_piece_lt e t₁.1 t₁.2
            have hlt2 : e.1.1 * k + 1 + t₂.1 < n := h_piece_lt e t₂.1 t₂.2
            constructor
            · rintro (h | h)
              · by_cases hle : e.1.1 * k + 1 + t₂.1 ≤ e.1.1 * k + 1 + t₁.1
                · rw [Fin.coe_sub_iff_le.mpr (show (⟨e.1.1 * k + 1 + t₂.1, hlt2⟩ : Fin n) ≤
                    ⟨e.1.1 * k + 1 + t₁.1, hlt1⟩ from hle)] at h
                  simp at h; right; omega
                · have hlt : (⟨e.1.1 * k + 1 + t₁.1, hlt1⟩ : Fin n) <
                      ⟨e.1.1 * k + 1 + t₂.1, hlt2⟩ := lt_of_not_ge (fun hle' ↦ hle hle')
                  rw [Fin.coe_sub_iff_lt.mpr hlt] at h; simp at h; omega
              · by_cases hle : e.1.1 * k + 1 + t₁.1 ≤ e.1.1 * k + 1 + t₂.1
                · rw [Fin.coe_sub_iff_le.mpr (show (⟨e.1.1 * k + 1 + t₁.1, hlt1⟩ : Fin n) ≤
                    ⟨e.1.1 * k + 1 + t₂.1, hlt2⟩ from hle)] at h
                  simp at h; left; omega
                · have hlt : (⟨e.1.1 * k + 1 + t₂.1, hlt2⟩ : Fin n) <
                      ⟨e.1.1 * k + 1 + t₁.1, hlt1⟩ := lt_of_not_ge (fun hle' ↦ hle hle')
                  rw [Fin.coe_sub_iff_lt.mpr hlt] at h; simp at h; omega
            · rintro (h | h)
              · right
                rw [Fin.coe_sub_iff_le.mpr (by
                  change e.1.1 * k + 1 + t₁.1 ≤ e.1.1 * k + 1 + t₂.1; omega)]
                simp; omega
              · left
                rw [Fin.coe_sub_iff_le.mpr (by
                  change e.1.1 * k + 1 + t₂.1 ≤ e.1.1 * k + 1 + t₁.1; omega)]
                simp; omega }
      refine ⟨ψ.symm, h1, h2, ?_, ?_⟩
      · have h_eq : ⟨(att e).1, h1⟩ = ψ ⟨0, by omega⟩ := Subtype.ext (by simp [ψ, att])
        exact congrArg Fin.val (ψ.symm_apply_eq.mpr h_eq)
      · have h_idx : e.1.1 * k + k - 1 = e.1.1 * k + 1 + (k - 2) := by omega
        have h_eq : ⟨(att e).2, h2⟩ = ψ ⟨k - 2, by omega⟩ :=
          Subtype.ext (congrArg (fun x : ↥B ↦ x.1) (congrArg φ.symm (Fin.ext h_idx)))
        exact congrArg Fin.val (ψ.symm_apply_eq.mpr h_eq)
    · intro e₁ e₂ hne
      rw [Set.disjoint_left]
      rintro v ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      have h1 := congrArg (fun x : ↥B ↦ (φ x).1) (Subtype.ext heq)
      simp only [RelIso.apply_symm_apply, Fin.val_mk] at h1
      have he_ne : e₁.1.1 ≠ e₂.1.1 := fun h ↦ hne (Subtype.ext (Fin.ext h))
      rcases lt_or_gt_of_ne he_ne with hlt | hlt
      · have hmul : e₁.1.1 * k + k ≤ e₂.1.1 * k := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hlt
        omega
      · have hmul : e₂.1.1 * k + k ≤ e₁.1.1 * k := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hlt
        omega
    · ext v
      simp only [Set.mem_iUnion, Set.mem_sdiff]
      constructor
      · rintro ⟨e, t, ht, rfl⟩
        refine ⟨(φ.symm _).2, ?_⟩
        rintro ⟨j, hj⟩
        have h1 := congrArg (fun x : ↥B ↦ (φ x).1) (Subtype.ext hj)
        simp only [vertAt, RelIso.apply_symm_apply, Fin.val_mk] at h1
        rw [Nat.mod_eq_of_lt (hidx_lt j.1 j.2)] at h1
        have hmod1 : (e.1.1 * k + 1 + t) % k = 1 + t := by
          rw [show e.1.1 * k + 1 + t = (1 + t) + e.1.1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have heq_m := congrArg (· % k) h1
        rw [hmod1, Nat.mul_mod_left] at heq_m
        omega
      · rintro ⟨hvB, hvVH⟩
        let idx := φ ⟨v, hvB⟩
        have hnot_mod : idx.1 % k ≠ 0 := by
          intro hmod
          have hidx_kp : idx.1 < p * k := by rw [← mul_comm k p, ← hp_mul]; exact idx.isLt
          have hj_lt : idx.1 / k < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr hidx_kp
          have hjeq : idx.1 = (idx.1 / k) * k := by
            have := Nat.div_add_mod idx.1 k; rw [hmod, add_zero, mul_comm] at this; exact this.symm
          apply hvVH
          refine ⟨⟨idx.1 / k, hj_lt⟩, ?_⟩
          have hsub : (⟨v, hvB⟩ : ↥B) = vertAt (idx.1 / k) := by
            apply φ.injective
            simp only [vertAt, RelIso.apply_symm_apply]
            exact Fin.ext (by
              dsimp only [Fin.val_mk]; rw [Nat.mod_eq_of_lt (hidx_lt _ hj_lt)]; exact hjeq)
          exact congrArg Subtype.val hsub
        have hidx_kp : idx.1 < p * k := by rw [← mul_comm k p, ← hp_mul]; exact idx.isLt
        have hj_lt : idx.1 / k < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr hidx_kp
        have hr_pos : 1 ≤ idx.1 % k := Nat.pos_of_ne_zero hnot_mod
        have hr_lt : idx.1 % k < k := Nat.mod_lt _ (by omega)
        let t := idx.1 % k - 1
        have ht : t < k - 1 := by omega
        refine ⟨⟨⟨idx.1 / k, hj_lt⟩, Set.mem_univ _⟩, t, ht, ?_⟩
        have hval : idx.1 = (idx.1 / k) * k + 1 + t := by
          have hdiv := Nat.div_add_mod idx.1 k; rw [mul_comm] at hdiv; dsimp [t]; omega
        have hsub : (⟨v, hvB⟩ : ↥B) =
            φ.symm ⟨(⟨⟨idx.1 / k, hj_lt⟩, Set.mem_univ _⟩ : E(H₀)).1.1 * k + 1 + t,
              h_piece_lt _ t ht⟩ := by
          apply φ.injective
          simp only [RelIso.apply_symm_apply]
          exact Fin.ext (by dsimp only [Fin.val_mk]; exact hval)
        exact congrArg Subtype.val hsub
    · intro e; exact Or.inl ⟨rfl, rfl⟩
    · rintro e w ⟨j, rfl⟩ z ⟨t, ht, hv⟩
      subst hv
      have hadj_iff : G.Adj (vertAt j.1).1 (φ.symm ⟨e.1.1 * k + 1 + t, h_piece_lt e t ht⟩).1 ↔
          (cycleGraph n).Adj ⟨j.1 * k, hidx_lt j.1 j.2⟩
            ⟨e.1.1 * k + 1 + t, h_piece_lt e t ht⟩ := by
        have h_ind : G.Adj (vertAt j.1).1 (φ.symm ⟨e.1.1 * k + 1 + t, h_piece_lt e t ht⟩).1 ↔
            (G.induce B).Adj (vertAt j.1) (φ.symm ⟨e.1.1 * k + 1 + t, h_piece_lt e t ht⟩) :=
          Iff.rfl
        rw [h_ind, ← φ.map_rel_iff]
        have hmod : (⟨(j.1 * k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨j.1 * k, hidx_lt j.1 j.2⟩ := Fin.ext (Nat.mod_eq_of_lt (hidx_lt j.1 j.2))
        simp only [vertAt, RelIso.apply_symm_apply]
        rw [hmod]
      rw [hadj_iff, cycleGraph_adj']
      have hlt_j : j.1 * k < n := hidx_lt j.1 j.2
      have hlt_z : e.1.1 * k + 1 + t < n := h_piece_lt e t ht
      have hp_le : e.1.1 * k + k ≤ n := by
        rw [hp_mul, mul_comm k p, ← Nat.succ_mul]; exact Nat.mul_le_mul_right k e.1.2
      have hv_inj : ∀ a b : Fin p, (vertAt a.1).1 = (vertAt b.1).1 → a.1 = b.1 := by
        intro a b hab
        have h1 := congrArg (fun x : ↥B ↦ (φ x).1) (Subtype.ext hab)
        simp only [vertAt, RelIso.apply_symm_apply, Fin.val_mk] at h1
        rw [Nat.mod_eq_of_lt (hidx_lt a.1 a.2), Nat.mod_eq_of_lt (hidx_lt b.1 b.2)] at h1
        exact Nat.eq_of_mul_eq_mul_right (by omega) h1
      have hz_inj : ∀ t₁ t₂ (h₁ : t₁ < k - 1) (h₂ : t₂ < k - 1),
          (φ.symm ⟨e.1.1 * k + 1 + t₁, h_piece_lt e t₁ h₁⟩).1 =
          (φ.symm ⟨e.1.1 * k + 1 + t₂, h_piece_lt e t₂ h₂⟩).1 → t₁ = t₂ := by
        intro t₁ t₂ h₁ h₂ h12
        have h := congrArg (fun x : ↥B ↦ (φ x).1) (Subtype.ext h12)
        simp only [RelIso.apply_symm_apply, Fin.val_mk] at h
        omega
      constructor
      · rintro (h | h)
        · by_cases hle : (⟨e.1.1 * k + 1 + t, hlt_z⟩ : Fin n) ≤ ⟨j.1 * k, hlt_j⟩
          · rw [Fin.coe_sub_iff_le.mpr hle] at h; dsimp at h
            have hje : e.1.1 + 1 ≤ j.1 := by
              by_contra hlt_j2
              have : j.1 ≤ e.1.1 := by omega
              have : j.1 * k ≤ e.1.1 * k := Nat.mul_le_mul_right k this
              omega
            have hje_eq : j.1 = e.1.1 + 1 := by
              by_contra hne_j
              have hmul : (e.1.1 + 2) * k ≤ j.1 * k := Nat.mul_le_mul_right k (by omega)
              rw [Nat.add_mul] at hmul
              omega
            have ht_eq : t = k - 2 := by
              rw [hje_eq, Nat.succ_mul] at h; omega
            have hj_mod : (e.1.1 + 1) % p = j.1 := by rw [← hje_eq, Nat.mod_eq_of_lt j.2]
            right; refine ⟨?_, ?_⟩
            · simp only [ep, hj_mod]
            · simp only [att]; congr 3; omega
          · have hlt_f : (⟨j.1 * k, hlt_j⟩ : Fin n) < ⟨e.1.1 * k + 1 + t, hlt_z⟩ :=
              lt_of_not_ge hle
            rw [Fin.coe_sub_iff_lt.mpr hlt_f] at h; dsimp at h
            have hj0 : j.1 = 0 := by
              by_contra hj_pos
              have : 1 ≤ j.1 := Nat.pos_of_ne_zero hj_pos
              have : k ≤ j.1 * k := Nat.le_mul_of_pos_left k this
              omega
            have he_last : e.1.1 + 1 = p := by
              by_contra hne_p
              have hle_p : e.1.1 + 1 ≤ p - 1 := by have := e.1.2; omega
              have hmul : e.1.1 * k + k ≤ (p - 1) * k := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hle_p
              have h_sub : (p - 1) * k + k = n := by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
                  mul_comm, ← hp_mul]
              omega
            have ht_eq : t = k - 2 := by rw [hj0] at h; omega
            have hj_mod : (e.1.1 + 1) % p = j.1 := by rw [he_last, Nat.mod_self, hj0]
            right; refine ⟨?_, ?_⟩
            · simp only [ep, hj_mod]
            · simp only [att]; congr 3; omega
        · by_cases hle : (⟨j.1 * k, hlt_j⟩ : Fin n) ≤ ⟨e.1.1 * k + 1 + t, hlt_z⟩
          · rw [Fin.coe_sub_iff_le.mpr hle] at h; dsimp at h
            have hej : e.1.1 ≤ j.1 := by
              by_contra hlt_ej
              have h1 : j.1 + 1 ≤ e.1.1 := by omega
              have h2 : j.1 * k + k ≤ e.1.1 * k := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k h1
              omega
            have hej_eq : j.1 = e.1.1 := by
              by_contra hne_ej
              have h1 : e.1.1 + 1 ≤ j.1 := by omega
              have h2 : e.1.1 * k + k ≤ j.1 * k := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k h1
              omega
            have ht0 : t = 0 := by rw [hej_eq] at h; omega
            left; refine ⟨?_, ?_⟩
            · simp only [ep, hej_eq]
            · simp only [att, ht0]
          · have hlt_f : (⟨e.1.1 * k + 1 + t, hlt_z⟩ : Fin n) < ⟨j.1 * k, hlt_j⟩ :=
              lt_of_not_ge hle
            rw [Fin.coe_sub_iff_lt.mpr hlt_f] at h; dsimp at h
            omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hj_eq : j.1 = e.1.1 := hv_inj j e.1 h1
          have ht0 : t = 0 := hz_inj t 0 ht (by omega) (by simpa [att] using h2)
          right
          have hle : (⟨j.1 * k, hlt_j⟩ : Fin n) ≤ ⟨e.1.1 * k + 1 + t, hlt_z⟩ := by
            change j.1 * k ≤ e.1.1 * k + 1 + t; rw [hj_eq, ht0]; omega
          rw [Fin.coe_sub_iff_le.mpr hle]; dsimp; rw [hj_eq, ht0]; omega
        · have hj_eq : j.1 = (e.1.1 + 1) % p :=
            hv_inj j ⟨(e.1.1 + 1) % p, Nat.mod_lt _ (by omega)⟩ h1
          have htk : t = k - 2 := hz_inj t (k - 2) ht (by omega) (by
            have : e.1.1 * k + k - 1 = e.1.1 * k + 1 + (k - 2) := by omega
            simpa [att, this] using h2)
          left
          by_cases hep : e.1.1 + 1 = p
          · have hj0 : j.1 = 0 := by rw [hj_eq, hep, Nat.mod_self]
            have hlt_f : (⟨j.1 * k, hlt_j⟩ : Fin n) < ⟨e.1.1 * k + 1 + t, hlt_z⟩ := by
              change j.1 * k < e.1.1 * k + 1 + t; rw [hj0, htk]; omega
            rw [Fin.coe_sub_iff_lt.mpr hlt_f]; dsimp
            have he_n : e.1.1 * k + k = n := by
              rw [← Nat.succ_mul, show e.1.1.succ = p from hep, mul_comm, ← hp_mul]
            rw [hj0, htk]; omega
          · have hlt_p : e.1.1 + 1 < p := lt_of_le_of_ne e.1.2 hep
            have hj_succ : j.1 = e.1.1 + 1 := by rw [hj_eq, Nat.mod_eq_of_lt hlt_p]
            have hle : (⟨e.1.1 * k + 1 + t, hlt_z⟩ : Fin n) ≤ ⟨j.1 * k, hlt_j⟩ := by
              change e.1.1 * k + 1 + t ≤ j.1 * k
              rw [hj_succ, htk, Nat.succ_mul]; omega
            rw [Fin.coe_sub_iff_le.mpr hle]; dsimp
            rw [hj_succ, htk, Nat.succ_mul]; omega
    · rintro u ⟨j₁, rfl⟩ v ⟨j₂, rfl⟩ hadj
      have hadj_C := φ.map_rel_iff.mpr hadj
      simp only [RelIso.apply_symm_apply, cycleGraph_adj'] at hadj_C
      have hmod1 : (⟨(j₁.1 * k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨j₁.1 * k, hidx_lt j₁.1 j₁.2⟩ := Fin.ext (Nat.mod_eq_of_lt (hidx_lt j₁.1 j₁.2))
      have hmod2 : (⟨(j₂.1 * k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨j₂.1 * k, hidx_lt j₂.1 j₂.2⟩ := Fin.ext (Nat.mod_eq_of_lt (hidx_lt j₂.1 j₂.2))
      rw [hmod1, hmod2] at hadj_C
      have hlt1 := hidx_lt j₁.1 j₁.2
      have hlt2 := hidx_lt j₂.1 j₂.2
      have hk_dvd_n : k ∣ n := ⟨p, hp_mul⟩
      have hmod_1 : ∀ (a b : Fin n), a.1 % k = 0 → b.1 % k = 0 → (a - b).1 ≠ 1 := by
        intro a b ha hb h1
        obtain ⟨qa, hqa⟩ := Nat.dvd_of_mod_eq_zero ha
        obtain ⟨qb, hqb⟩ := Nat.dvd_of_mod_eq_zero hb
        have hdvd_a : k ∣ a.1 := ⟨qa, hqa⟩
        have hdvd_b : k ∣ b.1 := ⟨qb, hqb⟩
        have hdvd1 : k ∣ 1 := by
          by_cases hle : b ≤ a
          · rw [Fin.coe_sub_iff_le.mpr hle] at h1
            rw [← h1]; exact Nat.dvd_sub hdvd_a hdvd_b
          · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)] at h1
            rw [← h1]; exact Nat.dvd_sub (Nat.dvd_add hk_dvd_n hdvd_a) hdvd_b
        exact absurd (Nat.le_of_dvd (by decide) hdvd1) (by omega)
      rcases hadj_C with h | h
      · exact hmod_1 _ _ (by simp [Nat.mul_mod_left]) (by simp [Nat.mul_mod_left]) h
      · exact hmod_1 _ _ (by simp [Nat.mul_mod_left]) (by simp [Nat.mul_mod_left]) h
    · rintro e₁ e₂ hne z₁ ⟨t₁, ht₁, rfl⟩ z₂ ⟨t₂, ht₂, rfl⟩ hadj
      have hadj_C := φ.map_rel_iff.mpr hadj
      simp only [RelIso.apply_symm_apply, cycleGraph_adj'] at hadj_C
      have hlt1 := h_piece_lt e₁ t₁ ht₁
      have hlt2 := h_piece_lt e₂ t₂ ht₂
      have he_ne : e₁.1.1 ≠ e₂.1.1 := fun h ↦ hne (Subtype.ext (Fin.ext h))
      have hsub_ne_one : ∀ (i j : Fin p) (ti tj : ℕ), i.1 ≠ j.1 → ti < k - 1 → tj < k - 1 →
          ∀ (hi_lt : i.1 * k + 1 + ti < n) (hj_lt : j.1 * k + 1 + tj < n),
          ((⟨i.1 * k + 1 + ti, hi_lt⟩ : Fin n) - ⟨j.1 * k + 1 + tj, hj_lt⟩).1 ≠ 1 := by
        intro i j ti tj hij hti htj hi_lt hj_lt h1
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have hmul' : i.1 * k + k ≤ j.1 * k := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hlt
          have hlt_fin : (⟨i.1 * k + 1 + ti, hi_lt⟩ : Fin n) <
              ⟨j.1 * k + 1 + tj, hj_lt⟩ := by
            change i.1 * k + 1 + ti < j.1 * k + 1 + tj; omega
          rw [Fin.coe_sub_iff_lt.mpr hlt_fin] at h1
          have hj_mul' : j.1 * k + k ≤ n := by
            rw [hp_mul, mul_comm k p, ← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
          dsimp at h1; omega
        · have hmul' : j.1 * k + k ≤ i.1 * k := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hlt
          have hle_fin : (⟨j.1 * k + 1 + tj, hj_lt⟩ : Fin n) ≤
              ⟨i.1 * k + 1 + ti, hi_lt⟩ := by
            change j.1 * k + 1 + tj ≤ i.1 * k + 1 + ti; omega
          rw [Fin.coe_sub_iff_le.mpr hle_fin] at h1
          dsimp at h1; omega
      rcases hadj_C with h | h
      · exact hsub_ne_one e₁.1 e₂.1 t₁ t₂ he_ne ht₁ ht₂ hlt1 hlt2 h
      · exact hsub_ne_one e₂.1 e₁.1 t₂ t₁ he_ne.symm ht₂ ht₁ hlt2 hlt1 h
  obtain ⟨H, hsub, hVH, _, _⟩ := hsub₀.exists_edgeType_self
  refine ⟨H, hsub, fun x hx ↦ ?_⟩
  rw [hVH]
  obtain ⟨hxB, hmod0⟩ := hcut_sub hx
  have h1 : (φ ⟨x, hxB⟩).1 < p * k := by rw [← mul_comm k p, ← hp_mul]; exact (φ ⟨x, hxB⟩).isLt
  have hu_lt : (φ ⟨x, hxB⟩).1 / k < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
  have hu_eq : (φ ⟨x, hxB⟩).1 = ((φ ⟨x, hxB⟩).1 / k) * k := by
    have := Nat.div_add_mod (φ ⟨x, hxB⟩).1 k
    rw [hmod0, add_zero, mul_comm] at this
    exact this.symm
  refine ⟨⟨(φ ⟨x, hxB⟩).1 / k, hu_lt⟩, ?_⟩
  have hsub_x : (⟨x, hxB⟩ : ↥B) = vertAt ((φ ⟨x, hxB⟩).1 / k) := by
    apply φ.injective
    simp only [vertAt, RelIso.apply_symm_apply]
    exact Fin.ext (by dsimp only [Fin.val_mk]; rw [Nat.mod_eq_of_lt (hidx_lt _ hu_lt)]; exact hu_eq)
  exact congrArg Subtype.val hsub_x

/-- Subdivision construction when `G.induce B` is `2`-regular (`B` is a cycle of length a
multiple of `k`). -/
theorem necessity_large_block_two_reg {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard) (hB2k : 2 * k ≤ B.ncard)
    (hreg : ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)], (G.induce B).degree v = 2) :
    ∃ H : Graph V V, IsSub G B k H ∧ ∀ x ∈ cutVerticesIn G B, x ∈ V(H) := by
  have hvc : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two
  obtain ⟨φ₀⟩ := isVertexConnected_two_reg_two_iso_cycleGraph (G.induce B) hvc hreg
  have hcard_eq : Nat.card ↥B = B.ncard := Nat.card_coe_set_eq B
  let n := Nat.card ↥B
  have hn_ge2k : 2 * k ≤ n := show 2 * k ≤ Nat.card ↥B from hcard_eq.symm ▸ hB2k
  obtain ⟨cycB, hcycB, hcycB_len, hcycB_prop⟩ := two_reg_cycle_exists hreg n rfl (by omega) φ₀
  have hdvd_n : k ∣ n := by
    have := (cycle_dvd_and_chordless_of_inClassJ hk hG hB hBk hcycB).1
    rwa [hcycB_len] at this
  obtain ⟨p, hp_mul⟩ := hdvd_n
  have hp2 : 2 ≤ p := by
    by_contra hlt
    push Not at hlt
    have hp1 : p ≤ 1 := by omega
    have hn_le : n ≤ k := by rw [hp_mul]; nlinarith
    omega
  let R_B : Set ↥B := {u : ↥B | ∃ w ∉ B, G.Adj u.1 w}
  have hcut_sub : cutVerticesIn G B ⊆ Subtype.val '' R_B := by
    intro x hx
    obtain ⟨hxB, _⟩ := mem_cutVerticesIn.mp hx
    obtain ⟨w, hw_att, hxw⟩ := exists_adj_attachmentSet_of_mem_cutVerticesIn hB.isBlock hx
    exact ⟨⟨x, hxB⟩, ⟨w, fun hwB ↦ attachmentSet_disjoint_block.le_bot ⟨hw_att, hwB⟩, hxw⟩, rfl⟩
  obtain ⟨i₀, hi₀, hi₀_mod⟩ :=
    two_reg_res_eq hk hG hn_ge2k hp_mul φ₀ hcycB hcycB_len hcycB_prop R_B rfl
  let φ : G.induce B ≃g cycleGraph n :=
    RelIso.trans φ₀ (cycleGraphShiftEquiv (n := n) (by omega) ⟨i₀, by omega⟩)
  have hR_mod0 : ∀ u ∈ R_B, (φ u).1 % k = 0 := by
    intro u hu
    have hmod0 : (φ₀ u).1 % k = i₀ := hi₀_mod u hu
    have hge : i₀ ≤ (φ₀ u).1 := by have := Nat.mod_le (φ₀ u).1 k; omega
    have hsub : (φ u).1 = (φ₀ u).1 - i₀ := by
      change (cycleGraphShiftEquiv (n := n) (by omega) ⟨i₀, by omega⟩ (φ₀ u)).1 = _
      rw [cycleGraphShiftEquiv_apply, Fin.coe_sub_iff_le.mpr hge]
    have hdiv := Nat.div_add_mod (φ₀ u).1 k
    rw [hmod0] at hdiv
    have hmul : (φ₀ u).1 - i₀ = k * ((φ₀ u).1 / k) := by omega
    rw [hsub, hmul, Nat.mul_mod_right]
  refine two_reg_build_isSub hk hp2 hp_mul φ fun x hx ↦ ?_
  obtain ⟨u, huR, rfl⟩ := hcut_sub hx
  exact ⟨u.2, hR_mod0 u huR⟩

end

end Papers.arxiv_2611_11207
