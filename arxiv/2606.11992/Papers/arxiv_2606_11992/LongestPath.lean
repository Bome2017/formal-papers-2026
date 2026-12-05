module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs
public import Papers.arxiv_2606_11992.PosaRotation
public import Papers.arxiv_2606_11992.TwoFactors

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Longest Paths in Optimal Almost Two-Factors

This module formalizes Proposition 3.15 of arXiv:2606.11992v1 (*On the
hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

In a connected balanced bipartite graph `G` on `2n` vertices (`n ≥ 2`) with `0 < L(G)`, any
non-Hamiltonian almost 2-factor `H ≤ G` attaining `ℓ(H) = L(G)` contains a balanced strongly
maximal path of length `L(G)`.

## Main declarations

* `Papers.«arxiv-2606.11992».almostTwoFactorPotential_le_max`: `ℓ(H) ≤ L(G)` for every almost
  2-factor `H ≤ G`.
* `Papers.«arxiv-2606.11992».le_maxAlmostTwoFactorPotential_of_cycle`,
  `Papers.«arxiv-2606.11992».length_lt_maxAlmostTwoFactorPotential_of_path_extension`: potential
  lower bounds from spanning cycles and path extensions.
* `Papers.«arxiv-2606.11992».longest_path_of_max_almostTwoFactor`: Proposition 3.15.

## Source correspondence

* `arxiv__1_.tex` (Section 3.4, lines 690–708).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Finset SimpleGraph

section LongestPathHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Every almost 2-factor `H ≤ G` has potential at most `maxAlmostTwoFactorPotential G`. -/
theorem almostTwoFactorPotential_le_max {H G : SimpleGraph V} (hHG : H ≤ G)
    (hH : IsAlmostTwoFactor H) :
    almostTwoFactorPotential H ≤ maxAlmostTwoFactorPotential G := by
  classical
  rw [maxAlmostTwoFactorPotential_def]
  have hmem : H ∈ (Finset.univ : Finset (SimpleGraph V)).filter fun H ↦
      H ≤ G ∧ IsAlmostTwoFactor H :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ H, hHG, hH⟩
  exact Finset.le_sup hmem

omit [DecidableEq V] in
/-- A vertex `x` on a cycle `c` in `H` has at least `2` neighbors in `H` (`c.rotate x hx`
provides distinct neighbors `snd` and `penultimate`). -/
private lemma two_le_degree_of_mem_cycle {H : SimpleGraph V} {u x : V} (c : H.Walk u u)
    (hc : c.IsCycle) (hx : x ∈ c.support) : 2 ≤ deg H x := by
  classical
  let cx := c.rotate x hx
  have hcx : cx.IsCycle := hc.rotate hx
  have hsub : ({cx.snd, cx.penultimate} : Finset V) ⊆ H.neighborFinset x := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact cx.adj_snd hcx.not_nil
    · rw [Finset.mem_singleton.mp hy']
      exact (cx.adj_penultimate hcx.not_nil).symm
  have hle : 2 ≤ H.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pair hcx.snd_ne_penultimate ▸ Finset.card_le_card hsub
  rwa [deg_eq_degree]

omit [DecidableEq V] in
/-- In a graph `H` of maximum degree at most `2`, any cycle `c` forms an entire connected
component of `H`, and every vertex on `c` has degree `2`. -/
private lemma cycle_spans_component {H : SimpleGraph V} (hdeg : ∀ v : V, deg H v ≤ 2)
    {u : V} (c : H.Walk u u) (hc : c.IsCycle) :
    (∀ x ∈ c.support, deg H x = 2) ∧
      ∀ v : V, v ∈ c.support ↔ H.connectedComponentMk v = H.connectedComponentMk u := by
  classical
  have hdeg2 : ∀ x ∈ c.support, deg H x = 2 := by
    intro x hx
    have hle : deg H x ≤ 2 := hdeg x
    have hge : 2 ≤ deg H x := two_le_degree_of_mem_cycle c hc hx
    omega
  refine ⟨hdeg2, fun v ↦ ⟨fun hv ↦ ?_, fun hvC ↦ ?_⟩⟩
  · exact (ConnectedComponent.eq.mpr (c.takeUntil v hv).reachable).symm
  · obtain ⟨q⟩ := ConnectedComponent.eq.mp hvC.symm
    have hwalk : ∀ {a b : V} (p : H.Walk a b), a ∈ c.support → b ∈ c.support := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a b d hadj _ ih =>
        intro ha_in
        apply ih
        by_contra hb_not
        let ca := c.rotate a ha_in
        have hca : ca.IsCycle := hc.rotate ha_in
        have hca_supp : ∀ z, z ∈ ca.support ↔ z ∈ c.support :=
          fun z ↦ Walk.mem_support_rotate_iff c a ha_in
        have hb1 : b ≠ ca.snd := fun h ↦
          hb_not ((hca_supp b).mp (h ▸ ca.getVert_mem_support 1))
        have hb2 : b ≠ ca.penultimate := fun h ↦
          hb_not ((hca_supp b).mp (h ▸ ca.getVert_mem_support (ca.length - 1)))
        have hsub3 : ({ca.snd, ca.penultimate, b} : Finset V) ⊆ H.neighborFinset a := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ca.adj_snd hca.not_nil
          · exact (ca.adj_penultimate hca.not_nil).symm
          · exact hadj
        have hcard3 : #({ca.snd, ca.penultimate, b} : Finset V) = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hb2.symm]
          simp [hca.snd_ne_penultimate, hb1.symm]
        have ha_deg : H.degree a = 2 := by rw [← deg_eq_degree]; exact hdeg2 a ha_in
        have : 3 ≤ H.degree a := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact hcard3 ▸ Finset.card_le_card hsub3
        omega
    exact hwalk q (Walk.start_mem_support c)

omit [DecidableEq V] in
/-- A 2-regular connected component of a graph of maximum degree at most `2` is spanned by a
simple cycle of length `componentEdgeCount H C`. -/
private lemma exists_cycle_of_two_reg_comp {H : SimpleGraph V} (hdeg : ∀ v : V, deg H v ≤ 2)
    (C : H.ConnectedComponent) (hC2 : ∀ v : V, H.connectedComponentMk v = C → deg H v = 2) :
    ∃ (u : V) (c : H.Walk u u),
      c.IsCycle ∧
      (∀ v : V, v ∈ c.support ↔ H.connectedComponentMk v = C) ∧
      c.length = componentEdgeCount H C := by
  classical
  obtain ⟨u₀, hu₀⟩ := C.exists_rep
  let hasPathLen : ℕ → Prop := fun l ↦
    ∃ (a b : V) (P : H.Walk a b), H.connectedComponentMk a = C ∧ P.IsPath ∧ P.length = l
  have hex0 : hasPathLen 0 := ⟨u₀, u₀, Walk.nil, hu₀, Walk.IsPath.nil, rfl⟩
  have hbound : ∀ l, hasPathLen l → l ≤ Fintype.card V := by
    rintro l ⟨a, b, P, _, hP, rfl⟩
    have hlen : P.support.length ≤ Fintype.card V := hP.support_nodup.length_le_card
    rw [Walk.length_support] at hlen
    omega
  let lMax := Nat.findGreatest hasPathLen (Fintype.card V)
  have hlMax_spec : hasPathLen lMax :=
    Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hex0
  have hlMax_max : ∀ {a b : V} (Q : H.Walk a b),
      H.connectedComponentMk a = C → Q.IsPath → Q.length ≤ lMax :=
    fun {a b} Q haC hQ ↦ Nat.le_findGreatest (hbound Q.length ⟨a, b, Q, haC, hQ, rfl⟩)
      ⟨a, b, Q, haC, hQ, rfl⟩
  obtain ⟨u, w, P, huC, hP, hPlen⟩ := hlMax_spec
  have hwC : H.connectedComponentMk w = C :=
    (ConnectedComponent.eq.mpr P.reachable).symm.trans huC
  have hw_deg : H.degree w = 2 := by rw [← deg_eq_degree]; exact hC2 w hwC
  have hP_pos : 1 ≤ P.length := by
    by_contra h0
    have hcard_pos : 0 < #(H.neighborFinset w) := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hw_deg]; omega
    obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hcard_pos
    have hadj_wz : H.Adj w z := (SimpleGraph.mem_neighborFinset H w z).mp hz_mem
    have hQ : (Walk.cons hadj_wz Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [H.ne_of_adj hadj_wz])
    have hle := hlMax_max (Walk.cons hadj_wz Walk.nil) hwC hQ
    simp at hle
    omega
  have hP_ne : ¬ P.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hex_z : ∃ z : V, H.Adj w z ∧ z ≠ P.penultimate := by
    have hsub : (H.neighborFinset w \ {P.penultimate}).Nonempty := by
      rw [← Finset.card_pos]
      have hcard_sdiff : #(H.neighborFinset w) - #({P.penultimate} : Finset V) ≤
          #(H.neighborFinset w \ {P.penultimate}) := Finset.le_card_sdiff _ _
      rw [SimpleGraph.card_neighborFinset_eq_degree, hw_deg, Finset.card_singleton] at hcard_sdiff
      omega
    obtain ⟨z, hz⟩ := hsub
    obtain ⟨hzN, hzne⟩ := Finset.mem_sdiff.mp hz
    exact ⟨z, (SimpleGraph.mem_neighborFinset H w z).mp hzN, Finset.notMem_singleton.mp hzne⟩
  obtain ⟨z, hadj_wz, hzne_pen⟩ := hex_z
  have hz_supp : z ∈ P.support := by
    by_contra hz_not
    let Q := P.append (Walk.cons hadj_wz Walk.nil)
    have hQ_path : Q.IsPath := by
      rw [Walk.isPath_def Q, Walk.support_append_eq_support_dropLast_append, Walk.support_cons,
        Walk.support_nil]
      have hsp : P.support = P.support.dropLast ++ [w] :=
        (List.dropLast_append_getLast (Walk.support_ne_nil P)).symm.trans
          (by rw [Walk.getLast_support])
      have hnd : (P.support.dropLast ++ [w]).Nodup := hsp ▸ hP.support_nodup
      rw [List.nodup_append] at hnd ⊢
      refine ⟨hnd.1, List.nodup_cons.mpr
        ⟨by simp [H.ne_of_adj hadj_wz], List.nodup_singleton _⟩, ?_⟩
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with hyw | hyz
      · rw [hyw]; exact hnd.2.2 x hx w (List.mem_singleton.mpr rfl)
      · intro hxy; rw [hxy, hyz] at hx; exact hz_not (List.dropLast_subset _ hx)
    have hle := hlMax_max Q huC hQ_path
    simp [Q, Walk.length_append, hPlen] at hle
  have hzu : z = u := by
    by_contra hzu
    have hzw : z ≠ w := H.ne_of_adj hadj_wz.symm
    let P₁ := P.takeUntil z hz_supp
    let P₂ := P.dropUntil z hz_supp
    have hspec : P₁.append P₂ = P := P.take_spec hz_supp
    have hP₁_ne : ¬ P₁.Nil := fun hnil ↦ hzu hnil.eq.symm
    have hP₂_ne : ¬ P₂.Nil := fun hnil ↦ hzw hnil.eq
    have hP_nd : (P₁.support ++ P₂.support.tail).Nodup := by
      rw [← Walk.support_append, hspec]; exact hP.support_nodup
    have h1 : P₁.penultimate ∈ P₁.support :=
      List.dropLast_subset _ (P₁.penultimate_mem_dropLast_support hP₁_ne)
    have h2 : P₂.snd ∈ P₂.support.tail := P₂.snd_mem_tail_support hP₂_ne
    have ha₁_ne_a₂ : P₁.penultimate ≠ P₂.snd := (List.nodup_append.mp hP_nd).2.2 _ h1 _ h2
    have ha₁_ne_w : P₁.penultimate ≠ w := by
      intro heq
      exact (List.nodup_append.mp hP_nd).2.2 _ h1 _ (P₂.end_mem_tail_support hP₂_ne) heq
    have ha₂_ne_w : P₂.snd ≠ w := by
      intro hsnd_w
      have hP₂_len : P₂.length = 1 := by
        have h1le : 1 ≤ P₂.length := Walk.not_nil_iff_lt_length.mp hP₂_ne
        exact ((hP.dropUntil hz_supp).getVert_injOn h1le (le_rfl : P₂.length ≤ P₂.length)
          (hsnd_w.trans P₂.getVert_length.symm)).symm
      have hPlen_eq : P.length = P₁.length + 1 := by
        have := congrArg Walk.length hspec
        rw [Walk.length_append, hP₂_len] at this
        exact this.symm
      have hpen_eq : P.penultimate = z := by
        change P.getVert (P.length - 1) = z
        rw [hPlen_eq, Nat.add_sub_cancel, ← hspec, Walk.getVert_append,
          ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, Walk.getVert_zero]
      exact hzne_pen hpen_eq.symm
    have hsub3 : ({P₁.penultimate, P₂.snd, w} : Finset V) ⊆ H.neighborFinset z := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (P₁.adj_penultimate hP₁_ne).symm
      · exact P₂.adj_snd hP₂_ne
      · exact hadj_wz.symm
    have hcard3 : #({P₁.penultimate, P₂.snd, w} : Finset V) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair ha₂_ne_w]
      simp [ha₁_ne_a₂, ha₁_ne_w]
    have hdeg3 : 3 ≤ deg H z := by
      have : 3 ≤ H.degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact hcard3 ▸ Finset.card_le_card hsub3
      rwa [deg_eq_degree]
    have := hdeg z
    omega
  subst hzu
  have hP_len2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by omega
    have hpen_z : P.penultimate = z := by
      change P.getVert (P.length - 1) = z; rw [h1]; simp
    exact hzne_pen hpen_z.symm
  let c : H.Walk z z := P.append (Walk.cons hadj_wz Walk.nil)
  have hc_cyc : c.IsCycle := by
    refine hP.isCycle_append (Walk.IsPath.cons Walk.IsPath.nil (by simp [H.ne_of_adj hadj_wz]))
      (fun x hx1 hx2 ↦ ?_) (Or.inl (by omega))
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hx2
    subst hx2
    have hnd := hP.support_nodup
    rw [← Walk.cons_support_tail hP_ne, Walk.support_tail_of_not_nil P hP_ne,
      List.nodup_cons] at hnd
    exact hnd.1 hx1
  have hc_supp : ∀ x, x ∈ c.support ↔ H.connectedComponentMk x = C := fun x ↦
    (cycle_spans_component hdeg c hc_cyc).2 x |>.trans ⟨(·.trans huC), (·.trans huC.symm)⟩
  refine ⟨z, c, hc_cyc, hc_supp, ?_⟩
  have he_eq : ((edgeFin H).filter fun e ↦ ∀ v ∈ e, H.connectedComponentMk v = C) =
      c.edges.toFinset := by
    ext e
    simp only [Finset.mem_filter, mem_edgeFin_iff, List.mem_toFinset]
    constructor
    · rintro ⟨heH, heC⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hx_in : x ∈ c.support := (hc_supp x).mpr (heC x (Sym2.mem_mk_left x y))
        let cx := c.rotate x hx_in
        have hcx_cyc : cx.IsCycle := hc_cyc.rotate hx_in
        have hsub2 : ({cx.snd, cx.penultimate} : Finset V) ⊆ H.neighborFinset x := by
          intro v hv
          rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact cx.adj_snd hcx_cyc.not_nil
          · rw [Finset.mem_singleton.mp hv']
            exact (cx.adj_penultimate hcx_cyc.not_nil).symm
        have hdeg_x : H.degree x = 2 := by
          rw [← deg_eq_degree]
          exact hC2 x (heC x (Sym2.mem_mk_left x y))
        have heq_nhd : ({cx.snd, cx.penultimate} : Finset V) = H.neighborFinset x :=
          Finset.eq_of_subset_of_card_le hsub2 (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_x,
              Finset.card_pair hcx_cyc.snd_ne_penultimate])
        have hy_mem : y ∈ ({cx.snd, cx.penultimate} : Finset V) := by
          rw [heq_nhd, SimpleGraph.mem_neighborFinset]
          exact heH
        rw [← (c.rotate_edges x hx_in).mem_iff]
        rcases Finset.mem_insert.mp hy_mem with rfl | hy'
        · exact cx.mk_start_snd_mem_edges hcx_cyc.not_nil
        · rw [Finset.mem_singleton.mp hy', Sym2.eq_swap]
          exact cx.mk_penultimate_end_mem_edges hcx_cyc.not_nil
    · intro hec
      refine ⟨c.edges_subset_edgeSet hec, fun v hv ↦ (hc_supp v).mp ?_⟩
      exact Walk.mem_support_of_mem_edges hec hv
  rw [componentEdgeCount_def, he_eq, List.toFinset_card_of_nodup hc_cyc.edges_nodup,
    Walk.length_edges c]

omit [DecidableEq V] in
/-- Replacing a union of components `U` of an almost 2-factor `H ≤ G` by a simple path
`Q : G.Walk a b` of length `≥ 1` spanning `U` produces an almost 2-factor `H' ≤ G` with
`Q.length ≤ almostTwoFactorPotential H'`. -/
private lemma path_replacement_potential {H G : SimpleGraph V} (hHG : H ≤ G) {U : Finset V}
    (hU_closed : ∀ x ∈ U, ∀ y, H.Adj x y → (x ∈ U ↔ y ∈ U))
    (hU_out_deg2 : ∀ x ∉ U, deg H x = 2)
    {a b : V} (Q : G.Walk a b) (hQ : Q.IsPath) (hQ_len : 1 ≤ Q.length)
    (hQ_supp : ∀ x, x ∈ Q.support ↔ x ∈ U) :
    ∃ H' : SimpleGraph V, H' ≤ G ∧ IsAlmostTwoFactor H' ∧
      Q.length ≤ almostTwoFactorPotential H' := by
  classical
  let H_rem : SimpleGraph V :=
    SimpleGraph.fromEdgeSet {e ∈ H.edgeSet | ∀ x ∈ e, x ∉ U}
  obtain ⟨H', hH'_eq⟩ : ∃ G' : SimpleGraph V,
      G' = H_rem ⊔ SimpleGraph.fromEdgeSet Q.edges.toFinset := ⟨_, rfl⟩
  have hH'_le : H' ≤ G := by
    rw [hH'_eq]
    refine sup_le ?_ ?_
    · intro x y hxy
      simp only [H_rem, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hxy
      exact hHG hxy.1.1
    · intro x y hxy
      simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset] at hxy
      exact Q.edges_subset_edgeSet hxy.1
  have hadj_iff : ∀ x y : V, H'.Adj x y ↔
      s(x, y) ∈ Q.edges ∨ (H.Adj x y ∧ x ∉ U) := by
    intro x y
    rw [hH'_eq]
    simp only [H_rem, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
      Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro (⟨⟨hxy, hnot⟩, _⟩ | ⟨he, _⟩)
      · exact Or.inr ⟨hxy, hnot x (Sym2.mem_mk_left x y)⟩
      · exact Or.inl he
    · rintro (he | ⟨hxy, hxU⟩)
      · exact Or.inr ⟨he, G.ne_of_adj (Q.adj_of_mem_edges he)⟩
      · refine Or.inl ⟨⟨hxy, fun z hz ↦ ?_⟩, H.ne_of_adj hxy⟩
        rcases Sym2.mem_iff.mp hz with rfl | hzy
        · exact hxU
        · subst hzy; intro hzU; exact hxU ((hU_closed z hzU x hxy.symm).mp hzU)
  have hQ_ne : ¬ Q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hdeg_out : ∀ x ∉ U, deg H' x = 2 := by
    intro x hxU
    have hnhd : H'.neighborFinset x = H.neighborFinset x := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hadj_iff]
      refine ⟨?_, fun h ↦ Or.inr ⟨h, hxU⟩⟩
      rintro (he | ⟨h, _⟩)
      · exact absurd ((hQ_supp x).mp
          (Walk.mem_support_of_mem_edges he (Sym2.mem_mk_left x y))) hxU
      · exact h
    rw [deg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, hnhd,
      SimpleGraph.card_neighborFinset_eq_degree, ← deg_eq_degree]
    exact hU_out_deg2 x hxU
  have hdeg_in : ∀ x ∈ U, deg H' x = if x = a ∨ x = b then 1 else 2 := by
    intro x hxU
    have hxQ : x ∈ Q.support := (hQ_supp x).mpr hxU
    have hnhd_sub : ∀ y : V, H'.Adj x y ↔ s(x, y) ∈ Q.edges := by
      intro y
      rw [hadj_iff]
      refine ⟨?_, Or.inl⟩
      rintro (he | ⟨_, hx_not⟩)
      · exact he
      · exact absurd hxU hx_not
    by_cases hx_end : x = a ∨ x = b
    · simp only [hx_end, ↓reduceIte]
      have h1 : H'.degree x = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        rcases hx_end with hxa | hxb
        · subst hxa
          have heq : H'.neighborFinset x = {Q.snd} := by
            ext y
            rw [SimpleGraph.mem_neighborFinset, hnhd_sub, Finset.mem_singleton]
            exact ⟨hQ.eq_snd_of_mem_edges, fun hy ↦ hy ▸ Q.mk_start_snd_mem_edges hQ_ne⟩
          rw [heq, Finset.card_singleton]
        · subst hxb
          let Qr := Q.reverse
          have hQr : Qr.IsPath := (Walk.isPath_reverse_iff Q).mpr hQ
          have hQr_ne : ¬ Qr.Nil := by simpa [Qr] using hQ_ne
          have heq : H'.neighborFinset x = {Qr.snd} := by
            ext y
            rw [SimpleGraph.mem_neighborFinset, hnhd_sub, Finset.mem_singleton]
            have he_iff : s(x, y) ∈ Q.edges ↔ s(x, y) ∈ Qr.edges := by
              simp [Qr, Walk.edges_reverse]
            rw [he_iff]
            exact ⟨hQr.eq_snd_of_mem_edges, fun hy ↦ hy ▸ Qr.mk_start_snd_mem_edges hQr_ne⟩
          rw [heq, Finset.card_singleton]
      rw [deg_eq_degree]; exact h1
    · simp only [hx_end, ↓reduceIte]
      push Not at hx_end
      let Q₁ := Q.takeUntil x hxQ
      let Q₂ := Q.dropUntil x hxQ
      have hspecQ : Q₁.append Q₂ = Q := Q.take_spec hxQ
      have hQ₁_ne : ¬ Q₁.Nil := fun hnil ↦ hx_end.1 hnil.eq.symm
      have hQ₂_ne : ¬ Q₂.Nil := fun hnil ↦ hx_end.2 hnil.eq
      have h2 : H'.degree x = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have heq_s : H'.neighborFinset x = {Q₁.penultimate, Q₂.snd} := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, hnhd_sub, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun he ↦ ?_, fun hy ↦ ?_⟩
          · rw [← hspecQ, Walk.edges_append, List.mem_append] at he
            rcases he with he1 | he2
            · left
              let Q₁r := Q₁.reverse
              have hQ₁r : Q₁r.IsPath := (Walk.isPath_reverse_iff Q₁).mpr (hQ.takeUntil hxQ)
              have he1r : s(x, y) ∈ Q₁r.edges := by simp [Q₁r, Walk.edges_reverse, he1]
              exact (hQ₁r.eq_snd_of_mem_edges he1r).trans Q₁.snd_reverse
            · right
              exact (hQ.dropUntil hxQ).eq_snd_of_mem_edges he2
          · rw [← hspecQ, Walk.edges_append, List.mem_append]
            rcases hy with rfl | rfl
            · exact Or.inl (Sym2.eq_swap ▸ Q₁.mk_penultimate_end_mem_edges hQ₁_ne)
            · exact Or.inr (Q₂.mk_start_snd_mem_edges hQ₂_ne)
        have hndQ : (Q₁.support ++ Q₂.support.tail).Nodup := by
          rw [← Walk.support_append, hspecQ]; exact hQ.support_nodup
        have h1 : Q₁.penultimate ∈ Q₁.support :=
          List.dropLast_subset _ (Q₁.penultimate_mem_dropLast_support hQ₁_ne)
        have h2s : Q₂.snd ∈ Q₂.support.tail := Q₂.snd_mem_tail_support hQ₂_ne
        rw [heq_s, Finset.card_pair ((List.nodup_append.mp hndQ).2.2 _ h1 _ h2s)]
      rw [deg_eq_degree]; exact h2
  have hH'_almost : IsAlmostTwoFactor H' := by
    refine ⟨fun x ↦ ?_, fun x y hx hy ↦ ?_⟩
    · by_cases hxU : x ∈ U
      · rw [hdeg_in x hxU]; split_ifs <;> omega
      · rw [hdeg_out x hxU]
    · have hxU : x ∈ U := by by_contra hnot; have := hdeg_out x hnot; omega
      have hyU : y ∈ U := by by_contra hnot; have := hdeg_out y hnot; omega
      have hreach_a : ∀ z ∈ U, H'.Reachable a z := by
        intro z hzU
        have hzQ : z ∈ Q.support := (hQ_supp z).mpr hzU
        refine ⟨(Q.takeUntil z hzQ).transfer H' fun e he ↦ ?_⟩
        induction e using Sym2.ind with
        | _ p q' =>
          exact (hadj_iff p q').mpr (Or.inl (Walk.edges_takeUntil_subset_edges Q hzQ he))
      exact (hreach_a x hxU).symm.trans (hreach_a y hyU)
  have ha_in : a ∈ U := (hQ_supp a).mp (Walk.start_mem_support Q)
  have ha_deg : deg H' a = 1 := by simp [hdeg_in a ha_in]
  have hnot2 : ¬ IsTwoFactor H' := fun h2 ↦ by have := h2 a; omega
  have hpot : Q.length ≤ almostTwoFactorPotential H' := by
    simp only [almostTwoFactorPotential_def, dite_eq_right (fun h ↦ absurd h hnot2)]
    split_ifs with hS_ne
    · have hch_eq : H'.connectedComponentMk hS_ne.choose = H'.connectedComponentMk a := by
        have hch_deg : deg H' hS_ne.choose < 2 := (Finset.mem_filter.mp hS_ne.choose_spec).2
        exact ConnectedComponent.sound (hH'_almost.2 _ _ hch_deg (by omega))
      rw [hch_eq, componentEdgeCount_def]
      have hsub_ed : Q.edges.toFinset ⊆ (edgeFin H').filter fun e ↦
          ∀ w ∈ e, H'.connectedComponentMk w = H'.connectedComponentMk a := by
        intro e he
        rw [List.mem_toFinset] at he
        refine Finset.mem_filter.mpr ⟨mem_edgeFin_iff.mpr ?_, fun w hw ↦ ?_⟩
        · induction e using Sym2.ind with
          | _ p q' => exact (hadj_iff p q').mpr (Or.inl he)
        · have hwQ : w ∈ Q.support := Walk.mem_support_of_mem_edges he hw
          have hreach : H'.Reachable a w :=
            ⟨(Q.takeUntil w hwQ).transfer H' fun e' he' ↦ by
              induction e' using Sym2.ind with
              | _ p q' =>
                exact (hadj_iff p q').mpr (Or.inl (Walk.edges_takeUntil_subset_edges Q hwQ he'))⟩
          exact ConnectedComponent.sound hreach.symm
      calc
        Q.length = Q.edges.length := (Walk.length_edges Q).symm
        _ = #Q.edges.toFinset := (List.toFinset_card_of_nodup hQ.edges_nodup).symm
        _ ≤ #((edgeFin H').filter fun e ↦
            ∀ v ∈ e, H'.connectedComponentMk v = H'.connectedComponentMk a) :=
          Finset.card_le_card hsub_ed
    · exact absurd ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩⟩ hS_ne
  exact ⟨H', hH'_le, hH'_almost, hpot⟩

omit [DecidableEq V] in
/-- Any cycle in `R' ≥ H` spanning the unique path component `C₀` of an almost 2-factor `H`
gives a 2-factor witness with `C.length ≤ maxAlmostTwoFactorPotential R'`. -/
theorem le_maxAlmostTwoFactorPotential_of_cycle {H R' : SimpleGraph V}
    (hHR' : H ≤ R') (hH_almost : IsAlmostTwoFactor H)
    {u₀ : V} (hu₀_deg : deg H u₀ < 2)
    {x : V} (C : R'.Walk x x) (hC_cyc : C.IsCycle)
    (hC_supp : ∀ y, y ∈ C.support ↔ H.connectedComponentMk y = H.connectedComponentMk u₀) :
    C.length ≤ maxAlmostTwoFactorPotential R' := by
  classical
  let C₀ := H.connectedComponentMk u₀
  let H_rem : SimpleGraph V :=
    SimpleGraph.fromEdgeSet {e ∈ H.edgeSet | ∀ y ∈ e, H.connectedComponentMk y ≠ C₀}
  obtain ⟨H', hH'_eq⟩ : ∃ G' : SimpleGraph V,
      G' = H_rem ⊔ SimpleGraph.fromEdgeSet C.edges.toFinset := ⟨_, rfl⟩
  have hH'_le : H' ≤ R' := by
    rw [hH'_eq]
    refine sup_le ?_ ?_
    · intro a b hab
      simp only [H_rem, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hab
      exact hHR' hab.1.1
    · intro a b hab
      simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset] at hab
      exact C.edges_subset_edgeSet hab.1
  have hadj_iff : ∀ a b : V, H'.Adj a b ↔
      s(a, b) ∈ C.edges ∨ (H.Adj a b ∧ H.connectedComponentMk a ≠ C₀) := by
    intro a b
    rw [hH'_eq]
    simp only [H_rem, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
      Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro (⟨⟨hab, hnot⟩, _⟩ | ⟨he, _⟩)
      · exact Or.inr ⟨hab, hnot a (Sym2.mem_mk_left a b)⟩
      · exact Or.inl he
    · rintro (he | ⟨hab, haC⟩)
      · exact Or.inr ⟨he, R'.ne_of_adj (C.adj_of_mem_edges he)⟩
      · refine Or.inl ⟨⟨hab, fun y hy ↦ ?_⟩, H.ne_of_adj hab⟩
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact haC
        · exact fun hyC ↦ haC ((ConnectedComponent.sound (Adj.reachable hab)).trans hyC)
  have h2F' : IsTwoFactor H' := by
    intro w
    by_cases hwC : H.connectedComponentMk w = C₀
    · have hwC_in : w ∈ C.support := (hC_supp w).mpr hwC
      have hge2 : 2 ≤ H'.degree w := by
        let Cw := C.rotate w hwC_in
        have hCw_cyc : Cw.IsCycle := hC_cyc.rotate hwC_in
        let C_H' : H'.Walk w w := Cw.transfer H' fun e he ↦ by
          induction e using Sym2.ind with
          | _ p q' =>
            exact (hadj_iff p q').mpr (Or.inl ((C.rotate_edges w hwC_in).mem_iff.mp he))
        have hCH'_cyc : C_H'.IsCycle := by
          rw [Walk.isCycle_def]
          refine ⟨(Walk.isTrail_def C_H').mpr ?_, ?_, ?_⟩
          · simpa [C_H', Walk.edges_transfer _] using hCw_cyc.edges_nodup
          · intro hnil
            have hlen0 : C_H'.length = 0 := by rw [hnil]; rfl
            rw [Walk.length_transfer] at hlen0
            exact hCw_cyc.not_nil (Walk.length_eq_zero_iff.mp hlen0)
          · simpa [C_H', Walk.support_transfer _] using hCw_cyc.support_nodup
        have hdeg_ch : 2 ≤ deg H' w :=
          two_le_degree_of_mem_cycle C_H' hCH'_cyc (Walk.start_mem_support C_H')
        rwa [deg_eq_degree] at hdeg_ch
      have hle2 : H'.degree w ≤ 2 := by
        let cw := C.rotate w hwC_in
        have hcw_cyc : cw.IsCycle := hC_cyc.rotate hwC_in
        have hsub : H'.neighborFinset w ⊆ {cw.snd, cw.penultimate} := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset, hadj_iff] at hy
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hy with he | ⟨_, hnot⟩
          · have hcw_ed : s(w, y) ∈ cw.edges := (C.rotate_edges w hwC_in).mem_iff.mpr he
            exact hcw_cyc.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hcw_ed
          · exact absurd hwC hnot
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hdeg_eq : H'.degree w = 2 := by omega
      rw [deg_eq_degree]; exact hdeg_eq
    · have heq_nhd : H'.neighborFinset w = H.neighborFinset w := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hadj_iff]
        refine ⟨?_, fun h ↦ Or.inr ⟨h, hwC⟩⟩
        rintro (he | ⟨h, _⟩)
        · exact absurd ((hC_supp w).mp (Walk.mem_support_of_mem_edges he (Sym2.mem_mk_left w y)))
            hwC
        · exact h
      have hdeg2 : H.degree w = 2 := by
        by_contra hnot2
        have hw_lt : deg H w < 2 := Nat.lt_of_le_of_ne (hH_almost.1 w) hnot2
        exact hwC (ConnectedComponent.sound (hH_almost.2 w u₀ hw_lt hu₀_deg))
      have hdeg_eq : H'.degree w = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, heq_nhd,
          SimpleGraph.card_neighborFinset_eq_degree, hdeg2]
      rw [deg_eq_degree]; exact hdeg_eq
  have hpot' : C.length ≤ almostTwoFactorPotential H' := by
    simp only [almostTwoFactorPotential_def, h2F']
    let Cx := H'.connectedComponentMk x
    have hsub_ed : C.edges.toFinset ⊆
        (edgeFin H').filter fun e ↦ ∀ y ∈ e, H'.connectedComponentMk y = Cx := by
      intro e he
      rw [List.mem_toFinset] at he
      refine Finset.mem_filter.mpr ⟨mem_edgeFin_iff.mpr ?_, fun y hy ↦ ?_⟩
      · induction e using Sym2.ind with | _ p q' => exact (hadj_iff p q').mpr (Or.inl he)
      · have hy_supp : y ∈ C.support := Walk.mem_support_of_mem_edges he hy
        have hreach : H'.Reachable x y :=
          ⟨(C.takeUntil y hy_supp).transfer H' fun e' he' ↦ by
            induction e' using Sym2.ind with
            | _ p q' =>
              exact (hadj_iff p q').mpr
                (Or.inl (Walk.edges_takeUntil_subset_edges C hy_supp he'))⟩
        exact ConnectedComponent.sound hreach.symm
    have hle_sup : componentEdgeCount H' Cx ≤
        Finset.univ.sup fun C' : H'.ConnectedComponent ↦ componentEdgeCount H' C' :=
      Finset.le_sup (Finset.mem_univ Cx)
    calc C.length = C.edges.length := (Walk.length_edges C).symm
      _ = #C.edges.toFinset := (List.toFinset_card_of_nodup hC_cyc.edges_nodup).symm
      _ ≤ #((edgeFin H').filter fun e ↦ ∀ y ∈ e, H'.connectedComponentMk y = Cx) :=
        Finset.card_le_card hsub_ed
      _ ≤ Finset.univ.sup fun C' : H'.ConnectedComponent ↦ componentEdgeCount H' C' := hle_sup
  exact hpot'.trans (almostTwoFactorPotential_le_max hH'_le h2F'.isAlmostTwoFactor)

omit [DecidableEq V] in
/-- Extending a simple path `Q : R'.Walk a b` spanning the unique path component `C₀` of an
almost 2-factor `H ≤ R'` by an edge `b — z` (`z ∉ V(Q)`) merges `C₀` with the 2-regular cycle
component of `z` to yield `Q.length < maxAlmostTwoFactorPotential R'`. -/
theorem length_lt_maxAlmostTwoFactorPotential_of_path_extension
    {H R' : SimpleGraph V} (hHR' : H ≤ R') (hH_almost : IsAlmostTwoFactor H)
    {u₀ : V} (hu₀_deg : deg H u₀ < 2)
    {a b : V} (Q : R'.Walk a b) (hQ_path : Q.IsPath)
    (hQ_spans : ∀ w : V, w ∈ Q.support ↔ H.connectedComponentMk w = H.connectedComponentMk u₀)
    {z : V} (hz_not : z ∉ Q.support) (hadj_bz : R'.Adj b z) :
    Q.length < maxAlmostTwoFactorPotential R' := by
  classical
  let C₀ := H.connectedComponentMk u₀
  let Cz := H.connectedComponentMk z
  have hCz_ne : Cz ≠ C₀ := fun h ↦ hz_not ((hQ_spans z).mpr h)
  have hCz2 : ∀ w, H.connectedComponentMk w = Cz → deg H w = 2 := by
    intro w hwC; by_contra hnot2
    have hw_lt : deg H w < 2 := Nat.lt_of_le_of_ne (hH_almost.1 w) hnot2
    exact hCz_ne (hwC.symm.trans (ConnectedComponent.sound (hH_almost.2 w u₀ hw_lt hu₀_deg)))
  obtain ⟨w_z, C_z, hCz_cyc, hCz_supp, _⟩ := exists_cycle_of_two_reg_comp hH_almost.1 Cz hCz2
  have hz_in_Cz : z ∈ C_z.support := (hCz_supp z).mpr rfl
  let R_z := (C_z.rotate z hz_in_Cz).dropLast
  have hRz_cyc : (C_z.rotate z hz_in_Cz).IsCycle := hCz_cyc.rotate hz_in_Cz
  have hRz_supp : ∀ w, w ∈ R_z.support ↔ H.connectedComponentMk w = Cz := by
    intro w
    rw [Walk.support_dropLast hRz_cyc.not_nil]
    refine ⟨fun hw ↦ (hCz_supp w).mp ((Walk.mem_support_rotate_iff C_z z hz_in_Cz).mp
      (List.dropLast_subset _ hw)), fun hwC ↦ ?_⟩
    have hw_rot : w ∈ (C_z.rotate z hz_in_Cz).support :=
      (Walk.mem_support_rotate_iff C_z z hz_in_Cz).mpr ((hCz_supp w).mpr hwC)
    rw [← Walk.support_dropLast_concat hRz_cyc.not_nil, Walk.support_dropLast hRz_cyc.not_nil,
      List.mem_append, List.mem_singleton] at hw_rot
    rcases hw_rot with h1 | hwz
    · exact h1
    · subst hwz
      rw [← Walk.support_dropLast hRz_cyc.not_nil]
      exact Walk.start_mem_support R_z
  let Q_ext : R'.Walk a (C_z.rotate z hz_in_Cz).penultimate :=
    Q.append (Walk.cons hadj_bz (R_z.mapLe hHR'))
  have hQ_ext_path : Q_ext.IsPath := by
    rw [Walk.isPath_def Q_ext, Walk.support_append_eq_support_dropLast_append,
      Walk.support_cons, Walk.support_mapLe_eq_support]
    have hspQ : Q.support = Q.support.dropLast ++ [b] :=
      (List.dropLast_append_getLast (Walk.support_ne_nil Q)).symm.trans
        (by rw [Walk.getLast_support])
    have hndQ : Q.support.Nodup := hQ_path.support_nodup
    rw [hspQ, List.nodup_append] at hndQ
    rw [List.nodup_append]
    refine ⟨hndQ.1, List.nodup_cons.mpr ⟨fun hbR ↦ by
      have hbC₀ : H.connectedComponentMk b = C₀ := (hQ_spans b).mp (Walk.end_mem_support Q)
      exact hCz_ne (((hRz_supp b).mp hbR).symm.trans hbC₀),
      hRz_cyc.isPath_dropLast.support_nodup⟩, fun x hx y hy ↦ ?_⟩
    have hxC₀ : H.connectedComponentMk x = C₀ :=
      (hQ_spans x).mp (List.dropLast_subset _ hx)
    simp only [List.mem_cons] at hy
    rcases hy with hyb | hyR
    · subst hyb; exact hndQ.2.2 x hx _ (List.mem_singleton.mpr rfl)
    · rintro rfl; exact hCz_ne (((hRz_supp x).mp hyR).symm.trans hxC₀)
  let U : Finset V := Finset.univ.filter fun w : V ↦
    H.connectedComponentMk w = C₀ ∨ H.connectedComponentMk w = Cz
  have hU_closed : ∀ x ∈ U, ∀ y, H.Adj x y → (x ∈ U ↔ y ∈ U) := by
    rintro x _ y hxy
    have heqC : H.connectedComponentMk y = H.connectedComponentMk x :=
      ConnectedComponent.sound (Adj.reachable hxy.symm)
    simp [U, heqC]
  have hU_out : ∀ w ∉ U, deg H w = 2 := by
    intro w hwU
    have hwC : H.connectedComponentMk w ≠ C₀ := fun h ↦
      hwU (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inl h⟩)
    by_contra hnot2
    have hw_lt : deg H w < 2 := Nat.lt_of_le_of_ne (hH_almost.1 w) hnot2
    exact hwC (ConnectedComponent.sound (hH_almost.2 w u₀ hw_lt hu₀_deg))
  have hQ_ext_len1 : 1 ≤ Q_ext.length := by
    simp [Q_ext, Walk.length_append, Walk.length_cons]; omega
  have hQ_ext_supp : ∀ w, w ∈ Q_ext.support ↔ w ∈ U := by
    intro w
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Q_ext, Walk.support_append,
      Walk.support_cons, Walk.support_mapLe_eq_support, List.tail_cons, List.mem_append]
    refine ⟨?_, ?_⟩
    · rintro (hw | hw)
      · exact Or.inl ((hQ_spans w).mp hw)
      · exact Or.inr ((hRz_supp w).mp hw)
    · rintro (hwC₀ | hwCz)
      · exact Or.inl ((hQ_spans w).mpr hwC₀)
      · exact Or.inr ((hRz_supp w).mpr hwCz)
  obtain ⟨H', hH'_le, hH'_almost, hpot'⟩ :=
    path_replacement_potential hHR' hU_closed hU_out Q_ext hQ_ext_path hQ_ext_len1 hQ_ext_supp
  have hRz_len : R_z.length = C_z.length - 1 := by rw [Walk.length_dropLast, Walk.length_rotate]
  have hCz_len3 : 3 ≤ C_z.length := hCz_cyc.three_le_length
  have hlen_ext : Q_ext.length = Q.length + 1 + R_z.length := by
    simp [Q_ext, Walk.length_append, Walk.length_cons]; omega
  have hle_max := almostTwoFactorPotential_le_max hH'_le hH'_almost
  omega

/-- **Proposition 3.15**:
In a connected balanced bipartite graph `G` on `2n` vertices (`n ≥ 2`) with `0 < L(G)`, any
non-Hamiltonian almost 2-factor `H ≤ G` attaining `ℓ(H) = L(G)` contains a balanced strongly
maximal path of length `L(G)`. -/
theorem longest_path_of_max_almostTwoFactor {G H : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hn : 2 ≤ n) (hconn : G.Connected)
    (hHG : H ≤ G) (hH_almost : IsAlmostTwoFactor H) (hH_notHam : ¬ H.IsHamiltonian)
    (hH_max : almostTwoFactorPotential H = maxAlmostTwoFactorPotential G)
    (hL_pos : 0 < maxAlmostTwoFactorPotential G) :
    ∃ (u v : V) (P : H.Walk u v),
      P.IsPath ∧
      P.length = maxAlmostTwoFactorPotential G ∧
      #(P.support.toFinset ∩ A) = #(P.support.toFinset ∩ B) ∧
      IsStronglyMaximalPath G (P.map (SimpleGraph.Hom.ofLE hHG)) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := hbal.card_eq; omega)
  -- Step 1: Rule out `IsTwoFactor H` via `path_replacement_potential`.
  have hnot_twoFactor : ¬ IsTwoFactor H := by
    intro h2F
    have hpot_eq : almostTwoFactorPotential H =
        Finset.univ.sup fun C : H.ConnectedComponent ↦ componentEdgeCount H C := by
      simp [almostTwoFactorPotential_def, h2F]
    have hne_comp : (Finset.univ : Finset H.ConnectedComponent).Nonempty := by
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      exact ⟨H.connectedComponentMk v₀, Finset.mem_univ _⟩
    obtain ⟨Cstar, _, hCstar_max⟩ :=
      Finset.exists_max_image Finset.univ (fun C : H.ConnectedComponent ↦ componentEdgeCount H C)
        hne_comp
    have hCstar_len : componentEdgeCount H Cstar = maxAlmostTwoFactorPotential G := by
      rw [← hH_max, hpot_eq]
      exact le_antisymm (Finset.le_sup (Finset.mem_univ Cstar))
        (Finset.sup_le fun C _ ↦ hCstar_max C (Finset.mem_univ C))
    obtain ⟨u_s, Qstar, hQstar_cyc, hQstar_supp, hQstar_len⟩ :=
      exists_cycle_of_two_reg_comp hH_almost.1 Cstar (fun v _ ↦ h2F v)
    obtain ⟨w₀, hw₀_not⟩ : ∃ w₀ : V, w₀ ∉ Qstar.support := by
      by_contra hall; push Not at hall
      exact hH_notHam
        (Qstar.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
          ⟨hQstar_cyc, hall⟩).isHamiltonian
    obtain ⟨q⟩ := hconn u_s w₀
    have hex_bridge : ∃ u v : V, u ∈ Qstar.support ∧ v ∉ Qstar.support ∧ G.Adj u v := by
      have hwalk : ∀ {a b : V} (p : G.Walk a b), a ∈ Qstar.support → b ∉ Qstar.support →
          ∃ u v : V, u ∈ Qstar.support ∧ v ∉ Qstar.support ∧ G.Adj u v := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact absurd ha hb
        | @cons a b d hadj _ ih =>
          intro ha hd
          by_cases hb : b ∈ Qstar.support
          · exact ih hb hd
          · exact ⟨a, b, ha, hb, hadj⟩
      exact hwalk q (Walk.start_mem_support Qstar) hw₀_not
    obtain ⟨u, v, hu_Qs, hv_Qs, hadj_uv⟩ := hex_bridge
    let C' := H.connectedComponentMk v
    have hC'_ne : C' ≠ Cstar := fun h ↦ hv_Qs ((hQstar_supp v).mpr h)
    obtain ⟨u', Q', hQ'_cyc, hQ'_supp, _⟩ :=
      exists_cycle_of_two_reg_comp hH_almost.1 C' (fun w _ ↦ h2F w)
    have hv_Q' : v ∈ Q'.support := (hQ'_supp v).mpr rfl
    let R₁ := (Qstar.rotate u hu_Qs).dropLast
    let R₂ := (Q'.rotate v hv_Q').dropLast
    have hR₁_cyc : (Qstar.rotate u hu_Qs).IsCycle := hQstar_cyc.rotate hu_Qs
    have hR₂_cyc : (Q'.rotate v hv_Q').IsCycle := hQ'_cyc.rotate hv_Q'
    have hR₁_supp : ∀ x, x ∈ R₁.support ↔ H.connectedComponentMk x = Cstar := by
      intro x
      rw [Walk.support_dropLast hR₁_cyc.not_nil]
      refine ⟨fun hx ↦ (hQstar_supp x).mp ((Walk.mem_support_rotate_iff Qstar u hu_Qs).mp
        (List.dropLast_subset _ hx)), fun hxC ↦ ?_⟩
      have hx_rot : x ∈ (Qstar.rotate u hu_Qs).support :=
        (Walk.mem_support_rotate_iff Qstar u hu_Qs).mpr ((hQstar_supp x).mpr hxC)
      rw [← Walk.support_dropLast_concat hR₁_cyc.not_nil, Walk.support_dropLast hR₁_cyc.not_nil,
        List.mem_append, List.mem_singleton] at hx_rot
      rcases hx_rot with hx1 | hxu
      · exact hx1
      · subst hxu
        rw [← Walk.support_dropLast hR₁_cyc.not_nil]
        exact Walk.start_mem_support R₁
    have hR₂_supp : ∀ x, x ∈ R₂.support ↔ H.connectedComponentMk x = C' := by
      intro x
      rw [Walk.support_dropLast hR₂_cyc.not_nil]
      refine ⟨fun hx ↦ (hQ'_supp x).mp ((Walk.mem_support_rotate_iff Q' v hv_Q').mp
        (List.dropLast_subset _ hx)), fun hxC ↦ ?_⟩
      have hx_rot : x ∈ (Q'.rotate v hv_Q').support :=
        (Walk.mem_support_rotate_iff Q' v hv_Q').mpr ((hQ'_supp x).mpr hxC)
      rw [← Walk.support_dropLast_concat hR₂_cyc.not_nil, Walk.support_dropLast hR₂_cyc.not_nil,
        List.mem_append, List.mem_singleton] at hx_rot
      rcases hx_rot with hx1 | hxv
      · exact hx1
      · subst hxv
        rw [← Walk.support_dropLast hR₂_cyc.not_nil]
        exact Walk.start_mem_support R₂
    let Q_big : G.Walk (Qstar.rotate u hu_Qs).penultimate (Q'.rotate v hv_Q').penultimate :=
      (R₁.reverse.mapLe hHG).append (Walk.cons hadj_uv (R₂.mapLe hHG))
    have hQ_big_path : Q_big.IsPath := by
      rw [Walk.isPath_def Q_big, Walk.support_append_eq_support_dropLast_append,
        Walk.support_cons, Walk.support_mapLe_eq_support, Walk.support_mapLe_eq_support,
        Walk.support_reverse]
      have hsp1 : R₁.support.reverse = R₁.support.reverse.dropLast ++ [u] :=
        (List.dropLast_append_getLast (by simp [Walk.support_ne_nil])).symm.trans (by
          rw [List.getLast_reverse, Walk.head_support])
      have hnd1 : R₁.support.reverse.Nodup :=
        List.nodup_reverse.mpr hR₁_cyc.isPath_dropLast.support_nodup
      rw [hsp1] at hnd1
      rw [List.nodup_append] at hnd1 ⊢
      refine ⟨hnd1.1, List.nodup_cons.mpr ⟨fun huR₂ ↦
        hC'_ne (((hR₂_supp u).mp huR₂).symm.trans ((hQstar_supp u).mp hu_Qs)),
        hR₂_cyc.isPath_dropLast.support_nodup⟩, fun x hx y hy ↦ ?_⟩
      have hxC : H.connectedComponentMk x = Cstar :=
        (hR₁_supp x).mp (List.mem_reverse.mp (List.dropLast_subset _ hx))
      simp only [List.mem_cons] at hy
      rcases hy with hyu | hyR₂
      · subst hyu; exact hnd1.2.2 x hx _ (List.mem_singleton.mpr rfl)
      · rintro rfl; exact hC'_ne (((hR₂_supp x).mp hyR₂).symm.trans hxC)
    let U : Finset V := Finset.univ.filter fun x : V ↦
      H.connectedComponentMk x = Cstar ∨ H.connectedComponentMk x = C'
    have hU_closed : ∀ x ∈ U, ∀ y, H.Adj x y → (x ∈ U ↔ y ∈ U) := by
      rintro x _ y hxy
      have heqC : H.connectedComponentMk y = H.connectedComponentMk x :=
        ConnectedComponent.sound (Adj.reachable hxy.symm)
      simp [U, heqC]
    have hQ_big_len1 : 1 ≤ Q_big.length := by
      simp [Q_big, Walk.length_append, Walk.length_cons]; omega
    have hQ_big_supp : ∀ x, x ∈ Q_big.support ↔ x ∈ U := by
      intro x
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Q_big, Walk.support_append,
        Walk.support_cons, Walk.support_mapLe_eq_support, Walk.support_reverse, List.tail_cons,
        List.mem_append, List.mem_reverse]
      constructor
      · rintro (hx1 | hx2)
        · exact Or.inl ((hR₁_supp x).mp hx1)
        · exact Or.inr ((hR₂_supp x).mp hx2)
      · rintro (hxC1 | hxC2)
        · exact Or.inl ((hR₁_supp x).mpr hxC1)
        · exact Or.inr ((hR₂_supp x).mpr hxC2)
    obtain ⟨H', hH'_le, hH'_almost, hpot'⟩ :=
      path_replacement_potential hHG hU_closed (fun x _ ↦ h2F x)
        Q_big hQ_big_path hQ_big_len1 hQ_big_supp
    have hQ_big_len : maxAlmostTwoFactorPotential G < Q_big.length := by
      have hlen1 : R₁.length = Qstar.length - 1 := by rw [Walk.length_dropLast, Walk.length_rotate]
      have hlen2 : R₂.length = Q'.length - 1 := by rw [Walk.length_dropLast, Walk.length_rotate]
      have hlen3 := hQ'_cyc.three_le_length
      have hlen_big : Q_big.length = R₁.length + 1 + R₂.length := by
        simp [Q_big, Walk.length_append, Walk.length_cons, Walk.length_reverse]; omega
      omega
    have := almostTwoFactorPotential_le_max hH'_le hH'_almost
    omega
  -- Step 2: `S = {v | deg H v < 2}` is nonempty and lies in a unique path component `C₀` of `H`.
  have hex_S : ∃ u₀ : V, deg H u₀ < 2 := by
    by_contra hall2; push Not at hall2
    exact hnot_twoFactor fun v ↦ le_antisymm (hH_almost.1 v) (hall2 v)
  obtain ⟨u₀, hu₀_deg⟩ := hex_S
  let C₀ := H.connectedComponentMk u₀
  let hasPathC₀ : ℕ → Prop := fun l ↦
    ∃ (a b : V) (P : H.Walk a b), H.connectedComponentMk a = C₀ ∧ P.IsPath ∧ P.length = l
  have hex0 : hasPathC₀ 0 := ⟨u₀, u₀, Walk.nil, rfl, Walk.IsPath.nil, rfl⟩
  have hbound : ∀ l, hasPathC₀ l → l ≤ Fintype.card V := by
    rintro l ⟨a, b, P, _, hP, rfl⟩
    have hlen : P.support.length ≤ Fintype.card V := hP.support_nodup.length_le_card
    rw [Walk.length_support] at hlen; omega
  let lMax := Nat.findGreatest hasPathC₀ (Fintype.card V)
  have hlMax_spec : hasPathC₀ lMax :=
    Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hex0
  have hlMax_max : ∀ {a b : V} (Q : H.Walk a b),
      H.connectedComponentMk a = C₀ → Q.IsPath → Q.length ≤ lMax :=
    fun {a b} Q haC hQ ↦ Nat.le_findGreatest (hbound Q.length ⟨a, b, Q, haC, hQ, rfl⟩)
      ⟨a, b, Q, haC, hQ, rfl⟩
  obtain ⟨u, v, P, huC₀, hP, hPlen⟩ := hlMax_spec
  have hvC₀ : H.connectedComponentMk v = C₀ :=
    (ConnectedComponent.eq.mpr P.reachable).symm.trans huC₀
  -- Any endpoint of a longest path in `C₀` must have degree `< 2`, and `P` spans `C₀`.
  have h_end_deg_lt : ∀ {x y : V} (Q : H.Walk x y),
      H.connectedComponentMk x = C₀ → Q.IsPath → Q.length = lMax → deg H y < 2 := by
    intro x y Q hxC hQ hQlen
    have hyC : H.connectedComponentMk y = C₀ :=
      (ConnectedComponent.eq.mpr Q.reachable).symm.trans hxC
    by_contra hy_ge2
    have hy_eq2 : H.degree y = 2 := by
      have := hH_almost.1 y; change H.degree y ≤ 2 at this; change ¬ H.degree y < 2 at hy_ge2; omega
    have hQ_pos : 1 ≤ Q.length := by
      by_contra h0
      have hcard_pos : 0 < #(H.neighborFinset y) := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hy_eq2]; omega
      obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hcard_pos
      have hadj_yz : H.Adj y z := (SimpleGraph.mem_neighborFinset H y z).mp hz_mem
      have hQ1 : (Walk.cons hadj_yz Walk.nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [H.ne_of_adj hadj_yz])
      have hle := hlMax_max (Walk.cons hadj_yz Walk.nil) hyC hQ1
      simp at hle; omega
    have hQ_ne : ¬ Q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hex_z : ∃ z : V, H.Adj y z ∧ z ≠ Q.penultimate := by
      have hsub : (H.neighborFinset y \ {Q.penultimate}).Nonempty := by
        rw [← Finset.card_pos]
        have hcard_sdiff : #(H.neighborFinset y) - #({Q.penultimate} : Finset V) ≤
            #(H.neighborFinset y \ {Q.penultimate}) := Finset.le_card_sdiff _ _
        rw [SimpleGraph.card_neighborFinset_eq_degree, hy_eq2, Finset.card_singleton] at hcard_sdiff
        omega
      obtain ⟨z, hz⟩ := hsub
      obtain ⟨hzN, hzne⟩ := Finset.mem_sdiff.mp hz
      exact ⟨z, (SimpleGraph.mem_neighborFinset H y z).mp hzN, Finset.notMem_singleton.mp hzne⟩
    obtain ⟨z, hadj_yz, hzne_pen⟩ := hex_z
    have hz_supp : z ∈ Q.support := by
      by_contra hz_not
      let Q' := Q.append (Walk.cons hadj_yz Walk.nil)
      have hQ'_path : Q'.IsPath := by
        rw [Walk.isPath_def Q', Walk.support_append_eq_support_dropLast_append, Walk.support_cons,
          Walk.support_nil]
        have hsp : Q.support = Q.support.dropLast ++ [y] :=
          (List.dropLast_append_getLast (Walk.support_ne_nil Q)).symm.trans
            (by rw [Walk.getLast_support])
        have hnd : (Q.support.dropLast ++ [y]).Nodup := hsp ▸ hQ.support_nodup
        rw [List.nodup_append] at hnd ⊢
        refine ⟨hnd.1, List.nodup_cons.mpr
          ⟨by simp [H.ne_of_adj hadj_yz], List.nodup_singleton _⟩, ?_⟩
        intro a ha b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hby | hbz
        · rw [hby]; exact hnd.2.2 a ha y (List.mem_singleton.mpr rfl)
        · intro hab; rw [hab, hbz] at ha; exact hz_not (List.dropLast_subset _ ha)
      have hle := hlMax_max Q' hxC hQ'_path
      simp [Q', Walk.length_append, hQlen] at hle
    by_cases hzx : z = x
    · subst hzx
      have hQ_len2 : 2 ≤ Q.length := by
        by_contra hlt
        have h1 : Q.length = 1 := by omega
        have hpen_z : Q.penultimate = z := by
          change Q.getVert (Q.length - 1) = z; rw [h1]; simp
        exact hzne_pen hpen_z.symm
      let c : H.Walk z z := Q.append (Walk.cons hadj_yz Walk.nil)
      have hc_cyc : c.IsCycle := by
        refine hQ.isCycle_append (Walk.IsPath.cons Walk.IsPath.nil (by simp [H.ne_of_adj hadj_yz]))
          (fun a ha1 ha2 ↦ ?_) (Or.inl (by omega))
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at ha2
        subst ha2
        have hnd := hQ.support_nodup
        rw [← Walk.cons_support_tail hQ_ne, Walk.support_tail_of_not_nil Q hQ_ne,
          List.nodup_cons] at hnd
        exact hnd.1 ha1
      obtain ⟨hdeg2_c, hc_comp⟩ := cycle_spans_component hH_almost.1 c hc_cyc
      have hu₀_in : u₀ ∈ c.support := (hc_comp u₀).mpr hxC.symm
      have := hdeg2_c u₀ hu₀_in
      omega
    · have hzy : z ≠ y := H.ne_of_adj hadj_yz.symm
      let Q₁ := Q.takeUntil z hz_supp
      let Q₂ := Q.dropUntil z hz_supp
      have hspec : Q₁.append Q₂ = Q := Q.take_spec hz_supp
      have hQ₁_ne : ¬ Q₁.Nil := fun hnil ↦ hzx hnil.eq.symm
      have hQ₂_ne : ¬ Q₂.Nil := fun hnil ↦ hzy hnil.eq
      have hQ_nd : (Q₁.support ++ Q₂.support.tail).Nodup := by
        rw [← Walk.support_append, hspec]; exact hQ.support_nodup
      have h1 : Q₁.penultimate ∈ Q₁.support :=
        List.dropLast_subset _ (Q₁.penultimate_mem_dropLast_support hQ₁_ne)
      have h2 : Q₂.snd ∈ Q₂.support.tail := Q₂.snd_mem_tail_support hQ₂_ne
      have ha₁_ne_a₂ : Q₁.penultimate ≠ Q₂.snd := (List.nodup_append.mp hQ_nd).2.2 _ h1 _ h2
      have ha₁_ne_y : Q₁.penultimate ≠ y := by
        intro heq
        exact (List.nodup_append.mp hQ_nd).2.2 _ h1 _ (Q₂.end_mem_tail_support hQ₂_ne) heq
      have ha₂_ne_y : Q₂.snd ≠ y := by
        intro hsnd_y
        have hQ₂_len : Q₂.length = 1 := by
          have h1le : 1 ≤ Q₂.length := Walk.not_nil_iff_lt_length.mp hQ₂_ne
          exact ((hQ.dropUntil hz_supp).getVert_injOn h1le (le_rfl : Q₂.length ≤ Q₂.length)
            (hsnd_y.trans Q₂.getVert_length.symm)).symm
        have hQlen_eq : Q.length = Q₁.length + 1 := by
          have := congrArg Walk.length hspec
          rw [Walk.length_append, hQ₂_len] at this
          exact this.symm
        have hpen_eq : Q.penultimate = z := by
          change Q.getVert (Q.length - 1) = z
          rw [hQlen_eq, Nat.add_sub_cancel, ← hspec, Walk.getVert_append,
            ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, Walk.getVert_zero]
        exact hzne_pen hpen_eq.symm
      have hsub3 : ({Q₁.penultimate, Q₂.snd, y} : Finset V) ⊆ H.neighborFinset z := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact (Q₁.adj_penultimate hQ₁_ne).symm
        · exact Q₂.adj_snd hQ₂_ne
        · exact hadj_yz.symm
      have hcard3 : #({Q₁.penultimate, Q₂.snd, y} : Finset V) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair ha₂_ne_y]
        simp [ha₁_ne_a₂, ha₁_ne_y]
      have hle2 : H.degree z ≤ 2 := by rw [← deg_eq_degree]; exact hH_almost.1 z
      have hge3 : 3 ≤ H.degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hcard3 ▸ Finset.card_le_card hsub3
      omega
  have hv_deg_lt : deg H v < 2 := h_end_deg_lt P huC₀ hP hPlen
  have hu_deg_lt : deg H u < 2 :=
    h_end_deg_lt P.reverse hvC₀ ((Walk.isPath_reverse_iff P).mpr hP) (by simpa using hPlen)
  -- `P` spans `C₀`.
  have hP_spans_C₀ : ∀ x : V, x ∈ P.support ↔ H.connectedComponentMk x = C₀ := by
    intro x
    refine ⟨fun hx ↦ (ConnectedComponent.eq.mpr (P.takeUntil x hx).reachable).symm.trans huC₀,
      fun hxC ↦ ?_⟩
    obtain ⟨q⟩ := ConnectedComponent.eq.mp (huC₀.trans hxC.symm)
    have hwalk : ∀ {a b : V} (p : H.Walk a b), a ∈ P.support → b ∈ P.support := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a b d hadj_ab _ ih =>
        intro ha_in
        apply ih
        by_contra hb_not
        by_cases hau : a = u
        · subst hau
          have hQ : (Walk.cons hadj_ab.symm P).IsPath :=
            Walk.IsPath.cons (h := hadj_ab.symm) hP hb_not
          have hle := hlMax_max (Walk.cons hadj_ab.symm P)
            ((ConnectedComponent.eq.mpr hadj_ab.symm.reachable).trans huC₀) hQ
          simp [hPlen] at hle
        · by_cases hav : a = v
          · subst hav
            have hP_ne : ¬ P.Nil := fun hnil ↦ hau hnil.eq.symm
            have hadj1 : H.Adj a P.penultimate := (P.adj_penultimate hP_ne).symm
            have hpen_mem : P.penultimate ∈ P.support :=
              List.dropLast_subset _ (P.penultimate_mem_dropLast_support hP_ne)
            have hb_ne1 : b ≠ P.penultimate := fun h ↦ hb_not (h ▸ hpen_mem)
            have hsub2 : ({P.penultimate, b} : Finset V) ⊆ H.neighborFinset a := by
              intro z hz
              rw [SimpleGraph.mem_neighborFinset]
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hadj1
              · rw [Finset.mem_singleton.mp hz']; exact hadj_ab
            have hge2 : 2 ≤ H.degree a := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pair hb_ne1.symm ▸ Finset.card_le_card hsub2
            change H.degree a < 2 at hv_deg_lt; omega
          · let P₁ := P.takeUntil a ha_in
            let P₂ := P.dropUntil a ha_in
            have hspec : P₁.append P₂ = P := P.take_spec ha_in
            have hP₁_ne : ¬ P₁.Nil := fun hnil ↦ hau hnil.eq.symm
            have hP₂_ne : ¬ P₂.Nil := fun hnil ↦ hav hnil.eq
            have hP_nd : (P₁.support ++ P₂.support.tail).Nodup := by
              rw [← Walk.support_append, hspec]; exact hP.support_nodup
            have h1 : P₁.penultimate ∈ P₁.support :=
              List.dropLast_subset _ (P₁.penultimate_mem_dropLast_support hP₁_ne)
            have h2 : P₂.snd ∈ P₂.support.tail := P₂.snd_mem_tail_support hP₂_ne
            have ha₁_ne_a₂ : P₁.penultimate ≠ P₂.snd := (List.nodup_append.mp hP_nd).2.2 _ h1 _ h2
            have hmem1 : P₁.penultimate ∈ P.support := by
              rw [← hspec, Walk.support_append]; exact List.mem_append_left _ h1
            have hmem2 : P₂.snd ∈ P.support := by
              rw [← hspec, Walk.support_append]; exact List.mem_append_right _ h2
            have hb_ne1 : b ≠ P₁.penultimate := fun h ↦ hb_not (h ▸ hmem1)
            have hb_ne2 : b ≠ P₂.snd := fun h ↦ hb_not (h ▸ hmem2)
            have hsub3 : ({P₁.penultimate, P₂.snd, b} : Finset V) ⊆ H.neighborFinset a := by
              intro z hz
              rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact (P₁.adj_penultimate hP₁_ne).symm
              · exact P₂.adj_snd hP₂_ne
              · exact hadj_ab
            have hcard3 : #({P₁.penultimate, P₂.snd, b} : Finset V) = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hb_ne2.symm]
              simp [ha₁_ne_a₂, hb_ne1.symm]
            have hle2 : H.degree a ≤ 2 := by rw [← deg_eq_degree]; exact hH_almost.1 a
            have hge3 : 3 ≤ H.degree a := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact hcard3 ▸ Finset.card_le_card hsub3
            omega
    exact hwalk q (Walk.start_mem_support P)
  -- Compute `P.length = maxAlmostTwoFactorPotential G`.
  have hP_len_eq : P.length = maxAlmostTwoFactorPotential G := by
    rw [← hH_max]
    simp only [almostTwoFactorPotential_def, dite_eq_right (fun h ↦ absurd h hnot_twoFactor)]
    split_ifs with hS_ne
    · have hch_C₀ : H.connectedComponentMk hS_ne.choose = C₀ := by
        have hch_deg : deg H hS_ne.choose < 2 := (Finset.mem_filter.mp hS_ne.choose_spec).2
        exact ConnectedComponent.sound (hH_almost.2 _ _ hch_deg hu₀_deg)
      rw [hch_C₀, componentEdgeCount_def]
      have he_eq : ((edgeFin H).filter fun e ↦ ∀ x ∈ e, H.connectedComponentMk x = C₀) =
          P.edges.toFinset := by
        ext e
        simp only [Finset.mem_filter, mem_edgeFin_iff, List.mem_toFinset]
        constructor
        · rintro ⟨heH, heC⟩
          induction e using Sym2.ind with
          | _ a b =>
            have haP : a ∈ P.support := (hP_spans_C₀ a).mpr (heC a (Sym2.mem_mk_left a b))
            have hbP : b ∈ P.support := (hP_spans_C₀ b).mpr (heC b (Sym2.mem_mk_right a b))
            by_contra hnot_ed
            let ia := (P.takeUntil a haP).length
            let ib := (P.takeUntil b hbP).length
            have hia_le : ia ≤ P.length := P.length_takeUntil_le_length haP
            have hib_le : ib ≤ P.length := P.length_takeUntil_le_length hbP
            have hget_a : P.getVert ia = a := Walk.getVert_length_takeUntil haP
            have hget_b : P.getVert ib = b := Walk.getVert_length_takeUntil hbP
            have hne_ab : a ≠ b := H.ne_of_adj heH
            have hne_i : ia ≠ ib := fun h ↦ hne_ab (hget_a.symm.trans (h ▸ hget_b))
            have hex_ord : ∃ (i₁ i₂ : ℕ), i₁ + 2 ≤ i₂ ∧ i₂ ≤ P.length ∧
                H.Adj (P.getVert i₁) (P.getVert i₂) := by
              by_cases hlt : ia < ib
              · refine ⟨ia, ib, ?_, hib_le, hget_a.symm ▸ hget_b.symm ▸ heH⟩
                by_contra h1
                have hib_eq : ib = ia + 1 := by omega
                have he_mem : s(P.getVert ia, P.getVert (ia + 1)) ∈ P.edges := by
                  rw [Walk.mk_mem_edges_iff_exists]
                  exact ⟨ia, by omega, rfl⟩
                rw [← hib_eq, hget_a, hget_b] at he_mem
                exact hnot_ed he_mem
              · refine ⟨ib, ia, ?_, hia_le, hget_b.symm ▸ hget_a.symm ▸ heH.symm⟩
                by_contra h1
                have hia_eq : ia = ib + 1 := by omega
                have he_mem : s(P.getVert ib, P.getVert (ib + 1)) ∈ P.edges := by
                  rw [Walk.mk_mem_edges_iff_exists]
                  exact ⟨ib, by omega, rfl⟩
                rw [← hia_eq, hget_a, hget_b, Sym2.eq_swap] at he_mem
                exact hnot_ed he_mem
            obtain ⟨i₁, i₂, hi_gap, hi₂_le, hadj_12⟩ := hex_ord
            let x := P.getVert i₁
            let y := P.getVert i₂
            have hx_s : x ∈ P.support := P.getVert_mem_support i₁
            let Q₂ := P.dropUntil x hx_s
            have hQ₂_path : Q₂.IsPath := hP.dropUntil hx_s
            have hspQ : (P.takeUntil x hx_s).append Q₂ = P := P.take_spec hx_s
            have hlen_take : (P.takeUntil x hx_s).length = i₁ :=
              hP.getVert_injOn (P.length_takeUntil_le_length hx_s) (by omega : i₁ ≤ P.length)
                (Walk.getVert_length_takeUntil hx_s)
            have hy_Q₂ : y ∈ Q₂.support := by
              have hget_y : Q₂.getVert (i₂ - i₁) = y := by
                have h1 : P.getVert (i₁ + (i₂ - i₁)) =
                    ((P.takeUntil x hx_s).append Q₂).getVert (i₁ + (i₂ - i₁)) := by rw [hspQ]
                rw [Walk.getVert_append, ite_eq_right (by omega), hlen_take,
                  Nat.add_sub_cancel_left] at h1
                simpa [y, Nat.add_sub_of_le (by omega : i₁ ≤ i₂)] using h1.symm
              rw [← hget_y]
              exact Q₂.getVert_mem_support (i₂ - i₁)
            let R := Q₂.takeUntil y hy_Q₂
            have hR_path : R.IsPath := hQ₂_path.takeUntil hy_Q₂
            have hR_len2 : 2 ≤ R.length := by
              have hQ₂_get : Q₂.getVert R.length = y := by
                have h1 : (R.append (Q₂.dropUntil y hy_Q₂)).getVert R.length =
                    Q₂.getVert R.length := by rw [Q₂.take_spec hy_Q₂]
                rw [Walk.getVert_append, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
                  Walk.getVert_zero] at h1
                exact h1.symm
              have hP_get : P.getVert (i₁ + R.length) = y := by
                rw [← hspQ, Walk.getVert_append, ite_eq_right (by omega), hlen_take,
                  Nat.add_sub_cancel_left]
                exact hQ₂_get
              have hlen_le_Q₂ : R.length ≤ Q₂.length := Q₂.length_takeUntil_le_length hy_Q₂
              have hQ₂_len : i₁ + Q₂.length = P.length := by
                have := congrArg Walk.length hspQ
                rw [Walk.length_append, hlen_take] at this; exact this
              have hidx := hP.getVert_injOn (by omega : i₁ + R.length ≤ P.length) hi₂_le hP_get
              omega
            have hR_ne : ¬ R.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
            let c : H.Walk x x := R.append (Walk.cons hadj_12.symm Walk.nil)
            have hc_cyc : c.IsCycle := by
              refine hR_path.isCycle_append
                (Walk.IsPath.cons Walk.IsPath.nil (by simp [y, x, H.ne_of_adj hadj_12.symm]))
                (fun z hz1 hz2 ↦ ?_) (Or.inl (by omega))
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
                List.mem_singleton] at hz2
              subst hz2
              have hnd := hR_path.support_nodup
              rw [← Walk.cons_support_tail hR_ne, Walk.support_tail_of_not_nil R hR_ne,
                List.nodup_cons] at hnd
              exact hnd.1 hz1
            obtain ⟨hdeg2_c, hc_comp⟩ := cycle_spans_component hH_almost.1 c hc_cyc
            have hu₀_in : u₀ ∈ c.support := (hc_comp u₀).mpr (((hP_spans_C₀ x).mp hx_s).symm)
            have := hdeg2_c u₀ hu₀_in
            omega
        · intro hep
          refine ⟨P.edges_subset_edgeSet hep, fun x hx ↦ (hP_spans_C₀ x).mp ?_⟩
          exact Walk.mem_support_of_mem_edges hep hx
      rw [Finset.filter_congr_decidable, he_eq, List.toFinset_card_of_nodup hP.edges_nodup,
        Walk.length_edges P]
    · exact absurd ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀_deg⟩⟩ hS_ne
  -- Every component `C ≠ C₀` is 2-regular, hence a cycle in `G`, hence balanced.
  have hP_bal : #(P.support.toFinset ∩ A) = #(P.support.toFinset ∩ B) := by
    have hcomp_bal : ∀ C : H.ConnectedComponent, C ≠ C₀ →
        #((Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = C) ∩ A) =
        #((Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = C) ∩ B) := by
      intro C hC_ne
      have hC2 : ∀ x, H.connectedComponentMk x = C → deg H x = 2 := by
        intro x hxC
        by_contra hnot2
        have hx_lt : deg H x < 2 := Nat.lt_of_le_of_ne (hH_almost.1 x) hnot2
        exact hC_ne (hxC.symm.trans (ConnectedComponent.sound (hH_almost.2 x u₀ hx_lt hu₀_deg)))
      obtain ⟨w, c, hc_cyc, hc_supp, _⟩ := exists_cycle_of_two_reg_comp hH_almost.1 C hC2
      have hset_eq : (Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = C) =
          c.support.toFinset := by ext x; simp [hc_supp x]
      rw [hset_eq]
      let cG : G.Walk w w := c.mapLe hHG
      have hcG_cyc : cG.IsCycle := hc_cyc.mapLe hHG
      have hcG_supp : cG.support.toFinset = c.support.toFinset := by simp [cG]
      rw [← hcG_supp]
      let P_c := cG.dropLast
      have hPc_path : P_c.IsPath := hcG_cyc.isPath_dropLast
      have hPc_supp : P_c.support.toFinset = cG.support.toFinset := by
        ext x
        rw [Walk.support_dropLast hcG_cyc.not_nil, List.mem_toFinset, List.mem_toFinset]
        refine ⟨fun hx ↦ List.dropLast_subset _ hx, fun hx ↦ ?_⟩
        rw [← Walk.support_dropLast_concat hcG_cyc.not_nil, Walk.support_dropLast hcG_cyc.not_nil,
          List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | hxw
        · exact h1
        · subst hxw
          rw [← Walk.support_dropLast hcG_cyc.not_nil]
          exact Walk.start_mem_support P_c
      have hcG_even : Even cG.length := by
        have hadj_end : G.Adj cG.penultimate w := cG.adj_penultimate hcG_cyc.not_nil
        have hPc_len : P_c.length + 1 = cG.length := by
          rw [Walk.length_dropLast]; have := hcG_cyc.three_le_length; omega
        have hw_all : w ∈ A ∨ w ∈ B := Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ w)
        rcases hw_all with hwA | hwB
        · have hpenB : cG.penultimate ∈ B := hbal.mem_right_of_adj_left hwA hadj_end.symm
          by_contra hodd_c
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd_c
          have hpenA : cG.penultimate ∈ A := by
            rw [← P_c.getVert_length]
            exact (walk_getVert_bipartite_parity hbal.symm P_c hwA P_c.length le_rfl).1
              ⟨k, by omega⟩
          exact Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbal.1.disjoint) hpenA hpenB
        · have hpenA : cG.penultimate ∈ A := hbal.mem_left_of_adj_right hwB hadj_end
          by_contra hodd_c
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd_c
          have hpenB : cG.penultimate ∈ B := by
            rw [← P_c.getVert_length]
            exact (walk_getVert_bipartite_parity hbal P_c hwB P_c.length le_rfl).1 ⟨k, by omega⟩
          exact Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbal.1.disjoint) hpenA hpenB
      obtain ⟨m, hm⟩ := hcG_even
      have hPc_len2 : P_c.length + 1 = 2 * m := by
        rw [Walk.length_dropLast]; have := hcG_cyc.three_le_length; omega
      have hPc_card : #P_c.support.toFinset = 2 * m := by
        rw [List.toFinset_card_of_nodup hPc_path.support_nodup, Walk.length_support]; exact hPc_len2
      have hpart : P_c.support.toFinset ∩ A ∪ P_c.support.toFinset ∩ B = P_c.support.toFinset := by
        rw [← Finset.inter_union_distrib_left, hbal.2.1, Finset.inter_univ]
      have hdisj : Disjoint (P_c.support.toFinset ∩ A) (P_c.support.toFinset ∩ B) :=
        (Finset.disjoint_coe.mp hbal.1.disjoint).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have hsum_AB : #(P_c.support.toFinset ∩ A) + #(P_c.support.toFinset ∩ B) = 2 * m := by
        rw [← Finset.card_union_of_disjoint hdisj, hpart, hPc_card]
      have hw_all : w ∈ A ∨ w ∈ B := Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ w)
      have hm_le_A : m ≤ #(P_c.support.toFinset ∩ A) := by
        rcases hw_all with hwA | hwB
        · let f : Fin m → V := fun i ↦ P_c.getVert (2 * i.val)
          have hf_inj : Function.Injective f := fun i j hij ↦ by
            have hi : 2 * i.val ≤ P_c.length := by have := i.isLt; omega
            have hj : 2 * j.val ≤ P_c.length := by have := j.isLt; omega
            have := hPc_path.getVert_injOn hi hj hij
            exact Fin.ext (by omega)
          calc m = #((Finset.univ : Finset (Fin m)).image f) := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
            _ ≤ #(P_c.support.toFinset ∩ A) := Finset.card_le_card (Finset.image_subset_iff.mpr
                fun i _ ↦ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (P_c.getVert_mem_support _),
                  (walk_getVert_bipartite_parity hbal.symm P_c hwA (2 * i.val)
                    (by have := i.isLt; omega)).1 ⟨i.val, by omega⟩⟩)
        · let f : Fin m → V := fun i ↦ P_c.getVert (2 * i.val + 1)
          have hf_inj : Function.Injective f := fun i j hij ↦ by
            have hi : 2 * i.val + 1 ≤ P_c.length := by have := i.isLt; omega
            have hj : 2 * j.val + 1 ≤ P_c.length := by have := j.isLt; omega
            have := hPc_path.getVert_injOn hi hj hij
            exact Fin.ext (by omega)
          calc m = #((Finset.univ : Finset (Fin m)).image f) := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
            _ ≤ #(P_c.support.toFinset ∩ A) := Finset.card_le_card (Finset.image_subset_iff.mpr
                fun i _ ↦ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (P_c.getVert_mem_support _),
                  (walk_getVert_bipartite_parity hbal P_c hwB (2 * i.val + 1)
                    (by have := i.isLt; omega)).2 ⟨i.val, rfl⟩⟩)
      have hm_le_B : m ≤ #(P_c.support.toFinset ∩ B) := by
        rcases hw_all with hwA | hwB
        · let f : Fin m → V := fun i ↦ P_c.getVert (2 * i.val + 1)
          have hf_inj : Function.Injective f := fun i j hij ↦ by
            have hi : 2 * i.val + 1 ≤ P_c.length := by have := i.isLt; omega
            have hj : 2 * j.val + 1 ≤ P_c.length := by have := j.isLt; omega
            have := hPc_path.getVert_injOn hi hj hij
            exact Fin.ext (by omega)
          calc m = #((Finset.univ : Finset (Fin m)).image f) := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
            _ ≤ #(P_c.support.toFinset ∩ B) := Finset.card_le_card (Finset.image_subset_iff.mpr
                fun i _ ↦ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (P_c.getVert_mem_support _),
                  (walk_getVert_bipartite_parity hbal.symm P_c hwA (2 * i.val + 1)
                    (by have := i.isLt; omega)).2 ⟨i.val, rfl⟩⟩)
        · let f : Fin m → V := fun i ↦ P_c.getVert (2 * i.val)
          have hf_inj : Function.Injective f := fun i j hij ↦ by
            have hi : 2 * i.val ≤ P_c.length := by have := i.isLt; omega
            have hj : 2 * j.val ≤ P_c.length := by have := j.isLt; omega
            have := hPc_path.getVert_injOn hi hj hij
            exact Fin.ext (by omega)
          calc m = #((Finset.univ : Finset (Fin m)).image f) := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
            _ ≤ #(P_c.support.toFinset ∩ B) := Finset.card_le_card (Finset.image_subset_iff.mpr
                fun i _ ↦ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (P_c.getVert_mem_support _),
                  (walk_getVert_bipartite_parity hbal P_c hwB (2 * i.val)
                    (by have := i.isLt; omega)).1 ⟨i.val, by omega⟩⟩)
      rw [← hPc_supp]; omega
    have hsumA : ∑ C : H.ConnectedComponent,
        #((Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = C) ∩ A) = #A := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro C₁ _ C₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hne (hx1.1.symm.trans hx2.1)
    have hsumB : ∑ C : H.ConnectedComponent,
        #((Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = C) ∩ B) = #B := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro C₁ _ C₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hne (hx1.1.symm.trans hx2.1)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C₀)] at hsumA hsumB
    have herase_eq : ∑ C ∈ Finset.univ.erase C₀,
        #((Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = C) ∩ A) =
        ∑ C ∈ Finset.univ.erase C₀,
        #((Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = C) ∩ B) :=
      Finset.sum_congr rfl fun C hC ↦ hcomp_bal C (Finset.ne_of_mem_erase hC)
    have hC₀_eq : (Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = C₀) =
        P.support.toFinset := by ext x; simp [hP_spans_C₀ x]
    rw [hC₀_eq] at hsumA hsumB
    have hA_eq_B : #A = #B := hbal.2.2.1.trans hbal.2.2.2.symm
    omega
  -- Verify `IsStronglyMaximalPath G (P.map (SimpleGraph.Hom.ofLE hHG))`.
  have hP_max : IsStronglyMaximalPath G (P.map (SimpleGraph.Hom.ofLE hHG)) := by
    have hPG_supp : (P.map (SimpleGraph.Hom.ofLE hHG)).support.toFinset =
        P.support.toFinset := by
      change (P.mapLe hHG).support.toFinset = P.support.toFinset; simp
    refine ⟨hP.mapLe hHG, ?_, ?_⟩
    · intro x C hC_cyc hC_supp
      rw [hPG_supp] at hC_supp
      have hC_len_eq : C.length = P.length + 1 := by
        have hcardC : #C.support.toFinset = C.length := by
          have hsp : C.support = x :: C.support.tail := by
            rw [← Walk.support_tail_of_not_nil C hC_cyc.not_nil]
            exact (Walk.cons_support_tail hC_cyc.not_nil).symm
          have hsub_t : C.support.toFinset = C.support.tail.toFinset := by
            ext z; rw [hsp, List.mem_toFinset, List.mem_toFinset, List.mem_cons]
            refine ⟨fun hz ↦ hz.elim (fun h ↦ h ▸ Walk.end_mem_tail_support hC_cyc.not_nil) id,
              Or.inr⟩
          have ht_len : C.support.tail.length = C.length := by
            have := congrArg List.length hsp; rw [Walk.length_support, List.length_cons] at this
            omega
          rw [hsub_t, List.toFinset_card_of_nodup hC_cyc.support_nodup, ht_len]
        have hcardP : #P.support.toFinset = P.length + 1 := by
          rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support]
        rw [← hcardC, hC_supp, hcardP]
      have hC_supp_iff : ∀ y, y ∈ C.support ↔ H.connectedComponentMk y = C₀ := fun y ↦ by
        rw [← List.mem_toFinset, hC_supp, List.mem_toFinset, hP_spans_C₀]
      have hle := le_maxAlmostTwoFactorPotential_of_cycle hHG hH_almost hu₀_deg C hC_cyc hC_supp_iff
      omega
    · intro a b Q hQ_reach z hz_not hadj_bz
      rw [hPG_supp] at hz_not
      have hQ_supp : Q.support.toFinset = P.support.toFinset := by
        simpa [hPG_supp] using hQ_reach.support_toFinset
      have hQ_spans : ∀ y : V, y ∈ Q.support ↔ H.connectedComponentMk y = C₀ := fun y ↦ by
        rw [← List.mem_toFinset, hQ_supp, List.mem_toFinset, hP_spans_C₀]
      have hz_notQ : z ∉ Q.support := fun hzQ ↦
        hz_not (hQ_supp ▸ List.mem_toFinset.mpr hzQ)
      have hlt := length_lt_maxAlmostTwoFactorPotential_of_path_extension hHG hH_almost hu₀_deg
        Q hQ_reach.isPath hQ_spans hz_notQ hadj_bz
      have hQ_len_eq : Q.length = P.length := by
        simpa using hQ_reach.length_eq
      omega
  exact ⟨u, v, P, hP, hP_len_eq, hP_bal, hP_max⟩

end LongestPathHelpers

end Papers.arxiv_2606_11992
