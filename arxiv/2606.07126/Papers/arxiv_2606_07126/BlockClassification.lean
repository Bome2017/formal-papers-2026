module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nika Salia, Casey Tompkins, "A note on the
   extremal number of Berge-$C_4$", arXiv:2606.07126 (v1), https://arxiv.org/abs/2606.07126.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07126.Defs

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Block Classification and Degree Sum Lower Bounds

This module formalizes the classification of blocks in a Berge-$C_4$-free $3$-uniform hypergraph
from Section 2 of N. Salia and C. Tompkins, *"A note on the extremal number of Berge-$C_4$"*
(`arXiv:2606.07126v1`) under standard Lean axioms, together with the resulting per-block
inequalities and global degree sum lower bounds.

## Main declarations

- `Papers.arxiv_2606_07126.Block.isIsoK4Minus_or_isStarLike`: every block of a
  Berge-$C_4$-free `3`-uniform hypergraph is either isomorphic to $K_4^{(3)-}$ or star-like.
- `Papers.arxiv_2606_07126.Block.card_edges_le_card_verts`,
  `Papers.arxiv_2606_07126.Block.two_mul_card_edges_le_card_shadowGraph_edgeFinset`:
  block vertex and shadow-edge bounds $|V(B)| \ge |E(B)|$ and
  $|E(\partial B)| \ge 2|E(B)|$.
- `Papers.arxiv_2606_07126.four_mul_card_edges_le_sum_shadowDegree`,
  `Papers.arxiv_2606_07126.card_edges_le_sum_blockDegree`:
  global degree sum lower bounds $\sum_v d_s(v) \ge 4m$ and $\sum_v d_b(v) \ge m$.

## Source correspondence

- `main.tex` (`arXiv:2606.07126v1`):
  - Lines 108–112 (block classification into $K_4^{(3)-}$ and star-like blocks):
    `Block.isIsoK4Minus_or_isStarLike`.
  - Lines 114–119 (Eq. (1), per-block inequalities):
    `Block.card_edges_le_card_verts`,
    `Block.two_mul_card_edges_le_card_shadowGraph_edgeFinset`.
  - Lines 122–127 (Eq. (2), global degree sum lower bounds):
    `four_mul_card_edges_le_sum_shadowDegree`, `card_edges_le_sum_blockDegree`.
-/

public section

open Finset SimpleGraph TauCeti
open TauCeti.UniformHypergraph

namespace Papers.arxiv_2606_07126

/-! ### Private structural helpers for Berge-$C_4$ exclusion and block classification -/

section Helpers

private lemma false_of_bergeC4 {V : Type*} {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    {v₁ v₂ v₃ v₄ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    {e₁ e₂ e₃ e₄ : Finset V}
    (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₃ : e₃ ∈ H.edges) (he₄ : e₄ ∈ H.edges)
    (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he14 : e₁ ≠ e₄)
    (he23 : e₂ ≠ e₃) (he24 : e₂ ≠ e₄) (he34 : e₃ ≠ e₄)
    (hv1_1 : v₁ ∈ e₁) (hv2_1 : v₂ ∈ e₁) (hv2_2 : v₂ ∈ e₂) (hv3_2 : v₃ ∈ e₂)
    (hv3_3 : v₃ ∈ e₃) (hv4_3 : v₄ ∈ e₃) (hv4_4 : v₄ ∈ e₄) (hv1_4 : v₁ ∈ e₄) : False :=
  (isBergeFree_iff.mp hfree) (containsBerge_cycleGraph_four_iff.mpr
    ⟨v₁, v₂, v₃, v₄, e₁, e₂, e₃, e₄,
      h12, h13, h14, h23, h24, h34,
      he₁, he₂, he₃, he₄,
      he12, he13, he14, he23, he24, he34,
      hv1_1, hv2_1, hv2_2, hv3_2, hv3_3, hv4_3, hv4_4, hv1_4⟩)

private lemma tight_ne_of_pair_not_adj {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {e f h : H.edges} (hnadj : ¬ (tightEdgeGraph H).Adj e f) (haeh : (tightEdgeGraph H).Adj e h)
    {u v : V} (huv : u ≠ v) (hue : u ∈ e.1) (hve : v ∈ e.1) (huh : u ∈ h.1) (hvh : v ∈ h.1) :
    h ≠ f := by
  rintro rfl
  apply hnadj
  refine tightEdgeGraph_adj_three_iff.mpr ?_
  have hsub : ({u, v} : Finset V) ⊆ e.1 ∩ h.1 := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨hue, huh⟩
    · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hve, hvh⟩
  have hge2 : 2 ≤ #(e.1 ∩ h.1) := (card_pair huv).symm.trans_le (card_le_card hsub)
  have hle3 : #(e.1 ∩ h.1) ≤ 3 :=
    (card_le_card inter_subset_left).trans_eq (H.edge_card e.1 e.2)
  have hne3 : #(e.1 ∩ h.1) ≠ 3 := by
    intro h3
    have hEq : e.1 ∩ h.1 = e.1 :=
      eq_of_subset_of_card_le inter_subset_left (by rw [H.edge_card e.1 e.2, h3])
    have hsub_eh : e.1 ⊆ h.1 := hEq ▸ inter_subset_right
    have heq_eh : e.1 = h.1 :=
      eq_of_subset_of_card_le hsub_eh (by rw [H.edge_card e.1 e.2, H.edge_card h.1 h.2])
    exact (tightEdgeGraph_adj.mp haeh).1 (Subtype.ext heq_eh)
  omega

private lemma mem_tight_inter_of_dist_two_aux {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    {e g f h : H.edges}
    (haeg : (tightEdgeGraph H).Adj e g) (hagf : (tightEdgeGraph H).Adj g f)
    (hne_ef : e ≠ f) (hnadj_ef : ¬ (tightEdgeGraph H).Adj e f)
    (haeh : (tightEdgeGraph H).Adj e h) (hng : h ≠ g)
    {a b c x : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hax : a ≠ x) (hbx : b ≠ x) (hcx : c ≠ x)
    (he_eq : e.1 = {a, b, c}) (hg_eq : g.1 = {a, b, x})
    (haf : a ∈ f.1) (hxf : x ∈ f.1) :
    (tightEdgeGraph H).Adj g h := by
  have he2 : #(h.1 ∩ e.1) = 2 := by
    rw [inter_comm]
    exact tightEdgeGraph_adj_three_iff.mp haeh
  have hne_eh : e ≠ h := (tightEdgeGraph_adj.mp haeh).1
  have hne_hf : h ≠ f := by
    intro hEq
    subst hEq
    exact hnadj_ef haeh
  have hc_not : c ∉ h.1 := by
    intro hch
    have hne_hg : h ≠ g := hng
    have hne_eg : e ≠ g := (tightEdgeGraph_adj.mp haeg).1
    have hne_gf : g ≠ f := (tightEdgeGraph_adj.mp hagf).1
    have ha_or_hb : a ∈ h.1 ∨ b ∈ h.1 := by
      by_contra hnone
      rw [not_or] at hnone
      have hsub : h.1 ∩ e.1 ⊆ {c} := by
        intro z hz
        rcases mem_inter.mp hz with ⟨hzh, hze⟩
        rw [he_eq] at hze
        rcases mem_insert.mp hze with rfl | hze
        · exact absurd hzh hnone.1
        · rcases mem_insert.mp hze with rfl | hze
          · exact absurd hzh hnone.2
          · exact hze
      have hle1 : #(h.1 ∩ e.1) ≤ 1 := (card_le_card hsub).trans_eq (card_singleton c)
      omega
    rcases ha_or_hb with hah | hbh
    · exact false_of_bergeC4 hfree hac hab hax hbc.symm hcx hbx
        h.2 e.2 g.2 f.2
        (Subtype.coe_ne_coe.mpr hne_eh.symm)
        (Subtype.coe_ne_coe.mpr hne_hg)
        (Subtype.coe_ne_coe.mpr hne_hf)
        (Subtype.coe_ne_coe.mpr hne_eg)
        (Subtype.coe_ne_coe.mpr hne_ef)
        (Subtype.coe_ne_coe.mpr hne_gf)
        hah hch (he_eq ▸ by simp) (he_eq ▸ by simp)
        (hg_eq ▸ by simp) (hg_eq ▸ by simp) hxf haf
    · exact false_of_bergeC4 hfree hax hab hac hbx.symm hcx.symm hbc
        f.2 g.2 h.2 e.2
        (Subtype.coe_ne_coe.mpr hne_gf.symm)
        (Subtype.coe_ne_coe.mpr hne_hf.symm)
        (Subtype.coe_ne_coe.mpr hne_ef.symm)
        (Subtype.coe_ne_coe.mpr hne_hg.symm)
        (Subtype.coe_ne_coe.mpr hne_eg.symm)
        (Subtype.coe_ne_coe.mpr hne_eh.symm)
        haf hxf (hg_eq ▸ by simp) (hg_eq ▸ by simp)
        hbh hch (he_eq ▸ by simp) (he_eq ▸ by simp)
  have hsub_he : h.1 ∩ e.1 ⊆ {a, b} := by
    intro z hz
    rcases mem_inter.mp hz with ⟨hzh, hze⟩
    rw [he_eq] at hze
    rcases mem_insert.mp hze with rfl | hze
    · exact mem_insert_self _ _
    · rcases mem_insert.mp hze with rfl | hze
      · exact mem_insert_of_mem (mem_singleton_self _)
      · rw [mem_singleton.mp hze] at hzh
        exact absurd hzh hc_not
  have heq_ab : h.1 ∩ e.1 = {a, b} :=
    eq_of_subset_of_card_le hsub_he (by rw [he2, card_pair hab])
  have hab_in_h : ({a, b} : Finset V) ⊆ h.1 := heq_ab ▸ inter_subset_left
  have hsub_gh : ({a, b} : Finset V) ⊆ g.1 ∩ h.1 := subset_inter
    (fun z hz ↦ by
      rw [hg_eq]
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_insert_self _ _
      · rw [mem_singleton.mp hz]; exact mem_insert_of_mem (mem_insert_self _ _))
    hab_in_h
  have hge2 : 2 ≤ #(g.1 ∩ h.1) := (card_pair hab).symm.trans_le (card_le_card hsub_gh)
  have hle3 : #(g.1 ∩ h.1) ≤ 3 :=
    (card_le_card inter_subset_left).trans_eq (H.edge_card g.1 g.2)
  have hne3 : #(g.1 ∩ h.1) ≠ 3 := by
    intro h3
    have hEq : g.1 ∩ h.1 = g.1 :=
      eq_of_subset_of_card_le inter_subset_left (by rw [H.edge_card g.1 g.2, h3])
    have hsub_gh' : g.1 ⊆ h.1 := hEq ▸ inter_subset_right
    have heq_gh : g.1 = h.1 :=
      eq_of_subset_of_card_le hsub_gh' (by rw [H.edge_card g.1 g.2, H.edge_card h.1 h.2])
    exact hng (Subtype.ext heq_gh).symm
  exact tightEdgeGraph_adj_three_iff.mpr (by omega)

private lemma tightEdgeGraph_degree_lt_of_dist_two {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    {e g f : H.edges}
    (haeg : (tightEdgeGraph H).Adj e g) (hagf : (tightEdgeGraph H).Adj g f)
    (hne_ef : e ≠ f) (hnadj_ef : ¬ (tightEdgeGraph H).Adj e f) :
    (tightEdgeGraph H).degree e < (tightEdgeGraph H).degree g := by
  have heg2 : #(e.1 ∩ g.1) = 2 := tightEdgeGraph_adj_three_iff.mp haeg
  rcases card_eq_two.mp heg2 with ⟨a, b, hab, hab_eq⟩
  have hce_card : #(e.1 \ (e.1 ∩ g.1)) = 1 := by
    rw [card_sdiff_of_subset inter_subset_left, H.edge_card e.1 e.2, heg2]
  rcases card_eq_one.mp hce_card with ⟨c, hc_eq⟩
  have hc_mem : c ∈ e.1 \ (e.1 ∩ g.1) := hc_eq ▸ mem_singleton_self c
  have hc_e : c ∈ e.1 := (mem_sdiff.mp hc_mem).1
  have hc_ng : c ∉ g.1 := fun hcg ↦
    (mem_sdiff.mp hc_mem).2 (mem_inter.mpr ⟨hc_e, hcg⟩)
  have ha_e : a ∈ e.1 := (inter_subset_left : e.1 ∩ g.1 ⊆ e.1) (hab_eq ▸ mem_insert_self a {b})
  have hb_e : b ∈ e.1 :=
    (inter_subset_left : e.1 ∩ g.1 ⊆ e.1) (hab_eq ▸ mem_insert_of_mem (mem_singleton_self b))
  have ha_g : a ∈ g.1 := (inter_subset_right : e.1 ∩ g.1 ⊆ g.1) (hab_eq ▸ mem_insert_self a {b})
  have hb_g : b ∈ g.1 :=
    (inter_subset_right : e.1 ∩ g.1 ⊆ g.1) (hab_eq ▸ mem_insert_of_mem (mem_singleton_self b))
  have hac : a ≠ c := fun h ↦ hc_ng (h ▸ ha_g)
  have hbc : b ≠ c := fun h ↦ hc_ng (h ▸ hb_g)
  have he_eq : e.1 = {a, b, c} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ha_e
      · rcases mem_insert.mp hz with rfl | hz
        · exact hb_e
        · rw [mem_singleton.mp hz]; exact hc_e
    · rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, H.edge_card e.1 e.2]
  have hge2 : #(g.1 ∩ e.1) = 2 := by rw [inter_comm]; exact heg2
  have hxg_card : #(g.1 \ (g.1 ∩ e.1)) = 1 := by
    rw [card_sdiff_of_subset inter_subset_left, H.edge_card g.1 g.2, hge2]
  rcases card_eq_one.mp hxg_card with ⟨x, hx_eq⟩
  have hx_mem : x ∈ g.1 \ (g.1 ∩ e.1) := hx_eq ▸ mem_singleton_self x
  have hx_g : x ∈ g.1 := (mem_sdiff.mp hx_mem).1
  have hx_ne : x ∉ e.1 := fun hxe ↦
    (mem_sdiff.mp hx_mem).2 (mem_inter.mpr ⟨hx_g, hxe⟩)
  have hax : a ≠ x := fun h ↦ hx_ne (h ▸ ha_e)
  have hbx : b ≠ x := fun h ↦ hx_ne (h ▸ hb_e)
  have hcx : c ≠ x := fun h ↦ hx_ne (h ▸ hc_e)
  have hg_eq : g.1 = {a, b, x} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ha_g
      · rcases mem_insert.mp hz with rfl | hz
        · exact hb_g
        · rw [mem_singleton.mp hz]; exact hx_g
    · rw [card_insert_of_notMem (by simp [hab, hax]), card_pair hbx, H.edge_card g.1 g.2]
  have hgf2 : #(g.1 ∩ f.1) = 2 := tightEdgeGraph_adj_three_iff.mp hagf
  have hab_not_both : ¬ (a ∈ f.1 ∧ b ∈ f.1) := by
    rintro ⟨haf, hbf⟩
    apply hnadj_ef
    refine tightEdgeGraph_adj_three_iff.mpr ?_
    have hsub : ({a, b} : Finset V) ⊆ e.1 ∩ f.1 := subset_inter
      (fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz
        · exact ha_e
        · rw [mem_singleton.mp hz]; exact hb_e)
      (fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz
        · exact haf
        · rw [mem_singleton.mp hz]; exact hbf)
    have h2 : 2 ≤ #(e.1 ∩ f.1) := (card_pair hab).symm.trans_le (card_le_card hsub)
    have h3 : #(e.1 ∩ f.1) ≤ 3 :=
      (card_le_card inter_subset_left).trans_eq (H.edge_card e.1 e.2)
    have hne3 : #(e.1 ∩ f.1) ≠ 3 := by
      intro h3'
      have hEq : e.1 ∩ f.1 = e.1 :=
        eq_of_subset_of_card_le inter_subset_left (by rw [H.edge_card e.1 e.2, h3'])
      have hsub_ef : e.1 ⊆ f.1 := hEq ▸ inter_subset_right
      exact hne_ef (Subtype.ext (eq_of_subset_of_card_le hsub_ef
        (by rw [H.edge_card e.1 e.2, H.edge_card f.1 f.2])))
    omega
  have hx_f : x ∈ f.1 := by
    by_contra hxf
    have hsub : g.1 ∩ f.1 ⊆ {a, b} := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hzg, hzf⟩
      rw [hg_eq] at hzg
      rcases mem_insert.mp hzg with hza | hzg
      · rw [hza]; exact mem_insert_self a {b}
      · rcases mem_insert.mp hzg with hzb | hzg
        · rw [hzb]; exact mem_insert_of_mem (mem_singleton_self b)
        · rw [mem_singleton.mp hzg] at hzf; exact absurd hzf hxf
    have hge2' : #(g.1 ∩ f.1) ≤ 2 := (card_le_card hsub).trans (card_le_two)
    have heq_ab : g.1 ∩ f.1 = {a, b} :=
      eq_of_subset_of_card_le hsub (by rw [hgf2, card_pair hab])
    have hab_f : ({a, b} : Finset V) ⊆ f.1 := heq_ab ▸ inter_subset_right
    exact hab_not_both ⟨hab_f (mem_insert_self a {b}),
      hab_f (mem_insert_of_mem (mem_singleton_self b))⟩
  have ha_or_hb_f : a ∈ f.1 ∨ b ∈ f.1 := by
    by_contra hnone
    rw [not_or] at hnone
    have hsub : g.1 ∩ f.1 ⊆ {x} := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hzg, hzf⟩
      rw [hg_eq] at hzg
      rcases mem_insert.mp hzg with rfl | hzg
      · exact absurd hzf hnone.1
      · rcases mem_insert.mp hzg with rfl | hzg
        · exact absurd hzf hnone.2
        · exact hzg
    have hle1 : #(g.1 ∩ f.1) ≤ 1 := (card_le_card hsub).trans_eq (card_singleton x)
    omega
  have hmap_adj : ∀ h ∈ (tightEdgeGraph H).neighborFinset e, h ≠ g →
      (tightEdgeGraph H).Adj g h := by
    intro h hh hng
    have haeh : (tightEdgeGraph H).Adj e h :=
      ((tightEdgeGraph H).mem_neighborFinset e h).mp hh
    rcases ha_or_hb_f with haf | hbf
    · exact mem_tight_inter_of_dist_two_aux hfree haeg hagf hne_ef hnadj_ef haeh hng
        hab hac hbc hax hbx hcx he_eq hg_eq haf hx_f
    · have he_eq' : e.1 = {b, a, c} := by
        rw [he_eq]; ext z; simp only [mem_insert, mem_singleton]; tauto
      have hg_eq' : g.1 = {b, a, x} := by
        rw [hg_eq]; ext z; simp only [mem_insert, mem_singleton]; tauto
      exact mem_tight_inter_of_dist_two_aux hfree haeg hagf hne_ef hnadj_ef haeh hng
        hab.symm hbc hac hbx hax hcx he_eq' hg_eq' hbf hx_f
  let N_e := (tightEdgeGraph H).neighborFinset e
  let N_g := (tightEdgeGraph H).neighborFinset g
  have hf_in_Ng : f ∈ N_g := ((tightEdgeGraph H).mem_neighborFinset g f).mpr hagf
  have he_in_Ng : e ∈ N_g := ((tightEdgeGraph H).mem_neighborFinset g e).mpr haeg.symm
  have he_not_in_Ne : e ∉ N_e := (tightEdgeGraph H).notMem_neighborFinset_self e
  have hle_erase : #N_e ≤ #(N_g.erase f) := by
    refine card_le_card_of_injOn (fun h ↦ if h = g then e else h) ?_ ?_
    · intro h hh
      dsimp only
      split_ifs with hhg
      · exact mem_erase.mpr ⟨hne_ef, he_in_Ng⟩
      · have hadj_gh : (tightEdgeGraph H).Adj g h := hmap_adj h hh hhg
        have hne_hf : h ≠ f := by
          intro hEq
          subst hEq
          exact hnadj_ef (((tightEdgeGraph H).mem_neighborFinset e h).mp hh)
        exact mem_erase.mpr ⟨hne_hf, ((tightEdgeGraph H).mem_neighborFinset g h).mpr hadj_gh⟩
    · intro h₁ hh₁ h₂ hh₂ hEq
      dsimp only at hEq
      split_ifs at hEq with h₁g h₂g
      · exact h₁g.trans h₂g.symm
      · exact absurd hEq.symm (fun heq ↦ he_not_in_Ne (heq ▸ hh₂))
      · exact absurd hEq (fun heq ↦ he_not_in_Ne (heq ▸ hh₁))
      · exact hEq
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hlt_Ng : #(N_g.erase f) < #N_g := card_erase_lt_of_mem hf_in_Ng
  exact hle_erase.trans_lt hlt_Ng

private lemma walk_exists_adj_of_max_degree {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    (B : Block H) (e₀ : H.edges) (he₀ : e₀.1 ∈ B.edges)
    (hmax : ∀ g : H.edges, g.1 ∈ B.edges →
      (tightEdgeGraph H).degree g ≤ (tightEdgeGraph H).degree e₀) :
    ∀ (n : ℕ) (f : H.edges) (p : (tightEdgeGraph H).Walk e₀ f),
      p.length = n → f.1 ∈ B.edges → f ≠ e₀ → (tightEdgeGraph H).Adj e₀ f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f p hp hfB hfne
    cases p with
    | nil => exact absurd rfl hfne
    | @cons _ b _ h₁ q =>
      cases q with
      | nil => exact h₁
      | @cons _ c _ h₂ q' =>
        by_cases hce : c = e₀
        · subst hce
          have hlen : q'.length < n := by rw [← hp]; simp [SimpleGraph.Walk.length_cons]
          exact ih q'.length hlen f q' rfl hfB hfne
        · by_cases hadj : (tightEdgeGraph H).Adj e₀ c
          · have hlen : (SimpleGraph.Walk.cons hadj q').length < n := by
              rw [← hp]; simp [SimpleGraph.Walk.length_cons]
            exact ih _ hlen f (.cons hadj q') rfl hfB hfne
          · have hb_mem : b.1 ∈ B.edges :=
              B.mem_edges_of_reachable he₀ e₀.2 b.2 h₁.reachable
            have hlt : (tightEdgeGraph H).degree e₀ < (tightEdgeGraph H).degree b :=
              tightEdgeGraph_degree_lt_of_dist_two hfree h₁ h₂ (Ne.symm hce) hadj
            exact absurd (hmax b hb_mem) (Nat.not_le_of_lt hlt)

private lemma exists_universal_edge_in_block {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    (B : Block H) :
    ∃ e ∈ B.edges, ∀ f ∈ B.edges, f ≠ e → #(f ∩ e) = 2 := by
  classical
  let bEdges : Finset H.edges := (univ : Finset H.edges).filter (fun e ↦ e.1 ∈ B.edges)
  have hne : bEdges.Nonempty := by
    rcases B.edges_nonempty with ⟨e, he⟩
    exact ⟨⟨e, B.edges_subset he⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  rcases exists_max_image bEdges (fun e ↦ (tightEdgeGraph H).degree e) hne with
    ⟨e₀, he₀_mem, hmax⟩
  have he₀B : e₀.1 ∈ B.edges := (mem_filter.mp he₀_mem).2
  have hmax' : ∀ g : H.edges, g.1 ∈ B.edges →
      (tightEdgeGraph H).degree g ≤ (tightEdgeGraph H).degree e₀ :=
    fun g hg ↦ hmax g (mem_filter.mpr ⟨mem_univ _, hg⟩)
  refine ⟨e₀.1, he₀B, fun f hfB hfne ↦ ?_⟩
  let f₀ : H.edges := ⟨f, B.edges_subset hfB⟩
  have hreach : (tightEdgeGraph H).Reachable e₀ f₀ := B.reachable_of_mem_edges he₀B hfB
  rcases hreach with ⟨p⟩
  have hadj : (tightEdgeGraph H).Adj e₀ f₀ :=
    walk_exists_adj_of_max_degree hfree B e₀ he₀B hmax' p.length f₀ p rfl hfB
      (Subtype.coe_ne_coe.mp hfne)
  rw [inter_comm]
  exact tightEdgeGraph_adj_three_iff.mp hadj

private lemma block_eq_k4Minus_edges_of_two_noncentral_inter {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    {B : Block H} {e f₁ f₂ : Finset V}
    (he : e ∈ B.edges) (hf₁ : f₁ ∈ B.edges) (hf₂ : f₂ ∈ B.edges)
    (huniv : ∀ g ∈ B.edges, g ≠ e → #(g ∩ e) = 2)
    (h1e : f₁ ≠ e) (h2e : f₂ ≠ e) (h12 : f₁ ≠ f₂)
    {z : V} (hz1 : z ∈ f₁) (hz2 : z ∈ f₂) (hze : z ∉ e) :
    ∃ a b c : V,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ z ∧ b ≠ z ∧ c ≠ z ∧
      e = {a, b, c} ∧ f₁ = {a, b, z} ∧ f₂ = {a, c, z} ∧
      B.edges = {e, f₁, f₂} := by
  have h1_inter : #(f₁ ∩ e) = 2 := huniv f₁ hf₁ h1e
  have h2_inter : #(f₂ ∩ e) = 2 := huniv f₂ hf₂ h2e
  have hf1_eq : f₁ = insert z (f₁ ∩ e) := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset_iff.mpr ⟨hz1, inter_subset_left⟩
    · rw [card_insert_of_notMem (fun h ↦ hze (mem_inter.mp h).2), h1_inter, B.edge_card hf₁]
  have hf2_eq : f₂ = insert z (f₂ ∩ e) := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset_iff.mpr ⟨hz2, inter_subset_left⟩
    · rw [card_insert_of_notMem (fun h ↦ hze (mem_inter.mp h).2), h2_inter, B.edge_card hf₂]
  have hne_inter : f₁ ∩ e ≠ f₂ ∩ e := fun hEq ↦ h12 (by rw [hf1_eq, hf2_eq, hEq])
  have hc_card : #(e \ (f₁ ∩ e)) = 1 := by
    rw [card_sdiff_of_subset inter_subset_right, B.edge_card he, h1_inter]
  rcases card_eq_one.mp hc_card with ⟨c, hc_eq⟩
  have hc_mem : c ∈ e \ (f₁ ∩ e) := hc_eq ▸ mem_singleton_self c
  have hce : c ∈ e := (mem_sdiff.mp hc_mem).1
  have hc_not_f1 : c ∉ f₁ := fun hcf1 ↦ (mem_sdiff.mp hc_mem).2 (mem_inter.mpr ⟨hcf1, hce⟩)
  have hc_in_f2 : c ∈ f₂ ∩ e := by
    by_contra hcf2
    have hsub : f₂ ∩ e ⊆ f₁ ∩ e := by
      intro w hw
      have hwe : w ∈ e := (mem_inter.mp hw).2
      by_contra hwn1
      have hw_sdiff : w ∈ e \ (f₁ ∩ e) := mem_sdiff.mpr ⟨hwe, hwn1⟩
      rw [hc_eq, mem_singleton] at hw_sdiff
      exact hcf2 (hw_sdiff ▸ hw)
    exact hne_inter (eq_of_subset_of_card_le hsub (by rw [h1_inter, h2_inter])).symm
  have hb_card : #(e \ (f₂ ∩ e)) = 1 := by
    rw [card_sdiff_of_subset inter_subset_right, B.edge_card he, h2_inter]
  rcases card_eq_one.mp hb_card with ⟨b, hb_eq⟩
  have hb_mem : b ∈ e \ (f₂ ∩ e) := hb_eq ▸ mem_singleton_self b
  have hbe : b ∈ e := (mem_sdiff.mp hb_mem).1
  have hb_not_f2 : b ∉ f₂ := fun hbf2 ↦ (mem_sdiff.mp hb_mem).2 (mem_inter.mpr ⟨hbf2, hbe⟩)
  have hb_in_f1 : b ∈ f₁ ∩ e := by
    by_contra hbf1
    have hsub : f₁ ∩ e ⊆ f₂ ∩ e := by
      intro w hw
      have hwe : w ∈ e := (mem_inter.mp hw).2
      by_contra hwn2
      have hw_sdiff : w ∈ e \ (f₂ ∩ e) := mem_sdiff.mpr ⟨hwe, hwn2⟩
      rw [hb_eq, mem_singleton] at hw_sdiff
      exact hbf1 (hw_sdiff ▸ hw)
    exact hne_inter (eq_of_subset_of_card_le hsub (by rw [h1_inter, h2_inter]))
  have ha_card : #((f₁ ∩ e).erase b) = 1 := by
    rw [card_erase_of_mem hb_in_f1, h1_inter]
  rcases card_eq_one.mp ha_card with ⟨a, ha_eq⟩
  have ha_mem : a ∈ (f₁ ∩ e).erase b := ha_eq ▸ mem_singleton_self a
  have hab : b ≠ a := (mem_erase.mp ha_mem).1.symm
  have ha_in_f1 : a ∈ f₁ ∩ e := (mem_erase.mp ha_mem).2
  have hae : a ∈ e := (mem_inter.mp ha_in_f1).2
  have hbc : b ≠ c := fun h ↦ hc_not_f1 (h ▸ (mem_inter.mp hb_in_f1).1)
  have hac : a ≠ c := fun h ↦ hc_not_f1 (h ▸ (mem_inter.mp ha_in_f1).1)
  have haz : a ≠ z := fun h ↦ hze (h ▸ hae)
  have hbz : b ≠ z := fun h ↦ hze (h ▸ hbe)
  have hcz : c ≠ z := fun h ↦ hze (h ▸ hce)
  have he_eq : e = {a, b, c} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hae
      · rcases mem_insert.mp hw with rfl | hw
        · exact hbe
        · rw [mem_singleton.mp hw]; exact hce
    · rw [card_insert_of_notMem (by simp [hab.symm, hac]), card_pair hbc, B.edge_card he]
  have ha_in_f2 : a ∈ f₂ ∩ e := by
    by_contra haf2
    have hsub : f₂ ∩ e ⊆ {c} := by
      intro w hw
      have hwe : w ∈ e := (mem_inter.mp hw).2
      rw [he_eq] at hwe
      rcases mem_insert.mp hwe with rfl | hwe
      · exact absurd hw haf2
      · rcases mem_insert.mp hwe with rfl | hwe
        · exact absurd (mem_inter.mp hw).1 hb_not_f2
        · exact hwe
    have hle1 : #(f₂ ∩ e) ≤ 1 := (card_le_card hsub).trans_eq (card_singleton c)
    omega
  have hf1_abc : f₁ = {a, b, z} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (mem_inter.mp ha_in_f1).1
      · rcases mem_insert.mp hw with rfl | hw
        · exact (mem_inter.mp hb_in_f1).1
        · rw [mem_singleton.mp hw]; exact hz1
    · rw [card_insert_of_notMem (by simp [hab.symm, haz]), card_pair hbz, B.edge_card hf₁]
  have hf2_abc : f₂ = {a, c, z} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (mem_inter.mp ha_in_f2).1
      · rcases mem_insert.mp hw with rfl | hw
        · exact (mem_inter.mp hc_in_f2).1
        · rw [mem_singleton.mp hw]; exact hz2
    · rw [card_insert_of_notMem (by simp [hac, haz]), card_pair hcz, B.edge_card hf₂]
  refine ⟨a, b, c, hab.symm, hac, hbc, haz, hbz, hcz, he_eq, hf1_abc, hf2_abc, ?_⟩
  ext g
  simp only [mem_insert, mem_singleton]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hge, hg1, hg2⟩
    have hg_inter : #(g ∩ e) = 2 := huniv g hg hge
    have ha_g_or : a ∈ g ∨ b ∈ g := by
      by_contra hnone
      rw [not_or] at hnone
      have hsub : g ∩ e ⊆ {c} := by
        intro w hw
        rcases mem_inter.mp hw with ⟨hwg, hwe⟩
        rw [he_eq] at hwe
        rcases mem_insert.mp hwe with rfl | hwe
        · exact absurd hwg hnone.1
        · rcases mem_insert.mp hwe with rfl | hwe
          · exact absurd hwg hnone.2
          · exact hwe
      have hle1 : #(g ∩ e) ≤ 1 := (card_le_card hsub).trans_eq (card_singleton c)
      omega
    have hbc_or : (a ∈ g ∧ b ∈ g) ∨ (a ∈ g ∧ c ∈ g) ∨ (b ∈ g ∧ c ∈ g) := by
      by_cases hcg : c ∈ g
      · rcases ha_g_or with hag | hbg
        · exact Or.inr (Or.inl ⟨hag, hcg⟩)
        · exact Or.inr (Or.inr ⟨hbg, hcg⟩)
      · have hsub : g ∩ e ⊆ {a, b} := by
          intro w hw
          rcases mem_inter.mp hw with ⟨hwg, hwe⟩
          rw [he_eq] at hwe
          rcases mem_insert.mp hwe with rfl | hwe
          · exact mem_insert_self _ _
          · rcases mem_insert.mp hwe with rfl | hwe
            · exact mem_insert_of_mem (mem_singleton_self _)
            · rw [mem_singleton.mp hwe] at hwg; exact absurd hwg hcg
        have heq_ab : g ∩ e = {a, b} :=
          eq_of_subset_of_card_le hsub (by rw [hg_inter, card_pair hab.symm])
        have hab_g : ({a, b} : Finset V) ⊆ g := heq_ab ▸ inter_subset_left
        exact Or.inl ⟨hab_g (mem_insert_self _ _),
          hab_g (mem_insert_of_mem (mem_singleton_self _))⟩
    rcases hbc_or with ⟨hag, hbg⟩ | ⟨hag, hcg⟩ | ⟨hbg, hcg⟩
    · exact false_of_bergeC4 hfree hab.symm hac haz hbc hbz hcz
        (B.edges_subset hg) (B.edges_subset he) (B.edges_subset hf₂) (B.edges_subset hf₁)
        hge hg2 hg1 h2e.symm h1e.symm h12.symm
        hag hbg (he_eq ▸ by simp) (he_eq ▸ by simp)
        (hf2_abc ▸ by simp) (hf2_abc ▸ by simp) (hf1_abc ▸ by simp) (hf1_abc ▸ by simp)
    · exact false_of_bergeC4 hfree hac hab.symm haz hbc.symm hcz hbz
        (B.edges_subset hg) (B.edges_subset he) (B.edges_subset hf₁) (B.edges_subset hf₂)
        hge hg1 hg2 h1e.symm h2e.symm h12
        hag hcg (he_eq ▸ by simp) (he_eq ▸ by simp)
        (hf1_abc ▸ by simp) (hf1_abc ▸ by simp) (hf2_abc ▸ by simp) (hf2_abc ▸ by simp)
    · exact false_of_bergeC4 hfree hbc hab hbz hac.symm hcz haz
        (B.edges_subset hg) (B.edges_subset he) (B.edges_subset hf₂) (B.edges_subset hf₁)
        hge hg2 hg1 h2e.symm h1e.symm h12.symm
        hbg hcg (he_eq ▸ by simp) (he_eq ▸ by simp)
        (hf2_abc ▸ by simp) (hf2_abc ▸ by simp) (hf1_abc ▸ by simp) (hf1_abc ▸ by simp)
  · rintro (rfl | rfl | rfl) <;> assumption

end Helpers

/-! ### Block classification (`main.tex` lines 108–119) -/

section Classification

/-- Every block of a Berge-$C_4$-free `3`-uniform hypergraph is either isomorphic to $K_4^{(3)-}$
or star-like. -/
theorem Block.isIsoK4Minus_or_isStarLike {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    (B : Block H) :
    B.IsIsoK4Minus ∨ B.IsStarLike := by
  classical
  rcases exists_universal_edge_in_block hfree B with ⟨e, he, huniv⟩
  by_cases hstar : ∀ f₁ ∈ B.edges, f₁ ≠ e → ∀ f₂ ∈ B.edges, f₂ ≠ e → f₁ ≠ f₂ → f₁ ∩ f₂ ⊆ e
  · exact Or.inr (Block.isStarLike_iff.mpr ⟨e, he, huniv, hstar⟩)
  · push Not at hstar
    rcases hstar with ⟨f₁, hf₁, h1e, f₂, hf₂, h2e, h12, hnsub⟩
    rcases not_subset.mp hnsub with ⟨z, hz12, hze⟩
    rcases mem_inter.mp hz12 with ⟨hz1, hz2⟩
    rcases block_eq_k4Minus_edges_of_two_noncentral_inter hfree he hf₁ hf₂ huniv h1e h2e h12
        hz1 hz2 hze with
      ⟨a, b, c, hab, hac, hbc, haz, hbz, hcz, he_eq, hf1_eq, hf2_eq, hB_eq⟩
    left
    rw [Block.isIsoK4Minus_iff, UniformHypergraph.isIso_iff]
    have haV : a ∈ B.verts := Block.mem_verts_iff.mpr ⟨e, he, he_eq ▸ by simp⟩
    have hbV : b ∈ B.verts := Block.mem_verts_iff.mpr ⟨e, he, he_eq ▸ by simp⟩
    have hcV : c ∈ B.verts := Block.mem_verts_iff.mpr ⟨e, he, he_eq ▸ by simp⟩
    have hzV : z ∈ B.verts := Block.mem_verts_iff.mpr ⟨f₁, hf₁, hf1_eq ▸ by simp⟩
    have hverts_sub : ∀ v ∈ B.verts, v = a ∨ v = b ∨ v = c ∨ v = z := by
      intro v hv
      rcases Block.mem_verts_iff.mp hv with ⟨g, hg, hvg⟩
      rw [hB_eq] at hg
      rcases mem_insert.mp hg with rfl | hg
      · rw [he_eq] at hvg; simp only [mem_insert, mem_singleton] at hvg; tauto
      · rcases mem_insert.mp hg with rfl | hg
        · rw [hf1_eq] at hvg; simp only [mem_insert, mem_singleton] at hvg; tauto
        · rw [mem_singleton.mp hg, hf2_eq] at hvg
          simp only [mem_insert, mem_singleton] at hvg; tauto
    let toFun : B.verts → Fin 4 := fun v ↦
      if v.1 = a then 0 else if v.1 = b then 1 else if v.1 = c then 2 else 3
    let invFun : Fin 4 → B.verts := ![⟨a, haV⟩, ⟨b, hbV⟩, ⟨c, hcV⟩, ⟨z, hzV⟩]
    let eqv : B.verts ≃ Fin 4 :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun ⟨v, hv⟩ ↦ by
          dsimp only [toFun, invFun]
          rcases hverts_sub v hv with rfl | rfl | rfl | rfl
          · simp
          · simp [hab.symm]
          · simp [hac.symm, hbc.symm]
          · simp [haz.symm, hbz.symm, hcz.symm]
        right_inv := fun i ↦ by
          fin_cases i <;>
            simp [toFun, invFun, hab.symm, hac.symm, hbc.symm, haz.symm, hbz.symm, hcz.symm] }
    refine ⟨{ toEquiv := eqv, mem_edges_iff := fun g _ ↦ ?_ }⟩
    rw [Block.mem_subhypergraph_edges_iff, k4Minus_edges_def, hB_eq]
    have hmem_simp : g.map (Function.Embedding.subtype _) ∈ ({e, f₁, f₂} : Finset (Finset V)) ↔
        g = {⟨a, haV⟩, ⟨b, hbV⟩, ⟨c, hcV⟩} ∨
        g = {⟨a, haV⟩, ⟨b, hbV⟩, ⟨z, hzV⟩} ∨
        g = {⟨a, haV⟩, ⟨c, hcV⟩, ⟨z, hzV⟩} := by
      simp only [mem_insert, mem_singleton]
      have inj_sub := Finset.map_injective (Function.Embedding.subtype (fun v ↦ v ∈ B.verts))
      have hm1 : ({⟨a, haV⟩, ⟨b, hbV⟩, ⟨c, hcV⟩} : Finset B.verts).map
          (Function.Embedding.subtype _) = e := by
        rw [he_eq]; ext v; simp
      have hm2 : ({⟨a, haV⟩, ⟨b, hbV⟩, ⟨z, hzV⟩} : Finset B.verts).map
          (Function.Embedding.subtype _) = f₁ := by
        rw [hf1_eq]; ext v; simp
      have hm3 : ({⟨a, haV⟩, ⟨c, hcV⟩, ⟨z, hzV⟩} : Finset B.verts).map
          (Function.Embedding.subtype _) = f₂ := by
        rw [hf2_eq]; ext v; simp
      constructor
      · rintro (h | h | h)
        · exact Or.inl (inj_sub (h.trans hm1.symm))
        · exact Or.inr (Or.inl (inj_sub (h.trans hm2.symm)))
        · exact Or.inr (Or.inr (inj_sub (h.trans hm3.symm)))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl hm1
        · exact Or.inr (Or.inl hm2)
        · exact Or.inr (Or.inr hm3)
    rw [hmem_simp]
    simp only [mem_insert, mem_singleton]
    have inj_eqv := Finset.map_injective eqv.toEmbedding
    have he1 : ({⟨a, haV⟩, ⟨b, hbV⟩, ⟨c, hcV⟩} : Finset B.verts).map eqv.toEmbedding =
        {0, 1, 2} := by
      ext i; fin_cases i <;>
        simp [eqv, toFun, hab.symm, hac.symm, hbc.symm]
    have he2 : ({⟨a, haV⟩, ⟨b, hbV⟩, ⟨z, hzV⟩} : Finset B.verts).map eqv.toEmbedding =
        {0, 1, 3} := by
      ext i; fin_cases i <;>
        simp [eqv, toFun, hab.symm, haz.symm, hbz.symm, hcz.symm]
    have he3 : ({⟨a, haV⟩, ⟨c, hcV⟩, ⟨z, hzV⟩} : Finset B.verts).map eqv.toEmbedding =
        {0, 2, 3} := by
      ext i; fin_cases i <;>
        simp [eqv, toFun, hac.symm, hbc.symm, haz.symm, hbz.symm, hcz.symm]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl he1
      · exact Or.inr (Or.inl he2)
      · exact Or.inr (Or.inr he3)
    · rintro (h | h | h)
      · exact Or.inl (inj_eqv (h.trans he1.symm))
      · exact Or.inr (Or.inl (inj_eqv (h.trans he2.symm)))
      · exact Or.inr (Or.inr (inj_eqv (h.trans he3.symm)))

end Classification

/-! ### Block inequalities and degree-sum lower bounds (Eqs. (1) and (2)) -/

section BlockInequalities

private lemma card_edges_le_card_verts_of_starLike {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {B : Block H} (hstar : B.IsStarLike) :
    #B.edges ≤ #B.verts := by
  classical
  rw [Block.isStarLike_iff] at hstar
  rcases hstar with ⟨e, he, huniv, hdisj⟩
  let S := B.edges.erase e
  have hS_card : #B.edges = #S + 1 := (card_erase_add_one he).symm
  have hw_exists : ∀ f ∈ S, ∃ w : V, w ∈ f ∧ w ∉ e := by
    intro f hf
    have hfB : f ∈ B.edges := (mem_erase.mp hf).2
    have hfne : f ≠ e := (mem_erase.mp hf).1
    have h2 : #(f ∩ e) = 2 := huniv f hfB hfne
    have h1 : #(f \ e) = 1 := by
      have hsum := card_sdiff_add_card_inter f e
      have hcard := B.edge_card hfB
      omega
    rcases card_eq_one.mp h1 with ⟨w, hw⟩
    have hwm : w ∈ f \ e := hw ▸ mem_singleton_self w
    exact ⟨w, (mem_sdiff.mp hwm).1, (mem_sdiff.mp hwm).2⟩
  have hw_mem : ∀ f (hf : f ∈ S), (hw_exists f hf).choose ∈ f ∧
      (hw_exists f hf).choose ∉ e :=
    fun f hf ↦ (hw_exists f hf).choose_spec
  let verts_ext : Finset V := S.attach.image fun f ↦ (hw_exists f.1 f.2).choose
  have hinj : Function.Injective (fun f : S ↦ (hw_exists f.1 f.2).choose) := by
    intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
    dsimp only at hEq
    by_contra hne
    have hf12 : f₁ ≠ f₂ := fun h ↦ hne (Subtype.ext h)
    have h1B : f₁ ∈ B.edges := (mem_erase.mp hf₁).2
    have h2B : f₂ ∈ B.edges := (mem_erase.mp hf₂).2
    have h1ne : f₁ ≠ e := (mem_erase.mp hf₁).1
    have h2ne : f₂ ≠ e := (mem_erase.mp hf₂).1
    have hmem : (hw_exists f₁ hf₁).choose ∈ f₁ ∩ f₂ :=
      mem_inter.mpr ⟨(hw_mem f₁ hf₁).1, hEq ▸ (hw_mem f₂ hf₂).1⟩
    exact (hw_mem f₁ hf₁).2 (hdisj f₁ h1B h1ne f₂ h2B h2ne hf12 hmem)
  have hcard_ext : #verts_ext = #S := by
    dsimp only [verts_ext]
    rw [card_image_of_injective _ hinj, card_attach]
  have hdisj_e : Disjoint e verts_ext := by
    refine Finset.disjoint_right.mpr fun x hx ↦ ?_
    rcases mem_image.mp hx with ⟨⟨f, hf⟩, _, rfl⟩
    exact (hw_mem f hf).2
  have hsub_verts : e ∪ verts_ext ⊆ B.verts := by
    intro v hv
    rcases mem_union.mp hv with hve | hv_ext
    · exact Block.mem_verts_iff.mpr ⟨e, he, hve⟩
    · rcases mem_image.mp hv_ext with ⟨⟨f, hf⟩, _, rfl⟩
      exact Block.mem_verts_iff.mpr ⟨f, (mem_erase.mp hf).2, (hw_mem f hf).1⟩
  calc #B.edges = #S + 1 := hS_card
    _ ≤ #e + #verts_ext := by rw [B.edge_card he, hcard_ext]; omega
    _ = #(e ∪ verts_ext) := (card_union_of_disjoint hdisj_e).symm
    _ ≤ #B.verts := card_le_card hsub_verts

/-- For every block `B` of a Berge-$C_4$-free `3`-uniform hypergraph, $|E(B)| \le |V(B)|$. -/
theorem Block.card_edges_le_card_verts {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4))
    (B : Block H) :
    #B.edges ≤ #B.verts := by
  rcases B.isIsoK4Minus_or_isStarLike hfree with hk4 | hstar
  · rw [Block.isIsoK4Minus_iff, UniformHypergraph.isIso_iff] at hk4
    rcases hk4 with ⟨φ⟩
    have he3 : #B.edges = 3 := by
      rw [← B.card_subhypergraph_edges, φ.card_edges_eq, card_k4Minus_edges]
    have hv4 : #B.verts = 4 := by
      rw [← Fintype.card_coe B.verts, Fintype.card_congr φ.toEquiv, Fintype.card_fin]
    omega
  · exact card_edges_le_card_verts_of_starLike hstar

private lemma two_mul_card_edges_le_shadow_of_starLike {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {B : Block H} (hstar : B.IsStarLike) :
    2 * #B.edges ≤ #B.shadowGraph.edgeFinset := by
  classical
  rw [Block.isStarLike_iff] at hstar
  rcases hstar with ⟨e, he, huniv, hdisj⟩
  let S := B.edges.erase e
  have hS_card : #B.edges = #S + 1 := (card_erase_add_one he).symm
  have hdata : ∀ f ∈ S, ∃ u v w : V,
      u ∈ e ∧ v ∈ e ∧ u ≠ v ∧ w ∉ e ∧ f = {u, v, w} := by
    intro f hf
    have hfB : f ∈ B.edges := (mem_erase.mp hf).2
    have hfne : f ≠ e := (mem_erase.mp hf).1
    have h2 : #(f ∩ e) = 2 := huniv f hfB hfne
    have h1 : #(f \ e) = 1 := by
      have hsum := card_sdiff_add_card_inter f e
      have hcard := B.edge_card hfB
      omega
    rcases card_eq_two.mp h2 with ⟨u, v, huv, huv_eq⟩
    rcases card_eq_one.mp h1 with ⟨w, hw_eq⟩
    have hw_mem : w ∈ f \ e := hw_eq ▸ mem_singleton_self w
    have hwf : w ∈ f := (mem_sdiff.mp hw_mem).1
    have hwe : w ∉ e := (mem_sdiff.mp hw_mem).2
    have hu_in : u ∈ f ∩ e := huv_eq ▸ mem_insert_self u {v}
    have hv_in : v ∈ f ∩ e := huv_eq ▸ mem_insert_of_mem (mem_singleton_self v)
    have hue : u ∈ e := (mem_inter.mp hu_in).2
    have hve : v ∈ e := (mem_inter.mp hv_in).2
    have huw : u ≠ w := fun h ↦ hwe (h ▸ hue)
    have hvw : v ≠ w := fun h ↦ hwe (h ▸ hve)
    have hf_eq : f = {u, v, w} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact (mem_inter.mp hu_in).1
        · rcases mem_insert.mp hz with rfl | hz
          · exact (mem_inter.mp hv_in).1
          · rw [mem_singleton.mp hz]; exact hwf
      · rw [card_insert_of_notMem (by simp [huv, huw]), card_pair hvw, B.edge_card hfB]
    exact ⟨u, v, w, hue, hve, huv, hwe, hf_eq⟩
  let edgesInE : Finset (Sym2 V) :=
    (e.offDiag).image fun p ↦ s(p.1, p.2)
  have hcard_inE : #edgesInE = 3 := by
    rcases card_eq_three.mp (B.edge_card he) with ⟨a, b, c, hab, hac, hbc, he_eq⟩
    have heq : edgesInE = {s(a, b), s(a, c), s(b, c)} := by
      ext s
      simp only [edgesInE, he_eq, mem_image, mem_offDiag, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
        dsimp only at hx hy hxy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals
          first
          | exact absurd rfl hxy
          | exact Or.inl rfl
          | exact Or.inl Sym2.eq_swap
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inl Sym2.eq_swap)
          | exact Or.inr (Or.inr rfl)
          | exact Or.inr (Or.inr Sym2.eq_swap)
      · rintro (rfl | rfl | rfl)
        · exact ⟨(a, b), ⟨by simp, by simp, hab⟩, rfl⟩
        · exact ⟨(a, c), ⟨by simp, by simp, hac⟩, rfl⟩
        · exact ⟨(b, c), ⟨by simp, by simp, hbc⟩, rfl⟩
    rw [heq, card_insert_of_notMem, card_pair]
    · intro h; simp [hab, hac, hbc.symm] at h
    · intro h; rcases mem_insert.mp h with h | h <;>
        simp [hab, hac, hbc] at h
  have hinE_sub : edgesInE ⊆ B.shadowGraph.edgeFinset := by
    intro s hs
    rcases mem_image.mp hs with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases mem_offDiag.mp hxy with ⟨hx, hy, hne⟩
    rw [SimpleGraph.mem_edgeFinset, B.shadowGraph.mem_edgeSet, Block.shadowGraph_adj]
    exact ⟨hne, e, he, hx, hy⟩
  let crossMap : (S × Bool) → Sym2 V := fun ⟨⟨f, hf⟩, b⟩ ↦
    let u := (hdata f hf).choose
    let v := (hdata f hf).choose_spec.choose
    let w := (hdata f hf).choose_spec.choose_spec.choose
    if b then s(w, u) else s(w, v)
  let crossEdges : Finset (Sym2 V) := (univ : Finset (S × Bool)).image crossMap
  have hcross_sub : crossEdges ⊆ B.shadowGraph.edgeFinset := by
    intro s hs
    rcases mem_image.mp hs with ⟨⟨⟨f, hf⟩, b⟩, _, rfl⟩
    let u := (hdata f hf).choose
    let hu_spec := (hdata f hf).choose_spec
    let v := hu_spec.choose
    let hv_spec := hu_spec.choose_spec
    let w := hv_spec.choose
    let hw_spec := hv_spec.choose_spec
    have hue : u ∈ e := hw_spec.1
    have hve : v ∈ e := hw_spec.2.1
    have hwe : w ∉ e := hw_spec.2.2.2.1
    have hf_eq : f = {u, v, w} := hw_spec.2.2.2.2
    have hfB : f ∈ B.edges := (mem_erase.mp hf).2
    cases b
    · change s(w, v) ∈ B.shadowGraph.edgeFinset
      rw [SimpleGraph.mem_edgeFinset, B.shadowGraph.mem_edgeSet, Block.shadowGraph_adj]
      exact ⟨fun h ↦ hwe (h ▸ hve), f, hfB, hf_eq ▸ by simp, hf_eq ▸ by simp⟩
    · change s(w, u) ∈ B.shadowGraph.edgeFinset
      rw [SimpleGraph.mem_edgeFinset, B.shadowGraph.mem_edgeSet, Block.shadowGraph_adj]
      exact ⟨fun h ↦ hwe (h ▸ hue), f, hfB, hf_eq ▸ by simp, hf_eq ▸ by simp⟩
  have hcross_inj : Function.Injective crossMap := by
    rintro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ hEq
    rcases s₁ with ⟨f₁, hf₁⟩
    rcases s₂ with ⟨f₂, hf₂⟩
    let u₁ := (hdata f₁ hf₁).choose
    let v₁ := (hdata f₁ hf₁).choose_spec.choose
    let w₁ := (hdata f₁ hf₁).choose_spec.choose_spec.choose
    let hsp₁ := (hdata f₁ hf₁).choose_spec.choose_spec.choose_spec
    let u₂ := (hdata f₂ hf₂).choose
    let v₂ := (hdata f₂ hf₂).choose_spec.choose
    let w₂ := (hdata f₂ hf₂).choose_spec.choose_spec.choose
    let hsp₂ := (hdata f₂ hf₂).choose_spec.choose_spec.choose_spec
    have hw1_not : w₁ ∉ e := hsp₁.2.2.2.1
    have hw2_not : w₂ ∉ e := hsp₂.2.2.2.1
    have hf1_eq : f₁ = {u₁, v₁, w₁} := hsp₁.2.2.2.2
    have hf2_eq : f₂ = {u₂, v₂, w₂} := hsp₂.2.2.2.2
    have hw1_in_s2 : w₁ ∈ crossMap (⟨f₂, hf₂⟩, b₂) := by
      rw [← hEq]
      cases b₁
      · change w₁ ∈ s(w₁, v₁); exact Sym2.mem_mk_left w₁ v₁
      · change w₁ ∈ s(w₁, u₁); exact Sym2.mem_mk_left w₁ u₁
    have hw12 : w₁ = w₂ := by
      cases b₂
      · change w₁ ∈ s(w₂, v₂) at hw1_in_s2
        rcases Sym2.mem_iff.mp hw1_in_s2 with h | h
        · exact h
        · exact absurd (h ▸ hsp₂.2.1) hw1_not
      · change w₁ ∈ s(w₂, u₂) at hw1_in_s2
        rcases Sym2.mem_iff.mp hw1_in_s2 with h | h
        · exact h
        · exact absurd (h ▸ hsp₂.1) hw1_not
    have hf12 : f₁ = f₂ := by
      by_contra hne
      have h1B : f₁ ∈ B.edges := (mem_erase.mp hf₁).2
      have h2B : f₂ ∈ B.edges := (mem_erase.mp hf₂).2
      have hmem : w₁ ∈ f₁ ∩ f₂ := mem_inter.mpr
        ⟨hf1_eq ▸ by simp, hw12 ▸ hf2_eq ▸ by simp⟩
      exact hw1_not (hdisj f₁ h1B (mem_erase.mp hf₁).1 f₂ h2B (mem_erase.mp hf₂).1 hne hmem)
    subst hf12
    have hb12 : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · have hv_in : v₁ ∈ crossMap (⟨f₁, hf₂⟩, true) := by
          rw [← hEq]; change v₁ ∈ s(w₁, v₁); exact Sym2.mem_mk_right w₁ v₁
        change v₁ ∈ s(w₁, u₁) at hv_in
        rcases Sym2.mem_iff.mp hv_in with hvw | hvu
        · exact absurd (hvw ▸ hsp₁.2.1) hw1_not
        · exact absurd hvu.symm hsp₁.2.2.1
      · have hu_in : u₁ ∈ crossMap (⟨f₁, hf₂⟩, false) := by
          rw [← hEq]; change u₁ ∈ s(w₁, u₁); exact Sym2.mem_mk_right w₁ u₁
        change u₁ ∈ s(w₁, v₁) at hu_in
        rcases Sym2.mem_iff.mp hu_in with huw | huv
        · exact absurd (huw ▸ hsp₁.1) hw1_not
        · exact absurd huv hsp₁.2.2.1
      · rfl
    subst hb12
    rfl
  have hcard_cross : #crossEdges = 2 * #S := by
    dsimp only [crossEdges]
    rw [card_image_of_injective _ hcross_inj, card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_bool, mul_comm]
  have hdisj_ec : Disjoint edgesInE crossEdges := by
    refine Finset.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
    rcases mem_image.mp hs1 with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases mem_offDiag.mp hxy with ⟨hx, hy, _⟩
    rcases mem_image.mp hs2 with ⟨⟨⟨f, hf⟩, b⟩, _, hEq⟩
    let u := (hdata f hf).choose
    let v := (hdata f hf).choose_spec.choose
    let w := (hdata f hf).choose_spec.choose_spec.choose
    have hw_not : w ∉ e := (hdata f hf).choose_spec.choose_spec.choose_spec.2.2.2.1
    have hw_in : w ∈ s(x, y) := by
      rw [← hEq]
      cases b <;> simp [crossMap, w]
    rcases Sym2.mem_iff.mp hw_in with rfl | rfl
    · exact hw_not hx
    · exact hw_not hy
  calc 2 * #B.edges = 2 * (#S + 1) := by rw [hS_card]
    _ ≤ #edgesInE + #crossEdges := by rw [hcard_inE, hcard_cross]; omega
    _ = #(edgesInE ∪ crossEdges) := (card_union_of_disjoint hdisj_ec).symm
    _ ≤ #B.shadowGraph.edgeFinset := card_le_card (union_subset hinE_sub hcross_sub)

/-- For every block `B` of a Berge-$C_4$-free `3`-uniform hypergraph,
$|E(\partial B)| \ge 2|E(B)|$. -/
theorem Block.two_mul_card_edges_le_card_shadowGraph_edgeFinset {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) (B : Block H) :
    2 * #B.edges ≤ #B.shadowGraph.edgeFinset := by
  rcases B.isIsoK4Minus_or_isStarLike hfree with hk4 | hstar
  · rw [Block.isIsoK4Minus_iff, UniformHypergraph.isIso_iff] at hk4
    rcases hk4 with ⟨φ⟩
    have he3 : #B.edges = 3 := by
      rw [← B.card_subhypergraph_edges, φ.card_edges_eq, card_k4Minus_edges]
    let v : Fin 4 → V := fun i ↦ (φ.symm i).1
    have hv_inj : Function.Injective v :=
      fun i j hEq ↦ φ.symm.injective (Subtype.ext hEq)
    have hmem_pair : ∀ i j : Fin 4, i ≠ j →
        ∃ e ∈ k4Minus.edges, i ∈ e ∧ j ∈ e := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals
        first
        | exact absurd rfl hij
        | exact ⟨{0, 1, 2}, by simp [k4Minus_edges_def], by decide, by decide⟩
        | exact ⟨{0, 1, 3}, by simp [k4Minus_edges_def], by decide, by decide⟩
        | exact ⟨{0, 2, 3}, by simp [k4Minus_edges_def], by decide, by decide⟩
    have hadj : ∀ i j : Fin 4, i ≠ j → B.shadowGraph.Adj (v i) (v j) := by
      intro i j hij
      rcases hmem_pair i j hij with ⟨e, he, hie, hje⟩
      have heB_sub : e.map φ.symm.toEquiv.toEmbedding ∈ B.subhypergraph.edges :=
        φ.symm.map_mem_edges_iff.mpr he
      have heB : (e.map φ.symm.toEquiv.toEmbedding).map (Function.Embedding.subtype _) ∈
          B.edges := Block.mem_subhypergraph_edges_iff.mp heB_sub
      refine Block.shadowGraph_adj.mpr ⟨hv_inj.ne hij, _, heB, ?_, ?_⟩
      · exact mem_map.mpr ⟨φ.symm i, mem_map.mpr ⟨i, hie, rfl⟩, rfl⟩
      · exact mem_map.mpr ⟨φ.symm j, mem_map.mpr ⟨j, hje, rfl⟩, rfl⟩
    let pairs6 : Finset (Sym2 V) :=
      {s(v 0, v 1), s(v 0, v 2), s(v 0, v 3), s(v 1, v 2), s(v 1, v 3), s(v 2, v 3)}
    have hp6_sub : pairs6 ⊆ B.shadowGraph.edgeFinset := by
      intro s hs
      simp only [pairs6, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [SimpleGraph.mem_edgeFinset, B.shadowGraph.mem_edgeSet]
      · exact hadj 0 1 (by decide)
      · exact hadj 0 2 (by decide)
      · exact hadj 0 3 (by decide)
      · exact hadj 1 2 (by decide)
      · exact hadj 1 3 (by decide)
      · exact hadj 2 3 (by decide)
    have hcard6 : #pairs6 = 6 := by
      have hpairs_eq : pairs6 =
          ({s((0 : Fin 4), 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} :
            Finset (Sym2 (Fin 4))).image (Sym2.map v) := by
        ext s
        simp only [pairs6, mem_image, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨s(0, 1), Or.inl rfl, rfl⟩
          · exact ⟨s(0, 2), Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨s(0, 3), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨s(1, 2), Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
          · exact ⟨s(1, 3), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
          · exact ⟨s(2, 3), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩
        · rintro ⟨t, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rw [hpairs_eq, card_image_of_injective _ (Sym2.map.injective hv_inj)]
      decide
    rw [he3]
    exact (by omega : 2 * 3 ≤ 6).trans (hcard6.symm.trans_le (card_le_card hp6_sub))
  · exact two_mul_card_edges_le_shadow_of_starLike hstar

/-- Global shadow-degree sum lower bound (Eq. (2)): $\sum_v d_s(v) \ge 4m$. -/
theorem four_mul_card_edges_le_sum_shadowDegree {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    4 * #H.edges ≤ ∑ v : V, shadowDegree H v := by
  rw [sum_shadowDegree_eq_two_mul_sum_blocks, ← sum_card_block_edges H]
  calc 4 * ∑ B ∈ blocks H, #B.edges
      = 2 * ∑ B ∈ blocks H, 2 * #B.edges := by
        rw [← mul_sum]; ring
    _ ≤ 2 * ∑ B ∈ blocks H, #B.shadowGraph.edgeFinset := by
        refine Nat.mul_le_mul_left 2 (sum_le_sum fun B _ ↦ ?_)
        exact B.two_mul_card_edges_le_card_shadowGraph_edgeFinset hfree

/-- Global block-degree sum lower bound (Eq. (2)): $\sum_v d_b(v) \ge m$. -/
theorem card_edges_le_sum_blockDegree {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (SimpleGraph.cycleGraph 4)) :
    #H.edges ≤ ∑ v : V, blockDegree H v := by
  rw [sum_blockDegree_eq_sum_card_verts, ← sum_card_block_edges H]
  exact sum_le_sum fun B _ ↦ B.card_edges_le_card_verts hfree

end BlockInequalities

end Papers.arxiv_2606_07126
