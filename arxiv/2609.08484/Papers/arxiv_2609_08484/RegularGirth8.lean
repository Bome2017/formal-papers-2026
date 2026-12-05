module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Michael S. Lang, "Sequence
   b-colorings in graphs", arXiv:2609.08484, https://arxiv.org/abs/2609.08484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08484.RegularGirth67

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Sequence b-Colorings of Regular Graphs: Girth 7, Cubic Girth 6, and Girth 8

Formalizes the remaining regular-graph girth results from Section 5 of
`arXiv:2609.08484` on top of `RegularGirth67`:
- Theorem `t:girth7`: every finite nonempty `d`-regular graph (`d ≥ 3`) of girth at least `7`
  realizes `(2^{d+1})`.
- Theorem `t:cubicGirth6`: every finite nonempty `3`-regular graph of girth at least `6`
  realizes `(2, 2, 2, 2)`.
- Conjecture `c:girth6`: `regularGirth6Conjecture.{u}` (every finite nonempty connected
  `d`-regular graph with `d ≥ 3` and girth at least `6` realizes `(2^{d+1})`).
- Theorem `t:girth8`: every finite nonempty `d`-regular graph (`d ≥ 2`) of girth at least `8`
  realizes `(d^d, 1)`.

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 5
  (`\label{s:reg}`, lines 580–748).
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2609_08484

/-! ### 1. Theorem `t:girth7` (`(2^{d+1})`) -/

section Girth7

private structure SideLeaf {V I : Type*} [Fintype I] {G : SimpleGraph V} {u v : V}
    (s₁ : EdgeSide G I u v) (i₀ : I) where
  pt : V
  pt_mem : pt ∈ s₁.sec i₀
  verts : Finset V
  verts_card : verts.card = Fintype.card I
  verts_adj : ∀ {w : V}, w ∈ verts → G.Adj pt w
  verts_ne_nbrv : ∀ {w : V}, w ∈ verts → w ≠ s₁.nbrv i₀

private noncomputable def mkSideLeaf {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} {d : ℕ} (hncard : ∀ x : V, (G.neighborSet x).ncard = d)
    (hI : Fintype.card I = d - 1) {u v : V} (s₁ : EdgeSide G I u v) (i₀ : I)
    (pt : V) (hpt : pt ∈ s₁.sec i₀) : SideLeaf s₁ i₀ := by
  let nbr (x : V) : Finset V := (Set.toFinite (G.neighborSet x)).toFinset
  have hmem (x w : V) : w ∈ nbr x ↔ G.Adj x w := Set.Finite.mem_toFinset _
  have hcard (x : V) : (nbr x).card = d := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hncard x
  refine ⟨pt, hpt, (nbr pt).erase (s₁.nbrv i₀), ?_,
    fun hw ↦ (hmem _ _).mp (Finset.mem_of_mem_erase hw), fun hw ↦ (Finset.mem_erase.mp hw).1⟩
  rw [Finset.card_erase_of_mem ((hmem _ _).mpr (s₁.sec_adj i₀ hpt).symm), hcard, hI]

section SideLeafProps

variable {V I : Type*} [Fintype I] {G : SimpleGraph V} {u v : V}

private lemma SideLeaf.ne_pt {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    {w : V} (hw : w ∈ L.verts) : w ≠ L.pt := (L.verts_adj hw).ne'

private lemma SideLeaf.ne_root {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    (hg4 : (4 : ℕ∞) ≤ G.egirth) {w : V} (hw : w ∈ L.verts) : w ≠ u :=
  fun h ↦ s₁.sec_not_adj_root hg4 i₀ L.pt_mem (h ▸ L.verts_adj hw).symm

private lemma SideLeaf.ne_opp {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) {w : V} (hw : w ∈ L.verts) : w ≠ v :=
  fun h ↦ s₁.sec_not_adj_opp hg5 huv i₀ L.pt_mem (h ▸ L.verts_adj hw).symm

private lemma SideLeaf.ne_nbrv {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (j : I) {w : V} (hw : w ∈ L.verts) : w ≠ s₁.nbrv j := by
  by_cases hj : j = i₀
  · exact hj ▸ L.verts_ne_nbrv hw
  · exact fun h ↦ s₁.sec_not_adj_nbrv_ne hg5 hj L.pt_mem (h ▸ L.verts_adj hw).symm

private lemma SideLeaf.ne_nbrv_opp {s₁ : EdgeSide G I u v} (s₂ : EdgeSide G I v u) {i₀ : I}
    (L : SideLeaf s₁ i₀) (hg6 : (6 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) (j : I) {w : V}
    (hw : w ∈ L.verts) : w ≠ s₂.nbrv j :=
  fun h ↦ s₁.sec_not_adj_nbrv_opp s₂ hg6 huv i₀ j L.pt_mem (h ▸ L.verts_adj hw).symm

private lemma SideLeaf.not_adj_root {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {w : V} (hw : w ∈ L.verts) : ¬ G.Adj u w := fun h ↦
  no_c4_of_egirth_ge_five hg5 (s₁.adj_root i₀) (s₁.sec_adj i₀ L.pt_mem) (L.verts_adj hw) h.symm
    (s₁.sec_ne_root i₀ L.pt_mem).symm (L.ne_nbrv hg5 i₀ hw).symm

private lemma SideLeaf.not_adj_opp {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    (hg6 : (6 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) {w : V} (hw : w ∈ L.verts) :
    ¬ G.Adj v w := fun h ↦
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg6
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg6
  no_c5_of_egirth_ge_six hg6 (s₁.adj_root i₀) (s₁.sec_adj i₀ L.pt_mem)
    (L.verts_adj hw) h.symm huv.symm <|
    nodup5 ⟨(s₁.nbrv_ne_root i₀).symm, (s₁.sec_ne_root i₀ L.pt_mem).symm,
        (L.ne_root hg4 hw).symm, huv.ne⟩
      ⟨(s₁.sec_ne_nbrv hg4 i₀ i₀ L.pt_mem).symm, (L.ne_nbrv hg5 i₀ hw).symm, s₁.ne_opp i₀⟩
      ⟨(L.verts_adj hw).ne, s₁.sec_ne_opp hg4 huv i₀ L.pt_mem⟩ (L.ne_opp hg5 huv hw)

private lemma SideLeaf.not_adj_nbrv {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    (hg6 : (6 : ℕ∞) ≤ G.egirth) (j : I) {w : V} (hw : w ∈ L.verts) :
    ¬ G.Adj (s₁.nbrv j) w := fun h ↦ by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg6
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg6
  by_cases hj : j = i₀
  · subst hj
    exact no_triangle_of_egirth_ge_four hg4 (s₁.sec_adj j L.pt_mem) (L.verts_adj hw) h.symm
  · exact no_c5_of_egirth_ge_six hg6 (s₁.adj_root i₀) (s₁.sec_adj i₀ L.pt_mem)
      (L.verts_adj hw) h.symm (s₁.adj_root j).symm <|
      nodup5 ⟨(s₁.nbrv_ne_root i₀).symm, (s₁.sec_ne_root i₀ L.pt_mem).symm,
          (L.ne_root hg4 hw).symm, (s₁.nbrv_ne_root j).symm⟩
        ⟨(s₁.sec_ne_nbrv hg4 i₀ i₀ L.pt_mem).symm, (L.ne_nbrv hg5 i₀ hw).symm,
          fun he ↦ hj (s₁.nbrv_inj he).symm⟩
        ⟨(L.verts_adj hw).ne, s₁.sec_ne_nbrv hg4 i₀ j L.pt_mem⟩ (L.ne_nbrv hg5 j hw)

private lemma SideLeaf.not_adj_nbrv_opp {s₁ : EdgeSide G I u v} (s₂ : EdgeSide G I v u) {i₀ : I}
    (L : SideLeaf s₁ i₀) (hg : (7 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) (j : I) {w : V}
    (hw : w ∈ L.verts) : ¬ G.Adj (s₂.nbrv j) w := fun h ↦
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  no_c6_of_egirth_ge_seven hg (s₁.adj_root i₀) (s₁.sec_adj i₀ L.pt_mem)
    (L.verts_adj hw) h.symm (s₂.adj_root j).symm huv.symm <|
    nodup6 ⟨(s₁.nbrv_ne_root i₀).symm, (s₁.sec_ne_root i₀ L.pt_mem).symm,
        (L.ne_root hg4 hw).symm, (s₂.ne_opp j).symm, huv.ne⟩
      ⟨(s₁.sec_ne_nbrv hg4 i₀ i₀ L.pt_mem).symm, (L.ne_nbrv hg5 i₀ hw).symm,
        s₁.nbrv_ne_opp s₂ hg4 huv i₀ j, s₁.ne_opp i₀⟩
      ⟨(L.verts_adj hw).ne, s₁.sec_ne_nbrv_opp s₂ hg5 huv i₀ j L.pt_mem,
        s₁.sec_ne_opp hg4 huv i₀ L.pt_mem⟩
      ⟨L.ne_nbrv_opp s₂ (le_trans (by decide) hg) huv j hw, L.ne_opp hg5 huv hw⟩
      (s₂.nbrv_ne_root j)

private lemma SideLeaf.not_mem_sec {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    (hg6 : (6 : ℕ∞) ≤ G.egirth) (j : I) {w : V} (hw : w ∈ L.verts) : w ∉ s₁.sec j :=
  fun h ↦ L.not_adj_nbrv hg6 j hw (s₁.sec_adj j h)

private lemma SideLeaf.not_mem_sec_opp {s₁ : EdgeSide G I u v} (s₂ : EdgeSide G I v u) {i₀ : I}
    (L : SideLeaf s₁ i₀) (hg : (7 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) (j : I) {w : V}
    (hw : w ∈ L.verts) : w ∉ s₂.sec j :=
  fun h ↦ L.not_adj_nbrv_opp s₂ hg huv j hw (s₂.sec_adj j h)

private lemma SideLeaf.not_adj_sec_ne {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    (hg : (7 : ℕ∞) ≤ G.egirth) {j : I} {p w : V} (hp : p ∈ s₁.sec j) (hpx : p ≠ L.pt)
    (hw : w ∈ L.verts) : ¬ G.Adj p w := fun hadj ↦ by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  by_cases hj : j = i₀
  · subst hj
    exact no_c4_of_egirth_ge_five hg5 (s₁.sec_adj j L.pt_mem) (L.verts_adj hw) hadj.symm
      (s₁.sec_adj j hp).symm (L.ne_nbrv hg5 j hw).symm hpx.symm
  · exact no_c6_of_egirth_ge_seven hg (s₁.adj_root i₀) (s₁.sec_adj i₀ L.pt_mem)
      (L.verts_adj hw) hadj.symm (s₁.sec_adj j hp).symm (s₁.adj_root j).symm <|
      nodup6 ⟨(s₁.nbrv_ne_root i₀).symm, (s₁.sec_ne_root i₀ L.pt_mem).symm,
          (L.ne_root hg4 hw).symm, (s₁.sec_ne_root j hp).symm, (s₁.nbrv_ne_root j).symm⟩
        ⟨(s₁.sec_ne_nbrv hg4 i₀ i₀ L.pt_mem).symm, (L.ne_nbrv hg5 i₀ hw).symm,
          (s₁.sec_ne_nbrv hg4 j i₀ hp).symm, fun he ↦ hj (s₁.nbrv_inj he).symm⟩
        ⟨(L.verts_adj hw).ne, hpx.symm, s₁.sec_ne_nbrv hg4 i₀ j L.pt_mem⟩
        ⟨hadj.symm.ne, L.ne_nbrv hg5 j hw⟩ (s₁.sec_ne_nbrv hg4 j j hp)

private lemma SideLeaf.not_adj_verts {s₁ : EdgeSide G I u v} {i₀ : I} (L : SideLeaf s₁ i₀)
    (hg4 : (4 : ℕ∞) ≤ G.egirth) {w₁ w₂ : V} (h₁ : w₁ ∈ L.verts) (h₂ : w₂ ∈ L.verts) :
    ¬ G.Adj w₁ w₂ := fun hadj ↦
  no_triangle_of_egirth_ge_four hg4 (L.verts_adj h₁) hadj (L.verts_adj h₂).symm

private lemma SideLeaf.adj_opp_unique_right {s₁ : EdgeSide G I u v} (s₂ : EdgeSide G I v u) {i₀ : I}
    (L : SideLeaf s₁ i₀) (hg : (7 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) {w : V} (hw : w ∈ L.verts)
    {j₁ j₂ : I} {p₁ p₂ : V} (hp₁ : p₁ ∈ s₂.sec j₁) (hp₂ : p₂ ∈ s₂.sec j₂)
    (ha₁ : G.Adj w p₁) (ha₂ : G.Adj w p₂) : p₁ = p₂ := by
  by_contra hne
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg6 : (6 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  by_cases hj : j₁ = j₂
  · subst hj
    exact no_c4_of_egirth_ge_five hg5 ha₁ (s₂.sec_adj j₁ hp₁).symm (s₂.sec_adj j₁ hp₂) ha₂.symm
      (L.ne_nbrv_opp s₂ hg6 huv j₁ hw) hne
  · exact no_c6_of_egirth_ge_seven hg ha₁ (s₂.sec_adj j₁ hp₁).symm (s₂.adj_root j₁).symm
      (s₂.adj_root j₂) (s₂.sec_adj j₂ hp₂) ha₂.symm <|
      nodup6 ⟨ha₁.ne, L.ne_nbrv_opp s₂ hg6 huv j₁ hw, L.ne_opp hg5 huv hw,
          L.ne_nbrv_opp s₂ hg6 huv j₂ hw, ha₂.ne⟩
        ⟨s₂.sec_ne_nbrv hg4 j₁ j₁ hp₁, s₂.sec_ne_root j₁ hp₁, s₂.sec_ne_nbrv hg4 j₁ j₂ hp₁, hne⟩
        ⟨s₂.nbrv_ne_root j₁, fun he ↦ hj (s₂.nbrv_inj he), (s₂.sec_ne_nbrv hg4 j₂ j₁ hp₂).symm⟩
        ⟨(s₂.nbrv_ne_root j₂).symm, (s₂.sec_ne_root j₂ hp₂).symm⟩
        (s₂.sec_ne_nbrv hg4 j₂ j₂ hp₂).symm

private lemma SideLeaf.adj_opp_unique_left {s₁ : EdgeSide G I u v} (s₂ : EdgeSide G I v u) {i₀ : I}
    (L : SideLeaf s₁ i₀) (hg : (7 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) {j : I} {w₁ w₂ p₁ p₂ : V}
    (hw₁ : w₁ ∈ L.verts) (hw₂ : w₂ ∈ L.verts) (hp₁ : p₁ ∈ s₂.sec j) (hp₂ : p₂ ∈ s₂.sec j)
    (ha₁ : G.Adj w₁ p₁) (ha₂ : G.Adj w₂ p₂) : w₁ = w₂ := by
  by_contra hne
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg6 : (6 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  by_cases hp : p₁ = p₂
  · subst hp
    exact no_c4_of_egirth_ge_five hg5 (L.verts_adj hw₁) ha₁ ha₂.symm (L.verts_adj hw₂).symm
      (fun heq ↦ s₁.sec_disj_opp s₂ hg6 huv L.pt_mem (heq.symm ▸ hp₁)) hne
  · exact no_c6_of_egirth_ge_seven hg (L.verts_adj hw₁) ha₁ (s₂.sec_adj j hp₁).symm
      (s₂.sec_adj j hp₂) ha₂.symm (L.verts_adj hw₂).symm <|
      nodup6 ⟨(L.ne_pt hw₁).symm, fun heq ↦ s₁.sec_disj_opp s₂ hg6 huv L.pt_mem (heq.symm ▸ hp₁),
          s₁.sec_ne_nbrv_opp s₂ hg5 huv i₀ j L.pt_mem,
          fun heq ↦ s₁.sec_disj_opp s₂ hg6 huv L.pt_mem (heq.symm ▸ hp₂), (L.ne_pt hw₂).symm⟩
        ⟨ha₁.ne, L.ne_nbrv_opp s₂ hg6 huv j hw₁,
          fun heq ↦ L.not_mem_sec_opp s₂ hg huv j hw₁ (heq.symm ▸ hp₂), hne⟩
        ⟨s₂.sec_ne_nbrv hg4 j j hp₁, hp,
          fun heq ↦ L.not_mem_sec_opp s₂ hg huv j hw₂ (heq.symm ▸ hp₁)⟩
        ⟨(s₂.sec_ne_nbrv hg4 j j hp₂).symm, (L.ne_nbrv_opp s₂ hg6 huv j hw₂).symm⟩ ha₂.symm.ne

private lemma SideLeaf.opp_adj_at_most_one {s₁ : EdgeSide G I u v} (s₂ : EdgeSide G I v u) {i₀ : I}
    (L : SideLeaf s₁ i₀) (hg : (7 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) {j : I} {p₁ p₂ : V}
    (hp₁ : p₁ ∈ s₂.sec j) (hp₂ : p₂ ∈ s₂.sec j)
    (h₁ : ∃ w₁ ∈ L.verts, G.Adj w₁ p₁) (h₂ : ∃ w₂ ∈ L.verts, G.Adj w₂ p₂) : p₁ = p₂ := by
  obtain ⟨w₁, hw₁, ha₁⟩ := h₁; obtain ⟨w₂, hw₂, ha₂⟩ := h₂
  obtain rfl := L.adj_opp_unique_left s₂ hg huv hw₁ hw₂ hp₁ hp₂ ha₁ ha₂
  exact L.adj_opp_unique_right s₂ hg huv hw₁ hp₁ hp₂ ha₁ ha₂

end SideLeafProps

private inductive VPart7 (V I : Type*) (A B : I → Finset V) (C D : Finset V) where
  | ptA0 | ptB0 | ptAv (i : I) | ptBv (i : I)
  | ptA (i : I) (u : ↥(A i)) | ptB (i : I) (v : ↥(B i))
  | ptC (w : ↥C) | ptD (z : ↥D)

private def VPart7.rank {V I : Type*} {A B : I → Finset V} {C D : Finset V} :
    VPart7 V I A B C D → ℕ
  | .ptA0 => 0 | .ptB0 => 1 | .ptAv _ => 2 | .ptBv _ => 3
  | .ptA _ _ => 4 | .ptB _ _ => 5 | .ptC _ => 6 | .ptD _ => 7

/-- Theorem `t:girth7`: every finite nonempty `d`-regular graph (`d ≥ 3`) with `(7 : ℕ∞) ≤ G.egirth`
realizes `(2^{d+1})`. -/
theorem realizes_constFinSeq_two_of_isRegularOfDegree_of_egirth_ge_seven {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : (7 : ℕ∞) ≤ G.egirth) :
    RealizesFinSeq G (constFinSeq 2 (d + 1)) := by
  have hncard : ∀ v, (G.neighborSet v).ncard = d := fun v ↦ by
    rw [SimpleGraph.ncard_neighborSet, hreg v]
  classical
  cases nonempty_fintype V
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg6 : (6 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨b, hab⟩ : ∃ b, G.Adj a b :=
    (Set.nonempty_of_ncard_ne_zero (by rw [hncard a]; omega) : (G.neighborSet a).Nonempty)
  let c1 : Fin (d + 1) := 1
  let cMin : Fin (d + 1) := ⟨2, by omega⟩
  have h1lt : 1 < d + 1 := by omega
  have h01 : (0 : Fin (d + 1)) ≠ 1 := by
    rw [ne_eq, Fin.ext_iff]; simp [Nat.mod_eq_of_lt h1lt]
  have hcMin0 : cMin ≠ 0 := Fin.ne_of_gt (by simp [Fin.lt_def, cMin])
  have hcMin1 : cMin ≠ 1 := Fin.ne_of_gt (by simp [Fin.lt_def, cMin, Nat.mod_eq_of_lt h1lt])
  have hc1_last : c1 ≠ Fin.last d :=
    Fin.ne_of_lt (by simp [Fin.lt_def, c1, Nat.mod_eq_of_lt h1lt]; omega)
  have h0_last : (0 : Fin (d + 1)) ≠ Fin.last d :=
    Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
  let I := {c : Fin (d + 1) // c ≠ 0 ∧ c ≠ 1}
  have hIcard : Fintype.card I = d - 1 := by simpa [I] using card_subtype_ne_two h01
  let iMin : I := ⟨cMin, hcMin0, hcMin1⟩
  let iMax : I := ⟨Fin.last d, h0_last.symm, hc1_last.symm⟩
  let sA := mkEdgeSide hncard hIcard hab; let sB := mkEdgeSide hncard hIcard hab.symm
  have hAcard (i : I) : (sA.sec i).card = d - 1 := (sA.sec_card i).trans hIcard
  have hBcard (i : I) : (sB.sec i).card = d - 1 := (sB.sec_card i).trans hIcard
  obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by rw [hAcard iMin]; omega : 0 < (sA.sec iMin).card)
  let LC := mkSideLeaf hncard hIcard sA iMin x hxA
  have hCcard : LC.verts.card = d - 1 := LC.verts_card.trans hIcard
  let KC := {c : Fin (d + 1) // c ≠ 1 ∧ c ≠ cMin}
  have hKCcard : Fintype.card KC = d - 1 := by simpa [KC] using card_subtype_ne_two hcMin1.symm
  let colC : ↥LC.verts ≃ KC :=
    (Fintype.equivFinOfCardEq (by simp [hCcard])).trans (Fintype.equivFinOfCardEq hKCcard).symm
  obtain ⟨y, hyB, hy_no_C⟩ : ∃ y ∈ sB.sec iMax, ∀ w ∈ LC.verts, ¬ G.Adj w y := by
    by_contra! hall
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ :=
      Finset.one_lt_card.mp (by rw [hBcard iMax]; omega : 1 < (sB.sec iMax).card)
    exact hne (LC.opp_adj_at_most_one sB hg hab hv₁ hv₂ (hall v₁ hv₁) (hall v₂ hv₂))
  let LD := mkSideLeaf hncard hIcard sB iMax y hyB
  have hDcard : LD.verts.card = d - 1 := LD.verts_card.trans hIcard
  have hx_not_adj_D : ∀ {z : V}, z ∈ LD.verts → ¬ G.Adj x z := fun {z} hz hadj ↦
    hy_no_C z (Finset.mem_erase.mpr
      ⟨LD.ne_nbrv_opp sA hg6 hab.symm iMin hz, (Set.Finite.mem_toFinset _).mpr hadj⟩)
      (LD.verts_adj hz).symm
  have hCD_one : ∀ {w₁ w₂ z₁ z₂ : V}, w₁ ∈ LC.verts → w₂ ∈ LC.verts →
      z₁ ∈ LD.verts → z₂ ∈ LD.verts → G.Adj w₁ z₁ → G.Adj w₂ z₂ → w₁ = w₂ ∧ z₁ = z₂ := by
    intro w₁ w₂ z₁ z₂ hw₁ hw₂ hz₁ hz₂ ha₁ ha₂
    by_cases hz : z₁ = z₂
    · subst hz; refine ⟨?_, rfl⟩; by_contra hne
      exact no_c4_of_egirth_ge_five hg5 (LC.verts_adj hw₁) ha₁ ha₂.symm (LC.verts_adj hw₂).symm
        (fun heq ↦ LD.not_mem_sec_opp sA hg hab.symm iMin hz₁ (heq ▸ LC.pt_mem)) hne
    · by_cases hw : w₁ = w₂
      · subst hw; exfalso
        exact no_c4_of_egirth_ge_five hg5 (LD.verts_adj hz₁) ha₁.symm ha₂ (LD.verts_adj hz₂).symm
          (fun heq ↦ LC.not_mem_sec_opp sB hg hab iMax hw₁ (heq ▸ LD.pt_mem)) hz
      · exfalso
        exact no_c6_of_egirth_ge_seven hg (LC.verts_adj hw₁) ha₁ (LD.verts_adj hz₁).symm
          (LD.verts_adj hz₂) ha₂.symm (LC.verts_adj hw₂).symm <|
          nodup6 ⟨(LC.ne_pt hw₁).symm,
              fun heq ↦ LD.not_mem_sec_opp sA hg hab.symm iMin hz₁ (heq ▸ LC.pt_mem),
              fun heq ↦ sA.sec_disj_opp sB hg6 hab LC.pt_mem (heq ▸ LD.pt_mem),
              fun heq ↦ LD.not_mem_sec_opp sA hg hab.symm iMin hz₂ (heq ▸ LC.pt_mem),
              (LC.ne_pt hw₂).symm⟩
            ⟨ha₁.ne, fun heq ↦ LC.not_mem_sec_opp sB hg hab iMax hw₁ (heq.symm ▸ LD.pt_mem),
              fun heq ↦ hy_no_C w₁ hw₁ (heq ▸ LD.verts_adj hz₂).symm, hw⟩
            ⟨LD.ne_pt hz₁, hz, fun heq ↦ hy_no_C w₂ hw₂ (heq ▸ (LD.verts_adj hz₁).symm)⟩
            ⟨(LD.ne_pt hz₂).symm, fun heq ↦ LC.not_mem_sec_opp sB hg hab iMax hw₂ (heq ▸ LD.pt_mem)⟩
            ha₂.symm.ne
  let KD := {c : Fin (d + 1) // c ≠ 0 ∧ c ≠ Fin.last d}
  have hKDcard : Fintype.card KD = d - 1 := by simpa [KD] using card_subtype_ne_two h0_last
  let cD_C : KD := ⟨1, h01.symm, hc1_last⟩
  let eD0 : ↥LD.verts ≃ KD :=
    (Fintype.equivFinOfCardEq (by simp [hDcard])).trans (Fintype.equivFinOfCardEq hKDcard).symm
  let colD : ↥LD.verts ≃ KD :=
    if hC : ∃ z : ↥LD.verts, ∃ w ∈ LC.verts, G.Adj w z.1 then
      eD0.trans (Equiv.swap (eD0 hC.choose) cD_C)
    else eD0
  have hcolD_C : ∀ (z : ↥LD.verts) (w : ↥LC.verts), G.Adj w.1 z.1 → (colD z).1 = 1 := by
    intro z w hadj
    have hC : ∃ z' : ↥LD.verts, ∃ w' ∈ LC.verts, G.Adj w' z'.1 := ⟨z, w.1, w.2, hadj⟩
    have hz_eq : hC.choose = z := Subtype.ext
      (hCD_one hC.choose_spec.choose_spec.1 w.2 hC.choose.2 z.2
        hC.choose_spec.choose_spec.2 hadj).2
    simp only [colD, hC, ↓reduceDIte, hz_eq, Equiv.trans_apply, Equiv.swap_apply_left, cD_C]
  let KA (i : I) := {c : Fin (d + 1) // c ≠ 0 ∧ c ≠ i.1}
  have hKAcard (i : I) : Fintype.card (KA i) = d - 1 := by
    simpa [KA] using card_subtype_ne_two i.2.1.symm
  let cA₀ : KA iMin := ⟨1, h01.symm, hcMin1.symm⟩
  have hA_d3 : d = 3 → ∀ (c : KA iMin) (z : ↥LD.verts), c ≠ cA₀ → c.1 ≠ (colD z).1 := by
    intro hd3 c z hne heq
    have hval : c.1.1 = 3 := by
      have := c.1.isLt; have hc0 : c.1.1 ≠ 0 := fun h ↦ c.2.1 (Fin.ext h)
      have hc1 : c.1.1 ≠ 1 := fun h ↦ hne (Subtype.ext (Fin.ext (by simp [cA₀, hd3, h])))
      have hc2 : c.1.1 ≠ 2 := fun h ↦ c.2.2 (Fin.ext (by simp [iMin, cMin, h]))
      omega
    exact (colD z).2.2 (heq.symm.trans (Fin.ext (by simp [hd3, hval])))
  obtain ⟨colA, hcolA_x, hcolA_avoid⟩ := exists_sec_equiv_avoiding hd sA.sec iMin x hxA KA
    (fun {_} c ↦ c.1) (fun {_} ↦ Subtype.val_injective) hAcard hKAcard cA₀ LD.verts
    (fun z ↦ (colD z).1) hA_d3
    (fun i p z₁ z₂ ha₁ ha₂ ↦ by
      by_contra hne
      exact no_c4_of_egirth_ge_five hg5 ha₁ (LD.verts_adj z₁.2).symm (LD.verts_adj z₂.2) ha₂.symm
        (fun heq ↦ sA.sec_disj_opp sB hg6 hab p.2 (heq ▸ LD.pt_mem)) (Subtype.coe_ne_coe.mpr hne))
    (fun i p₁ p₂ z₁ z₂ ha₁ ha₂ ↦ Subtype.ext (LD.opp_adj_at_most_one sA hg hab.symm p₁.2 p₂.2
      ⟨z₁.1, z₁.2, ha₁.symm⟩ ⟨z₂.1, z₂.2, ha₂.symm⟩))
  let KB (i : I) := {c : Fin (d + 1) // c ≠ 1 ∧ c ≠ i.1}
  have hKBcard (i : I) : Fintype.card (KB i) = d - 1 := by
    simpa [KB] using card_subtype_ne_two i.2.2.symm
  let cB₀ : KB iMax := ⟨0, h01, h0_last⟩
  have hB_d3 : d = 3 → ∀ (c : KB iMax) (w : ↥LC.verts), c ≠ cB₀ → c.1 ≠ (colC w).1 := by
    intro hd3 c w hne heq
    have hval : c.1.1 = 2 := by
      have := c.1.isLt
      have hc0 : c.1.1 ≠ 0 := fun h ↦ hne (Subtype.ext (Fin.ext (by simp [cB₀, h])))
      have hc1 : c.1.1 ≠ 1 := fun h ↦ c.2.1 (Fin.ext (by simp [hd3, h]))
      have hc3 : c.1.1 ≠ 3 := fun h ↦ c.2.2 (Fin.ext (by simp [iMax, hd3, h]))
      omega
    exact (colC w).2.2 (heq.symm.trans (Fin.ext (by simp [cMin, hval])))
  obtain ⟨colB, hcolB_y, hcolB_avoid⟩ := exists_sec_equiv_avoiding hd sB.sec iMax y hyB KB
    (fun {_} c ↦ c.1) (fun {_} ↦ Subtype.val_injective) hBcard hKBcard cB₀ LC.verts
    (fun w ↦ (colC w).1) hB_d3
    (fun i p w₁ w₂ ha₁ ha₂ ↦ by
      by_contra hne
      exact no_c4_of_egirth_ge_five hg5 ha₁ (LC.verts_adj w₁.2).symm (LC.verts_adj w₂.2) ha₂.symm
        (fun heq ↦ sB.sec_disj_opp sA hg6 hab.symm p.2 (heq ▸ LC.pt_mem))
        (Subtype.coe_ne_coe.mpr hne))
    (fun i p₁ p₂ w₁ w₂ ha₁ ha₂ ↦ Subtype.ext (LC.opp_adj_at_most_one sB hg hab p₁.2 p₂.2
      ⟨w₁.1, w₁.2, ha₁.symm⟩ ⟨w₂.1, w₂.2, ha₂.symm⟩))
  let toV : VPart7 V I sA.sec sB.sec LC.verts LD.verts → V
    | .ptA0 => a | .ptB0 => b | .ptAv i => sA.nbrv i | .ptBv i => sB.nbrv i
    | .ptA _ u => u.1 | .ptB _ v => v.1 | .ptC w => w.1 | .ptD z => z.1
  have htoV_inj : Function.Injective toV := by
    intro p q heq
    wlog hr : p.rank ≤ q.rank generalizing p q
    · exact (this heq.symm (Nat.le_of_not_ge hr)).symm
    cases p <;> cases q <;> try exact absurd hr (by simp only [VPart7.rank]; decide)
    all_goals simp only [toV] at heq
    · rfl
    · exact absurd heq hab.ne
    · exact absurd heq.symm (sA.nbrv_ne_root _)
    · exact absurd heq.symm (sB.ne_opp _)
    · exact absurd heq.symm (sA.sec_ne_root _ (Subtype.coe_prop _))
    · exact absurd heq.symm (sB.sec_ne_opp hg4 hab.symm _ (Subtype.coe_prop _))
    · exact absurd heq.symm (LC.ne_root hg4 (Subtype.coe_prop _))
    · exact absurd heq.symm (LD.ne_opp hg5 hab.symm (Subtype.coe_prop _))
    · rfl
    · exact absurd heq.symm (sA.ne_opp _)
    · exact absurd heq.symm (sB.nbrv_ne_root _)
    · exact absurd heq.symm (sA.sec_ne_opp hg4 hab _ (Subtype.coe_prop _))
    · exact absurd heq.symm (sB.sec_ne_root _ (Subtype.coe_prop _))
    · exact absurd heq.symm (LC.ne_opp hg5 hab (Subtype.coe_prop _))
    · exact absurd heq.symm (LD.ne_root hg4 (Subtype.coe_prop _))
    · exact congrArg VPart7.ptAv (sA.nbrv_inj heq)
    · exact absurd heq (sA.nbrv_ne_opp sB hg4 hab _ _)
    · exact absurd heq.symm (sA.sec_ne_nbrv hg4 _ _ (Subtype.coe_prop _))
    · exact absurd heq.symm (sB.sec_ne_nbrv_opp sA hg5 hab.symm _ _ (Subtype.coe_prop _))
    · exact absurd heq.symm (LC.ne_nbrv hg5 _ (Subtype.coe_prop _))
    · exact absurd heq.symm (LD.ne_nbrv_opp sA hg6 hab.symm _ (Subtype.coe_prop _))
    · exact congrArg VPart7.ptBv (sB.nbrv_inj heq)
    · exact absurd heq.symm (sA.sec_ne_nbrv_opp sB hg5 hab _ _ (Subtype.coe_prop _))
    · exact absurd heq.symm (sB.sec_ne_nbrv hg4 _ _ (Subtype.coe_prop _))
    · exact absurd heq.symm (LC.ne_nbrv_opp sB hg6 hab _ (Subtype.coe_prop _))
    · exact absurd heq.symm (LD.ne_nbrv hg5 _ (Subtype.coe_prop _))
    · rename_i i₁ u₁ i₂ u₂
      by_cases hi : i₁ = i₂
      · subst hi; exact congrArg (VPart7.ptA i₁) (Subtype.ext heq)
      · exact absurd (heq ▸ u₂.2) (sA.sec_disj hg5 hi u₁.2)
    · rename_i i u j v; exact absurd (heq ▸ v.2) (sA.sec_disj_opp sB hg6 hab u.2)
    · rename_i i u w; exact absurd (heq ▸ u.2) (LC.not_mem_sec hg6 i w.2)
    · rename_i i u z; exact absurd (heq ▸ u.2) (LD.not_mem_sec_opp sA hg hab.symm i z.2)
    · rename_i i₁ v₁ i₂ v₂
      by_cases hi : i₁ = i₂
      · subst hi; exact congrArg (VPart7.ptB i₁) (Subtype.ext heq)
      · exact absurd (heq ▸ v₂.2) (sB.sec_disj hg5 hi v₁.2)
    · rename_i i v w; exact absurd (heq ▸ v.2) (LC.not_mem_sec_opp sB hg hab i w.2)
    · rename_i i v z; exact absurd (heq ▸ v.2) (LD.not_mem_sec hg6 i z.2)
    · exact congrArg VPart7.ptC (Subtype.ext heq)
    · rename_i w z; exact absurd (heq ▸ LC.verts_adj w.2) (hx_not_adj_D z.2)
    · exact congrArg VPart7.ptD (Subtype.ext heq)
  let pCol : VPart7 V I sA.sec sB.sec LC.verts LD.verts → Fin (d + 1)
    | .ptA0 => 0 | .ptB0 => 1 | .ptAv i => i.1 | .ptBv i => i.1
    | .ptA i u => (colA i u).1 | .ptB i v => (colB i v).1
    | .ptC w => (colC w).1 | .ptD z => (colD z).1
  have hprop : ∀ p q : VPart7 V I sA.sec sB.sec LC.verts LD.verts,
      G.Adj (toV p) (toV q) → pCol p ≠ pCol q := by
    intro p q hadj
    wlog hr : p.rank ≤ q.rank generalizing p q
    · exact (this q p hadj.symm (Nat.le_of_not_ge hr)).symm
    cases p <;> cases q <;> try exact absurd hr (by simp only [VPart7.rank]; decide)
    all_goals simp only [toV] at hadj
    · exact (G.irrefl hadj).elim
    · exact h01
    · rename_i i; exact i.2.1.symm
    · rename_i i; exact i.2.1.symm
    · rename_i i u; exact (colA i u).2.1.symm
    · rename_i i v; exact (sB.sec_not_adj_opp hg5 hab.symm i v.2 hadj).elim
    · rename_i w; exact (LC.not_adj_root hg5 w.2 hadj).elim
    · rename_i z; exact (colD z).2.1.symm
    · exact (G.irrefl hadj).elim
    · rename_i i; exact i.2.2.symm
    · rename_i i; exact i.2.2.symm
    · rename_i i u; exact (sA.sec_not_adj_opp hg5 hab i u.2 hadj).elim
    · rename_i i v; exact (colB i v).2.1.symm
    · rename_i w; exact (colC w).2.1.symm
    · rename_i z; exact (LD.not_adj_root hg5 z.2 hadj).elim
    · rename_i i j; exact (sA.not_adj_nbrv hg4 i j hadj).elim
    · rename_i i j; exact (sA.not_adj_nbrv_opp sB hg5 hab i j hadj).elim
    · rename_i i j u
      by_cases hij : i = j
      · subst hij; exact (colA i u).2.2.symm
      · exact (sA.sec_not_adj_nbrv_ne hg5 hij u.2 hadj).elim
    · rename_i i j v; exact (sB.sec_not_adj_nbrv_opp sA hg6 hab.symm j i v.2 hadj).elim
    · rename_i i w; exact (LC.not_adj_nbrv hg6 i w.2 hadj).elim
    · rename_i i z; exact (LD.not_adj_nbrv_opp sA hg hab.symm i z.2 hadj).elim
    · rename_i i j; exact (sB.not_adj_nbrv hg4 i j hadj).elim
    · rename_i i j u; exact (sA.sec_not_adj_nbrv_opp sB hg6 hab j i u.2 hadj).elim
    · rename_i i j v
      by_cases hij : i = j
      · subst hij; exact (colB i v).2.2.symm
      · exact (sB.sec_not_adj_nbrv_ne hg5 hij v.2 hadj).elim
    · rename_i i w; exact (LC.not_adj_nbrv_opp sB hg hab i w.2 hadj).elim
    · rename_i i z; exact (LD.not_adj_nbrv hg6 i z.2 hadj).elim
    · rename_i i₁ u₁ i₂ u₂; exact (sA.sec_not_adj_sec hg6 u₁.2 u₂.2 hadj).elim
    · rename_i i u j v; exact (sA.sec_not_adj_sec_opp sB hg hab u.2 v.2 hadj).elim
    · rename_i i u w
      by_cases hux : u.1 = x
      · have hi : i = iMin := by_contra fun hne ↦ sA.sec_disj hg5 hne u.2 (hux ▸ hxA)
        subst hi; have hu : u = ⟨x, hxA⟩ := Subtype.ext hux; subst hu
        change (colA iMin ⟨x, hxA⟩).1 ≠ (colC w).1; rw [hcolA_x]; exact (colC w).2.1.symm
      · exact (LC.not_adj_sec_ne hg u.2 hux w.2 hadj).elim
    · rename_i i u z
      by_cases hux : u.1 = x
      · exact (hx_not_adj_D z.2 (hux ▸ hadj)).elim
      · exact hcolA_avoid i u z hux hadj
    · rename_i i₁ v₁ i₂ v₂; exact (sB.sec_not_adj_sec hg6 v₁.2 v₂.2 hadj).elim
    · rename_i i v w
      by_cases hvy : v.1 = y
      · exact (hy_no_C w.1 w.2 (hvy ▸ hadj.symm)).elim
      · exact hcolB_avoid i v w hvy hadj
    · rename_i i v z
      by_cases hvy : v.1 = y
      · have hi : i = iMax := by_contra fun hne ↦ sB.sec_disj hg5 hne v.2 (hvy ▸ hyB)
        subst hi; have hv : v = ⟨y, hyB⟩ := Subtype.ext hvy; subst hv
        change (colB iMax ⟨y, hyB⟩).1 ≠ (colD z).1; rw [hcolB_y]; exact (colD z).2.1.symm
      · exact (LD.not_adj_sec_ne hg v.2 hvy z.2 hadj).elim
    · rename_i w₁ w₂; exact (LC.not_adj_verts hg4 w₁.2 w₂.2 hadj).elim
    · rename_i w z
      change (colC w).1 ≠ (colD z).1; rw [hcolD_C z w hadj]; exact (colC w).2.1
    · rename_i z₁ z₂; exact (LD.not_adj_verts hg4 z₁.2 z₂.2 hadj).elim
  obtain ⟨c, hagree, hcdv⟩ := exists_coloring_extend_of_inj_part toV htoV_inj pCol hprop
    (fun v _ ↦ by rw [hncard])
  have hcdv_a : IsCDV G c a := hcdv .ptA0 fun col ↦ by
    by_cases h0 : col = 0; · exact Or.inl h0
    by_cases h1 : col = 1; · exact Or.inr ⟨.ptB0, hab, h1.symm⟩
    exact Or.inr ⟨.ptAv ⟨col, h0, h1⟩, sA.adj_root _, rfl⟩
  have hcdv_b : IsCDV G c b := hcdv .ptB0 fun col ↦ by
    by_cases h1 : col = 1; · exact Or.inl h1
    by_cases h0 : col = 0; · exact Or.inr ⟨.ptA0, hab.symm, h0.symm⟩
    exact Or.inr ⟨.ptBv ⟨col, h0, h1⟩, sB.adj_root _, rfl⟩
  have hcdv_x : IsCDV G c x := hcdv (.ptA iMin ⟨x, hxA⟩) fun col ↦ by
    by_cases h1 : col = 1; · exact Or.inl (by simp [pCol, hcolA_x, cA₀, h1])
    by_cases hMin : col = cMin; · exact Or.inr ⟨.ptAv iMin, (sA.sec_adj iMin hxA).symm, hMin.symm⟩
    obtain ⟨w, hw⟩ := colC.surjective ⟨col, h1, hMin⟩
    exact Or.inr ⟨.ptC w, LC.verts_adj w.2, congrArg Subtype.val hw⟩
  have hcdv_y : IsCDV G c y := hcdv (.ptB iMax ⟨y, hyB⟩) fun col ↦ by
    by_cases h0 : col = 0; · exact Or.inl (by simp [pCol, hcolB_y, cB₀, h0])
    by_cases hMax : col = Fin.last d
    · exact Or.inr ⟨.ptBv iMax, (sB.sec_adj iMax hyB).symm, hMax.symm⟩
    obtain ⟨z, hz⟩ := colD.surjective ⟨col, h0, hMax⟩
    exact Or.inr ⟨.ptD z, LD.verts_adj z.2, congrArg Subtype.val hz⟩
  have hcdv_av (i : I) : IsCDV G c (sA.nbrv i) := hcdv (.ptAv i) fun col ↦ by
    by_cases hi : col = i.1; · exact Or.inl hi
    by_cases h0 : col = 0; · exact Or.inr ⟨.ptA0, (sA.adj_root i).symm, h0.symm⟩
    obtain ⟨u, hu⟩ := (colA i).surjective ⟨col, h0, hi⟩
    exact Or.inr ⟨.ptA i u, sA.sec_adj i u.2, congrArg Subtype.val hu⟩
  have hcdv_bv (i : I) : IsCDV G c (sB.nbrv i) := hcdv (.ptBv i) fun col ↦ by
    by_cases hi : col = i.1; · exact Or.inl hi
    by_cases h1 : col = 1; · exact Or.inr ⟨.ptB0, (sB.adj_root i).symm, h1.symm⟩
    obtain ⟨v, hv⟩ := (colB i).surjective ⟨col, h1, hi⟩
    exact Or.inr ⟨.ptB i v, sB.sec_adj i v.2, congrArg Subtype.val hv⟩
  have hpair : ∀ {col : Fin (d + 1)} {u v : V}, u ≠ v → c u = col → IsCDV G c u →
      c v = col → IsCDV G c v → 2 ≤ cdvCount G c col := fun {col u v} hne hcu hdu hcv hdv ↦ by
    rw [cdvCount_def]
    refine (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard ?_)
    rintro w (rfl | rfl) <;> [exact ⟨hcu, hdu⟩; exact ⟨hcv, hdv⟩]
  refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun col ↦ ?_⟩
  rw [constFinSeq_apply]
  by_cases h0 : col = 0
  · subst h0
    exact hpair (fun h ↦ by
        have hh : VPart7.ptA0 = VPart7.ptB iMax ⟨y, hyB⟩ := htoV_inj h
        cases hh)
      (hagree .ptA0) hcdv_a
      (by simpa [pCol, hcolB_y, cB₀] using hagree (.ptB iMax ⟨y, hyB⟩)) hcdv_y
  · by_cases h1 : col = 1
    · subst h1
      exact hpair (fun h ↦ by
          have hh : VPart7.ptB0 = VPart7.ptA iMin ⟨x, hxA⟩ := htoV_inj h
          cases hh)
        (hagree .ptB0) hcdv_b
        (by simpa [pCol, hcolA_x, cA₀] using hagree (.ptA iMin ⟨x, hxA⟩)) hcdv_x
    · exact hpair (sA.nbrv_ne_opp sB hg4 hab ⟨col, h0, h1⟩ ⟨col, h0, h1⟩)
        (hagree (.ptAv ⟨col, h0, h1⟩)) (hcdv_av _) (hagree (.ptBv ⟨col, h0, h1⟩)) (hcdv_bv _)

/-- Theorem `t:girth7` stated directly with `7 ≤ G.girth`. -/
theorem realizes_constFinSeq_two_of_isRegularOfDegree_of_girth_ge_seven {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : 7 ≤ G.girth) :
    RealizesFinSeq G (constFinSeq 2 (d + 1)) :=
  realizes_constFinSeq_two_of_isRegularOfDegree_of_egirth_ge_seven hd hreg
    ((le_girth_iff_le_egirth_of_isRegularOfDegree_ge_two (by omega) hreg 7).mp hg)

end Girth7

/-! ### 2. Theorem `t:cubicGirth6` (`(2, 2, 2, 2)`) and Conjecture `c:girth6` -/

section CubicGirth6AndConjecture

private lemma realizes_constFinSeq_two_four_of_egirth_eq_six {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (hg : (6 : ℕ∞) ≤ G.egirth) (hnot7 : ¬ (7 : ℕ∞) ≤ G.egirth) :
    RealizesFinSeq G (constFinSeq 2 4) := by
  have hncard : ∀ v, (G.neighborSet v).ncard = 3 := fun v ↦ by
    rw [SimpleGraph.ncard_neighborSet, hreg v]
  classical
  cases nonempty_fintype V
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  obtain ⟨v₀, w, hw, hwg⟩ := SimpleGraph.exists_egirth_eq_length.mpr (by
    by_contra hacyc
    have hlt : G.egirth < 7 := lt_of_not_ge hnot7
    rw [SimpleGraph.egirth_eq_top.mpr hacyc] at hlt; exact absurd hlt (by decide))
  have hwlen : w.length = 6 := by
    have : 6 ≤ w.length ∧ w.length < 7 :=
      ⟨Nat.cast_le.mp (hg.trans_eq hwg), Nat.cast_lt.mp (hwg ▸ lt_of_not_ge hnot7)⟩
    omega
  rcases w with _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _ | ⟨h34, _ | ⟨h45, _ | ⟨h50, wtail⟩⟩⟩⟩⟩⟩ <;>
    simp only [Walk.length_nil, Walk.length_cons] at hwlen
  any_goals omega
  cases wtail with
  | cons _ _ => simp only [Walk.length_cons] at hwlen; omega
  | nil =>
  rename_i x₁ x₂ x₃ x₄ x₅
  let a : Fin 6 → V | 0 => v₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | 5 => x₅
  have ha_inj : Function.Injective a := fun i j heq ↦ by
    have hnd : [x₁, x₂, x₃, x₄, x₅, v₀].Nodup := by
      simpa [Walk.support_cons, Walk.support_nil] using hw.support_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    fin_cases i <;> fin_cases j <;> dsimp only [a] at heq <;>
      first | rfl | exact absurd heq (by tauto)
  have ha_adj : ∀ i : Fin 6, G.Adj (a i) (a (i + 1)) := fun i ↦ by fin_cases i <;> assumption
  let nbr (v : V) : Finset V := (Set.toFinite (G.neighborSet v)).toFinset
  have hmem_nbr (v u : V) : u ∈ nbr v ↔ G.Adj v u := Set.Finite.mem_toFinset _
  have hcard_nbr (v : V) : (nbr v).card = 3 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hncard v
  let B (i : Fin 6) : Finset V := ((nbr (a i)).erase (a (i - 1))).erase (a (i + 1))
  have hBcard (i : Fin 6) : (B i).card = 1 := by
    have hprev : a (i - 1) ∈ nbr (a i) :=
      (hmem_nbr _ _).mpr (by simpa [sub_add_cancel] using (ha_adj (i - 1)).symm)
    have hnext : a (i + 1) ∈ (nbr (a i)).erase (a (i - 1)) :=
      Finset.mem_erase.mpr ⟨ha_inj.ne (by fin_cases i <;> decide), (hmem_nbr _ _).mpr (ha_adj i)⟩
    rw [Finset.card_erase_of_mem hnext, Finset.card_erase_of_mem hprev, hcard_nbr]
  choose b hb_eq using fun i ↦ Finset.card_eq_one.mp (hBcard i)
  have hb_mem (i : Fin 6) : b i ∈ B i := hb_eq i ▸ Finset.mem_singleton_self _
  have hb_adj (i : Fin 6) : G.Adj (a i) (b i) :=
    (hmem_nbr _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hb_mem i)))
  have hb_ne_prev (i : Fin 6) : b i ≠ a (i - 1) :=
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hb_mem i))).1
  have hb_ne_next (i : Fin 6) : b i ≠ a (i + 1) := (Finset.mem_erase.mp (hb_mem i)).1
  have hb_surj (i : Fin 6) {u : V} (hu : G.Adj (a i) u) :
      u = a (i - 1) ∨ u = a (i + 1) ∨ u = b i := by
    by_cases hp : u = a (i - 1); · exact Or.inl hp
    by_cases hn : u = a (i + 1); · exact Or.inr (Or.inl hn)
    have hB : u ∈ B i :=
      Finset.mem_erase.mpr ⟨hn, Finset.mem_erase.mpr ⟨hp, (hmem_nbr _ _).mpr hu⟩⟩
    exact Or.inr (Or.inr (by simpa [hb_eq i] using hB))
  have ha_step (i c : Fin 6) : G.Adj (a (i + c)) (a (i + (c + 1))) := by
    rw [← add_assoc]; exact ha_adj (i + c)
  have ha_ne_shift (i c₁ c₂ : Fin 6) (hc : c₁ ≠ c₂) : a (i + c₁) ≠ a (i + c₂) :=
    fun h ↦ hc (add_left_cancel (ha_inj h))
  have ha_no_chord : ∀ i j : Fin 6, G.Adj (a i) (a j) → j = i - 1 ∨ j = i + 1 := by
    intro i j hadj
    obtain ⟨k, hk⟩ : ∃ k : Fin 6, j = i + k := ⟨j - i, (add_sub_cancel i j).symm⟩
    subst hk; fin_cases k
    · simp at hadj
    · exact Or.inr rfl
    · exact (no_triangle_of_egirth_ge_four hg4 (ha_adj i) (by simpa using ha_step i 1)
        hadj.symm).elim
    · exact (no_c4_of_egirth_ge_five hg5 (ha_adj i) (by simpa using ha_step i 1)
        (by simpa using ha_step i 2) hadj.symm
        (by simpa using ha_ne_shift i 0 2 (by decide)) (ha_ne_shift i 1 3 (by decide))).elim
    · exact (no_triangle_of_egirth_ge_four hg4 (by simpa using ha_step i 4)
        (by simpa [add_assoc] using ha_step i 5) hadj).elim
    · exact Or.inl (by fin_cases i <;> decide)
  have hb_ne_a : ∀ i j : Fin 6, b i ≠ a j := fun i j heq ↦ by
    rcases ha_no_chord i j (heq ▸ hb_adj i) with rfl | rfl
    exacts [hb_ne_prev i heq, hb_ne_next i heq]
  have hb_inj : Function.Injective b := fun i j heq ↦ by
    obtain ⟨k, hk⟩ : ∃ k : Fin 6, j = i + k := ⟨j - i, (add_sub_cancel i j).symm⟩
    subst hk; have hbi : G.Adj (a (i + k)) (b i) := heq ▸ hb_adj (i + k)
    fin_cases k
    · exact (add_zero i).symm
    · exact (no_triangle_of_egirth_ge_four hg4 (ha_adj i) hbi (hb_adj i).symm).elim
    · exact (no_c4_of_egirth_ge_five hg5 (ha_adj i) (by simpa using ha_step i 1) hbi
        (hb_adj i).symm (by simpa using ha_ne_shift i 0 2 (by decide))
        (hb_ne_a i (i + 1)).symm).elim
    · exact (no_c5_of_egirth_ge_six hg (ha_adj i) (by simpa using ha_step i 1)
        (by simpa using ha_step i 2) hbi (hb_adj i).symm <| nodup5
        ⟨by simpa using ha_ne_shift i 0 1 (by decide), by simpa using ha_ne_shift i 0 2 (by decide),
          by simpa using ha_ne_shift i 0 3 (by decide), (hb_ne_a i i).symm⟩
        ⟨ha_ne_shift i 1 2 (by decide), ha_ne_shift i 1 3 (by decide), (hb_ne_a i (i + 1)).symm⟩
        ⟨ha_ne_shift i 2 3 (by decide), (hb_ne_a i (i + 2)).symm⟩ (hb_ne_a i (i + 3)).symm).elim
    · exact (no_c4_of_egirth_ge_five hg5 (by simpa using ha_step i 4)
        (by simpa [add_assoc] using ha_step i 5) (hb_adj i) hbi.symm
        (by simpa using ha_ne_shift i 4 0 (by decide)) (hb_ne_a i (i + 5)).symm).elim
    · exact (no_triangle_of_egirth_ge_four hg4
        (by simpa [add_assoc] using ha_step i 5) (hb_adj i) hbi.symm).elim
  have hb_adj_a : ∀ i j : Fin 6, G.Adj (a i) (b j) → i = j := fun i j hadj ↦ by
    rcases hb_surj i hadj with h | h | h
    exacts [absurd h (hb_ne_a j (i - 1)), absurd h (hb_ne_a j (i + 1)), (hb_inj h).symm]
  have hb_adj_opp : ∀ i j : Fin 6, G.Adj (b i) (b j) → j = i + 3 := fun i j hadj ↦ by
    obtain ⟨k, hk⟩ : ∃ k : Fin 6, j = i + k := ⟨j - i, (add_sub_cancel i j).symm⟩
    subst hk; fin_cases k
    · simp at hadj
    · exact (no_c4_of_egirth_ge_five hg5 (ha_adj i) (hb_adj (i + 1)) hadj.symm (hb_adj i).symm
        (hb_ne_a (i + 1) i).symm (hb_ne_a i (i + 1)).symm).elim
    · exact (no_c5_of_egirth_ge_six hg (ha_adj i) (by simpa using ha_step i 1)
        (hb_adj (i + 2)) hadj.symm (hb_adj i).symm <| nodup5
        ⟨by simpa using ha_ne_shift i 0 1 (by decide), by simpa using ha_ne_shift i 0 2 (by decide),
          (hb_ne_a (i + 2) i).symm, (hb_ne_a i i).symm⟩
        ⟨ha_ne_shift i 1 2 (by decide), (hb_ne_a (i + 2) (i + 1)).symm, (hb_ne_a i (i + 1)).symm⟩
        ⟨(hb_ne_a (i + 2) (i + 2)).symm, (hb_ne_a i (i + 2)).symm⟩
        (hb_inj.ne fun h ↦ by simp at h)).elim
    · rfl
    · exact (no_c5_of_egirth_ge_six hg (by simpa using ha_step i 4)
        (by simpa [add_assoc] using ha_step i 5) (hb_adj i) hadj
        (hb_adj (i + 4)).symm <|
        nodup5 ⟨ha_ne_shift i 4 5 (by decide), by simpa using ha_ne_shift i 4 0 (by decide),
            (hb_ne_a i (i + 4)).symm, (hb_ne_a (i + 4) (i + 4)).symm⟩
          ⟨by simpa using ha_ne_shift i 5 0 (by decide),
            (hb_ne_a i (i + 5)).symm, (hb_ne_a (i + 4) (i + 5)).symm⟩
          ⟨(hb_ne_a i i).symm, (hb_ne_a (i + 4) i).symm⟩ (hb_inj.ne fun h ↦ by simp at h)).elim
    · exact (no_c4_of_egirth_ge_five hg5 (by simpa [add_assoc] using ha_step i 5) (hb_adj i)
        (by simpa using hadj) (hb_adj (i + 5)).symm (hb_ne_a i (i + 5)).symm
        (hb_ne_a (i + 5) i).symm).elim
  have h_ext_not_adj_a : ∀ {u : V}, u ∉ Set.range a → u ∉ Set.range b →
      ∀ i : Fin 6, ¬ G.Adj (a i) u := fun hu_a hu_b i hadj ↦ by
    rcases hb_surj i hadj with h | h | h
    exacts [hu_a ⟨i - 1, h.symm⟩, hu_a ⟨i + 1, h.symm⟩, hu_b ⟨i, h.symm⟩]
  have hfin : ∀ (c : G.Coloring (Fin 4)) (u v : Fin 4 → V),
      (∀ k : Fin 4, u k ≠ v k ∧ c (u k) = k ∧ IsCDV G c (u k) ∧ c (v k) = k ∧ IsCDV G c (v k)) →
      RealizesFinSeq G (constFinSeq 2 4) := fun c u v huv ↦
    realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun k ↦ by
      obtain ⟨hne, hcu, hdu, hcv, hdv⟩ := huv k
      rw [constFinSeq_apply, cdvCount_def]
      refine (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard ?_)
      rintro w (rfl | rfl) <;> [exact ⟨hcu, hdu⟩; exact ⟨hcv, hdv⟩]⟩
  have hcolor_cycle : ∀ (colA colB : Fin 6 → Fin 4) (s : Finset V) (colS : ↥s → Fin 4),
      (∀ u ∈ s, u ∉ Set.range a) → (∀ u ∈ s, u ∉ Set.range b) →
      (∀ i : Fin 6, colA i ≠ colA (i + 1)) → (∀ i : Fin 6, colA i ≠ colB i) →
      (∀ i : Fin 6, G.Adj (b i) (b (i + 3)) → colB i ≠ colB (i + 3)) →
      (∀ (i : Fin 6) (u : ↥s), G.Adj (b i) u.1 → colB i ≠ colS u) →
      (∀ u v : ↥s, G.Adj u.1 v.1 → colS u ≠ colS v) →
      (∀ i : Fin 6, ∀ col : Fin 4,
        col = colA i ∨ col = colA (i - 1) ∨ col = colA (i + 1) ∨ col = colB i) →
      ∃ c : G.Coloring (Fin 4),
        (∀ i : Fin 6, c (a i) = colA i ∧ IsCDV G c (a i)) ∧
        (∀ i : Fin 6, c (b i) = colB i) ∧ (∀ u : ↥s, c u.1 = colS u) := by
    intro colA colB s colS hs_a hs_b hAadj hAB hBopp hBS hS hcov
    let toV : (Fin 6 ⊕ Fin 6) ⊕ ↥s → V
      | .inl (.inl i) => a i | .inl (.inr i) => b i | .inr u => u.1
    have htoV_inj : Function.Injective toV := fun p q heq ↦ by
      rcases p with (i | i) | u <;> rcases q with (j | j) | v <;> simp only [toV] at heq
      · exact congrArg (Sum.inl ∘ Sum.inl) (ha_inj heq)
      · exact absurd heq.symm (hb_ne_a j i)
      · exact absurd heq.symm (fun h ↦ hs_a v.1 v.2 ⟨i, h.symm⟩)
      · exact absurd heq (hb_ne_a i j)
      · exact congrArg (Sum.inl ∘ Sum.inr) (hb_inj heq)
      · exact absurd heq.symm (fun h ↦ hs_b v.1 v.2 ⟨i, h.symm⟩)
      · exact absurd heq (fun h ↦ hs_a u.1 u.2 ⟨j, h.symm⟩)
      · exact absurd heq (fun h ↦ hs_b u.1 u.2 ⟨j, h.symm⟩)
      · exact congrArg Sum.inr (Subtype.ext heq)
    let pCol : (Fin 6 ⊕ Fin 6) ⊕ ↥s → Fin 4
      | .inl (.inl i) => colA i | .inl (.inr i) => colB i | .inr u => colS u
    have hprop : ∀ p q, G.Adj (toV p) (toV q) → pCol p ≠ pCol q := fun p q hadj ↦ by
      rcases p with (i | i) | u <;> rcases q with (j | j) | v <;> simp only [toV, pCol] at hadj ⊢
      · rcases ha_no_chord i j hadj with rfl | rfl
        · simpa [sub_add_cancel] using (hAadj (i - 1)).symm
        · exact hAadj i
      · obtain rfl := hb_adj_a i j hadj; exact hAB i
      · exact (h_ext_not_adj_a (hs_a v.1 v.2) (hs_b v.1 v.2) i hadj).elim
      · obtain rfl := hb_adj_a j i hadj.symm; exact (hAB j).symm
      · obtain rfl := hb_adj_opp i j hadj; exact hBopp i hadj
      · exact hBS i v hadj
      · exact (h_ext_not_adj_a (hs_a u.1 u.2) (hs_b u.1 u.2) j hadj.symm).elim
      · exact (hBS j u hadj.symm).symm
      · exact hS u v hadj
    obtain ⟨c, hagree, hcdv⟩ := exists_coloring_extend_of_inj_part toV htoV_inj pCol hprop
      (fun v _ ↦ by rw [hncard])
    refine ⟨c, fun i ↦ ⟨hagree (.inl (.inl i)), hcdv (.inl (.inl i)) fun col ↦ ?_⟩,
      fun i ↦ hagree (.inl (.inr i)), fun u ↦ hagree (.inr u)⟩
    rcases hcov i col with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨.inl (.inl (i - 1)), by simpa [sub_add_cancel] using (ha_adj (i - 1)).symm, rfl⟩
    · exact Or.inr ⟨.inl (.inl (i + 1)), ha_adj i, rfl⟩
    · exact Or.inr ⟨.inl (.inr i), hb_adj i, rfl⟩
  by_cases h03 : G.Adj (b 0) (b 3)
  · have hleaf (i : Fin 6) (hadj3 : G.Adj (b i) (b (i + 3))) :
        ∃ cᵢ, G.Adj (b i) cᵢ ∧ cᵢ ≠ b (i + 3) ∧ cᵢ ∉ Set.range a ∧ cᵢ ∉ Set.range b := by
      let Ci := ((nbr (b i)).erase (a i)).erase (b (i + 3))
      have hCicard : Ci.card = 1 := by
        have hai : a i ∈ nbr (b i) := (hmem_nbr _ _).mpr (hb_adj i).symm
        have hb3 : b (i + 3) ∈ (nbr (b i)).erase (a i) :=
          Finset.mem_erase.mpr ⟨hb_ne_a (i + 3) i, (hmem_nbr _ _).mpr hadj3⟩
        rw [Finset.card_erase_of_mem hb3, Finset.card_erase_of_mem hai, hcard_nbr]
      obtain ⟨cᵢ, hceq⟩ := Finset.card_eq_one.mp hCicard
      rcases Finset.mem_erase.mp (hceq ▸ Finset.mem_singleton_self cᵢ) with ⟨hb3, haer⟩
      rcases Finset.mem_erase.mp haer with ⟨hai, hnbr⟩
      have hadj : G.Adj (b i) cᵢ := (hmem_nbr _ _).mp hnbr
      exact ⟨cᵢ, hadj, hb3,
        fun ⟨j, hj⟩ ↦ hai (hj.symm.trans (congrArg a (hb_adj_a j i (hj ▸ hadj.symm)))),
        fun ⟨j, hj⟩ ↦ hb3 (hj.symm.trans (congrArg b (hb_adj_opp i j (hj ▸ hadj))))⟩
    obtain ⟨c₀, hc₀_adj, hc₀_b3, hc₀_not_a, hc₀_not_b⟩ := hleaf 0 h03
    obtain ⟨c₃, hc₃_adj, hc₃_b0, hc₃_not_a, hc₃_not_b⟩ := hleaf 3 h03.symm
    have hc₀_not_adj_c₃ : ¬ G.Adj c₀ c₃ := fun hadj ↦
      no_c4_of_egirth_ge_five hg5 h03 hc₃_adj hadj.symm hc₀_adj.symm hc₃_b0.symm hc₀_b3.symm
    obtain ⟨c, hca, hcb, hcs⟩ := hcolor_cycle
      (fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 3)
      (fun | 0 => 2 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 2)
      {c₀, c₃} (fun _ ↦ 1)
      (fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | h
        exacts [hc₀_not_a, (Finset.mem_singleton.mp h) ▸ hc₃_not_a])
      (fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | h
        exacts [hc₀_not_b, (Finset.mem_singleton.mp h) ▸ hc₃_not_b])
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
      (by intro i _; fin_cases i <;> decide) (by intro i u _; fin_cases i <;> decide)
      (fun u v hadj _ ↦ by
        rcases Finset.mem_insert.mp u.2 with hu | hu <;>
          rcases Finset.mem_insert.mp v.2 with hv | hv
        · exact G.irrefl (by rw [hu, hv] at hadj; exact hadj)
        · exact hc₀_not_adj_c₃ (by rw [hu, Finset.mem_singleton.mp hv] at hadj; exact hadj)
        · exact hc₀_not_adj_c₃ (by rw [Finset.mem_singleton.mp hu, hv] at hadj; exact hadj.symm)
        · exact G.irrefl (by
            rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj; exact hadj))
      (by intro i col; fin_cases i <;> fin_cases col <;> decide)
    have hcdv_b0 : IsCDV G c (b 0) := isCDV_iff.mpr fun col _ ↦ by
      fin_cases col
      exacts [Or.inr ⟨a 0, (hb_adj 0).symm, (hca 0).1⟩,
        Or.inr ⟨c₀, hc₀_adj, hcs ⟨c₀, Finset.mem_insert_self _ _⟩⟩,
        Or.inl (hcb 0).symm, Or.inr ⟨b 3, h03, hcb 3⟩]
    have hcdv_b3 : IsCDV G c (b 3) := isCDV_iff.mpr fun col _ ↦ by
      fin_cases col
      exacts [Or.inr ⟨a 3, (hb_adj 3).symm, (hca 3).1⟩,
        Or.inr ⟨c₃, hc₃_adj, hcs ⟨c₃, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩,
        Or.inr ⟨b 0, h03.symm, hcb 0⟩, Or.inl (hcb 3).symm]
    refine hfin c (fun | 0 => a 0 | 1 => a 1 | 2 => a 2 | 3 => a 5)
      (fun | 0 => a 3 | 1 => a 4 | 2 => b 0 | 3 => b 3) fun k ↦ ?_
    fin_cases k <;> dsimp only
    exacts [⟨ha_inj.ne (by decide : (0 : Fin 6) ≠ 3), (hca 0).1, (hca 0).2, (hca 3).1, (hca 3).2⟩,
      ⟨ha_inj.ne (by decide : (1 : Fin 6) ≠ 4), (hca 1).1, (hca 1).2, (hca 4).1, (hca 4).2⟩,
      ⟨(hb_ne_a 0 2).symm, (hca 2).1, (hca 2).2, hcb 0, hcdv_b0⟩,
      ⟨(hb_ne_a 3 5).symm, (hca 5).1, (hca 5).2, hcb 3, hcdv_b3⟩]
  · let S (i : Fin 6) : Finset V := (nbr (b i)).erase (a i)
    have hS_adj : ∀ {i u}, u ∈ S i → G.Adj (b i) u :=
      fun hw ↦ (hmem_nbr _ _).mp (Finset.mem_of_mem_erase hw)
    have hS_card (i : Fin 6) : (S i).card = 2 := by
      rw [Finset.card_erase_of_mem ((hmem_nbr _ _).mpr (hb_adj i).symm), hcard_nbr]
    have hS_not_a : ∀ u ∈ S 0 ∪ S 3, u ∉ Set.range a := by
      rintro u hu ⟨i, rfl⟩; rcases Finset.mem_union.mp hu with h₁ | h₄
      · exact (Finset.mem_erase.mp h₁).1 (congrArg a (hb_adj_a i 0 (hS_adj h₁).symm))
      · exact (Finset.mem_erase.mp h₄).1 (congrArg a (hb_adj_a i 3 (hS_adj h₄).symm))
    have hS_not_b : ∀ u ∈ S 0 ∪ S 3, u ∉ Set.range b := by
      rintro u hu ⟨i, rfl⟩; rcases Finset.mem_union.mp hu with h₁ | h₄
      · have hi : i = 3 := by simpa using hb_adj_opp 0 i (hS_adj h₁)
        subst hi; exact h03 (hS_adj h₁)
      · have hi : i = 0 := by simpa using hb_adj_opp 3 i (hS_adj h₄)
        subst hi; exact h03 (hS_adj h₄).symm
    have hne_b : ∀ {u : V}, u ∈ S 0 ∪ S 3 → ∀ i : Fin 6, u ≠ b i :=
      fun hu i h ↦ hS_not_b _ hu ⟨i, h.symm⟩
    have hS_ne : S 0 ≠ S 3 := fun heq ↦ by
      obtain ⟨u, v, huv, hSeq⟩ := Finset.card_eq_two.mp (hS_card 0)
      have hu : u ∈ S 0 := hSeq ▸ Finset.mem_insert_self _ _
      have hv : v ∈ S 0 := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact no_c4_of_egirth_ge_five hg5 (hS_adj hu) (hS_adj (heq ▸ hu)).symm
        (hS_adj (heq ▸ hv)) (hS_adj hv).symm (hb_inj.ne (by decide : (0 : Fin 6) ≠ 3)) huv
    have hcase2 : ∀ (s : Finset V) (hs : s ⊆ S 0 ∪ S 3) (colS : ↥s → Fin 2),
        (∀ u v : ↥s, G.Adj u.1 v.1 → colS u ≠ colS v) →
        (∃ u₀ : ↥s, u₀.1 ∈ S 0 ∧ colS u₀ = 0) → (∃ u₁ : ↥s, u₁.1 ∈ S 0 ∧ colS u₁ = 1) →
        (∃ v₀ : ↥s, v₀.1 ∈ S 3 ∧ colS v₀ = 0) → (∃ v₁ : ↥s, v₁.1 ∈ S 3 ∧ colS v₁ = 1) →
        RealizesFinSeq G (constFinSeq 2 4) := by
      intro s hs colS hcolS ⟨u₀, hu₀S, hu₀c⟩ ⟨u₁, hu₁S, hu₁c⟩ ⟨v₀, hv₀S, hv₀c⟩ ⟨v₁, hv₁S, hv₁c⟩
      obtain ⟨c, hca, hcb, hcs⟩ := hcolor_cycle
        (fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 1 | 5 => 0)
        (fun | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 3)
        s (fun u ↦ ⟨(colS u).1, by omega⟩) (fun u hu ↦ hS_not_a u (hs hu))
        (fun u hu ↦ hS_not_b u (hs hu))
        (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
        (fun i _ ↦ by fin_cases i <;> decide)
        (fun i u _ ↦ by
          have hlt := (colS u).isLt
          fin_cases i <;> simp only [ne_eq, Fin.ext_iff] <;> dsimp <;> omega)
        (fun u v hadj h ↦ hcolS u v hadj (Fin.ext (by simpa using congrArg Fin.val h)))
        (by intro i col; fin_cases i <;> fin_cases col <;> decide)
      have hcdv_b0 : IsCDV G c (b 0) := isCDV_iff.mpr fun col _ ↦ by
        fin_cases col
        exacts [Or.inr ⟨u₀.1, hS_adj hu₀S, Fin.ext (by simp [hcs u₀, hu₀c])⟩,
          Or.inr ⟨u₁.1, hS_adj hu₁S, Fin.ext (by simp [hcs u₁, hu₁c])⟩,
          Or.inr ⟨a 0, (hb_adj 0).symm, (hca 0).1⟩, Or.inl (hcb 0).symm]
      have hcdv_b3 : IsCDV G c (b 3) := isCDV_iff.mpr fun col _ ↦ by
        fin_cases col
        exacts [Or.inr ⟨v₀.1, hS_adj hv₀S, Fin.ext (by simp [hcs v₀, hv₀c])⟩,
          Or.inr ⟨v₁.1, hS_adj hv₁S, Fin.ext (by simp [hcs v₁, hv₁c])⟩,
          Or.inl (hcb 3).symm, Or.inr ⟨a 3, (hb_adj 3).symm, (hca 3).1⟩]
      refine hfin c (fun | 0 => a 2 | 1 => a 1 | 2 => a 0 | 3 => a 3)
        (fun | 0 => a 5 | 1 => a 4 | 2 => b 3 | 3 => b 0) fun k ↦ ?_
      fin_cases k <;> dsimp only
      exacts [⟨ha_inj.ne (by decide : (2 : Fin 6) ≠ 5), (hca 2).1, (hca 2).2, (hca 5).1, (hca 5).2⟩,
        ⟨ha_inj.ne (by decide : (1 : Fin 6) ≠ 4), (hca 1).1, (hca 1).2, (hca 4).1, (hca 4).2⟩,
        ⟨(hb_ne_a 3 0).symm, (hca 0).1, (hca 0).2, hcb 3, hcdv_b3⟩,
        ⟨(hb_ne_a 0 3).symm, (hca 3).1, (hca 3).2, hcb 0, hcdv_b0⟩]
    by_cases hinter : (S 0 ∩ S 3).Nonempty
    · obtain ⟨z, hz⟩ := hinter; obtain ⟨hz₁, hz₄⟩ := Finset.mem_inter.mp hz
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hz₁, hS_card])
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hz₄, hS_card])
      have hx_mem : x ∈ (S 0).erase z := hx_eq ▸ Finset.mem_singleton_self x
      have hy_mem : y ∈ (S 3).erase z := hy_eq ▸ Finset.mem_singleton_self y
      have hxz : x ≠ z := (Finset.mem_erase.mp hx_mem).1
      have hyz : y ≠ z := (Finset.mem_erase.mp hy_mem).1
      have hx₁ : x ∈ S 0 := Finset.mem_of_mem_erase hx_mem
      have hy₄ : y ∈ S 3 := Finset.mem_of_mem_erase hy_mem
      have hxy : x ≠ y := fun h ↦ hS_ne
        (by rw [← Finset.insert_erase hz₁, ← Finset.insert_erase hz₄, hx_eq, hy_eq, h])
      have hno_xy : ¬ G.Adj x y := fun hadj ↦ no_c5_of_egirth_ge_six hg
        (hS_adj hx₁).symm (hS_adj hz₁) (hS_adj hz₄).symm (hS_adj hy₄) hadj.symm <| nodup5
        ⟨hne_b (Finset.mem_union_left _ hx₁) 0, hxz, hne_b (Finset.mem_union_left _ hx₁) 3, hxy⟩
        ⟨(hne_b (Finset.mem_union_left _ hz₁) 0).symm, hb_inj.ne (by decide : (0 : Fin 6) ≠ 3),
          (hne_b (Finset.mem_union_right _ hy₄) 0).symm⟩
        ⟨hne_b (Finset.mem_union_left _ hz₁) 3, hyz.symm⟩
        (hne_b (Finset.mem_union_right _ hy₄) 3).symm
      let s : Finset V := {x, y, z}
      have hs : s ⊆ S 0 ∪ S 3 := fun u hu ↦ by
        rcases show u = x ∨ u = y ∨ u = z by simpa [s] using hu with rfl | rfl | rfl
        exacts [Finset.mem_union_left _ hx₁, Finset.mem_union_right _ hy₄,
          Finset.mem_union_left _ hz₁]
      let colS : ↥s → Fin 2 := fun u ↦ if u.1 = z then 1 else 0
      refine hcase2 s hs colS (fun u v hadj heq ↦ ?_)
        ⟨⟨x, by simp [s]⟩, hx₁, by simp [colS, hxz]⟩ ⟨⟨z, by simp [s]⟩, hz₁, by simp [colS]⟩
        ⟨⟨y, by simp [s]⟩, hy₄, by simp [colS, hyz]⟩ ⟨⟨z, by simp [s]⟩, hz₄, by simp [colS]⟩
      by_cases huz : u.1 = z
      · have hvz : v.1 = z := by by_contra h; simp [colS, huz, h] at heq
        exact G.irrefl (huz ▸ hvz ▸ hadj)
      · have hvz : v.1 ≠ z := fun h ↦ by simp [colS, huz, h] at heq
        have hu_mem := u.2
        have hv_mem := v.2
        simp only [s, Finset.mem_insert, Finset.mem_singleton, huz, hvz, or_false] at hu_mem hv_mem
        rcases hu_mem with hu | hu <;> rcases hv_mem with hv | hv
        · rw [hu, hv] at hadj; exact G.irrefl hadj
        · rw [hu, hv] at hadj; exact hno_xy hadj
        · rw [hu, hv] at hadj; exact hno_xy hadj.symm
        · rw [hu, hv] at hadj; exact G.irrefl hadj
    · have hdisj : Disjoint (S 0) (S 3) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
      obtain ⟨x, y, hxy, hS₁eq⟩ := Finset.card_eq_two.mp (hS_card 0)
      obtain ⟨w₀, z₀, hw₀z₀, hS₄eq⟩ := Finset.card_eq_two.mp (hS_card 3)
      have hx₁ : x ∈ S 0 := hS₁eq ▸ Finset.mem_insert_self _ _
      have hy₁ : y ∈ S 0 := hS₁eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hw₀₄ : w₀ ∈ S 3 := hS₄eq ▸ Finset.mem_insert_self _ _
      have hz₀ : z₀ ∈ S 3 := hS₄eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      obtain ⟨w, z, hw₄, hz₄, hwz, hno_wx, hno_yz⟩ :
          ∃ w z, w ∈ S 3 ∧ z ∈ S 3 ∧ w ≠ z ∧ ¬ G.Adj w x ∧ ¬ G.Adj y z := by
        by_cases hgood : ¬ G.Adj w₀ x ∧ ¬ G.Adj y z₀
        · exact ⟨w₀, z₀, hw₀₄, hz₀, hw₀z₀, hgood.1, hgood.2⟩
        · refine ⟨z₀, w₀, hz₀, hw₀₄, hw₀z₀.symm, fun hzx ↦ ?_, fun hyw ↦ ?_⟩
          · rcases not_and_or.mp hgood with hwx | hyz
            · exact no_c4_of_egirth_ge_five hg5 (not_not.mp hwx).symm (hS_adj hw₀₄).symm
                (hS_adj hz₀) hzx (hne_b (Finset.mem_union_left _ hx₁) 3) hw₀z₀
            · exact no_c4_of_egirth_ge_five hg5 (hS_adj hx₁).symm (hS_adj hy₁) (not_not.mp hyz)
                hzx hxy (hne_b (Finset.mem_union_right _ hz₀) 0).symm
          · rcases not_and_or.mp hgood with hwx | hyz
            · exact no_c4_of_egirth_ge_five hg5 (hS_adj hx₁).symm (hS_adj hy₁) hyw
                (not_not.mp hwx) hxy (hne_b (Finset.mem_union_right _ hw₀₄) 0).symm
            · exact no_c4_of_egirth_ge_five hg5 (not_not.mp hyz) (hS_adj hz₀).symm (hS_adj hw₀₄)
                hyw.symm (hne_b (Finset.mem_union_left _ hy₁) 3) hw₀z₀.symm
      have hne_disj : ∀ u ∈ S 0, ∀ v ∈ S 3, u ≠ v :=
        fun u hu v hv h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv)
      have hwy : w ≠ y := (hne_disj y hy₁ w hw₄).symm
      have hzx : z ≠ x := (hne_disj x hx₁ z hz₄).symm
      let s : Finset V := {w, x, y, z}
      have hs : s ⊆ S 0 ∪ S 3 := fun u hu ↦ by
        rcases show u = w ∨ u = x ∨ u = y ∨ u = z by simpa [s] using hu with
          rfl | rfl | rfl | rfl
        exacts [Finset.mem_union_right _ hw₄, Finset.mem_union_left _ hx₁,
          Finset.mem_union_left _ hy₁, Finset.mem_union_right _ hz₄]
      let colS : ↥s → Fin 2 := fun u ↦ if u.1 = w ∨ u.1 = x then 0 else 1
      refine hcase2 s hs colS (fun u v hadj heq ↦ ?_)
        ⟨⟨x, by simp [s]⟩, hx₁, by simp [colS]⟩
        ⟨⟨y, by simp [s]⟩, hy₁, by simp [colS, hwy.symm, hxy.symm]⟩
        ⟨⟨w, by simp [s]⟩, hw₄, by simp [colS]⟩
        ⟨⟨z, by simp [s]⟩, hz₄, by simp [colS, hwz.symm, hzx]⟩
      by_cases hu : u.1 = w ∨ u.1 = x
      · have hv : v.1 = w ∨ v.1 = x := by by_contra h; simp [colS, hu, h] at heq
        rcases hu with hu' | hu' <;> rcases hv with hv' | hv' <;> rw [hu', hv'] at hadj
        exacts [G.irrefl hadj, hno_wx hadj, hno_wx hadj.symm, G.irrefl hadj]
      · have hv : ¬ (v.1 = w ∨ v.1 = x) := fun h ↦ by simp [colS, hu, h] at heq
        rcases not_or.mp hu with ⟨huw, hux⟩; rcases not_or.mp hv with ⟨hvw, hvx⟩
        have hu_mem := u.2
        have hv_mem := v.2
        simp only [s, Finset.mem_insert, Finset.mem_singleton, huw, hux, false_or] at hu_mem
        simp only [s, Finset.mem_insert, Finset.mem_singleton, hvw, hvx, false_or] at hv_mem
        rcases hu_mem with hu' | hu' <;> rcases hv_mem with hv' | hv' <;> rw [hu', hv'] at hadj
        exacts [G.irrefl hadj, hno_yz hadj, hno_yz hadj.symm, G.irrefl hadj]

/-- Theorem `t:cubicGirth6`: every finite nonempty `3`-regular graph with `(6 : ℕ∞) ≤ G.egirth`
realizes `(2, 2, 2, 2)`. -/
theorem realizes_constFinSeq_two_four_of_isRegularOfDegree_three_of_egirth_ge_six {V : Type*}
    [Finite V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (hg : (6 : ℕ∞) ≤ G.egirth) :
    RealizesFinSeq G (constFinSeq 2 4) := by
  by_cases hg7 : (7 : ℕ∞) ≤ G.egirth
  · exact realizes_constFinSeq_two_of_isRegularOfDegree_of_egirth_ge_seven (by decide) hreg hg7
  · exact realizes_constFinSeq_two_four_of_egirth_eq_six hreg hg hg7

/-- Theorem `t:cubicGirth6` stated directly with `6 ≤ G.girth`. -/
theorem realizes_constFinSeq_two_four_of_isRegularOfDegree_three_of_girth_ge_six {V : Type*}
    [Finite V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (hg : 6 ≤ G.girth) :
    RealizesFinSeq G (constFinSeq 2 4) :=
  realizes_constFinSeq_two_four_of_isRegularOfDegree_three_of_egirth_ge_six hreg
    ((le_girth_iff_le_egirth_of_isRegularOfDegree_ge_two (by decide) hreg 6).mp hg)

/-- Conjecture `c:girth6`: every finite nonempty connected `d`-regular graph (`d ≥ 3`) with
girth at least `6` realizes `(2^{d+1})`. -/
def regularGirth6Conjecture.{u} : Prop :=
  ∀ (V : Type u) [Finite V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ),
    3 ≤ d → G.Connected → G.IsRegularOfDegree d → (6 : ℕ∞) ≤ G.egirth →
      RealizesFinSeq G (constFinSeq 2 (d + 1))

lemma regularGirth6Conjecture_def.{u} :
    regularGirth6Conjecture.{u} =
      (∀ (V : Type u) [Finite V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ),
        3 ≤ d → G.Connected → G.IsRegularOfDegree d → (6 : ℕ∞) ≤ G.egirth →
          RealizesFinSeq G (constFinSeq 2 (d + 1))) := by
  rfl

lemma regularGirth6Conjecture_girth_iff.{u} :
    regularGirth6Conjecture.{u} ↔
      (∀ (V : Type u) [Finite V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ),
        3 ≤ d → G.Connected → G.IsRegularOfDegree d → 6 ≤ G.girth →
          RealizesFinSeq G (constFinSeq 2 (d + 1))) := by
  rw [regularGirth6Conjecture_def.{u}]
  constructor
  · intro h V _ _ G _ d hd hconn hreg hg
    exact h V G d hd hconn hreg
      ((le_girth_iff_le_egirth_of_isRegularOfDegree_ge_two (by omega) hreg 6).mp hg)
  · intro h V _ _ G _ d hd hconn hreg hg
    exact h V G d hd hconn hreg
      ((le_girth_iff_le_egirth_of_isRegularOfDegree_ge_two (by omega) hreg 6).mpr hg)

end CubicGirth6AndConjecture

/-! ### 3. Theorem `t:girth8` (`(d^d, 1)`) -/

section Girth8

private inductive VPart8 (d : ℕ) (V : Type*) (C : (i j : Fin d) → j ≠ i → Finset V) where
  | ptX | ptXv (i : Fin d) | ptBv (i j : Fin d) (hij : j ≠ i)
  | ptC (i j : Fin d) (hij : j ≠ i) (w : ↥(C i j hij))

private def VPart8.rank {d : ℕ} {V : Type*} {C : (i j : Fin d) → j ≠ i → Finset V} :
    VPart8 d V C → ℕ
  | .ptX => 0 | .ptXv _ => 1 | .ptBv _ _ _ => 2 | .ptC _ _ _ _ => 3

/-- Theorem `t:girth8`: every finite nonempty `d`-regular graph (`d ≥ 2`) with `(8 : ℕ∞) ≤ G.egirth`
realizes `(d^d, 1)`. -/
theorem realizes_regularGoalSeq_of_isRegularOfDegree_of_egirth_ge_eight {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : (8 : ℕ∞) ≤ G.egirth) :
    RealizesFinSeq G (regularGoalSeq d) := by
  have hncard : ∀ v, (G.neighborSet v).ncard = d := fun v ↦ by
    rw [SimpleGraph.ncard_neighborSet, hreg v]
  classical
  cases nonempty_fintype V
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg6 : (6 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg7 : (7 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  obtain ⟨x⟩ := ‹Nonempty V›
  let N := mkTwoStepNbhd G d hd hncard hg6 x
  let nbr (v : V) : Finset V := (Set.toFinite (G.neighborSet v)).toFinset
  have hmem_nbr (v w : V) : w ∈ nbr v ↔ G.Adj v w := Set.Finite.mem_toFinset _
  have hcard_nbr (v : V) : (nbr v).card = d := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hncard v
  let C (i j : Fin d) (hij : j ≠ i) : Finset V := (nbr (N.bv i j hij)).erase (N.xv i)
  have hC_card (i j : Fin d) (hij : j ≠ i) : (C i j hij).card = d - 1 := by
    rw [Finset.card_erase_of_mem ((hmem_nbr _ _).mpr (N.adj_xv_bv i j hij).symm), hcard_nbr]
  let KC (i j : Fin d) := {c : Fin (d + 1) // c ≠ i.castSucc ∧ c ≠ j.castSucc}
  have hKC_card (i j : Fin d) (hij : j ≠ i) : Fintype.card (KC i j) = d - 1 := by
    simpa [KC] using card_subtype_ne_two fun h ↦ hij (Fin.castSucc_injective d h).symm
  let colC (i j : Fin d) (hij : j ≠ i) : ↥(C i j hij) ≃ KC i j :=
    (Fintype.equivFinOfCardEq (by simp [hC_card i j hij])).trans
      (Fintype.equivFinOfCardEq (hKC_card i j hij)).symm
  have hC_adj {i j : Fin d} {hij : j ≠ i} {w : V} (hw : w ∈ C i j hij) :
      G.Adj (N.bv i j hij) w := (hmem_nbr _ _).mp (Finset.mem_of_mem_erase hw)
  have hC_ne_x {i j : Fin d} {hij : j ≠ i} {w : V} (hw : w ∈ C i j hij) : w ≠ x :=
    fun h ↦ N.not_adj_x_bv i j hij (h ▸ hC_adj hw).symm
  have hC_ne_xv {i j : Fin d} {hij : j ≠ i} {w : V} (hw : w ∈ C i j hij) (k : Fin d) :
      w ≠ N.xv k := by
    by_cases hk : k = i
    · subst hk; exact (Finset.mem_erase.mp hw).1
    · exact fun h ↦ N.not_adj_xv_bv hij hk (h ▸ hC_adj hw).symm
  have hC_ne_bv {i j i' j' : Fin d} {hij : j ≠ i} {h' : j' ≠ i'} {w : V}
      (hw : w ∈ C i j hij) : w ≠ N.bv i' j' h' :=
    fun h ↦ N.not_adj_bv hij h' (h ▸ hC_adj hw)
  have hC_not_adj_x {i j : Fin d} {hij : j ≠ i} {w : V} (hw : w ∈ C i j hij) :
      ¬ G.Adj x w := fun hadj ↦
    no_c4_of_egirth_ge_five hg5 (N.adj_x_xv i) (N.adj_xv_bv i j hij) (hC_adj hw) hadj.symm
      (N.bv_ne_x i j hij).symm (hC_ne_xv hw i).symm
  have hC_not_adj_xv {i j : Fin d} {hij : j ≠ i} {w : V} (hw : w ∈ C i j hij) (k : Fin d) :
      ¬ G.Adj (N.xv k) w := fun hadj ↦ by
    by_cases hk : k = i
    · subst hk
      exact no_triangle_of_egirth_ge_four hg4 (N.adj_xv_bv k j hij) (hC_adj hw) hadj.symm
    · exact no_c5_of_egirth_ge_six hg6 (N.adj_x_xv i) (N.adj_xv_bv i j hij) (hC_adj hw)
        hadj.symm (N.adj_x_xv k).symm <|
        nodup5 ⟨(N.xv_ne_x i).symm, (N.bv_ne_x i j hij).symm, (hC_ne_x hw).symm,
            (N.xv_ne_x k).symm⟩
          ⟨(N.bv_ne_xv i j hij i).symm, (hC_ne_xv hw i).symm, fun h ↦ hk (N.xv_inj h.symm)⟩
          ⟨(hC_adj hw).ne, N.bv_ne_xv i j hij k⟩ (hC_ne_xv hw k)
  have hC_not_adj_bv {i j i' j' : Fin d} {hij : j ≠ i} {h' : j' ≠ i'}
      (hne : i' ≠ i ∨ j' ≠ j) {w : V} (hw : w ∈ C i j hij) :
      ¬ G.Adj (N.bv i' j' h') w := fun hadj ↦ by
    by_cases hi : i' = i
    · subst hi
      exact no_c4_of_egirth_ge_five hg5 (N.adj_xv_bv i' j hij) (hC_adj hw) hadj.symm
        (N.adj_xv_bv i' j' h').symm (hC_ne_xv hw i').symm
        (fun h ↦ hne.resolve_left (fun h ↦ h rfl) (N.bv_inj h).2.symm)
    · exact no_c6_of_egirth_ge_seven hg7 (N.adj_x_xv i) (N.adj_xv_bv i j hij) (hC_adj hw)
        hadj.symm (N.adj_xv_bv i' j' h').symm (N.adj_x_xv i').symm <|
        nodup6 ⟨(N.xv_ne_x i).symm, (N.bv_ne_x i j hij).symm, (hC_ne_x hw).symm,
            (N.bv_ne_x i' j' h').symm, (N.xv_ne_x i').symm⟩
          ⟨(N.bv_ne_xv i j hij i).symm, (hC_ne_xv hw i).symm,
            (N.bv_ne_xv i' j' h' i).symm, fun h ↦ hi (N.xv_inj h.symm)⟩
          ⟨(hC_adj hw).ne, fun h ↦ hi (N.bv_inj h).1.symm, N.bv_ne_xv i j hij i'⟩
          ⟨hadj.symm.ne, hC_ne_xv hw i'⟩ (N.bv_ne_xv i' j' h' i')
  have hC_disj {i j i' j' : Fin d} {hij : j ≠ i} {h' : j' ≠ i'}
      (hne : i' ≠ i ∨ j' ≠ j) {w : V} (hw : w ∈ C i j hij) : w ∉ C i' j' h' :=
    fun hw' ↦ hC_not_adj_bv hne hw (hC_adj hw')
  have hC_not_adj_C {i₁ j₁ i₂ j₂ : Fin d} {h₁ : j₁ ≠ i₁} {h₂ : j₂ ≠ i₂} {w₁ w₂ : V}
      (hw₁ : w₁ ∈ C i₁ j₁ h₁) (hw₂ : w₂ ∈ C i₂ j₂ h₂) : ¬ G.Adj w₁ w₂ := fun hadj ↦ by
    by_cases hi : i₁ = i₂
    · subst hi; by_cases hj : j₁ = j₂
      · subst hj; exact no_triangle_of_egirth_ge_four hg4 (hC_adj hw₁) hadj (hC_adj hw₂).symm
      · exact no_c5_of_egirth_ge_six hg6 (N.adj_xv_bv i₁ j₁ h₁) (hC_adj hw₁) hadj
          (hC_adj hw₂).symm (N.adj_xv_bv i₁ j₂ h₂).symm <|
          nodup5 ⟨(N.bv_ne_xv i₁ j₁ h₁ i₁).symm, (hC_ne_xv hw₁ i₁).symm,
              (hC_ne_xv hw₂ i₁).symm, (N.bv_ne_xv i₁ j₂ h₂ i₁).symm⟩
            ⟨(hC_adj hw₁).ne, (hC_ne_bv hw₂).symm, fun h ↦ hj (N.bv_inj h).2⟩
            ⟨hadj.ne, hC_ne_bv hw₁⟩ (hC_ne_bv hw₂)
    · exact no_c7_of_egirth_ge_eight hg (N.adj_x_xv i₁) (N.adj_xv_bv i₁ j₁ h₁) (hC_adj hw₁)
        hadj (hC_adj hw₂).symm (N.adj_xv_bv i₂ j₂ h₂).symm (N.adj_x_xv i₂).symm <|
        nodup7 ⟨(N.xv_ne_x i₁).symm, (N.bv_ne_x i₁ j₁ h₁).symm, (hC_ne_x hw₁).symm,
            (hC_ne_x hw₂).symm, (N.bv_ne_x i₂ j₂ h₂).symm, (N.xv_ne_x i₂).symm⟩
          ⟨(N.bv_ne_xv i₁ j₁ h₁ i₁).symm, (hC_ne_xv hw₁ i₁).symm, (hC_ne_xv hw₂ i₁).symm,
            (N.bv_ne_xv i₂ j₂ h₂ i₁).symm, fun h ↦ hi (N.xv_inj h)⟩
          ⟨(hC_adj hw₁).ne, (hC_ne_bv hw₂).symm, fun h ↦ hi (N.bv_inj h).1, N.bv_ne_xv i₁ j₁ h₁ i₂⟩
          ⟨hadj.ne, hC_ne_bv hw₁, hC_ne_xv hw₁ i₂⟩
          ⟨hC_ne_bv hw₂, hC_ne_xv hw₂ i₂⟩ (N.bv_ne_xv i₂ j₂ h₂ i₂)
  let toV : VPart8 d V C → V
    | .ptX => x | .ptXv i => N.xv i | .ptBv i j hij => N.bv i j hij | .ptC _ _ _ w => w.1
  have htoV_inj : Function.Injective toV := by
    intro p q heq
    wlog hr : p.rank ≤ q.rank generalizing p q
    · exact (this heq.symm (Nat.le_of_not_ge hr)).symm
    cases p <;> cases q <;> try exact absurd hr (by simp only [VPart8.rank]; decide)
    all_goals simp only [toV] at heq
    · rfl
    · exact absurd heq.symm (N.xv_ne_x _)
    · exact absurd heq.symm (N.bv_ne_x _ _ _)
    · exact absurd heq.symm (hC_ne_x (Subtype.coe_prop _))
    · exact congrArg VPart8.ptXv (N.xv_inj heq)
    · exact absurd heq.symm (N.bv_ne_xv _ _ _ _)
    · exact absurd heq.symm (hC_ne_xv (Subtype.coe_prop _) _)
    · obtain ⟨rfl, rfl⟩ := N.bv_inj heq; rfl
    · exact absurd heq.symm (hC_ne_bv (Subtype.coe_prop _))
    · rename_i i₁ j₁ h₁ w₁ i₂ j₂ h₂ w₂
      by_cases hi : i₁ = i₂ ∧ j₁ = j₂
      · obtain ⟨rfl, rfl⟩ := hi; exact congrArg (VPart8.ptC i₁ j₁ h₁) (Subtype.ext heq)
      · exact absurd (heq ▸ w₂.2) (hC_disj (by tauto) w₁.2)
  let pCol : VPart8 d V C → Fin (d + 1)
    | .ptX => Fin.last d | .ptXv i => i.castSucc | .ptBv _ j _ => j.castSucc
    | .ptC i j hij w => (colC i j hij w).1
  have hprop : ∀ p q : VPart8 d V C, G.Adj (toV p) (toV q) → pCol p ≠ pCol q := by
    intro p q hadj
    wlog hr : p.rank ≤ q.rank generalizing p q
    · exact (this q p hadj.symm (Nat.le_of_not_ge hr)).symm
    cases p <;> cases q <;> try exact absurd hr (by simp only [VPart8.rank]; decide)
    all_goals simp only [toV] at hadj
    · exact (G.irrefl hadj).elim
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (N.not_adj_x_bv _ _ _ hadj).elim
    · exact (hC_not_adj_x (Subtype.coe_prop _) hadj).elim
    · exact (N.not_adj_xv _ _ hadj).elim
    · rename_i k i j hij
      by_cases hki : k = i
      · subst hki; exact fun h ↦ hij (Fin.castSucc_injective d h).symm
      · exact (N.not_adj_xv_bv hij hki hadj).elim
    · exact (hC_not_adj_xv (Subtype.coe_prop _) _ hadj).elim
    · exact (N.not_adj_bv _ _ hadj).elim
    · rename_i i' j' h' i j hij w
      by_cases hij_eq : i' = i ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := hij_eq; exact (colC i' j' h' w).2.2.symm
      · exact (hC_not_adj_bv (by tauto) w.2 hadj).elim
    · exact (hC_not_adj_C (Subtype.coe_prop _) (Subtype.coe_prop _) hadj).elim
  obtain ⟨c, hagree, hcdv⟩ := exists_coloring_extend_of_inj_part toV htoV_inj pCol hprop
    (fun v _ ↦ by rw [hncard])
  have hcdv_x : IsCDV G c x := hcdv .ptX fun col ↦
    Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨.ptXv i, N.adj_x_xv i, rfl⟩) col
  have hcdv_xv (k : Fin d) : IsCDV G c (N.xv k) := hcdv (.ptXv k) fun col ↦
    Fin.lastCases (Or.inr ⟨.ptX, (N.adj_x_xv k).symm, rfl⟩) (fun j ↦
      if hjk : j = k then Or.inl (by simp [pCol, hjk])
      else Or.inr ⟨.ptBv k j hjk, N.adj_xv_bv k j hjk, rfl⟩) col
  have hcdv_bv (i k : Fin d) (hik : k ≠ i) : IsCDV G c (N.bv i k hik) :=
    hcdv (.ptBv i k hik) fun col ↦ by
      by_cases hk : col = k.castSucc; · exact Or.inl hk
      by_cases hi : col = i.castSucc; · exact Or.inr ⟨.ptXv i, (N.adj_xv_bv i k hik).symm, hi.symm⟩
      obtain ⟨w, hw⟩ := (colC i k hik).surjective ⟨col, hi, hk⟩
      exact Or.inr ⟨.ptC i k hik w, hC_adj w.2, congrArg Subtype.val hw⟩
  refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun col ↦ ?_⟩
  refine Fin.lastCases ?_ (fun k ↦ ?_) col
  · rw [regularGoalSeq_apply, Fin.val_last]
    simp only [lt_self_iff_false, ↓reduceIte, cdvCount_def]
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hagree .ptX, hcdv_x⟩)
  · rw [regularGoalSeq_apply, Fin.val_castSucc]
    simp only [k.is_lt, ↓reduceIte, cdvCount_def]
    let img : Finset V := Finset.univ.image fun i : {i : Fin d // i ≠ k} ↦ N.bv i.1 k i.2.symm
    let S : Finset V := insert (N.xv k) img
    have hnot : N.xv k ∉ img := fun h ↦ by
      obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h
      exact N.bv_ne_xv i.1 k i.2.symm k heq
    have hinj : Function.Injective (fun i : {i : Fin d // i ≠ k} ↦ N.bv i.1 k i.2.symm) :=
      fun i₁ i₂ heq ↦ Subtype.ext (N.bv_inj heq).1
    have hScard : S.card = d := by
      have hcard_k : Fintype.card {i : Fin d // i ≠ k} = d - 1 := by
        simp [Fintype.card_subtype_compl, Fintype.card_fin]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, hcard_k]; omega
    have hsub : (S : Set V) ⊆ {v : V | c v = k.castSucc ∧ IsCDV G c v} := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | himg
      · exact ⟨hagree (.ptXv k), hcdv_xv k⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
        exact ⟨hagree (.ptBv i.1 k i.2.symm), hcdv_bv i.1 k i.2.symm⟩
    rw [← Set.ncard_coe_finset S] at hScard
    exact hScard.symm.trans_le (Set.ncard_le_ncard hsub)

/-- Theorem `t:girth8` stated directly with `8 ≤ G.girth`. -/
theorem realizes_regularGoalSeq_of_isRegularOfDegree_of_girth_ge_eight {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : 8 ≤ G.girth) :
    RealizesFinSeq G (regularGoalSeq d) :=
  realizes_regularGoalSeq_of_isRegularOfDegree_of_egirth_ge_eight hd hreg
    ((le_girth_iff_le_egirth_of_isRegularOfDegree_ge_two hd hreg 8).mp hg)

end Girth8

end Papers.arxiv_2609_08484
