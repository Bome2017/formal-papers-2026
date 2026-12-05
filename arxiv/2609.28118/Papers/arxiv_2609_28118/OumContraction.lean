module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "A tris of perfect
   matchings in bridgeless claw-free cubic graphs", arXiv:2609.28118,
   https://arxiv.org/abs/2609.28118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28118.OumIso

import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Diamond Contraction and Ring-Link Lemma for Oum's Classification

This module proves the two structural contraction lemmas underlying Oum's (2011) classification of
finite connected simple bridgeless claw-free cubic graphs, under standard Lean axioms:

1. Replacing any intra-diamond edge of a ring of `k ≥ 2` diamonds by a diamond destroys
   claw-freeness, so only link edges can be replaced while preserving claw-freeness.
2. Any diamond `{x, p, q, y}` in a finite connected simple bridgeless claw-free cubic graph `G`
   either spans a `K₄` component or contracts to a strictly smaller finite connected simple
   bridgeless claw-free cubic graph `G'` whose single-edge diamond replacement is isomorphic to `G`.

## Main declarations

* `Papers.arxiv_2609_28118.diamondReplace_ring_clawFree_edge_eq_link`: if replacing edge `e₀` of
  `ringOfDiamonds k hk` by a diamond yields a claw-free graph, then `e₀` is a link edge.
* `Papers.arxiv_2609_28118.diamond_contraction_reduction`: a finite connected simple bridgeless
  claw-free cubic graph containing a diamond is either isomorphic to `K₄` or obtained by a
  single-edge diamond replacement from a strictly smaller such graph.

## Source correspondence

Supports Oum's structural characterization of connected bridgeless claw-free cubic graphs in
Section 2 (`Manuscript.tex:352-416`) of `arXiv:2609.28118`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped Graph

universe u v

namespace Papers.arxiv_2609_28118

section RingLink

private theorem not_clawFree_of_diamondReplace_claw {k : ℕ} {hk : 2 ≤ k}
    {e₀ : Fin k × RingDiamondEdge} {a b : Fin k × DiamondVert}
    (h : (ringOfDiamonds k hk).IsLink e₀ a b)
    (hcf : IsClawFree (diamondReplace (ringOfDiamonds k hk) h))
    (c n₁ n₂ : Fin k × DiamondVert) (hca : c = a ∨ c = b)
    (e₁ e₂ : Fin k × RingDiamondEdge)
    (he₁_ne : e₁ ≠ e₀) (he₁ : (ringOfDiamonds k hk).IsLink e₁ c n₁)
    (he₂_ne : e₂ ≠ e₀) (he₂ : (ringOfDiamonds k hk).IsLink e₂ c n₂)
    (h12 : n₁ ≠ n₂) (hn12 : ¬ (ringOfDiamonds k hk).Adj n₁ n₂) : False := by
  let R := ringOfDiamonds k hk
  let D := diamondReplace R h
  have hcf' := (isClawFree_iff_forall_adj D).mp hcf
  have hadj1 : D.Adj (Sum.inl c) (Sum.inl n₁) :=
    (diamondReplace_adj_iff R h _ _).mpr ⟨e₁, he₁_ne, he₁⟩
  have hadj2 : D.Adj (Sum.inl c) (Sum.inl n₂) :=
    (diamondReplace_adj_iff R h _ _).mpr ⟨e₂, he₂_ne, he₂⟩
  have hn12D : ¬ D.Adj (Sum.inl n₁) (Sum.inl n₂) := by
    rw [diamondReplace_adj_iff]
    rintro ⟨e, _, he⟩
    exact hn12 ⟨e, he⟩
  rcases hca with rfl | rfl
  · have hadj3 : D.Adj (Sum.inl c) (Sum.inr .head) :=
      (diamondReplace_adj_iff R h _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    rcases hcf' (Sum.inl c) (Sum.inl n₁) (Sum.inl n₂) (Sum.inr .head) hadj1 hadj2 hadj3
        (Sum.inl_injective.ne h12) Sum.inl_ne_inr Sum.inl_ne_inr with h1 | h2 | h3
    · exact hn12D h1
    · rw [diamondReplace_adj_iff] at h2
      rcases h2 with ⟨h2, _⟩ | ⟨_, h2⟩
      · exact he₁.ne h2.symm
      · cases h2
    · rw [diamondReplace_adj_iff] at h3
      rcases h3 with ⟨h3, _⟩ | ⟨_, h3⟩
      · exact he₂.ne h3.symm
      · cases h3
  · have hadj3 : D.Adj (Sum.inl c) (Sum.inr .tail) :=
      (diamondReplace_adj_iff R h _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    rcases hcf' (Sum.inl c) (Sum.inl n₁) (Sum.inl n₂) (Sum.inr .tail) hadj1 hadj2 hadj3
        (Sum.inl_injective.ne h12) Sum.inl_ne_inr Sum.inl_ne_inr with h1 | h2 | h3
    · exact hn12D h1
    · rw [diamondReplace_adj_iff] at h2
      rcases h2 with ⟨_, h2⟩ | ⟨h2, _⟩
      · cases h2
      · exact he₁.ne h2.symm
    · rw [diamondReplace_adj_iff] at h3
      rcases h3 with ⟨_, h3⟩ | ⟨h3, _⟩
      · cases h3
      · exact he₂.ne h3.symm

private theorem mod_succ_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (i.1 + 1) % k ≠ i.1 := by
  by_cases hlt : i.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have heq : i.1 + 1 = k := by omega
    rw [heq, Nat.mod_self]; omega

private theorem ringPrev_succ_mod {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    ((i.1 + k - 1) % k + 1) % k = i.1 := by
  rw [Nat.mod_add_mod]
  have h1 : i.1 + k - 1 + 1 = i.1 + k := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private theorem ringPrev_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ i := by
  intro heq
  have hval : (i.1 + k - 1) % k = i.1 := congrArg Fin.val heq
  have hmod := ringPrev_succ_mod hk i
  rw [hval] at hmod
  exact mod_succ_ne_self hk i hmod

private theorem ringNext_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ i := fun heq ↦
  mod_succ_ne_self hk i (congrArg Fin.val heq)

/-- If replacing an edge `e₀` of a ring of `k ≥ 2` diamonds by a diamond produces a claw-free
graph, then `e₀` must be a link edge between consecutive diamonds. -/
theorem diamondReplace_ring_clawFree_edge_eq_link (k : ℕ) (hk : 2 ≤ k)
    {e₀ : Fin k × RingDiamondEdge} {a b : Fin k × DiamondVert}
    (h : (ringOfDiamonds k hk).IsLink e₀ a b)
    (hcf : IsClawFree (diamondReplace (ringOfDiamonds k hk) h)) :
    e₀.2 = .link := by
  rcases e₀ with ⟨i, re⟩
  let prev : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  let next : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hprev_ne : prev ≠ i := ringPrev_ne hk i
  have hnext_ne : next ≠ i := ringNext_ne hk i
  have hprev_link : (ringOfDiamonds k hk).IsLink (prev, .link) (i, .head) (prev, .tail) := by
    rw [ringOfDiamonds_isLink]
    right
    exact ⟨Prod.ext (Fin.ext (ringPrev_succ_mod hk i).symm) rfl, rfl⟩
  have hnext_link : (ringOfDiamonds k hk).IsLink (i, .link) (i, .tail) (next, .head) := by
    rw [ringOfDiamonds_isLink]
    left
    exact ⟨rfl, rfl⟩
  cases re with
  | link => rfl
  | xp =>
    exfalso
    have hca : (i, DiamondVert.head) = a ∨ (i, DiamondVert.head) = b := by
      rw [ringOfDiamonds_isLink] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine not_clawFree_of_diamondReplace_claw h hcf (i, .head) (prev, .tail) (i, .midQ) hca
      (prev, .link) (i, .xq) (by simp) hprev_link (by simp)
      ((ringOfDiamonds_isLink k hk i .xq _ _).mpr (.inl ⟨rfl, rfl⟩)) (by simp) ?_
    rw [ringOfDiamonds_adj_iff]
    simp [hprev_ne]
  | xq =>
    exfalso
    have hca : (i, DiamondVert.head) = a ∨ (i, DiamondVert.head) = b := by
      rw [ringOfDiamonds_isLink] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine not_clawFree_of_diamondReplace_claw h hcf (i, .head) (prev, .tail) (i, .midP) hca
      (prev, .link) (i, .xp) (by simp) hprev_link (by simp)
      ((ringOfDiamonds_isLink k hk i .xp _ _).mpr (.inl ⟨rfl, rfl⟩)) (by simp) ?_
    rw [ringOfDiamonds_adj_iff]
    simp [hprev_ne]
  | pq =>
    exfalso
    have hca : (i, DiamondVert.midP) = a ∨ (i, DiamondVert.midP) = b := by
      rw [ringOfDiamonds_isLink] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine not_clawFree_of_diamondReplace_claw h hcf (i, .midP) (i, .head) (i, .tail) hca
      (i, .xp) (i, .yp) (by simp)
      ((ringOfDiamonds_isLink k hk i .xp _ _).mpr (.inr ⟨rfl, rfl⟩)) (by simp)
      ((ringOfDiamonds_isLink k hk i .yp _ _).mpr (.inr ⟨rfl, rfl⟩)) (by simp) ?_
    rw [ringOfDiamonds_adj_iff]
    simp [(mod_succ_ne_self hk i).symm]
  | yp =>
    exfalso
    have hca : (i, DiamondVert.tail) = a ∨ (i, DiamondVert.tail) = b := by
      rw [ringOfDiamonds_isLink] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine not_clawFree_of_diamondReplace_claw h hcf (i, .tail) (next, .head) (i, .midQ) hca
      (i, .link) (i, .yq) (by simp) hnext_link (by simp)
      ((ringOfDiamonds_isLink k hk i .yq _ _).mpr (.inl ⟨rfl, rfl⟩)) (by simp) ?_
    rw [ringOfDiamonds_adj_iff]
    simp [hnext_ne]
  | yq =>
    exfalso
    have hca : (i, DiamondVert.tail) = a ∨ (i, DiamondVert.tail) = b := by
      rw [ringOfDiamonds_isLink] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine not_clawFree_of_diamondReplace_claw h hcf (i, .tail) (next, .head) (i, .midP) hca
      (i, .link) (i, .yp) (by simp) hnext_link (by simp)
      ((ringOfDiamonds_isLink k hk i .yp _ _).mpr (.inl ⟨rfl, rfl⟩)) (by simp) ?_
    rw [ringOfDiamonds_adj_iff]
    simp [hnext_ne]

end RingLink

section DiamondContraction

variable {α : Type u} {β : Type v}

private theorem ne_of_isLink_ne {G : Graph α β} {e₁ e₂ : β} {a₁ b₁ a₂ b₂ : α}
    (h1 : G.IsLink e₁ a₁ b₁) (h2 : G.IsLink e₂ a₂ b₂)
    (h : ¬ ((a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂))) : e₁ ≠ e₂ := by
  rintro rfl
  rcases h1.left_eq_or_eq h2 with rfl | rfl
  · exact h (.inl ⟨rfl, h1.right_unique h2⟩)
  · exact h (.inr ⟨rfl, h1.right_unique h2.symm⟩)

private structure DiamondCfg (G : Graph α β) where
  x : α
  p : α
  q : α
  y : α
  u : α
  v : α
  e_xp : β
  e_xq : β
  e_pq : β
  e_yp : β
  e_yq : β
  e_ux : β
  e_yv : β
  he_xp : G.IsLink e_xp x p
  he_xq : G.IsLink e_xq x q
  he_pq : G.IsLink e_pq p q
  he_yp : G.IsLink e_yp y p
  he_yq : G.IsLink e_yq y q
  he_ux : G.IsLink e_ux x u
  he_yv : G.IsLink e_yv y v
  hxp_ne : x ≠ p
  hxq_ne : x ≠ q
  hpq_ne : p ≠ q
  hyp_ne : y ≠ p
  hyq_ne : y ≠ q
  hxy : x ≠ y
  hxy_nadj : ¬ G.Adj x y
  hup : u ≠ p
  huq : u ≠ q
  hux : u ≠ x
  huy : u ≠ y
  hvp : v ≠ p
  hvq : v ≠ q
  hvx : v ≠ x
  hvy : v ≠ y
  huv : u ≠ v
  huv_nadj : ¬ G.Adj u v
  hincx : G.incidenceSet x = {e_xp, e_xq, e_ux}
  hincp : G.incidenceSet p = {e_xp, e_pq, e_yp}
  hincq : G.incidenceSet q = {e_xq, e_pq, e_yq}
  hincy : G.incidenceSet y = {e_yp, e_yq, e_yv}

private def DiamondCfg.DVert {G : Graph α β} (c : DiamondCfg G) : Set α :=
  {c.x, c.p, c.q, c.y}

private def DiamondCfg.DIntEdge {G : Graph α β} (c : DiamondCfg G) : Set β :=
  {c.e_xp, c.e_xq, c.e_pq, c.e_yp, c.e_yq}

private def DiamondCfg.DEdge {G : Graph α β} (c : DiamondCfg G) : Set β :=
  insert c.e_ux (insert c.e_yv c.DIntEdge)

private theorem DiamondCfg.hu_not_DVert {G : Graph α β} (c : DiamondCfg G) :
    c.u ∉ c.DVert := by
  simp [DiamondCfg.DVert, c.hux, c.hup, c.huq, c.huy]

private theorem DiamondCfg.hv_not_DVert {G : Graph α β} (c : DiamondCfg G) :
    c.v ∉ c.DVert := by
  simp [DiamondCfg.DVert, c.hvx, c.hvp, c.hvq, c.hvy]

private theorem DiamondCfg.he_ux_mem_DEdge {G : Graph α β} (c : DiamondCfg G) :
    c.e_ux ∈ c.DEdge := Or.inl rfl

private theorem DiamondCfg.he_yv_mem_DEdge {G : Graph α β} (c : DiamondCfg G) :
    c.e_yv ∈ c.DEdge := Or.inr (Or.inl rfl)

private theorem DiamondCfg.DIntEdge_subset_DEdge {G : Graph α β} (c : DiamondCfg G) {e : β}
    (he : e ∈ c.DIntEdge) : e ∈ c.DEdge := Or.inr (Or.inr he)

private theorem DiamondCfg.he_ux_not_DIntEdge {G : Graph α β} (c : DiamondCfg G) :
    c.e_ux ∉ c.DIntEdge := by
  simp only [DiamondCfg.DIntEdge, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨ne_of_isLink_ne c.he_ux c.he_xp ?_, ne_of_isLink_ne c.he_ux c.he_xq ?_,
    ne_of_isLink_ne c.he_ux c.he_pq ?_, ne_of_isLink_ne c.he_ux c.he_yp ?_,
    ne_of_isLink_ne c.he_ux c.he_yq ?_⟩
  · simp [c.hup, c.hxp_ne, c.hux]
  · simp [c.huq, c.hxq_ne, c.hux]
  · simp [c.hxp_ne, c.hxq_ne]
  · simp [c.hxy, c.hxp_ne]
  · simp [c.hxy, c.hxq_ne]

private theorem DiamondCfg.he_yv_not_DIntEdge {G : Graph α β} (c : DiamondCfg G) :
    c.e_yv ∉ c.DIntEdge := by
  simp only [DiamondCfg.DIntEdge, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨ne_of_isLink_ne c.he_yv c.he_xp ?_, ne_of_isLink_ne c.he_yv c.he_xq ?_,
    ne_of_isLink_ne c.he_yv c.he_pq ?_, ne_of_isLink_ne c.he_yv c.he_yp ?_,
    ne_of_isLink_ne c.he_yv c.he_yq ?_⟩
  · simp [c.hxy.symm, c.hyp_ne]
  · simp [c.hxy.symm, c.hyq_ne]
  · simp [c.hyp_ne, c.hyq_ne]
  · simp [c.hvp, c.hyp_ne, c.hvy]
  · simp [c.hvq, c.hyq_ne, c.hvy]

private theorem DiamondCfg.hux_ne_yv {G : Graph α β} (c : DiamondCfg G) :
    c.e_ux ≠ c.e_yv :=
  ne_of_isLink_ne c.he_ux c.he_yv (by simp [c.hxy, c.hvx.symm])

private theorem DiamondCfg.mem_DEdge_of_inc_DVert {G : Graph α β} (c : DiamondCfg G)
    {e : β} {a b : α} (ha : a ∈ c.DVert) (hab : G.IsLink e a b) : e ∈ c.DEdge := by
  rcases ha with rfl | rfl | rfl | rfl
  · have h : e ∈ G.incidenceSet c.x := hab.inc_left
    rw [c.hincx] at h
    rcases h with rfl | rfl | rfl <;> simp [DiamondCfg.DEdge, DiamondCfg.DIntEdge]
  · have h : e ∈ G.incidenceSet c.p := hab.inc_left
    rw [c.hincp] at h
    rcases h with rfl | rfl | rfl <;> simp [DiamondCfg.DEdge, DiamondCfg.DIntEdge]
  · have h : e ∈ G.incidenceSet c.q := hab.inc_left
    rw [c.hincq] at h
    rcases h with rfl | rfl | rfl <;> simp [DiamondCfg.DEdge, DiamondCfg.DIntEdge]
  · have h : e ∈ G.incidenceSet c.y := hab.inc_left
    rw [c.hincy] at h
    rcases h with rfl | rfl | rfl <;> simp [DiamondCfg.DEdge, DiamondCfg.DIntEdge]

private theorem DiamondCfg.mem_DVert_of_DIntEdge {G : Graph α β} (c : DiamondCfg G)
    {e : β} {a b : α} (he : e ∈ c.DIntEdge) (hab : G.IsLink e a b) : a ∈ c.DVert := by
  rcases he with rfl | rfl | rfl | rfl | rfl
  · rcases hab.left_eq_or_eq c.he_xp with rfl | rfl <;> simp [DiamondCfg.DVert]
  · rcases hab.left_eq_or_eq c.he_xq with rfl | rfl <;> simp [DiamondCfg.DVert]
  · rcases hab.left_eq_or_eq c.he_pq with rfl | rfl <;> simp [DiamondCfg.DVert]
  · rcases hab.left_eq_or_eq c.he_yp with rfl | rfl <;> simp [DiamondCfg.DVert]
  · rcases hab.left_eq_or_eq c.he_yq with rfl | rfl <;> simp [DiamondCfg.DVert]

private theorem DiamondCfg.not_mem_DEdge_of_not_DVert {G : Graph α β} (c : DiamondCfg G)
    {e : β} {a b : α} (ha : a ∉ c.DVert) (hb : b ∉ c.DVert) (hab : G.IsLink e a b) :
    e ∉ c.DEdge := by
  rintro (rfl | rfl | hInt)
  · rcases hab.left_eq_or_eq c.he_ux with rfl | rfl
    · exact ha (by simp [DiamondCfg.DVert])
    · exact hb (hab.right_unique c.he_ux.symm ▸ by simp [DiamondCfg.DVert])
  · rcases hab.left_eq_or_eq c.he_yv with rfl | rfl
    · exact ha (by simp [DiamondCfg.DVert])
    · exact hb (hab.right_unique c.he_yv.symm ▸ by simp [DiamondCfg.DVert])
  · exact ha (c.mem_DVert_of_DIntEdge hInt hab)

private theorem DiamondCfg.not_mem_edgeCut_of_DIntEdge {G : Graph α β} (c : DiamondCfg G)
    {e : β} {T : Set α} {P : Prop} (he : e ∈ c.DIntEdge)
    (hD : ∀ w ∈ c.DVert, w ∈ T ↔ P) : e ∉ G.edgeCut T := by
  rw [Graph.mem_edgeCut_iff]
  rintro ⟨a, b, hab, haT, hbT⟩
  have ha := c.mem_DVert_of_DIntEdge he hab
  have hb := c.mem_DVert_of_DIntEdge he hab.symm
  exact hbT ((hD b hb).mpr ((hD a ha).mp haT))

private def DiamondCfg.contract {G : Graph α β} (c : DiamondCfg G) : Graph α β where
  vertexSet := V(G) \ c.DVert
  IsLink e a b :=
    (e = c.e_ux ∧ ((a = c.u ∧ b = c.v) ∨ (a = c.v ∧ b = c.u))) ∨
    (e ∉ c.DEdge ∧ G.IsLink e a b)
  isLink_symm := by
    intro e _
    refine ⟨fun a b h ↦ ?_⟩
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨h1, h2.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e a b r s h1 h2
    rcases h1 with ⟨rfl, h1⟩ | ⟨hne, h1⟩
    · rcases h2 with ⟨_, h2⟩ | ⟨hne, _⟩
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact absurd c.he_ux_mem_DEdge hne
    · rcases h2 with ⟨rfl, _⟩ | ⟨_, h2⟩
      · exact absurd c.he_ux_mem_DEdge hne
      · exact h1.left_eq_or_eq h2
  left_mem_of_isLink := by
    intro e a b h
    rcases h with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hne, hlink⟩
    · exact ⟨c.he_ux.right_mem, c.hu_not_DVert⟩
    · exact ⟨c.he_yv.right_mem, c.hv_not_DVert⟩
    · exact ⟨hlink.left_mem, fun ha ↦ hne (c.mem_DEdge_of_inc_DVert ha hlink)⟩

private theorem DiamondCfg.contract_isLink_new {G : Graph α β} (c : DiamondCfg G) :
    c.contract.IsLink c.e_ux c.u c.v :=
  Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

private theorem DiamondCfg.not_contract_isLink_of_DIntEdge {G : Graph α β} (c : DiamondCfg G)
    {e : β} {a b : α} (he : e ∈ c.DIntEdge) : ¬ c.contract.IsLink e a b := by
  rintro (⟨rfl, _⟩ | ⟨hne, _⟩)
  · exact c.he_ux_not_DIntEdge he
  · exact hne (c.DIntEdge_subset_DEdge he)

private theorem DiamondCfg.contract_edgeSet {G : Graph α β} (c : DiamondCfg G) :
    E(c.contract) = E(G) \ insert c.e_yv c.DIntEdge := by
  ext e
  constructor
  · rintro ⟨a, b, h⟩
    rcases h with ⟨rfl, _⟩ | ⟨hne, hlink⟩
    · exact ⟨c.he_ux.edge_mem, by simp [c.hux_ne_yv, c.he_ux_not_DIntEdge]⟩
    · exact ⟨hlink.edge_mem, fun hmem ↦ hne (Or.inr hmem)⟩
  · rintro ⟨heG, hnot⟩
    by_cases hux : e = c.e_ux
    · subst hux; exact c.contract_isLink_new.edge_mem
    · have hne : e ∉ c.DEdge := by
        rintro (rfl | hrest)
        · exact hux rfl
        · exact hnot hrest
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet heG
      exact ⟨a, b, Or.inr ⟨hne, hab⟩⟩

private theorem DiamondCfg.contract_simple {G : Graph α β} [G.Simple] (c : DiamondCfg G) :
    c.contract.Simple where
  not_isLoopAt e a h := by
    rw [← Graph.isLink_self_iff] at h
    rcases h with ⟨_, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | ⟨_, hlink⟩
    · exact c.huv heq
    · exact c.huv heq.symm
    · exact G.not_isLoopAt e a hlink
  eq_of_isLink e f a b he hf := by
    rcases he with ⟨rfl, he⟩ | ⟨_, he⟩
    · rcases hf with ⟨rfl, _⟩ | ⟨_, hf⟩
      · rfl
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hf.adj c.huv_nadj
        · exact absurd hf.symm.adj c.huv_nadj
    · rcases hf with ⟨rfl, hf⟩ | ⟨_, hf⟩
      · rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd he.adj c.huv_nadj
        · exact absurd he.symm.adj c.huv_nadj
      · exact Graph.Simple.eq_of_isLink he hf

private theorem DiamondCfg.contract_edgeCut_eq {G : Graph α β} (c : DiamondCfg G)
    {S T : Set α} (huv_iff : c.u ∈ S ↔ c.v ∈ S)
    (hT_V : ∀ w ∈ V(c.contract), w ∈ T ↔ w ∈ S)
    (hD_T : ∀ w ∈ c.DVert, w ∈ T ↔ c.u ∈ S) :
    G.edgeCut T = c.contract.edgeCut S := by
  have huT : c.u ∈ T ↔ c.u ∈ S := hT_V c.u c.contract_isLink_new.left_mem
  have hvT : c.v ∈ T ↔ c.u ∈ S := (hT_V c.v c.contract_isLink_new.right_mem).trans huv_iff.symm
  have hxT : c.x ∈ T ↔ c.u ∈ S := hD_T c.x (Or.inl rfl)
  have hyT : c.y ∈ T ↔ c.u ∈ S := hD_T c.y (Or.inr (Or.inr (Or.inr rfl)))
  ext e
  by_cases hmem : e ∈ c.DEdge
  · rcases hmem with rfl | rfl | hInt
    · rw [c.he_ux.mem_edgeCut_iff, c.contract_isLink_new.mem_edgeCut_iff, hxT, huT]
      tauto
    · rw [c.he_yv.mem_edgeCut_iff, Graph.mem_edgeCut_iff]
      refine iff_of_false (by rw [hyT, hvT]; tauto) ?_
      rintro ⟨a, b, ⟨h, _⟩ | ⟨hne, _⟩, _⟩
      · exact c.hux_ne_yv h.symm
      · exact hne c.he_yv_mem_DEdge
    · refine iff_of_false (c.not_mem_edgeCut_of_DIntEdge hInt hD_T) ?_
      rw [Graph.mem_edgeCut_iff]
      rintro ⟨a, b, hab, _⟩
      exact c.not_contract_isLink_of_DIntEdge hInt hab
  · rw [Graph.mem_edgeCut_iff, Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨a, b, hab, haT, hbT⟩
      have hlink' : c.contract.IsLink e a b := Or.inr ⟨hmem, hab⟩
      exact ⟨a, b, hlink', (hT_V a hlink'.left_mem).mp haT,
        mt (hT_V b hlink'.right_mem).mpr hbT⟩
    · rintro ⟨a, b, hab', haS, hbS⟩
      rcases hab' with ⟨rfl, _⟩ | ⟨_, hab⟩
      · exact absurd c.he_ux_mem_DEdge hmem
      · have hlink' : c.contract.IsLink e a b := Or.inr ⟨hmem, hab⟩
        exact ⟨a, b, hab, (hT_V a hlink'.left_mem).mpr haS,
          mt (hT_V b hlink'.right_mem).mp hbS⟩

private theorem DiamondCfg.contract_isCubic {G : Graph α β} [Finite E(G)] [G.Simple]
    (c : DiamondCfg G) (hcubic : IsCubic G) : IsCubic c.contract := by
  have hS : c.contract.Simple := c.contract_simple
  have hfinE' : Finite E(c.contract) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset (c.contract_edgeSet ▸ Set.sdiff_subset))
  rw [isCubic_def]
  intro z hz
  have hzG : z ∈ V(G) := hz.1
  have hzD : z ∉ c.DVert := hz.2
  have hdegG : (G.incidenceSet z).ncard = 3 := ncard_incidenceSet_eq_three hcubic hzG
  rw [Graph.degree_eq_ncard_add_ncard_of_finite, Graph.loopSet_eq_empty, Set.ncard_empty, add_zero]
  by_cases hzv : z = c.v
  · subst hzv
    have hset : c.contract.incidenceSet c.v =
        insert c.e_ux (G.incidenceSet c.v \ {c.e_yv}) := by
      ext e
      simp only [Graph.mem_incidenceSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hmem : e ∈ c.DEdge
      · rcases hmem with rfl | rfl | hInt
        · exact iff_of_true c.contract_isLink_new.inc_right (Or.inl rfl)
        · refine iff_of_false ?_ (by simp [c.hux_ne_yv.symm])
          rintro ⟨w, ⟨h, _⟩ | ⟨hne, _⟩⟩
          · exact c.hux_ne_yv h.symm
          · exact hne c.he_yv_mem_DEdge
        · refine iff_of_false (fun ⟨w, hw⟩ ↦ c.not_contract_isLink_of_DIntEdge hInt hw) ?_
          rintro (rfl | ⟨⟨w, hw⟩, _⟩)
          · exact c.he_ux_not_DIntEdge hInt
          · exact c.hv_not_DVert (c.mem_DVert_of_DIntEdge hInt hw)
      · have hne_ux : e ≠ c.e_ux := fun h ↦ hmem (h ▸ c.he_ux_mem_DEdge)
        have hne_yv : e ≠ c.e_yv := fun h ↦ hmem (h ▸ c.he_yv_mem_DEdge)
        constructor
        · rintro ⟨w, ⟨rfl, _⟩ | ⟨_, hw⟩⟩
          · exact absurd rfl hne_ux
          · exact Or.inr ⟨⟨w, hw⟩, hne_yv⟩
        · rintro (rfl | ⟨⟨w, hw⟩, _⟩)
          · exact absurd rfl hne_ux
          · exact ⟨w, Or.inr ⟨hmem, hw⟩⟩
    have hnotmem : c.e_ux ∉ G.incidenceSet c.v \ {c.e_yv} := by
      rintro ⟨⟨w, hw⟩, _⟩
      rcases hw.left_eq_or_eq c.he_ux with h | h
      · exact c.hvx h
      · exact c.huv h.symm
    have hfinv : (G.incidenceSet c.v).Finite := G.finite_incidenceSet c.v
    rw [hset, Set.ncard_insert_of_notMem hnotmem (hfinv.subset Set.sdiff_subset),
      Set.ncard_sdiff_singleton_add_one c.he_yv.inc_right hfinv, hdegG]
  · have hset : c.contract.incidenceSet z = G.incidenceSet z := by
      ext e
      simp only [Graph.mem_incidenceSet]
      by_cases hmem : e ∈ c.DEdge
      · rcases hmem with rfl | rfl | hInt
        · constructor
          · rintro ⟨w, ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hne, _⟩⟩
            · exact c.he_ux.inc_right
            · exact absurd rfl hzv
            · exact absurd c.he_ux_mem_DEdge hne
          · rintro ⟨w, hw⟩
            rcases hw.left_eq_or_eq c.he_ux with rfl | rfl
            · exact absurd (Or.inl rfl) hzD
            · exact c.contract_isLink_new.inc_left
        · refine iff_of_false ?_ ?_
          · rintro ⟨w, ⟨h, _⟩ | ⟨hne, _⟩⟩
            · exact c.hux_ne_yv h.symm
            · exact hne c.he_yv_mem_DEdge
          · rintro ⟨w, hw⟩
            rcases hw.left_eq_or_eq c.he_yv with rfl | rfl
            · exact hzD (Or.inr (Or.inr (Or.inr rfl)))
            · exact hzv rfl
        · refine iff_of_false (fun ⟨w, hw⟩ ↦ c.not_contract_isLink_of_DIntEdge hInt hw) ?_
          rintro ⟨w, hw⟩
          exact hzD (c.mem_DVert_of_DIntEdge hInt hw)
      · constructor
        · rintro ⟨w, ⟨rfl, _⟩ | ⟨_, hw⟩⟩
          · exact absurd c.he_ux_mem_DEdge hmem
          · exact ⟨w, hw⟩
        · rintro ⟨w, hw⟩
          exact ⟨w, Or.inr ⟨hmem, hw⟩⟩
    rw [hset, hdegG]

private theorem DiamondCfg.contract_isClawFree {G : Graph α β} [G.Simple]
    (c : DiamondCfg G) (hcf : IsClawFree G) : IsClawFree c.contract := by
  have hS : c.contract.Simple := c.contract_simple
  have hadj_of_G : ∀ {a b : α}, a ∈ V(c.contract) → b ∈ V(c.contract) →
      G.Adj a b → c.contract.Adj a b := by
    rintro a b ha hb ⟨e, he⟩
    exact ⟨e, Or.inr ⟨c.not_mem_DEdge_of_not_DVert ha.2 hb.2 he, he⟩⟩
  have hnot_adj_x : ∀ {a : α}, a ∈ V(c.contract) → a ≠ c.u → ¬ G.Adj a c.x := by
    rintro a ha hau hax
    rcases adj_eq_of_incidenceSet_eq_three c.he_xp c.he_xq c.he_ux c.hincx hax.symm with
      rfl | rfl | rfl
    · exact ha.2 (by simp [DiamondCfg.DVert])
    · exact ha.2 (by simp [DiamondCfg.DVert])
    · exact hau rfl
  have hnot_adj_y : ∀ {a : α}, a ∈ V(c.contract) → a ≠ c.v → ¬ G.Adj a c.y := by
    rintro a ha hav hay
    rcases adj_eq_of_incidenceSet_eq_three c.he_yp c.he_yq c.he_yv c.hincy hay.symm with
      rfl | rfl | rfl
    · exact ha.2 (by simp [DiamondCfg.DVert])
    · exact ha.2 (by simp [DiamondCfg.DVert])
    · exact hav rfl
  have hcfG := (isClawFree_iff_forall_adj G).mp hcf
  have hu_pair : ∀ {a b : α}, c.contract.Adj c.u a → c.contract.Adj c.u b →
      a ≠ b → a ≠ c.v → b ≠ c.v → c.contract.Adj a b := by
    intro a b hua hub hab hav hbv
    have haG : G.Adj c.u a := by
      rcases hua with ⟨e, ⟨_, ⟨_, rfl⟩ | ⟨h1, _⟩⟩ | ⟨_, hlink⟩⟩
      · exact absurd rfl hav
      · exact absurd h1 c.huv
      · exact ⟨e, hlink⟩
    have hbG : G.Adj c.u b := by
      rcases hub with ⟨e, ⟨_, ⟨_, rfl⟩ | ⟨h1, _⟩⟩ | ⟨_, hlink⟩⟩
      · exact absurd rfl hbv
      · exact absurd h1 c.huv
      · exact ⟨e, hlink⟩
    have hax : a ≠ c.x := fun h ↦ hua.right_mem.2 (h ▸ by simp [DiamondCfg.DVert])
    have hbx : b ≠ c.x := fun h ↦ hub.right_mem.2 (h ▸ by simp [DiamondCfg.DVert])
    rcases hcfG c.u a b c.x haG hbG c.he_ux.symm.adj hab hax hbx with h1 | h2 | h3
    · exact hadj_of_G hua.right_mem hub.right_mem h1
    · exact absurd h2 (hnot_adj_x hua.right_mem hua.ne.symm)
    · exact absurd h3 (hnot_adj_x hub.right_mem hub.ne.symm)
  have hv_pair : ∀ {a b : α}, c.contract.Adj c.v a → c.contract.Adj c.v b →
      a ≠ b → a ≠ c.u → b ≠ c.u → c.contract.Adj a b := by
    intro a b hva hvb hab hau hbu
    have haG : G.Adj c.v a := by
      rcases hva with ⟨e, ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, hlink⟩⟩
      · exact absurd h1 c.huv.symm
      · exact absurd rfl hau
      · exact ⟨e, hlink⟩
    have hbG : G.Adj c.v b := by
      rcases hvb with ⟨e, ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, hlink⟩⟩
      · exact absurd h1 c.huv.symm
      · exact absurd rfl hbu
      · exact ⟨e, hlink⟩
    have hay : a ≠ c.y := fun h ↦ hva.right_mem.2 (h ▸ by simp [DiamondCfg.DVert])
    have hby : b ≠ c.y := fun h ↦ hvb.right_mem.2 (h ▸ by simp [DiamondCfg.DVert])
    rcases hcfG c.v a b c.y haG hbG c.he_yv.symm.adj hab hay hby with h1 | h2 | h3
    · exact hadj_of_G hva.right_mem hvb.right_mem h1
    · exact absurd h2 (hnot_adj_y hva.right_mem hva.ne.symm)
    · exact absurd h3 (hnot_adj_y hvb.right_mem hvb.ne.symm)
  rw [isClawFree_iff_forall_adj]
  intro z a b w hza hzb hzw hab haw hbw
  by_cases hzu : z = c.u
  · subst hzu
    by_cases hav : a = c.v
    · exact Or.inr (Or.inr (hu_pair hzb hzw hbw (hav ▸ hab.symm) (hav ▸ haw.symm)))
    · by_cases hbv : b = c.v
      · exact Or.inr (Or.inl (hu_pair hza hzw haw hav (hbv ▸ hbw.symm)))
      · exact Or.inl (hu_pair hza hzb hab hav hbv)
  · by_cases hzv : z = c.v
    · subst hzv
      by_cases hau : a = c.u
      · exact Or.inr (Or.inr (hv_pair hzb hzw hbw (hau ▸ hab.symm) (hau ▸ haw.symm)))
      · by_cases hbu : b = c.u
        · exact Or.inr (Or.inl (hv_pair hza hzw haw hau (hbu ▸ hbw.symm)))
        · exact Or.inl (hv_pair hza hzb hab hau hbu)
    · have htoG : ∀ {r}, c.contract.Adj z r → G.Adj z r := by
        rintro r ⟨e, ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, hlink⟩⟩
        · exact absurd h1 hzu
        · exact absurd h1 hzv
        · exact ⟨e, hlink⟩
      rcases hcfG z a b w (htoG hza) (htoG hzb) (htoG hzw) hab haw hbw with h1 | h2 | h3
      · exact Or.inl (hadj_of_G hza.right_mem hzb.right_mem h1)
      · exact Or.inr (Or.inl (hadj_of_G hza.right_mem hzw.right_mem h2))
      · exact Or.inr (Or.inr (hadj_of_G hzb.right_mem hzw.right_mem h3))

private theorem DiamondCfg.diamondReplace_contract_iso {G : Graph α β} [G.Simple]
    (c : DiamondCfg G) :
    Nonempty ((diamondReplace c.contract c.contract_isLink_new).Iso G) := by
  classical
  let H := diamondReplace c.contract c.contract_isLink_new
  have hSc : c.contract.Simple := c.contract_simple
  have hSH : H.Simple := diamondReplace_simple c.contract c.contract_isLink_new
  have hV_inl : ∀ {w : α}, w ∈ V(c.contract) → Sum.inl w ∈ V(H) := fun hw ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inl ⟨_, hw, rfl⟩
  have hV_inr : ∀ d : DiamondVert, Sum.inr d ∈ V(H) := fun d ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inr ⟨d, trivial, rfl⟩
  have hmem_c : ∀ {a : α}, Sum.inl a ∈ V(H) → a ∈ V(c.contract) := fun h ↦ by
    rw [vertexSet_diamondReplace] at h
    rcases h with ⟨b, hb, hba⟩ | ⟨_, _, hba⟩
    · cases hba; exact hb
    · cases hba
  let vTo : V(H) → V(G) := fun ⟨w, hw⟩ ↦
    match w with
    | Sum.inl a => ⟨a, (hmem_c hw).1⟩
    | Sum.inr .head => ⟨c.x, c.he_xp.left_mem⟩
    | Sum.inr .midP => ⟨c.p, c.he_xp.right_mem⟩
    | Sum.inr .midQ => ⟨c.q, c.he_xq.right_mem⟩
    | Sum.inr .tail => ⟨c.y, c.he_yp.left_mem⟩
  let vInv : V(G) → V(H) := fun z ↦
    if hx : z.1 = c.x then ⟨Sum.inr .head, hV_inr .head⟩
    else if hp : z.1 = c.p then ⟨Sum.inr .midP, hV_inr .midP⟩
    else if hq : z.1 = c.q then ⟨Sum.inr .midQ, hV_inr .midQ⟩
    else if hy : z.1 = c.y then ⟨Sum.inr .tail, hV_inr .tail⟩
    else ⟨Sum.inl z.1, hV_inl ⟨z.2, by simp [DiamondCfg.DVert, hx, hp, hq, hy]⟩⟩
  let vEquiv : V(H) ≃ V(G) :=
    { toFun := vTo
      invFun := vInv
      left_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        cases w with
        | inl a =>
          have ha : a ∉ c.DVert := (hmem_c hw).2
          simp only [DiamondCfg.DVert, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
          rcases ha with ⟨h1, h2, h3, h4⟩
          simp [vTo, vInv, h1, h2, h3, h4]
        | inr d =>
          cases d
          · simp [vTo, vInv]
          · simp [vTo, vInv, c.hxp_ne.symm]
          · simp [vTo, vInv, c.hxq_ne.symm, c.hpq_ne.symm]
          · simp [vTo, vInv, c.hxy.symm, c.hyp_ne, c.hyq_ne]
      right_inv := fun z ↦ by
        by_cases hx : z.1 = c.x
        · have h1 : vInv z = ⟨Sum.inr .head, hV_inr .head⟩ := by simp [vInv, hx]
          rw [h1]; exact Subtype.ext hx.symm
        · by_cases hp : z.1 = c.p
          · have h1 : vInv z = ⟨Sum.inr .midP, hV_inr .midP⟩ := by
              simp [vInv, hp, c.hxp_ne.symm]
            rw [h1]; exact Subtype.ext hp.symm
          · by_cases hq : z.1 = c.q
            · have h1 : vInv z = ⟨Sum.inr .midQ, hV_inr .midQ⟩ := by
                simp [vInv, hq, c.hxq_ne.symm, c.hpq_ne.symm]
              rw [h1]; exact Subtype.ext hq.symm
            · by_cases hy : z.1 = c.y
              · have h1 : vInv z = ⟨Sum.inr .tail, hV_inr .tail⟩ := by
                  simp [vInv, hy, c.hxy.symm, c.hyp_ne, c.hyq_ne]
                rw [h1]; exact Subtype.ext hy.symm
              · have h1 : vInv z = ⟨Sum.inl z.1,
                    hV_inl ⟨z.2, by simp [DiamondCfg.DVert, hx, hp, hq, hy]⟩⟩ := by
                  simp [vInv, hx, hp, hq, hy]
                rw [h1] }
  have hadj_inl_inr : ∀ {a : α} (ha : a ∈ V(c.contract)) (d : DiamondVert),
      ((a = c.u ∧ d = .head) ∨ (a = c.v ∧ d = .tail)) ↔
        G.Adj a (vEquiv ⟨Sum.inr d, hV_inr d⟩).1 := by
    intro a ha d
    cases d with
    | head =>
      simp only [vEquiv, vTo, Equiv.coe_fn_mk, reduceCtorEq, and_false, or_false, and_true]
      constructor
      · rintro rfl; exact c.he_ux.symm.adj
      · intro hax
        rcases adj_eq_of_incidenceSet_eq_three c.he_xp c.he_xq c.he_ux c.hincx hax.symm with
          rfl | rfl | rfl
        · exact absurd (by simp [DiamondCfg.DVert]) ha.2
        · exact absurd (by simp [DiamondCfg.DVert]) ha.2
        · rfl
    | midP =>
      simp only [vEquiv, vTo, Equiv.coe_fn_mk, reduceCtorEq, and_false, or_self, false_iff]
      intro hap
      rcases adj_eq_of_incidenceSet_eq_three c.he_xp.symm c.he_pq c.he_yp.symm c.hincp
          hap.symm with rfl | rfl | rfl <;> exact ha.2 (by simp [DiamondCfg.DVert])
    | midQ =>
      simp only [vEquiv, vTo, Equiv.coe_fn_mk, reduceCtorEq, and_false, or_self, false_iff]
      intro haq
      rcases adj_eq_of_incidenceSet_eq_three c.he_xq.symm c.he_pq.symm c.he_yq.symm c.hincq
          haq.symm with rfl | rfl | rfl <;> exact ha.2 (by simp [DiamondCfg.DVert])
    | tail =>
      simp only [vEquiv, vTo, Equiv.coe_fn_mk, reduceCtorEq, and_false, false_or, and_true]
      constructor
      · rintro rfl; exact c.he_yv.symm.adj
      · intro hay
        rcases adj_eq_of_incidenceSet_eq_three c.he_yp c.he_yq c.he_yv c.hincy hay.symm with
          rfl | rfl | rfl
        · exact absurd (by simp [DiamondCfg.DVert]) ha.2
        · exact absurd (by simp [DiamondCfg.DVert]) ha.2
        · rfl
  have hadj : ∀ s t : V(H), H.Adj s.1 t.1 ↔ G.Adj (vEquiv s).1 (vEquiv t).1 := by
    intro ⟨s, hs⟩ ⟨t, ht⟩
    cases s with
    | inl a =>
      have ha : a ∈ V(c.contract) := hmem_c hs
      cases t with
      | inl b =>
        have hb : b ∈ V(c.contract) := hmem_c ht
        simp only [H, diamondReplace_adj_iff, vEquiv, vTo, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨e, hne, ⟨rfl, _⟩ | ⟨_, hab⟩⟩
          · exact absurd rfl hne
          · exact ⟨e, hab⟩
        · rintro ⟨e, hab⟩
          have hne_D := c.not_mem_DEdge_of_not_DVert ha.2 hb.2 hab
          exact ⟨e, fun h ↦ hne_D (h ▸ c.he_ux_mem_DEdge), Or.inr ⟨hne_D, hab⟩⟩
      | inr d =>
        simpa only [H, diamondReplace_adj_iff, vEquiv, vTo, Equiv.coe_fn_mk] using
          hadj_inl_inr ha d
    | inr d₁ =>
      cases t with
      | inl b =>
        have hb : b ∈ V(c.contract) := hmem_c ht
        rw [Graph.adj_comm (G := G)]
        simpa only [H, diamondReplace_adj_iff, vEquiv, vTo, Equiv.coe_fn_mk] using
          hadj_inl_inr hb d₁
      | inr d₂ =>
        have hno : ∀ a : α, ¬ G.Adj a a := fun a h ↦ h.ne rfl
        have hyx : ¬ G.Adj c.y c.x := fun h ↦ c.hxy_nadj h.symm
        simp only [H, diamondReplace_adj_iff, vEquiv, vTo, Equiv.coe_fn_mk]
        cases d₁ <;> cases d₂ <;> simp [c.he_xp.adj, c.he_xq.adj, c.he_pq.adj, c.he_yp.adj,
          c.he_yq.adj, c.he_xp.symm.adj, c.he_xq.symm.adj, c.he_pq.symm.adj, c.he_yp.symm.adj,
          c.he_yq.symm.adj, c.hxy_nadj, hyx, hno]
  obtain ⟨Φ, _⟩ := iso_of_simple_adj vEquiv hadj
  exact ⟨Φ⟩

end DiamondContraction

/-- **Diamond contraction reduction**: in a finite connected simple bridgeless claw-free cubic
graph `G`, any diamond `{x, p, q, y}` (with `x ≠ y`, `p ~ q`, and both `x, y` adjacent to `p, q`)
either spans all of `G` (so `G ≅ K₄`), or contracts to a strictly smaller finite connected simple
bridgeless claw-free cubic graph `G'` whose single-edge diamond replacement is isomorphic to `G`.
-/
theorem diamond_contraction_reduction {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Simple]
    (hconn : G.Connected) (hcubic : IsCubic G) (hbr : IsBridgeless G) (hcf : IsClawFree G)
    {x p q y : α}
    (hxp : G.Adj x p) (hxq : G.Adj x q) (hpq : G.Adj p q)
    (hyp : G.Adj y p) (hyq : G.Adj y q) (hxy : x ≠ y) :
    Nonempty (G.Iso k4Graph) ∨
    ∃ (G' : Graph α β) (e₀ : β) (u v : α) (huv : G'.IsLink e₀ u v),
      Finite V(G') ∧ Finite E(G') ∧ G'.Simple ∧
      G'.Connected ∧ IsCubic G' ∧ IsBridgeless G' ∧ IsClawFree G' ∧
      V(G').ncard < V(G).ncard ∧
      Nonempty ((diamondReplace G' huv).Iso G) := by
  classical
  by_cases hxy_adj : G.Adj x y
  · exact Or.inl (iso_k4_of_four_clique hconn hcubic hxp hxq hxy_adj hpq hyp.symm hyq.symm)
  obtain ⟨e_xp, he_xp⟩ := hxp
  obtain ⟨e_xq, he_xq⟩ := hxq
  obtain ⟨e_pq, he_pq⟩ := hpq
  obtain ⟨e_yp, he_yp⟩ := hyp
  obtain ⟨e_yq, he_yq⟩ := hyq
  have hxp_ne : x ≠ p := he_xp.ne
  have hxq_ne : x ≠ q := he_xq.ne
  have hpq_ne : p ≠ q := he_pq.ne
  have hyp_ne : y ≠ p := he_yp.ne
  have hyq_ne : y ≠ q := he_yq.ne
  have hincp : G.incidenceSet p = {e_xp, e_pq, e_yp} :=
    incidenceSet_eq_three_of_adj hcubic he_xp.symm he_pq he_yp.symm hxq_ne hxy hyq_ne.symm
  have hincq : G.incidenceSet q = {e_xq, e_pq, e_yq} :=
    incidenceSet_eq_three_of_adj hcubic he_xq.symm he_pq.symm he_yq.symm hxp_ne hxy hyp_ne.symm
  obtain ⟨u, e_ux, he_ux, hup, huq, hux, hincx⟩ :=
    exists_third_neighbor hcubic he_xp he_xq hpq_ne
  have huy : u ≠ y := fun h ↦ hxy_adj (h ▸ he_ux.adj)
  obtain ⟨v, e_yv, he_yv, hvp, hvq, hvy, hincy⟩ :=
    exists_third_neighbor hcubic he_yp he_yq hpq_ne
  have hvx : v ≠ x := fun h ↦ hxy_adj (h ▸ he_yv.symm.adj)
  have huv : u ≠ v := by
    intro huv_eq
    have he_yu : G.IsLink e_yv y u := huv_eq ▸ he_yv
    obtain ⟨w, e_w, he_w, hwx, hwy, hwu, hincu⟩ :=
      exists_third_neighbor hcubic he_ux.symm he_yu.symm hxy
    have hwp : w ≠ p := fun h ↦ by
      rcases adj_eq_of_incidenceSet_eq_three he_xp.symm he_pq he_yp.symm hincp
          (h ▸ he_w.symm.adj) with h1 | h1 | h1
      · exact hux h1
      · exact huq h1
      · exact huy h1
    have hwq : w ≠ q := fun h ↦ by
      rcases adj_eq_of_incidenceSet_eq_three he_xq.symm he_pq.symm he_yq.symm hincq
          (h ▸ he_w.symm.adj) with h1 | h1 | h1
      · exact hux h1
      · exact hup h1
      · exact huy h1
    have hcut : G.edgeCut {x, p, q, y, u} = {e_w} := by
      ext e
      simp only [Graph.mem_edgeCut_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · rcases adj_eq_of_incidenceSet_eq_three he_xp he_xq he_ux hincx hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · rcases adj_eq_of_incidenceSet_eq_three he_xp.symm he_pq he_yp.symm hincp hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · rcases adj_eq_of_incidenceSet_eq_three he_xq.symm he_pq.symm he_yq.symm hincq hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · rcases adj_eq_of_incidenceSet_eq_three he_yp he_yq he_yu hincy hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · have hmem : e ∈ G.incidenceSet a := hab.inc_left
          rw [hincu] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact absurd (Or.inl (he_ux.symm.right_unique hab).symm) hb
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (he_yu.symm.right_unique hab).symm)))) hb
          · rfl
      · rintro rfl
        exact ⟨u, w, he_w, by simp, by simp [hwx, hwp, hwq, hwy, hwu]⟩
    exact (isBridgeless_def G).mp hbr e_w (Graph.isEdgeCut_iff.mpr ⟨{x, p, q, y, u}, hcut⟩)
  have huv_nadj : ¬ G.Adj u v := by
    intro huv_adj
    obtain ⟨e_uv, he_uv⟩ := huv_adj
    obtain ⟨w, e_uw, he_uw, hwx, hwv, hwu, hincu⟩ :=
      exists_third_neighbor hcubic he_ux.symm he_uv hvx.symm
    have hwp : w ≠ p := fun h ↦ by
      rcases adj_eq_of_incidenceSet_eq_three he_xp.symm he_pq he_yp.symm hincp
          (h ▸ he_uw.symm.adj) with h1 | h1 | h1
      · exact hux h1
      · exact huq h1
      · exact huy h1
    have hwq : w ≠ q := fun h ↦ by
      rcases adj_eq_of_incidenceSet_eq_three he_xq.symm he_pq.symm he_yq.symm hincq
          (h ▸ he_uw.symm.adj) with h1 | h1 | h1
      · exact hux h1
      · exact hup h1
      · exact huy h1
    have hwy : w ≠ y := fun h ↦ by
      rcases adj_eq_of_incidenceSet_eq_three he_yp he_yq he_yv hincy
          (h ▸ he_uw.symm.adj) with h1 | h1 | h1
      · exact hup h1
      · exact huq h1
      · exact huv h1
    have hvw : G.Adj v w := by
      rcases (isClawFree_iff_forall_adj G).mp hcf u x v w
          he_ux.symm.adj he_uv.adj he_uw.adj hvx.symm hwx.symm hwv.symm with h1 | h2 | h3
      · rcases adj_eq_of_incidenceSet_eq_three he_xp he_xq he_ux hincx h1 with rfl | rfl | rfl
        · exact absurd rfl hvp
        · exact absurd rfl hvq
        · exact absurd rfl huv
      · rcases adj_eq_of_incidenceSet_eq_three he_xp he_xq he_ux hincx h2 with rfl | rfl | rfl
        · exact absurd rfl hwp
        · exact absurd rfl hwq
        · exact absurd rfl hwu
      · exact h3
    obtain ⟨e_vw, he_vw⟩ := hvw
    have hincv : G.incidenceSet v = {e_yv, e_uv, e_vw} :=
      incidenceSet_eq_three_of_adj hcubic he_yv.symm he_uv.symm he_vw huy.symm hwy.symm hwu.symm
    obtain ⟨z, e_z, he_z, hzu, hzv, hzw, hincw⟩ :=
      exists_third_neighbor hcubic he_uw.symm he_vw.symm huv
    have hzx : z ≠ x := fun h ↦ by
      rcases adj_eq_of_incidenceSet_eq_three he_xp he_xq he_ux hincx (h ▸ he_z.symm.adj) with
        rfl | rfl | rfl
      · exact hwp rfl
      · exact hwq rfl
      · exact hwu rfl
    have hzp : z ≠ p := fun h ↦ by
      rcases adj_eq_of_incidenceSet_eq_three he_xp.symm he_pq he_yp.symm hincp
          (h ▸ he_z.symm.adj) with rfl | rfl | rfl
      · exact hwx rfl
      · exact hwq rfl
      · exact hwy rfl
    have hzq : z ≠ q := fun h ↦ by
      rcases adj_eq_of_incidenceSet_eq_three he_xq.symm he_pq.symm he_yq.symm hincq
          (h ▸ he_z.symm.adj) with rfl | rfl | rfl
      · exact hwx rfl
      · exact hwp rfl
      · exact hwy rfl
    have hzy : z ≠ y := fun h ↦ by
      rcases adj_eq_of_incidenceSet_eq_three he_yp he_yq he_yv hincy
          (h ▸ he_z.symm.adj) with rfl | rfl | rfl
      · exact hwp rfl
      · exact hwq rfl
      · exact hwv rfl
    have hcut : G.edgeCut {x, p, q, y, u, v, w} = {e_z} := by
      ext e
      simp only [Graph.mem_edgeCut_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases adj_eq_of_incidenceSet_eq_three he_xp he_xq he_ux hincx hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · rcases adj_eq_of_incidenceSet_eq_three he_xp.symm he_pq he_yp.symm hincp hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · rcases adj_eq_of_incidenceSet_eq_three he_xq.symm he_pq.symm he_yq.symm hincq hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · rcases adj_eq_of_incidenceSet_eq_three he_yp he_yq he_yv hincy hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · rcases adj_eq_of_incidenceSet_eq_three he_ux.symm he_uv he_uw hincu hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · rcases adj_eq_of_incidenceSet_eq_three he_yv.symm he_uv.symm he_vw hincv hab.adj with
            rfl | rfl | rfl <;> exact absurd (by simp) hb
        · have hmem : e ∈ G.incidenceSet a := hab.inc_left
          rw [hincw] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact absurd (by simp [(he_uw.symm.right_unique hab).symm]) hb
          · exact absurd (by simp [(he_vw.symm.right_unique hab).symm]) hb
          · rfl
      · rintro rfl
        exact ⟨w, z, he_z, by simp, by simp [hzx, hzp, hzq, hzy, hzu, hzv, hzw]⟩
    exact (isBridgeless_def G).mp hbr e_z (Graph.isEdgeCut_iff.mpr ⟨{x, p, q, y, u, v, w}, hcut⟩)
  let c : DiamondCfg G :=
    { x, p, q, y, u, v, e_xp, e_xq, e_pq, e_yp, e_yq, e_ux, e_yv,
      he_xp, he_xq, he_pq, he_yp, he_yq, he_ux, he_yv,
      hxp_ne, hxq_ne, hpq_ne, hyp_ne, hyq_ne, hxy, hxy_nadj := hxy_adj,
      hup, huq, hux, huy, hvp, hvq, hvx, hvy, huv, huv_nadj,
      hincx, hincp, hincq, hincy }
  have hfinV' : Finite V(c.contract) :=
    Set.Finite.to_subtype ((Set.toFinite V(G)).subset Set.sdiff_subset)
  have hfinE' : Finite E(c.contract) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset (c.contract_edgeSet ▸ Set.sdiff_subset))
  have hlift : ∀ (S : Set α), (u ∈ S ↔ v ∈ S) →
      let T : Set α := if u ∈ S then (S ∩ V(c.contract)) ∪ c.DVert else S ∩ V(c.contract)
      G.edgeCut T = c.contract.edgeCut S := fun S huv_iff ↦ by
    refine c.contract_edgeCut_eq huv_iff (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · have hwD : w ∉ c.DVert := hw.2
      by_cases huS : u ∈ S <;> simp [huS, hw, hwD]
    · have hwV' : w ∉ V(c.contract) := fun h ↦ h.2 hw
      by_cases huS : u ∈ S <;> simp [huS, hw, hwV', c]
  have hG'conn : c.contract.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨u, c.contract_isLink_new.left_mem⟩, fun a b ha hb ↦ ?_⟩
    let S : Set α := {z | c.contract.Reachable a z}
    have hcutS : c.contract.edgeCut S = ∅ := Graph.edgeCut_setOf_reachable c.contract a
    have huv_iff : u ∈ S ↔ v ∈ S := by
      have hnot : e_ux ∉ c.contract.edgeCut S := by rw [hcutS]; exact Set.notMem_empty e_ux
      rw [c.contract_isLink_new.mem_edgeCut_iff] at hnot
      tauto
    let T : Set α := if u ∈ S then (S ∩ V(c.contract)) ∪ c.DVert else S ∩ V(c.contract)
    have hcutT : G.edgeCut T = ∅ := (hlift S huv_iff).trans hcutS
    have haS : a ∈ S := (Graph.reachable_self_iff (G := c.contract)).mpr ha
    have haT : a ∈ T := by by_cases huS : u ∈ S <;> simp [T, huS, haS, ha]
    have hbT : b ∈ T := (hconn.reachable ha.1 hb.1).mem_of_edgeCut_eq_empty hcutT haT
    by_cases huS : u ∈ S
    · simp only [T, huS, ↓reduceIte, Set.mem_union, Set.mem_inter_iff] at hbT
      rcases hbT with ⟨hbS, _⟩ | hbD
      · exact hbS
      · exact absurd hbD hb.2
    · simp only [T, huS, ↓reduceIte, Set.mem_inter_iff] at hbT
      exact hbT.1
  have hG'br : IsBridgeless c.contract := by
    rw [isBridgeless_def]
    intro e hbe
    by_cases heux : e = e_ux
    · subst heux
      obtain ⟨S, -, hcutS, huS, hvS⟩ :=
        hbe.isEdgeCut_singleton.exists_of_isLink c.contract_isLink_new (Set.mem_singleton e)
      let T : Set α := (S ∩ V(c.contract)) ∪ c.DVert
      have hmem_of_V' : ∀ {w : α}, w ∈ V(c.contract) → (w ∈ T ↔ w ∈ S) := fun {w} hw ↦ by
        have hwD : w ∉ c.DVert := hw.2
        simp [T, hw, hwD]
      have hD_T : ∀ w ∈ c.DVert, w ∈ T ↔ True := fun _ hw ↦ iff_of_true (Or.inr hw) trivial
      have huT : u ∈ T := (hmem_of_V' c.contract_isLink_new.left_mem).mpr huS
      have hvT : v ∉ T := mt (hmem_of_V' c.contract_isLink_new.right_mem).mp hvS
      have hxT : x ∈ T := Or.inr (Or.inl rfl)
      have hyT : y ∈ T := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      have hcutT : G.edgeCut T = {e_yv} := by
        ext f
        simp only [Set.mem_singleton_iff]
        by_cases hmem : f ∈ c.DEdge
        · rcases hmem with rfl | rfl | hInt
          · rw [he_ux.mem_edgeCut_iff]
            exact iff_of_false (by tauto) c.hux_ne_yv
          · rw [he_yv.mem_edgeCut_iff]
            exact iff_of_true (Or.inl ⟨hyT, hvT⟩) rfl
          · exact iff_of_false (c.not_mem_edgeCut_of_DIntEdge hInt hD_T)
              (fun h ↦ by subst h; exact c.he_yv_not_DIntEdge hInt)
        · have hf_yv : f ≠ e_yv := fun h ↦ hmem (h ▸ c.he_yv_mem_DEdge)
          have hf_ux : f ≠ e := fun h ↦ hmem (h ▸ c.he_ux_mem_DEdge)
          rw [Graph.mem_edgeCut_iff]
          refine iff_of_false ?_ hf_yv
          rintro ⟨a, b, hab, haT, hbT⟩
          have hlink' : c.contract.IsLink f a b := Or.inr ⟨hmem, hab⟩
          have hfcut : f ∈ c.contract.edgeCut S :=
            Graph.mem_edgeCut_iff.mpr ⟨a, b, hlink', (hmem_of_V' hlink'.left_mem).mp haT,
              mt (hmem_of_V' hlink'.right_mem).mpr hbT⟩
          rw [hcutS, Set.mem_singleton_iff] at hfcut
          exact hf_ux hfcut
      exact (isBridgeless_def G).mp hbr e_yv (Graph.isEdgeCut_iff.mpr ⟨T, hcutT⟩)
    · obtain ⟨S, hcutS⟩ := Graph.isEdgeCut_iff.mp hbe.isEdgeCut_singleton
      have huv_iff : u ∈ S ↔ v ∈ S := by
        have hnot : e_ux ∉ c.contract.edgeCut S := by
          rw [hcutS, Set.mem_singleton_iff]
          exact fun h ↦ heux h.symm
        rw [c.contract_isLink_new.mem_edgeCut_iff] at hnot
        tauto
      let T : Set α := if u ∈ S then (S ∩ V(c.contract)) ∪ c.DVert else S ∩ V(c.contract)
      have hcutT : G.edgeCut T = {e} := (hlift S huv_iff).trans hcutS
      exact (isBridgeless_def G).mp hbr e (Graph.isEdgeCut_iff.mpr ⟨T, hcutT⟩)
  have hlt : V(c.contract).ncard < V(G).ncard :=
    Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ (hsub he_xp.left_mem).2 (Or.inl rfl)⟩
      (Set.toFinite V(G))
  exact Or.inr ⟨c.contract, e_ux, u, v, c.contract_isLink_new, hfinV', hfinE',
    c.contract_simple, hG'conn, c.contract_isCubic hcubic, hG'br, c.contract_isClawFree hcf,
    hlt, c.diamondReplace_contract_iso⟩

end Papers.arxiv_2609_28118
