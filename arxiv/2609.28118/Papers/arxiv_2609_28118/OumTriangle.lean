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
# Diamond-Free Triangle Contraction for Claw-Free Cubic Graphs

This module proves under standard Lean axioms that every finite connected simple bridgeless
claw-free cubic graph without a diamond (two distinct triangles sharing an edge) is isomorphic to
the triangle expansion `G₀^\triangle` of a finite connected loopless bridgeless cubic multigraph
`G₀`, obtained by contracting each vertex-disjoint triangle of `G` into a single vertex.

## Main declarations

* `Papers.arxiv_2609_28118.diamond_free_iso_triangleExpansion`: base case of Oum's structural
  classification showing that every diamond-free finite connected simple bridgeless claw-free cubic
  graph is isomorphic to `triangleExpansion G₀` for a finite connected loopless bridgeless cubic
  multigraph `G₀`.

## Source correspondence

Supports the triangle-expansion base case of Oum's structural characterization of connected
bridgeless claw-free cubic graphs in Section 2 (`Manuscript.tex:352-416`) of `arXiv:2609.28118`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace Papers.arxiv_2609_28118

section Helpers

variable {α : Type u} {β : Type v}

/-- Two vertices `x, y ∈ V(G)` belong to the same triangle when `x = y` or they share a common
neighbor while being adjacent. -/
private def SameTri (G : Graph α β) (x y : α) : Prop :=
  x ∈ V(G) ∧ y ∈ V(G) ∧ (x = y ∨ (G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z))

/-- An edge `e` is a triangle edge if its endpoints belong to the same triangle. -/
private def IsTriEdge (G : Graph α β) (e : β) : Prop :=
  ∃ x y, G.IsLink e x y ∧ SameTri G x y

private theorem sameTri_refl {G : Graph α β} {x : α} (hx : x ∈ V(G)) : SameTri G x x :=
  ⟨hx, hx, Or.inl rfl⟩

private theorem sameTri_symm {G : Graph α β} {x y : α} (h : SameTri G x y) : SameTri G y x := by
  rcases h with ⟨hx, hy, rfl | ⟨hxy, z, hxz, hyz⟩⟩
  · exact ⟨hx, hy, Or.inl rfl⟩
  · exact ⟨hy, hx, Or.inr ⟨hxy.symm, z, hyz, hxz⟩⟩

private theorem isLink_of_inc_ne {G : Graph α β} {e : β} {x y : α}
    (hx : G.Inc e x) (hy : G.Inc e y) (hne : x ≠ y) : G.IsLink e x y := by
  obtain ⟨u, hxu⟩ := hx
  obtain ⟨v, hyv⟩ := hy
  rcases hxu.left_eq_or_eq hyv with hxy | hxv
  · exact absurd hxy hne
  · exact (hxv ▸ hyv).symm

private theorem sameTri_of_isTriEdge_isLink {G : Graph α β} {e : β} {x y : α}
    (htri : IsTriEdge G e) (hxy : G.IsLink e x y) : SameTri G x y := by
  obtain ⟨u, v, huv, hsame⟩ := htri
  rcases hxy.left_eq_or_eq huv with rfl | rfl
  · have hyv : y = v := hxy.right_unique huv
    exact hyv ▸ hsame
  · have hyu : y = u := hxy.right_unique huv.symm
    exact hyu ▸ sameTri_symm hsame

/-- In a diamond-free finite simple cubic graph, a triangle at `x` is uniquely determined. -/
private theorem unique_triangle_at {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G)
    (hnodiam : ∀ x p q y, G.Adj x p → G.Adj x q → G.Adj p q → G.Adj y p → G.Adj y q → x = y)
    {x p q a b : α} (hxp : G.Adj x p) (hxq : G.Adj x q) (hpq : G.Adj p q)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hab : G.Adj a b) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  obtain ⟨ep, hep⟩ := hxp
  obtain ⟨eq, heq⟩ := hxq
  obtain ⟨r, er, her, hrp, hrq, _, hinc⟩ := exists_third_neighbor hcubic hep heq hpq.ne
  have ha := adj_eq_of_incidenceSet_eq_three hep heq her hinc hxa
  have hb := adj_eq_of_incidenceSet_eq_three hep heq her hinc hxb
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab
  · exact absurd rfl hab.ne
  · exact Or.inl ⟨ha, hb⟩
  · exact absurd (hnodiam q x p r heq.adj.symm hpq.symm hep.adj her.adj.symm hab.symm) hrq.symm
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd rfl hab.ne
  · exact absurd (hnodiam p x q r hep.adj.symm hpq heq.adj her.adj.symm hab.symm) hrp.symm
  · exact absurd (hnodiam q x p r heq.adj.symm hpq.symm hep.adj her.adj.symm hab) hrq.symm
  · exact absurd (hnodiam p x q r hep.adj.symm hpq heq.adj her.adj.symm hab) hrp.symm
  · exact absurd rfl hab.ne

/-- If `{x, p, q}` is a triangle in a diamond-free finite simple cubic graph, then the `SameTri`
class of `x` is exactly `{x, p, q}`. -/
private theorem sameTri_iff_mem_triangle {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G)
    (hnodiam : ∀ x p q y, G.Adj x p → G.Adj x q → G.Adj p q → G.Adj y p → G.Adj y q → x = y)
    {x p q y : α} (hxp : G.Adj x p) (hxq : G.Adj x q) (hpq : G.Adj p q) :
    SameTri G x y ↔ y = x ∨ y = p ∨ y = q := by
  constructor
  · rintro ⟨_, _, rfl | ⟨hxy, z, hxz, hyz⟩⟩
    · exact Or.inl rfl
    · rcases unique_triangle_at hcubic hnodiam hxp hxq hpq hxy hxz hyz with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact sameTri_refl hxp.left_mem
    · exact ⟨hxp.left_mem, hxp.right_mem, Or.inr ⟨hxp, q, hxq, hpq⟩⟩
    · exact ⟨hxq.left_mem, hxq.right_mem, Or.inr ⟨hxq, p, hxp, hpq.symm⟩⟩

private theorem sameTri_trans {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) (hcf : IsClawFree G)
    (hnodiam : ∀ x p q y, G.Adj x p → G.Adj x q → G.Adj p q → G.Adj y p → G.Adj y q → x = y)
    {x y z : α} (hxy : SameTri G x y) (hyz : SameTri G y z) : SameTri G x z := by
  obtain ⟨p, q, hyp, hyq, hpq⟩ := exists_triangle_at hcubic hcf hxy.2.1
  have hx := (sameTri_iff_mem_triangle hcubic hnodiam hyp hyq hpq).mp (sameTri_symm hxy)
  have hz := (sameTri_iff_mem_triangle hcubic hnodiam hyp hyq hpq).mp hyz
  rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  · exact sameTri_refl hyp.left_mem
  · exact ⟨hyp.left_mem, hyp.right_mem, Or.inr ⟨hyp, q, hyq, hpq⟩⟩
  · exact ⟨hyq.left_mem, hyq.right_mem, Or.inr ⟨hyq, p, hyp, hpq.symm⟩⟩
  · exact ⟨hyp.right_mem, hyp.left_mem, Or.inr ⟨hyp.symm, q, hpq, hyq⟩⟩
  · exact sameTri_refl hyp.right_mem
  · exact ⟨hpq.left_mem, hpq.right_mem, Or.inr ⟨hpq, y, hyp.symm, hyq.symm⟩⟩
  · exact ⟨hyq.right_mem, hyq.left_mem, Or.inr ⟨hyq.symm, p, hpq.symm, hyp⟩⟩
  · exact ⟨hpq.right_mem, hpq.left_mem, Or.inr ⟨hpq.symm, y, hyq.symm, hyp.symm⟩⟩
  · exact sameTri_refl hyq.right_mem

private theorem existsUnique_extEdge {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) (hcf : IsClawFree G)
    (hnodiam : ∀ x p q y, G.Adj x p → G.Adj x q → G.Adj p q → G.Adj y p → G.Adj y q → x = y)
    {x : α} (hx : x ∈ V(G)) :
    ∃! e, G.Inc e x ∧ ¬ IsTriEdge G e := by
  obtain ⟨p, q, hxp, hxq, hpq⟩ := exists_triangle_at hcubic hcf hx
  obtain ⟨ep, hep⟩ := hxp
  obtain ⟨eq, heq⟩ := hxq
  obtain ⟨r, er, her, hrp, hrq, hrx, hinc⟩ := exists_third_neighbor hcubic hep heq hpq.ne
  have htri_p : IsTriEdge G ep :=
    ⟨x, p, hep, (sameTri_iff_mem_triangle hcubic hnodiam hep.adj heq.adj hpq).mpr
      (Or.inr (Or.inl rfl))⟩
  have htri_q : IsTriEdge G eq :=
    ⟨x, q, heq, (sameTri_iff_mem_triangle hcubic hnodiam hep.adj heq.adj hpq).mpr
      (Or.inr (Or.inr rfl))⟩
  have hnot_r : ¬ IsTriEdge G er := by
    intro htri
    have hsame := sameTri_of_isTriEdge_isLink htri her
    rcases (sameTri_iff_mem_triangle hcubic hnodiam hep.adj heq.adj hpq).mp hsame with
      h | h | h
    · exact hrx h
    · exact hrp h
    · exact hrq h
  refine ⟨er, ⟨her.inc_left, hnot_r⟩, fun e ⟨he_inc, he_not⟩ ↦ ?_⟩
  have hmem : e ∈ G.incidenceSet x := he_inc
  rw [hinc] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact absurd htri_p he_not
  · exact absurd htri_q he_not
  · rfl

private def triClass (G : Graph α β) (x : α) : Set α :=
  {y | SameTri G x y}

private noncomputable def setRep (s : Set α) (hs : s.Nonempty) : α :=
  hs.choose

private theorem setRep_mem {s : Set α} (hs : s.Nonempty) : setRep s hs ∈ s :=
  hs.choose_spec

private theorem setRep_congr {s t : Set α} (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) :
    setRep s hs = setRep t ht := by
  subst h; rfl

private noncomputable def triRep (G : Graph α β) (x : α) (hx : x ∈ V(G)) : α :=
  setRep (triClass G x) ⟨x, sameTri_refl hx⟩

private theorem triRep_sameTri {G : Graph α β} {x : α} (hx : x ∈ V(G)) :
    SameTri G x (triRep G x hx) :=
  setRep_mem (s := triClass G x) ⟨x, sameTri_refl hx⟩

private theorem triRep_mem {G : Graph α β} {x : α} (hx : x ∈ V(G)) :
    triRep G x hx ∈ V(G) :=
  (triRep_sameTri hx).2.1

private theorem triClass_eq_of_sameTri {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) (hcf : IsClawFree G)
    (hnodiam : ∀ x p q y, G.Adj x p → G.Adj x q → G.Adj p q → G.Adj y p → G.Adj y q → x = y)
    {x y : α} (hxy : SameTri G x y) : triClass G x = triClass G y := by
  ext z
  exact ⟨fun hxz ↦ sameTri_trans hcubic hcf hnodiam (sameTri_symm hxy) hxz,
    fun hyz ↦ sameTri_trans hcubic hcf hnodiam hxy hyz⟩

private theorem triRep_eq_of_sameTri {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) (hcf : IsClawFree G)
    (hnodiam : ∀ x p q y, G.Adj x p → G.Adj x q → G.Adj p q → G.Adj y p → G.Adj y q → x = y)
    {x y : α} (hxy : SameTri G x y) : triRep G x hxy.1 = triRep G y hxy.2.1 :=
  setRep_congr _ _ (triClass_eq_of_sameTri hcubic hcf hnodiam hxy)

private theorem triRep_idem {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) (hcf : IsClawFree G)
    (hnodiam : ∀ x p q y, G.Adj x p → G.Adj x q → G.Adj p q → G.Adj y p → G.Adj y q → x = y)
    {x : α} (hx : x ∈ V(G)) : triRep G (triRep G x hx) (triRep_mem hx) = triRep G x hx :=
  (triRep_eq_of_sameTri hcubic hcf hnodiam (triRep_sameTri hx)).symm

private noncomputable def contractGraph (G : Graph α β) [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) (hcf : IsClawFree G)
    (hnodiam : ∀ x p q y, G.Adj x p → G.Adj x q → G.Adj p q → G.Adj y p → G.Adj y q → x = y) :
    Graph α β where
  vertexSet := {a : α | ∃ (x : α) (hx : x ∈ V(G)), a = triRep G x hx}
  IsLink e a b :=
    a ∈ {c : α | ∃ (x : α) (hx : x ∈ V(G)), c = triRep G x hx} ∧
    b ∈ {c : α | ∃ (x : α) (hx : x ∈ V(G)), c = triRep G x hx} ∧
    ¬ IsTriEdge G e ∧
    ∃ x y, SameTri G a x ∧ SameTri G b y ∧ G.IsLink e x y
  isLink_symm := by
    intro e _
    refine ⟨fun a b ⟨ha, hb, hnt, x, y, hax, hby, hxy⟩ ↦
      ⟨hb, ha, hnt, y, x, hby, hax, hxy.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e a b c d ⟨ha, _, _, x, y, hax, _, hxy⟩ ⟨hc, hd, _, z, w, hcz, hdw, hzw⟩
    have hrep : ∀ {u v : α},
        u ∈ {r : α | ∃ (p : α) (hp : p ∈ V(G)), r = triRep G p hp} →
        v ∈ {r : α | ∃ (p : α) (hp : p ∈ V(G)), r = triRep G p hp} →
        SameTri G u v → u = v := by
      rintro u v ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ huv
      calc triRep G p hp = triRep G (triRep G p hp) (triRep_mem hp) :=
            (triRep_idem hcubic hcf hnodiam hp).symm
        _ = triRep G (triRep G q hq) (triRep_mem hq) :=
            triRep_eq_of_sameTri hcubic hcf hnodiam huv
        _ = triRep G q hq := triRep_idem hcubic hcf hnodiam hq
    rcases hxy.left_eq_or_eq hzw with rfl | rfl
    · exact Or.inl (hrep ha hc (sameTri_trans hcubic hcf hnodiam hax (sameTri_symm hcz)))
    · exact Or.inr (hrep ha hd (sameTri_trans hcubic hcf hnodiam hax (sameTri_symm hdw)))
  left_mem_of_isLink := fun _ _ _ h ↦ h.1

end Helpers

/-- Every finite connected simple bridgeless claw-free cubic graph without a diamond (two
distinct triangles sharing an edge) is isomorphic to the triangle expansion `G₀^\triangle` of a
finite connected loopless bridgeless cubic multigraph `G₀`. -/
theorem diamond_free_iso_triangleExpansion {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Simple]
    (hconn : G.Connected) (hcubic : IsCubic G) (hbr : IsBridgeless G) (hcf : IsClawFree G)
    (hnodiam : ∀ x p q y, G.Adj x p → G.Adj x q → G.Adj p q → G.Adj y p → G.Adj y q → x = y) :
    ∃ (G₀ : Graph α β),
      Finite V(G₀) ∧ Finite E(G₀) ∧ G₀.Loopless ∧
      G₀.Connected ∧ IsCubic G₀ ∧ IsBridgeless G₀ ∧
      Nonempty ((triangleExpansion G₀).Iso G) := by
  classical
  let G₀ := contractGraph G hcubic hcf hnodiam
  have hV₀_sub : V(G₀) ⊆ V(G) := by
    rintro a ⟨x, hx, rfl⟩
    exact triRep_mem hx
  have hE₀_sub : E(G₀) ⊆ E(G) := by
    rintro e ⟨a, b, _, _, _, x, y, _, _, hxy⟩
    exact hxy.edge_mem
  have hfinV₀ : Finite V(G₀) := Set.Finite.to_subtype ((Set.toFinite V(G)).subset hV₀_sub)
  have hfinE₀ : Finite E(G₀) := Set.Finite.to_subtype ((Set.toFinite E(G)).subset hE₀_sub)
  have hrep_of_mem : ∀ {a : α} (ha : a ∈ V(G₀)), triRep G a (hV₀_sub ha) = a := by
    rintro a ⟨x, hx, rfl⟩
    exact triRep_idem hcubic hcf hnodiam hx
  have hmem_of_rep : ∀ {x : α} (hx : x ∈ V(G)), triRep G x hx ∈ V(G₀) := fun {x} hx ↦
    ⟨x, hx, rfl⟩
  have heq_of_sameTri_V₀ : ∀ {a b : α}, a ∈ V(G₀) → b ∈ V(G₀) → SameTri G a b → a = b := by
    intro a b ha hb hab
    rw [← hrep_of_mem ha, ← hrep_of_mem hb]
    exact triRep_eq_of_sameTri hcubic hcf hnodiam hab
  have hloopless : G₀.Loopless := ⟨fun e a h ↦ by
    rw [← Graph.isLink_self_iff] at h
    rcases h with ⟨_, _, hnt, x, y, hax, hay, hxy⟩
    exact hnt ⟨x, y, hxy, sameTri_trans hcubic hcf hnodiam (sameTri_symm hax) hay⟩⟩
  have hG₀_isLink_of_G : ∀ {e x y} (hxy : G.IsLink e x y), ¬ IsTriEdge G e →
      G₀.IsLink e (triRep G x hxy.left_mem) (triRep G y hxy.right_mem) := by
    intro e x y hxy hnt
    exact ⟨hmem_of_rep hxy.left_mem, hmem_of_rep hxy.right_mem, hnt, x, y,
      sameTri_symm (triRep_sameTri hxy.left_mem), sameTri_symm (triRep_sameTri hxy.right_mem), hxy⟩
  have hex_ext : ∀ {x : α}, x ∈ V(G) → ∃! e, G.Inc e x ∧ ¬ IsTriEdge G e :=
    fun hx ↦ existsUnique_extEdge hcubic hcf hnodiam hx
  let extEdge : ∀ {x : α}, x ∈ V(G) → β := fun hx ↦ (hex_ext hx).exists.choose
  have hext_inc : ∀ {x : α} (hx : x ∈ V(G)), G.Inc (extEdge hx) x :=
    fun hx ↦ (hex_ext hx).exists.choose_spec.1
  have hext_nt : ∀ {x : α} (hx : x ∈ V(G)), ¬ IsTriEdge G (extEdge hx) :=
    fun hx ↦ (hex_ext hx).exists.choose_spec.2
  have hext_uniq : ∀ {x : α} (hx : x ∈ V(G)) {e : β},
      G.Inc e x → ¬ IsTriEdge G e → e = extEdge hx := by
    intro x hx e he_inc he_nt
    exact (hex_ext hx).unique ⟨he_inc, he_nt⟩ ⟨hext_inc hx, hext_nt hx⟩
  have hext_ne_of_sameTri : ∀ {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)),
      SameTri G x y → x ≠ y → extEdge hx ≠ extEdge hy := by
    intro x y hx hy hsame hne heq
    have hlink : G.IsLink (extEdge hx) x y :=
      isLink_of_inc_ne (hext_inc hx) (heq ▸ hext_inc hy) hne
    exact hext_nt hx ⟨x, y, hlink, hsame⟩
  have hcubic₀ : IsCubic G₀ := by
    rw [isCubic_def]
    intro a ha
    rw [Graph.degree_eq_ncard_add_ncard_of_finite, Graph.loopSet_eq_empty, Set.ncard_empty,
      add_zero]
    have haG : a ∈ V(G) := hV₀_sub ha
    obtain ⟨p, q, hap, haq, hpq⟩ := exists_triangle_at hcubic hcf haG
    have hpG : p ∈ V(G) := hap.right_mem
    have hqG : q ∈ V(G) := haq.right_mem
    have hsame_p : SameTri G a p :=
      (sameTri_iff_mem_triangle hcubic hnodiam hap haq hpq).mpr (Or.inr (Or.inl rfl))
    have hsame_q : SameTri G a q :=
      (sameTri_iff_mem_triangle hcubic hnodiam hap haq hpq).mpr (Or.inr (Or.inr rfl))
    have hsame_pq : SameTri G p q :=
      sameTri_trans hcubic hcf hnodiam (sameTri_symm hsame_p) hsame_q
    have h12 : extEdge haG ≠ extEdge hpG := hext_ne_of_sameTri haG hpG hsame_p hap.ne
    have h13 : extEdge haG ≠ extEdge hqG := hext_ne_of_sameTri haG hqG hsame_q haq.ne
    have h23 : extEdge hpG ≠ extEdge hqG := hext_ne_of_sameTri hpG hqG hsame_pq hpq.ne
    have hinc_eq : G₀.incidenceSet a = {extEdge haG, extEdge hpG, extEdge hqG} := by
      ext e
      simp only [Graph.mem_incidenceSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨b, _, _, hnt, x, y, hax, _, hxy⟩
        rcases (sameTri_iff_mem_triangle hcubic hnodiam hap haq hpq).mp hax with rfl | rfl | rfl
        · exact Or.inl (hext_uniq haG hxy.inc_left hnt)
        · exact Or.inr (Or.inl (hext_uniq hpG hxy.inc_left hnt))
        · exact Or.inr (Or.inr (hext_uniq hqG hxy.inc_left hnt))
      · rintro (rfl | rfl | rfl)
        · obtain ⟨y, hlink⟩ := hext_inc haG
          refine ⟨triRep G y hlink.right_mem, ?_⟩
          have h := hG₀_isLink_of_G hlink (hext_nt haG)
          rwa [hrep_of_mem ha] at h
        · obtain ⟨y, hlink⟩ := hext_inc hpG
          refine ⟨triRep G y hlink.right_mem, ?_⟩
          have h := hG₀_isLink_of_G hlink (hext_nt hpG)
          have hrep_p : triRep G p hpG = a :=
            (triRep_eq_of_sameTri hcubic hcf hnodiam hsame_p).symm.trans (hrep_of_mem ha)
          rwa [hrep_p] at h
        · obtain ⟨y, hlink⟩ := hext_inc hqG
          refine ⟨triRep G y hlink.right_mem, ?_⟩
          have h := hG₀_isLink_of_G hlink (hext_nt hqG)
          have hrep_q : triRep G q hqG = a :=
            (triRep_eq_of_sameTri hcubic hcf hnodiam hsame_q).symm.trans (hrep_of_mem ha)
          rwa [hrep_q] at h
    rw [hinc_eq]
    have hnot : extEdge haG ∉ ({extEdge hpG, extEdge hqG} : Set β) := by simp [h12, h13]
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_pair h23]
  have hedgeCut_eq : ∀ S : Set α,
      G.edgeCut {x | ∃ hx : x ∈ V(G), triRep G x hx ∈ S} = G₀.edgeCut S := by
    intro S
    ext e
    simp only [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨x, y, hxy, ⟨hx, hxS⟩, hyT⟩
      have hy : y ∈ V(G) := hxy.right_mem
      have hyS : triRep G y hy ∉ S := fun h ↦ hyT ⟨hy, h⟩
      have hnt : ¬ IsTriEdge G e := by
        intro htri
        have hsame := sameTri_of_isTriEdge_isLink htri hxy
        exact hyS (triRep_eq_of_sameTri hcubic hcf hnodiam hsame ▸ hxS)
      exact ⟨triRep G x hx, triRep G y hy, hG₀_isLink_of_G hxy hnt, hxS, hyS⟩
    · rintro ⟨a, b, ⟨ha, hb, _, x, y, hax, hby, hxy⟩, haS, hbS⟩
      have hx_rep : triRep G x hxy.left_mem = a :=
        (triRep_eq_of_sameTri hcubic hcf hnodiam hax).symm.trans (hrep_of_mem ha)
      have hy_rep : triRep G y hxy.right_mem = b :=
        (triRep_eq_of_sameTri hcubic hcf hnodiam hby).symm.trans (hrep_of_mem hb)
      refine ⟨x, y, hxy, ⟨hxy.left_mem, hx_rep ▸ haS⟩, fun ⟨_, hyS⟩ ↦ hbS (hy_rep ▸ hyS)⟩
  have hconn₀ : G₀.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    refine ⟨⟨triRep G x₀ hx₀, hmem_of_rep hx₀⟩, fun a b ha hb ↦ ?_⟩
    let S : Set α := {z | G₀.Reachable a z}
    have hcutT : G.edgeCut {x | ∃ hx : x ∈ V(G), triRep G x hx ∈ S} = ∅ :=
      (hedgeCut_eq S).trans (Graph.edgeCut_setOf_reachable G₀ a)
    have haS : a ∈ S := (Graph.reachable_self_iff (G := G₀)).mpr ha
    have haT : a ∈ {x | ∃ hx : x ∈ V(G), triRep G x hx ∈ S} :=
      ⟨hV₀_sub ha, (hrep_of_mem ha).symm ▸ haS⟩
    have hbT := (hconn.reachable (hV₀_sub ha) (hV₀_sub hb)).mem_of_edgeCut_eq_empty hcutT haT
    rcases hbT with ⟨_, hbS⟩
    rwa [hrep_of_mem hb] at hbS
  have hbr₀ : IsBridgeless G₀ := by
    rw [isBridgeless_def]
    intro e hbe
    obtain ⟨S, hcutS⟩ := Graph.isEdgeCut_iff.mp hbe.isEdgeCut_singleton
    exact (isBridgeless_def G).mp hbr e
      (Graph.isEdgeCut_iff.mpr ⟨{x | ∃ hx : x ∈ V(G), triRep G x hx ∈ S},
        (hedgeCut_eq S).trans hcutS⟩)
  have hiso : Nonempty ((triangleExpansion G₀).Iso G) := by
    have hnt_of_E₀ : ∀ {e : β}, e ∈ E(G₀) → ¬ IsTriEdge G e := by
      rintro e ⟨_, _, _, _, hnt, _⟩
      exact hnt
    have hflag_ex : ∀ v : TriangleVertex G₀,
        ∃! x, SameTri G v.1.1.1 x ∧ G.Inc v.1.2.1 x := by
      intro ⟨⟨a, e⟩, hinc⟩
      obtain ⟨b, _, _, hnt, x, y, hax, _, hxy⟩ := hinc
      refine ⟨x, ⟨hax, hxy.inc_left⟩, fun z ⟨haz, hze⟩ ↦ ?_⟩
      by_contra hne
      have hlink : G.IsLink e.1 z x := isLink_of_inc_ne hze hxy.inc_left hne
      have hsame : SameTri G z x :=
        sameTri_trans hcubic hcf hnodiam (sameTri_symm haz) hax
      exact hnt ⟨z, x, hlink, hsame⟩
    let toV : V(triangleExpansion G₀) → V(G) := fun v ↦
      ⟨(hflag_ex v.1).exists.choose, (hflag_ex v.1).exists.choose_spec.1.2.1⟩
    have htoV_same : ∀ v : V(triangleExpansion G₀), SameTri G v.1.1.1.1 (toV v).1 :=
      fun v ↦ (hflag_ex v.1).exists.choose_spec.1
    have htoV_inc : ∀ v : V(triangleExpansion G₀), G.Inc v.1.1.2.1 (toV v).1 :=
      fun v ↦ (hflag_ex v.1).exists.choose_spec.2
    let invV : V(G) → V(triangleExpansion G₀) := fun x ↦
      let hlink_ex := hext_inc x.2
      have hG₀_inc : G₀.Inc (extEdge x.2) (triRep G x.1 x.2) := by
        obtain ⟨y, hxy⟩ := hlink_ex
        exact ⟨triRep G y hxy.right_mem, hG₀_isLink_of_G hxy (hext_nt x.2)⟩
      ⟨⟨(⟨triRep G x.1 x.2, hmem_of_rep x.2⟩, ⟨extEdge x.2, hG₀_inc.edge_mem⟩), hG₀_inc⟩,
        by rw [vertexSet_triangleExpansion]; trivial⟩
    let vEquiv : V(triangleExpansion G₀) ≃ V(G) :=
      { toFun := toV
        invFun := invV
        left_inv := fun v ↦ by
          apply Subtype.ext; apply Subtype.ext
          have ha_eq : triRep G (toV v).1 (toV v).2 = v.1.1.1.1 :=
            (triRep_eq_of_sameTri hcubic hcf hnodiam (htoV_same v)).symm.trans
              (hrep_of_mem v.1.1.1.2)
          have he_eq : extEdge (toV v).2 = v.1.1.2.1 :=
            (hext_uniq (toV v).2 (htoV_inc v) (hnt_of_E₀ v.1.1.2.2)).symm
          exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext he_eq)
        right_inv := fun x ↦ by
          apply Subtype.ext
          exact (hflag_ex (invV x).1).unique ⟨htoV_same (invV x), htoV_inc (invV x)⟩
            ⟨sameTri_symm (triRep_sameTri x.2), hext_inc x.2⟩ }
    have hadj : ∀ u v : V(triangleExpansion G₀),
        (triangleExpansion G₀).Adj u.1 v.1 ↔ G.Adj (vEquiv u).1 (vEquiv v).1 := by
      intro u v
      set x := (vEquiv u).1
      set y := (vEquiv v).1
      have hux : SameTri G u.1.1.1.1 x := htoV_same u
      have hvy : SameTri G v.1.1.1.1 y := htoV_same v
      have hinc_u : G.Inc u.1.1.2.1 x := htoV_inc u
      have hinc_v : G.Inc v.1.1.2.1 y := htoV_inc v
      have hnt_u : ¬ IsTriEdge G u.1.1.2.1 := hnt_of_E₀ u.1.1.2.2
      have hnt_v : ¬ IsTriEdge G v.1.1.2.1 := hnt_of_E₀ v.1.1.2.2
      constructor
      · rintro ⟨E, hE⟩
        cases E with
        | inl e₀ =>
          rw [triangleExpansion_isLink_inl] at hE
          rcases hE with ⟨hu_e, hv_e, hlink₀⟩
          have hab_ne : u.1.1.1.1 ≠ v.1.1.1.1 := hlink₀.ne
          have hxy_ne : x ≠ y := by
            intro hxy_eq
            exact hab_ne (heq_of_sameTri_V₀ u.1.1.1.2 v.1.1.1.2
              (sameTri_trans hcubic hcf hnodiam hux (sameTri_symm (hxy_eq ▸ hvy))))
          have hinc_x : G.Inc e₀.1 x := hu_e ▸ hinc_u
          have hinc_y : G.Inc e₀.1 y := hv_e ▸ hinc_v
          exact (isLink_of_inc_ne hinc_x hinc_y hxy_ne).adj
        | inr p =>
          rcases p with ⟨w, s⟩
          rw [triangleExpansion_isLink_inr] at hE
          rcases hE with ⟨hu_w, hv_w, hef_ne, _⟩
          have hab : u.1.1.1.1 = v.1.1.1.1 := congrArg Subtype.val (hu_w.trans hv_w.symm)
          have hsame : SameTri G x y :=
            sameTri_trans hcubic hcf hnodiam (sameTri_symm hux) (hab ▸ hvy)
          have hxy_ne : x ≠ y := by
            intro hxy_eq
            apply hef_ne
            apply Subtype.ext
            have hinc_v' : G.Inc v.1.1.2.1 x := hxy_eq ▸ hinc_v
            exact (hext_uniq (vEquiv u).2 hinc_u hnt_u).trans
              (hext_uniq (vEquiv u).2 hinc_v' hnt_v).symm
          rcases hsame.2.2 with h | ⟨hadj_xy, _⟩
          · exact absurd h hxy_ne
          · exact hadj_xy
      · rintro ⟨g, hg⟩
        by_cases hsame : SameTri G x y
        · have hab_val : u.1.1.1.1 = v.1.1.1.1 :=
            heq_of_sameTri_V₀ u.1.1.1.2 v.1.1.1.2
              (sameTri_trans hcubic hcf hnodiam hux
                (sameTri_trans hcubic hcf hnodiam hsame (sameTri_symm hvy)))
          have hab : u.1.1.1 = v.1.1.1 := Subtype.ext hab_val
          have hef_ne : u.1.1.2 ≠ v.1.1.2 := by
            intro heq
            have hlink_e : G.IsLink u.1.1.2.1 x y :=
              isLink_of_inc_ne hinc_u (congrArg Subtype.val heq ▸ hinc_v) hg.ne
            exact hnt_u ⟨x, y, hlink_e, hsame⟩
          exact ⟨Sum.inr (u.1.1.1, s(u.1.1.2, v.1.1.2)),
            (triangleExpansion_isLink_inr G₀ _ _ _ _).mpr ⟨rfl, hab.symm, hef_ne, rfl⟩⟩
        · have hnt_g : ¬ IsTriEdge G g := fun htri ↦ hsame (sameTri_of_isTriEdge_isLink htri hg)
          have hgu : g = u.1.1.2.1 :=
            (hext_uniq (vEquiv u).2 hg.inc_left hnt_g).trans
              (hext_uniq (vEquiv u).2 hinc_u hnt_u).symm
          have hgv : g = v.1.1.2.1 :=
            (hext_uniq (vEquiv v).2 hg.inc_right hnt_g).trans
              (hext_uniq (vEquiv v).2 hinc_v hnt_v).symm
          have hev_eq : v.1.1.2 = u.1.1.2 := Subtype.ext (hgv.symm.trans hgu)
          have hlink₀ : G₀.IsLink u.1.1.2.1 u.1.1.1.1 v.1.1.1.1 :=
            ⟨u.1.1.1.2, v.1.1.1.2, hnt_u, x, y, hux, hvy, hgu ▸ hg⟩
          exact ⟨Sum.inl u.1.1.2,
            (triangleExpansion_isLink_inl G₀ _ _ _).mpr ⟨rfl, hev_eq, hlink₀⟩⟩
    obtain ⟨Φ, _⟩ := iso_of_simple_adj vEquiv hadj
    exact ⟨Φ⟩
  exact ⟨G₀, hfinV₀, hfinE₀, hloopless, hconn₀, hcubic₀, hbr₀, hiso⟩

end Papers.arxiv_2609_28118
