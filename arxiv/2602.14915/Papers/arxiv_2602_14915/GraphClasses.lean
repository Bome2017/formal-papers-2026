module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card

/-!
# Line, multi-line, quasi-line, and claw-free graph classes

This module formalizes the four hereditary graph classes from Section 2 of arXiv:2602.14915:

* `IsLineGraph G`: `G` is isomorphic to `H.lineGraph` for some simple graph `H`.
* `IsMultiLineGraph G`: `G` is isomorphic to `H.lineGraph` for some loopless multigraph `H`.
* `IsQuasiLine G`: for every vertex `v`, the neighbourhood `G.neighborSet v` is partitioned into
  two cliques.
* `IsClawFree G`: `G` contains no induced `K_{1,3}` (no vertex has three pairwise nonadjacent
  neighbours).

We prove the strict inclusion chain
`{line} ⊂ {line of multigraph} ⊂ {quasi-line} ⊂ {claw-free}`
with explicit finite separating witnesses (`doubleK4Graph`, `circulantC7Sq`, `wheel5Graph`),
and prove that all four classes are hereditary (closed under induced subgraphs).
-/

public section

open SimpleGraph Combinatorics

namespace Papers.arxiv_2602_14915

section Definitions

universe u

/-- A simple graph `G` is a **line graph** if it is isomorphic to the line graph `L(H)` of some
simple graph `H`. -/
@[expose] def IsLineGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (H : SimpleGraph W), Nonempty (G ≃g H.lineGraph)

/-- A simple graph `G` is a **line graph of a multigraph** if it is isomorphic to the line graph
`L(H)` of some loopless multigraph `H` (parallel edges allowed, no self-loops). -/
@[expose] def IsMultiLineGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (E : Type u) (H : Multigraph W E),
    H.IsLoopless ∧ Nonempty (G ≃g H.lineGraph)

/-- A simple graph `G` is **quasi-line** if, for every vertex `v`, the neighbourhood of `v` can be
partitioned into two disjoint sets, each inducing a clique. -/
@[expose] def IsQuasiLine {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ C₁ C₂ : Set V,
    Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = G.neighborSet v ∧ G.IsClique C₁ ∧ G.IsClique C₂

/-- A simple graph `G` is **claw-free** if it does not contain `K_{1,3}` as an induced subgraph,
equivalently no vertex has three pairwise nonadjacent neighbours. -/
@[expose] def IsClawFree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∀ t : Finset V, (t : Set V) ⊆ G.neighborSet v → ¬ G.IsNIndepSet 3 t

/-- A simple graph `G` is a **subgraph of a line graph of maximum degree at most `d`** if there
exists a line graph `L` on the same vertex set with `G ≤ L` and every vertex having degree at most
`d` in `L`. -/
@[expose] def IsSubgraphOfLineGraphMaxDeg {V : Type u} [Fintype V] (G : SimpleGraph V)
    (d : ℕ) : Prop :=
  ∃ (L : SimpleGraph V) (_ : DecidableRel L.Adj),
    G ≤ L ∧ IsLineGraph L ∧ ∀ v : V, L.degree v ≤ d

end Definitions

/-! ### Helper lemma for `Sym2` -/

private theorem sym2_eq_mk_of_ne_mem {α : Type*} {e : Sym2 α} {u v : α} (huv : u ≠ v)
    (hu : u ∈ e) (hv : v ∈ e) : e = s(u, v) := by
  refine Sym2.ind (fun a b => ?_) e hu hv
  intro ha hb
  rw [Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl huv
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl huv

/-! ### Invariance under isomorphism and the inclusion chain -/

section Inclusions

universe u v

theorem IsLineGraph.of_iso {V : Type u} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : IsLineGraph H) : IsLineGraph G := by
  obtain ⟨U, K, ⟨φ⟩⟩ := hH
  exact ⟨U, K, ⟨e.trans φ⟩⟩

theorem IsMultiLineGraph.of_iso {V : Type u} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : IsMultiLineGraph H) : IsMultiLineGraph G := by
  obtain ⟨U, E, K, hloop, ⟨φ⟩⟩ := hH
  exact ⟨U, E, K, hloop, ⟨e.trans φ⟩⟩

theorem IsQuasiLine.of_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : IsQuasiLine H) : IsQuasiLine G := by
  intro x
  obtain ⟨C₁, C₂, hdisj, hunion, hC₁, hC₂⟩ := hH (e x)
  refine ⟨e ⁻¹' C₁, e ⁻¹' C₂, hdisj.preimage e, ?_, ?_, ?_⟩
  · ext y
    change y ∈ e ⁻¹' C₁ ∨ y ∈ e ⁻¹' C₂ ↔ G.Adj x y
    rw [Set.mem_preimage, Set.mem_preimage, ← Set.mem_union, hunion,
      SimpleGraph.mem_neighborSet, e.map_adj_iff]
  · intro a ha b hb hab
    exact e.map_adj_iff.1 (hC₁ ha hb (e.injective.ne hab))
  · intro a ha b hb hab
    exact e.map_adj_iff.1 (hC₂ ha hb (e.injective.ne hab))

/-- Every line graph is the line graph of a loopless multigraph. -/
theorem IsLineGraph.isMultiLineGraph {V : Type u} {G : SimpleGraph V} (h : IsLineGraph G) :
    IsMultiLineGraph G := by
  obtain ⟨W, H, ⟨φ⟩⟩ := h
  refine ⟨W, H.edgeSet, Multigraph.ofSimpleGraph H, Multigraph.ofSimpleGraph_isLoopless H, ?_⟩
  rw [Multigraph.lineGraph_ofSimpleGraph]
  exact ⟨φ⟩

/-- Every line graph of a loopless multigraph is quasi-line. -/
theorem IsMultiLineGraph.isQuasiLine {V : Type u} {G : SimpleGraph V} (h : IsMultiLineGraph G) :
    IsQuasiLine G := by
  obtain ⟨W, E, H, _, ⟨φ⟩⟩ := h
  refine IsQuasiLine.of_iso φ ?_
  intro e
  have hex : ∃ a b : W, H.ends e = s(a, b) :=
    Sym2.ind (fun a b => ⟨a, b, rfl⟩) (H.ends e)
  obtain ⟨a, b, hab⟩ := hex
  let C₁ : Set E := {f ∈ H.lineGraph.neighborSet e | a ∈ H.ends f}
  let C₂ : Set E := {f ∈ H.lineGraph.neighborSet e | a ∉ H.ends f}
  refine ⟨C₁, C₂, Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2, ?_, ?_, ?_⟩
  · ext f
    simp only [C₁, C₂, Set.mem_union, Set.mem_ofPred_eq]
    by_cases ha : a ∈ H.ends f <;> simp [ha]
  · intro f₁ hf₁ f₂ hf₂ hne
    exact H.lineGraph_adj.2 ⟨hne, a, hf₁.2, hf₂.2⟩
  · intro f₁ hf₁ f₂ hf₂ hne
    have hmem (f : E) (hf : f ∈ C₂) : b ∈ H.ends f := by
      obtain ⟨-, x, hxe, hxf⟩ := H.lineGraph_adj.1 hf.1
      rw [hab, Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact absurd hxf hf.2
      · exact hxf
    exact H.lineGraph_adj.2 ⟨hne, b, hmem f₁ hf₁, hmem f₂ hf₂⟩

/-- Every quasi-line graph is claw-free. -/
theorem IsQuasiLine.isClawFree {V : Type u} {G : SimpleGraph V} (h : IsQuasiLine G) :
    IsClawFree G := by
  intro v t ht ⟨hind, hcard⟩
  obtain ⟨C₁, C₂, -, hunion, hC₁, hC₂⟩ := h v
  have hsub (C : Set V) (hC : G.IsClique C) : (C ∩ (t : Set V)).Subsingleton := fun _ hx _ hy =>
    by_contra fun hxy => hind hx.2 hy.2 hxy (hC hx.1 hy.1 hxy)
  have hsub₁ := hsub C₁ hC₁
  have hsub₂ := hsub C₂ hC₂
  classical
  let s₁ := t.filter (fun x => x ∈ C₁)
  let s₂ := t.filter (fun x => x ∈ C₂)
  have h1 : s₁.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [s₁, Finset.mem_filter] at ha hb
    exact hsub₁ ⟨ha.2, ha.1⟩ ⟨hb.2, hb.1⟩
  have h2 : s₂.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [s₂, Finset.mem_filter] at ha hb
    exact hsub₂ ⟨ha.2, ha.1⟩ ⟨hb.2, hb.1⟩
  have hcov : t ⊆ s₁ ∪ s₂ := by
    intro x hx
    have hxv : x ∈ C₁ ∪ C₂ := hunion ▸ ht hx
    simp only [Finset.mem_union, s₁, s₂, Finset.mem_filter]
    rcases hxv with h₁ | h₂
    · exact Or.inl ⟨hx, h₁⟩
    · exact Or.inr ⟨hx, h₂⟩
  have hle : t.card ≤ s₁.card + s₂.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le s₁ s₂)
  omega

end Inclusions

/-! ### Hereditary property (closure under induced subgraphs) -/

section Hereditary

universe u

theorem IsLineGraph.hereditary {V : Type u} {G : SimpleGraph V} (hG : IsLineGraph G)
    (S : Set V) : IsLineGraph (G.induce S) := by
  obtain ⟨W, H, ⟨φ⟩⟩ := hG
  let E_S : Set (Sym2 W) := Subtype.val '' (φ '' S)
  let H' : SimpleGraph W := SimpleGraph.fromEdgeSet E_S
  have hle : H' ≤ H := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    obtain ⟨⟨e, he⟩, -, hval⟩ := huv.1
    rw [← SimpleGraph.mem_edgeSet, ← hval]
    exact he
  have hset : H'.edgeSet = E_S := by
    ext e
    refine Sym2.ind (fun u v => ?_) e
    simp only [H', SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      obtain ⟨a, -, hval⟩ := h
      have hne : ¬ s(u, v).IsDiag := by
        rw [← hval]
        exact H.not_isDiag_of_mem_edgeSet a.2
      exact Sym2.mk_isDiag_iff.not.mp hne
  let eEquiv : S ≃ H'.edgeSet :=
    { toFun := fun x => ⟨(φ x.1).1, by rw [hset]; exact ⟨φ x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      invFun := fun y =>
        ⟨φ.symm ⟨y.1, SimpleGraph.edgeSet_mono hle y.2⟩, by
          have hy : y.1 ∈ E_S := hset ▸ y.2
          obtain ⟨a, ⟨x, hx, hax⟩, hval⟩ := hy
          have ha : (⟨y.1, SimpleGraph.edgeSet_mono hle y.2⟩ : H.edgeSet) = φ x :=
            Subtype.ext (hval.symm.trans (congrArg Subtype.val hax.symm))
          rw [ha, RelIso.symm_apply_apply]
          exact hx⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  refine ⟨W, H', ⟨⟨eEquiv, ?_⟩⟩⟩
  intro x y
  change H'.lineGraph.Adj (eEquiv x) (eEquiv y) ↔ G.Adj x.1 y.1
  rw [SimpleGraph.lineGraph_adj_iff_exists, ← φ.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists]
  simp only [eEquiv, Equiv.coe_fn_mk, ne_eq, Subtype.mk.injEq]
  exact and_congr (not_congr Subtype.ext_iff.symm) Iff.rfl

theorem IsMultiLineGraph.hereditary {V : Type u} {G : SimpleGraph V} (hG : IsMultiLineGraph G)
    (S : Set V) : IsMultiLineGraph (G.induce S) := by
  obtain ⟨W, E, H, hloop, ⟨φ⟩⟩ := hG
  let H' : Multigraph W S := ⟨fun x => H.ends (φ x.1)⟩
  refine ⟨W, S, H', H'.isLoopless_iff.2 fun x =>
    H.isLoopless_iff.1 hloop (φ x.1), ⟨⟨Equiv.refl S, ?_⟩⟩⟩
  intro x y
  change H'.lineGraph.Adj x y ↔ G.Adj x.1 y.1
  rw [Multigraph.lineGraph_adj, ← φ.map_adj_iff, Multigraph.lineGraph_adj]
  simp only [H', ne_eq, φ.injective.eq_iff, Subtype.ext_iff]

theorem IsQuasiLine.hereditary {V : Type u} {G : SimpleGraph V} (hG : IsQuasiLine G)
    (S : Set V) : IsQuasiLine (G.induce S) := by
  intro x
  obtain ⟨C₁, C₂, hdisj, hunion, hC₁, hC₂⟩ := hG x.1
  refine ⟨Subtype.val ⁻¹' C₁, Subtype.val ⁻¹' C₂, hdisj.preimage Subtype.val, ?_, ?_, ?_⟩
  · ext y
    change y ∈ Subtype.val ⁻¹' C₁ ∨ y ∈ Subtype.val ⁻¹' C₂ ↔ G.Adj x.1 y.1
    rw [Set.mem_preimage, Set.mem_preimage, ← Set.mem_union, hunion, SimpleGraph.mem_neighborSet]
  · intro a ha b hb hab
    exact hC₁ ha hb (Subtype.coe_ne_coe.2 hab)
  · intro a ha b hb hab
    exact hC₂ ha hb (Subtype.coe_ne_coe.2 hab)

theorem IsClawFree.hereditary {V : Type u} {G : SimpleGraph V} (hG : IsClawFree G)
    (S : Set V) : IsClawFree (G.induce S) := by
  intro v t ht ⟨hind, hcard⟩
  refine hG v.1 (t.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ⟨?_, by simpa using hcard⟩
  · intro x hx
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ht hy
  · intro a ha b hb hab hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact hind hx hy (fun h => hab (congrArg Subtype.val h)) hadj

end Hereditary

/-! ### Strictness witnesses -/

section Strictness

/-- Witness 1 (`Fin 6`): two `K_4` cliques `{0, 1, 2, 3}` and `{2, 3, 4, 5}` intersecting in
`{2, 3}`. This is a line graph of a loopless multigraph, but not a line graph of any simple
graph. -/
@[expose] def doubleK4Graph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (2 ≤ u.val ∧ 2 ≤ v.val))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel doubleK4Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (2 ≤ u.val ∧ 2 ≤ v.val))))

/-- `doubleK4Graph` is the line graph of a loopless multigraph. -/
theorem isMultiLineGraph_doubleK4Graph : IsMultiLineGraph doubleK4Graph := by
  let ends : Fin 6 → Sym2 (Fin 6)
    | ⟨0, _⟩ => s(0, 2)
    | ⟨1, _⟩ => s(0, 3)
    | ⟨2, _⟩ => s(0, 1)
    | ⟨3, _⟩ => s(0, 1)
    | ⟨4, _⟩ => s(1, 4)
    | ⟨5, _⟩ => s(1, 5)
  let H : Multigraph (Fin 6) (Fin 6) := ⟨ends⟩
  refine ⟨Fin 6, Fin 6, H, ?_, ⟨⟨Equiv.refl (Fin 6), ?_⟩⟩⟩
  · rw [Multigraph.isLoopless_iff]
    intro e
    fin_cases e <;> simp [H, ends]
  · intro u v
    change H.lineGraph.Adj u v ↔ doubleK4Graph.Adj u v
    fin_cases u <;> fin_cases v <;> simp [H, ends, doubleK4Graph, Multigraph.lineGraph_adj]

/-- In the line graph of a simple graph, any four pairwise adjacent edges share a common vertex. -/
private theorem simple_lineGraph_K4_common_vertex {W : Type*} {H : SimpleGraph W}
    {e₀ e₁ e₂ e₃ : H.edgeSet}
    (h01 : H.lineGraph.Adj e₀ e₁) (h02 : H.lineGraph.Adj e₀ e₂) (h03 : H.lineGraph.Adj e₀ e₃)
    (h12 : H.lineGraph.Adj e₁ e₂) (h13 : H.lineGraph.Adj e₁ e₃) (h23 : H.lineGraph.Adj e₂ e₃) :
    ∃ x : W, x ∈ (e₀ : Sym2 W) ∧ x ∈ (e₁ : Sym2 W) ∧ x ∈ (e₂ : Sym2 W) ∧ x ∈ (e₃ : Sym2 W) := by
  have hex : ∃ u v : W, (e₀ : Sym2 W) = s(u, v) :=
    Sym2.ind (fun u v => ⟨u, v, rfl⟩) (e₀ : Sym2 W)
  obtain ⟨u, v, huv⟩ := hex
  have huv_ne : u ≠ v := by
    have hnd := H.not_isDiag_of_mem_edgeSet e₀.2
    rw [huv] at hnd
    exact Sym2.mk_isDiag_iff.not.mp hnd
  have hmem (e : H.edgeSet) (hadj : H.lineGraph.Adj e₀ e) :
      u ∈ (e : Sym2 W) ∨ v ∈ (e : Sym2 W) := by
    obtain ⟨-, x, hx₀, hxe⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hadj
    rw [huv, Sym2.mem_iff] at hx₀
    rcases hx₀ with rfl | rfl
    · exact Or.inl hxe
    · exact Or.inr hxe
  have hnot_both (e : H.edgeSet) (hadj : H.lineGraph.Adj e₀ e) :
      ¬ (u ∈ (e : Sym2 W) ∧ v ∈ (e : Sym2 W)) := by
    rintro ⟨hu, hv⟩
    exact hadj.1 (Subtype.ext (huv.trans (sym2_eq_mk_of_ne_mem huv_ne hu hv).symm))
  have he0u : u ∈ (e₀ : Sym2 W) := by rw [huv]; exact Sym2.mem_mk_left u v
  have he0v : v ∈ (e₀ : Sym2 W) := by rw [huv]; exact Sym2.mem_mk_right u v
  -- Helper: impossible to have two edges at `p` and one at `q` (with `{p, q} = {u, v}`)
  -- all pairwise adjacent.
  have himp {p q : W} (hpq : p ≠ q) (a b c : H.edgeSet)
      (hab : H.lineGraph.Adj a b) (hac : H.lineGraph.Adj a c) (hbc : H.lineGraph.Adj b c)
      (hap : p ∈ (a : Sym2 W)) (haq : q ∉ (a : Sym2 W))
      (hbp : p ∈ (b : Sym2 W)) (hbq : q ∉ (b : Sym2 W))
      (hcp : p ∉ (c : Sym2 W)) (hcq : q ∈ (c : Sym2 W)) : False := by
    obtain ⟨-, w₁, hw₁, hw₃₁⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hac
    obtain ⟨-, w₂, hw₂, hw₃₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hbc
    have hw₁_p : w₁ ≠ p := fun h => hcp (h ▸ hw₃₁)
    have hw₂_p : w₂ ≠ p := fun h => hcp (h ▸ hw₃₂)
    have hw₁_q : w₁ ≠ q := fun h => haq (h ▸ hw₁)
    have hw₂_q : w₂ ≠ q := fun h => hbq (h ▸ hw₂)
    have hc1 : (c : Sym2 W) = s(q, w₁) := sym2_eq_mk_of_ne_mem hw₁_q.symm hcq hw₃₁
    have hc2 : (c : Sym2 W) = s(q, w₂) := sym2_eq_mk_of_ne_mem hw₂_q.symm hcq hw₃₂
    have hw12 : w₁ = w₂ := by
      have : s(q, w₁) = s(q, w₂) := hc1.symm.trans hc2
      rw [Sym2.eq_iff] at this
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h.symm hw₂_q
    subst hw12
    have ha_eq : (a : Sym2 W) = s(p, w₁) := sym2_eq_mk_of_ne_mem hw₁_p.symm hap hw₁
    have hb_eq : (b : Sym2 W) = s(p, w₁) := sym2_eq_mk_of_ne_mem hw₁_p.symm hbp hw₂
    exact hab.1 (Subtype.ext (ha_eq.trans hb_eq.symm))
  rcases hmem e₁ h01 with h1u | h1v <;> rcases hmem e₂ h02 with h2u | h2v <;>
    rcases hmem e₃ h03 with h3u | h3v
  · exact ⟨u, he0u, h1u, h2u, h3u⟩
  · exact False.elim (himp huv_ne e₁ e₂ e₃ h12 h13 h23
      h1u (fun hv => hnot_both e₁ h01 ⟨h1u, hv⟩)
      h2u (fun hv => hnot_both e₂ h02 ⟨h2u, hv⟩)
      (fun hu => hnot_both e₃ h03 ⟨hu, h3v⟩) h3v)
  · exact False.elim (himp huv_ne e₁ e₃ e₂ h13 h12 h23.symm
      h1u (fun hv => hnot_both e₁ h01 ⟨h1u, hv⟩)
      h3u (fun hv => hnot_both e₃ h03 ⟨h3u, hv⟩)
      (fun hu => hnot_both e₂ h02 ⟨hu, h2v⟩) h2v)
  · exact False.elim (himp huv_ne.symm e₂ e₃ e₁ h23 h12.symm h13.symm
      h2v (fun hu => hnot_both e₂ h02 ⟨hu, h2v⟩)
      h3v (fun hu => hnot_both e₃ h03 ⟨hu, h3v⟩)
      (fun hv => hnot_both e₁ h01 ⟨h1u, hv⟩) h1u)
  · exact False.elim (himp huv_ne e₂ e₃ e₁ h23 h12.symm h13.symm
      h2u (fun hv => hnot_both e₂ h02 ⟨h2u, hv⟩)
      h3u (fun hv => hnot_both e₃ h03 ⟨h3u, hv⟩)
      (fun hu => hnot_both e₁ h01 ⟨hu, h1v⟩) h1v)
  · exact False.elim (himp huv_ne.symm e₁ e₃ e₂ h13 h12 h23.symm
      h1v (fun hu => hnot_both e₁ h01 ⟨hu, h1v⟩)
      h3v (fun hu => hnot_both e₃ h03 ⟨hu, h3v⟩)
      (fun hv => hnot_both e₂ h02 ⟨h2u, hv⟩) h2u)
  · exact False.elim (himp huv_ne.symm e₁ e₂ e₃ h12 h13 h23
      h1v (fun hu => hnot_both e₁ h01 ⟨hu, h1v⟩)
      h2v (fun hu => hnot_both e₂ h02 ⟨hu, h2v⟩)
      (fun hv => hnot_both e₃ h03 ⟨h3u, hv⟩) h3u)
  · exact ⟨v, he0v, h1v, h2v, h3v⟩

/-- `doubleK4Graph` is not the line graph of any simple graph. -/
theorem not_isLineGraph_doubleK4Graph : ¬ IsLineGraph doubleK4Graph := by
  rintro ⟨W, H, ⟨φ⟩⟩
  have hadj : ∀ i j : Fin 6, doubleK4Graph.Adj i j → H.lineGraph.Adj (φ i) (φ j) :=
    fun i j h => φ.map_adj_iff.2 h
  obtain ⟨a, ha0, -, ha2, ha3⟩ := simple_lineGraph_K4_common_vertex
    (hadj 0 1 (by decide)) (hadj 0 2 (by decide)) (hadj 0 3 (by decide))
    (hadj 1 2 (by decide)) (hadj 1 3 (by decide)) (hadj 2 3 (by decide))
  obtain ⟨b, hb2, hb3, hb4, -⟩ := simple_lineGraph_K4_common_vertex
    (hadj 2 3 (by decide)) (hadj 2 4 (by decide)) (hadj 2 5 (by decide))
    (hadj 3 4 (by decide)) (hadj 3 5 (by decide)) (hadj 4 5 (by decide))
  have hab : a ≠ b := by
    intro h
    subst h
    have h04 : H.lineGraph.Adj (φ 0) (φ 4) :=
      SimpleGraph.lineGraph_adj_iff_exists.2 ⟨φ.injective.ne (by decide), a, ha0, hb4⟩
    exact (by decide : ¬ doubleK4Graph.Adj 0 4) (φ.map_adj_iff.1 h04)
  have he2 : ((φ 2 : H.edgeSet) : Sym2 W) = s(a, b) := sym2_eq_mk_of_ne_mem hab ha2 hb2
  have he3 : ((φ 3 : H.edgeSet) : Sym2 W) = s(a, b) := sym2_eq_mk_of_ne_mem hab ha3 hb3
  exact (by decide : (2 : Fin 6) ≠ 3) (φ.injective (Subtype.ext (he2.trans he3.symm)))

/-- Witness 2 (`Fin 7`): the square of the 7-cycle `C_7^2` (complement of `C_7`). This is
quasi-line, but not the line graph of any loopless multigraph. -/
@[expose] def circulantC7Sq : SimpleGraph (Fin 7) where
  Adj u v := let d := (v - u).val; d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 6
  symm := ⟨by intro u v; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

instance : DecidableRel circulantC7Sq.Adj := fun u v =>
  inferInstanceAs (Decidable (let d := (v - u).val; d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 6))

/-- `circulantC7Sq` is quasi-line: the neighbourhood of `v` splits into `{v - 2, v - 1}` and
`{v + 1, v + 2}`, both of which are cliques. -/
theorem isQuasiLine_circulantC7Sq : IsQuasiLine circulantC7Sq := by
  intro v
  refine ⟨{v - 2, v - 1}, {v + 1, v + 2}, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
    have hne : ∀ v : Fin 7,
        v - 2 ≠ v + 1 ∧ v - 2 ≠ v + 2 ∧ v - 1 ≠ v + 1 ∧ v - 1 ≠ v + 2 := by decide
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact (hne v).1 h
    · exact (hne v).2.1 h
    · exact (hne v).2.2.1 h
    · exact (hne v).2.2.2 h
  · ext x
    change (x = v - 2 ∨ x = v - 1) ∨ (x = v + 1 ∨ x = v + 2) ↔ circulantC7Sq.Adj v x
    fin_cases v <;> fin_cases x <;> decide
  · intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · have : ∀ v : Fin 7, circulantC7Sq.Adj (v - 2) (v - 1) := by decide
      exact this v
    · have : ∀ v : Fin 7, circulantC7Sq.Adj (v - 1) (v - 2) := by decide
      exact this v
    · exact absurd rfl hab
  · intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · have : ∀ v : Fin 7, circulantC7Sq.Adj (v + 1) (v + 2) := by decide
      exact this v
    · have : ∀ v : Fin 7, circulantC7Sq.Adj (v + 2) (v + 1) := by decide
      exact this v
    · exact absurd rfl hab

/-- `circulantC7Sq` is not the line graph of any loopless multigraph. -/
theorem not_isMultiLineGraph_circulantC7Sq : ¬ IsMultiLineGraph circulantC7Sq := by
  rintro ⟨W, E, H, _, ⟨φ⟩⟩
  have hadj : ∀ i j : Fin 7, circulantC7Sq.Adj i j →
      φ i ≠ φ j ∧ ∃ x : W, x ∈ H.ends (φ i) ∧ x ∈ H.ends (φ j) :=
    fun i j h => H.lineGraph_adj.1 (φ.map_adj_iff.2 h)
  have hnadj : ∀ i j : Fin 7, i ≠ j → ¬ circulantC7Sq.Adj i j →
      ∀ x : W, x ∈ H.ends (φ i) → x ∉ H.ends (φ j) := by
    intro i j hij hno x hxi hxj
    exact hno (φ.map_adj_iff.1 (H.lineGraph_adj.2 ⟨φ.injective.ne hij, x, hxi, hxj⟩))
  have hcontra : ∀ a b : W, H.ends (φ 0) = s(a, b) → a ∈ H.ends (φ 5) → False := by
    intro a b h0 ha5
    have ha1 : a ∉ H.ends (φ 1) := fun h => hnadj 5 1 (by decide) (by decide) a ha5 h
    have hb1 : b ∈ H.ends (φ 1) := by
      obtain ⟨-, x, hx0, hx1⟩ := hadj 0 1 (by decide)
      rw [h0, Sym2.mem_iff] at hx0
      rcases hx0 with rfl | rfl
      · exact absurd hx1 ha1
      · exact hx1
    have ha2 : a ∉ H.ends (φ 2) := fun h => hnadj 5 2 (by decide) (by decide) a ha5 h
    have hb2 : b ∈ H.ends (φ 2) := by
      obtain ⟨-, x, hx0, hx2⟩ := hadj 0 2 (by decide)
      rw [h0, Sym2.mem_iff] at hx0
      rcases hx0 with rfl | rfl
      · exact absurd hx2 ha2
      · exact hx2
    have hb6 : b ∉ H.ends (φ 6) := hnadj 2 6 (by decide) (by decide) b hb2
    have hb0 : b ∈ H.ends (φ 0) := by rw [h0]; exact Sym2.mem_mk_right a b
    have hb3 : b ∉ H.ends (φ 3) := hnadj 0 3 (by decide) (by decide) b hb0
    have h1_eq : ∃ w : W, H.ends (φ 1) = s(b, w) := by
      obtain ⟨x, y, hxy⟩ := H.exists_isLink (φ 1)
      rw [Multigraph.isLink_iff] at hxy
      have hbm := hb1
      rw [hxy, Sym2.mem_iff] at hbm
      rcases hbm with rfl | rfl
      · exact ⟨y, hxy⟩
      · exact ⟨x, hxy.trans (Sym2.eq_swap)⟩
    obtain ⟨w, hw1⟩ := h1_eq
    have hw3 : w ∈ H.ends (φ 3) := by
      obtain ⟨-, z, hz1, hz3⟩ := hadj 1 3 (by decide)
      rw [hw1, Sym2.mem_iff] at hz1
      rcases hz1 with rfl | rfl
      · exact absurd hz3 hb3
      · exact hz3
    have hw6 : w ∈ H.ends (φ 6) := by
      obtain ⟨-, z, hz1, hz6⟩ := hadj 1 6 (by decide)
      rw [hw1, Sym2.mem_iff] at hz1
      rcases hz1 with rfl | rfl
      · exact absurd hz6 hb6
      · exact hz6
    exact hnadj 3 6 (by decide) (by decide) w hw3 hw6
  obtain ⟨u, v, huv⟩ := H.exists_isLink (φ 0)
  rw [Multigraph.isLink_iff] at huv
  obtain ⟨-, x, hx0, hx5⟩ := hadj 0 5 (by decide)
  rw [huv, Sym2.mem_iff] at hx0
  rcases hx0 with rfl | rfl
  · exact hcontra x v huv hx5
  · exact hcontra x u (huv.trans Sym2.eq_swap) hx5

/-- Witness 3 (`Fin 6`): the 5-wheel `W_5` (hub `0` joined to a 5-cycle `1-2-3-4-5-1`).
This is claw-free, but not quasi-line. -/
@[expose] def wheel5Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      (u ≠ 0 ∧ v ≠ 0 ∧ ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val) ∨
        (u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1)))
  symm := ⟨by intro u v; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

instance (u v : Fin 6) : Decidable (wheel5Graph.Adj u v) :=
  inferInstanceAs (Decidable (
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      (u ≠ 0 ∧ v ≠ 0 ∧ ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val) ∨
        (u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1)))))

/-- `wheel5Graph` is claw-free. -/
theorem isClawFree_wheel5Graph : IsClawFree wheel5Graph := by
  intro v t ht ⟨hind, hcard⟩
  have h3 : ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem ha]; omega : 0 < (t.erase a).card)
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
        0 < ((t.erase a).erase b).card)
    rw [Finset.mem_erase] at hb hc
    rw [Finset.mem_erase] at hc
    exact ⟨a, ha, b, hb.2, c, hc.2.2, hb.1.symm, hc.2.1.symm, hc.1.symm⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := h3
  have hav : wheel5Graph.Adj v a := ht ha
  have hbv : wheel5Graph.Adj v b := ht hb
  have hcv : wheel5Graph.Adj v c := ht hc
  have hnab : ¬ wheel5Graph.Adj a b := hind ha hb hab
  have hnac : ¬ wheel5Graph.Adj a c := hind ha hc hac
  have hnbc : ¬ wheel5Graph.Adj b c := hind hb hc hbc
  by_cases hv : v = 0
  · subst hv
    have ha0 : a ≠ 0 := by rintro rfl; exact wheel5Graph.loopless.irrefl 0 hav
    have hb0 : b ≠ 0 := by rintro rfl; exact wheel5Graph.loopless.irrefl 0 hbv
    have hc0 : c ≠ 0 := by rintro rfl; exact wheel5Graph.loopless.irrefl 0 hcv
    have hnc {x y : Fin 6} (hx : x ≠ 0) (hy : y ≠ 0) (h : ¬ wheel5Graph.Adj x y) :
        ¬ (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
          (x.val = 1 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 1)) :=
      fun h' => h (Or.inr (Or.inr ⟨hx, hy, h'⟩))
    have h1 := hnc ha0 hb0 hnab
    have h2 := hnc ha0 hc0 hnac
    have h3 := hnc hb0 hc0 hnbc
    have hav' : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
    have hbv' : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
    have hcv' : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    omega
  · by_cases ha0 : a = 0
    · subst ha0
      exact hnab (Or.inl ⟨rfl, hab.symm⟩)
    · by_cases hb0 : b = 0
      · subst hb0
        exact hnab (Or.inr (Or.inl ⟨rfl, ha0⟩))
      · by_cases hc0 : c = 0
        · subst hc0
          exact hnac (Or.inr (Or.inl ⟨rfl, ha0⟩))
        · have hcyc {x : Fin 6} (hx : x ≠ 0) (h : wheel5Graph.Adj v x) :
              v.val + 1 = x.val ∨ x.val + 1 = v.val ∨
                (v.val = 1 ∧ x.val = 5) ∨ (v.val = 5 ∧ x.val = 1) := by
            rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h'⟩
            · exact absurd h0 hv
            · exact absurd h0 hx
            · exact h'
          have h1 := hcyc ha0 hav
          have h2 := hcyc hb0 hbv
          have h3 := hcyc hc0 hcv
          have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
          have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
          have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
          omega

/-- `wheel5Graph` is not quasi-line: the neighbourhood of `0` is a 5-cycle, which cannot be
covered by two cliques. -/
theorem not_isQuasiLine_wheel5Graph : ¬ IsQuasiLine wheel5Graph := by
  intro h
  obtain ⟨C₁, C₂, -, hunion, hC₁, hC₂⟩ := h 0
  have hmem (i : Fin 6) (hi : i ≠ 0) : i ∈ C₁ ∨ i ∈ C₂ := by
    have : i ∈ wheel5Graph.neighborSet 0 := by simp [wheel5Graph, hi]
    rwa [← hunion] at this
  have h1 := hmem 1 (by decide)
  have h2 := hmem 2 (by decide)
  have h3 := hmem 3 (by decide)
  have h4 := hmem 4 (by decide)
  have h5 := hmem 5 (by decide)
  have hn13 : ¬ wheel5Graph.Adj 1 3 := by decide
  have hn14 : ¬ wheel5Graph.Adj 1 4 := by decide
  have hn24 : ¬ wheel5Graph.Adj 2 4 := by decide
  have hn25 : ¬ wheel5Graph.Adj 2 5 := by decide
  have hn35 : ¬ wheel5Graph.Adj 3 5 := by decide
  rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
  · exact hn13 (hC₁ h1 h3 (by decide))
  · rcases h4 with h4 | h4
    · exact hn14 (hC₁ h1 h4 (by decide))
    · rcases h2 with h2 | h2
      · rcases h5 with h5 | h5
        · exact hn25 (hC₁ h2 h5 (by decide))
        · exact hn35 (hC₂ h3 h5 (by decide))
      · exact hn24 (hC₂ h2 h4 (by decide))
  · rcases h4 with h4 | h4
    · rcases h2 with h2 | h2
      · exact hn24 (hC₁ h2 h4 (by decide))
      · rcases h5 with h5 | h5
        · exact hn35 (hC₁ h3 h5 (by decide))
        · exact hn25 (hC₂ h2 h5 (by decide))
    · exact hn14 (hC₂ h1 h4 (by decide))
  · exact hn13 (hC₂ h1 h3 (by decide))

/-- Strictness of `{line} ⊂ {line of multigraph}`. -/
theorem exists_multiLine_not_line :
    ∃ G : SimpleGraph (Fin 6), IsMultiLineGraph G ∧ ¬ IsLineGraph G :=
  ⟨doubleK4Graph, isMultiLineGraph_doubleK4Graph, not_isLineGraph_doubleK4Graph⟩

/-- Strictness of `{line of multigraph} ⊂ {quasi-line}`. -/
theorem exists_quasiLine_not_multiLine :
    ∃ G : SimpleGraph (Fin 7), IsQuasiLine G ∧ ¬ IsMultiLineGraph G :=
  ⟨circulantC7Sq, isQuasiLine_circulantC7Sq, not_isMultiLineGraph_circulantC7Sq⟩

/-- Strictness of `{quasi-line} ⊂ {claw-free}`. -/
theorem exists_clawFree_not_quasiLine :
    ∃ G : SimpleGraph (Fin 6), IsClawFree G ∧ ¬ IsQuasiLine G :=
  ⟨wheel5Graph, isClawFree_wheel5Graph, not_isQuasiLine_wheel5Graph⟩

end Strictness

end Papers.arxiv_2602_14915
