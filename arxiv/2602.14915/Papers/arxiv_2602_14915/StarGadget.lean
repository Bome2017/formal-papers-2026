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

public import Papers.arxiv_2602_14915.GraphClasses
public import Papers.arxiv_2602_14915.Ising
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The gadgets `G*` and `G†` and partition-function sandwich bounds

This module constructs the two vertex-replacement gadgets from Sections 3 and 5 of
arXiv:2602.14915 for any finite cubic graph `G`:

1. **Quasi-line / multi-line gadget `starGraph G` (`G*`, Section 3, Figure 1)**: replaces each
   vertex `v ∈ V(G)` by `H_v` on `T_v ⊔ A_v ⊔ B_v` (cardinality `3 + 3 + 3 = 9`), with cliques on
   `T_v ∪ A_v` and `A_v ∪ B_v`, and connects `t_u^e` to `t_v^e` for each `e = {u, v} ∈ E(G)`.
   We prove that `starGraph G` is a line graph of a loopless multigraph (hence quasi-line), has
   maximum degree at most `8`, and satisfies the sandwich inequality (eq. `eq:Zsandwich`):
   `μ ^ (18 n + |cut σ|) ≤ Z_σ(G*, μ) ≤ 2 ^ (8 n) * μ ^ (18 n + |cut σ|)`.
2. **Line-graph-subgraph gadget `dagGraph G` (`G†`, Section 5)**: replaces each vertex `v ∈ V(G)`
   by `J_v = K_{3,3}` on `T_v ⊔ A_v` (cardinality `3 + 3 = 6`) with the same external edges.
   We prove that `dagGraph G` is a spanning subgraph of a line graph of maximum degree at most `6`,
   and satisfies the sandwich inequality:
   `μ ^ (9 n + |cut σ|) ≤ Z_σ(G†, μ) ≤ 2 ^ (5 n) * μ ^ (9 n + |cut σ|)`.

For both gadgets we derive the lower and upper partition-function bounds (`eq:lbZ`, `eq:ubZ`),
the high-probability Gibbs cut bound (`≥ 3/4`), and the factor-2 partition-function separation.
-/

public section

open scoped BigOperators ENNReal
open Finset SimpleGraph Combinatorics

namespace Papers.arxiv_2602_14915

section StarGadget

variable {V : Type*}

/-- Local vertex slot inside the gadget `H_v = T_v ⊔ A_v ⊔ B_v` for a vertex `v` of `G`. -/
abbrev StarSlot (G : SimpleGraph V) (v : V) :=
  {w : V // G.Adj v w} ⊕ Fin 3 ⊕ Fin 3

/-- Vertex type `V(G*) = ⨆_v (T_v ⊔ A_v ⊔ B_v)` of the transformed graph `G*`. -/
abbrev StarVertex (G : SimpleGraph V) :=
  Σ v : V, StarSlot G v

/-- Adjacency predicate on `StarVertex G`: internal cliques `T_v ∪ A_v` and `A_v ∪ B_v` within
each `H_v`, plus external edges `{t_u^e, t_v^e}` for `e = {u, v} ∈ E(G)`. -/
@[expose] def starGraphAdj (G : SimpleGraph V) (x y : StarVertex G) : Prop :=
  x ≠ y ∧
    ((x.1 = y.1 ∧
        ((x.2.isLeft ∨ (∃ i, x.2 = .inr (.inl i))) ∧
         (y.2.isLeft ∨ (∃ i, y.2 = .inr (.inl i))) ∨
         (x.2.isRight ∧ y.2.isRight))) ∨
     (∃ (hxy : G.Adj x.1 y.1),
        x.2 = .inl ⟨y.1, hxy⟩ ∧ y.2 = .inl ⟨x.1, hxy.symm⟩))

/-- Explicit characterization of `starGraphAdj`. -/
theorem starGraphAdj_eq (G : SimpleGraph V) (x y : StarVertex G) :
    starGraphAdj G x y ↔
      x ≠ y ∧
        ((x.1 = y.1 ∧
            ((x.2.isLeft ∨ (∃ i, x.2 = .inr (.inl i))) ∧
             (y.2.isLeft ∨ (∃ i, y.2 = .inr (.inl i))) ∨
             (x.2.isRight ∧ y.2.isRight))) ∨
         (∃ (hxy : G.Adj x.1 y.1),
            x.2 = .inl ⟨y.1, hxy⟩ ∧ y.2 = .inl ⟨x.1, hxy.symm⟩)) := Iff.rfl

/-- The transformed graph `G*` of Section 3 (Figure 1). -/
@[expose] def starGraph (G : SimpleGraph V) : SimpleGraph (StarVertex G) where
  Adj := starGraphAdj G
  symm := ⟨by
    rintro ⟨u, s⟩ ⟨v, t⟩ ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨huv, hcl⟩ | ⟨huv, hs, ht⟩
    · left
      refine ⟨huv.symm, ?_⟩
      rcases hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
    · right
      exact ⟨huv.symm, ht, hs⟩
⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance instDecidableRelStarGraphAdj (G : SimpleGraph V) :
    DecidableRel (starGraph G).Adj :=
  Classical.decRel _

private theorem card_adj_eq_three [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (v : V) :
    Fintype.card {w : V // G.Adj v w} = 3 := by
  rw [← hcubic v, SimpleGraph.degree, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun w => ⟨w.1, (G.mem_neighborFinset v w.1).2 w.2⟩
      invFun := fun w => ⟨w.1, (G.mem_neighborFinset v w.1).1 w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Cardinality `|V(G*)| = 9 |V(G)|` for a cubic graph `G`. -/
theorem card_starVertex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) :
    Fintype.card (StarVertex G) = 9 * Fintype.card V := by
  classical
  rw [Fintype.card_sigma]
  have hv : ∀ v : V, Fintype.card (StarSlot G v) = 9 := fun v => by
    simp only [StarSlot, Fintype.card_sum, Fintype.card_fin]
    rw [card_adj_eq_three G hcubic v]
  simp [hv, mul_comm]

/-- Base vertex type of the loopless multigraph whose line graph is `starGraph G`:
`top v` (clique `T_v ∪ A_v`), `bot v` (clique `A_v ∪ B_v`), `leaf v i` (pendant for `B_v`),
and `mid e` (external edge `e ∈ E(G)`). -/
private inductive StarBase (G : SimpleGraph V) where
  | top : V → StarBase G
  | bot : V → StarBase G
  | leaf : V → Fin 3 → StarBase G
  | mid : G.edgeSet → StarBase G

private def starMultigraph (G : SimpleGraph V) : Multigraph (StarBase G) (StarVertex G) where
  ends
    | ⟨v, .inl ⟨w, hvw⟩⟩ => s(.top v, .mid ⟨s(v, w), hvw⟩)
    | ⟨v, .inr (.inl _)⟩ => s(.top v, .bot v)
    | ⟨v, .inr (.inr i)⟩ => s(.bot v, .leaf v i)

/-- `starGraph G` is the line graph of a loopless multigraph (Remark, Section 3). -/
theorem isMultiLineGraph_starGraph (G : SimpleGraph V) :
    IsMultiLineGraph (starGraph G) := by
  refine ⟨StarBase G, StarVertex G, starMultigraph G, ?_, ⟨⟨Equiv.refl _, ?_⟩⟩⟩
  · rw [Multigraph.isLoopless_iff]
    rintro ⟨v, ⟨w, hvw⟩ | i | i⟩ <;> simp [starMultigraph]
  · rintro ⟨u, s⟩ ⟨v, t⟩
    change (starMultigraph G).lineGraph.Adj ⟨u, s⟩ ⟨v, t⟩ ↔ starGraphAdj G ⟨u, s⟩ ⟨v, t⟩
    rw [Multigraph.lineGraph_adj, starGraphAdj]
    refine and_congr_right fun hne => ?_
    rcases s with ⟨w₁, huw₁⟩ | i₁ | i₁ <;> rcases t with ⟨w₂, hvw₂⟩ | i₂ | i₂
    · -- both terminals
      simp only [starMultigraph, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · injection hz with huv
          subst huv
          exact Or.inl ⟨rfl, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩
        · cases hz
        · cases hz
        · injection hz with hsub
          have heq : s(u, w₁) = s(v, w₂) := congrArg Subtype.val hsub
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hne
          · exact Or.inr ⟨huw₁, rfl, rfl⟩
      · rintro (⟨rfl, _⟩ | ⟨huv, h1, h2⟩)
        · exact ⟨.top u, Or.inl rfl, Or.inl rfl⟩
        · injection h1 with hw1
          injection h2 with hw2
          have h1' : w₁ = v := congrArg Subtype.val hw1
          have h2' : w₂ = u := congrArg Subtype.val hw2
          subst w₁; subst w₂
          refine ⟨.mid ⟨s(u, v), huw₁⟩, Or.inr rfl, Or.inr ?_⟩
          congr 1
          exact Subtype.ext Sym2.eq_swap
    · -- terminal and A
      simp only [starMultigraph, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · injection hz with huv; subst huv
          exact Or.inl ⟨rfl, Or.inl ⟨Or.inl rfl, Or.inr ⟨i₂, rfl⟩⟩⟩
        · cases hz
        · cases hz
        · cases hz
      · rintro (⟨rfl, _⟩ | ⟨_, _, h2⟩)
        · exact ⟨.top u, Or.inl rfl, Or.inl rfl⟩
        · cases h2
    · -- terminal and B
      simp only [starMultigraph, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩ <;> cases hz
      · rintro (⟨rfl, hcl⟩ | ⟨_, _, h2⟩)
        · rcases hcl with ⟨-, h2 | ⟨_, h2⟩⟩ | ⟨h1, -⟩
          · cases h2
          · cases h2
          · cases h1
        · cases h2
    · -- A and terminal
      simp only [starMultigraph, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · injection hz with huv; subst huv
          exact Or.inl ⟨rfl, Or.inl ⟨Or.inr ⟨i₁, rfl⟩, Or.inl rfl⟩⟩
        · cases hz
        · cases hz
        · cases hz
      · rintro (⟨rfl, _⟩ | ⟨_, h1, _⟩)
        · exact ⟨.top u, Or.inl rfl, Or.inl rfl⟩
        · cases h1
    · -- A and A
      simp only [starMultigraph, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · injection hz with huv; subst huv
          exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · cases hz
        · cases hz
        · injection hz with huv; subst huv
          exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
      · rintro (⟨rfl, _⟩ | ⟨_, h1, _⟩)
        · exact ⟨.top u, Or.inl rfl, Or.inl rfl⟩
        · cases h1
    · -- A and B
      simp only [starMultigraph, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · cases hz
        · cases hz
        · injection hz with huv; subst huv
          exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · cases hz
      · rintro (⟨rfl, _⟩ | ⟨_, h1, _⟩)
        · exact ⟨.bot u, Or.inr rfl, Or.inl rfl⟩
        · cases h1
    · -- B and terminal
      simp only [starMultigraph, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩ <;> cases hz
      · rintro (⟨rfl, hcl⟩ | ⟨_, h1, _⟩)
        · rcases hcl with ⟨h1 | ⟨_, h1⟩, -⟩ | ⟨-, h2⟩
          · cases h1
          · cases h1
          · cases h2
        · cases h1
    · -- B and A
      simp only [starMultigraph, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · cases hz
        · injection hz with huv; subst huv
          exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · cases hz
        · cases hz
      · rintro (⟨rfl, _⟩ | ⟨_, h1, _⟩)
        · exact ⟨.bot u, Or.inl rfl, Or.inr rfl⟩
        · cases h1
    · -- B and B
      simp only [starMultigraph, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · injection hz with huv; subst huv
          exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · cases hz
        · cases hz
        · injection hz with huv hi; subst huv; subst hi
          exact absurd rfl hne
      · rintro (⟨rfl, _⟩ | ⟨_, h1, _⟩)
        · exact ⟨.bot u, Or.inl rfl, Or.inl rfl⟩
        · cases h1

/-- `starGraph G` is a quasi-line graph (Section 3). -/
theorem isQuasiLine_starGraph (G : SimpleGraph V) : IsQuasiLine (starGraph G) :=
  (isMultiLineGraph_starGraph G).isQuasiLine

variable [Fintype V]

/-- Every vertex of `starGraph G` has degree at most `8` when `G` is cubic. -/
theorem degree_starGraph_le_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (x : StarVertex G) :
    (starGraph G).degree x ≤ 8 := by
  classical
  have hslot : ∀ v : V, Fintype.card (StarSlot G v) = 9 := fun v => by
    simp only [StarSlot, Fintype.card_sum, Fintype.card_fin]
    rw [card_adj_eq_three G hcubic v]
  rcases x with ⟨u, s⟩
  rcases s with ⟨w, huw⟩ | i | i
  · -- terminal: neighbors are other vertices in T_u ∪ A_u (≤ 5) plus 1 external neighbor
    let S_int : Finset (StarVertex G) :=
      (Finset.univ.filter fun t : StarSlot G u =>
        t ≠ .inl ⟨w, huw⟩ ∧ (t.isLeft ∨ ∃ j, t = .inr (.inl j))).map
        ⟨fun t => ⟨u, t⟩, fun _ _ h => by simpa using h⟩
    let S_ext : Finset (StarVertex G) := {⟨w, .inl ⟨u, huw.symm⟩⟩}
    have hsub : (starGraph G).neighborFinset ⟨u, .inl ⟨w, huw⟩⟩ ⊆ S_int ∪ S_ext := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rcases hy with ⟨hne, ⟨huv, hcl⟩ | ⟨huv, h1, h2⟩⟩
      · rcases y with ⟨v, t⟩
        dsimp only at huv hcl
        subst huv
        refine Finset.mem_union_left _ ?_
        rw [Finset.mem_map]
        refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hne (by rw [h]), ?_⟩, rfl⟩
        rcases hcl with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2
        · cases h1
      · rcases y with ⟨v, t⟩
        dsimp only at huv h1 h2
        injection h1 with hw'
        have hvw : v = w := (congrArg Subtype.val hw').symm
        subst hvw
        refine Finset.mem_union_right _ ?_
        simp only [S_ext, Finset.mem_singleton]
        exact Sigma.ext rfl (heq_of_eq h2)
    have hcard_int : S_int.card ≤ 6 := by
      rw [Finset.card_map]
      have hle : (Finset.univ.filter fun t : StarSlot G u =>
          t ≠ .inl ⟨w, huw⟩ ∧ (t.isLeft ∨ ∃ j, t = .inr (.inl j))).card ≤
          Fintype.card (StarSlot G u) - 3 := by
        have hdisj : Disjoint
            (Finset.univ.filter fun t : StarSlot G u =>
              t ≠ .inl ⟨w, huw⟩ ∧ (t.isLeft ∨ ∃ j, t = .inr (.inl j)))
            (Finset.univ.image fun j : Fin 3 => (Sum.inr (Sum.inr j) : StarSlot G u)) := by
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at ht₁ ht₂
          obtain ⟨j, rfl⟩ := ht₂
          rcases ht₁.2 with h | ⟨_, h⟩ <;> cases h
        have hun := Finset.card_union_of_disjoint hdisj
        have hle2 : ((Finset.univ.filter fun t : StarSlot G u =>
            t ≠ .inl ⟨w, huw⟩ ∧ (t.isLeft ∨ ∃ j, t = .inr (.inl j))) ∪
            (Finset.univ.image fun j : Fin 3 => (Sum.inr (Sum.inr j) : StarSlot G u))).card ≤
            Fintype.card (StarSlot G u) := Finset.card_le_univ _
        have himg : (Finset.univ.image fun j : Fin 3 =>
            (Sum.inr (Sum.inr j) : StarSlot G u)).card = 3 := by
          rw [Finset.card_image_of_injective _ fun _ _ h => Sum.inr_injective (Sum.inr_injective h)]
          simp
        omega
      rw [hslot u] at hle
      omega
    have hdeg := (Finset.card_le_card hsub).trans (Finset.card_union_le S_int S_ext)
    rw [Finset.card_singleton] at hdeg
    exact hdeg.trans (by omega)
  · -- A_u vertex: all neighbors lie inside H_u \ {x} (card = 8)
    let S_int : Finset (StarVertex G) :=
      (Finset.univ.erase (.inr (.inl i) : StarSlot G u)).map
        ⟨fun t => ⟨u, t⟩, fun _ _ h => by simpa using h⟩
    have hsub : (starGraph G).neighborFinset ⟨u, .inr (.inl i)⟩ ⊆ S_int := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rcases hy with ⟨hne, ⟨huv, _⟩ | ⟨_, h1, _⟩⟩
      · rcases y with ⟨v, t⟩
        dsimp only at huv
        subst huv
        rw [Finset.mem_map]
        exact ⟨t, Finset.mem_erase.2 ⟨fun h => hne (by rw [h]), Finset.mem_univ _⟩, rfl⟩
      · cases h1
    have hcard : S_int.card = 8 := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        hslot u]
    exact (Finset.card_le_card hsub).trans hcard.le
  · -- B_u vertex: all neighbors lie inside H_u \ {x} (card ≤ 8)
    let S_int : Finset (StarVertex G) :=
      (Finset.univ.erase (.inr (.inr i) : StarSlot G u)).map
        ⟨fun t => ⟨u, t⟩, fun _ _ h => by simpa using h⟩
    have hsub : (starGraph G).neighborFinset ⟨u, .inr (.inr i)⟩ ⊆ S_int := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rcases hy with ⟨hne, ⟨huv, _⟩ | ⟨_, h1, _⟩⟩
      · rcases y with ⟨v, t⟩
        dsimp only at huv
        subst huv
        rw [Finset.mem_map]
        exact ⟨t, Finset.mem_erase.2 ⟨fun h => hne (by rw [h]), Finset.mem_univ _⟩, rfl⟩
      · cases h1
    have hcard : S_int.card = 8 := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        hslot u]
    exact (Finset.card_le_card hsub).trans hcard.le

/-! ### Majority projection `φ`, perfect configurations, and sandwich inequality (`eq:Zsandwich`) -/

/-- Majority projection `φ(σ*) : V → Bool` defined by `σ(v) = maj {σ*(t_v^e) : e ∋ v}`. -/
@[expose] def starProj (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ' : StarVertex G → Bool) (v : V) : Bool :=
  decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true).card)

/-- Explicit formula for `starProj`. -/
theorem starProj_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ' : StarVertex G → Bool) (v : V) :
    starProj G σ' v =
      decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} =>
        σ' ⟨v, .inl w⟩ = true).card) := rfl

/-- Unique perfect configuration `σ_0* ∈ φ⁻¹(σ)` on `G*`:
`T_v` gets `σ(v)`, `A_v` gets `!σ(v)`, `B_v` gets `σ(v)`. -/
@[expose] def perfectStarLift (G : SimpleGraph V) (σ : V → Bool) : StarVertex G → Bool
  | ⟨v, .inl _⟩ => σ v
  | ⟨v, .inr (.inl _)⟩ => !σ v
  | ⟨v, .inr (.inr _)⟩ => σ v

/-- `σ*` is **perfect on `H_v`** when `T_v` and `B_v` take a uniform spin `s` and `A_v` takes
`!s`. -/
@[expose] def IsPerfectOnStar (G : SimpleGraph V) (σ' : StarVertex G → Bool) (v : V) : Prop :=
  ∃ s : Bool,
    (∀ w : {w : V // G.Adj v w}, σ' ⟨v, .inl w⟩ = s) ∧
    (∀ i : Fin 3, σ' ⟨v, .inr (.inl i)⟩ = !s) ∧
    (∀ i : Fin 3, σ' ⟨v, .inr (.inr i)⟩ = s)

theorem starProj_perfectStarLift (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ : V → Bool) :
    starProj G (perfectStarLift G σ) = σ := by
  ext v
  have hdeg := card_adj_eq_three G hcubic v
  unfold starProj perfectStarLift
  cases hσv : σ v
  · simp [hσv]
  · simp [hσv, hdeg]

/-- Local arithmetic for the gadget `H_v`: internal cut edges equal
`(t + a)(6 - t - a) + (a + b)(6 - a - b) - a(3 - a)`, which equals `18` iff
`(t, a, b) ∈ {(3, 0, 3), (0, 3, 0)}` and is at most `17` otherwise. -/
private theorem star_gadget_arith (t a b : ℕ) (ht : t ≤ 3) (ha : a ≤ 3) (hb : b ≤ 3) :
    (t + a) * (6 - t - a) + (a + b) * (6 - a - b) - a * (3 - a) ≤ 18 ∧
    ((t + a) * (6 - t - a) + (a + b) * (6 - a - b) - a * (3 - a) = 18 ↔
      (t = 3 ∧ a = 0 ∧ b = 3) ∨ (t = 0 ∧ a = 3 ∧ b = 0)) := by
  have hfin : ∀ t a b : Fin 4,
      (t.val + a.val) * (6 - t.val - a.val) + (a.val + b.val) * (6 - a.val - b.val) -
        a.val * (3 - a.val) ≤ 18 ∧
      ((t.val + a.val) * (6 - t.val - a.val) + (a.val + b.val) * (6 - a.val - b.val) -
        a.val * (3 - a.val) = 18 ↔
        (t.val = 3 ∧ a.val = 0 ∧ b.val = 3) ∨ (t.val = 0 ∧ a.val = 3 ∧ b.val = 0)) := by decide
  exact hfin ⟨t, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩

/-- Number of internal cut edges of `starGraph G` inside `H_v`. -/
private noncomputable def starInternalCutEdges (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (σ' : StarVertex G → Bool) (v : V) : Finset (Sym2 (StarVertex G)) :=
  @Finset.filter _ (fun e => Sym2.lift ⟨fun x y => x.1 = v ∧ y.1 = v,
    fun _ _ => propext and_comm⟩ e) (Classical.decPred _) (cutEdges (starGraph G) σ')

/-- Number of external cut edges of `starGraph G`. -/
private noncomputable def starExternalCutEdges (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (σ' : StarVertex G → Bool) : Finset (Sym2 (StarVertex G)) :=
  @Finset.filter _ (fun e => Sym2.lift ⟨fun x y => x.1 ≠ y.1,
    fun _ _ => propext ne_comm⟩ e) (Classical.decPred _) (cutEdges (starGraph G) σ')

private theorem cutSize_starGraph_split (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (σ' : StarVertex G → Bool) :
    cutSize (starGraph G) σ' =
      (∑ v : V, (starInternalCutEdges G σ' v).card) + (starExternalCutEdges G σ').card := by
  classical
  have hdisj_int : ∀ v₁ ∈ (Finset.univ : Finset V), ∀ v₂ ∈ (Finset.univ : Finset V),
      v₁ ≠ v₂ → Disjoint (starInternalCutEdges G σ' v₁) (starInternalCutEdges G σ' v₂) := by
    intro v₁ _ v₂ _ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    refine Sym2.ind (fun x y => ?_) e he₁ he₂
    intro h1 h2
    simp only [starInternalCutEdges, Finset.mem_filter, Sym2.lift_mk] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  have hdisj_ext : Disjoint
      (Finset.univ.biUnion fun v : V => starInternalCutEdges G σ' v)
      (starExternalCutEdges G σ') := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    refine Sym2.ind (fun x y => ?_) e he₁ he₂
    intro h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, starInternalCutEdges,
      starExternalCutEdges, Finset.mem_filter, Sym2.lift_mk] at h1 h2
    obtain ⟨v, -, hx, hy⟩ := h1
    exact h2.2 (hx.trans hy.symm)
  rw [← Finset.card_biUnion hdisj_int, ← Finset.card_union_of_disjoint hdisj_ext, cutSize_eq]
  congr 1
  ext e
  refine Sym2.ind (fun x y => ?_) e
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    starInternalCutEdges, starExternalCutEdges, Finset.mem_filter, Sym2.lift_mk]
  by_cases hxy : x.1 = y.1
  · constructor
    · intro h; exact Or.inl ⟨x.1, h, rfl, hxy.symm⟩
    · rintro (⟨_, h, _⟩ | ⟨h, _⟩) <;> exact h
  · constructor
    · intro h; exact Or.inr ⟨h, hxy⟩
    · rintro (⟨_, h, _⟩ | ⟨h, _⟩) <;> exact h

/-- Exact formula for the internal cut count inside `H_v` in terms of the counts `t, a, b` of
`true` spins in `T_v, A_v, B_v`. -/
private theorem card_starInternalCutEdges_eq (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ' : StarVertex G → Bool) (v : V) :
    let t := (Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true).card
    let a := (Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr (.inl i)⟩ = true).card
    let b := (Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr (.inr i)⟩ = true).card
    (starInternalCutEdges G σ' v).card =
      (t + a) * (6 - t - a) + (a + b) * (6 - a - b) - a * (3 - a) := by
  classical
  intro t a b
  have hdeg := card_adj_eq_three G hcubic v
  -- Count cut edges by ordered pairs `(x, y)` with `σ' x = true` and `σ' y = false` inside `H_v`.
  let P_true : Finset (StarSlot G v) := Finset.univ.filter fun s => σ' ⟨v, s⟩ = true
  let P_false : Finset (StarSlot G v) := Finset.univ.filter fun s => σ' ⟨v, s⟩ = false
  let E_ord : Finset (StarSlot G v × StarSlot G v) :=
    (P_true ×ˢ P_false).filter fun p => (starGraph G).Adj ⟨v, p.1⟩ ⟨v, p.2⟩
  have hbij : (starInternalCutEdges G σ' v).card = E_ord.card := by
    symm
    refine Finset.card_bij (fun p _ => s(⟨v, p.1⟩, ⟨v, p.2⟩)) ?_ ?_ ?_
    · rintro ⟨s₁, s₂⟩ hp
      simp only [E_ord, P_true, P_false, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and] at hp
      simp only [starInternalCutEdges, Finset.mem_filter, mem_cutEdges_mk, Sym2.lift_mk,
        and_true]
      exact ⟨hp.2, by rw [hp.1.1, hp.1.2]; decide⟩
    · rintro ⟨s₁, s₂⟩ hp₁ ⟨t₁, t₂⟩ hp₂ h
      simp only [E_ord, P_true, P_false, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and] at hp₁ hp₂
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs1 : s₁ = t₁ := by simpa using h1
        have hs2 : s₂ = t₂ := by simpa using h2
        exact Prod.ext hs1 hs2
      · have hs1 : s₁ = t₂ := by simpa using h1
        rw [hs1] at hp₁
        rw [hp₁.1.1] at hp₂
        exact absurd hp₂.1.2 (by decide)
    · intro e he
      refine Sym2.ind (fun x y => ?_) e he
      intro hxy
      simp only [starInternalCutEdges, Finset.mem_filter, mem_cutEdges_mk, Sym2.lift_mk] at hxy
      rcases x with ⟨u₁, s₁⟩
      rcases y with ⟨u₂, s₂⟩
      dsimp only at hxy
      rcases hxy with ⟨⟨hadj, hne⟩, rfl, rfl⟩
      cases h1 : σ' ⟨u₂, s₁⟩ <;> cases h2 : σ' ⟨u₂, s₂⟩
      · exact absurd (h1.trans h2.symm) hne
      · refine ⟨(s₂, s₁), ?_, Sym2.eq_swap⟩
        simp [E_ord, P_true, P_false, h1, h2, hadj.symm]
      · refine ⟨(s₁, s₂), ?_, rfl⟩
        simp [E_ord, P_true, P_false, h1, h2, hadj]
      · exact absurd (h1.trans h2.symm) hne
  rw [hbij]
  -- Partition `E_ord` into: (T ∪ A) × (T ∪ A), (A ∪ B) × (A ∪ B), with overlap A × A.
  let TA : Finset (StarSlot G v) :=
    Finset.univ.filter fun s => s.isLeft ∨ ∃ i, s = .inr (.inl i)
  let AB : Finset (StarSlot G v) := Finset.univ.filter fun s => s.isRight
  let AA : Finset (StarSlot G v) := Finset.univ.filter fun s => ∃ i, s = .inr (.inl i)
  have hE_eq : E_ord = ((P_true ∩ TA) ×ˢ (P_false ∩ TA)) ∪ ((P_true ∩ AB) ×ˢ (P_false ∩ AB)) := by
    ext ⟨s₁, s₂⟩
    simp only [E_ord, P_true, P_false, TA, AB, Finset.mem_filter, Finset.mem_union,
      Finset.mem_product, Finset.mem_inter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hadj⟩
      rcases hadj with ⟨-, ⟨-, hcl⟩ | ⟨hvv, _, _⟩⟩
      · rcases hcl with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨⟨h1, ha⟩, ⟨h2, hb⟩⟩
        · exact Or.inr ⟨⟨h1, ha⟩, ⟨h2, hb⟩⟩
      · exact absurd hvv (G.loopless.irrefl v)
    · rintro (⟨⟨h1, ha⟩, ⟨h2, hb⟩⟩ | ⟨⟨h1, ha⟩, ⟨h2, hb⟩⟩)
      · refine ⟨⟨h1, h2⟩, ⟨fun heq => ?_, Or.inl ⟨rfl, Or.inl ⟨ha, hb⟩⟩⟩⟩
        rw [heq] at h1; rw [h1] at h2; cases h2
      · refine ⟨⟨h1, h2⟩, ⟨fun heq => ?_, Or.inl ⟨rfl, Or.inr ⟨ha, hb⟩⟩⟩⟩
        rw [heq] at h1; rw [h1] at h2; cases h2
  have hinter : ((P_true ∩ TA) ×ˢ (P_false ∩ TA)) ∩ ((P_true ∩ AB) ×ˢ (P_false ∩ AB)) =
      (P_true ∩ AA) ×ˢ (P_false ∩ AA) := by
    ext ⟨s₁, s₂⟩
    simp only [Finset.mem_inter, Finset.mem_product, TA, AB, AA, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨h1, hta1⟩, ⟨h2, hta2⟩⟩, ⟨⟨-, hab1⟩, ⟨-, hab2⟩⟩⟩
      refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
      · rcases s₁ with _ | i | _ <;> simp_all
      · rcases s₂ with _ | i | _ <;> simp_all
    · rintro ⟨⟨h1, ⟨i, rfl⟩⟩, ⟨h2, ⟨j, rfl⟩⟩⟩
      simp [h1, h2]
  have hcard_union := Finset.card_union_add_card_inter
    ((P_true ∩ TA) ×ˢ (P_false ∩ TA)) ((P_true ∩ AB) ×ˢ (P_false ∩ AB))
  rw [← hE_eq, hinter] at hcard_union
  simp only [Finset.card_product] at hcard_union
  -- Compute cardinalities of `P_true ∩ TA`, `P_false ∩ TA`, etc.
  have hTA_true : (P_true ∩ TA).card = t + a := by
    have h1 : (P_true ∩ TA) =
        ((Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr (.inl i)⟩ = true).map
          ⟨fun i : Fin 3 => (Sum.inr (Sum.inl i) : StarSlot G v),
            Sum.inr_injective.comp Sum.inl_injective⟩) := by
      ext s
      rcases s with w | i | i <;> simp [P_true, TA]
    rw [h1, Finset.card_union_of_disjoint]
    · simp [t, a]
    · rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs₁ hs₂
      obtain ⟨_, -, rfl⟩ := hs₁
      obtain ⟨_, -, h⟩ := hs₂
      cases h
  have hTA_card : TA.card = 6 := by
    have h1 : TA =
        ((Finset.univ : Finset {w : V // G.Adj v w}).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ : Finset (Fin 3)).map
          ⟨fun i : Fin 3 => (Sum.inr (Sum.inl i) : StarSlot G v),
            Sum.inr_injective.comp Sum.inl_injective⟩) := by
      ext s; rcases s with w | i | i <;> simp [TA]
    rw [h1, Finset.card_union_of_disjoint]
    · simp [hdeg]
    · rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs₁ hs₂
      obtain ⟨_, -, rfl⟩ := hs₁
      obtain ⟨_, -, h⟩ := hs₂
      cases h
  have hTA_false : (P_false ∩ TA).card = 6 - t - a := by
    have hpart : (P_true ∩ TA).card + (P_false ∩ TA).card = TA.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext s
        simp only [Finset.mem_union, Finset.mem_inter, P_true, P_false, Finset.mem_filter,
          Finset.mem_univ, true_and]
        cases σ' ⟨v, s⟩ <;> simp
      · rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_inter, P_true, P_false, Finset.mem_filter] at h1 h2
        rw [h1.1.2] at h2; cases h2.1.2
    omega
  have hAB_true : (P_true ∩ AB).card = a + b := by
    have h1 : (P_true ∩ AB) =
        ((Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr (.inl i)⟩ = true).map
          ⟨fun i : Fin 3 => (Sum.inr (Sum.inl i) : StarSlot G v),
            Sum.inr_injective.comp Sum.inl_injective⟩) ∪
        ((Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr (.inr i)⟩ = true).map
          ⟨fun i : Fin 3 => (Sum.inr (Sum.inr i) : StarSlot G v),
            Sum.inr_injective.comp Sum.inr_injective⟩) := by
      ext s; rcases s with w | i | i <;> simp [P_true, AB]
    rw [h1, Finset.card_union_of_disjoint]
    · simp [a, b]
    · rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs₁ hs₂
      obtain ⟨_, -, rfl⟩ := hs₁
      obtain ⟨_, -, h⟩ := hs₂
      cases h
  have hAB_card : AB.card = 6 := by
    have h1 : AB =
        ((Finset.univ : Finset (Fin 3)).map
          ⟨fun i : Fin 3 => (Sum.inr (Sum.inl i) : StarSlot G v),
            Sum.inr_injective.comp Sum.inl_injective⟩) ∪
        ((Finset.univ : Finset (Fin 3)).map
          ⟨fun i : Fin 3 => (Sum.inr (Sum.inr i) : StarSlot G v),
            Sum.inr_injective.comp Sum.inr_injective⟩) := by
      ext s; rcases s with w | i | i <;> simp [AB]
    rw [h1, Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs₁ hs₂
      obtain ⟨_, -, rfl⟩ := hs₁
      obtain ⟨_, -, h⟩ := hs₂
      cases h
  have hAB_false : (P_false ∩ AB).card = 6 - a - b := by
    have hpart : (P_true ∩ AB).card + (P_false ∩ AB).card = AB.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext s
        simp only [Finset.mem_union, Finset.mem_inter, P_true, P_false, Finset.mem_filter,
          Finset.mem_univ, true_and]
        cases σ' ⟨v, s⟩ <;> simp
      · rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_inter, P_true, P_false, Finset.mem_filter] at h1 h2
        rw [h1.1.2] at h2; cases h2.1.2
    omega
  have hAA_true : (P_true ∩ AA).card = a := by
    have h1 : (P_true ∩ AA) =
        (Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr (.inl i)⟩ = true).map
          ⟨fun i : Fin 3 => (Sum.inr (Sum.inl i) : StarSlot G v),
            Sum.inr_injective.comp Sum.inl_injective⟩ := by
      ext s; rcases s with w | i | i <;> simp [P_true, AA]
    rw [h1, Finset.card_map]
  have hAA_card : AA.card = 3 := by
    have h1 : AA = (Finset.univ : Finset (Fin 3)).map
        ⟨fun i : Fin 3 => (Sum.inr (Sum.inl i) : StarSlot G v),
            Sum.inr_injective.comp Sum.inl_injective⟩ := by
      ext s; rcases s with w | i | i <;> simp [AA]
    rw [h1, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hAA_false : (P_false ∩ AA).card = 3 - a := by
    have hpart : (P_true ∩ AA).card + (P_false ∩ AA).card = AA.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext s
        simp only [Finset.mem_union, Finset.mem_inter, P_true, P_false, Finset.mem_filter,
          Finset.mem_univ, true_and]
        cases σ' ⟨v, s⟩ <;> simp
      · rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_inter, P_true, P_false, Finset.mem_filter] at h1 h2
        rw [h1.1.2] at h2; cases h2.1.2
    omega
  rw [hTA_true, hTA_false, hAB_true, hAB_false, hAA_true, hAA_false] at hcard_union
  omega

/-- Key gadget property of `H_v`: internal cut edges equal `18` if `σ*` is perfect on `H_v`,
and at most `17` otherwise. -/
private theorem card_starInternalCutEdges_le_and_eq (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ' : StarVertex G → Bool) (v : V) :
    (starInternalCutEdges G σ' v).card ≤ 18 ∧
    ((starInternalCutEdges G σ' v).card = 18 ↔ IsPerfectOnStar G σ' v) := by
  classical
  have hdeg := card_adj_eq_three G hcubic v
  have heq := card_starInternalCutEdges_eq G hcubic σ' v
  dsimp only at heq
  set t := (Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true).card
  set a := (Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr (.inl i)⟩ = true).card
  set b := (Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr (.inr i)⟩ = true).card
  have ht : t ≤ 3 := (Finset.card_le_univ _).trans hdeg.le
  have ha : a ≤ 3 := (Finset.card_le_univ _).trans (by simp)
  have hb : b ≤ 3 := (Finset.card_le_univ _).trans (by simp)
  obtain ⟨hle, hiff⟩ := star_gadget_arith t a b ht ha hb
  rw [heq]
  refine ⟨hle, hiff.trans ?_⟩
  have hT_all_true : t = 3 ↔ ∀ w : {w : V // G.Adj v w}, σ' ⟨v, .inl w⟩ = true := by
    constructor
    · intro h w
      have hc : (Finset.univ.filter fun u : {u : V // G.Adj v u} =>
          σ' ⟨v, .inl u⟩ = true).card = Fintype.card {u : V // G.Adj v u} := h.trans hdeg.symm
      have hm : w ∈ Finset.univ.filter fun u : {u : V // G.Adj v u} =>
          σ' ⟨v, .inl u⟩ = true := by
        rw [Finset.eq_univ_of_card _ hc]; exact Finset.mem_univ w
      exact (Finset.mem_filter.1 hm).2
    · intro h; simp [t, h, hdeg]
  have hT_all_false : t = 0 ↔ ∀ w : {w : V // G.Adj v w}, σ' ⟨v, .inl w⟩ = false := by
    simp only [t, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
      Bool.not_eq_true]
  have hA_all_true : a = 3 ↔ ∀ i : Fin 3, σ' ⟨v, .inr (.inl i)⟩ = true := by
    constructor
    · intro h i
      have hc : (Finset.univ.filter fun j : Fin 3 =>
          σ' ⟨v, .inr (.inl j)⟩ = true).card = Fintype.card (Fin 3) := by simpa using h
      have hm : i ∈ Finset.univ.filter fun j : Fin 3 => σ' ⟨v, .inr (.inl j)⟩ = true := by
        rw [Finset.eq_univ_of_card _ hc]; exact Finset.mem_univ i
      exact (Finset.mem_filter.1 hm).2
    · intro h; simp [a, h]
  have hA_all_false : a = 0 ↔ ∀ i : Fin 3, σ' ⟨v, .inr (.inl i)⟩ = false := by
    simp only [a, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
      Bool.not_eq_true]
  have hB_all_true : b = 3 ↔ ∀ i : Fin 3, σ' ⟨v, .inr (.inr i)⟩ = true := by
    constructor
    · intro h i
      have hc : (Finset.univ.filter fun j : Fin 3 =>
          σ' ⟨v, .inr (.inr j)⟩ = true).card = Fintype.card (Fin 3) := by simpa using h
      have hm : i ∈ Finset.univ.filter fun j : Fin 3 => σ' ⟨v, .inr (.inr j)⟩ = true := by
        rw [Finset.eq_univ_of_card _ hc]; exact Finset.mem_univ i
      exact (Finset.mem_filter.1 hm).2
    · intro h; simp [b, h]
  have hB_all_false : b = 0 ↔ ∀ i : Fin 3, σ' ⟨v, .inr (.inr i)⟩ = false := by
    simp only [b, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
      Bool.not_eq_true]
  rw [hT_all_true, hT_all_false, hA_all_true, hA_all_false, hB_all_true, hB_all_false,
    IsPerfectOnStar]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨true, h1, h2, h3⟩
    · exact ⟨false, h1, h2, h3⟩
  · rintro ⟨s, h1, h2, h3⟩
    cases s
    · exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩

/-- External cut edges of `perfectStarLift G σ` are in bijection with `cutEdges G σ`. -/
private theorem card_starExternalCutEdges_perfectLift (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (σ : V → Bool) :
    (starExternalCutEdges G (perfectStarLift G σ)).card = cutSize G σ := by
  classical
  rw [cutSize_eq]
  refine Finset.card_bij (fun e _ => Sym2.map Sigma.fst e) ?_ ?_ ?_
  · intro e he
    refine Sym2.ind (fun x y => ?_) e he
    intro hxy
    simp only [starExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk, Sym2.lift_mk] at hxy
    rcases hxy with ⟨⟨⟨-, ⟨h1, _⟩ | ⟨huv, hx, hy⟩⟩, hσ⟩, hne⟩
    · exact absurd h1 hne
    · simp only [Sym2.map_mk, mem_cutEdges_mk]
      rcases x with ⟨u, sx⟩; rcases y with ⟨v, sy⟩
      dsimp only at huv hx hy hσ
      rw [hx, hy] at hσ
      exact ⟨huv, hσ⟩
  · intro e₁ he₁ e₂ he₂ heq
    refine Sym2.ind (fun x₁ y₁ => ?_) e₁ he₁ heq
    intro h₁
    refine Sym2.ind (fun x₂ y₂ => ?_) e₂ he₂
    intro h₂ heq
    simp only [starExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk, Sym2.lift_mk] at h₁ h₂
    rcases h₁ with ⟨⟨⟨-, ⟨h, _⟩ | ⟨huv₁, hx₁, hy₁⟩⟩, -⟩, hne₁⟩
    · exact absurd h hne₁
    rcases h₂ with ⟨⟨⟨-, ⟨h, _⟩ | ⟨huv₂, hx₂, hy₂⟩⟩, -⟩, hne₂⟩
    · exact absurd h hne₂
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rcases x₁ with ⟨u₁, s₁⟩; rcases y₁ with ⟨v₁, t₁⟩
      rcases x₂ with ⟨u₂, s₂⟩; rcases y₂ with ⟨v₂, t₂⟩
      dsimp only at hu hv hx₁ hy₁ hx₂ hy₂
      rcases hu with rfl; rcases hv with rfl; rw [hx₁, hy₁, hx₂, hy₂]
    · rcases x₁ with ⟨u₁, s₁⟩; rcases y₁ with ⟨v₁, t₁⟩
      rcases x₂ with ⟨u₂, s₂⟩; rcases y₂ with ⟨v₂, t₂⟩
      dsimp only at hu hv hx₁ hy₁ hx₂ hy₂
      rcases hu with rfl; rcases hv with rfl; rw [hx₁, hy₁, hx₂, hy₂]; exact Sym2.eq_swap
  · intro e he
    refine Sym2.ind (fun u v => ?_) e he
    intro huv
    rw [mem_cutEdges_mk] at huv
    refine ⟨s(⟨u, .inl ⟨v, huv.1⟩⟩, ⟨v, .inl ⟨u, huv.1.symm⟩⟩), ?_, by simp⟩
    simp only [starExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk, Sym2.lift_mk]
    refine ⟨⟨⟨fun h => G.ne_of_adj huv.1 (congrArg Sigma.fst h), Or.inr ⟨huv.1, rfl, rfl⟩⟩,
      huv.2⟩, G.ne_of_adj huv.1⟩

/-- Exact cut size of the unique perfect lift `σ_0*`: `|cut σ_0*| = 18 n + |cut σ|`. -/
theorem cutSize_starGraph_perfectLift (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ : V → Bool) :
    cutSize (starGraph G) (perfectStarLift G σ) = 18 * Fintype.card V + cutSize G σ := by
  classical
  rw [cutSize_starGraph_split, card_starExternalCutEdges_perfectLift]
  have hint : ∀ v : V, (starInternalCutEdges G (perfectStarLift G σ) v).card = 18 := fun v =>
    (card_starInternalCutEdges_le_and_eq G hcubic (perfectStarLift G σ) v).2.2
      ⟨σ v, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  simp [hint, mul_comm]

/-- Weight dominance in each fiber `φ⁻¹(σ)`: for every `σ*`,
`|cut σ*| ≤ 18 n + |cut φ(σ*)| = |cut (perfectStarLift G (φ σ*))|`. -/
theorem cutSize_starGraph_le_perfectLift (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ' : StarVertex G → Bool) :
    cutSize (starGraph G) σ' ≤
      cutSize (starGraph G) (perfectStarLift G (starProj G σ')) := by
  classical
  set σ := starProj G σ'
  set imp : Finset V := Finset.univ.filter fun v => ¬ IsPerfectOnStar G σ' v
  -- Step 1: internal cuts ≤ 18 n - |imp|
  have hint : (∑ v : V, (starInternalCutEdges G σ' v).card) + imp.card ≤
      18 * Fintype.card V := by
    have hterm : ∀ v : V,
        (starInternalCutEdges G σ' v).card + (if ¬ IsPerfectOnStar G σ' v then 1 else 0) ≤ 18 := by
      intro v
      obtain ⟨hle, hiff⟩ := card_starInternalCutEdges_le_and_eq G hcubic σ' v
      by_cases h : IsPerfectOnStar G σ' v
      · simp only [h, not_true_eq_false, ↓reduceIte, add_zero]; exact hle
      · simp only [h, not_false_eq_true, ↓reduceIte]
        have hne : (starInternalCutEdges G σ' v).card ≠ 18 := fun heq => h (hiff.1 heq)
        omega
    calc (∑ v : V, (starInternalCutEdges G σ' v).card) + imp.card
        = ∑ v : V, ((starInternalCutEdges G σ' v).card +
            if ¬ IsPerfectOnStar G σ' v then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ _v : V, 18 := Finset.sum_le_sum fun v _ => hterm v
      _ = 18 * Fintype.card V := by simp [mul_comm]
  -- Step 2: external cuts of σ' exceed those of perfectStarLift G σ by at most |imp|
  -- Every external cut edge of σ' not in cut(σ) has an endpoint v where σ'(t_v^e) ≠ σ(v).
  let badExt : Finset (Sym2 (StarVertex G)) :=
    (starExternalCutEdges G σ').filter fun e =>
      Sym2.lift ⟨fun x y => σ x.1 = σ y.1, fun _ _ => propext eq_comm⟩ e
  let goodExt : Finset (Sym2 (StarVertex G)) :=
    (starExternalCutEdges G σ').filter fun e =>
      Sym2.lift ⟨fun x y => σ x.1 ≠ σ y.1, fun _ _ => propext ne_comm⟩ e
  have hsplit_ext : (starExternalCutEdges G σ').card = goodExt.card + badExt.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      refine Sym2.ind (fun x y => ?_) e
      simp only [goodExt, badExt, Finset.mem_union, Finset.mem_filter, Sym2.lift_mk]
      by_cases h : σ x.1 = σ y.1 <;> simp [h]
    · rw [Finset.disjoint_left]
      intro e h1 h2
      refine Sym2.ind (fun x y => ?_) e h1 h2
      intro h1 h2
      simp only [goodExt, badExt, Finset.mem_filter, Sym2.lift_mk] at h1 h2
      exact h1.2 h2.2
  -- goodExt injects into cutEdges G σ
  have hgood : goodExt.card ≤ cutSize G σ := by
    rw [cutSize_eq]
    refine Finset.card_le_card_of_injOn (Sym2.map Sigma.fst) ?_ ?_
    · intro e he
      refine Sym2.ind (fun x y => ?_) e he
      intro hxy
      simp only [Finset.mem_coe, goodExt, starExternalCutEdges, Finset.mem_filter,
        mem_cutEdges_mk, Sym2.lift_mk] at hxy
      rcases hxy with ⟨⟨⟨⟨-, ⟨h, _⟩ | ⟨huv, _, _⟩⟩, -⟩, hne⟩, hσ⟩
      · exact absurd h hne
      · simp only [Finset.mem_coe, Sym2.map_mk, mem_cutEdges_mk]
        exact ⟨huv, hσ⟩
    · intro e₁ he₁ e₂ he₂ heq
      refine Sym2.ind (fun x₁ y₁ => ?_) e₁ he₁ heq
      intro h₁
      refine Sym2.ind (fun x₂ y₂ => ?_) e₂ he₂
      intro h₂ heq
      simp only [Finset.mem_coe, goodExt, starExternalCutEdges, Finset.mem_filter,
        mem_cutEdges_mk, Sym2.lift_mk] at h₁ h₂
      rcases h₁ with ⟨⟨⟨⟨-, ⟨h, _⟩ | ⟨huv₁, hx₁, hy₁⟩⟩, -⟩, hne₁⟩, -⟩
      · exact absurd h hne₁
      rcases h₂ with ⟨⟨⟨⟨-, ⟨h, _⟩ | ⟨huv₂, hx₂, hy₂⟩⟩, -⟩, hne₂⟩, -⟩
      · exact absurd h hne₂
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rcases x₁ with ⟨u₁, s₁⟩; rcases y₁ with ⟨v₁, t₁⟩
        rcases x₂ with ⟨u₂, s₂⟩; rcases y₂ with ⟨v₂, t₂⟩
        dsimp only at hu hv hx₁ hy₁ hx₂ hy₂
        rcases hu with rfl; rcases hv with rfl; rw [hx₁, hy₁, hx₂, hy₂]
      · rcases x₁ with ⟨u₁, s₁⟩; rcases y₁ with ⟨v₁, t₁⟩
        rcases x₂ with ⟨u₂, s₂⟩; rcases y₂ with ⟨v₂, t₂⟩
        dsimp only at hu hv hx₁ hy₁ hx₂ hy₂
        rcases hu with rfl; rcases hv with rfl; rw [hx₁, hy₁, hx₂, hy₂]; exact Sym2.eq_swap
  -- badExt injects into imp: each bad external edge has an endpoint v with σ'(t_v^e) ≠ σ(v),
  -- and each v ∈ imp has AT MOST ONE terminal disagreeing with its majority σ(v)!
  have hbad_disagree : ∀ e ∈ badExt, ∃ x : StarVertex G, x ∈ e ∧ σ' x ≠ σ x.1 := by
    intro e he
    refine Sym2.ind (fun x y => ?_) e he
    intro hxy
    simp only [badExt, starExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk,
      Sym2.lift_mk] at hxy
    by_cases hx : σ' x = σ x.1
    · refine ⟨y, Sym2.mem_mk_right x y, ?_⟩
      intro hy
      exact hxy.1.1.2 (hx.trans (hxy.2.trans hy.symm))
    · exact ⟨x, Sym2.mem_mk_left x y, hx⟩
  -- For any v, at most one terminal in T_v disagrees with σ(v); if v is perfect, zero disagree.
  have hterm_uniq : ∀ v : V, ∀ w₁ w₂ : {w : V // G.Adj v w},
      σ' ⟨v, .inl w₁⟩ ≠ σ v → σ' ⟨v, .inl w₂⟩ ≠ σ v → w₁ = w₂ := by
    intro v w₁ w₂ h1 h2
    by_contra hne
    have hdeg := card_adj_eq_three G hcubic v
    let F_t := Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true
    let F_f := Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = false
    have htot : F_t.card + F_f.card = 3 := by
      rw [← hdeg, ← Finset.card_union_of_disjoint]
      · congr 1; ext w; cases σ' ⟨v, .inl w⟩ <;> simp [F_t, F_f]
      · rw [Finset.disjoint_left]; intro w hw1 hw2
        simp only [F_t, F_f, Finset.mem_filter] at hw1 hw2
        rw [hw1.2] at hw2; cases hw2.2
    cases hσv : σ v
    · have hlt : F_t.card < 2 := by
        have : decide (2 ≤ F_t.card) = false := hσv
        simpa using this
      have hsub : ({w₁, w₂} : Finset {w : V // G.Adj v w}) ⊆ F_t := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · simp only [F_t, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h' : σ' ⟨v, .inl w⟩ <;> simp_all
        · simp only [F_t, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h' : σ' ⟨v, .inl w⟩ <;> simp_all
      have h2le : 2 ≤ F_t.card := by
        rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
      omega
    · have hge : 2 ≤ F_t.card := by
        have : decide (2 ≤ F_t.card) = true := hσv
        simpa using this
      have hsub : ({w₁, w₂} : Finset {w : V // G.Adj v w}) ⊆ F_f := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · simp only [F_f, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h' : σ' ⟨v, .inl w⟩ <;> simp_all
        · simp only [F_f, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h' : σ' ⟨v, .inl w⟩ <;> simp_all
      have h2le : 2 ≤ F_f.card := by
        rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
      omega
  have hbad : badExt.card ≤ imp.card := by
    by_cases hbe : badExt.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.1 hbe, Finset.card_empty]; exact Nat.zero_le _
    let pick : ∀ e, e ∈ badExt → StarVertex G := fun e he => (hbad_disagree e he).choose
    obtain ⟨e₀, he₀⟩ := hbe
    refine Finset.card_le_card_of_injOn (fun e => if he : e ∈ badExt then (pick e he).1 else
      (pick e₀ he₀).1) ?_ ?_
    · intro e he
      have he' : e ∈ badExt := he
      simp only [Finset.mem_coe, dite_eq_left he', imp, Finset.mem_filter, Finset.mem_univ,
        true_and]
      intro hperf
      obtain ⟨hx_mem, hx_ne⟩ := (hbad_disagree e he').choose_spec
      set x := pick e he'
      have hmem' : x ∈ e := hx_mem
      have hx_term : ∃ w : {w : V // G.Adj x.1 w}, x.2 = .inl w := by
        refine Sym2.ind (fun a b => ?_) e he' hmem'
        intro hab hmem
        simp only [badExt, starExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk,
          Sym2.lift_mk] at hab
        rcases hab with ⟨⟨⟨⟨-, ⟨h, _⟩ | ⟨huv, ha, hb⟩⟩, -⟩, hne⟩, -⟩
        · exact absurd h hne
        · rw [Sym2.mem_iff] at hmem
          rcases hmem with hxa | hxb
          · rw [hxa]; exact ⟨⟨b.1, huv⟩, ha⟩
          · rw [hxb]; exact ⟨⟨a.1, huv.symm⟩, hb⟩
      obtain ⟨w, hw⟩ := hx_term
      obtain ⟨s, hT, -, -⟩ := hperf
      have hσ_eq : σ x.1 = s := by
        have hdeg : Fintype.card {w : V // G.Adj x.1 w} = 3 := by
          rw [← hcubic x.1, SimpleGraph.degree, ← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun w => ⟨w.1, (G.mem_neighborFinset _ w.1).2 w.2⟩
              invFun := fun w => ⟨w.1, (G.mem_neighborFinset _ w.1).1 w.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        change decide (2 ≤ (Finset.univ.filter fun u : {u : V // G.Adj x.1 u} =>
          σ' ⟨x.1, .inl u⟩ = true).card) = s
        cases s
        · simp [hT]
        · simp [hT, hdeg]
      have hx_eq : σ' x = s := by
        rcases x with ⟨v, sl⟩
        dsimp only at hw hT
        rw [hw]
        exact hT w
      exact hx_ne (hx_eq.trans hσ_eq.symm)
    · intro e₁ he₁ e₂ he₂ heq
      have he₁' : e₁ ∈ badExt := he₁
      have he₂' : e₂ ∈ badExt := he₂
      simp only [dite_eq_left he₁', dite_eq_left he₂'] at heq
      obtain ⟨hm₁, hn₁⟩ := (hbad_disagree e₁ he₁').choose_spec
      obtain ⟨hm₂, hn₂⟩ := (hbad_disagree e₂ he₂').choose_spec
      set x₁ := pick e₁ he₁'
      set x₂ := pick e₂ he₂'
      -- Each external edge `e` containing `x` is uniquely determined by `x` (since external edges
      -- are a matching on terminals!).
      have hextr : ∀ e (he : e ∈ badExt) (x : StarVertex G), x ∈ e →
          ∃ (w : {w : V // G.Adj x.1 w}),
            x.2 = .inl w ∧ e = s(⟨x.1, .inl w⟩, ⟨w.1, .inl ⟨x.1, w.2.symm⟩⟩) := by
        intro e he x hmem
        refine Sym2.ind (fun a b => ?_) e he hmem
        intro hab hmem
        simp only [badExt, starExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk,
          Sym2.lift_mk] at hab
        rcases hab with ⟨⟨⟨⟨-, ⟨h, _⟩ | ⟨huv, ha, hb⟩⟩, -⟩, hne⟩, -⟩
        · exact absurd h hne
        · rw [Sym2.mem_iff] at hmem
          rcases hmem with hxa | hxb
          · subst hxa; refine ⟨⟨b.1, huv⟩, ha, ?_⟩
            rcases x with ⟨u, s⟩; rcases b with ⟨v, t⟩
            dsimp only at ha hb ⊢; rw [ha, hb]
          · subst hxb; refine ⟨⟨a.1, huv.symm⟩, hb, ?_⟩
            rcases a with ⟨u, s⟩; rcases x with ⟨v, t⟩
            dsimp only at ha hb ⊢; rw [ha, hb]; exact Sym2.eq_swap
      obtain ⟨w₁, hw₁, he₁_eq⟩ := hextr e₁ he₁' x₁ hm₁
      obtain ⟨w₂, hw₂, he₂_eq⟩ := hextr e₂ he₂' x₂ hm₂
      have hheq : x₁.1 = x₂.1 := heq
      have hteq : ∀ (v₁ v₂ : V) (sl₁ : StarSlot G v₁) (sl₂ : StarSlot G v₂)
          (w₁ : {w : V // G.Adj v₁ w}) (w₂ : {w : V // G.Adj v₂ w}),
          v₁ = v₂ → sl₁ = .inl w₁ → sl₂ = .inl w₂ →
          σ' ⟨v₁, sl₁⟩ ≠ σ v₁ → σ' ⟨v₂, sl₂⟩ ≠ σ v₂ →
          s((⟨v₁, .inl w₁⟩ : StarVertex G), (⟨w₁.1, .inl ⟨v₁, w₁.2.symm⟩⟩ : StarVertex G)) =
            s((⟨v₂, .inl w₂⟩ : StarVertex G), (⟨w₂.1, .inl ⟨v₂, w₂.2.symm⟩⟩ : StarVertex G)) := by
        rintro v₁ _ _ _ w₁ w₂ rfl rfl rfl h1 h2
        rw [hterm_uniq v₁ w₁ w₂ h1 h2]
      exact he₁_eq.trans ((hteq x₁.1 x₂.1 x₁.2 x₂.2 w₁ w₂ hheq hw₁ hw₂ hn₁ hn₂).trans he₂_eq.symm)
  rw [cutSize_starGraph_split, cutSize_starGraph_perfectLift G hcubic σ, hsplit_ext]
  omega

variable [DecidableEq V]

/-- Fiber partition function `Z_σ(G*, μ) = ∑_{σ* ∈ φ⁻¹(σ)} wt(σ*)`. -/
@[expose] noncomputable def starFiberPartition (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ)
    (σ : V → Bool) : ℝ :=
  ∑ σ' ∈ Finset.univ.filter (fun τ : StarVertex G → Bool => starProj G τ = σ),
    isingWeight (starGraph G) μ σ'

/-- Decomposition `Z(G*, μ) = ∑_σ Z_σ(G*, μ)`. -/
theorem sum_starFiberPartition (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    ∑ σ : V → Bool, starFiberPartition G μ σ = isingPartition (starGraph G) μ := by
  classical
  unfold starFiberPartition
  rw [isingPartition_eq, ← Finset.sum_biUnion]
  · congr 1
    ext σ'
    simp
  · intro σ₁ _ σ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ' h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Fiber cardinality `|φ⁻¹(σ)| = 2 ^ (8 n)` for a cubic graph `G` on `n` vertices. -/
theorem card_starFiber (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ : V → Bool) :
    (Finset.univ.filter fun τ : StarVertex G → Bool => starProj G τ = σ).card =
      2 ^ (8 * Fintype.card V) := by
  classical
  -- Factor `τ : (Σ v, StarSlot G v) → Bool` into `∀ v, StarSlot G v → Bool`.
  let e : (StarVertex G → Bool) ≃ (∀ v : V, StarSlot G v → Bool) :=
    { toFun := fun τ v s => τ ⟨v, s⟩, invFun := fun f x => f x.1 x.2,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h1 : (Finset.univ.filter fun τ : StarVertex G → Bool => starProj G τ = σ).card =
      (Fintype.piFinset fun v : V =>
        Finset.univ.filter fun f : StarSlot G v → Bool =>
          decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} =>
            f (.inl w) = true).card) = σ v).card := by
    refine Finset.card_bij (fun τ _ => e τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      rw [Fintype.mem_piFinset]
      intro v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact congrFun hτ v
    · intro τ₁ _ τ₂ _ h
      exact e.injective h
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext v
      exact (Finset.mem_filter.1 (hf v)).2
  rw [h1, Fintype.card_piFinset]
  have hloc : ∀ v : V,
      (Finset.univ.filter fun f : StarSlot G v → Bool =>
        decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} =>
          f (.inl w) = true).card) = σ v).card = 2 ^ 8 := by
    intro v
    have hdeg := card_adj_eq_three G hcubic v
    let eT : {w : V // G.Adj v w} ≃ Fin 3 := Fintype.equivFinOfCardEq hdeg
    let eS : (StarSlot G v → Bool) ≃ ((Fin 3 → Bool) × (Fin 3 ⊕ Fin 3 → Bool)) :=
      { toFun := fun f => (fun i => f (.inl (eT.symm i)), fun j => f (.inr j))
        invFun := fun p => Sum.elim (fun w => p.1 (eT w)) p.2
        left_inv := fun f => by funext s; rcases s with w | j <;> simp
        right_inv := fun p => by
          refine Prod.ext ?_ rfl
          funext i; simp }
    have h2 : (Finset.univ.filter fun f : StarSlot G v → Bool =>
          decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} =>
            f (.inl w) = true).card) = σ v).card =
        ((Finset.univ.filter fun g : Fin 3 → Bool =>
          decide (2 ≤ (Finset.univ.filter fun i : Fin 3 => g i = true).card) = σ v) ×ˢ
          (Finset.univ : Finset (Fin 3 ⊕ Fin 3 → Bool))).card := by
      refine Finset.card_bij (fun f _ => eS f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        have hceq : (Finset.univ.filter fun i : Fin 3 => (eS f).1 i = true).card =
            (Finset.univ.filter fun w : {w : V // G.Adj v w} => f (.inl w) = true).card := by
          refine Finset.card_bij (fun i _ => eT.symm i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi
          · intro _ _ _ _ h; exact eT.symm.injective h
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact ⟨eT w, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, eS,
              Equiv.coe_fn_mk, Equiv.symm_apply_apply]; exact hw, eT.symm_apply_apply w⟩
        rw [hceq, hf]
      · intro _ _ _ _ h; exact eS.injective h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hp
        refine ⟨eS.symm p, ?_, eS.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hceq : (Finset.univ.filter fun w : {w : V // G.Adj v w} =>
            eS.symm p (.inl w) = true).card =
            (Finset.univ.filter fun i : Fin 3 => p.1 i = true).card := by
          refine Finset.card_bij (fun w _ => eT w) ?_ ?_ ?_
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact hw
          · intro _ _ _ _ h; exact eT.injective h
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨eT.symm i, by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              simpa [eS] using hi, eT.apply_symm_apply i⟩
        rw [hceq, hp]
    rw [h2, Finset.card_product]
    have h4 : (Finset.univ.filter fun g : Fin 3 → Bool =>
        decide (2 ≤ (Finset.univ.filter fun i : Fin 3 => g i = true).card) = σ v).card = 4 := by
      cases σ v <;> decide
    have h64 : (Finset.univ : Finset (Fin 3 ⊕ Fin 3 → Bool)).card = 64 := by decide
    rw [h4, h64]; norm_num
  simp only [hloc, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

/-- **Sandwich inequality (`eq:Zsandwich`, Section 3)**:
`μ ^ (18 n + |cut σ|) ≤ Z_σ(G*, μ) ≤ 2 ^ (8 n) * μ ^ (18 n + |cut σ|)` for `μ ≥ 1`. -/
theorem starFiberPartition_sandwich (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {μ : ℝ} (hμ : 1 ≤ μ) (σ : V → Bool) :
    μ ^ (18 * Fintype.card V + cutSize G σ) ≤ starFiberPartition G μ σ ∧
    starFiberPartition G μ σ ≤
      (2 : ℝ) ^ (8 * Fintype.card V) * μ ^ (18 * Fintype.card V + cutSize G σ) := by
  classical
  have hμ0 : 0 ≤ μ := zero_le_one.trans hμ
  set F := Finset.univ.filter fun τ : StarVertex G → Bool => starProj G τ = σ
  constructor
  · have hmem : perfectStarLift G σ ∈ F := by
      simp [F, starProj_perfectStarLift G hcubic σ]
    have hsingle := Finset.single_le_sum (s := F)
      (f := fun τ => isingWeight (starGraph G) μ τ)
      (fun τ _ => pow_nonneg hμ0 _) hmem
    rw [isingWeight_eq, cutSize_starGraph_perfectLift G hcubic σ] at hsingle
    exact hsingle
  · calc starFiberPartition G μ σ
        = ∑ τ ∈ F, isingWeight (starGraph G) μ τ := rfl
      _ ≤ ∑ _τ ∈ F, μ ^ (18 * Fintype.card V + cutSize G σ) := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          have hproj : starProj G τ = σ := (Finset.mem_filter.1 hτ).2
          have hle := cutSize_starGraph_le_perfectLift G hcubic τ
          rw [hproj, cutSize_starGraph_perfectLift G hcubic σ] at hle
          exact pow_le_pow_right₀ hμ hle
      _ = (F.card : ℝ) * μ ^ (18 * Fintype.card V + cutSize G σ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ (8 * Fintype.card V) * μ ^ (18 * Fintype.card V + cutSize G σ) := by
          rw [card_starFiber G hcubic σ]
          push_cast
          rfl

/-- **Equation (`eq:lbZ`, Section 3)**: when `V` is nonempty and `c < C = maxCutSize G`,
`2 * μ ^ (18 n + C) ≤ ∑_{|cut σ| > c} Z_σ(G*, μ)`. -/
theorem two_mul_le_sum_starFiberPartition_gt [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {μ : ℝ} (hμ : 1 ≤ μ) {c : ℕ} (hc : c < maxCutSize G) :
    2 * μ ^ (18 * Fintype.card V + maxCutSize G) ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => c < cutSize G σ),
        starFiberPartition G μ σ := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := exists_cutSize_eq_maxCutSize G
  let σ₁ : V → Bool := fun v => !σ₀ v
  have hne : σ₀ ≠ σ₁ := by
    intro h
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hv := congrFun h v₀
    dsimp only [σ₁] at hv
    cases h0 : σ₀ v₀ <;> simp [h0] at hv
  have hσ₁ : cutSize G σ₁ = maxCutSize G := by
    rw [cutSize_comp_not, hσ₀]
  have hsub : ({σ₀, σ₁} : Finset (V → Bool)) ⊆
      Finset.univ.filter (fun σ : V → Bool => c < cutSize G σ) := by
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hσ with rfl | rfl <;> omega
  have hnonneg : ∀ σ : V → Bool, 0 ≤ starFiberPartition G μ σ := fun σ =>
    Finset.sum_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hμ) _
  calc 2 * μ ^ (18 * Fintype.card V + maxCutSize G)
      = μ ^ (18 * Fintype.card V + cutSize G σ₀) +
        μ ^ (18 * Fintype.card V + cutSize G σ₁) := by rw [hσ₀, hσ₁]; ring
    _ ≤ starFiberPartition G μ σ₀ + starFiberPartition G μ σ₁ :=
        add_le_add (starFiberPartition_sandwich G hcubic hμ σ₀).1
          (starFiberPartition_sandwich G hcubic hμ σ₁).1
    _ = ∑ σ ∈ ({σ₀, σ₁} : Finset (V → Bool)), starFiberPartition G μ σ := by
        rw [Finset.sum_pair hne]
    _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => c < cutSize G σ),
          starFiberPartition G μ σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ => hnonneg σ

/-- **Equation (`eq:ubZ`, Section 3)**:
`∑_{|cut σ| ≤ c} Z_σ(G*, μ) ≤ 2 ^ (9 n) * μ ^ (18 n + c)`. -/
theorem sum_starFiberPartition_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {μ : ℝ} (hμ : 1 ≤ μ) (c : ℕ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => cutSize G σ ≤ c),
        starFiberPartition G μ σ ≤
      (2 : ℝ) ^ (9 * Fintype.card V) * μ ^ (18 * Fintype.card V + c) := by
  classical
  calc ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => cutSize G σ ≤ c),
          starFiberPartition G μ σ
      ≤ ∑ _σ ∈ Finset.univ.filter (fun σ : V → Bool => cutSize G σ ≤ c),
          (2 : ℝ) ^ (8 * Fintype.card V) * μ ^ (18 * Fintype.card V + c) := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        have hle : cutSize G σ ≤ c := (Finset.mem_filter.1 hσ).2
        exact (starFiberPartition_sandwich G hcubic hμ σ).2.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ (by omega)) (by positivity))
    _ ≤ ∑ _σ : V → Bool, (2 : ℝ) ^ (8 * Fintype.card V) * μ ^ (18 * Fintype.card V + c) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = (2 : ℝ) ^ (Fintype.card V) *
          ((2 : ℝ) ^ (8 * Fintype.card V) * μ ^ (18 * Fintype.card V + c)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
        push_cast; rfl
    _ = (2 : ℝ) ^ (9 * Fintype.card V) * μ ^ (18 * Fintype.card V + c) := by
        rw [← mul_assoc, ← pow_add, show Fintype.card V + 8 * Fintype.card V =
          9 * Fintype.card V by omega]

/-- **Equation (`eq:bvsb'`, Section 3)** for the concrete Berman–Karpinski parameters:
if `10 ≤ n`, `n ≤ C`, `1000 * c ≤ 997 * C`, and `2 ^ 3067 ≤ μ`, then
`2 ^ (9 * n + 2) * μ ^ (18 * n + c) ≤ μ ^ (18 * n + C)`. -/
theorem star_gap_ineq_0997 {n C c : ℕ} {μ : ℝ} (hn : 10 ≤ n) (hCn : n ≤ C)
    (hc : 1000 * c ≤ 997 * C) (hμ : (2 : ℝ) ^ 3067 ≤ μ) :
    (2 : ℝ) ^ (9 * n + 2) * μ ^ (18 * n + c) ≤ μ ^ (18 * n + C) := by
  have h1 : 3 * n ≤ 1000 * (C - c) := by omega
  have h2 : 1000 * (9 * n + 2) ≤ 3067 * (3 * n) := by omega
  have h3 : 9 * n + 2 ≤ 3067 * (C - c) := by
    have : 1000 * (9 * n + 2) ≤ 3067 * (1000 * (C - c)) :=
      h2.trans (Nat.mul_le_mul_left 3067 h1)
    omega
  have hcC : c ≤ C := by omega
  have hμ1 : (1 : ℝ) ≤ μ := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hμ
  calc (2 : ℝ) ^ (9 * n + 2) * μ ^ (18 * n + c)
      ≤ (2 : ℝ) ^ (3067 * (C - c)) * μ ^ (18 * n + c) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h3) (by positivity)
    _ = ((2 : ℝ) ^ 3067) ^ (C - c) * μ ^ (18 * n + c) := by rw [pow_mul]
    _ ≤ μ ^ (C - c) * μ ^ (18 * n + c) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hμ _) (by positivity)
    _ = μ ^ (18 * n + C) := by rw [← pow_add, show C - c + (18 * n + c) = 18 * n + C by omega]

/-- High-probability Gibbs cut bound on `G*`: whenever `2 ^ (9 n + 2) * μ ^ (18 n + c) ≤
μ ^ (18 n + C)` with `c < C = maxCutSize G`, a configuration drawn from `gibbsPMF (starGraph G) μ`
projects via `starProj` to a cut of size `> c` with probability at least `3 / 4`. -/
theorem gibbs_prob_large_cut_starGraph [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {μ : ℝ} (hμ : 1 ≤ μ) {c : ℕ}
    (hc : c < maxCutSize G)
    (hgap : (2 : ℝ) ^ (9 * Fintype.card V + 2) * μ ^ (18 * Fintype.card V + c) ≤
      μ ^ (18 * Fintype.card V + maxCutSize G)) :
    (3 / 4 : ℝ) ≤
      ∑ σ' ∈ Finset.univ.filter (fun τ : StarVertex G → Bool => c < cutSize G (starProj G τ)),
        (gibbsPMF (starGraph G) (zero_lt_one.trans_le hμ) σ').toReal := by
  classical
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ
  set Z := isingPartition (starGraph G) μ
  have hZ : 0 < Z := isingPartition_pos (starGraph G) hμ0
  set Z_hi := ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => c < cutSize G σ),
    starFiberPartition G μ σ
  set Z_lo := ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => cutSize G σ ≤ c),
    starFiberPartition G μ σ
  have hZ_eq : Z = Z_hi + Z_lo := by
    change isingPartition (starGraph G) μ = Z_hi + Z_lo
    rw [← sum_starFiberPartition G μ, ← Finset.sum_union]
    · congr 1; ext σ
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    · rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      omega
  have hhi_lb : 2 * μ ^ (18 * Fintype.card V + maxCutSize G) ≤ Z_hi :=
    two_mul_le_sum_starFiberPartition_gt G hcubic hμ hc
  have hlo_ub : Z_lo ≤ (2 : ℝ) ^ (9 * Fintype.card V) * μ ^ (18 * Fintype.card V + c) :=
    sum_starFiberPartition_le G hcubic hμ c
  have hratio : 4 * Z_lo ≤ Z_hi := by
    have h4 : 4 * (2 : ℝ) ^ (9 * Fintype.card V) = (2 : ℝ) ^ (9 * Fintype.card V + 2) := by
      rw [pow_add]; ring
    have hpow0 : 0 ≤ μ ^ (18 * Fintype.card V + maxCutSize G) := pow_nonneg hμ0.le _
    have hlo4 : 4 * Z_lo ≤ (2 : ℝ) ^ (9 * Fintype.card V + 2) * μ ^ (18 * Fintype.card V + c) := by
      rw [← h4, mul_assoc]; exact mul_le_mul_of_nonneg_left hlo_ub (by norm_num)
    linarith
  have hsum_hi :
      ∑ σ' ∈ Finset.univ.filter (fun τ : StarVertex G → Bool => c < cutSize G (starProj G τ)),
        (gibbsPMF (starGraph G) hμ0 σ').toReal = Z_hi / Z := by
    simp only [gibbsPMF_toReal, ← Finset.sum_div]
    congr 1
    unfold Z_hi starFiberPartition
    rw [← Finset.sum_biUnion]
    · congr 1; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨starProj G τ, h, rfl⟩, fun ⟨σ, hσ, heq⟩ => heq ▸ hσ⟩
    · intro σ₁ _ σ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro τ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hsum_hi, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hZ]
  linarith

/-- Factor-2 partition-function separation on `G*` (Section 3, end of proof of Theorem 3):
an estimate `Ztilde ∈ [Z/2, 2 Z]` satisfies `μ ^ (18 n + C) ≤ Ztilde` when `C ≤ maxCutSize G`,
and `Ztilde ≤ (1/2) * μ ^ (18 n + C)` when `maxCutSize G ≤ c`. -/
theorem partition_approx_two_separates_starGraph [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {μ Ztilde : ℝ} (hμ : 1 ≤ μ)
    (happrox : (1 / 2 : ℝ) * isingPartition (starGraph G) μ ≤ Ztilde ∧
      Ztilde ≤ 2 * isingPartition (starGraph G) μ)
    {C c : ℕ} (hgap : (2 : ℝ) ^ (9 * Fintype.card V + 2) * μ ^ (18 * Fintype.card V + c) ≤
      μ ^ (18 * Fintype.card V + C)) :
    (C ≤ maxCutSize G → μ ^ (18 * Fintype.card V + C) ≤ Ztilde) ∧
    (maxCutSize G ≤ c → Ztilde ≤ (1 / 2 : ℝ) * μ ^ (18 * Fintype.card V + C)) := by
  classical
  have hμ0 : 0 ≤ μ := zero_le_one.trans hμ
  constructor
  · intro hC
    obtain ⟨σ₀, hσ₀⟩ := exists_cutSize_eq_maxCutSize G
    let σ₁ : V → Bool := fun v => !σ₀ v
    have hne : σ₀ ≠ σ₁ := by
      intro h; obtain ⟨v₀⟩ := ‹Nonempty V›
      have hv := congrFun h v₀; dsimp only [σ₁] at hv
      cases h0 : σ₀ v₀ <;> simp [h0] at hv
    have hσ₁ : cutSize G σ₁ = maxCutSize G := by rw [cutSize_comp_not, hσ₀]
    have hZ : 2 * μ ^ (18 * Fintype.card V + C) ≤ isingPartition (starGraph G) μ := by
      rw [← sum_starFiberPartition]
      calc 2 * μ ^ (18 * Fintype.card V + C)
          ≤ μ ^ (18 * Fintype.card V + cutSize G σ₀) +
            μ ^ (18 * Fintype.card V + cutSize G σ₁) := by
            have h1 : μ ^ (18 * Fintype.card V + C) ≤
                μ ^ (18 * Fintype.card V + cutSize G σ₀) :=
              pow_le_pow_right₀ hμ (by omega)
            have h2 : μ ^ (18 * Fintype.card V + C) ≤
                μ ^ (18 * Fintype.card V + cutSize G σ₁) :=
              pow_le_pow_right₀ hμ (by omega)
            linarith
        _ ≤ starFiberPartition G μ σ₀ + starFiberPartition G μ σ₁ :=
            add_le_add (starFiberPartition_sandwich G hcubic hμ σ₀).1
              (starFiberPartition_sandwich G hcubic hμ σ₁).1
        _ = ∑ σ ∈ ({σ₀, σ₁} : Finset (V → Bool)), starFiberPartition G μ σ :=
            (Finset.sum_pair hne).symm
        _ ≤ ∑ σ : V → Bool, starFiberPartition G μ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hμ0 _
    linarith [happrox.1]
  · intro hc
    have hZ : isingPartition (starGraph G) μ ≤
        (2 : ℝ) ^ (9 * Fintype.card V) * μ ^ (18 * Fintype.card V + c) := by
      rw [← sum_starFiberPartition]
      have hall : (Finset.univ : Finset (V → Bool)) =
          Finset.univ.filter fun σ : V → Bool => cutSize G σ ≤ c := by
        ext σ; simp [(cutSize_le_maxCutSize G σ).trans hc]
      rw [hall]
      exact sum_starFiberPartition_le G hcubic hμ c
    have h4 : 4 * (2 : ℝ) ^ (9 * Fintype.card V) = (2 : ℝ) ^ (9 * Fintype.card V + 2) := by
      rw [pow_add]; ring
    have hmul : 2 * ((2 : ℝ) ^ (9 * Fintype.card V) * μ ^ (18 * Fintype.card V + c)) =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (9 * Fintype.card V + 2) * μ ^ (18 * Fintype.card V + c)) := by
      rw [← h4]; ring
    linarith [happrox.2, hZ, hgap, hmul]

end StarGadget

end Papers.arxiv_2602_14915
