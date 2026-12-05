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
# The `G†` gadget (Section 5) and partition-function sandwich bounds

This module constructs the `K_{3,3}` vertex-replacement gadget `dagGraph G` (`G†`, Section 5 of
arXiv:2602.14915) for any finite cubic graph `G`, proves that `dagGraph G` is a spanning subgraph
of a line graph of maximum degree at most `6`, and establishes the partition-function sandwich
bounds, high-probability Gibbs cut bound, and factor-2 partition-function separation needed for
Corollary 5.
-/

public section

open scoped BigOperators ENNReal
open Finset SimpleGraph Combinatorics

namespace Papers.arxiv_2602_14915

/-! ### The `G†` gadget (Section 5, subgraphs of line graphs of maximum degree 6) -/

section DagGadget

variable {V : Type*} [Fintype V]

/-- Local vertex slot inside the gadget `J_v = T_v ⊔ A_v` (`K_{3,3}`) of Section 5. -/
abbrev DagSlot (G : SimpleGraph V) (v : V) :=
  {w : V // G.Adj v w} ⊕ Fin 3

/-- Vertex type `V(G†) = ⨆_v (T_v ⊔ A_v)` of the transformed graph `G†`. -/
abbrev DagVertex (G : SimpleGraph V) :=
  Σ v : V, DagSlot G v

/-- Adjacency predicate on `DagVertex G`: complete bipartite `K_{3,3}` between `T_v` and `A_v`
within each `J_v`, plus external edges `{t_u^e, t_v^e}` for `e = {u, v} ∈ E(G)`. -/
@[expose] def dagGraphAdj (G : SimpleGraph V) (x y : DagVertex G) : Prop :=
  x ≠ y ∧
    ((x.1 = y.1 ∧ ((x.2.isLeft ∧ y.2.isRight) ∨ (x.2.isRight ∧ y.2.isLeft))) ∨
     (∃ (hxy : G.Adj x.1 y.1),
        x.2 = .inl ⟨y.1, hxy⟩ ∧ y.2 = .inl ⟨x.1, hxy.symm⟩))

omit [Fintype V] in
/-- Explicit characterization of `dagGraphAdj`. -/
theorem dagGraphAdj_eq (G : SimpleGraph V) (x y : DagVertex G) :
    dagGraphAdj G x y ↔
      x ≠ y ∧
        ((x.1 = y.1 ∧ ((x.2.isLeft ∧ y.2.isRight) ∨ (x.2.isRight ∧ y.2.isLeft))) ∨
         (∃ (hxy : G.Adj x.1 y.1),
            x.2 = .inl ⟨y.1, hxy⟩ ∧ y.2 = .inl ⟨x.1, hxy.symm⟩)) := Iff.rfl

/-- The transformed graph `G†` of Section 5. -/
@[expose] def dagGraph (G : SimpleGraph V) : SimpleGraph (DagVertex G) where
  Adj := dagGraphAdj G
  symm := ⟨by
    rintro ⟨u, s⟩ ⟨v, t⟩ ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨huv, hbp⟩ | ⟨huv, hs, ht⟩
    · left
      refine ⟨huv.symm, ?_⟩
      rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    · right
      exact ⟨huv.symm, ht, hs⟩
⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance instDecidableRelDagGraphAdj (G : SimpleGraph V) :
    DecidableRel (dagGraph G).Adj :=
  Classical.decRel _

private theorem card_adj_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Fintype.card {w : V // G.Adj v w} = G.degree v := by
  rw [SimpleGraph.degree, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun w => ⟨w.1, (G.mem_neighborFinset v w.1).2 w.2⟩
      invFun := fun w => ⟨w.1, (G.mem_neighborFinset v w.1).1 w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem card_adj_eq_three_dag (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (v : V) :
    Fintype.card {w : V // G.Adj v w} = 3 :=
  (card_adj_eq_degree G v).trans (hcubic v)

/-- Cardinality `|V(G†)| = 6 |V(G)|` for a cubic graph `G`. -/
theorem card_dagVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) :
    Fintype.card (DagVertex G) = 6 * Fintype.card V := by
  classical
  rw [Fintype.card_sigma]
  have hv : ∀ v : V, Fintype.card (DagSlot G v) = 6 := fun v => by
    simp only [DagSlot, Fintype.card_sum, Fintype.card_fin]
    rw [card_adj_eq_degree G v, hcubic v]
  simp [hv, mul_comm]

/-- Base simple graph `H` whose line graph contains `dagGraph G` as a spanning subgraph and has
maximum degree `6`: subdivide every edge `e ∈ E(G)` by a midpoint `mid e`, and attach `3` pendant
leaves `leaf v i` to each `v ∈ V(G)`. -/
private inductive DagBase (G : SimpleGraph V) where
  | orig : V → DagBase G
  | mid : G.edgeSet → DagBase G
  | leaf : V → Fin 3 → DagBase G

private def dagBaseGraph (G : SimpleGraph V) : SimpleGraph (DagBase G) where
  Adj a b :=
    (∃ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) ∧ ((a = .orig v ∧ b = .mid e) ∨
      (a = .mid e ∧ b = .orig v))) ∨
    (∃ v i, (a = .orig v ∧ b = .leaf v i) ∨ (a = .leaf v i ∧ b = .orig v))
  symm := ⟨by
    rintro a b (⟨v, e, hve, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨v, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨v, e, hve, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨v, e, hve, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨v, i, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨v, i, Or.inl ⟨rfl, rfl⟩⟩
⟩
  loopless := ⟨by
    rintro a (⟨v, e, _, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ | ⟨v, i, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩) <;> cases h⟩

/-- The supergraph `L` on `DagVertex G` obtained by replacing each `K_{3,3}` in `G†` with `K_6`.
It is isomorphic to `(dagBaseGraph G).lineGraph` and has maximum degree `6`. -/
private def dagLineSuper (G : SimpleGraph V) : SimpleGraph (DagVertex G) where
  Adj x y :=
    x ≠ y ∧
      (x.1 = y.1 ∨
       ∃ (hxy : G.Adj x.1 y.1), x.2 = .inl ⟨y.1, hxy⟩ ∧ y.2 = .inl ⟨x.1, hxy.symm⟩)
  symm := ⟨by
    rintro ⟨u, s⟩ ⟨v, t⟩ ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with huv | ⟨huv, hs, ht⟩
    · exact Or.inl huv.symm
    · exact Or.inr ⟨huv.symm, ht, hs⟩
⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `dagGraph G` is a spanning subgraph of a line graph of maximum degree at most `6`
(Section 5). -/
theorem isSubgraphOfLineGraphMaxDeg_dagGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) :
    IsSubgraphOfLineGraphMaxDeg (dagGraph G) 6 := by
  classical
  refine ⟨dagLineSuper G, Classical.decRel _, ?_, ?_, ?_⟩
  · -- dagGraph G ≤ dagLineSuper G
    rintro x y ⟨hne, ⟨huv, _⟩ | hex⟩
    · exact ⟨hne, Or.inl huv⟩
    · exact ⟨hne, Or.inr hex⟩
  · -- IsLineGraph (dagLineSuper G)
    let toEdge : DagVertex G → (dagBaseGraph G).edgeSet
      | ⟨v, .inl ⟨w, hvw⟩⟩ =>
          ⟨s(.orig v, .mid ⟨s(v, w), hvw⟩),
            (dagBaseGraph G).mem_edgeSet.2
              (Or.inl ⟨v, ⟨s(v, w), hvw⟩, Sym2.mem_mk_left v w, Or.inl ⟨rfl, rfl⟩⟩)⟩
      | ⟨v, .inr i⟩ =>
          ⟨s(.orig v, .leaf v i), (dagBaseGraph G).mem_edgeSet.2 (Or.inr ⟨v, i, Or.inl ⟨rfl, rfl⟩⟩)⟩
    have hinj : Function.Injective toEdge := by
      rintro ⟨u, ⟨w₁, huw₁⟩ | i₁⟩ ⟨v, ⟨w₂, hvw₂⟩ | i₂⟩ h
      · have hval := congrArg Subtype.val h
        simp only [toEdge, Sym2.eq_iff] at hval
        rcases hval with ⟨h1, h2⟩ | ⟨h1, _⟩
        · injection h1 with huv; subst huv
          injection h2 with hsub
          have heq : s(u, w₁) = s(u, w₂) := congrArg Subtype.val hsub
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨-, rfl⟩ | ⟨h2, h1⟩
          · rfl
          · subst h1; exact absurd huw₁ (G.loopless.irrefl _)
        · cases h1
      · have hval := congrArg Subtype.val h
        simp only [toEdge, Sym2.eq_iff] at hval
        rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
        · cases h2
        · cases h1
      · have hval := congrArg Subtype.val h
        simp only [toEdge, Sym2.eq_iff] at hval
        rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
        · cases h2
        · cases h1
      · have hval := congrArg Subtype.val h
        simp only [toEdge, Sym2.eq_iff] at hval
        rcases hval with ⟨h1, h2⟩ | ⟨h1, _⟩
        · injection h1 with huv; subst huv
          injection h2 with _ hi; subst hi; rfl
        · cases h1
    have hsurj : Function.Surjective toEdge := by
      rintro ⟨e, he⟩
      refine Sym2.ind (fun a b => ?_) e he
      intro hab
      rcases hab with (⟨v, ⟨f, hf⟩, hvf, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨v, i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩)
      · dsimp only at ha hb
        obtain ⟨w, hfw⟩ := Sym2.mem_iff_exists.1 hvf
        dsimp only at hfw
        have hvw : G.Adj v w := by have h1 := hf; rwa [hfw, SimpleGraph.mem_edgeSet] at h1
        refine ⟨⟨v, .inl ⟨w, hvw⟩⟩, Subtype.ext ?_⟩
        simp only [toEdge, ha, hb]
        congr 2; exact Subtype.ext hfw.symm
      · dsimp only at ha hb
        obtain ⟨w, hfw⟩ := Sym2.mem_iff_exists.1 hvf
        dsimp only at hfw
        have hvw : G.Adj v w := by have h1 := hf; rwa [hfw, SimpleGraph.mem_edgeSet] at h1
        refine ⟨⟨v, .inl ⟨w, hvw⟩⟩, Subtype.ext ?_⟩
        simp only [toEdge, ha, hb]
        rw [Sym2.eq_swap]; congr 2; exact Subtype.ext hfw.symm
      · dsimp only at ha hb
        exact ⟨⟨v, .inr i⟩, Subtype.ext (by simp [toEdge, ha, hb])⟩
      · dsimp only at ha hb
        exact ⟨⟨v, .inr i⟩, Subtype.ext (by simp [toEdge, ha, hb, Sym2.eq_swap])⟩
    let eqv : DagVertex G ≃ (dagBaseGraph G).edgeSet := Equiv.ofBijective toEdge ⟨hinj, hsurj⟩
    refine ⟨DagBase G, dagBaseGraph G, ⟨⟨eqv, ?_⟩⟩⟩
    rintro ⟨u, s⟩ ⟨v, t⟩
    change (dagBaseGraph G).lineGraph.Adj (toEdge ⟨u, s⟩) (toEdge ⟨v, t⟩) ↔
      (dagLineSuper G).Adj ⟨u, s⟩ ⟨v, t⟩
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine and_congr (not_congr hinj.eq_iff) ?_
    rcases s with ⟨w₁, huw₁⟩ | i₁ <;> rcases t with ⟨w₂, hvw₂⟩ | i₂
    · simp only [toEdge, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · injection hz with huv; exact Or.inl huv
        · cases hz
        · cases hz
        · injection hz with hsub
          have heq : s(u, w₁) = s(v, w₂) := congrArg Subtype.val hsub
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huw₁, rfl, rfl⟩
      · rintro (rfl | ⟨huv, h1, h2⟩)
        · exact ⟨.orig u, Or.inl rfl, Or.inl rfl⟩
        · injection h1 with hw1; injection h2 with hw2
          have h1' : w₁ = v := congrArg Subtype.val hw1
          have h2' : w₂ = u := congrArg Subtype.val hw2
          subst w₁; subst w₂
          refine ⟨.mid ⟨s(u, v), huw₁⟩, Or.inr rfl, Or.inr ?_⟩
          congr 1; exact Subtype.ext Sym2.eq_swap
    · simp only [toEdge, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · injection hz with huv; exact Or.inl huv
        · cases hz
        · cases hz
        · cases hz
      · rintro (rfl | ⟨_, _, h2⟩)
        · exact ⟨.orig u, Or.inl rfl, Or.inl rfl⟩
        · cases h2
    · simp only [toEdge, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · injection hz with huv; exact Or.inl huv
        · cases hz
        · cases hz
        · cases hz
      · rintro (rfl | ⟨_, h1, _⟩)
        · exact ⟨.orig u, Or.inl rfl, Or.inl rfl⟩
        · cases h1
    · simp only [toEdge, Sym2.mem_iff]
      constructor
      · rintro ⟨z, (rfl | rfl), (hz | hz)⟩
        · injection hz with huv; exact Or.inl huv
        · cases hz
        · cases hz
        · injection hz with huv _; exact Or.inl huv
      · rintro (rfl | ⟨_, h1, _⟩)
        · exact ⟨.orig u, Or.inl rfl, Or.inl rfl⟩
        · cases h1
  · -- ∀ x, (dagLineSuper G).degree x ≤ 6
    intro x
    have hslot : ∀ v : V, Fintype.card (DagSlot G v) = 6 := fun v => by
      simp only [DagSlot, Fintype.card_sum, Fintype.card_fin]
      rw [card_adj_eq_degree G v, hcubic v]
    rcases x with ⟨u, ⟨w, huw⟩ | i⟩
    · let S_int : Finset (DagVertex G) :=
        (Finset.univ.erase (.inl ⟨w, huw⟩ : DagSlot G u)).map
          ⟨fun t => ⟨u, t⟩, fun _ _ h => by simpa using h⟩
      let S_ext : Finset (DagVertex G) := {⟨w, .inl ⟨u, huw.symm⟩⟩}
      have hsub : (dagLineSuper G).neighborFinset ⟨u, .inl ⟨w, huw⟩⟩ ⊆ S_int ∪ S_ext := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rcases hy with ⟨hne, huv | ⟨huv, h1, h2⟩⟩
        · rcases y with ⟨v, t⟩; dsimp only at huv; subst huv
          refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨t, ?_, rfl⟩)
          exact Finset.mem_erase.2 ⟨fun h => hne (by rw [h]), Finset.mem_univ _⟩
        · rcases y with ⟨v, t⟩; dsimp only at huv h1 h2
          injection h1 with hw'
          have hvw : v = w := (congrArg Subtype.val hw').symm
          subst hvw
          refine Finset.mem_union_right _ ?_
          simp only [S_ext, Finset.mem_singleton]
          exact Sigma.ext rfl (heq_of_eq h2)
      have hcard_int : S_int.card = 5 := by
        rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          hslot u]
      have hdeg := (Finset.card_le_card hsub).trans (Finset.card_union_le S_int S_ext)
      rw [hcard_int, Finset.card_singleton] at hdeg
      exact hdeg
    · let S_int : Finset (DagVertex G) :=
        (Finset.univ.erase (.inr i : DagSlot G u)).map
          ⟨fun t => ⟨u, t⟩, fun _ _ h => by simpa using h⟩
      have hsub : (dagLineSuper G).neighborFinset ⟨u, .inr i⟩ ⊆ S_int := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rcases hy with ⟨hne, huv | ⟨_, h1, _⟩⟩
        · rcases y with ⟨v, t⟩; dsimp only at huv; subst huv
          exact Finset.mem_map.2 ⟨t, Finset.mem_erase.2 ⟨fun h => hne (by rw [h]),
            Finset.mem_univ _⟩, rfl⟩
        · cases h1
      have hcard_int : S_int.card = 5 := by
        rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          hslot u]
      exact (Finset.card_le_card hsub).trans (by omega)

/-- Majority projection `φ(σ†) : V → Bool` on `G†`. -/
@[expose] def dagProj (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ' : DagVertex G → Bool) (v : V) : Bool :=
  decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true).card)

/-- Explicit formula for `dagProj`. -/
theorem dagProj_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ' : DagVertex G → Bool) (v : V) :
    dagProj G σ' v =
      decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} =>
        σ' ⟨v, .inl w⟩ = true).card) := rfl

/-- Unique perfect lift `σ_0† ∈ φ⁻¹(σ)` on `G†`. -/
@[expose] def perfectDagLift (G : SimpleGraph V) (σ : V → Bool) : DagVertex G → Bool
  | ⟨v, .inl _⟩ => σ v
  | ⟨v, .inr _⟩ => !σ v

/-- `σ†` is **perfect on `J_v`** when `T_v` is monochromatic with spin `s` and `A_v` has
spin `!s`. -/
@[expose] def IsPerfectOnDag (G : SimpleGraph V) (σ' : DagVertex G → Bool) (v : V) : Prop :=
  ∃ s : Bool,
    (∀ w : {w : V // G.Adj v w}, σ' ⟨v, .inl w⟩ = s) ∧
    (∀ i : Fin 3, σ' ⟨v, .inr i⟩ = !s)

theorem dagProj_perfectDagLift (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ : V → Bool) :
    dagProj G (perfectDagLift G σ) = σ := by
  ext v
  have hdeg := card_adj_eq_three_dag G hcubic v
  unfold dagProj perfectDagLift
  cases hσv : σ v
  · simp [hσv]
  · simp [hσv, hdeg]

/-- Local arithmetic for `J_v = K_{3,3}`: internal cut edges equal `t * (3 - a) + (3 - t) * a`,
which is `9` iff `(t, a) ∈ {(3, 0), (0, 3)}` and at most `6` otherwise. -/
private theorem dag_gadget_arith (t a : ℕ) (ht : t ≤ 3) (ha : a ≤ 3) :
    (t * (3 - a) + (3 - t) * a = 9 ∧ ((t = 3 ∧ a = 0) ∨ (t = 0 ∧ a = 3))) ∨
    (t * (3 - a) + (3 - t) * a ≤ 6 ∧ ¬ ((t = 3 ∧ a = 0) ∨ (t = 0 ∧ a = 3))) := by
  have hfin : ∀ t a : Fin 4,
      (t.val * (3 - a.val) + (3 - t.val) * a.val = 9 ∧
        ((t.val = 3 ∧ a.val = 0) ∨ (t.val = 0 ∧ a.val = 3))) ∨
      (t.val * (3 - a.val) + (3 - t.val) * a.val ≤ 6 ∧
        ¬ ((t.val = 3 ∧ a.val = 0) ∨ (t.val = 0 ∧ a.val = 3))) := by decide
  exact hfin ⟨t, by omega⟩ ⟨a, by omega⟩

private noncomputable def dagInternalCutEdges (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (σ' : DagVertex G → Bool) (v : V) : Finset (Sym2 (DagVertex G)) :=
  @Finset.filter _ (fun e => Sym2.lift ⟨fun x y => x.1 = v ∧ y.1 = v,
    fun _ _ => propext and_comm⟩ e) (Classical.decPred _) (cutEdges (dagGraph G) σ')

private noncomputable def dagExternalCutEdges (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (σ' : DagVertex G → Bool) : Finset (Sym2 (DagVertex G)) :=
  @Finset.filter _ (fun e => Sym2.lift ⟨fun x y => x.1 ≠ y.1,
    fun _ _ => propext ne_comm⟩ e) (Classical.decPred _) (cutEdges (dagGraph G) σ')

private theorem cutSize_dagGraph_split (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (σ' : DagVertex G → Bool) :
    cutSize (dagGraph G) σ' =
      (∑ v : V, (dagInternalCutEdges G σ' v).card) + (dagExternalCutEdges G σ').card := by
  classical
  have hdisj_int : ∀ v₁ ∈ (Finset.univ : Finset V), ∀ v₂ ∈ (Finset.univ : Finset V),
      v₁ ≠ v₂ → Disjoint (dagInternalCutEdges G σ' v₁) (dagInternalCutEdges G σ' v₂) := by
    intro v₁ _ v₂ _ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    refine Sym2.ind (fun x y => ?_) e he₁ he₂
    intro h1 h2
    simp only [dagInternalCutEdges, Finset.mem_filter, Sym2.lift_mk] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  have hdisj_ext : Disjoint
      (Finset.univ.biUnion fun v : V => dagInternalCutEdges G σ' v)
      (dagExternalCutEdges G σ') := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    refine Sym2.ind (fun x y => ?_) e he₁ he₂
    intro h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, dagInternalCutEdges,
      dagExternalCutEdges, Finset.mem_filter, Sym2.lift_mk] at h1 h2
    obtain ⟨v, -, hx, hy⟩ := h1
    exact h2.2 (hx.trans hy.symm)
  rw [← Finset.card_biUnion hdisj_int, ← Finset.card_union_of_disjoint hdisj_ext, cutSize_eq]
  congr 1
  ext e
  refine Sym2.ind (fun x y => ?_) e
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    dagInternalCutEdges, dagExternalCutEdges, Finset.mem_filter, Sym2.lift_mk]
  by_cases hxy : x.1 = y.1
  · constructor
    · intro h; exact Or.inl ⟨x.1, h, rfl, hxy.symm⟩
    · rintro (⟨_, h, _⟩ | ⟨h, _⟩) <;> exact h
  · constructor
    · intro h; exact Or.inr ⟨h, hxy⟩
    · rintro (⟨_, h, _⟩ | ⟨h, _⟩) <;> exact h

/-- Exact internal cut count of `J_v = K_{3,3}`: `t * (3 - a) + (3 - t) * a`. -/
private theorem card_dagInternalCutEdges_eq (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ' : DagVertex G → Bool) (v : V) :
    let t := (Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true).card
    let a := (Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr i⟩ = true).card
    (dagInternalCutEdges G σ' v).card = t * (3 - a) + (3 - t) * a := by
  classical
  intro t a
  have hdeg := card_adj_eq_three_dag G hcubic v
  let P : Finset ({w : V // G.Adj v w} × Fin 3) :=
    Finset.univ.filter fun p => σ' ⟨v, .inl p.1⟩ ≠ σ' ⟨v, .inr p.2⟩
  have hbij : (dagInternalCutEdges G σ' v).card = P.card := by
    symm
    refine Finset.card_bij (fun p _ => s(⟨v, .inl p.1⟩, ⟨v, .inr p.2⟩)) ?_ ?_ ?_
    · rintro ⟨w, i⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [dagInternalCutEdges, Finset.mem_filter, Sym2.lift_mk]
      exact ⟨mem_cutEdges_mk.2 ⟨⟨(fun h => by cases h), Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩, hp⟩,
        by simp⟩
    · rintro ⟨w₁, i₁⟩ _ ⟨w₂, i₂⟩ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hw : w₁ = w₂ := by simpa using h1
        have hi : i₁ = i₂ := by simpa using h2
        exact Prod.ext hw hi
      · cases h1
    · intro e he
      refine Sym2.ind (fun x y => ?_) e he
      intro hxy
      simp only [dagInternalCutEdges, Finset.mem_filter, mem_cutEdges_mk, Sym2.lift_mk] at hxy
      rcases x with ⟨u₁, s₁⟩; rcases y with ⟨u₂, s₂⟩
      rcases hxy with ⟨⟨⟨-, ⟨-, hbp⟩ | ⟨hvv, _, _⟩⟩, hσ⟩, rfl, rfl⟩
      · rcases s₁ with w | i <;> rcases s₂ with w' | i'
        · rcases hbp with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
        · exact ⟨(w, i'), by simp [P, hσ], rfl⟩
        · exact ⟨(w', i), by simp [P, hσ.symm], Sym2.eq_swap⟩
        · rcases hbp with ⟨h, -⟩ | ⟨-, h⟩ <;> cases h
      · exact absurd hvv (G.loopless.irrefl _)
  rw [hbij]
  let T_t := Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true
  let T_f := Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = false
  let A_t := Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr i⟩ = true
  let A_f := Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr i⟩ = false
  have hP : P = (T_t ×ˢ A_f) ∪ (T_f ×ˢ A_t) := by
    ext ⟨w, i⟩
    simp only [P, T_t, T_f, A_t, A_f, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
      Finset.mem_univ, true_and]
    cases σ' ⟨v, .inl w⟩ <;> cases σ' ⟨v, .inr i⟩ <;> simp
  have hdisj : Disjoint (T_t ×ˢ A_f) (T_f ×ˢ A_t) := by
    rw [Finset.disjoint_left]
    rintro ⟨w, i⟩ h1 h2
    simp only [Finset.mem_product, T_t, T_f, Finset.mem_filter] at h1 h2
    rw [h1.1.2] at h2; cases h2.1.2
  have hTf : T_f.card = 3 - t := by
    have htot : T_t.card + T_f.card = 3 := by
      rw [← hdeg, ← Finset.card_union_of_disjoint]
      · congr 1; ext w; cases σ' ⟨v, .inl w⟩ <;> simp [T_t, T_f]
      · rw [Finset.disjoint_left]; intro w h1 h2
        simp only [T_t, T_f, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    change t + T_f.card = 3 at htot
    omega
  have hAf : A_f.card = 3 - a := by
    have htot : A_t.card + A_f.card = Fintype.card (Fin 3) := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; cases σ' ⟨v, .inr i⟩ <;> simp [A_t, A_f]
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [A_t, A_f, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    rw [Fintype.card_fin] at htot
    change a + A_f.card = 3 at htot
    omega
  rw [hP, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, hTf, hAf]

/-- Key gadget property of `J_v`: internal cut edges equal `9` if perfect on `J_v`, and at most
`6` otherwise. -/
private theorem card_dagInternalCutEdges_dichotomy (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ' : DagVertex G → Bool) (v : V) :
    (IsPerfectOnDag G σ' v → (dagInternalCutEdges G σ' v).card = 9) ∧
    (¬ IsPerfectOnDag G σ' v → (dagInternalCutEdges G σ' v).card ≤ 6) := by
  classical
  have hdeg := card_adj_eq_three_dag G hcubic v
  have heq := card_dagInternalCutEdges_eq G hcubic σ' v
  dsimp only at heq
  set t := (Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true).card
  set a := (Finset.univ.filter fun i : Fin 3 => σ' ⟨v, .inr i⟩ = true).card
  have ht : t ≤ 3 := (Finset.card_le_univ _).trans hdeg.le
  have ha : a ≤ 3 := (Finset.card_le_univ _).trans (by simp)
  have hperf_iff : IsPerfectOnDag G σ' v ↔ (t = 3 ∧ a = 0) ∨ (t = 0 ∧ a = 3) := by
    have hT_t : t = 3 ↔ ∀ w : {w : V // G.Adj v w}, σ' ⟨v, .inl w⟩ = true := by
      constructor
      · intro h w
        have hcard : (Finset.univ.filter fun u : {u : V // G.Adj v u} =>
            σ' ⟨v, .inl u⟩ = true).card = Fintype.card {u : V // G.Adj v u} := h.trans hdeg.symm
        have hmem : w ∈ Finset.univ.filter (fun u : {u : V // G.Adj v u} =>
            σ' ⟨v, .inl u⟩ = true) := by
          rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ w
        exact (Finset.mem_filter.1 hmem).2
      · intro h
        change (Finset.univ.filter fun u : {u : V // G.Adj v u} =>
          σ' ⟨v, .inl u⟩ = true).card = 3
        simp [h, hdeg]
    have hT_f : t = 0 ↔ ∀ w : {w : V // G.Adj v w}, σ' ⟨v, .inl w⟩ = false := by
      simp only [t, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
        Bool.not_eq_true]
    have hA_t : a = 3 ↔ ∀ i : Fin 3, σ' ⟨v, .inr i⟩ = true := by
      constructor
      · intro h i
        have hcard : (Finset.univ.filter fun j : Fin 3 =>
            σ' ⟨v, .inr j⟩ = true).card = Fintype.card (Fin 3) := by
          simpa using h
        have hmem : i ∈ Finset.univ.filter (fun j : Fin 3 => σ' ⟨v, .inr j⟩ = true) := by
          rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ i
        exact (Finset.mem_filter.1 hmem).2
      · intro h
        change (Finset.univ.filter fun j : Fin 3 => σ' ⟨v, .inr j⟩ = true).card = 3
        simp [h]
    have hA_f : a = 0 ↔ ∀ i : Fin 3, σ' ⟨v, .inr i⟩ = false := by
      simp only [a, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
        Bool.not_eq_true]
    rw [hT_t, hT_f, hA_t, hA_f, IsPerfectOnDag]
    constructor
    · rintro ⟨s, h1, h2⟩; cases s
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨true, h1, h2⟩
      · exact ⟨false, h1, h2⟩
  rcases dag_gadget_arith t a ht ha with ⟨h9, hp⟩ | ⟨h6, hnp⟩
  · exact ⟨fun _ => by rw [heq, h9], fun h => absurd (hperf_iff.2 hp) h⟩
  · exact ⟨fun h => absurd (hperf_iff.1 h) hnp, fun _ => by rw [heq]; exact h6⟩

private theorem card_dagExternalCutEdges_perfectLift (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (σ : V → Bool) :
    (dagExternalCutEdges G (perfectDagLift G σ)).card = cutSize G σ := by
  classical
  rw [cutSize_eq]
  refine Finset.card_bij (fun e _ => Sym2.map Sigma.fst e) ?_ ?_ ?_
  · intro e he
    refine Sym2.ind (fun x y => ?_) e he
    intro hxy
    simp only [dagExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk, Sym2.lift_mk] at hxy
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
    simp only [dagExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk, Sym2.lift_mk] at h₁ h₂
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
    simp only [dagExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk, Sym2.lift_mk]
    refine ⟨⟨⟨fun h => G.ne_of_adj huv.1 (congrArg Sigma.fst h), Or.inr ⟨huv.1, rfl, rfl⟩⟩,
      huv.2⟩, G.ne_of_adj huv.1⟩

/-- Exact cut size of `perfectDagLift G σ`: `|cut σ_0†| = 9 n + |cut σ|`. -/
theorem cutSize_dagGraph_perfectLift (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ : V → Bool) :
    cutSize (dagGraph G) (perfectDagLift G σ) = 9 * Fintype.card V + cutSize G σ := by
  classical
  rw [cutSize_dagGraph_split, card_dagExternalCutEdges_perfectLift]
  have hint : ∀ v : V, (dagInternalCutEdges G (perfectDagLift G σ) v).card = 9 := fun v =>
    (card_dagInternalCutEdges_dichotomy G hcubic (perfectDagLift G σ) v).1
      ⟨σ v, fun _ => rfl, fun _ => rfl⟩
  simp [hint, mul_comm]

/-- Weight dominance in each fiber on `G†`: `|cut σ†| ≤ 9 n + |cut φ(σ†)|`. -/
theorem cutSize_dagGraph_le_perfectLift (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ' : DagVertex G → Bool) :
    cutSize (dagGraph G) σ' ≤
      cutSize (dagGraph G) (perfectDagLift G (dagProj G σ')) := by
  classical
  set σ := dagProj G σ'
  set imp : Finset V := Finset.univ.filter fun v => ¬ IsPerfectOnDag G σ' v
  have hint : (∑ v : V, (dagInternalCutEdges G σ' v).card) + imp.card ≤
      9 * Fintype.card V := by
    have hterm : ∀ v : V,
        (dagInternalCutEdges G σ' v).card + (if ¬ IsPerfectOnDag G σ' v then 1 else 0) ≤ 9 := by
      intro v
      obtain ⟨h9, h6⟩ := card_dagInternalCutEdges_dichotomy G hcubic σ' v
      by_cases h : IsPerfectOnDag G σ' v
      · simp only [h, not_true_eq_false, ↓reduceIte, add_zero]; have := h9 h; omega
      · simp only [h, not_false_eq_true, ↓reduceIte]; have := h6 h; omega
    calc (∑ v : V, (dagInternalCutEdges G σ' v).card) + imp.card
        = ∑ v : V, ((dagInternalCutEdges G σ' v).card +
            if ¬ IsPerfectOnDag G σ' v then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ _v : V, 9 := Finset.sum_le_sum fun v _ => hterm v
      _ = 9 * Fintype.card V := by simp [mul_comm]
  let badExt : Finset (Sym2 (DagVertex G)) :=
    (dagExternalCutEdges G σ').filter fun e =>
      Sym2.lift ⟨fun x y => σ x.1 = σ y.1, fun _ _ => propext eq_comm⟩ e
  let goodExt : Finset (Sym2 (DagVertex G)) :=
    (dagExternalCutEdges G σ').filter fun e =>
      Sym2.lift ⟨fun x y => σ x.1 ≠ σ y.1, fun _ _ => propext ne_comm⟩ e
  have hsplit_ext : (dagExternalCutEdges G σ').card = goodExt.card + badExt.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      refine Sym2.ind (fun x y => ?_) e
      simp only [goodExt, badExt, Finset.mem_union, Finset.mem_filter, Sym2.lift_mk]
      by_cases h : σ x.1 = σ y.1 <;> simp [h]
    · rw [Finset.disjoint_left]; intro e h1 h2
      refine Sym2.ind (fun x y => ?_) e h1 h2
      intro h1 h2
      simp only [goodExt, badExt, Finset.mem_filter, Sym2.lift_mk] at h1 h2
      exact h1.2 h2.2
  have hgood : goodExt.card ≤ cutSize G σ := by
    rw [cutSize_eq]
    refine Finset.card_le_card_of_injOn (Sym2.map Sigma.fst) ?_ ?_
    · intro e he
      refine Sym2.ind (fun x y => ?_) e he
      intro hxy
      simp only [Finset.mem_coe, goodExt, dagExternalCutEdges, Finset.mem_filter,
        mem_cutEdges_mk, Sym2.lift_mk] at hxy
      rcases hxy with ⟨⟨⟨⟨-, ⟨h, _⟩ | ⟨huv, _, _⟩⟩, -⟩, hne⟩, hσ⟩
      · exact absurd h hne
      · simp only [Finset.mem_coe, Sym2.map_mk, mem_cutEdges_mk]; exact ⟨huv, hσ⟩
    · intro e₁ he₁ e₂ he₂ heq
      refine Sym2.ind (fun x₁ y₁ => ?_) e₁ he₁ heq
      intro h₁
      refine Sym2.ind (fun x₂ y₂ => ?_) e₂ he₂
      intro h₂ heq
      simp only [Finset.mem_coe, goodExt, dagExternalCutEdges, Finset.mem_filter,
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
  have hbad_disagree : ∀ e ∈ badExt, ∃ x : DagVertex G, x ∈ e ∧ σ' x ≠ σ x.1 := by
    intro e he
    refine Sym2.ind (fun x y => ?_) e he
    intro hxy
    simp only [badExt, dagExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk,
      Sym2.lift_mk] at hxy
    by_cases hx : σ' x = σ x.1
    · exact ⟨y, Sym2.mem_mk_right x y, fun hy => hxy.1.1.2 (hx.trans (hxy.2.trans hy.symm))⟩
    · exact ⟨x, Sym2.mem_mk_left x y, hx⟩
  have hterm_uniq : ∀ v : V, ∀ w₁ w₂ : {w : V // G.Adj v w},
      σ' ⟨v, .inl w₁⟩ ≠ σ v → σ' ⟨v, .inl w₂⟩ ≠ σ v → w₁ = w₂ := by
    intro v w₁ w₂ h1 h2
    by_contra hne
    have hdeg := card_adj_eq_three_dag G hcubic v
    let F_t := Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true
    let F_f := Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = false
    have htot : F_t.card + F_f.card = 3 := by
      rw [← hdeg, ← Finset.card_union_of_disjoint]
      · congr 1; ext w; cases σ' ⟨v, .inl w⟩ <;> simp [F_t, F_f]
      · rw [Finset.disjoint_left]; intro w hw1 hw2
        simp only [F_t, F_f, Finset.mem_filter] at hw1 hw2; rw [hw1.2] at hw2; cases hw2.2
    cases hσv : σ v
    · have hlt : F_t.card < 2 := by
        have : decide (2 ≤ F_t.card) = false := hσv; simpa using this
      have hsub : ({w₁, w₂} : Finset {w : V // G.Adj v w}) ⊆ F_t := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · simp only [F_t, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h' : σ' ⟨v, .inl w⟩ <;> simp_all
        · simp only [F_t, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h' : σ' ⟨v, .inl w⟩ <;> simp_all
      have h2le : 2 ≤ F_t.card := by
        rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
      omega
    · have hge : 2 ≤ F_t.card := by
        have : decide (2 ≤ F_t.card) = true := hσv; simpa using this
      have hsub : ({w₁, w₂} : Finset {w : V // G.Adj v w}) ⊆ F_f := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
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
    let pick : ∀ e, e ∈ badExt → DagVertex G := fun e he => (hbad_disagree e he).choose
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
        simp only [badExt, dagExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk,
          Sym2.lift_mk] at hab
        rcases hab with ⟨⟨⟨⟨-, ⟨h, _⟩ | ⟨huv, ha, hb⟩⟩, -⟩, hne⟩, -⟩
        · exact absurd h hne
        · rw [Sym2.mem_iff] at hmem
          rcases hmem with hxa | hxb
          · rw [hxa]; exact ⟨⟨b.1, huv⟩, ha⟩
          · rw [hxb]; exact ⟨⟨a.1, huv.symm⟩, hb⟩
      obtain ⟨w, hw⟩ := hx_term
      obtain ⟨s, hT, -⟩ := hperf
      have hσ_eq : σ x.1 = s := by
        have hdeg := card_adj_eq_three_dag G hcubic x.1
        change decide (2 ≤ (Finset.univ.filter fun u : {u : V // G.Adj x.1 u} =>
          σ' ⟨x.1, .inl u⟩ = true).card) = s
        cases s <;> simp [hT, hdeg]
      have hx_eq : σ' x = s := by
        rcases x with ⟨v, sl⟩; dsimp only at hw hT; rw [hw]; exact hT w
      exact hx_ne (hx_eq.trans hσ_eq.symm)
    · intro e₁ he₁ e₂ he₂ heq
      have he₁' : e₁ ∈ badExt := he₁
      have he₂' : e₂ ∈ badExt := he₂
      simp only [dite_eq_left he₁', dite_eq_left he₂'] at heq
      obtain ⟨hm₁, hn₁⟩ := (hbad_disagree e₁ he₁').choose_spec
      obtain ⟨hm₂, hn₂⟩ := (hbad_disagree e₂ he₂').choose_spec
      set x₁ := pick e₁ he₁'
      set x₂ := pick e₂ he₂'
      have hextr : ∀ e (he : e ∈ badExt) (x : DagVertex G), x ∈ e →
          ∃ (w : {w : V // G.Adj x.1 w}),
            x.2 = .inl w ∧ e = s(⟨x.1, .inl w⟩, ⟨w.1, .inl ⟨x.1, w.2.symm⟩⟩) := by
        intro e he x hmem
        refine Sym2.ind (fun a b => ?_) e he hmem
        intro hab hmem
        simp only [badExt, dagExternalCutEdges, Finset.mem_filter, mem_cutEdges_mk,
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
      have hteq : ∀ (v₁ v₂ : V) (sl₁ : DagSlot G v₁) (sl₂ : DagSlot G v₂)
          (w₁ : {w : V // G.Adj v₁ w}) (w₂ : {w : V // G.Adj v₂ w}),
          v₁ = v₂ → sl₁ = .inl w₁ → sl₂ = .inl w₂ →
          σ' ⟨v₁, sl₁⟩ ≠ σ v₁ → σ' ⟨v₂, sl₂⟩ ≠ σ v₂ →
          s((⟨v₁, .inl w₁⟩ : DagVertex G), (⟨w₁.1, .inl ⟨v₁, w₁.2.symm⟩⟩ : DagVertex G)) =
            s((⟨v₂, .inl w₂⟩ : DagVertex G), (⟨w₂.1, .inl ⟨v₂, w₂.2.symm⟩⟩ : DagVertex G)) := by
        rintro v₁ _ _ _ w₁ w₂ rfl rfl rfl h1 h2
        rw [hterm_uniq v₁ w₁ w₂ h1 h2]
      exact he₁_eq.trans ((hteq x₁.1 x₂.1 x₁.2 x₂.2 w₁ w₂ hheq hw₁ hw₂ hn₁ hn₂).trans he₂_eq.symm)
  rw [cutSize_dagGraph_split, cutSize_dagGraph_perfectLift G hcubic σ, hsplit_ext]
  omega

variable [DecidableEq V]

/-- Fiber partition function `Z_σ(G†, μ) = ∑_{σ† ∈ φ⁻¹(σ)} wt(σ†)`. -/
@[expose] noncomputable def dagFiberPartition (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ)
    (σ : V → Bool) : ℝ :=
  ∑ σ' ∈ Finset.univ.filter (fun τ : DagVertex G → Bool => dagProj G τ = σ),
    isingWeight (dagGraph G) μ σ'

theorem sum_dagFiberPartition (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    ∑ σ : V → Bool, dagFiberPartition G μ σ = isingPartition (dagGraph G) μ := by
  classical
  unfold dagFiberPartition
  rw [isingPartition_eq, ← Finset.sum_biUnion]
  · congr 1; ext σ'; simp
  · intro σ₁ _ σ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro σ' h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Fiber cardinality `|φ⁻¹(σ)| = 2 ^ (5 n)` on `G†`. -/
theorem card_dagFiber (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (σ : V → Bool) :
    (Finset.univ.filter fun τ : DagVertex G → Bool => dagProj G τ = σ).card =
      2 ^ (5 * Fintype.card V) := by
  classical
  let e : (DagVertex G → Bool) ≃ (∀ v : V, DagSlot G v → Bool) :=
    { toFun := fun τ v s => τ ⟨v, s⟩, invFun := fun f x => f x.1 x.2,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h1 : (Finset.univ.filter fun τ : DagVertex G → Bool => dagProj G τ = σ).card =
      (Fintype.piFinset fun v : V =>
        Finset.univ.filter fun f : DagSlot G v → Bool =>
          decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} =>
            f (.inl w) = true).card) = σ v).card := by
    refine Finset.card_bij (fun τ _ => e τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      rw [Fintype.mem_piFinset]; intro v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact congrFun hτ v
    · intro _ _ _ _ h; exact e.injective h
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext v; exact (Finset.mem_filter.1 (hf v)).2
  rw [h1, Fintype.card_piFinset]
  have hloc : ∀ v : V,
      (Finset.univ.filter fun f : DagSlot G v → Bool =>
        decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} =>
          f (.inl w) = true).card) = σ v).card = 2 ^ 5 := by
    intro v
    have hdeg := card_adj_eq_three_dag G hcubic v
    let eT : {w : V // G.Adj v w} ≃ Fin 3 := Fintype.equivFinOfCardEq hdeg
    let eS : (DagSlot G v → Bool) ≃ ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
      { toFun := fun f => (fun i => f (.inl (eT.symm i)), fun j => f (.inr j))
        invFun := fun p => Sum.elim (fun w => p.1 (eT w)) p.2
        left_inv := fun f => by funext s; rcases s with w | j <;> simp
        right_inv := fun p => by
          refine Prod.ext ?_ rfl
          funext i; simp }
    have h2 : (Finset.univ.filter fun f : DagSlot G v → Bool =>
          decide (2 ≤ (Finset.univ.filter fun w : {w : V // G.Adj v w} =>
            f (.inl w) = true).card) = σ v).card =
        ((Finset.univ.filter fun g : Fin 3 → Bool =>
          decide (2 ≤ (Finset.univ.filter fun i : Fin 3 => g i = true).card) = σ v) ×ˢ
          (Finset.univ : Finset (Fin 3 → Bool))).card := by
      refine Finset.card_bij (fun f _ => eS f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        have hceq : (Finset.univ.filter fun i : Fin 3 => (eS f).1 i = true).card =
            (Finset.univ.filter fun w : {w : V // G.Adj v w} => f (.inl w) = true).card := by
          refine Finset.card_bij (fun i _ => eT.symm i) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi
          · intro _ _ _ _ h; exact eT.symm.injective h
          · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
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
          · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact hw
          · intro _ _ _ _ h; exact eT.injective h
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨eT.symm i, by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              simpa [eS] using hi, eT.apply_symm_apply i⟩
        rw [hceq, hp]
    rw [h2, Finset.card_product]
    have h4 : (Finset.univ.filter fun g : Fin 3 → Bool =>
        decide (2 ≤ (Finset.univ.filter fun i : Fin 3 => g i = true).card) = σ v).card = 4 := by
      cases σ v <;> decide
    have h8 : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by decide
    rw [h4, h8]; norm_num
  simp only [hloc, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

/-- Sandwich inequality on `G†` (Section 5):
`μ ^ (9 n + |cut σ|) ≤ Z_σ(G†, μ) ≤ 2 ^ (5 n) * μ ^ (9 n + |cut σ|)`. -/
theorem dagFiberPartition_sandwich (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {μ : ℝ} (hμ : 1 ≤ μ) (σ : V → Bool) :
    μ ^ (9 * Fintype.card V + cutSize G σ) ≤ dagFiberPartition G μ σ ∧
    dagFiberPartition G μ σ ≤
      (2 : ℝ) ^ (5 * Fintype.card V) * μ ^ (9 * Fintype.card V + cutSize G σ) := by
  classical
  have hμ0 : 0 ≤ μ := zero_le_one.trans hμ
  set F := Finset.univ.filter fun τ : DagVertex G → Bool => dagProj G τ = σ
  constructor
  · have hmem : perfectDagLift G σ ∈ F := by simp [F, dagProj_perfectDagLift G hcubic σ]
    have hsingle := Finset.single_le_sum (s := F)
      (f := fun τ => isingWeight (dagGraph G) μ τ)
      (fun τ _ => pow_nonneg hμ0 _) hmem
    rw [isingWeight_eq, cutSize_dagGraph_perfectLift G hcubic σ] at hsingle
    exact hsingle
  · calc dagFiberPartition G μ σ
        = ∑ τ ∈ F, isingWeight (dagGraph G) μ τ := rfl
      _ ≤ ∑ _τ ∈ F, μ ^ (9 * Fintype.card V + cutSize G σ) := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          have hproj : dagProj G τ = σ := (Finset.mem_filter.1 hτ).2
          have hle := cutSize_dagGraph_le_perfectLift G hcubic τ
          rw [hproj, cutSize_dagGraph_perfectLift G hcubic σ] at hle
          exact pow_le_pow_right₀ hμ hle
      _ = (F.card : ℝ) * μ ^ (9 * Fintype.card V + cutSize G σ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ (5 * Fintype.card V) * μ ^ (9 * Fintype.card V + cutSize G σ) := by
          rw [card_dagFiber G hcubic σ]; push_cast; rfl

theorem two_mul_le_sum_dagFiberPartition_gt [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {μ : ℝ} (hμ : 1 ≤ μ) {c : ℕ} (hc : c < maxCutSize G) :
    2 * μ ^ (9 * Fintype.card V + maxCutSize G) ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => c < cutSize G σ),
        dagFiberPartition G μ σ := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := exists_cutSize_eq_maxCutSize G
  let σ₁ : V → Bool := fun v => !σ₀ v
  have hne : σ₀ ≠ σ₁ := by
    intro h; obtain ⟨v₀⟩ := ‹Nonempty V›
    have hv := congrFun h v₀; dsimp only [σ₁] at hv
    cases h0 : σ₀ v₀ <;> simp [h0] at hv
  have hσ₁ : cutSize G σ₁ = maxCutSize G := by rw [cutSize_comp_not, hσ₀]
  have hsub : ({σ₀, σ₁} : Finset (V → Bool)) ⊆
      Finset.univ.filter (fun σ : V → Bool => c < cutSize G σ) := by
    intro σ hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hσ with rfl | rfl <;> omega
  have hnonneg : ∀ σ : V → Bool, 0 ≤ dagFiberPartition G μ σ := fun σ =>
    Finset.sum_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hμ) _
  calc 2 * μ ^ (9 * Fintype.card V + maxCutSize G)
      = μ ^ (9 * Fintype.card V + cutSize G σ₀) +
        μ ^ (9 * Fintype.card V + cutSize G σ₁) := by rw [hσ₀, hσ₁]; ring
    _ ≤ dagFiberPartition G μ σ₀ + dagFiberPartition G μ σ₁ :=
        add_le_add (dagFiberPartition_sandwich G hcubic hμ σ₀).1
          (dagFiberPartition_sandwich G hcubic hμ σ₁).1
    _ = ∑ σ ∈ ({σ₀, σ₁} : Finset (V → Bool)), dagFiberPartition G μ σ :=
        (Finset.sum_pair hne).symm
    _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => c < cutSize G σ),
          dagFiberPartition G μ σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ => hnonneg σ

theorem sum_dagFiberPartition_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {μ : ℝ} (hμ : 1 ≤ μ) (c : ℕ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => cutSize G σ ≤ c),
        dagFiberPartition G μ σ ≤
      (2 : ℝ) ^ (6 * Fintype.card V) * μ ^ (9 * Fintype.card V + c) := by
  classical
  calc ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => cutSize G σ ≤ c),
          dagFiberPartition G μ σ
      ≤ ∑ _σ ∈ Finset.univ.filter (fun σ : V → Bool => cutSize G σ ≤ c),
          (2 : ℝ) ^ (5 * Fintype.card V) * μ ^ (9 * Fintype.card V + c) := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        have hle : cutSize G σ ≤ c := (Finset.mem_filter.1 hσ).2
        exact (dagFiberPartition_sandwich G hcubic hμ σ).2.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ (by omega)) (by positivity))
    _ ≤ ∑ _σ : V → Bool, (2 : ℝ) ^ (5 * Fintype.card V) * μ ^ (9 * Fintype.card V + c) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = (2 : ℝ) ^ (Fintype.card V) *
          ((2 : ℝ) ^ (5 * Fintype.card V) * μ ^ (9 * Fintype.card V + c)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
        push_cast; rfl
    _ = (2 : ℝ) ^ (6 * Fintype.card V) * μ ^ (9 * Fintype.card V + c) := by
        rw [← mul_assoc, ← pow_add, show Fintype.card V + 5 * Fintype.card V =
          6 * Fintype.card V by omega]

theorem gibbs_prob_large_cut_dagGraph [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {μ : ℝ} (hμ : 1 ≤ μ) {c : ℕ}
    (hc : c < maxCutSize G)
    (hgap : (2 : ℝ) ^ (6 * Fintype.card V + 2) * μ ^ (9 * Fintype.card V + c) ≤
      μ ^ (9 * Fintype.card V + maxCutSize G)) :
    (3 / 4 : ℝ) ≤
      ∑ σ' ∈ Finset.univ.filter (fun τ : DagVertex G → Bool => c < cutSize G (dagProj G τ)),
        (gibbsPMF (dagGraph G) (zero_lt_one.trans_le hμ) σ').toReal := by
  classical
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ
  set Z := isingPartition (dagGraph G) μ
  have hZ : 0 < Z := isingPartition_pos (dagGraph G) hμ0
  set Z_hi := ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => c < cutSize G σ),
    dagFiberPartition G μ σ
  set Z_lo := ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => cutSize G σ ≤ c),
    dagFiberPartition G μ σ
  have hZ_eq : Z = Z_hi + Z_lo := by
    change isingPartition (dagGraph G) μ = Z_hi + Z_lo
    rw [← sum_dagFiberPartition G μ, ← Finset.sum_union]
    · congr 1; ext σ
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    · rw [Finset.disjoint_left]; intro σ h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hhi_lb := two_mul_le_sum_dagFiberPartition_gt G hcubic hμ hc
  have hlo_ub := sum_dagFiberPartition_le G hcubic hμ c
  have hratio : 4 * Z_lo ≤ Z_hi := by
    have h4 : 4 * (2 : ℝ) ^ (6 * Fintype.card V) = (2 : ℝ) ^ (6 * Fintype.card V + 2) := by
      rw [pow_add]; ring
    have hpow0 : 0 ≤ μ ^ (9 * Fintype.card V + maxCutSize G) := pow_nonneg hμ0.le _
    have hlo4 : 4 * Z_lo ≤ (2 : ℝ) ^ (6 * Fintype.card V + 2) * μ ^ (9 * Fintype.card V + c) := by
      rw [← h4, mul_assoc]; exact mul_le_mul_of_nonneg_left hlo_ub (by norm_num)
    linarith
  have hsum_hi :
      ∑ σ' ∈ Finset.univ.filter (fun τ : DagVertex G → Bool => c < cutSize G (dagProj G τ)),
        (gibbsPMF (dagGraph G) hμ0 σ').toReal = Z_hi / Z := by
    simp only [gibbsPMF_toReal, ← Finset.sum_div]
    congr 1
    unfold Z_hi dagFiberPartition
    rw [← Finset.sum_biUnion]
    · congr 1; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨dagProj G τ, h, rfl⟩, fun ⟨σ, hσ, heq⟩ => heq ▸ hσ⟩
    · intro σ₁ _ σ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro τ h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hsum_hi, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hZ]
  linarith

theorem partition_approx_two_separates_dagGraph [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {μ Ztilde : ℝ} (hμ : 1 ≤ μ)
    (happrox : (1 / 2 : ℝ) * isingPartition (dagGraph G) μ ≤ Ztilde ∧
      Ztilde ≤ 2 * isingPartition (dagGraph G) μ)
    {C c : ℕ} (hgap : (2 : ℝ) ^ (6 * Fintype.card V + 2) * μ ^ (9 * Fintype.card V + c) ≤
      μ ^ (9 * Fintype.card V + C)) :
    (C ≤ maxCutSize G → μ ^ (9 * Fintype.card V + C) ≤ Ztilde) ∧
    (maxCutSize G ≤ c → Ztilde ≤ (1 / 2 : ℝ) * μ ^ (9 * Fintype.card V + C)) := by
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
    have hZ : 2 * μ ^ (9 * Fintype.card V + C) ≤ isingPartition (dagGraph G) μ := by
      rw [← sum_dagFiberPartition]
      calc 2 * μ ^ (9 * Fintype.card V + C)
          ≤ μ ^ (9 * Fintype.card V + cutSize G σ₀) +
            μ ^ (9 * Fintype.card V + cutSize G σ₁) := by
            have h1 := pow_le_pow_right₀ hμ (show 9 * Fintype.card V + C ≤
              9 * Fintype.card V + cutSize G σ₀ by omega)
            have h2 := pow_le_pow_right₀ hμ (show 9 * Fintype.card V + C ≤
              9 * Fintype.card V + cutSize G σ₁ by omega)
            linarith
        _ ≤ dagFiberPartition G μ σ₀ + dagFiberPartition G μ σ₁ :=
            add_le_add (dagFiberPartition_sandwich G hcubic hμ σ₀).1
              (dagFiberPartition_sandwich G hcubic hμ σ₁).1
        _ = ∑ σ ∈ ({σ₀, σ₁} : Finset (V → Bool)), dagFiberPartition G μ σ :=
            (Finset.sum_pair hne).symm
        _ ≤ ∑ σ : V → Bool, dagFiberPartition G μ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hμ0 _
    linarith [happrox.1]
  · intro hc
    have hZ : isingPartition (dagGraph G) μ ≤
        (2 : ℝ) ^ (6 * Fintype.card V) * μ ^ (9 * Fintype.card V + c) := by
      rw [← sum_dagFiberPartition]
      have hall : (Finset.univ : Finset (V → Bool)) =
          Finset.univ.filter fun σ : V → Bool => cutSize G σ ≤ c := by
        ext σ; simp [(cutSize_le_maxCutSize G σ).trans hc]
      rw [hall]
      exact sum_dagFiberPartition_le G hcubic hμ c
    have h4 : 4 * (2 : ℝ) ^ (6 * Fintype.card V) = (2 : ℝ) ^ (6 * Fintype.card V + 2) := by
      rw [pow_add]; ring
    have hmul : 2 * ((2 : ℝ) ^ (6 * Fintype.card V) * μ ^ (9 * Fintype.card V + c)) =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (6 * Fintype.card V + 2) * μ ^ (9 * Fintype.card V + c)) := by
      rw [← h4]; ring
    linarith [happrox.2, hZ, hgap, hmul]

end DagGadget

end Papers.arxiv_2602_14915
