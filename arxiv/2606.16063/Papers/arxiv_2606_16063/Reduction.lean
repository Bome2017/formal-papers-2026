module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Contested Cluster
   Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint
   Satisfaction", arXiv:2606.16063, https://arxiv.org/abs/2606.16063. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2606_16063.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Preservation of Non-Backbone Status and Clause Conflicts under 3-SAT to Vertex Cover

Formalization of Section 6.2 (`main.tex:338-350`) of Karthik Sheshadri, *Contested Cluster
Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint Satisfaction*
(`arXiv:2606.16063`).

We construct the standard variable-gadget plus clause-triangle Karp reduction from 3-SAT to Vertex
Cover (`main.tex:340`) using Mathlib's `SimpleGraph`, `SimpleGraph.IsVertexCover`,
`SimpleGraph.vertexCoverNum`, and `SimpleGraph.IsNIndepSet`, bridged to `Cslib.Logic.PL.CNF`.

## Main definitions

* `Papers.arxiv_2606_16063.ThreeClause`, `ThreeCNF`, `ThreeCNF.toCNF`: 3-CNF formulas bridged to
  `Cslib.Logic.PL.CNF`.
* `Papers.arxiv_2606_16063.KarpVertex`, `karpGraph`, `karpBudget`: the standard variable-pair
  and clause-triangle reduction graph with cover budget `|V| + 2m`.
* `Papers.arxiv_2606_16063.IsFeasibleCover`, `IsVCBackbone`, `IsVCNonBackbone`: vertex-cover
  feasibility and backbone / non-backbone status.
* `Papers.arxiv_2606_16063.FalsifiesThreeClause`, `RespectsPartial`: SAT clause falsification
  and variable-gadget agreement with a partial assignment.

## Main results

* `Papers.arxiv_2606_16063.karp_satisfiable_iff_exists_feasibleCover`,
  `Papers.arxiv_2606_16063.karp_satisfiable_iff_vertexCoverNum_le`,
  `Papers.arxiv_2606_16063.karp_satisfiable_iff_exists_indepSet`: exact preservation of
  satisfiability via vertex covers and complementary independent sets (`main.tex:340`).
* `Papers.arxiv_2606_16063.karp_nonBackbone_iff_literal_true`,
  `Papers.arxiv_2606_16063.karp_nonBackbone_iff_literal_false`,
  `Papers.arxiv_2606_16063.karp_nonBackbone_iff_literalPair`: Proposition 6.1, Part 1
  (`main.tex:342-344`), exact correspondence between SAT non-backbone status and VC literal-pair
  non-backbone status.
* `Papers.arxiv_2606_16063.karp_clauseConflict_forces_full_triangle`,
  `Papers.arxiv_2606_16063.karp_clauseConflict_no_feasibleCover`,
  `Papers.arxiv_2606_16063.karp_clauseConflict_iff_gadget_unsat`: Proposition 6.1, Part 2
  (`main.tex:343-344,347`), exact correspondence between clause conflicts and clause-gadget
  budget failures.
-/

public section

namespace Papers.arxiv_2606_16063

open Cslib.Logic.PL

section ThreeSATReduction

variable {V : Type*}

/-- A 3-SAT clause consisting of three literals over variable type `V`. -/
abbrev ThreeClause (V : Type*) : Type _ :=
  Fin 3 → Literal V

/-- A 3-SAT formula with `m` clauses over variable type `V`. -/
abbrev ThreeCNF (V : Type*) (m : ℕ) : Type _ :=
  Fin m → ThreeClause V

/-- Convert a `ThreeCNF` into a `Cslib.Logic.PL.CNF`. -/
def ThreeCNF.toCNF {m : ℕ} (F : ThreeCNF V m) : CNF V :=
  (List.finRange m).map fun j ↦ [F j 0, F j 1, F j 2]

/-- Satisfaction of `F.toCNF` holds iff every clause has at least one satisfied literal. -/
theorem ThreeCNF.eval_toCNF_eq_true_iff {m : ℕ} (F : ThreeCNF V m) (σ : V → Bool) :
    F.toCNF.eval σ = true ↔ ∀ j : Fin m, ∃ a : Fin 3, σ (F j a).1 = (F j a).2 := by
  rw [ThreeCNF.toCNF, CNF.eval_map_eq_true_iff]
  constructor
  · intro h j
    have hj := (Clause.eval_eq_true_iff σ [F j 0, F j 1, F j 2]).mp (h j (List.mem_finRange j))
    rcases hj with ⟨l, hl, hσ⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨0, hσ⟩
    · exact ⟨1, hσ⟩
    · exact ⟨2, hσ⟩
  · intro h j _
    obtain ⟨a, ha⟩ := h j
    rw [Clause.eval_eq_true_iff]
    refine ⟨F j a, ?_, ha⟩
    fin_cases a <;> simp

/-- Vertex type of the standard Karp 3-SAT to Vertex Cover graph: a pair of literal vertices
`Sum.inl (v, b)` per variable `v : V` and a triangle gadget `Sum.inr (j, a)` per clause `j`. -/
abbrev KarpVertex (V : Type*) (m : ℕ) : Type _ :=
  (V × Bool) ⊕ (Fin m × Fin 3)

/-- The adjacency relation of the standard Karp 3-SAT to Vertex Cover graph:
1. variable gadgets connect `(v, false)` and `(v, true)`;
2. clause gadgets form triangles on `(j, 0), (j, 1), (j, 2)`;
3. each clause vertex `(j, a)` connects to the negated literal vertex `(F j a).negate`, so in the
   complementary independent-set view a satisfying assignment chooses one true literal vertex per
   variable gadget and one satisfied literal vertex per clause triangle (`main.tex:340,347`). -/
def karpAdj {m : ℕ} (F : ThreeCNF V m) : KarpVertex V m → KarpVertex V m → Prop
  | Sum.inl (v₁, b₁), Sum.inl (v₂, b₂) => v₁ = v₂ ∧ b₁ = !b₂
  | Sum.inr (j₁, a₁), Sum.inr (j₂, a₂) => j₁ = j₂ ∧ a₁ ≠ a₂
  | Sum.inl l, Sum.inr (j, a) => l = (F j a).negate
  | Sum.inr (j, a), Sum.inl l => l = (F j a).negate

/-- The standard Karp 3-SAT to Vertex Cover simple graph (`main.tex:340`). -/
def karpGraph {m : ℕ} (F : ThreeCNF V m) : SimpleGraph (KarpVertex V m) where
  Adj := karpAdj F
  symm := ⟨by
    intro u w h
    rcases u with ⟨v₁, b₁⟩ | ⟨j₁, a₁⟩ <;> rcases w with ⟨v₂, b₂⟩ | ⟨j₂, a₂⟩
    · rcases h with ⟨rfl, hb⟩
      refine ⟨rfl, ?_⟩
      cases b₁ <;> cases b₂ <;> simp_all
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    rcases u with ⟨v, b⟩ | ⟨j, a⟩
    · cases b <;> simp [karpAdj] at h
    · exact h.2 rfl⟩

/-- Target vertex-cover budget `|V| + 2m` for the Karp 3-SAT to Vertex Cover reduction. -/
def karpBudget (V : Type*) [Fintype V] (m : ℕ) : ℕ :=
  Fintype.card V + 2 * m

/-- The literal-pair vertex gadget `{inl (v, false), inl (v, true)}` of variable `v`. -/
def varGadget [DecidableEq V] {m : ℕ} (v : V) : Finset (KarpVertex V m) :=
  {Sum.inl (v, false), Sum.inl (v, true)}

/-- The triangle vertex gadget `{inr (j, 0), inr (j, 1), inr (j, 2)}` of clause `j`. -/
def clauseGadget [DecidableEq V] {m : ℕ} (j : Fin m) : Finset (KarpVertex V m) :=
  {Sum.inr (j, 0), Sum.inr (j, 1), Sum.inr (j, 2)}

/-- A finite vertex set `S` is a feasible vertex cover of `G` under budget `k` if `S` covers all
edges of `G` and `|S| ≤ k`. -/
def IsFeasibleCover {W : Type*} (G : SimpleGraph W) (k : ℕ) (S : Finset W) : Prop :=
  G.IsVertexCover (S : Set W) ∧ S.card ≤ k

/-- A vertex `w` is a vertex-cover backbone vertex under budget `k` if its membership is constant
across all feasible vertex covers of size at most `k`. -/
def IsVCBackbone {W : Type*} (G : SimpleGraph W) (k : ℕ) (w : W) : Prop :=
  ∀ S₁ S₂ : Finset W, IsFeasibleCover G k S₁ → IsFeasibleCover G k S₂ → (w ∈ S₁ ↔ w ∈ S₂)

/-- A vertex `w` is a vertex-cover non-backbone vertex under budget `k` if two feasible vertex
covers of size at most `k` disagree on whether `w` is included (`main.tex:342-343`). -/
def IsVCNonBackbone {W : Type*} (G : SimpleGraph W) (k : ℕ) (w : W) : Prop :=
  ∃ S₁ S₂ : Finset W, IsFeasibleCover G k S₁ ∧ IsFeasibleCover G k S₂ ∧ ¬ (w ∈ S₁ ↔ w ∈ S₂)

/-- Vertex-cover non-backbone status is the exact negation of backbone status. -/
theorem not_isVCBackbone_iff_isVCNonBackbone {W : Type*} (G : SimpleGraph W) (k : ℕ) (w : W) :
    ¬ IsVCBackbone G k w ↔ IsVCNonBackbone G k w := by
  simp only [IsVCBackbone, IsVCNonBackbone, not_forall, exists_prop]

section CoverStructure

variable {m : ℕ}

private theorem varGadget_card_ge_one [DecidableEq V] {F : ThreeCNF V m}
    {S : Finset (KarpVertex V m)}
    (hS : (karpGraph F).IsVertexCover (S : Set (KarpVertex V m))) (v : V) :
    1 ≤ (S ∩ varGadget v).card := by
  have hadj : (karpGraph F).Adj (Sum.inl (v, false)) (Sum.inl (v, true)) := ⟨rfl, rfl⟩
  rcases hS hadj with hf | ht
  · refine Finset.card_pos.mpr ⟨Sum.inl (v, false), Finset.mem_inter.mpr ⟨hf, ?_⟩⟩
    simp [varGadget]
  · refine Finset.card_pos.mpr ⟨Sum.inl (v, true), Finset.mem_inter.mpr ⟨ht, ?_⟩⟩
    simp [varGadget]

private theorem clauseGadget_card_ge_two [DecidableEq V] {F : ThreeCNF V m}
    {S : Finset (KarpVertex V m)}
    (hS : (karpGraph F).IsVertexCover (S : Set (KarpVertex V m))) (j : Fin m) :
    2 ≤ (S ∩ clauseGadget j).card := by
  have h01 : Sum.inr (j, (0 : Fin 3)) ∈ S ∨ Sum.inr (j, (1 : Fin 3)) ∈ S :=
    hS (show (karpGraph F).Adj (Sum.inr (j, 0)) (Sum.inr (j, 1)) from ⟨rfl, by decide⟩)
  have h02 : Sum.inr (j, (0 : Fin 3)) ∈ S ∨ Sum.inr (j, (2 : Fin 3)) ∈ S :=
    hS (show (karpGraph F).Adj (Sum.inr (j, 0)) (Sum.inr (j, 2)) from ⟨rfl, by decide⟩)
  have h12 : Sum.inr (j, (1 : Fin 3)) ∈ S ∨ Sum.inr (j, (2 : Fin 3)) ∈ S :=
    hS (show (karpGraph F).Adj (Sum.inr (j, 1)) (Sum.inr (j, 2)) from ⟨rfl, by decide⟩)
  by_cases h0 : Sum.inr (j, (0 : Fin 3)) ∈ S
  · rcases h12 with h1 | h2
    · have hsub : ({Sum.inr (j, 0), Sum.inr (j, 1)} : Finset (KarpVertex V m)) ⊆
          S ∩ clauseGadget j := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [clauseGadget, h0, h1]
      have h2c : ({Sum.inr (j, 0), Sum.inr (j, 1)} : Finset (KarpVertex V m)).card = 2 := by
        rw [Finset.card_pair]; simp
      exact h2c ▸ Finset.card_le_card hsub
    · have hsub : ({Sum.inr (j, 0), Sum.inr (j, 2)} : Finset (KarpVertex V m)) ⊆
          S ∩ clauseGadget j := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [clauseGadget, h0, h2]
      have h2c : ({Sum.inr (j, 0), Sum.inr (j, 2)} : Finset (KarpVertex V m)).card = 2 := by
        rw [Finset.card_pair]; simp
      exact h2c ▸ Finset.card_le_card hsub
  · have h1 : Sum.inr (j, (1 : Fin 3)) ∈ S := h01.resolve_left h0
    have h2 : Sum.inr (j, (2 : Fin 3)) ∈ S := h02.resolve_left h0
    have hsub : ({Sum.inr (j, 1), Sum.inr (j, 2)} : Finset (KarpVertex V m)) ⊆
        S ∩ clauseGadget j := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [clauseGadget, h1, h2]
    have h2c : ({Sum.inr (j, 1), Sum.inr (j, 2)} : Finset (KarpVertex V m)).card = 2 := by
      rw [Finset.card_pair]; simp
    exact h2c ▸ Finset.card_le_card hsub

private theorem card_eq_sum_gadgets [Fintype V] [DecidableEq V] (S : Finset (KarpVertex V m)) :
    S.card = (∑ v : V, (S ∩ varGadget v).card) + (∑ j : Fin m, (S ∩ clauseGadget j).card) := by
  have hunion : S = (Finset.univ.biUnion fun v : V ↦ S ∩ varGadget v) ∪
      (Finset.univ.biUnion fun j : Fin m ↦ S ∩ clauseGadget j) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hu
      rcases u with ⟨v, b⟩ | ⟨j, a⟩
      · left; exact ⟨v, hu, by cases b <;> simp [varGadget]⟩
      · right; exact ⟨j, hu, by fin_cases a <;> simp [clauseGadget]⟩
    · rintro (⟨_, hu, _⟩ | ⟨_, hu, _⟩) <;> exact hu
  have hdisj : Disjoint (Finset.univ.biUnion fun v : V ↦ S ∩ varGadget v)
      (Finset.univ.biUnion fun j : Fin m ↦ S ∩ clauseGadget j) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, varGadget,
      clauseGadget, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with ⟨v, _, rfl | rfl⟩ <;> rcases hu2 with ⟨j, _, h | h | h⟩ <;> cases h
  have hdisjV : Set.PairwiseDisjoint (Finset.univ : Finset V) (fun v ↦ S ∩ varGadget v) := by
    intro v₁ _ v₂ _ hne
    change Disjoint (S ∩ varGadget v₁) (S ∩ varGadget v₂)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_inter, varGadget, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1.2 with rfl | rfl <;> rcases hu2.2 with h | h <;> simp [hne] at h
  have hdisjC : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun j ↦ S ∩ clauseGadget j) := by
    intro j₁ _ j₂ _ hne
    change Disjoint (S ∩ clauseGadget j₁) (S ∩ clauseGadget j₂)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_inter, clauseGadget, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1.2 with rfl | rfl | rfl <;> rcases hu2.2 with h | h | h <;> simp [hne] at h
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hdisjV, Finset.card_biUnion hdisjC]

/-- Every vertex cover of `karpGraph F` has cardinality at least `karpBudget V m = |V| + 2m`. -/
theorem karpBudget_le_card_of_isVertexCover [Fintype V] {F : ThreeCNF V m}
    {S : Finset (KarpVertex V m)}
    (hS : (karpGraph F).IsVertexCover (S : Set (KarpVertex V m))) :
    karpBudget V m ≤ S.card := by
  classical
  rw [card_eq_sum_gadgets S, karpBudget]
  have hV : Fintype.card V ≤ ∑ v : V, (S ∩ varGadget v).card := by
    calc
      Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, (S ∩ varGadget v).card := Finset.sum_le_sum fun v _ ↦ varGadget_card_ge_one hS v
  have hC : 2 * m ≤ ∑ j : Fin m, (S ∩ clauseGadget j).card := by
    calc
      2 * m = ∑ _j : Fin m, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ j : Fin m, (S ∩ clauseGadget j).card :=
        Finset.sum_le_sum fun j _ ↦ clauseGadget_card_ge_two hS j
  omega

/-- Every feasible vertex cover of `karpGraph F` uses exact cardinality `|V| + 2m`, exactly `1`
vertex per variable gadget, and exactly `2` vertices per clause triangle. -/
theorem feasibleCover_gadget_cards [Fintype V] [DecidableEq V] {F : ThreeCNF V m}
    {S : Finset (KarpVertex V m)}
    (hS : IsFeasibleCover (karpGraph F) (karpBudget V m) S) :
    S.card = karpBudget V m ∧
    (∀ v : V, (S ∩ varGadget v).card = 1) ∧
    (∀ j : Fin m, (S ∩ clauseGadget j).card = 2) := by
  have hge := karpBudget_le_card_of_isVertexCover hS.1
  have hcard : S.card = karpBudget V m := le_antisymm hS.2 hge
  have hsum := card_eq_sum_gadgets S
  rw [hcard, karpBudget] at hsum
  have hVge : ∀ v : V, 1 ≤ (S ∩ varGadget v).card := varGadget_card_ge_one hS.1
  have hCge : ∀ j : Fin m, 2 ≤ (S ∩ clauseGadget j).card := clauseGadget_card_ge_two hS.1
  have hVsum_ge : Fintype.card V ≤ ∑ v : V, (S ∩ varGadget v).card := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hVge v
  have hCsum_ge : 2 * m ≤ ∑ j : Fin m, (S ∩ clauseGadget j).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hCge j
  have hVeq : ∑ v : V, (S ∩ varGadget v).card = Fintype.card V := by omega
  have hCeq : ∑ j : Fin m, (S ∩ clauseGadget j).card = 2 * m := by omega
  refine ⟨hcard, ?_, ?_⟩
  · intro v
    by_contra hne
    have hgt : 2 ≤ (S ∩ varGadget v).card := by have := hVge v; omega
    have hsum_gt : Fintype.card V < ∑ u : V, (S ∩ varGadget u).card := by
      have h1 := Finset.add_sum_erase Finset.univ (fun u ↦ (S ∩ varGadget u).card)
        (Finset.mem_univ v)
      have h2 : Fintype.card V - 1 ≤ ∑ u ∈ Finset.univ.erase v, (S ∩ varGadget u).card := by
        calc
          Fintype.card V - 1 = ∑ _u ∈ Finset.univ.erase v, 1 := by simp
          _ ≤ ∑ u ∈ Finset.univ.erase v, (S ∩ varGadget u).card :=
            Finset.sum_le_sum fun u _ ↦ hVge u
      have hv_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    omega
  · intro j
    by_contra hne
    have hgt : 3 ≤ (S ∩ clauseGadget j).card := by have := hCge j; omega
    have hsum_gt : 2 * m < ∑ i : Fin m, (S ∩ clauseGadget i).card := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (S ∩ clauseGadget i).card)
        (Finset.mem_univ j)
      have h2 : 2 * (m - 1) ≤ ∑ i ∈ Finset.univ.erase j, (S ∩ clauseGadget i).card := by
        calc
          2 * (m - 1) = ∑ _i ∈ Finset.univ.erase j, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ i ∈ Finset.univ.erase j, (S ∩ clauseGadget i).card :=
            Finset.sum_le_sum fun i _ ↦ hCge i
      have hj_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm ↦ by subst hm; exact Fin.elim0 j
      omega
    omega

/-- In any feasible cover `S`, the two literal vertices of each variable `v` have opposite
membership: `inl (v, true) ∈ S ↔ inl (v, false) ∉ S`. -/
theorem feasibleCover_literal_xor [Fintype V] {F : ThreeCNF V m} {S : Finset (KarpVertex V m)}
    (hS : IsFeasibleCover (karpGraph F) (karpBudget V m) S) (v : V) :
    Sum.inl (v, true) ∈ S ↔ Sum.inl (v, false) ∉ S := by
  classical
  have h1 := (feasibleCover_gadget_cards hS).2.1 v
  have hadj : Sum.inl (v, false) ∈ S ∨ Sum.inl (v, true) ∈ S :=
    hS.1 (show (karpGraph F).Adj (Sum.inl (v, false)) (Sum.inl (v, true)) from ⟨rfl, rfl⟩)
  constructor
  · intro ht hf
    have hsub : varGadget (m := m) v ⊆ S ∩ varGadget v := by
      intro u hu
      simp only [varGadget, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [varGadget, hf, ht]
    have h2 : (varGadget (m := m) v).card = 2 := by
      rw [varGadget, Finset.card_pair]; simp
    have hle := Finset.card_le_card hsub
    omega
  · intro hnf
    exact hadj.resolve_left hnf

/-- Extract a Boolean assignment from a vertex cover `S` by reading whether `(v, false) ∈ S`
(equivalently, `(v, true)` is chosen in the complementary independent set `Sᶜ`). -/
def extractAssign [DecidableEq V] (S : Finset (KarpVertex V m)) : V → Bool :=
  fun v ↦ decide (Sum.inl (v, false) ∈ S)

/-- The assignment extracted from any feasible vertex cover satisfies `F.toCNF`. -/
theorem extractAssign_mem_solSet [Fintype V] [DecidableEq V] {F : ThreeCNF V m}
    {S : Finset (KarpVertex V m)}
    (hS : IsFeasibleCover (karpGraph F) (karpBudget V m) S) :
    extractAssign S ∈ solSet F.toCNF := by
  rw [mem_solSet_iff, ThreeCNF.eval_toCNF_eq_true_iff]
  intro j
  have h2 := (feasibleCover_gadget_cards hS).2.2 j
  have hex : ∃ a : Fin 3, Sum.inr (j, a) ∉ S := by
    by_contra hall
    push Not at hall
    have hsub : clauseGadget (V := V) j ⊆ S ∩ clauseGadget j := by
      intro u hu
      simp only [clauseGadget, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [clauseGadget, hall]
    have h3 : (clauseGadget (V := V) j).card = 3 := by
      simp [clauseGadget]
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨a, ha⟩ := hex
  have hconn : (karpGraph F).Adj (Sum.inr (j, a)) (Sum.inl (F j a).negate) := rfl
  have hlit : Sum.inl (F j a).negate ∈ S := (hS.1 hconn).resolve_left ha
  refine ⟨a, ?_⟩
  rcases hFj : F j a with ⟨v, b⟩
  rw [hFj] at hlit
  cases b
  · have ht : Sum.inl (v, true) ∈ S := by simpa [Std.Sat.Literal.negate] using hlit
    have hnf : Sum.inl (v, false) ∉ S := (feasibleCover_literal_xor hS v).mp ht
    simp [extractAssign, hnf]
  · have hf : Sum.inl (v, false) ∈ S := by simpa [Std.Sat.Literal.negate] using hlit
    simp [extractAssign, hf]

/-- Boolean membership predicate for `coverOfAssign`. -/
private def coverPred (σ : V → Bool) (satIdx : Fin m → Fin 3) : KarpVertex V m → Bool
  | Sum.inl (v, b) => decide (b = !(σ v))
  | Sum.inr (j, a) => decide (a ≠ satIdx j)

/-- Construct a feasible vertex cover of `karpGraph F` from a satisfying assignment `σ` and a
choice `satIdx j : Fin 3` of one satisfied literal in each clause `j`. -/
def coverOfAssign [Fintype V] (σ : V → Bool) (satIdx : Fin m → Fin 3) :
    Finset (KarpVertex V m) :=
  Finset.univ.filter fun u ↦ coverPred σ satIdx u = true

private theorem mem_coverOfAssign_inl [Fintype V] (σ : V → Bool) (satIdx : Fin m → Fin 3)
    (v : V) (b : Bool) :
    Sum.inl (v, b) ∈ coverOfAssign σ satIdx ↔ b = !(σ v) := by
  simp [coverOfAssign, coverPred]

private theorem mem_coverOfAssign_inr [Fintype V] (σ : V → Bool) (satIdx : Fin m → Fin 3)
    (j : Fin m) (a : Fin 3) :
    Sum.inr (j, a) ∈ coverOfAssign σ satIdx ↔ a ≠ satIdx j := by
  simp [coverOfAssign, coverPred]

/-- `coverOfAssign σ satIdx` is a feasible vertex cover of `karpGraph F` of exact size
`|V| + 2m` whenever `satIdx j` selects a literal satisfied by `σ` in every clause `j`. -/
theorem coverOfAssign_isFeasibleCover [Fintype V] {F : ThreeCNF V m} {σ : V → Bool}
    {satIdx : Fin m → Fin 3}
    (hsat : ∀ j : Fin m, σ (F j (satIdx j)).1 = (F j (satIdx j)).2) :
    IsFeasibleCover (karpGraph F) (karpBudget V m) (coverOfAssign σ satIdx) := by
  classical
  constructor
  · intro u w hadj
    rcases u with ⟨v₁, b₁⟩ | ⟨j₁, a₁⟩ <;> rcases w with ⟨v₂, b₂⟩ | ⟨j₂, a₂⟩
    · rcases hadj with ⟨rfl, rfl⟩
      simp only [Finset.mem_coe, mem_coverOfAssign_inl]
      cases σ v₁ <;> cases b₂ <;> simp
    · change (v₁, b₁) = (F j₂ a₂).negate at hadj
      simp only [Finset.mem_coe, mem_coverOfAssign_inl, mem_coverOfAssign_inr]
      by_cases ha : a₂ = satIdx j₂
      · left
        subst ha
        have h1 := hsat j₂
        rcases hFj : F j₂ (satIdx j₂) with ⟨v, b⟩
        rw [hFj] at h1 hadj
        simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hadj
        rcases hadj with ⟨rfl, rfl⟩
        simp [h1]
      · exact Or.inr ha
    · change (v₂, b₂) = (F j₁ a₁).negate at hadj
      simp only [Finset.mem_coe, mem_coverOfAssign_inl, mem_coverOfAssign_inr]
      by_cases ha : a₁ = satIdx j₁
      · right
        subst ha
        have h1 := hsat j₁
        rcases hFj : F j₁ (satIdx j₁) with ⟨v, b⟩
        rw [hFj] at h1 hadj
        simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hadj
        rcases hadj with ⟨rfl, rfl⟩
        simp [h1]
      · exact Or.inl ha
    · rcases hadj with ⟨rfl, hne⟩
      simp only [Finset.mem_coe, mem_coverOfAssign_inr]
      by_cases h1 : a₁ = satIdx j₁
      · exact Or.inr fun h2 ↦ hne (h1.trans h2.symm)
      · exact Or.inl h1
  · rw [card_eq_sum_gadgets (coverOfAssign σ satIdx), karpBudget]
    have hV : ∀ v : V, (coverOfAssign (m := m) σ satIdx ∩ varGadget v).card = 1 := by
      intro v
      have heq : coverOfAssign (m := m) σ satIdx ∩ varGadget v = {Sum.inl (v, !(σ v))} := by
        ext u
        simp only [Finset.mem_inter, varGadget, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, rfl | rfl⟩
          · rw [mem_coverOfAssign_inl] at hu; simp [hu]
          · rw [mem_coverOfAssign_inl] at hu; simp [hu]
        · rintro rfl
          refine ⟨(mem_coverOfAssign_inl σ satIdx v (!(σ v))).mpr rfl, ?_⟩
          cases σ v <;> simp
      rw [heq, Finset.card_singleton]
    have hC : ∀ j : Fin m, (coverOfAssign (V := V) σ satIdx ∩ clauseGadget j).card = 2 := by
      intro j
      have heq : coverOfAssign (V := V) σ satIdx ∩ clauseGadget j =
          (clauseGadget j).erase (Sum.inr (j, satIdx j)) := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_erase, clauseGadget, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hu, rfl | rfl | rfl⟩ <;>
            · rw [mem_coverOfAssign_inr] at hu; simp [hu]
        · rintro ⟨hne, rfl | rfl | rfl⟩ <;>
            · refine ⟨(mem_coverOfAssign_inr σ satIdx j _).mpr ?_, by simp⟩
              intro h; exact hne (by simp [h])
      have hmem : Sum.inr (j, satIdx j) ∈ clauseGadget (V := V) j := by
        rcases h : satIdx j with ⟨k, hk⟩
        have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk3 with rfl | rfl | rfl <;> simp [clauseGadget]
      have h3 : (clauseGadget (V := V) j).card = 3 := by simp [clauseGadget]
      rw [heq, Finset.card_erase_of_mem hmem, h3]
    simp [hV, hC, Nat.mul_comm]

/-- **Exact satisfiability preservation (`main.tex:340`)**: a 3-CNF formula `F` is satisfiable iff
its Karp vertex-cover graph admits a feasible vertex cover of budget `|V| + 2m`. -/
theorem karp_satisfiable_iff_exists_feasibleCover [Fintype V] (F : ThreeCNF V m) :
    F.toCNF.Satisfiable ↔
      ∃ S : Finset (KarpVertex V m), IsFeasibleCover (karpGraph F) (karpBudget V m) S := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    have hclauses := (ThreeCNF.eval_toCNF_eq_true_iff F σ).mp hσ
    choose satIdx hsat using hclauses
    exact ⟨coverOfAssign σ satIdx, coverOfAssign_isFeasibleCover hsat⟩
  · rintro ⟨S, hS⟩
    exact ⟨extractAssign S, mem_solSet_iff.mp (extractAssign_mem_solSet hS)⟩

/-- Exact satisfiability preservation expressed via Mathlib's `SimpleGraph.vertexCoverNum`. -/
theorem karp_satisfiable_iff_vertexCoverNum_le [Fintype V] (F : ThreeCNF V m) :
    F.toCNF.Satisfiable ↔ (karpGraph F).vertexCoverNum ≤ (karpBudget V m : ℕ∞) := by
  classical
  rw [karp_satisfiable_iff_exists_feasibleCover]
  constructor
  · rintro ⟨S, hcov, hcard⟩
    calc
      (karpGraph F).vertexCoverNum ≤ ((S : Set (KarpVertex V m)).encard) := hcov.vertexCoverNum_le
      _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
      _ ≤ (karpBudget V m : ℕ∞) := by exact_mod_cast hcard
  · intro hle
    obtain ⟨s, hscard, hscov⟩ := SimpleGraph.vertexCoverNum_exists (karpGraph F)
    let S : Finset (KarpVertex V m) := s.toFinset
    have hScoe : (S : Set (KarpVertex V m)) = s := Set.coe_toFinset s
    refine ⟨S, hScoe.symm ▸ hscov, ?_⟩
    have h1 : (S.card : ℕ∞) ≤ (karpBudget V m : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard S, hScoe, hscard]
      exact hle
    exact_mod_cast h1

/-- Exact satisfiability preservation in the complementary independent-set view
(`main.tex:340,347`): `F.toCNF` is satisfiable iff `karpGraph F` has an independent set of size
`|V| + m`. -/
theorem karp_satisfiable_iff_exists_indepSet [Fintype V] (F : ThreeCNF V m) :
    F.toCNF.Satisfiable ↔
      ∃ I : Finset (KarpVertex V m), (karpGraph F).IsNIndepSet (Fintype.card V + m) I := by
  classical
  rw [karp_satisfiable_iff_exists_feasibleCover]
  have htot : Fintype.card (KarpVertex V m) = 2 * Fintype.card V + 3 * m := by
    simp [KarpVertex]
    ring
  constructor
  · rintro ⟨S, hS⟩
    have hScard := (feasibleCover_gadget_cards hS).1
    refine ⟨Sᶜ, ?_, ?_⟩
    · rw [Finset.coe_compl]
      exact SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr hS.1
    · rw [Finset.card_compl, htot, hScard, karpBudget]
      omega
  · rintro ⟨I, hIindep, hIcard⟩
    refine ⟨Iᶜ, ?_, ?_⟩
    · rw [Finset.coe_compl]
      exact SimpleGraph.isVertexCover_compl.mpr hIindep
    · rw [Finset.card_compl, htot, hIcard, karpBudget]
      omega

/-- **Proposition 6.1, Part 1 (`main.tex:342-344`, positive literal vertex)**: Under the standard
3-SAT to VC reduction, non-backbone status of a SAT variable `v` is equivalent to non-backbone
status of its positive literal vertex `Sum.inl (v, true)` in the VC instance. -/
theorem karp_nonBackbone_iff_literal_true [Fintype V] (F : ThreeCNF V m) (v : V) :
    IsNonBackbone F.toCNF v ↔
      IsVCNonBackbone (karpGraph F) (karpBudget V m) (Sum.inl (v, true)) := by
  classical
  rw [isNonBackbone_iff]
  constructor
  · rintro ⟨σ₁, h₁, σ₂, h₂, hne⟩
    choose idx₁ hidx₁ using (ThreeCNF.eval_toCNF_eq_true_iff F σ₁).mp (mem_solSet_iff.mp h₁)
    choose idx₂ hidx₂ using (ThreeCNF.eval_toCNF_eq_true_iff F σ₂).mp (mem_solSet_iff.mp h₂)
    refine ⟨coverOfAssign σ₁ idx₁, coverOfAssign σ₂ idx₂,
      coverOfAssign_isFeasibleCover hidx₁, coverOfAssign_isFeasibleCover hidx₂, ?_⟩
    simp only [mem_coverOfAssign_inl]
    intro hiff
    apply hne
    cases hσ₁ : σ₁ v <;> cases hσ₂ : σ₂ v <;> simp_all
  · rintro ⟨S₁, S₂, h₁, h₂, hne⟩
    refine ⟨extractAssign S₁, extractAssign_mem_solSet h₁,
      extractAssign S₂, extractAssign_mem_solSet h₂, ?_⟩
    intro heq
    apply hne
    have hxor₁ := feasibleCover_literal_xor h₁ v
    have hxor₂ := feasibleCover_literal_xor h₂ v
    have hfalse : Sum.inl (v, false) ∈ S₁ ↔ Sum.inl (v, false) ∈ S₂ := by
      simpa [extractAssign] using congrArg (· = true) heq
    tauto

/-- **Proposition 6.1, Part 1 (`main.tex:342-344`, negative literal vertex)**: Non-backbone status
of a SAT variable `v` is also equivalent to non-backbone status of `Sum.inl (v, false)`. -/
theorem karp_nonBackbone_iff_literal_false [Fintype V] (F : ThreeCNF V m) (v : V) :
    IsNonBackbone F.toCNF v ↔
      IsVCNonBackbone (karpGraph F) (karpBudget V m) (Sum.inl (v, false)) := by
  rw [karp_nonBackbone_iff_literal_true]
  constructor
  · rintro ⟨S₁, S₂, h₁, h₂, hne⟩
    have hx₁ := feasibleCover_literal_xor h₁ v
    have hx₂ := feasibleCover_literal_xor h₂ v
    exact ⟨S₁, S₂, h₁, h₂, by tauto⟩
  · rintro ⟨S₁, S₂, h₁, h₂, hne⟩
    have hx₁ := feasibleCover_literal_xor h₁ v
    have hx₂ := feasibleCover_literal_xor h₂ v
    exact ⟨S₁, S₂, h₁, h₂, by tauto⟩

/-- **Proposition 6.1, Part 1 (`main.tex:342-344`, literal-pair choice form)**: Non-backbone status
of a SAT variable `v` holds iff two feasible vertex covers make different choices on the
variable's literal-pair gadget `varGadget v`. -/
theorem karp_nonBackbone_iff_literalPair [Fintype V] [DecidableEq V] (F : ThreeCNF V m) (v : V) :
    IsNonBackbone F.toCNF v ↔
      ∃ S₁ S₂ : Finset (KarpVertex V m),
        IsFeasibleCover (karpGraph F) (karpBudget V m) S₁ ∧
        IsFeasibleCover (karpGraph F) (karpBudget V m) S₂ ∧
        S₁ ∩ varGadget v ≠ S₂ ∩ varGadget v := by
  rw [karp_nonBackbone_iff_literal_true]
  constructor
  · rintro ⟨S₁, S₂, h₁, h₂, hne⟩
    refine ⟨S₁, S₂, h₁, h₂, fun heq ↦ hne ?_⟩
    have hmem := Finset.ext_iff.mp heq (Sum.inl (v, true))
    simp only [Finset.mem_inter, varGadget, Finset.mem_insert, Finset.mem_singleton,
      or_true, and_true] at hmem
    exact hmem
  · rintro ⟨S₁, S₂, h₁, h₂, hne⟩
    refine ⟨S₁, S₂, h₁, h₂, fun hiff ↦ hne ?_⟩
    have hx₁ := feasibleCover_literal_xor h₁ v
    have hx₂ := feasibleCover_literal_xor h₂ v
    ext u
    simp only [Finset.mem_inter, varGadget, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, rfl | rfl⟩
      · exact ⟨by tauto, Or.inl rfl⟩
      · exact ⟨hiff.mp hu, Or.inr rfl⟩
    · rintro ⟨hu, rfl | rfl⟩
      · exact ⟨by tauto, Or.inl rfl⟩
      · exact ⟨hiff.mpr hu, Or.inr rfl⟩

/-- A partial assignment `ρ : V → Option Bool` falsifies a 3-clause `c` if it assigns every
literal of `c` to false (`main.tex:347`). -/
def FalsifiesThreeClause (ρ : V → Option Bool) (c : ThreeClause V) : Prop :=
  ∀ a : Fin 3, ρ (c a).1 = some !(c a).2

/-- A vertex set `S` respects a partial assignment `ρ` on variable gadgets if for every assigned
variable `ρ v = some b`, the literal `(v, b)` is selected in the complementary independent set
(`(v, b) ∉ S` and `(v, !b) ∈ S`). -/
def RespectsPartial (ρ : V → Option Bool) (S : Finset (KarpVertex V m)) : Prop :=
  ∀ v b, ρ v = some b → Sum.inl (v, b) ∉ S ∧ Sum.inl (v, !b) ∈ S

/-- **Proposition 6.1, Part 2a (`main.tex:343-344,347`)**: If a partial assignment `ρ` falsifies
clause `j`, then every vertex cover `S` of `karpGraph F` respecting `ρ` must include all three
vertices of clause `j`'s triangle gadget. -/
theorem karp_clauseConflict_forces_full_triangle [DecidableEq V] {F : ThreeCNF V m}
    {ρ : V → Option Bool} {j : Fin m} {S : Finset (KarpVertex V m)}
    (hcov : (karpGraph F).IsVertexCover (S : Set (KarpVertex V m)))
    (hresp : RespectsPartial ρ S)
    (hfal : FalsifiesThreeClause ρ (F j)) :
    clauseGadget j ⊆ S ∧ (S ∩ clauseGadget j).card = 3 := by
  have hall : ∀ a : Fin 3, Sum.inr (j, a) ∈ S := by
    intro a
    have hρa : ρ (F j a).1 = some !(F j a).2 := hfal a
    have hnot : Sum.inl (F j a).negate ∉ S := (hresp (F j a).1 (!(F j a).2) hρa).1
    exact (hcov (show (karpGraph F).Adj (Sum.inr (j, a)) (Sum.inl (F j a).negate) from
      rfl)).resolve_right hnot
  have hsub : clauseGadget (V := V) j ⊆ S := by
    intro u hu
    simp only [clauseGadget, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> exact hall _
  refine ⟨hsub, ?_⟩
  rw [Finset.inter_eq_right.mpr hsub]
  simp [clauseGadget]

/-- **Proposition 6.1, Part 2b (`main.tex:343-344,347`)**: If a partial assignment `ρ` falsifies a
clause `j`, no feasible vertex cover of `karpGraph F` within budget `|V| + 2m` can respect `ρ`. -/
theorem karp_clauseConflict_no_feasibleCover [Fintype V] {F : ThreeCNF V m} {ρ : V → Option Bool}
    {j : Fin m} (hfal : FalsifiesThreeClause ρ (F j)) :
    ¬ ∃ S : Finset (KarpVertex V m),
        IsFeasibleCover (karpGraph F) (karpBudget V m) S ∧ RespectsPartial ρ S := by
  classical
  rintro ⟨S, hfeas, hresp⟩
  have h3 := (karp_clauseConflict_forces_full_triangle hfeas.1 hresp hfal).2
  have h2 := (feasibleCover_gadget_cards hfeas).2.2 j
  omega

/-- Local clause-gadget satisfiability under a partial assignment `ρ`: there exists a subset
`T ⊆ clauseGadget j` of size at most `2` that covers every triangle edge of clause `j` and every
connecting edge whose variable-gadget endpoint is forced outside the cover by `ρ`. -/
def ClauseGadgetCompletable (F : ThreeCNF V m) (ρ : V → Option Bool) (j : Fin m) : Prop :=
  ∃ T : Finset (Fin 3), T.card ≤ 2 ∧
    (∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → a₁ ∈ T ∨ a₂ ∈ T) ∧
    (∀ a : Fin 3, ρ (F j a).1 = some !(F j a).2 → a ∈ T)

/-- **Proposition 6.1, Part 2c (`main.tex:343-344,347`, exact local equivalence)**: When a partial
assignment `ρ` assigns all variables occurring in clause `j`, `ρ` falsifies clause `j` if and only
if clause `j`'s triangle gadget cannot be completed within its local budget of `2` vertices. -/
theorem karp_clauseConflict_iff_gadget_unsat (F : ThreeCNF V m) (ρ : V → Option Bool) (j : Fin m)
    (hassigned : ∀ a : Fin 3, (ρ (F j a).1).isSome) :
    FalsifiesThreeClause ρ (F j) ↔ ¬ ClauseGadgetCompletable F ρ j := by
  constructor
  · rintro hfal ⟨T, hcard, _, hconn⟩
    have huniv : (Finset.univ : Finset (Fin 3)) ⊆ T := fun a _ ↦ hconn a (hfal a)
    have h3 : 3 ≤ T.card := by
      simpa using Finset.card_le_card huniv
    omega
  · intro hnot a
    by_contra hne
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hassigned a)
    have hbeq : b = (F j a).2 := by
      cases b <;> cases hlit : (F j a).2 <;> simp_all
    have hsat_a : ρ (F j a).1 = some (F j a).2 := by rw [hb, hbeq]
    apply hnot
    refine ⟨Finset.univ.erase a, ?_, ?_, ?_⟩
    · simp
    · intro a₁ a₂ hne12
      by_cases h1 : a₁ = a
      · exact Or.inr (Finset.mem_erase.mpr ⟨fun h2 ↦ hne12 (h1.trans h2.symm), Finset.mem_univ _⟩)
      · exact Or.inl (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩)
    · intro a' hfal'
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rw [hsat_a] at hfal'
      have hcontra := Option.some.inj hfal'
      cases (F j a').2 <;> simp at hcontra

end CoverStructure

/-- Joint non-vacuity witness for Proposition 6.1 (`main.tex:342-348`): on the 2-variable,
2-clause 3-CNF `(x₀ ∨ x₀ ∨ x₀) ∧ (x₀ ∨ x₁ ∨ ¬x₁)`:
1. `F` is satisfiable and `karpGraph F` has a feasible cover of budget `2 + 4 = 6`;
2. `x₀` is backbone and its literal vertex `inl (0, true)` is VC-backbone;
3. `x₁` is non-backbone and its literal vertex `inl (1, true)` is VC-non-backbone;
4. the partial assignment `ρ(0) = some false` falsifies clause `0`, so no feasible cover respects
   `ρ`. -/
theorem karp_reduction_nonvacuity_witness :
    let F : ThreeCNF (Fin 2) 2 := fun j ↦
      if j = 0 then fun _ ↦ (0, true)
      else fun a ↦ if a = 0 then (0, true) else if a = 1 then (1, true) else (1, false)
    let ρ : Fin 2 → Option Bool := fun v ↦ if v = 0 then some false else none
    F.toCNF.Satisfiable ∧
    IsBackbone F.toCNF 0 ∧
    IsVCBackbone (karpGraph F) (karpBudget (Fin 2) 2) (Sum.inl (0, true)) ∧
    IsNonBackbone F.toCNF 1 ∧
    IsVCNonBackbone (karpGraph F) (karpBudget (Fin 2) 2) (Sum.inl (1, true)) ∧
    FalsifiesThreeClause ρ (F 0) ∧
    ¬ ∃ S : Finset (KarpVertex (Fin 2) 2),
        IsFeasibleCover (karpGraph F) (karpBudget (Fin 2) 2) S ∧ RespectsPartial ρ S := by
  intro F ρ
  have hσ₀ : (fun v : Fin 2 ↦ if v = 0 then true else false) ∈ solSet F.toCNF := by
    rw [mem_solSet_iff, ThreeCNF.eval_toCNF_eq_true_iff]
    intro j
    fin_cases j
    · exact ⟨0, by simp [F]⟩
    · exact ⟨0, by simp [F]⟩
  have hσ₁ : (fun _ : Fin 2 ↦ true) ∈ solSet F.toCNF := by
    rw [mem_solSet_iff, ThreeCNF.eval_toCNF_eq_true_iff]
    intro j
    fin_cases j
    · exact ⟨0, by simp [F]⟩
    · exact ⟨0, by simp [F]⟩
  have hbb0 : IsBackbone F.toCNF 0 := by
    rw [isBackbone_iff]
    intro σ₁ h₁ σ₂ h₂
    have c1 := ((ThreeCNF.eval_toCNF_eq_true_iff F σ₁).mp (mem_solSet_iff.mp h₁)) 0
    have c2 := ((ThreeCNF.eval_toCNF_eq_true_iff F σ₂).mp (mem_solSet_iff.mp h₂)) 0
    obtain ⟨_, ha1⟩ := c1
    obtain ⟨_, ha2⟩ := c2
    simp only [F, ↓reduceIte] at ha1 ha2
    exact ha1.trans ha2.symm
  have hnb1 : IsNonBackbone F.toCNF 1 :=
    (isNonBackbone_iff F.toCNF 1).mpr
      ⟨fun v ↦ if v = 0 then true else false, hσ₀, fun _ ↦ true, hσ₁, by decide⟩
  have hfal : FalsifiesThreeClause ρ (F 0) := by
    intro a
    simp [ρ, F]
  refine ⟨⟨_, mem_solSet_iff.mp hσ₁⟩, hbb0, ?_, hnb1,
    (karp_nonBackbone_iff_literal_true F 1).mp hnb1, hfal,
    karp_clauseConflict_no_feasibleCover hfal⟩
  rw [← not_not (a := IsVCBackbone _ _ _), not_isVCBackbone_iff_isVCNonBackbone,
    ← karp_nonBackbone_iff_literal_true, ← not_isBackbone_iff_isNonBackbone]
  exact not_not.mpr hbb0

end ThreeSATReduction

end Papers.arxiv_2606_16063
