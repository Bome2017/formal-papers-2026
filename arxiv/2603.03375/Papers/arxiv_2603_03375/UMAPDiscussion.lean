module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.TriangularNormDuality
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Papers.arxiv_2603_03375.FiniteClassicalRealization

/-!
# The Theory behind UMAP? (Section 5)

Formalizes Section 5 (`Sec:UMAP`, `sections/Discussion.tex`) of David Wegmann, *"The Theory behind
UMAP?"* (`arXiv:2603.03375v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `WeightedGraph`, `weightedGraphToCFuz`: undirected `W`-weighted graphs and induced classical
  fuzzy sets (`Rem:Graph`).
* `isSNorm_iff_oneSidedMono`, `isSNorm_max`, `probabilisticConorm`: equivalence with Wegmann's
  four-axiom `T`-conorm definition and canonical Gödel/probabilistic conorms (`Def:Conorm`,
  `Examples:Conorm`).
* `fuzzySetUnionSame`, `fuzzySetUnion`, `graphUnion`, `finGraphUnion`,
  `weightedGraphToCFuz_graphUnion`: binary and iterated conorm unions (`Def:FuzzySetUnion`,
  `Def:GraphUnion`, `Step:Union`).
* `umapLocalEDist`, `umapLocalStarEDist`, `umapLocalEPMet`, `umapLocalStarGraph`,
  `umapLocal_claimGraph_finCSing_starEdge`, `umapLocal_offStar_in_finCSing_vs_rawStarEdges`: UMAP
  local star distance, universal metric closure, and `finClassicalSingularNerve` 1-skeleton
  correspondence (`Claim:Graph`).

## Source correspondence

* `Rem:Graph`, `Def:Conorm`, `Examples:Conorm`, `Def:FuzzySetUnion`, `Def:GraphUnion`
  (`sections/Discussion.tex:25–88`)
* `Step:Union` (`sections/Discussion.tex:109–112`)
* `Claim:Graph` (`sections/Discussion.tex:138–154`)

## Formalization Notes

* Fuzzy union identity remark (`sections/Discussion.tex:73`): no `(0, 1]`-valued classical fuzzy
  set acts as a universal neutral element on a nonempty carrier (`ErrataWitnesses.lean`).
* Step 1 edge weight sign (`sections/Discussion.tex:106` vs `:145`): parenthesized exponent
  `exp(-(d - ρ))` matches `exp(-d_i)` (`umapLocalStarGraph`).
* `Claim:Graph` local star distance (`sections/Discussion.tex:142–148`): raw `umapLocalEDist`
  violates `(M3)` for `N ≥ 3` (`umapLocalEDist_not_triangle_of_three_le`); its universal metric
  closure `umapLocalStarEDist` satisfies `(M3)`, agrees on all star edges, and makes off-star pairs
  finite-distance 1-simplices in `finClassicalSingularNerve` for `N ≥ 3`
  (`umapLocal_offStar_in_finCSing_vs_rawStarEdges`).
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory Metric Opposite
open scoped ENNReal NNReal Simplicial

universe u v

noncomputable section

/-- Local instance witnessing `0 ≤ (1 : ℝ)` for `Set.Icc` complete-lattice instances on
`unitInterval`. -/
local instance instFactZeroLeOneUMAPDiscussion : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-! ## Undirected Weighted Graphs and Classical Fuzzy Sets (`Rem:Graph`) -/

section WeightedGraphs

/-- An undirected `W`-weighted graph `(V, E, w_E)` consists of a simple graph `(V, E)` on vertex
type `V` together with an edge weight map `w_E : E → W` (`Subsection:WeightedGraphs`). -/
structure WeightedGraph (V : Type u) (W : Type v) : Type (max u v) where
  /-- The underlying undirected simple graph `(V, E)`. -/
  graph : SimpleGraph V
  /-- The edge weight map `w_E : E → W`. -/
  weights : graph.EdgeLabeling W

theorem WeightedGraph.ext_same_graph {V : Type u} {W : Type v} {G : SimpleGraph V}
    {w₁ w₂ : G.EdgeLabeling W} (h : ∀ e, w₁ e = w₂ e) :
    (⟨G, w₁⟩ : WeightedGraph V W) = ⟨G, w₂⟩ := congrArg (WeightedGraph.mk G) (funext h)

/-- Any undirected `(0, 1]`-weighted graph `(V, E, w_E)` defines a classical fuzzy set `(E, w_E)`
(`Rem:Graph`). -/
def weightedGraphToCFuz {V : Type u} (G : WeightedGraph V (NonBot unitInterval)) : CFuzCat.{u} :=
  ⟨G.graph.edgeSet, G.weights⟩

section WeightedGraphAPI
variable {V : Type u} (G : WeightedGraph V (NonBot unitInterval))
@[simp] theorem weightedGraphToCFuz_carrier :
    (weightedGraphToCFuz G).carrier = G.graph.edgeSet := rfl
@[simp] theorem weightedGraphToCFuz_val (e : G.graph.edgeSet) :
    (weightedGraphToCFuz G).val e = G.weights e := rfl
@[simp] theorem weightedGraphToCFuz_strength (e : G.graph.edgeSet) :
    CFuzCat.strength (X := weightedGraphToCFuz G) e =
      nonBotUnitIntervalEquivIoc (G.weights e) := rfl
theorem weightedGraphToCFuz_strength_coe (e : G.graph.edgeSet) :
    (CFuzCat.strength (X := weightedGraphToCFuz G) e : ℝ) = ((G.weights e).1 : ℝ) := rfl
theorem weightedGraphToCFuz_eq_of :
    weightedGraphToCFuz G =
      CFuzCat.of G.graph.edgeSet (fun e ↦ nonBotUnitIntervalEquivIoc (G.weights e)) := rfl
theorem isFiniteCFuz_weightedGraphToCFuz [Finite V] : IsFiniteCFuz (weightedGraphToCFuz G) := by
  change Finite G.graph.edgeSet; infer_instance
end WeightedGraphAPI

end WeightedGraphs

/-! ## `T`-Conorms / `S`-Norms (`Def:Conorm`, `Examples:Conorm`) -/

section Conorms

/-- Wegmann's four-axiom definition of a `T`-conorm / `S`-norm (symmetry, one-sided monotonicity
in the first variable, associativity, and `c x 0 = x`) is equivalent to `IsSNorm`
(`Def:Conorm`). -/
theorem isSNorm_iff_oneSidedMono (c : unitInterval → unitInterval → unitInterval) :
    IsSNorm c ↔
      (∀ x y, c x y = c y x) ∧ (∀ x y z, x ≤ z → c x y ≤ c z y) ∧
      (∀ x y z, c x (c y z) = c (c x y) z) ∧ (∀ x, c x 0 = x) := by
  rw [isSNorm_iff]
  refine ⟨fun ⟨ha, hc, hm, hz⟩ ↦ ⟨hc, fun x y z h ↦ hm h le_rfl, fun x y z ↦ (ha x y z).symm,
    fun x ↦ (hc x 0).trans (hz x)⟩, fun ⟨hc, hm, ha, hz⟩ ↦
    ⟨fun x y z ↦ (ha x y z).symm, hc, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_, fun x ↦ (hc 0 x).trans (hz x)⟩⟩
  calc c x₁ y₁ ≤ c x₂ y₁ := hm x₁ y₁ x₂ hx
    _ = c y₁ x₂ := hc x₂ y₁
    _ ≤ c y₂ x₂ := hm y₁ x₂ y₂ hy
    _ = c x₂ y₂ := hc y₂ x₂

/-- The maximum map `max` on `[0, 1]` is a `T`-conorm coinciding with `SNorm.godel`
(`Examples:Conorm`). -/
theorem isSNorm_max : IsSNorm (max : unitInterval → unitInterval → unitInterval) := by
  have h : (SNorm.godel : unitInterval → unitInterval → unitInterval) = max :=
    funext fun x ↦ funext fun y ↦ SNorm.godel_apply x y
  exact h ▸ SNorm.godel.isSNorm

theorem max_eq_snormGodel (x y : unitInterval) : max x y = SNorm.godel x y :=
  (SNorm.godel_apply x y).symm
theorem coe_snormGodel_eq_max (x y : unitInterval) :
    (SNorm.godel x y : ℝ) = max (x : ℝ) (y : ℝ) := SNorm.coe_godel x y

/-- The algebraic sum / probabilistic `T`-conorm `P(x, y) = x + y - x * y` coincides with
`SNorm.product` (`Examples:Conorm`). -/
abbrev probabilisticConorm : SNorm := SNorm.product

theorem isSNorm_probabilisticConorm :
    IsSNorm (probabilisticConorm : unitInterval → unitInterval → unitInterval) :=
  SNorm.product.isSNorm
theorem coe_probabilisticConorm (x y : unitInterval) :
    (probabilisticConorm x y : ℝ) = (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) :=
  SNorm.coe_product x y

/-- Restriction of a `T`-conorm `c : SNorm` to `(0, 1] = NonBot unitInterval`, well-defined since
`c(a, b) = 0 ↔ a = 0 ∧ b = 0` (`Def:FuzzySetUnion`). -/
def snormNonBot (c : SNorm) (a b : NonBot unitInterval) : NonBot unitInterval :=
  ⟨c a.1 b.1, fun h ↦ a.2 (c.eq_zero_iff.mp h).1⟩

section SNormNonBotAPI
variable (c : SNorm)
@[simp] theorem snormNonBot_val (a b : NonBot unitInterval) :
    (snormNonBot c a b).1 = c a.1 b.1 := rfl
theorem snormNonBot_comm (a b : NonBot unitInterval) :
    snormNonBot c a b = snormNonBot c b a := Subtype.ext (c.comm a.1 b.1)
theorem snormNonBot_assoc (a b d : NonBot unitInterval) :
    snormNonBot c (snormNonBot c a b) d = snormNonBot c a (snormNonBot c b d) :=
  Subtype.ext (c.assoc a.1 b.1 d.1)
theorem snormNonBot_mono {a₁ a₂ b₁ b₂ : NonBot unitInterval} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    snormNonBot c a₁ b₁ ≤ snormNonBot c a₂ b₂ := c.mono ha hb
theorem left_le_snormNonBot (a b : NonBot unitInterval) : a ≤ snormNonBot c a b :=
  c.left_le a.1 b.1
theorem right_le_snormNonBot (a b : NonBot unitInterval) : b ≤ snormNonBot c a b :=
  c.right_le a.1 b.1
end SNormNonBotAPI

end Conorms

/-! ## Binary and Iterated Unions of Classical Fuzzy Sets and Weighted Graphs
(`Def:FuzzySetUnion`, `Def:GraphUnion`, `Step:Union`) -/

section FuzzyAndGraphUnions

/-- Binary union `(A, μ₁) ∪_c (A, μ₂)` of two classical fuzzy sets with the same underlying set
`α`, with membership strength `x ↦ c(μ₁(x), μ₂(x))` (`Def:FuzzySetUnion`). -/
def fuzzySetUnionSame {α : Type u} (c : SNorm) (μ₁ μ₂ : α → NonBot unitInterval) : CFuzCat.{u} :=
  ⟨α, fun x ↦ snormNonBot c (μ₁ x) (μ₂ x)⟩

section FuzzyUnionAPI
variable {α : Type u} (c : SNorm)
@[simp] theorem fuzzySetUnionSame_carrier (μ₁ μ₂ : α → NonBot unitInterval) :
    (fuzzySetUnionSame c μ₁ μ₂).carrier = α := rfl
@[simp] theorem fuzzySetUnionSame_val (μ₁ μ₂ : α → NonBot unitInterval) (x : α) :
    (fuzzySetUnionSame c μ₁ μ₂).val x = snormNonBot c (μ₁ x) (μ₂ x) := rfl
theorem fuzzySetUnionSame_comm (μ₁ μ₂ : α → NonBot unitInterval) :
    fuzzySetUnionSame c μ₁ μ₂ = fuzzySetUnionSame c μ₂ μ₁ :=
  congrArg (CValCat.mk α) (funext fun x ↦ snormNonBot_comm c (μ₁ x) (μ₂ x))
theorem fuzzySetUnionSame_assoc (μ₁ μ₂ μ₃ : α → NonBot unitInterval) :
    fuzzySetUnionSame c μ₁ (fuzzySetUnionSame c μ₂ μ₃).val =
      fuzzySetUnionSame c (fuzzySetUnionSame c μ₁ μ₂).val μ₃ :=
  congrArg (CValCat.mk α) (funext fun x ↦ (snormNonBot_assoc c (μ₁ x) (μ₂ x) (μ₃ x)).symm)
theorem fuzzySetUnionSame_val_mono {μ₁ ν₁ μ₂ ν₂ : α → NonBot unitInterval}
    (h₁ : ∀ x, μ₁ x ≤ ν₁ x) (h₂ : ∀ x, μ₂ x ≤ ν₂ x) (x : α) :
    (fuzzySetUnionSame c μ₁ μ₂).val x ≤ (fuzzySetUnionSame c ν₁ ν₂).val x :=
  snormNonBot_mono c (h₁ x) (h₂ x)

/-- Binary union `A ∪_c B` of two classical fuzzy sets `A, B : CFuzCat` with equal underlying
carriers `h : A.carrier = B.carrier` (`Def:FuzzySetUnion`). -/
def fuzzySetUnion (A B : CFuzCat.{u}) (h : A.carrier = B.carrier) : CFuzCat.{u} :=
  fuzzySetUnionSame c A.val (fun x ↦ B.val (cast h x))

@[simp] theorem fuzzySetUnion_carrier (A B : CFuzCat.{u}) (h : A.carrier = B.carrier) :
    (fuzzySetUnion c A B h).carrier = A.carrier := rfl
@[simp] theorem fuzzySetUnion_val (A B : CFuzCat.{u}) (h : A.carrier = B.carrier) (x : A.carrier) :
    (fuzzySetUnion c A B h).val x = snormNonBot c (A.val x) (B.val (cast h x)) := rfl
theorem fuzzySetUnion_comm (A B : CFuzCat.{u}) (h : A.carrier = B.carrier) :
    fuzzySetUnion c A B h = fuzzySetUnion c B A h.symm := by
  cases A with | mk α μ₁ => cases B with | mk β μ₂ =>
    dsimp only at h; subst h; exact fuzzySetUnionSame_comm c μ₁ μ₂
theorem fuzzySetUnion_assoc (A B C : CFuzCat.{u}) (hAB : A.carrier = B.carrier)
    (hBC : B.carrier = C.carrier) :
    fuzzySetUnion c A (fuzzySetUnion c B C hBC) hAB =
      fuzzySetUnion c (fuzzySetUnion c A B hAB) C (hAB.trans hBC) := by
  cases A with | mk α μ₁ => cases B with | mk β μ₂ => cases C with | mk γ μ₃ =>
    dsimp only at hAB hBC; subst hAB; subst hBC; exact fuzzySetUnionSame_assoc c μ₁ μ₂ μ₃
theorem fuzzySetUnion_empty_right (A B : CFuzCat.{u}) (h : A.carrier = B.carrier)
    [IsEmpty A.carrier] : fuzzySetUnion c A B h = A := by
  cases A with | mk α _ => exact congrArg (CValCat.mk α) (funext fun x ↦ isEmptyElim x)
end FuzzyUnionAPI

section GraphUnionAPI
variable (c : SNorm) {V : Type u} {G : SimpleGraph V}

/-- Binary union `w₁ ∪_c w₂` of edge weightings on a common simple graph `G` with respect to a
`T`-conorm `c : SNorm` (`Def:GraphUnion`). -/
def graphUnion (w₁ w₂ : G.EdgeLabeling (NonBot unitInterval)) :
    G.EdgeLabeling (NonBot unitInterval) := fun e ↦ snormNonBot c (w₁ e) (w₂ e)

@[simp] theorem graphUnion_apply (w₁ w₂ : G.EdgeLabeling (NonBot unitInterval)) (e : G.edgeSet) :
    graphUnion c w₁ w₂ e = snormNonBot c (w₁ e) (w₂ e) := rfl
@[simp] theorem graphUnion_get (w₁ w₂ : G.EdgeLabeling (NonBot unitInterval)) (u v : V)
    (h : G.Adj u v) :
    (graphUnion c w₁ w₂).get u v h = snormNonBot c (w₁.get u v h) (w₂.get u v h) := rfl
theorem graphUnion_comm (w₁ w₂ : G.EdgeLabeling (NonBot unitInterval)) :
    graphUnion c w₁ w₂ = graphUnion c w₂ w₁ := funext fun e ↦ snormNonBot_comm c (w₁ e) (w₂ e)
theorem graphUnion_assoc (w₁ w₂ w₃ : G.EdgeLabeling (NonBot unitInterval)) :
    graphUnion c w₁ (graphUnion c w₂ w₃) = graphUnion c (graphUnion c w₁ w₂) w₃ :=
  funext fun e ↦ (snormNonBot_assoc c (w₁ e) (w₂ e) (w₃ e)).symm

/-- The binary union of undirected `(0, 1]`-weighted graphs coincides with the binary union of
their induced classical fuzzy sets (`Def:GraphUnion`, `Rem:Graph`). -/
theorem weightedGraphToCFuz_graphUnion (w₁ w₂ : G.EdgeLabeling (NonBot unitInterval)) :
    weightedGraphToCFuz ⟨G, graphUnion c w₁ w₂⟩ = fuzzySetUnionSame c w₁ w₂ := rfl
theorem weightedGraphToCFuz_graphUnion_eq_fuzzySetUnion
    (w₁ w₂ : G.EdgeLabeling (NonBot unitInterval)) :
    weightedGraphToCFuz ⟨G, graphUnion c w₁ w₂⟩ =
      fuzzySetUnion c (weightedGraphToCFuz ⟨G, w₁⟩) (weightedGraphToCFuz ⟨G, w₂⟩) rfl := rfl

/-- Finite iterated union `w₀ ∪_c w₁ ∪_c ⋯ ∪_c w_k` of edge weightings on a fixed graph `G` with
respect to a `T`-conorm `c : SNorm` (`Step:Union`). -/
def finGraphUnion (w₀ : G.EdgeLabeling (NonBot unitInterval))
    (ws : List (G.EdgeLabeling (NonBot unitInterval))) :
    G.EdgeLabeling (NonBot unitInterval) := ws.foldl (graphUnion c) w₀

@[simp] theorem finGraphUnion_nil (w₀ : G.EdgeLabeling (NonBot unitInterval)) :
    finGraphUnion c w₀ [] = w₀ := rfl
@[simp] theorem finGraphUnion_cons (w₀ w₁ : G.EdgeLabeling (NonBot unitInterval))
    (ws : List (G.EdgeLabeling (NonBot unitInterval))) :
    finGraphUnion c w₀ (w₁ :: ws) = finGraphUnion c (graphUnion c w₀ w₁) ws := rfl
theorem finGraphUnion_graphUnion_left (w₀ w₁ : G.EdgeLabeling (NonBot unitInterval))
    (ws : List (G.EdgeLabeling (NonBot unitInterval))) :
    finGraphUnion c (graphUnion c w₀ w₁) ws = graphUnion c w₀ (finGraphUnion c w₁ ws) := by
  induction ws generalizing w₀ w₁ with
  | nil => rfl
  | cons w₂ ws ih => simp only [finGraphUnion_cons, ← graphUnion_assoc]; exact ih w₀ _
theorem finGraphUnion_append (w₀ : G.EdgeLabeling (NonBot unitInterval))
    (ws₁ ws₂ : List (G.EdgeLabeling (NonBot unitInterval))) :
    finGraphUnion c w₀ (ws₁ ++ ws₂) = finGraphUnion c (finGraphUnion c w₀ ws₁) ws₂ :=
  List.foldl_append
theorem left_le_finGraphUnion (w₀ : G.EdgeLabeling (NonBot unitInterval))
    (ws : List (G.EdgeLabeling (NonBot unitInterval))) (e : G.edgeSet) :
    w₀ e ≤ finGraphUnion c w₀ ws e := by
  induction ws generalizing w₀ with
  | nil => exact le_rfl
  | cons w₁ ws ih => exact (left_le_snormNonBot c (w₀ e) (w₁ e)).trans (ih (graphUnion c w₀ w₁))
theorem le_finGraphUnion_of_mem (w₀ : G.EdgeLabeling (NonBot unitInterval))
    {ws : List (G.EdgeLabeling (NonBot unitInterval))}
    {w : G.EdgeLabeling (NonBot unitInterval)} (hw : w ∈ ws) (e : G.edgeSet) :
    w e ≤ finGraphUnion c w₀ ws e := by
  induction ws generalizing w₀ with
  | nil => cases hw
  | cons w₁ ws ih =>
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact (right_le_snormNonBot c (w₀ e) (w e)).trans
        (left_le_finGraphUnion c (graphUnion c w₀ w) ws e)
    · exact ih (graphUnion c w₀ w₁) hmem
end GraphUnionAPI

/-- UMAP probabilistic iterated graph union using `SNorm.product` (`Step:Union`). -/
abbrev umapProbabilisticGraphUnion {V : Type u} {G : SimpleGraph V}
    (w₀ : G.EdgeLabeling (NonBot unitInterval))
    (ws : List (G.EdgeLabeling (NonBot unitInterval))) :
    G.EdgeLabeling (NonBot unitInterval) := finGraphUnion probabilisticConorm w₀ ws

end FuzzyAndGraphUnions

/-! ## UMAP Local Star Distance, Metric Closure, and `Claim:Graph` -/

section UMAPLocalMetricAndGraph

/-- Non-bottom unit-interval exponential `exp(-r) ∈ (0, 1]` for finite `r : ℝ≥0` (`Claim:Graph`). -/
def expNegNonBot (r : ℝ≥0) : NonBot unitInterval :=
  ⟨expNegUnit (r : ℝ≥0∞), expNegUnit_ne_zero ENNReal.coe_ne_top⟩

@[simp] theorem expNegNonBot_val (r : ℝ≥0) : (expNegNonBot r).1 = expNegUnit (r : ℝ≥0∞) := rfl
theorem coe_expNegNonBot_nnreal (r : ℝ≥0) :
    ((expNegNonBot r).1 : ℝ) = Real.exp (-(r : ℝ)) := by
  rw [expNegNonBot_val, coe_expNegUnit ENNReal.coe_ne_top, ENNReal.coe_toReal]

private theorem fin_le_two_eq {N : ℕ} (hN : N ≤ 2) (a b c : Fin N) :
    a = b ∨ a = c ∨ b = c := by
  rcases (by omega : a.1 = b.1 ∨ a.1 = c.1 ∨ b.1 = c.1) with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

section LocalDistance
variable {N : ℕ} (d : Fin N → Fin N → ℝ≥0) (i : Fin N) (ρ : ℝ≥0)

/-- The local star distance `d_i` around `x_i` from `Claim:Graph` (with diagonal normalized to
`0`): `0` if `j = k`, `(d j k - ρ : ℝ≥0)` if `j ≠ k` and `i = j ∨ i = k`, and `⊤` otherwise. -/
def umapLocalEDist (j k : Fin N) : ℝ≥0∞ :=
  if j = k then 0 else if i = j ∨ i = k then ((d j k - ρ : ℝ≥0) : ℝ≥0∞) else ⊤

@[simp] theorem umapLocalEDist_self (j : Fin N) : umapLocalEDist d i ρ j j = 0 := by
  simp [umapLocalEDist]
theorem umapLocalEDist_center_left {j : Fin N} (hji : j ≠ i) :
    umapLocalEDist d i ρ i j = ((d i j - ρ : ℝ≥0) : ℝ≥0∞) := by simp [umapLocalEDist, hji.symm]
theorem umapLocalEDist_center_right {j : Fin N} (hji : j ≠ i) :
    umapLocalEDist d i ρ j i = ((d j i - ρ : ℝ≥0) : ℝ≥0∞) := by simp [umapLocalEDist, hji]
theorem umapLocalEDist_off_star {j k : Fin N} (hjk : j ≠ k) (hji : j ≠ i) (hki : k ≠ i) :
    umapLocalEDist d i ρ j k = ⊤ := by simp [umapLocalEDist, hjk, hji.symm, hki.symm]

/-- When `N ≤ 2`, `umapLocalEDist` satisfies the triangle inequality (`Claim:Graph`). -/
theorem umapLocalEDist_triangle_of_le_two (hN : N ≤ 2) (j k l : Fin N) :
    umapLocalEDist d i ρ j l ≤ umapLocalEDist d i ρ j k + umapLocalEDist d i ρ k l := by
  rcases fin_le_two_eq hN j k l with rfl | rfl | rfl <;> simp

/-- For every `N ≥ 3`, `umapLocalEDist` violates the triangle inequality on distinct vertices
`j, l ≠ i`, since `d_i(j, i) + d_i(i, l) < ⊤ = d_i(j, l)` (`Claim:Graph`). -/
theorem umapLocalEDist_not_triangle_of_three_le (hN : 3 ≤ N) :
    ∃ j l : Fin N,
      umapLocalEDist d i ρ j i + umapLocalEDist d i ρ i l < umapLocalEDist d i ρ j l := by
  have hpair : ∃ j l : Fin N, j ≠ i ∧ l ≠ i ∧ j ≠ l := by
    by_cases h0 : i.1 = 0
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff, h0], by simp [Fin.ext_iff, h0],
        by simp [Fin.ext_iff]⟩
    by_cases h1 : i.1 = 1
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff, h1], by simp [Fin.ext_iff, h1],
        by simp [Fin.ext_iff]⟩
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm,
      fun h ↦ h1 (congrArg Fin.val h).symm, by simp [Fin.ext_iff]⟩
  obtain ⟨j, l, hji, hli, hjl⟩ := hpair
  refine ⟨j, l, ?_⟩
  rw [umapLocalEDist_center_right d i ρ hji, umapLocalEDist_center_left d i ρ hli,
    umapLocalEDist_off_star d i ρ hjl hji hli, ← ENNReal.coe_add]
  exact ENNReal.coe_lt_top

/-- Radial distance from the center `i` in the star metric closure (`Claim:Graph`). -/
def umapLocalStarRadius (x : Fin N) : ℝ≥0∞ :=
  if x = i then 0 else ((d i x - ρ : ℝ≥0) : ℝ≥0∞)

/-- Shortest-path extended pseudometric closure `d_i^★` of `umapLocalEDist`: equals `0` on the
diagonal, `d i j - ρ` on star edges `(i, j)`, and `(d i j - ρ) + (d i k - ρ)` between distinct
non-center vertices (`Claim:Graph`). -/
def umapLocalStarEDist (j k : Fin N) : ℝ≥0∞ :=
  if j = k then 0 else umapLocalStarRadius d i ρ j + umapLocalStarRadius d i ρ k

@[simp] theorem umapLocalStarEDist_self (j : Fin N) : umapLocalStarEDist d i ρ j j = 0 := by
  simp [umapLocalStarEDist]
theorem umapLocalStarEDist_comm (j k : Fin N) :
    umapLocalStarEDist d i ρ j k = umapLocalStarEDist d i ρ k j := by
  dsimp only [umapLocalStarEDist]; by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, Ne.symm hjk, ↓reduceIte, add_comm]
theorem umapLocalStarEDist_triangle (j k l : Fin N) :
    umapLocalStarEDist d i ρ j l ≤
      umapLocalStarEDist d i ρ j k + umapLocalStarEDist d i ρ k l := by
  by_cases hjl : j = l; · subst hjl; simp
  by_cases hjk : j = k; · subst hjk; simp
  by_cases hkl : k = l; · subst hkl; simp
  simp only [umapLocalStarEDist, hjl, hjk, hkl, ↓reduceIte]
  exact add_le_add le_self_add le_add_self
theorem umapLocalStarEDist_center_left {j : Fin N} (hji : j ≠ i) :
    umapLocalStarEDist d i ρ i j = ((d i j - ρ : ℝ≥0) : ℝ≥0∞) := by
  simp [umapLocalStarEDist, umapLocalStarRadius, hji.symm, hji]
theorem umapLocalStarEDist_center_right {j : Fin N} (hji : j ≠ i) :
    umapLocalStarEDist d i ρ j i = ((d i j - ρ : ℝ≥0) : ℝ≥0∞) := by
  rw [umapLocalStarEDist_comm, umapLocalStarEDist_center_left d i ρ hji]
theorem umapLocalStarEDist_ne_top (j k : Fin N) : umapLocalStarEDist d i ρ j k ≠ ⊤ := by
  dsimp only [umapLocalStarEDist, umapLocalStarRadius]; split_ifs <;> simp
end LocalDistance

section LocalDistanceSymm
variable {N : ℕ} {d : Fin N → Fin N → ℝ≥0}

theorem umapLocalEDist_comm (hd : ∀ j k, d j k = d k j) (i : Fin N) (ρ : ℝ≥0) (j k : Fin N) :
    umapLocalEDist d i ρ j k = umapLocalEDist d i ρ k j := by
  dsimp only [umapLocalEDist]; by_cases hjk : j = k; · subst hjk; simp
  simp only [hjk, Ne.symm hjk, ↓reduceIte, or_comm, hd j k]

/-- `umapLocalStarEDist` is bounded above by `umapLocalEDist` and agrees with it on every diagonal
and star-incident pair (`Claim:Graph`). -/
theorem umapLocalStarEDist_le_umapLocalEDist (hd : ∀ j k, d j k = d k j) (i : Fin N) (ρ : ℝ≥0)
    (j k : Fin N) : umapLocalStarEDist d i ρ j k ≤ umapLocalEDist d i ρ j k := by
  by_cases hjk : j = k; · subst hjk; simp
  by_cases hji : j = i
  · subst hji; simp [umapLocalStarEDist_center_left, umapLocalEDist_center_left, Ne.symm hjk]
  by_cases hki : k = i
  · subst hki; simp [umapLocalStarEDist_center_right, umapLocalEDist_center_right, hji, hd k j]
  rw [umapLocalEDist_off_star d i ρ hjk hji hki]; exact le_top

/-- Universal property: `umapLocalStarEDist` is the largest extended pseudometric on `Fin N`
bounded above by `umapLocalEDist` (`Claim:Graph`). -/
theorem edist_le_umapLocalStarEDist (hd : ∀ j k, d j k = d k j) (i : Fin N) (ρ : ℝ≥0)
    (pm : PseudoEMetricSpace (Fin N))
    (hle : ∀ j k, @edist (Fin N) pm.toEDist j k ≤ umapLocalEDist d i ρ j k) (j k : Fin N) :
    @edist (Fin N) pm.toEDist j k ≤ umapLocalStarEDist d i ρ j k := by
  by_cases hjk : j = k; · subst hjk; simp [pm.edist_self]
  by_cases hji : j = i
  · subst hji; simpa [umapLocalStarEDist_center_left, umapLocalEDist_center_left, Ne.symm hjk]
      using hle j k
  by_cases hki : k = i
  · subst hki; simpa [umapLocalStarEDist_center_right, umapLocalEDist_center_right, hji, hd k j]
      using hle j k
  have h1 := hle j i; have h2 := hle i k
  rw [umapLocalEDist_center_right d i ρ hji, hd j i] at h1
  rw [umapLocalEDist_center_left d i ρ hki] at h2
  calc @edist (Fin N) pm.toEDist j k
      ≤ @edist (Fin N) pm.toEDist j i + @edist (Fin N) pm.toEDist i k := pm.edist_triangle j i k
    _ ≤ ((d i j - ρ : ℝ≥0) : ℝ≥0∞) + ((d i k - ρ : ℝ≥0) : ℝ≥0∞) := add_le_add h1 h2
    _ = umapLocalStarEDist d i ρ j k := by
        simp [umapLocalStarEDist, umapLocalStarRadius, hjk, hji, hki]

/-- When `N ≤ 2`, `umapLocalStarEDist` coincides identically with `umapLocalEDist`. -/
theorem umapLocalStarEDist_eq_umapLocalEDist_of_le_two (hN : N ≤ 2) (hd : ∀ j k, d j k = d k j)
    (i : Fin N) (ρ : ℝ≥0) (j k : Fin N) :
    umapLocalStarEDist d i ρ j k = umapLocalEDist d i ρ j k := by
  rcases fin_le_two_eq hN j k i with rfl | rfl | rfl
  · simp
  · by_cases h : j = k
    · subst h; simp
    · simp [umapLocalStarEDist_center_left, umapLocalEDist_center_left, Ne.symm h]
  · by_cases h : j = k
    · subst h; simp
    · simp [umapLocalStarEDist_center_right, umapLocalEDist_center_right, h, hd k j]
end LocalDistanceSymm

/-- Carrier `Fin N` equipped with the UMAP local extended pseudometric `umapLocalStarEDist d i ρ`
(`Claim:Graph`). -/
@[ext]
structure UmapLocalSpace {N : ℕ} (d : Fin N → Fin N → ℝ≥0) (i : Fin N) (ρ : ℝ≥0) : Type where
  /-- Underlying point index in `Fin N`. -/
  val : Fin N
  deriving DecidableEq

section LocalSpaceAndGraph
variable {N : ℕ} (d : Fin N → Fin N → ℝ≥0) (i : Fin N) (ρ : ℝ≥0)

/-- Canonical bijection `UmapLocalSpace d i ρ ≃ Fin N`. -/
def umapLocalSpaceEquivFin : UmapLocalSpace d i ρ ≃ Fin N where
  toFun := UmapLocalSpace.val; invFun := UmapLocalSpace.mk; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem umapLocalSpaceEquivFin_apply (x : UmapLocalSpace d i ρ) :
    umapLocalSpaceEquivFin d i ρ x = x.val := rfl
@[simp] theorem umapLocalSpaceEquivFin_symm_apply (j : Fin N) :
    (umapLocalSpaceEquivFin d i ρ).symm j = ⟨j⟩ := rfl
instance instFiniteUmapLocalSpace : Finite (UmapLocalSpace d i ρ) :=
  Finite.of_equiv (Fin N) (umapLocalSpaceEquivFin d i ρ).symm
instance instFintypeUmapLocalSpace : Fintype (UmapLocalSpace d i ρ) :=
  Fintype.ofEquiv (Fin N) (umapLocalSpaceEquivFin d i ρ).symm
instance instInhabitedUmapLocalSpace : Inhabited (UmapLocalSpace d i ρ) := ⟨⟨i⟩⟩
instance instPseudoEMetricSpaceUmapLocalSpace : PseudoEMetricSpace (UmapLocalSpace d i ρ) where
  edist x y := umapLocalStarEDist d i ρ x.val y.val
  edist_self x := umapLocalStarEDist_self d i ρ x.val
  edist_comm x y := umapLocalStarEDist_comm d i ρ x.val y.val
  edist_triangle x y z := umapLocalStarEDist_triangle d i ρ x.val y.val z.val
theorem umapLocalSpace_edist_eq (x y : UmapLocalSpace d i ρ) :
    edist x y = umapLocalStarEDist d i ρ x.val y.val := rfl

/-- The finite extended pseudometric space `(X, d_i^★)` in `FinEPMetCat` (`Claim:Graph`). -/
def umapLocalEPMet : FinEPMetCat.{0} := FinPseudoEMetricCat.of (UmapLocalSpace d i ρ)

@[simp] theorem umapLocalEPMet_carrier :
    (umapLocalEPMet d i ρ).obj.carrier = UmapLocalSpace d i ρ := rfl

/-- Star simple graph on `Fin N` centered at `i`, with edge set `{ s(i, j) | j ≠ i }`
(`Subsection:UMAPAlgo`). -/
def umapLocalStarSimpleGraph : SimpleGraph (Fin N) :=
  SimpleGraph.fromEdgeSet { e | ∃ j : Fin N, j ≠ i ∧ e = s(i, j) }

theorem umapLocalStarSimpleGraph_adj (u v : Fin N) :
    (umapLocalStarSimpleGraph i).Adj u v ↔ u ≠ v ∧ (u = i ∨ v = i) := by
  dsimp only [umapLocalStarSimpleGraph]; rw [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨j, _, he⟩, huv⟩ ↦ ?_, fun ⟨huv, h⟩ ↦ ?_⟩
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨huv, Or.inl rfl⟩
    · exact ⟨huv, Or.inr rfl⟩
  · rcases h with rfl | rfl
    · exact ⟨⟨v, huv.symm, rfl⟩, huv⟩
    · exact ⟨⟨u, huv, Sym2.eq_swap⟩, huv⟩

theorem umapLocalStarSimpleGraph_adj_center (j : Fin N) :
    (umapLocalStarSimpleGraph i).Adj i j ↔ j ≠ i := by
  rw [umapLocalStarSimpleGraph_adj]; exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, Or.inl rfl⟩⟩

/-- Edge weights `exp(-(d i j - ρ)) ∈ (0, 1]` on the local star graph centered at `i`
(`Subsection:UMAPAlgo`, `Claim:Graph`). -/
def umapLocalStarWeights : (umapLocalStarSimpleGraph i).EdgeLabeling (NonBot unitInterval) :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦ expNegNonBot (d i (if u = i then v else u) - ρ : ℝ≥0))
    (fun u v h ↦ by
      rcases ((umapLocalStarSimpleGraph_adj i u v).mp h) with ⟨huv, rfl | rfl⟩
      · simp [huv.symm]
      · simp [huv])

/-- The UMAP local star `(0, 1]`-weighted graph `G_i` centered at `x_i`, with edges `{ s(i, j) |
j ≠ i }` and edge weights `exp(-(d i j - ρ))` (`Subsection:UMAPAlgo`, `Claim:Graph`). -/
def umapLocalStarGraph : WeightedGraph (Fin N) (NonBot unitInterval) where
  graph := umapLocalStarSimpleGraph i
  weights := umapLocalStarWeights d i ρ

theorem umapLocalStarGraph_weight_center {j : Fin N} (hji : j ≠ i) :
    (umapLocalStarGraph d i ρ).weights.get i j
        ((umapLocalStarSimpleGraph_adj_center i j).mpr hji) =
      expNegNonBot (d i j - ρ : ℝ≥0) := by
  dsimp only [umapLocalStarGraph, umapLocalStarWeights]
  rw [SimpleGraph.EdgeLabeling.get_mk]; simp

/-- `Claim:Graph`: for every `j ≠ i`, the star edge `(i, j)` has finite distance
`(d i j - ρ : ℝ≥0∞)` in `umapLocalEPMet d i ρ`, and its edge weight in `umapLocalStarGraph d i ρ`
equals `exp(-edist i j)`. -/
theorem umapLocal_claimGraph_edge {j : Fin N} (hji : j ≠ i) :
    let hAdj : (umapLocalStarGraph d i ρ).graph.Adj i j :=
      (umapLocalStarSimpleGraph_adj_center i j).mpr hji
    edist (⟨i⟩ : UmapLocalSpace d i ρ) ⟨j⟩ = ((d i j - ρ : ℝ≥0) : ℝ≥0∞) ∧
      edist (⟨i⟩ : UmapLocalSpace d i ρ) ⟨j⟩ ≠ ⊤ ∧
      (CFuzCat.strength (X := weightedGraphToCFuz (umapLocalStarGraph d i ρ))
          ⟨s(i, j), hAdj⟩ : ℝ) =
        Real.exp (-(edist (⟨i⟩ : UmapLocalSpace d i ρ) ⟨j⟩).toReal) := by
  intro hAdj
  have hed : edist (⟨i⟩ : UmapLocalSpace d i ρ) ⟨j⟩ = ((d i j - ρ : ℝ≥0) : ℝ≥0∞) :=
    umapLocalStarEDist_center_left d i ρ hji
  refine ⟨hed, by rw [hed]; exact ENNReal.coe_ne_top, ?_⟩
  change (((umapLocalStarGraph d i ρ).weights.get i j hAdj).1 : ℝ) = _
  rw [umapLocalStarGraph_weight_center d i ρ hji, hed, coe_expNegNonBot_nnreal, ENNReal.coe_toReal]

/-- When `ρ ≤ d i j`, the real edge weight of `(i, j)` in `umapLocalStarGraph d i ρ` equals
`Real.exp (-((d i j : ℝ) - (ρ : ℝ)))` (`Claim:Graph`). -/
theorem umapLocal_claimGraph_weight_real {j : Fin N} (hji : j ≠ i) (hρ : ρ ≤ d i j) :
    let hAdj : (umapLocalStarGraph d i ρ).graph.Adj i j :=
      (umapLocalStarSimpleGraph_adj_center i j).mpr hji
    (CFuzCat.strength (X := weightedGraphToCFuz (umapLocalStarGraph d i ρ))
        ⟨s(i, j), hAdj⟩ : ℝ) = Real.exp (-((d i j : ℝ) - (ρ : ℝ))) := by
  intro hAdj
  rw [(umapLocal_claimGraph_edge d i ρ hji).2.2, (umapLocal_claimGraph_edge d i ρ hji).1,
    ENNReal.coe_toReal, NNReal.coe_sub hρ]

/-- `Claim:Graph` (`Rem:OneSkeleton` / `finSingularNerve` bridge): the edge map
`FinMetricSimplex 1 (negLogScale a) → UmapLocalSpace d i ρ` sending `0 ↦ i`, `1 ↦ j` is
non-expansive iff `a` is bounded above by the edge weight of `(i, j)` in `umapLocalStarGraph`. -/
theorem umapLocal_claimGraph_oneSimplex_iff {j : Fin N} (hji : j ≠ i) (a : NonBot unitInterval) :
    LipschitzWith 1
        (fun x : FinMetricSimplex 1 (negLogScale a) ↦
          (if x.val = 0 then (⟨i⟩ : UmapLocalSpace d i ρ) else ⟨j⟩)) ↔
      a ≤ (umapLocalStarGraph d i ρ).weights.get i j
        ((umapLocalStarSimpleGraph_adj_center i j).mpr hji) := by
  let σ : FinMetricSimplex 1 (negLogScale a) → UmapLocalSpace d i ρ :=
    fun x ↦ if x.val = 0 then ⟨i⟩ else ⟨j⟩
  have hlip : LipschitzWith 1 σ ↔
      edist (⟨i⟩ : UmapLocalSpace d i ρ) ⟨j⟩ ≤ (negLogScale a : ℝ≥0∞) := by
    refine ⟨fun h ↦ ?_, fun h ↦ LipschitzWith.of_edist_le fun x y ↦ ?_⟩
    · have h01 := h.edist_le_mul ⟨(0 : Fin 2)⟩ ⟨(1 : Fin 2)⟩
      rw [ENNReal.coe_one, one_mul, finMetricSimplex_edist_eq] at h01; simpa [σ] using h01
    · rw [finMetricSimplex_edist_eq]
      by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
      · simp [σ, hx, hy]
      · simp [σ, hx, hy, Ne.symm hy, h]
      · simpa [σ, hx, hy, edist_comm] using h
      · have hxy : x.val = y.val := Fin.ext (by
          have : x.val.1 ≠ 0 := fun h0 ↦ hx (Fin.ext h0)
          have : y.val.1 ≠ 0 := fun h0 ↦ hy (Fin.ext h0); omega)
        simp [σ, hy, hxy]
  rw [hlip, umapLocalStarGraph_weight_center d i ρ hji, umapLocalSpace_edist_eq,
    umapLocalStarEDist_center_left d i ρ hji, ennreal_coe_negLogScale a]
  change ((d i j - ρ : ℝ≥0) : ℝ≥0∞) ≤ OrderDual.ofDual (negLogDualOrderIso a.1) ↔
    a.1 ≤ expNegUnit ((d i j - ρ : ℝ≥0) : ℝ≥0∞)
  have hsymm : negLogDualOrderIso.symm (OrderDual.toDual ((d i j - ρ : ℝ≥0) : ℝ≥0∞)) =
      expNegUnit ((d i j - ρ : ℝ≥0) : ℝ≥0∞) := rfl
  rw [← hsymm, OrderIso.le_symm_apply]; rfl

/-- `Claim:Graph` via `Prop:CSing` and `Rem:OneSkeleton`: for every `j ≠ i`, the star pair
`(⟨i⟩, ⟨j⟩)` defines a 1-simplex in `Fin(CSing_{-log})(umapLocalEPMet d i ρ)_1` under
`finCSingOneSkeletonEquiv` whose membership strength equals the edge weight of `s(i, j)` in
`weightedGraphToCFuz (umapLocalStarGraph d i ρ)`. -/
theorem umapLocal_claimGraph_finCSing_starEdge {j : Fin N} (hji : j ≠ i) :
    let hAdj : (umapLocalStarGraph d i ρ).graph.Adj i j :=
      (umapLocalStarSimpleGraph_adj_center i j).mpr hji
    let q : FiniteDistPair (umapLocalEPMet d i ρ) :=
      ⟨((⟨i⟩ : UmapLocalSpace d i ρ), ⟨j⟩), (umapLocal_claimGraph_edge d i ρ hji).2.1⟩
    (CFuzCat.strength
        (X := ((finClassicalSingularNerve.{0}.obj (umapLocalEPMet d i ρ)).obj (op ⦋1⦌)).obj)
        ((finCSingOneSkeletonEquiv (umapLocalEPMet d i ρ)).symm q) : ℝ) =
      (CFuzCat.strength (X := weightedGraphToCFuz (umapLocalStarGraph d i ρ))
        ⟨s(i, j), hAdj⟩ : ℝ) := by
  intro hAdj q
  rw [finCSingOneSkeleton_symm_strength (umapLocalEPMet d i ρ) q]
  exact ((umapLocal_claimGraph_edge d i ρ hji).2.2).symm

/-- Contrast between `umapLocalEPMet` (`PseudoEMetricSpace`) and raw `umapLocalEDist`
(`Claim:Graph`, Erratum 10):
1. Off-diagonal pairs `(u, v)` with finite raw distance `umapLocalEDist d i ρ u v ≠ ⊤` coincide
   exactly with the star-graph adjacency `(umapLocalStarSimpleGraph i).Adj u v`.
2. In the pseudometric closure `umapLocalEPMet d i ρ`, when `N ≥ 3` any distinct off-star pair
   `j, l ≠ i` also has finite distance `(d i j - ρ) + (d i l - ρ) < ⊤` by `(M3)` and hence yields an
   off-star 1-simplex in `Fin(CSing_{-log})(umapLocalEPMet d i ρ)_1` of strength
   `exp(-((d i j - ρ) + (d i l - ρ)))`. -/
theorem umapLocal_offStar_in_finCSing_vs_rawStarEdges :
    (∀ u v : Fin N,
        (u ≠ v ∧ umapLocalEDist d i ρ u v ≠ ⊤) ↔ (umapLocalStarSimpleGraph i).Adj u v) ∧
      (∀ {j l : Fin N}, j ≠ l → j ≠ i → l ≠ i →
        ∃ q : FiniteDistPair (umapLocalEPMet d i ρ),
          q.1 = ((⟨j⟩ : UmapLocalSpace d i ρ), ⟨l⟩) ∧
          (CFuzCat.strength
              (X := ((finClassicalSingularNerve.{0}.obj (umapLocalEPMet d i ρ)).obj (op ⦋1⦌)).obj)
              ((finCSingOneSkeletonEquiv (umapLocalEPMet d i ρ)).symm q) : ℝ) =
            Real.exp (-(((d i j - ρ : ℝ≥0) : ℝ) + ((d i l - ρ : ℝ≥0) : ℝ)))) := by
  refine ⟨fun u v ↦ ?_, fun {j l} hjl hji hli ↦ ?_⟩
  · rw [umapLocalStarSimpleGraph_adj]
    refine ⟨fun ⟨huv, hne⟩ ↦ ⟨huv, ?_⟩, fun ⟨huv, hor⟩ ↦ ⟨huv, ?_⟩⟩
    · by_contra hnot
      push Not at hnot
      exact hne (umapLocalEDist_off_star d i ρ huv hnot.1 hnot.2)
    · dsimp only [umapLocalEDist]
      have hor' : i = u ∨ i = v := hor.imp Eq.symm Eq.symm
      simp [huv, hor']
  · have hed : edist (⟨j⟩ : UmapLocalSpace d i ρ) ⟨l⟩ =
        ((d i j - ρ : ℝ≥0) : ℝ≥0∞) + ((d i l - ρ : ℝ≥0) : ℝ≥0∞) := by
      change umapLocalStarEDist d i ρ j l = _
      simp [umapLocalStarEDist, umapLocalStarRadius, hjl, hji, hli]
    have hfin : edist (⟨j⟩ : UmapLocalSpace d i ρ) ⟨l⟩ ≠ ⊤ :=
      umapLocalStarEDist_ne_top d i ρ j l
    refine ⟨⟨(⟨j⟩, ⟨l⟩), hfin⟩, rfl, ?_⟩
    rw [finCSingOneSkeleton_symm_strength]
    change Real.exp (-(edist (⟨j⟩ : UmapLocalSpace d i ρ) ⟨l⟩).toReal) = _
    rw [hed, ← ENNReal.coe_add, ENNReal.coe_toReal, NNReal.coe_add]
end LocalSpaceAndGraph

end UMAPLocalMetricAndGraph

end

end Papers.arxiv_2603_03375
