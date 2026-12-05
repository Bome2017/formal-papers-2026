module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-tier Flexible Graph Connectivity: Core Definitions

Core definitions and foundational API for *Multi-tier Flexible Graph Connectivity*
(`arXiv:2608.28313`, Sections 1 and 2).

## Main definitions

* `Papers.arxiv_2608_28313.TierSystem`: nested family of edge tiers
  `T₁ ⊆ T₂ ⊆ ⋯ ⊆ Tₖ = E` on a finite simple graph `G`.
* `Papers.arxiv_2608_28313.TierReq`: monotone non-negative integral tier requirements
  `q₁ ≤ q₂ ≤ ⋯ ≤ qₖ`.
* `Papers.arxiv_2608_28313.IsSafeCut`, `Papers.arxiv_2608_28313.IsTierFGC`,
  `Papers.arxiv_2608_28313.IsDeficientCut`: cut safety, `(𝒯, 𝒬)`-FGC feasibility, and
  deficiency (`main.tex`, L104, L406).
* `Papers.arxiv_2608_28313.cutConstraintLHS`, `Papers.arxiv_2608_28313.cutConstraintRHS`,
  `Papers.arxiv_2608_28313.IsLPFeasible`: the `k`-tier IP/LP relaxation (`eq:IP1`,
  `eq:genconstraint`, `main.tex`, L175-181).
* `Papers.arxiv_2608_28313.capacityWeight`, `Papers.arxiv_2608_28313.capacityCutWeight`:
  the auxiliary edge-capacity function `u_x` (`main.tex`, L222-229).
-/

public section

namespace Papers.arxiv_2608_28313

open Finset
open Cslib.WeightedCut

section BasicDefs

/-- A nested family of `k` edge tiers `T₁ ⊆ T₂ ⊆ ⋯ ⊆ Tₖ = E` on a finite simple graph `G`
(`main.tex`, L100-102). -/
@[ext]
structure TierSystem {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) where
  /-- The `i`-th edge tier `Tᵢ ⊆ E` (0-indexed). -/
  tiers : Fin k → Finset (Sym2 V)
  /-- Every tier is a subset of the graph's edges. -/
  subset_edges : ∀ i, tiers i ⊆ G.edgeFinset
  /-- Tiers are nested: `Tᵢ ⊆ Tⱼ` for `i ≤ j`. -/
  mono : Monotone tiers
  /-- When `k > 0`, the top tier equals the full edge set `E`. -/
  top_eq : ∀ hk : 0 < k, tiers ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = G.edgeFinset

/-- A monotone vector of `k` non-negative integral tier requirements `q₁ ≤ q₂ ≤ ⋯ ≤ qₖ`
(`main.tex`, L102). -/
@[ext]
structure TierReq (k : ℕ) where
  /-- The `i`-th tier requirement `qᵢ ∈ ℕ` (0-indexed). -/
  req : Fin k → ℕ
  /-- Requirements are non-decreasing: `qᵢ ≤ qⱼ` for `i ≤ j`. -/
  mono : Monotone req

/-- The incremental tier slice `Sᵢ = Tᵢ \ Tᵢ₋₁` with `T₀ = ∅` (`main.tex`, L172). -/
def TierSystem.slice {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (i : Fin k) : Finset (Sym2 V) :=
  if i.val = 0 then T.tiers i
  else T.tiers i \ T.tiers ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- For an edge `e`, the index of the lowest tier containing `e` (or the top tier if none). -/
def TierSystem.tierIndex {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (hk : 0 < k) (e : Sym2 V) : Fin k :=
  let s := Finset.univ.filter (fun i : Fin k ↦ e ∈ T.tiers i)
  if h : s.Nonempty then s.min' h else ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩

/-- The subset of edges in `F` crossing the cut `R`, i.e. `δ_F(R)` (`main.tex`, L104). -/
def cutEdges {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) (R : Finset V) :
    Finset (Sym2 V) :=
  F.filter (fun e ↦ SimpleGraph.crossesCut R e = true)

/-- The subset of edges in `F ∩ Tᵢ` crossing the cut `R`, i.e. `δ_{Tᵢ}(R) ∩ F`
(`main.tex`, L172). -/
def tierCutEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (F : Finset (Sym2 V)) (R : Finset V) (i : Fin k) :
    Finset (Sym2 V) :=
  cutEdges (F ∩ T.tiers i) R

/-- The subset of edges in `F ∩ Sᵢ` crossing the cut `R`, i.e. `δ_{Sᵢ}(R) ∩ F`
(`main.tex`, L172). -/
def sliceCutEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (F : Finset (Sym2 V)) (R : Finset V) (i : Fin k) :
    Finset (Sym2 V) :=
  cutEdges (F ∩ T.slice i) R

/-- A cut `R` is `(𝒯, 𝒬)`-safe in `(V, F)` if there exists a tier `i` such that
`|δ_F(R) ∩ Tᵢ| ≥ qᵢ` (`main.tex`, L104). -/
def IsSafeCut {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (Q : TierReq k) (F : Finset (Sym2 V)) (R : Finset V) : Prop :=
  ∃ i : Fin k, Q.req i ≤ (tierCutEdges T F R i).card

/-- A cut `R` is deficient in `(V, F)` if it is nontrivial and `(𝒯, 𝒬)`-unsafe
(`main.tex`, L406-408). -/
def IsDeficientCut {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (F : Finset (Sym2 V)) (R : Finset V) : Prop :=
  IsNonTrivialCut R ∧ ¬ IsSafeCut T Q F R

/-- A subgraph `(V, F)` with `F ⊆ E` is `(𝒯, 𝒬)`-FGC if every nontrivial cut `∅ ≠ R ⊂neq V`
is `(𝒯, 𝒬)`-safe in `(V, F)` (`main.tex`, L104-106). -/
def IsTierFGC {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ R : Finset V, IsNonTrivialCut R → IsSafeCut T Q F R

/-- Total cost `c(F) = ∑_{e ∈ F} c(e)` of an edge subset `F` (`main.tex`, L106). -/
def edgeSetCost {V : Type*} (c : Sym2 V → ℝ) (F : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ F, c e

/-- Fractional edge-set weight `x(A) = ∑_{e ∈ A} x(e)` for a vector `x : Sym2 V → ℝ`. -/
def edgeWeight {V : Type*} (x : Sym2 V → ℝ) (A : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ A, x e

/-- Indicator vector `1_F : Sym2 V → ℝ` of an edge subset `F`. -/
def edgeIndicator {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) (e : Sym2 V) : ℝ :=
  if e ∈ F then 1 else 0

/-- The positive part `a⁺ = max(a, 0)` (`main.tex`, L172). -/
def posPart (a : ℝ) : ℝ := max a 0

/-- Left-hand side of constraint `(1)` (`eq:genconstraint`, `main.tex`, L177) for `(J, R)`:
`∑_{i} (∏_{j ≠ i} (q_j - |J ∩ T_j|)⁺) · x(δ_{T_i}(R) \ J)`. -/
def cutConstraintLHS {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ)
    (R : Finset V) (J : Finset (Sym2 V)) : ℝ :=
  ∑ i : Fin k,
    (∏ j ∈ Finset.univ.erase i, posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
      edgeWeight x (tierCutEdges T G.edgeFinset R i \ J)

/-- Right-hand side of constraint `(1)` (`eq:genconstraint`, `main.tex`, L177) for `J`:
`∏_{i} (q_i - |J ∩ T_i|)⁺`. -/
def cutConstraintRHS {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (Q : TierReq k) (J : Finset (Sym2 V)) : ℝ :=
  ∏ i : Fin k, posPart ((Q.req i : ℝ) - ((J ∩ T.tiers i).card : ℝ))

/-- Satisfaction of constraint `(1)` (`eq:genconstraint`, `main.tex`, L177) for `(J, R)`. -/
def SatisfiesCutConstraint {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ)
    (R : Finset V) (J : Finset (Sym2 V)) : Prop :=
  cutConstraintRHS T Q J ≤ cutConstraintLHS T Q x R J

/-- Feasibility for the LP relaxation of `k`-tier-IP (`eq:IP1`, `main.tex`, L175-181). -/
def IsLPFeasible {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
    ∀ R : Finset V, IsNonTrivialCut R →
      ∀ J : Finset (Sym2 V), J ⊆ cutEdges G.edgeFinset R →
        SatisfiesCutConstraint T Q x R J

/-- Relaxed box LP feasibility with upper bound `1 + δ`, used by the ellipsoid solver. -/
def IsRelaxedLPFeasible {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (δ : ℝ)
    (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1 + δ) ∧
    ∀ R : Finset V, IsNonTrivialCut R →
      ∀ J : Finset (Sym2 V), J ⊆ cutEdges G.edgeFinset R →
        SatisfiesCutConstraint T Q x R J

/-- Product of all tier requirements except tier `i`:
`Qᵢ = ∏_{j ∈ [k] \ {i}} qⱼ` (`main.tex`, L224). -/
def tierReqProdExcept {k : ℕ} (Q : TierReq k) (i : Fin k) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (Q.req j : ℝ)

/-- Product of all tier requirements `∏_{i ∈ [k]} qᵢ`. -/
def tierReqProd {k : ℕ} (Q : TierReq k) : ℝ :=
  ∏ i : Fin k, (Q.req i : ℝ)

/-- The auxiliary edge-capacity function `u_x(e)` (`main.tex`, L222-229):
for `e ∈ Sᵢ`, `u_x(e) = (∑_{j ≥ i} Qⱼ) · x_e`, and `0` for `e ∉ E`. -/
def capacityWeight {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ e ∈ T.tiers j), tierReqProdExcept Q j) * x e

/-- Cut capacity `u_x(δ(R))` in `(G, u_x)` (`main.tex`, L236). -/
def capacityCutWeight {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ) (R : Finset V) : ℝ :=
  edgeWeight (capacityWeight T Q x) (cutEdges G.edgeFinset R)

/-- An optimal edge subset `F*` for `k`-tier FGC minimizes `edgeSetCost c` over all feasible
subgraphs (`main.tex`, L106). -/
def IsOptimalFGC {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (c : Sym2 V → ℝ) (F : Finset (Sym2 V)) : Prop :=
  IsTierFGC T Q F ∧ ∀ F' : Finset (Sym2 V), IsTierFGC T Q F' →
    edgeSetCost c F ≤ edgeSetCost c F'

end BasicDefs

section BasicAPI

/-- The positive part `posPart a` is always non-negative. -/
lemma posPart_nonneg (a : ℝ) : 0 ≤ posPart a := le_max_right a 0

/-- For `a ≥ 0`, `posPart a = a`. -/
lemma posPart_eq_self {a : ℝ} (ha : 0 ≤ a) : posPart a = a := max_eq_left ha

/-- For `a ≤ 0`, `posPart a = 0`. -/
lemma posPart_eq_zero {a : ℝ} (ha : a ≤ 0) : posPart a = 0 := max_eq_right ha

/-- `posPart a > 0` if and only if `a > 0`. -/
lemma posPart_pos_iff {a : ℝ} : 0 < posPart a ↔ 0 < a := by
  simp [posPart]

/-- `posPart` is monotone. -/
lemma posPart_mono : Monotone posPart := fun _ _ h ↦ max_le_max_right 0 h

/-- Membership characterization for `cutEdges`. -/
@[simp]
lemma mem_cutEdges {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)} {R : Finset V}
    {e : Sym2 V} :
    e ∈ cutEdges F R ↔ e ∈ F ∧ SimpleGraph.crossesCut R e = true := by
  simp [cutEdges]

/-- `cutEdges F R` is a subset of `F`. -/
lemma cutEdges_subset {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) (R : Finset V) :
    cutEdges F R ⊆ F :=
  Finset.filter_subset _ _

/-- `cutEdges` is monotone in the edge set. -/
lemma cutEdges_mono {V : Type*} [DecidableEq V] {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂)
    (R : Finset V) : cutEdges F₁ R ⊆ cutEdges F₂ R :=
  Finset.filter_subset_filter _ h

/-- `cutEdges` distributes over intersection on the right. -/
lemma cutEdges_inter {V : Type*} [DecidableEq V] (F₁ F₂ : Finset (Sym2 V)) (R : Finset V) :
    cutEdges (F₁ ∩ F₂) R = cutEdges F₁ R ∩ F₂ := by
  ext e
  simp only [mem_cutEdges, Finset.mem_inter]
  tauto

/-- For the full edge set `G.edgeFinset`, `cutEdges` coincides with `SimpleGraph.outgoingEdges`. -/
lemma cutEdges_eq_outgoingEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (R : Finset V) :
    cutEdges G.edgeFinset R = G.outgoingEdges R := by
  ext e
  simp only [mem_cutEdges, SimpleGraph.mem_outgoingEdges, SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.isOutgoingEdge_mk, SimpleGraph.mem_edgeSet, SimpleGraph.crossesCut,
      Sym2.lift_mk, bne_iff_ne, ne_eq, decide_eq_decide]
    constructor
    · rintro ⟨hadj, hne⟩
      refine ⟨hadj, ?_⟩
      by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp_all
    · rintro ⟨hadj, h⟩
      refine ⟨hadj, ?_⟩
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]

/-- Complementing a cut `R` leaves `cutEdges F R` unchanged. -/
lemma cutEdges_compl {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V))
    (R : Finset V) :
    cutEdges F (Finset.univ \ R) = cutEdges F R := by
  ext e
  simp only [mem_cutEdges]
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.crossesCut, Sym2.lift_mk, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp [hu, hv]

/-- `cutEdges` distributes over finite unions. -/
lemma cutEdges_biUnion {V ι : Type*} [DecidableEq V] (s : Finset ι)
    (f : ι → Finset (Sym2 V)) (R : Finset V) :
    cutEdges (s.biUnion f) R = s.biUnion (fun i ↦ cutEdges (f i) R) := by
  ext e
  simp only [mem_cutEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a, ha, hea⟩, hc⟩
    exact ⟨a, ha, hea, hc⟩
  · rintro ⟨a, ha, hea, hc⟩
    exact ⟨⟨a, ha, hea⟩, hc⟩

/-- Characterization of `SimpleGraph.crossesCut R s(u, v) = true`. -/
lemma crossesCut_mk_iff {V : Type*} [DecidableEq V] (R : Finset V) (u v : V) :
    SimpleGraph.crossesCut R s(u, v) = true ↔ (u ∈ R ∧ v ∉ R) ∨ (u ∉ R ∧ v ∈ R) := by
  simp only [SimpleGraph.crossesCut, Sym2.lift_mk, bne_iff_ne, ne_eq, decide_eq_decide]
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp [hu, hv]

/-- Each tier slice `Sᵢ` is contained in `Tᵢ`. -/
lemma TierSystem.slice_subset_tiers {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (i : Fin k) : T.slice i ⊆ T.tiers i := by
  unfold TierSystem.slice
  split_ifs
  · exact Subset.rfl
  · exact Finset.sdiff_subset

/-- Each tier slice `Sᵢ` is contained in `G.edgeFinset`. -/
lemma TierSystem.slice_subset_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (i : Fin k) : T.slice i ⊆ G.edgeFinset :=
  (T.slice_subset_tiers i).trans (T.subset_edges i)

/-- An edge lies in `Sᵢ` iff it belongs to `Tᵢ` and to no strictly lower tier `Tⱼ` (`j < i`). -/
lemma TierSystem.mem_slice_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (i : Fin k) (e : Sym2 V) :
    e ∈ T.slice i ↔ e ∈ T.tiers i ∧ ∀ j : Fin k, j < i → e ∉ T.tiers j := by
  unfold TierSystem.slice
  split_ifs with h0
  · constructor
    · intro he
      refine ⟨he, fun j hj ↦ ?_⟩
      omega
    · exact And.left
  · rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨hei, hnot⟩
      refine ⟨hei, fun j hj hje ↦ hnot ?_⟩
      have hle : j ≤ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
        change j.val ≤ i.val - 1
        omega
      exact T.mono hle hje
    · rintro ⟨hei, hall⟩
      refine ⟨hei, hall ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ?_⟩
      change i.val - 1 < i.val
      omega

/-- The tier slices `S₁, …, Sₖ` are pairwise disjoint (`main.tex`, L172). -/
lemma TierSystem.slice_pairwiseDisjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin k)) T.slice := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro e hei hej
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ((T.mem_slice_iff j e).mp hej).2 i hlt ((T.mem_slice_iff i e).mp hei).1
  · exact ((T.mem_slice_iff i e).mp hei).2 j hgt ((T.mem_slice_iff j e).mp hej).1

/-- Every tier `Tᵢ` is the disjoint union of the slices `Sₘ` for `m ≤ i`. -/
lemma TierSystem.biUnion_slice_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (i : Fin k) :
    (Finset.univ.filter (fun m : Fin k ↦ m ≤ i)).biUnion T.slice = T.tiers i := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, hm, hem⟩
    exact T.mono hm (T.slice_subset_tiers m hem)
  · intro hei
    let s := Finset.univ.filter (fun m : Fin k ↦ e ∈ T.tiers m)
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩⟩
    let m₀ := s.min' hs
    have hm₀_mem : m₀ ∈ s := Finset.min'_mem s hs
    have hm₀_le : m₀ ≤ i := Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩)
    refine ⟨m₀, hm₀_le, (T.mem_slice_iff m₀ e).mpr ⟨(Finset.mem_filter.mp hm₀_mem).2, ?_⟩⟩
    intro j hj hje
    have hle := Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hje⟩)
    exact not_le_of_gt hj hle

/-- The slices `S₁, …, Sₖ` partition the full edge set `E` when `k > 0` (`main.tex`, L172). -/
lemma TierSystem.biUnion_slice_univ {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (hk : 0 < k) :
    Finset.univ.biUnion T.slice = G.edgeFinset := by
  have htop := T.biUnion_slice_le ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  rw [T.top_eq hk] at htop
  have hfilt : Finset.univ.filter (fun m : Fin k ↦ m ≤ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) =
      Finset.univ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    change m.val ≤ k - 1
    omega
  rwa [hfilt] at htop

/-- Every edge `e ∈ E` belongs to the slice indexed by `T.tierIndex hk e`. -/
lemma TierSystem.mem_slice_tierIndex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (hk : 0 < k)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    e ∈ T.slice (T.tierIndex hk e) := by
  have htop : e ∈ T.tiers ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
    rwa [T.top_eq hk]
  let s := Finset.univ.filter (fun i : Fin k ↦ e ∈ T.tiers i)
  have hs : s.Nonempty := ⟨⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop⟩⟩
  have hidx : T.tierIndex hk e = s.min' hs := by
    unfold TierSystem.tierIndex
    simp [s, hs]
  rw [hidx, T.mem_slice_iff]
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem s hs)).2, fun j hj hje ↦ ?_⟩
  exact not_le_of_gt hj (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hje⟩))

/-- For `e ∈ E`, `e ∈ Sᵢ` if and only if `T.tierIndex hk e = i`. -/
lemma TierSystem.mem_slice_iff_tierIndex_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (hk : 0 < k)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) (i : Fin k) :
    e ∈ T.slice i ↔ T.tierIndex hk e = i := by
  constructor
  · intro hei
    by_contra hne
    have hdisj := T.slice_pairwiseDisjoint (Set.mem_univ _) (Set.mem_univ _) hne
    exact Finset.disjoint_left.mp hdisj (T.mem_slice_tierIndex hk he) hei
  · rintro rfl
    exact T.mem_slice_tierIndex hk he

/-- For `e ∈ E`, `e ∈ Tⱼ` if and only if `T.tierIndex hk e ≤ j`. -/
lemma TierSystem.mem_tiers_iff_tierIndex_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (hk : 0 < k)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) (j : Fin k) :
    e ∈ T.tiers j ↔ T.tierIndex hk e ≤ j := by
  have hmem := T.mem_slice_tierIndex hk he
  constructor
  · intro hej
    by_contra hnot
    exact ((T.mem_slice_iff _ _).mp hmem).2 j (lt_of_not_ge hnot) hej
  · intro hle
    exact T.mono hle (T.slice_subset_tiers _ hmem)

/-- Cardinality of `A ∩ Tᵢ` equals the sum of `|A ∩ Sₘ|` over `m ≤ i` (`main.tex`, L272). -/
lemma TierSystem.card_inter_tiers_eq_sum_slice {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (A : Finset (Sym2 V)) (i : Fin k) :
    (A ∩ T.tiers i).card =
      ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m ≤ i), (A ∩ T.slice m).card := by
  have hEq : A ∩ T.tiers i =
      (Finset.univ.filter (fun m : Fin k ↦ m ≤ i)).biUnion (fun m ↦ A ∩ T.slice m) := by
    rw [← T.biUnion_slice_le i, Finset.inter_biUnion]
  rw [hEq, Finset.card_biUnion]
  intro a _ b _ hab
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    (T.slice_pairwiseDisjoint (Set.mem_univ a) (Set.mem_univ b) hab)

/-- Summation-order swap between cumulative tiers `Tᵢ` and disjoint slices `Sₘ`
(`main.tex`, L241-247, L293-296). -/
lemma TierSystem.sum_tiers_eq_sum_slice {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (A : Finset (Sym2 V))
    (x : Sym2 V → ℝ) (α : Fin k → ℝ) :
    ∑ i : Fin k, α i * edgeWeight x (A ∩ T.tiers i) =
      ∑ m : Fin k,
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ m ≤ i), α i) *
          edgeWeight x (A ∩ T.slice m) := by
  have hterm : ∀ i : Fin k,
      edgeWeight x (A ∩ T.tiers i) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m ≤ i),
          edgeWeight x (A ∩ T.slice m) := by
    intro i
    unfold edgeWeight
    have hEq : A ∩ T.tiers i =
        (Finset.univ.filter (fun m : Fin k ↦ m ≤ i)).biUnion (fun m ↦ A ∩ T.slice m) := by
      rw [← T.biUnion_slice_le i, Finset.inter_biUnion]
    rw [hEq, Finset.sum_biUnion]
    intro a _ b _ hab
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (T.slice_pairwiseDisjoint (Set.mem_univ a) (Set.mem_univ b) hab)
  calc
    ∑ i : Fin k, α i * edgeWeight x (A ∩ T.tiers i)
        = ∑ i : Fin k, α i *
            ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m ≤ i),
              edgeWeight x (A ∩ T.slice m) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hterm i]
    _ = ∑ i : Fin k, ∑ m : Fin k,
            if m ≤ i then α i * edgeWeight x (A ∩ T.slice m) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ m : Fin k, ∑ i : Fin k,
            if m ≤ i then α i * edgeWeight x (A ∩ T.slice m) else 0 :=
          Finset.sum_comm
    _ = ∑ m : Fin k,
            (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ m ≤ i), α i) *
              edgeWeight x (A ∩ T.slice m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_filter]

/-- `tierCutEdges T F R i = cutEdges F R ∩ T.tiers i`. -/
lemma tierCutEdges_eq_cutEdges_inter {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (F : Finset (Sym2 V))
    (R : Finset V) (i : Fin k) :
    tierCutEdges T F R i = cutEdges F R ∩ T.tiers i :=
  cutEdges_inter F (T.tiers i) R

/-- `sliceCutEdges T F R i = cutEdges F R ∩ T.slice i`. -/
lemma sliceCutEdges_eq_cutEdges_inter {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (F : Finset (Sym2 V))
    (R : Finset V) (i : Fin k) :
    sliceCutEdges T F R i = cutEdges F R ∩ T.slice i :=
  cutEdges_inter F (T.slice i) R

/-- `tierCutEdges` is monotone in the edge set `F`. -/
lemma tierCutEdges_mono_set {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂)
    (R : Finset V) (i : Fin k) :
    tierCutEdges T F₁ R i ⊆ tierCutEdges T F₂ R i :=
  cutEdges_mono (Finset.inter_subset_inter_right h) R

/-- `tierCutEdges` is monotone in the tier index `i`. -/
lemma tierCutEdges_mono_tier {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (F : Finset (Sym2 V)) (R : Finset V)
    {i j : Fin k} (hij : i ≤ j) :
    tierCutEdges T F R i ⊆ tierCutEdges T F R j :=
  cutEdges_mono (Finset.inter_subset_inter_left (T.mono hij)) R

/-- At the top tier `k - 1`, `tierCutEdges` equals `cutEdges F R` for `F ⊆ E`. -/
lemma tierCutEdges_top {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (hk : 0 < k) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset)
    (R : Finset V) :
    tierCutEdges T F R ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = cutEdges F R := by
  unfold tierCutEdges
  rw [T.top_eq hk, Finset.inter_eq_left.mpr hF]

/-- Cut safety is monotone under adding edges. -/
lemma IsSafeCut.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂)
    {R : Finset V} (hsafe : IsSafeCut T Q F₁ R) : IsSafeCut T Q F₂ R := by
  rcases hsafe with ⟨i, hi⟩
  exact ⟨i, hi.trans (Finset.card_le_card (tierCutEdges_mono_set T h R i))⟩

/-- `(𝒯, 𝒬)`-FGC feasibility is monotone under adding edges inside `E`. -/
lemma IsTierFGC.mono {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k}
    {F₁ F₂ : Finset (Sym2 V)} (h12 : F₁ ⊆ F₂) (h2E : F₂ ⊆ G.edgeFinset)
    (hfgc : IsTierFGC T Q F₁) : IsTierFGC T Q F₂ :=
  ⟨h2E, fun R hR ↦ (hfgc.2 R hR).mono h12⟩

/-- When `q₁ = 0`, every edge subset `F ⊆ E` is `(𝒯, 𝒬)`-FGC (`main.tex`, L155). -/
lemma isTierFGC_of_req_zero {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (hk : 0 < k)
    (h0 : Q.req ⟨0, hk⟩ = 0) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    IsTierFGC T Q F :=
  ⟨hF, fun _ _ ↦ ⟨⟨0, hk⟩, by simp [h0]⟩⟩

/-- Every feasible `k`-tier FGC instance admits an optimal solution `F* ⊆ E`. -/
lemma exists_isOptimalFGC {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (c : Sym2 V → ℝ)
    (hfeas : IsTierFGC T Q G.edgeFinset) :
    ∃ F : Finset (Sym2 V), IsOptimalFGC T Q c F := by
  classical
  let feas : Finset (Finset (Sym2 V)) :=
    G.edgeFinset.powerset.filter (fun F ↦ IsTierFGC T Q F)
  have hne : feas.Nonempty :=
    ⟨G.edgeFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hfeas⟩⟩
  obtain ⟨F, hFmem, hFmin⟩ := Finset.exists_min_image feas (edgeSetCost c) hne
  refine ⟨F, (Finset.mem_filter.mp hFmem).2, fun F' hF' ↦ ?_⟩
  exact hFmin F' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF'.1, hF'⟩)

/-- Weight of an indicator vector `1_F` on a set `A` equals `|A ∩ F|`. -/
lemma edgeWeight_indicator {V : Type*} [DecidableEq V] (F A : Finset (Sym2 V)) :
    edgeWeight (edgeIndicator F) A = ((A ∩ F).card : ℝ) := by
  unfold edgeWeight edgeIndicator
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- `edgeWeight x A` is non-negative when `x ≥ 0` on `A`. -/
lemma edgeWeight_nonneg {V : Type*} {x : Sym2 V → ℝ} {A : Finset (Sym2 V)}
    (hx : ∀ e ∈ A, 0 ≤ x e) : 0 ≤ edgeWeight x A :=
  Finset.sum_nonneg hx

/-- `edgeWeight x A ≤ |A| · M` when `x ≤ M` on `A`. -/
lemma edgeWeight_le_card_mul {V : Type*} {x : Sym2 V → ℝ} {A : Finset (Sym2 V)} {M : ℝ}
    (hx : ∀ e ∈ A, x e ≤ M) : edgeWeight x A ≤ (A.card : ℝ) * M := by
  calc
    edgeWeight x A = ∑ e ∈ A, x e := rfl
    _ ≤ ∑ _e ∈ A, M := Finset.sum_le_sum hx
    _ = (A.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `edgeWeight x (A \ B) = edgeWeight x A - edgeWeight x (A ∩ B)`. -/
lemma edgeWeight_sdiff {V : Type*} [DecidableEq V] {x : Sym2 V → ℝ} {A B : Finset (Sym2 V)} :
    edgeWeight x (A \ B) = edgeWeight x A - edgeWeight x (A ∩ B) := by
  unfold edgeWeight
  have h := Finset.sum_sdiff_eq_sub (s₁ := A ∩ B) (s₂ := A) Finset.inter_subset_left (f := x)
  rwa [Finset.sdiff_inter_self_left] at h

/-- `edgeWeight` is monotone in the set for non-negative `x`. -/
lemma edgeWeight_mono {V : Type*} {x : Sym2 V → ℝ} {A B : Finset (Sym2 V)}
    (hAB : A ⊆ B) (hx : ∀ e ∈ B, 0 ≤ x e) :
    edgeWeight x A ≤ edgeWeight x B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB (fun e he _ ↦ hx e he)

/-- `edgeWeight` is additive on disjoint edge sets. -/
lemma edgeWeight_union_disjoint {V : Type*} [DecidableEq V] {x : Sym2 V → ℝ}
    {A B : Finset (Sym2 V)} (hdisj : Disjoint A B) :
    edgeWeight x (A ∪ B) = edgeWeight x A + edgeWeight x B :=
  Finset.sum_union hdisj

/-- `edgeSetCost c F` is non-negative for non-negative edge costs `c`. -/
lemma edgeSetCost_nonneg {V : Type*} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    (F : Finset (Sym2 V)) : 0 ≤ edgeSetCost c F :=
  Finset.sum_nonneg (fun e _ ↦ hc e)

/-- `tierReqProd Q` is non-negative. -/
lemma tierReqProd_nonneg {k : ℕ} (Q : TierReq k) : 0 ≤ tierReqProd Q :=
  Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `tierReqProdExcept Q i` is non-negative. -/
lemma tierReqProdExcept_nonneg {k : ℕ} (Q : TierReq k) (i : Fin k) :
    0 ≤ tierReqProdExcept Q i :=
  Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `∏_j q_j = q_i · Q_i`. -/
lemma tierReqProd_eq_mul_except {k : ℕ} (Q : TierReq k) (i : Fin k) :
    tierReqProd Q = (Q.req i : ℝ) * tierReqProdExcept Q i := by
  unfold tierReqProd tierReqProdExcept
  exact (Finset.mul_prod_erase Finset.univ (fun j : Fin k ↦ (Q.req j : ℝ))
    (Finset.mem_univ i)).symm

/-- When `q₁ > 0`, the requirement product `∏_i q_i` is strictly positive. -/
lemma tierReqProd_pos_of_req_zero_pos {k : ℕ} (Q : TierReq k) (hk : 0 < k)
    (hpos : 0 < Q.req ⟨0, hk⟩) : 0 < tierReqProd Q := by
  unfold tierReqProd
  refine Finset.prod_pos fun i _ ↦ ?_
  have hle : Q.req ⟨0, hk⟩ ≤ Q.req i := Q.mono (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
  exact_mod_cast lt_of_lt_of_le hpos hle

/-- On slice `Sᵢ`, `capacityWeight T Q x e = (∑_{j ≥ i} Q_j) · x_e` (`main.tex`, L227). -/
lemma capacityWeight_eq_sum_slice {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ)
    (hk : 0 < k) {i : Fin k} {e : Sym2 V} (he : e ∈ T.slice i) :
    capacityWeight T Q x e =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), tierReqProdExcept Q j) * x e := by
  unfold capacityWeight
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heE : e ∈ G.edgeFinset := T.slice_subset_edges i he
  rw [T.mem_tiers_iff_tierIndex_le hk heE j,
    (T.mem_slice_iff_tierIndex_eq hk heE i).mp he]

/-- `capacityWeight T Q x e` is non-negative when `0 ≤ x e`. -/
lemma capacityWeight_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) {x : Sym2 V → ℝ}
    {e : Sym2 V} (hxe : 0 ≤ x e) : 0 ≤ capacityWeight T Q x e :=
  mul_nonneg (Finset.sum_nonneg fun j _ ↦ tierReqProdExcept_nonneg Q j) hxe

/-- `capacityCutWeight T Q x R` is non-negative when `0 ≤ x` on `E`. -/
lemma capacityCutWeight_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) {x : Sym2 V → ℝ}
    (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e) (R : Finset V) :
    0 ≤ capacityCutWeight T Q x R :=
  edgeWeight_nonneg fun e he ↦ capacityWeight_nonneg T Q (hx e (cutEdges_subset _ _ he))

/-- `cutConstraintLHS` is non-negative whenever `x ≥ 0` on `E`. -/
lemma cutConstraintLHS_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) {x : Sym2 V → ℝ}
    (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e) (R : Finset V) (J : Finset (Sym2 V)) :
    0 ≤ cutConstraintLHS T Q x R J := by
  unfold cutConstraintLHS
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun j _ ↦ posPart_nonneg _
  · exact edgeWeight_nonneg fun e he ↦
      hx e (Finset.mem_of_mem_inter_left (cutEdges_subset _ _ (Finset.sdiff_subset he)))

/-- `cutConstraintRHS` is always non-negative. -/
lemma cutConstraintRHS_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (J : Finset (Sym2 V)) : 0 ≤ cutConstraintRHS T Q J :=
  Finset.prod_nonneg fun _ _ ↦ posPart_nonneg _

/-- At `J = ∅`, `cutConstraintLHS` simplifies to `∑_i Q_i · x(δ_{T_i}(R))`. -/
lemma cutConstraintLHS_empty {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (x : Sym2 V → ℝ) (R : Finset V) :
    cutConstraintLHS T Q x R ∅ =
      ∑ i : Fin k, tierReqProdExcept Q i * edgeWeight x (tierCutEdges T G.edgeFinset R i) := by
  unfold cutConstraintLHS tierReqProdExcept
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, sub_zero, Finset.sdiff_empty]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ posPart_eq_self (Nat.cast_nonneg _)

/-- At `J = ∅`, `cutConstraintRHS` simplifies to `∏_i q_i`. -/
lemma cutConstraintRHS_empty {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) :
    cutConstraintRHS T Q ∅ = tierReqProd Q := by
  unfold cutConstraintRHS tierReqProd
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [posPart_eq_self (Nat.cast_nonneg _)]

/-- Every LP-feasible vector is relaxed-LP-feasible for any `δ ≥ 0`. -/
lemma isRelaxedLPFeasible_of_isLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k}
    {x : Sym2 V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hx : IsLPFeasible T Q x) :
    IsRelaxedLPFeasible T Q δ x :=
  ⟨fun e he ↦ ⟨(hx.1 e he).1, (hx.1 e he).2.trans (by linarith)⟩, hx.2⟩

/-- Constraint `(1)` is upward-closed: increasing `x` preserves `SatisfiesCutConstraint`. -/
lemma satisfiesCutConstraint_of_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k}
    {x y : Sym2 V → ℝ} (hxy : ∀ e ∈ G.edgeFinset, x e ≤ y e) {R : Finset V}
    {J : Finset (Sym2 V)} (hx : SatisfiesCutConstraint T Q x R J) :
    SatisfiesCutConstraint T Q y R J := by
  refine hx.trans ?_
  unfold cutConstraintLHS
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ posPart_nonneg _)
  refine Finset.sum_le_sum fun e he ↦ ?_
  have he' := Finset.mem_of_mem_inter_left (cutEdges_subset _ _ (Finset.sdiff_subset he))
  exact hxy e he'

/-- Characterization of `IsSafeCut`. -/
lemma isSafeCut_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    {T : TierSystem G k} {Q : TierReq k} {F : Finset (Sym2 V)} {R : Finset V} :
    IsSafeCut T Q F R ↔ ∃ i : Fin k, Q.req i ≤ (tierCutEdges T F R i).card :=
  Iff.rfl

/-- Characterization of `IsDeficientCut`. -/
lemma isDeficientCut_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k}
    {F : Finset (Sym2 V)} {R : Finset V} :
    IsDeficientCut T Q F R ↔ IsNonTrivialCut R ∧ ¬ IsSafeCut T Q F R :=
  Iff.rfl

/-- Characterization of `IsTierFGC`. -/
lemma isTierFGC_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {F : Finset (Sym2 V)} :
    IsTierFGC T Q F ↔ F ⊆ G.edgeFinset ∧ ∀ R : Finset V, IsNonTrivialCut R → IsSafeCut T Q F R :=
  Iff.rfl

/-- Expansion of `edgeSetCost c F` as a finite sum. -/
lemma edgeSetCost_eq_sum {V : Type*} (c : Sym2 V → ℝ) (F : Finset (Sym2 V)) :
    edgeSetCost c F = ∑ e ∈ F, c e := by
  rfl

/-- Expansion of `edgeWeight x A` as a finite sum. -/
lemma edgeWeight_eq_sum {V : Type*} (x : Sym2 V → ℝ) (A : Finset (Sym2 V)) :
    edgeWeight x A = ∑ e ∈ A, x e := by
  rfl

/-- Pointwise evaluation of `edgeIndicator`. -/
lemma edgeIndicator_apply {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) (e : Sym2 V) :
    edgeIndicator F e = if e ∈ F then 1 else 0 := by
  rfl

/-- Expansion of `cutConstraintLHS` as a finite sum over tiers. -/
lemma cutConstraintLHS_eq_sum {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ)
    (R : Finset V) (J : Finset (Sym2 V)) :
    cutConstraintLHS T Q x R J =
      ∑ i : Fin k,
        (∏ j ∈ Finset.univ.erase i, posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
          edgeWeight x (tierCutEdges T G.edgeFinset R i \ J) := by
  rfl

/-- Expansion of `cutConstraintRHS` as a finite product over tiers. -/
lemma cutConstraintRHS_eq_prod {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (J : Finset (Sym2 V)) :
    cutConstraintRHS T Q J =
      ∏ i : Fin k, posPart ((Q.req i : ℝ) - ((J ∩ T.tiers i).card : ℝ)) := by
  rfl

/-- Characterization of `SatisfiesCutConstraint`. -/
lemma satisfiesCutConstraint_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {x : Sym2 V → ℝ}
    {R : Finset V} {J : Finset (Sym2 V)} :
    SatisfiesCutConstraint T Q x R J ↔ cutConstraintRHS T Q J ≤ cutConstraintLHS T Q x R J :=
  Iff.rfl

/-- Characterization of `IsLPFeasible`. -/
lemma isLPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {x : Sym2 V → ℝ} :
    IsLPFeasible T Q x ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
        ∀ R : Finset V, IsNonTrivialCut R →
          ∀ J : Finset (Sym2 V), J ⊆ cutEdges G.edgeFinset R →
            SatisfiesCutConstraint T Q x R J :=
  Iff.rfl

/-- Characterization of `IsRelaxedLPFeasible`. -/
lemma isRelaxedLPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {δ : ℝ} {x : Sym2 V → ℝ} :
    IsRelaxedLPFeasible T Q δ x ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1 + δ) ∧
        ∀ R : Finset V, IsNonTrivialCut R →
          ∀ J : Finset (Sym2 V), J ⊆ cutEdges G.edgeFinset R →
            SatisfiesCutConstraint T Q x R J :=
  Iff.rfl

/-- Expansion of `tierReqProdExcept`. -/
lemma tierReqProdExcept_eq_prod {k : ℕ} (Q : TierReq k) (i : Fin k) :
    tierReqProdExcept Q i = ∏ j ∈ Finset.univ.erase i, (Q.req j : ℝ) := by
  rfl

/-- Expansion of `tierReqProd`. -/
lemma tierReqProd_eq_prod {k : ℕ} (Q : TierReq k) :
    tierReqProd Q = ∏ i : Fin k, (Q.req i : ℝ) := by
  rfl

/-- Expansion of `capacityWeight`. -/
lemma capacityWeight_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ) (e : Sym2 V) :
    capacityWeight T Q x e =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ e ∈ T.tiers j), tierReqProdExcept Q j) * x e := by
  rfl

/-- Expansion of `capacityCutWeight`. -/
lemma capacityCutWeight_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ) (R : Finset V) :
    capacityCutWeight T Q x R = edgeWeight (capacityWeight T Q x) (cutEdges G.edgeFinset R) := by
  rfl

/-- Characterization of `IsOptimalFGC`. -/
lemma isOptimalFGC_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {c : Sym2 V → ℝ}
    {F : Finset (Sym2 V)} :
    IsOptimalFGC T Q c F ↔
      IsTierFGC T Q F ∧ ∀ F' : Finset (Sym2 V), IsTierFGC T Q F' →
        edgeSetCost c F ≤ edgeSetCost c F' :=
  Iff.rfl

end BasicAPI

end Papers.arxiv_2608_28313
