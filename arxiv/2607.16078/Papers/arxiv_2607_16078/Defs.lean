module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Stackelberg Vertex Cover on Trees

This module formalizes the foundational definitions of Dominik Scheder and Johannes Tantow,
*Solving Stackelberg Vertex Cover on trees using split and join* (`arXiv:2607.16078`),
Sections 1.2, 2.1, 2.2, and 2.3.

## Main definitions

* `Papers.arxiv_2607_16078.Pricing`: pricing schemes `p : V → ℝ≥0∞` assigning nonnegative
  reals or `∞` to priceable vertices.
* `Papers.arxiv_2607_16078.vcWeight`, `IsMinVertexCover`, `vcOpt`: weighted vertex cover
  cost, optimality, and minimum weight on `SimpleGraph V`.
* `Papers.arxiv_2607_16078.Commitment`, `Commitment.Satisfies`: non-contradictory sets of
  Yes- and No-commitments (`C ⊆ V ∪ V̄`).
* `Papers.arxiv_2607_16078.IsFeasiblePricing`, `revenue`, `optRev`: feasible pricing schemes
  with commitments, leader revenue, and optimal revenue in `WithBot ℝ≥0∞`.
* `Papers.arxiv_2607_16078.IsSplitAt`, `sumOnParts`: splitting a graph at a cut vertex `u`
  into induced subgraphs and summing functions across overlapping domains.
* `Papers.arxiv_2607_16078.CanSee`, `visibilityNum`: visibility relation and visibility number
  (Definition `def:visibility`).

## Main results

* `Papers.arxiv_2607_16078.exists_isMinVertexCover`: existence of a minimum-weight vertex
  cover on any finite graph.
* `Papers.arxiv_2607_16078.revenue_le_sum_fixed_of_isIndepSet`: boundedness of revenue when
  `P` is an independent set.
* `Papers.arxiv_2607_16078.optRev_eq_top_of_adj_priceable`: unbounded revenue (`∞`) when two
  priceable vertices are adjacent (monopoly edge).
* `Papers.arxiv_2607_16078.isFeasiblePricing_zero_of_isIndepSet`: feasibility of the zero
  pricing on Yes-committed priceable vertices when `P` is independent.
* `Papers.arxiv_2607_16078.visibilityNum_le_iff`: characterization of `visibilityNum` as the
  least `k` bounding visible priceable vertices from every fixed-price vertex.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators

/-! ### Weighted Vertex Covers -/

section WeightedVC

variable {V : Type*}

/-- A pricing scheme assigns each vertex a price in `ℝ≥0 ∪ {∞}` (evaluated on `P`). -/
abbrev Pricing (V : Type*) := V → ℝ≥0∞

/-- Total weight of a finite vertex set `X` under `c : V → ℝ≥0∞`. -/
noncomputable def vcWeight (c : V → ℝ≥0∞) (X : Finset V) : ℝ≥0∞ :=
  ∑ v ∈ X, c v

/-- `X` is a minimum-weight vertex cover of `G` under vertex weights `c : V → ℝ≥0∞`. -/
structure IsMinVertexCover (G : SimpleGraph V) (c : V → ℝ≥0∞) (X : Finset V) : Prop where
  /-- `X` covers every edge of `G`. -/
  isCover : G.IsVertexCover (X : Set V)
  /-- No vertex cover of `G` has strictly smaller weight than `X`. -/
  min_le : ∀ Y : Finset V, G.IsVertexCover (Y : Set V) → vcWeight c X ≤ vcWeight c Y

/-- Minimum weight of a vertex cover of `G` under `c : V → ℝ≥0∞`. -/
noncomputable def vcOpt (G : SimpleGraph V) (c : V → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (X : Finset V) (_ : G.IsVertexCover (X : Set V)), vcWeight c X

/-- Formula for `vcWeight` as a `Finset.sum`. -/
theorem vcWeight_eq_sum (c : V → ℝ≥0∞) (X : Finset V) :
    vcWeight c X = ∑ v ∈ X, c v := by
  rfl

/-- Formula for `vcWeight` on finite `ℝ≥0`-valued weights. -/
theorem vcWeight_coe_eq_sum (c : V → ℝ≥0) (X : Finset V) :
    vcWeight (fun v => (c v : ℝ≥0∞)) X = ((∑ v ∈ X, c v : ℝ≥0) : ℝ≥0∞) := by
  rw [vcWeight]
  push_cast
  rfl

@[simp]
theorem vcWeight_empty (c : V → ℝ≥0∞) : vcWeight c ∅ = 0 := by
  simp [vcWeight]

theorem vcWeight_mono_set {c : V → ℝ≥0∞} {X Y : Finset V} (h : X ⊆ Y) :
    vcWeight c X ≤ vcWeight c Y :=
  Finset.sum_le_sum_of_subset h

theorem vcWeight_mono_weight {c₁ c₂ : V → ℝ≥0∞} (h : ∀ v, c₁ v ≤ c₂ v) (X : Finset V) :
    vcWeight c₁ X ≤ vcWeight c₂ X :=
  Finset.sum_le_sum fun v _ => h v

theorem vcWeight_lt_top_iff {c : V → ℝ≥0∞} {X : Finset V} :
    vcWeight c X < ⊤ ↔ ∀ v ∈ X, c v < ⊤ := by
  simp [vcWeight]

theorem vcOpt_le_of_isVertexCover {G : SimpleGraph V} {c : V → ℝ≥0∞} {X : Finset V}
    (hX : G.IsVertexCover (X : Set V)) : vcOpt G c ≤ vcWeight c X :=
  iInf₂_le X hX

theorem IsMinVertexCover.vcWeight_eq_vcOpt {G : SimpleGraph V} {c : V → ℝ≥0∞} {X : Finset V}
    (hX : IsMinVertexCover G c X) : vcWeight c X = vcOpt G c :=
  le_antisymm (le_iInf₂ fun Y hY => hX.min_le Y hY) (vcOpt_le_of_isVertexCover hX.isCover)

theorem isMinVertexCover_iff_vcWeight_eq_vcOpt {G : SimpleGraph V} {c : V → ℝ≥0∞} {X : Finset V} :
    IsMinVertexCover G c X ↔ G.IsVertexCover (X : Set V) ∧ vcWeight c X = vcOpt G c := by
  refine ⟨fun h => ⟨h.isCover, h.vcWeight_eq_vcOpt⟩, fun ⟨hcov, heq⟩ => ⟨hcov, fun Y hY => ?_⟩⟩
  rw [heq]
  exact vcOpt_le_of_isVertexCover hY

theorem vcOpt_mono_weight {G : SimpleGraph V} {c₁ c₂ : V → ℝ≥0∞} (h : ∀ v, c₁ v ≤ c₂ v) :
    vcOpt G c₁ ≤ vcOpt G c₂ :=
  le_iInf₂ fun X hX => (vcOpt_le_of_isVertexCover hX).trans (vcWeight_mono_weight h X)

/-- Every finite simple graph has a minimum-weight vertex cover under any `c : V → ℝ≥0∞`. -/
theorem exists_isMinVertexCover [Finite V] (G : SimpleGraph V) (c : V → ℝ≥0∞) :
    ∃ X : Finset V, IsMinVertexCover G c X := by
  classical
  have := Fintype.ofFinite V
  let covers : Finset (Finset V) := Finset.univ.filter fun X => G.IsVertexCover (X : Set V)
  have hne : covers.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [Finset.coe_univ] using SimpleGraph.isVertexCover_univ (G := G)
  obtain ⟨X, hXmem, hXmin⟩ := Finset.exists_min_image covers (vcWeight c) hne
  refine ⟨X, (Finset.mem_filter.mp hXmem).2, fun Y hY => ?_⟩
  exact hXmin Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩)

/-- For finite weights `c : V → ℝ≥0`, `vcOpt` is finite. -/
theorem vcOpt_lt_top_of_finite [Finite V] (G : SimpleGraph V) (c : V → ℝ≥0) :
    vcOpt G (fun v => (c v : ℝ≥0∞)) < ⊤ := by
  have := Fintype.ofFinite V
  have hcov : G.IsVertexCover (Finset.univ : Finset V) := by
    simpa only [Finset.coe_univ] using SimpleGraph.isVertexCover_univ (G := G)
  refine lt_of_le_of_lt (vcOpt_le_of_isVertexCover hcov) ?_
  rw [vcWeight_lt_top_iff]
  intro v _
  exact ENNReal.coe_lt_top

/-- Minimum vertex cover weight as a `ℝ≥0` for finite weights `c : V → ℝ≥0`. -/
noncomputable def vcOptNNReal (G : SimpleGraph V) (c : V → ℝ≥0) : ℝ≥0 :=
  (vcOpt G (fun v => (c v : ℝ≥0∞))).toNNReal

theorem coe_vcOptNNReal [Finite V] (G : SimpleGraph V) (c : V → ℝ≥0) :
    (vcOptNNReal G c : ℝ≥0∞) = vcOpt G (fun v => (c v : ℝ≥0∞)) :=
  ENNReal.coe_toNNReal (vcOpt_lt_top_of_finite G c).ne

/-- Minimum vertex cover weight as a `ℕ` for natural-number weights `c : V → ℕ`. -/
noncomputable def vcOptNat (G : SimpleGraph V) (c : V → ℕ) : ℕ :=
  sInf {k : ℕ | ∃ X : Finset V, G.IsVertexCover (X : Set V) ∧ ∑ v ∈ X, c v = k}

theorem vcOptNat_le_of_isVertexCover {G : SimpleGraph V} {c : V → ℕ} {X : Finset V}
    (hX : G.IsVertexCover (X : Set V)) : vcOptNat G c ≤ ∑ v ∈ X, c v :=
  Nat.sInf_le ⟨X, hX, rfl⟩

theorem vcOptNat_eq_vcOpt [Finite V] (G : SimpleGraph V) (c : V → ℕ) :
    (vcOptNat G c : ℝ≥0∞) = vcOpt G (fun v => (c v : ℝ≥0∞)) := by
  obtain ⟨X, hX⟩ := exists_isMinVertexCover G (fun v => (c v : ℝ≥0∞))
  have hXval : vcWeight (fun v => (c v : ℝ≥0∞)) X = ((∑ v ∈ X, c v : ℕ) : ℝ≥0∞) := by
    simp [vcWeight]
  have hXnat : ∀ Y : Finset V, G.IsVertexCover (Y : Set V) → ∑ v ∈ X, c v ≤ ∑ v ∈ Y, c v := by
    intro Y hY
    have hle := hX.min_le Y hY
    simp only [vcWeight, ← Nat.cast_sum, Nat.cast_le] at hle
    exact hle
  have hnat : vcOptNat G c = ∑ v ∈ X, c v := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨X, hX.isCover, rfl⟩
    · refine le_csInf ⟨∑ v ∈ X, c v, X, hX.isCover, rfl⟩ ?_
      rintro k ⟨Y, hY, rfl⟩
      exact hXnat Y hY
  rw [hnat, ← hXval, hX.vcWeight_eq_vcOpt]

end WeightedVC

/-! ### Commitments -/

/-- A non-contradictory commitment `C ⊆ V ∪ V̄` specifying Yes-committed vertices (`yes`) and
No-committed vertices (`no`) (Section 2.2 of `arXiv:2607.16078`). -/
@[ext]
structure Commitment (V : Type*) where
  /-- Vertices committed to belong to the vertex cover (`v ∈ C`). -/
  yes : Finset V
  /-- Vertices committed to be excluded from the vertex cover (`v̄ ∈ C`). -/
  no : Finset V
  /-- Non-contradictory: no vertex has both a Yes- and a No-commitment. -/
  disjoint : Disjoint yes no

namespace Commitment

variable {V : Type*}

/-- The empty commitment imposes no restrictions. -/
def empty : Commitment V where
  yes := ∅
  no := ∅
  disjoint := Finset.disjoint_empty_left ∅

@[simp]
theorem empty_yes : (empty : Commitment V).yes = ∅ := by rfl

@[simp]
theorem empty_no : (empty : Commitment V).no = ∅ := by rfl

/-- A single Yes-commitment `{v}`. -/
def singletonYes (v : V) : Commitment V where
  yes := {v}
  no := ∅
  disjoint := Finset.disjoint_empty_right {v}

@[simp]
theorem singletonYes_yes (v : V) : (singletonYes v).yes = {v} := by rfl

@[simp]
theorem singletonYes_no (v : V) : (singletonYes v).no = ∅ := by rfl

/-- A single No-commitment `{v̄}`. -/
def singletonNo (v : V) : Commitment V where
  yes := ∅
  no := {v}
  disjoint := Finset.disjoint_empty_left {v}

@[simp]
theorem singletonNo_yes (v : V) : (singletonNo v).yes = ∅ := by rfl

@[simp]
theorem singletonNo_no (v : V) : (singletonNo v).no = {v} := by rfl

/-- Yes-commitment to every vertex in `S`. -/
def commitAll (S : Finset V) : Commitment V where
  yes := S
  no := ∅
  disjoint := Finset.disjoint_empty_right S

@[simp]
theorem commitAll_yes (S : Finset V) : (commitAll S).yes = S := by rfl

@[simp]
theorem commitAll_no (S : Finset V) : (commitAll S).no = ∅ := by rfl

/-- A vertex cover `X` satisfies commitment `C` when `C.yes ⊆ X` and `C.no ∩ X = ∅`. -/
def Satisfies (C : Commitment V) (X : Finset V) : Prop :=
  C.yes ⊆ X ∧ Disjoint C.no X

theorem satisfies_iff {C : Commitment V} {X : Finset V} :
    C.Satisfies X ↔ C.yes ⊆ X ∧ Disjoint C.no X := by rfl

/-- `C` carries a commitment (either Yes or No) on vertex `u`. -/
def HasAt (C : Commitment V) (u : V) : Prop :=
  u ∈ C.yes ∨ u ∈ C.no

theorem hasAt_iff {C : Commitment V} {u : V} : C.HasAt u ↔ u ∈ C.yes ∨ u ∈ C.no := by rfl

/-- Number of vertex commitments in `C` (`|C.yes| + |C.no|`). -/
def card (C : Commitment V) : ℕ :=
  C.yes.card + C.no.card

@[simp]
theorem satisfies_empty (X : Finset V) : (Commitment.empty : Commitment V).Satisfies X :=
  ⟨Finset.empty_subset X, Finset.disjoint_empty_left X⟩

theorem satisfies_singletonYes_iff {v : V} {X : Finset V} :
    (singletonYes v).Satisfies X ↔ v ∈ X := by
  simp [Satisfies, singletonYes]

theorem satisfies_singletonNo_iff {v : V} {X : Finset V} :
    (singletonNo v).Satisfies X ↔ v ∉ X := by
  simp [Satisfies, singletonNo]

theorem satisfies_commitAll_iff {S X : Finset V} :
    (commitAll S).Satisfies X ↔ S ⊆ X := by
  simp [Satisfies, commitAll]

@[simp]
theorem card_singletonYes (v : V) : (singletonYes v).card = 1 := by
  simp [card, singletonYes]

@[simp]
theorem card_singletonNo (v : V) : (singletonNo v).card = 1 := by
  simp [card, singletonNo]

theorem hasAt_singletonYes (v : V) : (singletonYes v).HasAt v :=
  Or.inl (Finset.mem_singleton_self v)

theorem hasAt_singletonNo (v : V) : (singletonNo v).HasAt v :=
  Or.inr (Finset.mem_singleton_self v)

/-- Restrict a commitment `C` on `V` to the subtype `{v // v ∈ S}`. -/
def restrictSub [DecidableEq V] (C : Commitment V) (S : Finset V) :
    Commitment {v // v ∈ S} where
  yes := C.yes.subtype (· ∈ S)
  no := C.no.subtype (· ∈ S)
  disjoint := by
    rw [Finset.disjoint_left]
    intro x hxYes hxNo
    exact Finset.disjoint_left.mp C.disjoint
      (Finset.mem_subtype.mp hxYes) (Finset.mem_subtype.mp hxNo)

theorem mem_restrictSub_yes [DecidableEq V] {C : Commitment V} {S : Finset V}
    {x : {v // v ∈ S}} : x ∈ (C.restrictSub S).yes ↔ x.1 ∈ C.yes := by
  simp [restrictSub]

theorem mem_restrictSub_no [DecidableEq V] {C : Commitment V} {S : Finset V}
    {x : {v // v ∈ S}} : x ∈ (C.restrictSub S).no ↔ x.1 ∈ C.no := by
  simp [restrictSub]

/-- Transfer a commitment `C` along an injective map or subtype equivalence. -/
def map {W : Type*} (e : V ↪ W) (C : Commitment V) : Commitment W where
  yes := C.yes.map e
  no := C.no.map e
  disjoint := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨v2, hv2, heq⟩ := Finset.mem_map.mp h2
    have hvv : v2 = v1 := e.injective heq
    subst hvv
    exact Finset.disjoint_left.mp C.disjoint hv1 hv2

/-- Add a Yes-commitment at `v` (provided `v ∉ C.no`). -/
def insertYes [DecidableEq V] (C : Commitment V) (v : V) (hv : v ∉ C.no) : Commitment V where
  yes := insert v C.yes
  no := C.no
  disjoint := Finset.disjoint_insert_left.mpr ⟨hv, C.disjoint⟩

@[simp]
theorem insertYes_yes [DecidableEq V] (C : Commitment V) (v : V) (hv : v ∉ C.no) :
    (C.insertYes v hv).yes = insert v C.yes := by rfl

@[simp]
theorem insertYes_no [DecidableEq V] (C : Commitment V) (v : V) (hv : v ∉ C.no) :
    (C.insertYes v hv).no = C.no := by rfl

/-- Add a No-commitment at `v` (provided `v ∉ C.yes`). -/
def insertNo [DecidableEq V] (C : Commitment V) (v : V) (hv : v ∉ C.yes) : Commitment V where
  yes := C.yes
  no := insert v C.no
  disjoint := Finset.disjoint_insert_right.mpr ⟨hv, C.disjoint⟩

@[simp]
theorem insertNo_yes [DecidableEq V] (C : Commitment V) (v : V) (hv : v ∉ C.yes) :
    (C.insertNo v hv).yes = C.yes := by rfl

@[simp]
theorem insertNo_no [DecidableEq V] (C : Commitment V) (v : V) (hv : v ∉ C.yes) :
    (C.insertNo v hv).no = insert v C.no := by rfl

/-- Union of two mutually consistent commitments. -/
def union [DecidableEq V] (C₁ C₂ : Commitment V)
    (h12 : Disjoint C₁.yes C₂.no) (h21 : Disjoint C₂.yes C₁.no) : Commitment V where
  yes := C₁.yes ∪ C₂.yes
  no := C₁.no ∪ C₂.no
  disjoint := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨C₁.disjoint, h12⟩, ⟨h21, C₂.disjoint⟩⟩

theorem satisfies_union_iff [DecidableEq V] {C₁ C₂ : Commitment V}
    {h12 : Disjoint C₁.yes C₂.no} {h21 : Disjoint C₂.yes C₁.no} {X : Finset V} :
    (C₁.union C₂ h12 h21).Satisfies X ↔ C₁.Satisfies X ∧ C₂.Satisfies X := by
  simp only [Satisfies, union, Finset.union_subset_iff, Finset.disjoint_union_left]
  tauto

end Commitment

/-! ### Stackelberg Vertex Cover Feasibility, Revenue, and Optimum -/

section StackelbergDefs

variable {V : Type*}

/-- Combined weight function `p ∪ w : V → ℝ≥0∞` assigning `p v` on priceable vertices `P` and
`w v` on fixed-price vertices `V \ P`. -/
def combinedWeight [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) (p : Pricing V) (v : V) :
    ℝ≥0∞ :=
  if v ∈ P then p v else (w v : ℝ≥0∞)

@[simp]
theorem combinedWeight_of_mem [DecidableEq V] {P : Finset V} {w : V → ℝ≥0} {p : Pricing V}
    {v : V} (hv : v ∈ P) : combinedWeight P w p v = p v :=
  ite_eq_left hv

@[simp]
theorem combinedWeight_of_notMem [DecidableEq V] {P : Finset V} {w : V → ℝ≥0} {p : Pricing V}
    {v : V} (hv : v ∉ P) : combinedWeight P w p v = (w v : ℝ≥0∞) :=
  ite_eq_right hv

/-- Revenue of a pricing scheme `p` on priceable vertices `P`:
`∑_{u ∈ P : p(u) < ∞} p(u)`. Since `ENNReal.toNNReal ⊤ = 0`, this equals
`∑ u ∈ P, (p u).toNNReal`. -/
noncomputable def revenue (P : Finset V) (p : Pricing V) : ℝ≥0 :=
  ∑ u ∈ P, (p u).toNNReal

/-- Sum expansion of `revenue` over `P`. -/
theorem revenue_eq_sum (P : Finset V) (p : Pricing V) :
    revenue P p = ∑ u ∈ P, (p u).toNNReal := by rfl

/-- Explicit finite-price filter formula for `revenue`. -/
theorem revenue_eq_sum_lt_top (P : Finset V) (p : Pricing V) :
    revenue P p = ∑ u ∈ P with p u < ⊤, (p u).toNNReal := by
  classical
  rw [revenue, ← Finset.sum_filter_add_sum_filter_not P (fun u => p u < ⊤)]
  have hzero : ∑ u ∈ P with ¬(p u < ⊤), (p u).toNNReal = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have htop : p u = ⊤ := top_unique (le_of_not_gt (Finset.mem_filter.mp hu).2)
    simp [htop]
  rw [hzero, add_zero]

theorem revenue_congr {P : Finset V} {p₁ p₂ : Pricing V} (h : ∀ u ∈ P, p₁ u = p₂ u) :
    revenue P p₁ = revenue P p₂ :=
  Finset.sum_congr rfl fun u hu => by rw [h u hu]

/-- Feasibility of pricing scheme `p` for `(G, P, w)` with commitment `C`
(Definitions in Sections 2.1 and 2.2 of `arXiv:2607.16078`): there exists a finite-cost
minimum-weight vertex cover `X` under `w ∪ p` containing every finite-priced vertex of `P`
and satisfying `C`. -/
def IsFeasiblePricing [DecidableEq V] (G : SimpleGraph V) (P : Finset V) (w : V → ℝ≥0)
    (C : Commitment V) (p : Pricing V) : Prop :=
  ∃ X : Finset V,
    IsMinVertexCover G (combinedWeight P w p) X ∧
    vcWeight (combinedWeight P w p) X < ⊤ ∧
    (∀ u ∈ P, p u < ⊤ → u ∈ X) ∧
    C.Satisfies X

/-- Extract a witnessing minimum vertex cover from a feasible pricing. -/
theorem IsFeasiblePricing.exists_witness [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} {C : Commitment V} {p : Pricing V} (hp : IsFeasiblePricing G P w C p) :
    ∃ X : Finset V,
      IsMinVertexCover G (combinedWeight P w p) X ∧
      vcWeight (combinedWeight P w p) X < ⊤ ∧
      (∀ u ∈ P, p u < ⊤ → u ∈ X) ∧
      C.Satisfies X :=
  hp

/-- Construct a feasible pricing proof from a witnessing minimum vertex cover. -/
theorem isFeasiblePricing_of_witness [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} {C : Commitment V} {p : Pricing V} {X : Finset V}
    (hMin : IsMinVertexCover G (combinedWeight P w p) X)
    (hFin : vcWeight (combinedWeight P w p) X < ⊤)
    (hSell : ∀ u ∈ P, p u < ⊤ → u ∈ X) (hSat : C.Satisfies X) :
    IsFeasiblePricing G P w C p :=
  ⟨X, hMin, hFin, hSell, hSat⟩

/-- The optimal revenue `opt(G, w, C)` in `WithBot ℝ≥0∞`:
`⊥` (`-∞`) if no feasible pricing exists, finite `(r : ℝ≥0)` if bounded, or `(⊤ : ℝ≥0∞)` if
unbounded. -/
noncomputable def optRev [DecidableEq V] (G : SimpleGraph V) (P : Finset V) (w : V → ℝ≥0)
    (C : Commitment V) : WithBot ℝ≥0∞ :=
  ⨆ (p : Pricing V) (_ : IsFeasiblePricing G P w C p), ((revenue P p : ℝ≥0∞) : WithBot ℝ≥0∞)

theorem le_optRev_of_isFeasible [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} {C : Commitment V} {p : Pricing V}
    (hp : IsFeasiblePricing G P w C p) :
    ((revenue P p : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ optRev G P w C :=
  le_iSup₂ (f := fun (q : Pricing V) (_ : IsFeasiblePricing G P w C q) =>
    ((revenue P q : ℝ≥0∞) : WithBot ℝ≥0∞)) p hp

theorem optRev_le_iff [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} {C : Commitment V} {b : WithBot ℝ≥0∞} :
    optRev G P w C ≤ b ↔
      ∀ p : Pricing V, IsFeasiblePricing G P w C p →
        ((revenue P p : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ b :=
  iSup₂_le_iff

theorem optRev_eq_bot_iff [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} {C : Commitment V} :
    optRev G P w C = ⊥ ↔ ¬∃ p : Pricing V, IsFeasiblePricing G P w C p := by
  rw [← le_bot_iff, optRev_le_iff]
  simp

/-- In any witnessing minimum vertex cover `X` of a feasible pricing `p`, a priceable vertex
`u ∈ P` belongs to `X` if and only if `p u < ⊤`. -/
theorem mem_witness_iff_lt_top [DecidableEq V] {P : Finset V} {w : V → ℝ≥0} {p : Pricing V}
    {X : Finset V} (hfin : vcWeight (combinedWeight P w p) X < ⊤)
    (hsell : ∀ u ∈ P, p u < ⊤ → u ∈ X) {u : V} (hu : u ∈ P) :
    u ∈ X ↔ p u < ⊤ := by
  refine ⟨fun huX => ?_, hsell u hu⟩
  have := (vcWeight_lt_top_iff.mp hfin) u huX
  simpa only [combinedWeight_of_mem hu] using this

/-- If `u ∈ P` has a No-commitment in `C` and `p` is feasible for `C`, then `p u = ⊤`. -/
theorem pricing_eq_top_of_mem_no [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} {C : Commitment V} {p : Pricing V}
    (hp : IsFeasiblePricing G P w C p) {u : V} (huP : u ∈ P) (huNo : u ∈ C.no) :
    p u = ⊤ := by
  obtain ⟨X, _, _, hsell, hC⟩ := hp
  by_contra hne
  have hlt : p u < ⊤ := lt_top_iff_ne_top.mpr hne
  exact Finset.disjoint_left.mp hC.2 huNo (hsell u huP hlt)

/-- If `u ∈ P` has a Yes-commitment in `C` and `p` is feasible for `C`, then `p u < ⊤`. -/
theorem pricing_lt_top_of_mem_yes [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} {C : Commitment V} {p : Pricing V}
    (hp : IsFeasiblePricing G P w C p) {u : V} (huP : u ∈ P) (huYes : u ∈ C.yes) :
    p u < ⊤ := by
  obtain ⟨X, _, hfin, _, hC⟩ := hp
  have hlt := (vcWeight_lt_top_iff.mp hfin) u (hC.1 huYes)
  simpa only [combinedWeight_of_mem huP] using hlt

/-- Modifying `p` outside `P` does not affect feasibility. -/
theorem isFeasiblePricing_congr [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w₁ w₂ : V → ℝ≥0} {C : Commitment V} {p₁ p₂ : Pricing V}
    (hw : ∀ v ∉ P, w₁ v = w₂ v) (hp : ∀ u ∈ P, p₁ u = p₂ u) :
    IsFeasiblePricing G P w₁ C p₁ ↔ IsFeasiblePricing G P w₂ C p₂ := by
  have hcw : combinedWeight P w₁ p₁ = combinedWeight P w₂ p₂ := by
    funext v
    by_cases hv : v ∈ P
    · simp [combinedWeight, hv, hp v hv]
    · simp [combinedWeight, hv, hw v hv]
  simp only [IsFeasiblePricing, hcw]
  refine exists_congr fun X => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => forall₂_congr fun u hu => by rw [hp u hu]

/-- When `P` is an independent set, every feasible pricing has revenue bounded by the total
fixed-price weight `∑ v ∈ Pᶜ, w v`. -/
theorem revenue_le_sum_fixed_of_isIndepSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} {w : V → ℝ≥0} {C : Commitment V} {p : Pricing V}
    (hInd : G.IsIndepSet (P : Set V)) (hp : IsFeasiblePricing G P w C p) :
    revenue P p ≤ ∑ v ∈ Pᶜ, w v := by
  obtain ⟨X, hMin, hfin, hsell, _⟩ := hp
  have hFcov : G.IsVertexCover ((Pᶜ : Finset V) : Set V) := by
    rw [Finset.coe_compl]
    exact SimpleGraph.isIndepSet_compl_iff_isVertexCover.mp (by simpa using hInd)
  have hle : vcWeight (combinedWeight P w p) X ≤ vcWeight (combinedWeight P w p) Pᶜ :=
    hMin.min_le Pᶜ hFcov
  have hFval : vcWeight (combinedWeight P w p) Pᶜ = ((∑ v ∈ Pᶜ, w v : ℝ≥0) : ℝ≥0∞) := by
    rw [vcWeight]
    push_cast
    refine Finset.sum_congr rfl fun v hv => combinedWeight_of_notMem (Finset.mem_compl.mp hv)
  have hrev_le : ((revenue P p : ℝ≥0) : ℝ≥0∞) ≤ vcWeight (combinedWeight P w p) X := by
    classical
    rw [revenue_eq_sum_lt_top]
    push_cast
    have hsub : P.filter (fun u => p u < ⊤) ⊆ X := fun u hu =>
      hsell u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
    calc
      ∑ u ∈ P with p u < ⊤, ((p u).toNNReal : ℝ≥0∞)
          = ∑ u ∈ P with p u < ⊤, combinedWeight P w p u := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [combinedWeight_of_mem (Finset.mem_filter.mp hu).1,
              ENNReal.coe_toNNReal (Finset.mem_filter.mp hu).2.ne]
      _ ≤ ∑ u ∈ X, combinedWeight P w p u := Finset.sum_le_sum_of_subset hsub
  have htot := hrev_le.trans (hle.trans_eq hFval)
  exact ENNReal.coe_le_coe.mp htot

/-- When `P` is an independent set, `optRev` is bounded above by the total fixed-price weight. -/
theorem optRev_le_sum_fixed_of_isIndepSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} {w : V → ℝ≥0} {C : Commitment V} (hInd : G.IsIndepSet (P : Set V)) :
    optRev G P w C ≤ (((∑ v ∈ Pᶜ, w v : ℝ≥0) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  rw [optRev_le_iff]
  intro p hp
  exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr (revenue_le_sum_fixed_of_isIndepSet hInd hp))

/-- When `P` is an independent set and `C` only commits priceable vertices, setting price `0`
on `C.yes` and `∞` on `P \ C.yes` is always feasible. -/
theorem isFeasiblePricing_zero_of_isIndepSet [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} {w : V → ℝ≥0} {C : Commitment V}
    (hInd : G.IsIndepSet (P : Set V)) (hYes : C.yes ⊆ P) (hNo : C.no ⊆ P) :
    IsFeasiblePricing G P w C (fun u => if u ∈ C.yes then 0 else ⊤) := by
  have := Fintype.ofFinite V
  let p : Pricing V := fun u => if u ∈ C.yes then 0 else ⊤
  obtain ⟨X, hMin⟩ := exists_isMinVertexCover G (combinedWeight P w p)
  have hFcov : G.IsVertexCover ((Pᶜ : Finset V) : Set V) := by
    rw [Finset.coe_compl]
    exact SimpleGraph.isIndepSet_compl_iff_isVertexCover.mp (by simpa using hInd)
  have hXfin : vcWeight (combinedWeight P w p) X < ⊤ := by
    refine lt_of_le_of_lt (hMin.min_le Pᶜ hFcov) ?_
    rw [vcWeight_lt_top_iff]
    intro v hv
    rw [combinedWeight_of_notMem (Finset.mem_compl.mp hv)]
    exact ENNReal.coe_lt_top
  refine ⟨X ∪ C.yes, ?_, ?_, ?_, ?_⟩
  · have hwt : vcWeight (combinedWeight P w p) (X ∪ C.yes) = vcWeight (combinedWeight P w p) X := by
      have hdisj : Disjoint X (C.yes \ X) := Finset.disjoint_sdiff
      rw [← Finset.union_sdiff_self_eq_union, vcWeight, Finset.sum_union hdisj]
      have h0 : ∑ v ∈ C.yes \ X, combinedWeight P w p v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvY : v ∈ C.yes := (Finset.mem_sdiff.mp hv).1
        rw [combinedWeight_of_mem (hYes hvY)]
        simp [p, hvY]
      rw [h0, add_zero]
      rfl
    refine ⟨hMin.isCover.subset (by exact_mod_cast Finset.subset_union_left), fun Y hY => ?_⟩
    rw [hwt]
    exact hMin.min_le Y hY
  · have hwt : vcWeight (combinedWeight P w p) (X ∪ C.yes) = vcWeight (combinedWeight P w p) X := by
      rw [← Finset.union_sdiff_self_eq_union, vcWeight, Finset.sum_union Finset.disjoint_sdiff]
      have h0 : ∑ v ∈ C.yes \ X, combinedWeight P w p v = 0 := Finset.sum_eq_zero fun v hv => by
        have hvY : v ∈ C.yes := (Finset.mem_sdiff.mp hv).1
        rw [combinedWeight_of_mem (hYes hvY)]
        simp [p, hvY]
      rw [h0, add_zero]
      rfl
    rwa [hwt]
  · intro u _ hlt
    have huY : u ∈ C.yes := by
      by_contra hnot
      simp [hnot] at hlt
    exact Finset.mem_union_right X huY
  · refine ⟨Finset.subset_union_right, ?_⟩
    rw [Finset.disjoint_union_right]
    refine ⟨?_, C.disjoint.symm⟩
    rw [Finset.disjoint_left]
    intro v hvNo hvX
    have hvlt := (vcWeight_lt_top_iff.mp hXfin) v hvX
    rw [combinedWeight_of_mem (hNo hvNo)] at hvlt
    have hvNotYes : v ∉ C.yes := Finset.disjoint_right.mp C.disjoint hvNo
    simp [p, hvNotYes] at hvlt

/-- If two priceable vertices `u, v ∈ P` are adjacent in `G` (a monopoly edge), then
`optRev G P w Commitment.empty = ⊤` (Section 3.1, line 777 of `arXiv:2607.16078`). -/
theorem optRev_eq_top_of_adj_priceable [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} {w : V → ℝ≥0} {u v : V} (hu : u ∈ P) (hv : v ∈ P) (hadj : G.Adj u v) :
    optRev G P w Commitment.empty = ((⊤ : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  classical
  have := Fintype.ofFinite V
  apply le_antisymm le_top
  rw [← WithBot.coe_top]
  have hforall : ∀ M : ℝ≥0, ((M : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ optRev G P w Commitment.empty := by
    intro M
    let p : Pricing V := fun x =>
      if x = v then ⊤ else if x = u then (M : ℝ≥0∞) else 0
    have huv : u ≠ v := hadj.ne
    have hcov_all : G.IsVertexCover (((Finset.univ.erase v : Finset V)) : Set V) := by
      intro a b hab
      by_cases hav : a = v
      · right
        rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨by rintro rfl; exact hab.ne hav, Finset.mem_univ _⟩
      · left
        rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨hav, Finset.mem_univ _⟩
    obtain ⟨X, hMin⟩ := exists_isMinVertexCover G (combinedWeight P w p)
    have hXfin : vcWeight (combinedWeight P w p) X < ⊤ := by
      refine lt_of_le_of_lt (hMin.min_le (Finset.univ.erase v) hcov_all) ?_
      rw [vcWeight_lt_top_iff]
      intro x hx
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      by_cases hxP : x ∈ P
      · rw [combinedWeight_of_mem hxP]
        simp only [p, hxv, ↓reduceIte]
        split_ifs
        · exact ENNReal.coe_lt_top
        · exact ENNReal.zero_lt_top
      · rw [combinedWeight_of_notMem hxP]
        exact ENNReal.coe_lt_top
    have hvNotX : v ∉ X := by
      intro hvX
      have hlt := (vcWeight_lt_top_iff.mp hXfin) v hvX
      rw [combinedWeight_of_mem hv] at hlt
      simp [p] at hlt
    have huX : u ∈ X := by
      rcases hMin.isCover hadj with h | h
      · exact h
      · exact absurd h hvNotX
    let Z : Finset V := X ∪ (P.erase v)
    have hZwt : vcWeight (combinedWeight P w p) Z = vcWeight (combinedWeight P w p) X := by
      dsimp only [Z]
      rw [← Finset.union_sdiff_self_eq_union, vcWeight, Finset.sum_union Finset.disjoint_sdiff]
      have h0 : ∑ x ∈ (P.erase v) \ X, combinedWeight P w p x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxE := (Finset.mem_sdiff.mp hx).1
        have hxNotX := (Finset.mem_sdiff.mp hx).2
        have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
        have hxP : x ∈ P := (Finset.mem_erase.mp hxE).2
        have hxu : x ≠ u := fun h => hxNotX (h ▸ huX)
        rw [combinedWeight_of_mem hxP]
        simp [p, hxv, hxu]
      rw [h0, add_zero]
      rfl
    have hfeas : IsFeasiblePricing G P w Commitment.empty p := by
      refine ⟨Z, ⟨hMin.isCover.subset (by exact_mod_cast Finset.subset_union_left), fun Y hY => ?_⟩,
        ?_, ?_, Commitment.satisfies_empty Z⟩
      · rw [hZwt]
        exact hMin.min_le Y hY
      · rwa [hZwt]
      · intro x hxP hlt
        have hxv : x ≠ v := by
          rintro rfl
          simp [p] at hlt
        exact Finset.mem_union_right X (Finset.mem_erase.mpr ⟨hxv, hxP⟩)
    have hMle : M ≤ revenue P p := by
      rw [revenue]
      calc
        M = (p u).toNNReal := by simp [p, huv]
        _ ≤ ∑ x ∈ P, (p x).toNNReal :=
            Finset.single_le_sum (f := fun x => (p x).toNNReal) (fun _ _ => bot_le) hu
    exact (WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr hMle)).trans
      (le_optRev_of_isFeasible hfeas)
  cases h : optRev G P w Commitment.empty with
  | bot =>
    have := hforall 0
    rw [h] at this
    exact absurd this (by simp)
  | coe r =>
    apply WithBot.coe_le_coe.mpr
    rw [top_le_iff]
    by_contra hr
    have hlt : r < ⊤ := lt_top_iff_ne_top.mpr hr
    have := hforall (r.toNNReal + 1)
    rw [h, WithBot.coe_le_coe, ← ENNReal.coe_toNNReal hr] at this
    have hbad : r.toNNReal + 1 ≤ r.toNNReal := ENNReal.coe_le_coe.mp this
    have : (1 : ℝ≥0) ≤ 0 := by
      have := add_le_add_right hbad 0
      linarith [show (r.toNNReal : ℝ) + 1 ≤ (r.toNNReal : ℝ) from hbad]
    exact absurd this (by norm_num)

end StackelbergDefs

/-! ### Graph Splitting and Function Combination -/

section GraphSplit

variable {V : Type*}

/-- `G` splits into induced subgraphs on `parts : ι → Finset V` at vertex `u`
(Section 2.3 of `arXiv:2607.16078`): the parts are nonempty in index, all contain `u`,
cover `V`, intersect pairwise in `{u}`, and every edge of `G` lies in some part. -/
structure IsSplitAt (G : SimpleGraph V) (u : V) {ι : Type*} (parts : ι → Finset V) : Prop where
  /-- There is at least one part (`d ≥ 1`). -/
  nonempty : Nonempty ι
  /-- Every part contains the cut vertex `u`. -/
  mem_parts : ∀ i, u ∈ parts i
  /-- Every vertex belongs to at least one part. -/
  cover_verts : ∀ v, ∃ i, v ∈ parts i
  /-- Distinct parts intersect only at `u`. -/
  inter_eq : ∀ ⦃i j⦄, i ≠ j → ∀ v, v ∈ parts i → v ∈ parts j → v = u
  /-- Every edge of `G` has both endpoints in a common part. -/
  cover_edges : ∀ ⦃v w⦄, G.Adj v w → ∃ i, v ∈ parts i ∧ w ∈ parts i

/-- The induced subgraph of `G` on `S : Finset V`. -/
abbrev inducedSubgraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph {v // v ∈ S} :=
  G.induce (S : Set V)

/-- Sum of functions `f i : {v // v ∈ parts i} → M` across overlapping domains
`parts i` (Section 2.3, equation `f_1 + ⋯ + f_d`). -/
def sumOnParts {ι M : Type*} [Fintype ι] [AddCommMonoid M] [DecidableEq V]
    (parts : ι → Finset V) (f : ∀ i, {v // v ∈ parts i} → M) (v : V) : M :=
  ∑ i : ι, if h : v ∈ parts i then f i ⟨v, h⟩ else 0

theorem sumOnParts_eq_sum {ι M : Type*} [Fintype ι] [AddCommMonoid M] [DecidableEq V]
    (parts : ι → Finset V) (f : ∀ i, {v // v ∈ parts i} → M) (v : V) :
    sumOnParts parts f v = ∑ i : ι, if h : v ∈ parts i then f i ⟨v, h⟩ else 0 := by rfl

theorem sumOnParts_at_cut {G : SimpleGraph V} {u : V} {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] [DecidableEq V] {parts : ι → Finset V} (hS : IsSplitAt G u parts)
    (f : ∀ i, {v // v ∈ parts i} → M) :
    sumOnParts parts f u = ∑ i : ι, f i ⟨u, hS.mem_parts i⟩ := by
  simp only [sumOnParts, hS.mem_parts, ↓reduceDIte]

theorem sumOnParts_of_ne_cut {G : SimpleGraph V} {u : V} {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] [DecidableEq V] {parts : ι → Finset V} (hS : IsSplitAt G u parts)
    (f : ∀ i, {v // v ∈ parts i} → M) {i : ι} {v : V} (hv : v ∈ parts i) (hvu : v ≠ u) :
    sumOnParts parts f v = f i ⟨v, hv⟩ := by
  rw [sumOnParts, Finset.sum_eq_single i]
  · simp [hv]
  · intro j _ hji
    have hnot : v ∉ parts j := fun hvj => hvu (hS.inter_eq hji v hvj hv)
    simp [hnot]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every edge `G.Adj v w` lies in a unique part of a split `IsSplitAt G u parts`. -/
theorem IsSplitAt.existsUnique_part_of_adj {G : SimpleGraph V} {u : V} {ι : Type*}
    {parts : ι → Finset V} (hS : IsSplitAt G u parts) {v w : V} (hadj : G.Adj v w) :
    ∃! i, v ∈ parts i ∧ w ∈ parts i := by
  obtain ⟨i, hvi, hwi⟩ := hS.cover_edges hadj
  refine ⟨i, ⟨hvi, hwi⟩, fun j ⟨hvj, hwj⟩ => ?_⟩
  by_contra hji
  have hv : v = u := hS.inter_eq hji v hvj hvi
  have hw : w = u := hS.inter_eq hji w hwj hwi
  exact hadj.ne (hv.trans hw.symm)

/-- Restriction of a vertex set `X : Finset V` to `{v // v ∈ S}`. -/
def restrictFinset [DecidableEq V] (S X : Finset V) : Finset {v // v ∈ S} :=
  X.subtype (· ∈ S)

@[simp]
theorem mem_restrictFinset [DecidableEq V] {S X : Finset V} {x : {v // v ∈ S}} :
    x ∈ restrictFinset S X ↔ x.1 ∈ X :=
  Finset.mem_subtype

/-- Lift a family of vertex subsets `X_i` on `{v // v ∈ parts i}` to their union in `V`. -/
def joinFinsets {ι : Type*} [Fintype ι] [DecidableEq V]
    (parts : ι → Finset V) (X : ∀ i, Finset {v // v ∈ parts i}) : Finset V :=
  Finset.univ.biUnion fun i => (X i).map (Function.Embedding.subtype _)

theorem mem_joinFinsets {ι : Type*} [Fintype ι] [DecidableEq V]
    {parts : ι → Finset V} {X : ∀ i, Finset {v // v ∈ parts i}} {v : V} :
    v ∈ joinFinsets parts X ↔
      ∃ (i : ι) (hv : v ∈ parts i), (⟨v, hv⟩ : {x // x ∈ parts i}) ∈ X i := by
  simp only [joinFinsets, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨i, x, hx, hxX, rfl⟩
    exact ⟨i, hx, hxX⟩
  · rintro ⟨i, hv, hvX⟩
    exact ⟨i, v, hv, hvX, rfl⟩

/-- If all `X i` agree on whether they include the cut vertex `u`, then the total weight of
`joinFinsets parts X` under `sumOnParts parts c` equals `∑ i, vcWeight (c i) (X i)`. -/
theorem vcWeight_joinFinsets {G : SimpleGraph V} {u : V} {ι : Type*} [Fintype ι] [DecidableEq V]
    {parts : ι → Finset V} (hS : IsSplitAt G u parts)
    (c : ∀ i, {v // v ∈ parts i} → ℝ≥0∞)
    (X : ∀ i, Finset {v // v ∈ parts i})
    (hagree : (∀ i, (⟨u, hS.mem_parts i⟩ : {v // v ∈ parts i}) ∈ X i) ∨
              (∀ i, (⟨u, hS.mem_parts i⟩ : {v // v ∈ parts i}) ∉ X i)) :
    vcWeight (sumOnParts parts c) (joinFinsets parts X) = ∑ i : ι, vcWeight (c i) (X i) := by
  have : Nonempty ι := hS.nonempty
  have hterm : ∀ v ∈ joinFinsets parts X,
      sumOnParts parts c v =
        ∑ i : ι, if h : v ∈ parts i then if (⟨v, h⟩ : {x // x ∈ parts i}) ∈ X i then c i ⟨v, h⟩
          else 0 else 0 := by
    intro v hv
    by_cases hvu : v = u
    · subst hvu
      rw [sumOnParts_at_cut hS]
      rcases hagree with hall | hnone
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [hS.mem_parts i, hall i]
      · exfalso
        obtain ⟨i, hv', hmem⟩ := mem_joinFinsets.mp hv
        exact hnone i hmem
    · obtain ⟨i₀, hi₀, hi₀X⟩ := mem_joinFinsets.mp hv
      rw [sumOnParts_of_ne_cut hS c hi₀ hvu, Finset.sum_eq_single i₀]
      · simp [hi₀, hi₀X]
      · intro j _ hji
        have hnot : v ∉ parts j := fun hvj => hvu (hS.inter_eq hji v hvj hi₀)
        simp [hnot]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
  rw [vcWeight, Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vcWeight]
  have hsub : (X i).map (Function.Embedding.subtype _) ⊆ joinFinsets parts X := by
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [x.2, hx]
  · intro v _ hvnot
    by_cases hv : v ∈ parts i
    · have hnotX : (⟨v, hv⟩ : {x // x ∈ parts i}) ∉ X i := fun hmem =>
        hvnot (Finset.mem_map.mpr ⟨⟨v, hv⟩, hmem, rfl⟩)
      simp [hv, hnotX]
    · simp [hv]

/-- For any vertex set `Y : Finset V`, its restrictions `restrictFinset (parts i) Y` automatically
agree on `u`, so
`vcWeight (sumOnParts parts c) Y = ∑ i, vcWeight (c i) (restrictFinset (parts i) Y)`. -/
theorem vcWeight_eq_sum_restrictFinset {G : SimpleGraph V} {u : V} {ι : Type*} [Fintype ι]
    [DecidableEq V] {parts : ι → Finset V} (hS : IsSplitAt G u parts)
    (c : ∀ i, {v // v ∈ parts i} → ℝ≥0∞) (Y : Finset V) :
    vcWeight (sumOnParts parts c) Y =
      ∑ i : ι, vcWeight (c i) (restrictFinset (parts i) Y) := by
  have hjoin : joinFinsets parts (fun i => restrictFinset (parts i) Y) = Y := by
    ext v
    rw [mem_joinFinsets]
    constructor
    · rintro ⟨i, hv, hmem⟩
      exact mem_restrictFinset.mp hmem
    · intro hvY
      obtain ⟨i, hvi⟩ := hS.cover_verts v
      exact ⟨i, hvi, mem_restrictFinset.mpr hvY⟩
  have hagree :
      (∀ i, (⟨u, hS.mem_parts i⟩ : {v // v ∈ parts i}) ∈ restrictFinset (parts i) Y) ∨
      (∀ i, (⟨u, hS.mem_parts i⟩ : {v // v ∈ parts i}) ∉ restrictFinset (parts i) Y) := by
    by_cases huY : u ∈ Y
    · left; intro i; exact mem_restrictFinset.mpr huY
    · right; intro i; simpa [mem_restrictFinset] using huY
  conv_lhs => rw [← hjoin]
  exact vcWeight_joinFinsets hS c (fun i => restrictFinset (parts i) Y) hagree

/-- In `IsSplitAt`, a vertex cover `Y` of `G` restricts to a vertex cover of each `G[parts i]`. -/
theorem isVertexCover_restrictFinset [DecidableEq V] {G : SimpleGraph V} {S Y : Finset V}
    (hY : G.IsVertexCover (Y : Set V)) :
    (inducedSubgraph G S).IsVertexCover ((restrictFinset S Y : Finset {v // v ∈ S}) : Set _) := by
  intro x y hxy
  rcases hY hxy with hx | hy
  · left; exact Finset.mem_coe.mpr (mem_restrictFinset.mpr (Finset.mem_coe.mp hx))
  · right; exact Finset.mem_coe.mpr (mem_restrictFinset.mpr (Finset.mem_coe.mp hy))

/-- In `IsSplitAt`, joining vertex covers `X i` of each `G[parts i]` gives a vertex cover of
`G`. -/
theorem isVertexCover_joinFinsets {G : SimpleGraph V} {u : V} {ι : Type*} [Fintype ι]
    [DecidableEq V] {parts : ι → Finset V} (hS : IsSplitAt G u parts)
    {X : ∀ i, Finset {v // v ∈ parts i}}
    (hX : ∀ i, (inducedSubgraph G (parts i)).IsVertexCover (X i : Set _)) :
    G.IsVertexCover ((joinFinsets parts X : Finset V) : Set V) := by
  intro v w hvw
  obtain ⟨i, hvi, hwi⟩ := hS.cover_edges hvw
  rcases hX i (v := ⟨v, hvi⟩) (w := ⟨w, hwi⟩) hvw with hv | hw
  · left
    exact Finset.mem_coe.mpr (mem_joinFinsets.mpr ⟨i, hvi, Finset.mem_coe.mp hv⟩)
  · right
    exact Finset.mem_coe.mpr (mem_joinFinsets.mpr ⟨i, hwi, Finset.mem_coe.mp hw⟩)

end GraphSplit

/-! ### Visibility and Visibility Number (Definition 1, `def:visibility`) -/

section Visibility

variable {V : Type*}

/-- Vertex `u` *can see* vertex `v` in `(G, P)` (Definition `def:visibility`,
Section 1.2 of `arXiv:2607.16078`): there exists a simple path from `u` to `v` whose internal
vertices are all fixed-price (`∉ P`). -/
def CanSee (G : SimpleGraph V) (P : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ≠ u → x ≠ v → x ∉ P

theorem canSee_iff {G : SimpleGraph V} {P : Finset V} {u v : V} :
    CanSee G P u v ↔ ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ≠ u → x ≠ v → x ∉ P :=
  Iff.rfl

theorem canSee_refl (G : SimpleGraph V) (P : Finset V) (u : V) : CanSee G P u u :=
  ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun x hx hne _ => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact absurd hx hne⟩

theorem canSee_symm {G : SimpleGraph V} {P : Finset V} {u v : V} (h : CanSee G P u v) :
    CanSee G P v u := by
  obtain ⟨p, hp, hint⟩ := h
  refine ⟨p.reverse, hp.reverse, fun x hx hxv hxu => ?_⟩
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
  exact hint x hx hxu hxv

theorem canSee_of_adj {G : SimpleGraph V} (P : Finset V) {u v : V} (hadj : G.Adj u v) :
    CanSee G P u v := by
  refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, fun x hx hxu hxv => ?_⟩
  · exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl hxu
    · exact absurd rfl hxv

/-- The finite set of priceable vertices visible from `u`. -/
noncomputable def visiblePriceable (G : SimpleGraph V) (P : Finset V) (u : V) : Finset V :=
  let _ := Classical.decPred (CanSee G P u)
  P.filter (CanSee G P u)

theorem mem_visiblePriceable {G : SimpleGraph V} {P : Finset V} {u v : V} :
    v ∈ visiblePriceable G P u ↔ v ∈ P ∧ CanSee G P u v := by
  classical
  simp [visiblePriceable]

/-- The *visibility number* of `(G, P)` (Definition `def:visibility`): the smallest `k` such
that every fixed-price vertex `u ∉ P` can see at most `k` priceable vertices. -/
noncomputable def visibilityNum [Fintype V] (G : SimpleGraph V) (P : Finset V) : ℕ :=
  let _ := Classical.decPred (· ∈ P)
  (Finset.univ.filter (· ∉ P)).sup fun u => (visiblePriceable G P u).card

/-- `visibilityNum G P ≤ k` if and only if every fixed-price vertex sees at most `k`
priceable vertices. -/
theorem visibilityNum_le_iff [Fintype V] {G : SimpleGraph V} {P : Finset V} {k : ℕ} :
    visibilityNum G P ≤ k ↔ ∀ u, u ∉ P → (visiblePriceable G P u).card ≤ k := by
  classical
  simp [visibilityNum, Finset.sup_le_iff]

theorem card_visiblePriceable_le_visibilityNum [Fintype V] (G : SimpleGraph V) (P : Finset V)
    {u : V} (hu : u ∉ P) : (visiblePriceable G P u).card ≤ visibilityNum G P :=
  visibilityNum_le_iff.mp le_rfl u hu

end Visibility

end Papers.arxiv_2607_16078
