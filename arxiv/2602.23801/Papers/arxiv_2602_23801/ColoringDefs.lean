module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Edge-Coloring Diversity and Colored Neighborhoods

Foundational edge-coloring diversity counts, rainbow subgraph predicates, colored neighborhood API,
and proper-coloring cardinality bounds for `arXiv:2602.23801v1` (*Colour diversity in spanning
structures under Dirac-type conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and
Zhifei Yan).

## Main declarations

- **Color sets & counts**: `Papers.arxiv_2602_23801.allColorSet`,
  `Papers.arxiv_2602_23801.subgraphColorSet`,
  `Papers.arxiv_2602_23801.subgraphColorCount`,
  `Papers.arxiv_2602_23801.IsRainbowSubgraph`,
  `Papers.arxiv_2602_23801.walkColorSet`,
  `Papers.arxiv_2602_23801.walkColorCount`,
  `Papers.arxiv_2602_23801.subgraphColorCount_le_walk`.
- **Colored neighborhoods**: `Papers.arxiv_2602_23801.coloredNeighbors`,
  `Papers.arxiv_2602_23801.coloredNeighborsIn`, partition identities, proper-coloring bounds,
  degree-deficit bounds, and color-exclusion bounds.
- **Benchmark check**: `Papers.arxiv_2602_23801.pathGraph_four_rainbow_and_twoColor_check`.

## Source correspondence

- Sections 1–3 (`C`, `C(H)`, rainbow subgraphs, `N_S(v)`, `N_S(v, U)`):
  `allColorSet`, `subgraphColorSet`, `subgraphColorCount`, `IsRainbowSubgraph`, `walkColorSet`,
  `walkColorCount`, `coloredNeighbors`, `coloredNeighborsIn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Edge-Coloring Color Sets and Counts -/

section AllColorSet
variable {V α : Type*} (G : SimpleGraph V) (χ : G.EdgeLabeling α)

/-- The palette of colors appearing on edges of `G` under `χ`. -/
def allColorSet : Set α := Set.range χ

lemma allColorSet_def : allColorSet G χ = Set.range χ := (rfl)

@[simp, grind =]
theorem mem_allColorSet_iff {c : α} : c ∈ allColorSet G χ ↔ ∃ e : G.edgeSet, χ e = c := Iff.rfl

theorem mem_allColorSet_of_adj {u v : V} (h : G.Adj u v) : χ ⟨s(u, v), h⟩ ∈ allColorSet G χ :=
  Set.mem_range_self _

/-- On a finite vertex type, `allColorSet G χ` is finite. -/
theorem finite_allColorSet [Finite V] : (allColorSet G χ).Finite := Set.finite_range χ

end AllColorSet

section SubgraphColorSet
variable {V α : Type*} {G : SimpleGraph V}

/-- The set of colors appearing on edges of a subgraph `H : G.Subgraph` under `χ`. -/
def subgraphColorSet (H : G.Subgraph) (χ : G.EdgeLabeling α) : Set α :=
  {c | ∃ e : G.edgeSet, (e : Sym2 V) ∈ H.edgeSet ∧ χ e = c}

lemma subgraphColorSet_def (H : G.Subgraph) (χ : G.EdgeLabeling α) :
    subgraphColorSet H χ = {c | ∃ e : G.edgeSet, (e : Sym2 V) ∈ H.edgeSet ∧ χ e = c} := (rfl)

@[simp, grind =]
theorem mem_subgraphColorSet_iff {H : G.Subgraph} {χ : G.EdgeLabeling α} {c : α} :
    c ∈ subgraphColorSet H χ ↔ ∃ e : G.edgeSet, (e : Sym2 V) ∈ H.edgeSet ∧ χ e = c := Iff.rfl

/-- The number of distinct colors appearing on edges of `H : G.Subgraph` under `χ`. -/
noncomputable def subgraphColorCount (H : G.Subgraph) (χ : G.EdgeLabeling α) : ℕ :=
  (subgraphColorSet H χ).ncard

lemma subgraphColorCount_def (H : G.Subgraph) (χ : G.EdgeLabeling α) :
    subgraphColorCount H χ = (subgraphColorSet H χ).ncard := (rfl)

/-- A subgraph `H` is *rainbow* under `χ` if distinct edges of `H` receive distinct colors. -/
def IsRainbowSubgraph (H : G.Subgraph) (χ : G.EdgeLabeling α) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, (e₁ : Sym2 V) ∈ H.edgeSet → (e₂ : Sym2 V) ∈ H.edgeSet →
    χ e₁ = χ e₂ → e₁ = e₂

lemma isRainbowSubgraph_def (H : G.Subgraph) (χ : G.EdgeLabeling α) :
    IsRainbowSubgraph H χ = (∀ ⦃e₁ e₂ : G.edgeSet⦄, (e₁ : Sym2 V) ∈ H.edgeSet →
      (e₂ : Sym2 V) ∈ H.edgeSet → χ e₁ = χ e₂ → e₁ = e₂) := (rfl)

@[grind =]
theorem isRainbowSubgraph_iff {H : G.Subgraph} {χ : G.EdgeLabeling α} :
    IsRainbowSubgraph H χ ↔ ∀ ⦃e₁ e₂ : G.edgeSet⦄, (e₁ : Sym2 V) ∈ H.edgeSet →
      (e₂ : Sym2 V) ∈ H.edgeSet → χ e₁ = χ e₂ → e₁ = e₂ := Iff.rfl

private lemma ncard_edgeLiftSet (H : G.Subgraph) :
    ({e : G.edgeSet | (e : Sym2 V) ∈ H.edgeSet}).ncard = H.edgeSet.ncard := by
  have hImg : Subtype.val '' {e : G.edgeSet | (e : Sym2 V) ∈ H.edgeSet} = H.edgeSet := by
    ext e; exact ⟨fun ⟨_, he', heq⟩ ↦ heq ▸ he', fun he ↦ ⟨⟨e, H.edgeSet_subset he⟩, he, rfl⟩⟩
  conv_rhs => rw [← hImg]
  exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm

theorem subgraphColorSet_eq_image (H : G.Subgraph) (χ : G.EdgeLabeling α) :
    subgraphColorSet H χ =
      (χ : G.edgeSet → α) '' {e : G.edgeSet | (e : Sym2 V) ∈ H.edgeSet} := (rfl)

theorem subgraphColorSet_subset_allColorSet (H : G.Subgraph) (χ : G.EdgeLabeling α) :
    subgraphColorSet H χ ⊆ allColorSet G χ := fun _ ⟨e, _, hc⟩ ↦ hc ▸ Set.mem_range_self e

theorem subgraphColorSet_mono {H₁ H₂ : G.Subgraph} (χ : G.EdgeLabeling α)
    (h : H₁.edgeSet ⊆ H₂.edgeSet) : subgraphColorSet H₁ χ ⊆ subgraphColorSet H₂ χ :=
  fun _ ⟨e, he, hc⟩ ↦ ⟨e, h he, hc⟩

theorem subgraphColorSet_mono_le {H₁ H₂ : G.Subgraph} (χ : G.EdgeLabeling α) (h : H₁ ≤ H₂) :
    subgraphColorSet H₁ χ ⊆ subgraphColorSet H₂ χ :=
  subgraphColorSet_mono χ (Subgraph.edgeSet_mono h)

theorem finite_subgraphColorSet [Finite V] (H : G.Subgraph) (χ : G.EdgeLabeling α) :
    (subgraphColorSet H χ).Finite :=
  (finite_allColorSet G χ).subset (subgraphColorSet_subset_allColorSet H χ)

theorem subgraphColorCount_mono [Finite V] {H₁ H₂ : G.Subgraph} (χ : G.EdgeLabeling α)
    (h : H₁.edgeSet ⊆ H₂.edgeSet) : subgraphColorCount H₁ χ ≤ subgraphColorCount H₂ χ :=
  Set.ncard_le_ncard (subgraphColorSet_mono χ h) (finite_subgraphColorSet H₂ χ)

theorem subgraphColorCount_mono_le [Finite V] {H₁ H₂ : G.Subgraph} (χ : G.EdgeLabeling α)
    (h : H₁ ≤ H₂) : subgraphColorCount H₁ χ ≤ subgraphColorCount H₂ χ :=
  subgraphColorCount_mono χ (Subgraph.edgeSet_mono h)

theorem subgraphColorCount_lt_of_ssubset [Finite V] {H₁ H₂ : G.Subgraph} (χ : G.EdgeLabeling α)
    (h : subgraphColorSet H₁ χ ⊂ subgraphColorSet H₂ χ) :
    subgraphColorCount H₁ χ < subgraphColorCount H₂ χ :=
  Set.ncard_lt_ncard h (finite_subgraphColorSet H₂ χ)

@[simp] theorem subgraphColorSet_bot (χ : G.EdgeLabeling α) :
    subgraphColorSet (⊥ : G.Subgraph) χ = ∅ := by ext c; simp

@[simp] theorem subgraphColorCount_bot (χ : G.EdgeLabeling α) :
    subgraphColorCount (⊥ : G.Subgraph) χ = 0 := by simp [subgraphColorCount_def]

@[simp] theorem subgraphColorSet_top (χ : G.EdgeLabeling α) :
    subgraphColorSet (⊤ : G.Subgraph) χ = allColorSet G χ := by
  ext c; simp only [mem_subgraphColorSet_iff, Subgraph.edgeSet_top, Subtype.coe_prop, true_and,
    mem_allColorSet_iff]

@[simp] theorem subgraphColorSet_sup (H₁ H₂ : G.Subgraph) (χ : G.EdgeLabeling α) :
    subgraphColorSet (H₁ ⊔ H₂) χ = subgraphColorSet H₁ χ ∪ subgraphColorSet H₂ χ := by
  ext c; simp only [mem_subgraphColorSet_iff, Subgraph.edgeSet_sup, Set.mem_union]
  exact ⟨fun ⟨e, he, hc⟩ ↦ he.elim (fun h ↦ .inl ⟨e, h, hc⟩) (fun h ↦ .inr ⟨e, h, hc⟩),
    fun hc ↦ hc.elim (fun ⟨e, h, hc'⟩ ↦ ⟨e, .inl h, hc'⟩) (fun ⟨e, h, hc'⟩ ↦ ⟨e, .inr h, hc'⟩)⟩

@[simp] theorem subgraphColorSet_subgraphOfAdj {u v : V} (h : G.Adj u v) (χ : G.EdgeLabeling α) :
    subgraphColorSet (G.subgraphOfAdj h) χ = {χ ⟨s(u, v), h⟩} := by
  ext c; simp only [mem_subgraphColorSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨e, he, hc⟩ ↦ ?_, fun hc ↦ ⟨⟨s(u, v), h⟩, rfl, hc.symm⟩⟩
  have hEq : (e : Sym2 V) = s(u, v) := by
    rcases e with ⟨e, _⟩; induction e using Sym2.ind
    rw [Subgraph.mem_edgeSet, subgraphOfAdj_adj] at he; exact he.symm
  exact hc ▸ congrArg χ (Subtype.ext hEq)

@[simp] theorem isRainbowSubgraph_bot (χ : G.EdgeLabeling α) :
    IsRainbowSubgraph (⊥ : G.Subgraph) χ := fun _ _ h ↦ by simp at h

@[simp] theorem isRainbowSubgraph_subgraphOfAdj {u v : V} (h : G.Adj u v)
    (χ : G.EdgeLabeling α) : IsRainbowSubgraph (G.subgraphOfAdj h) χ := by
  rintro ⟨e₁, _⟩ ⟨e₂, _⟩ he₁ he₂ _; induction e₁ using Sym2.ind; induction e₂ using Sym2.ind
  rw [Subgraph.mem_edgeSet, subgraphOfAdj_adj] at he₁ he₂; exact Subtype.ext (he₁.symm.trans he₂)

/-- The number of distinct colors on `H` is at most `H.edgeSet.ncard`. -/
theorem subgraphColorCount_le_edgeSet_ncard [Finite V] (H : G.Subgraph) (χ : G.EdgeLabeling α) :
    subgraphColorCount H χ ≤ H.edgeSet.ncard := by
  rw [subgraphColorCount_def, subgraphColorSet_eq_image, ← ncard_edgeLiftSet H]
  exact Set.ncard_image_le (Set.toFinite _)

/-- The number of distinct colors on `H` is at most `(allColorSet G χ).ncard`. -/
theorem subgraphColorCount_le_allColorSet_ncard [Finite V] (H : G.Subgraph)
    (χ : G.EdgeLabeling α) : subgraphColorCount H χ ≤ (allColorSet G χ).ncard :=
  Set.ncard_le_ncard (subgraphColorSet_subset_allColorSet H χ) (finite_allColorSet G χ)

/-- On a finite graph, `H` is rainbow iff `subgraphColorCount H χ = H.edgeSet.ncard`. -/
theorem isRainbowSubgraph_iff_colorCount_eq [Finite V] (H : G.Subgraph) (χ : G.EdgeLabeling α) :
    IsRainbowSubgraph H χ ↔ subgraphColorCount H χ = H.edgeSet.ncard := by
  have h := Set.ncard_image_iff (f := (χ : G.edgeSet → α))
    (s := {e : G.edgeSet | (e : Sym2 V) ∈ H.edgeSet}) (Set.toFinite _)
  rw [subgraphColorCount_def, subgraphColorSet_eq_image, ← ncard_edgeLiftSet H, h]
  exact ⟨fun h' e₁ he₁ e₂ he₂ hc ↦ h' he₁ he₂ hc, fun h' e₁ e₂ he₁ he₂ hc ↦ h' he₁ he₂ hc⟩

theorem IsRainbowSubgraph.colorCount_eq [Finite V] {H : G.Subgraph} {χ : G.EdgeLabeling α}
    (h : IsRainbowSubgraph H χ) : subgraphColorCount H χ = H.edgeSet.ncard :=
  (isRainbowSubgraph_iff_colorCount_eq H χ).mp h

theorem IsRainbowSubgraph.mono {H₁ H₂ : G.Subgraph} {χ : G.EdgeLabeling α}
    (h : H₁.edgeSet ⊆ H₂.edgeSet) (h₂ : IsRainbowSubgraph H₂ χ) : IsRainbowSubgraph H₁ χ :=
  fun _ _ he₁ he₂ hc ↦ h₂ (h he₁) (h he₂) hc

/-- Edge-difference bound: replacing `H₂` by `H₁` gains at most `|E(H₁) \ E(H₂)|` colors. -/
theorem subgraphColorCount_le_add_ncard_sdiff [Finite V] (H₁ H₂ : G.Subgraph)
    (χ : G.EdgeLabeling α) :
    subgraphColorCount H₁ χ ≤ subgraphColorCount H₂ χ + (H₁.edgeSet \ H₂.edgeSet).ncard := by
  let S := {e : G.edgeSet | (e : Sym2 V) ∈ H₁.edgeSet ∧ (e : Sym2 V) ∉ H₂.edgeSet}
  have hSub : subgraphColorSet H₁ χ ⊆ subgraphColorSet H₂ χ ∪ (χ : G.edgeSet → α) '' S := by
    rintro c ⟨e, he, hc⟩
    exact by_cases (fun h₂ : (e : Sym2 V) ∈ H₂.edgeSet ↦ .inl ⟨e, h₂, hc⟩)
      (fun h₂ ↦ .inr ⟨e, ⟨he, h₂⟩, hc⟩)
  have hImg : Subtype.val '' S = H₁.edgeSet \ H₂.edgeSet := by
    ext e; exact ⟨fun ⟨_, h, heq⟩ ↦ heq ▸ h, fun h ↦ ⟨⟨e, H₁.edgeSet_subset h.1⟩, h, rfl⟩⟩
  have hS : S.ncard = (H₁.edgeSet \ H₂.edgeSet).ncard := by
    rw [← hImg, Set.ncard_image_of_injective _ Subtype.val_injective]
  calc subgraphColorCount H₁ χ
    _ ≤ (subgraphColorSet H₂ χ ∪ (χ : G.edgeSet → α) '' S).ncard :=
        Set.ncard_le_ncard hSub ((finite_subgraphColorSet H₂ χ).union ((Set.toFinite S).image _))
    _ ≤ (subgraphColorSet H₂ χ).ncard + ((χ : G.edgeSet → α) '' S).ncard := Set.ncard_union_le _ _
    _ ≤ subgraphColorCount H₂ χ + (H₁.edgeSet \ H₂.edgeSet).ncard := by
        rw [← hS]; exact Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite S)) _

/-- Color-difference decomposition when `H₁.edgeSet ⊆ H₂.edgeSet`. -/
theorem subgraphColorCount_sdiff_add [Finite V] {H₁ H₂ : G.Subgraph}
    (h : H₁.edgeSet ⊆ H₂.edgeSet) (χ : G.EdgeLabeling α) :
    (subgraphColorSet H₂ χ \ subgraphColorSet H₁ χ).ncard + subgraphColorCount H₁ χ =
      subgraphColorCount H₂ χ :=
  Set.ncard_sdiff_add_ncard_of_subset (subgraphColorSet_mono χ h) (finite_subgraphColorSet H₂ χ)

end SubgraphColorSet

section WalkColorSet
variable {V α : Type*} {G : SimpleGraph V}

/-- The set of colors appearing on edges of a walk `p : G.Walk u v` under `χ`. -/
def walkColorSet {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) : Set α :=
  {c | ∃ e ∈ p.edgeList, χ e = c}

lemma walkColorSet_def {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) :
    walkColorSet p χ = {c | ∃ e ∈ p.edgeList, χ e = c} := (rfl)

@[simp, grind =]
theorem mem_walkColorSet_iff {u v : V} {p : G.Walk u v} {χ : G.EdgeLabeling α} {c : α} :
    c ∈ walkColorSet p χ ↔ ∃ e ∈ p.edgeList, χ e = c := Iff.rfl

theorem mem_walkColorSet_iff_mem_edges {u v : V} {p : G.Walk u v} {χ : G.EdgeLabeling α}
    {c : α} : c ∈ walkColorSet p χ ↔ ∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ χ e = c := by
  simp_rw [mem_walkColorSet_iff, Walk.mem_edgeList_iff]

/-- The number of distinct colors appearing on edges of `p` under `χ`. -/
noncomputable def walkColorCount {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) : ℕ :=
  (walkColorSet p χ).ncard

lemma walkColorCount_def {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) :
    walkColorCount p χ = (walkColorSet p χ).ncard := (rfl)

@[simp] theorem walkColorSet_nil {u : V} (χ : G.EdgeLabeling α) :
    walkColorSet (Walk.nil : G.Walk u u) χ = ∅ := by ext c; simp

@[simp] theorem walkColorCount_nil {u : V} (χ : G.EdgeLabeling α) :
    walkColorCount (Walk.nil : G.Walk u u) χ = 0 := by simp [walkColorCount_def]

@[simp] theorem walkColorSet_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w)
    (χ : G.EdgeLabeling α) :
    walkColorSet (Walk.cons h p) χ = insert (χ ⟨s(u, v), h⟩) (walkColorSet p χ) := by
  ext c; simp only [mem_walkColorSet_iff, Walk.edgeList_cons, List.mem_cons, Set.mem_insert_iff]
  exact ⟨fun ⟨e, he, hc⟩ ↦ he.elim (fun h' ↦ .inl (hc ▸ congrArg χ h')) (fun h' ↦ .inr ⟨e, h', hc⟩),
    fun hc ↦ hc.elim (fun h' ↦ ⟨⟨s(u, v), h⟩, .inl rfl, h'.symm⟩)
      (fun ⟨e, h', hc'⟩ ↦ ⟨e, .inr h', hc'⟩)⟩

@[simp] theorem walkColorSet_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (χ : G.EdgeLabeling α) :
    walkColorSet (p.append q) χ = walkColorSet p χ ∪ walkColorSet q χ := by
  ext c; simp only [mem_walkColorSet_iff, Walk.edgeList_append, List.mem_append, Set.mem_union]
  exact ⟨fun ⟨e, he, hc⟩ ↦ he.elim (fun h ↦ .inl ⟨e, h, hc⟩) (fun h ↦ .inr ⟨e, h, hc⟩),
    fun hc ↦ hc.elim (fun ⟨e, h, hc'⟩ ↦ ⟨e, .inl h, hc'⟩) (fun ⟨e, h, hc'⟩ ↦ ⟨e, .inr h, hc'⟩)⟩

@[simp] theorem walkColorSet_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w)
    (χ : G.EdgeLabeling α) :
    walkColorSet (p.concat h) χ = insert (χ ⟨s(v, w), h⟩) (walkColorSet p χ) := by
  ext c; simp only [mem_walkColorSet_iff, Walk.edgeList_concat, List.concat_eq_append,
    List.mem_append, List.mem_singleton, Set.mem_insert_iff]
  exact ⟨fun ⟨e, he, hc⟩ ↦ he.elim (fun h' ↦ .inr ⟨e, h', hc⟩) (fun h' ↦ .inl (hc ▸ congrArg χ h')),
    fun hc ↦ hc.elim (fun h' ↦ ⟨⟨s(v, w), h⟩, .inr rfl, h'.symm⟩)
      (fun ⟨e, h', hc'⟩ ↦ ⟨e, .inl h', hc'⟩)⟩

@[simp] theorem walkColorSet_reverse {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) :
    walkColorSet p.reverse χ = walkColorSet p χ := by ext c; simp

@[simp] theorem walkColorCount_reverse {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) :
    walkColorCount p.reverse χ = walkColorCount p χ := by simp [walkColorCount_def]

@[simp] theorem walkColorSet_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v')
    (χ : G.EdgeLabeling α) : walkColorSet (p.copy hu hv) χ = walkColorSet p χ := by
  subst_vars; rfl

@[simp] theorem walkColorCount_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v')
    (χ : G.EdgeLabeling α) : walkColorCount (p.copy hu hv) χ = walkColorCount p χ := by
  subst_vars; rfl

/-- The color set of any walk is finite (without assuming `V` is finite). -/
theorem finite_walkColorSet {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) :
    (walkColorSet p χ).Finite := by
  have hEq : walkColorSet p χ = (χ : G.edgeSet → α) '' {e | e ∈ p.edgeList} := rfl
  rw [hEq]; exact (List.finite_toSet p.edgeList).image _

theorem walkColorSet_subset_allColorSet {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) :
    walkColorSet p χ ⊆ allColorSet G χ := fun _ ⟨e, _, hc⟩ ↦ hc ▸ Set.mem_range_self e

@[simp] theorem subgraphColorSet_toSubgraph_eq {u v : V} (p : G.Walk u v)
    (χ : G.EdgeLabeling α) : subgraphColorSet p.toSubgraph χ = walkColorSet p χ := by
  ext c; simp only [mem_subgraphColorSet_iff, Walk.mem_edges_toSubgraph,
    mem_walkColorSet_iff_mem_edges]

@[simp] theorem subgraphColorCount_toSubgraph_eq {u v : V} (p : G.Walk u v)
    (χ : G.EdgeLabeling α) : subgraphColorCount p.toSubgraph χ = walkColorCount p χ := by
  simp [subgraphColorCount_def, walkColorCount_def]

/-- A walk is rainbow under `χ` iff its distinct color count equals its length. -/
theorem isRainbow_iff_walkColorCount_eq_length {u v : V} (p : G.Walk u v)
    (χ : G.EdgeLabeling α) : p.IsRainbow χ ↔ walkColorCount p χ = p.length := by
  classical
  have hSet : walkColorSet p χ = ↑((p.edgeList.map (χ ·)).toFinset) := by
    ext c; simp [mem_walkColorSet_iff]
  have hCard : walkColorCount p χ = (p.edgeList.map (χ ·)).toFinset.card := by
    rw [walkColorCount_def, hSet, Set.ncard_coe_finset]
  rw [hCard, Walk.isRainbow_iff, ← Walk.length_edgeList p, ← List.length_map (χ ·),
    ← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
  rfl

/-- The number of distinct colors on a walk is at most its length. -/
theorem walkColorCount_le_length {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) :
    walkColorCount p χ ≤ p.length := by
  classical
  have hSet : walkColorSet p χ = ↑((p.edgeList.map (χ ·)).toFinset) := by
    ext c; simp [mem_walkColorSet_iff]
  rw [walkColorCount_def, hSet, Set.ncard_coe_finset]
  exact (List.toFinset_card_le _).trans_eq (by simp)

theorem subgraphColorSet_subset_walk (H : G.Subgraph) {u v : V} (p : G.Walk u v)
    (χ : G.EdgeLabeling α) (h : ∀ e ∈ H.edgeSet, e ∈ p.edges) :
    subgraphColorSet H χ ⊆ walkColorSet p χ := fun _ hc ↦ by
  obtain ⟨e, he, hc'⟩ := mem_subgraphColorSet_iff.mp hc
  exact mem_walkColorSet_iff_mem_edges.mpr ⟨e, h e he, hc'⟩

/-- If every edge of `H` lies in `p.edges`, then `subgraphColorCount H χ ≤ walkColorCount p χ`. -/
theorem subgraphColorCount_le_walk (H : G.Subgraph) {u v : V} (p : G.Walk u v)
    (χ : G.EdgeLabeling α) (h : ∀ e ∈ H.edgeSet, e ∈ p.edges) :
    subgraphColorCount H χ ≤ walkColorCount p χ :=
  Set.ncard_le_ncard (subgraphColorSet_subset_walk H p χ h) (finite_walkColorSet p χ)

end WalkColorSet

/-! ### 2. Colored Neighborhoods -/

section ColoredNeighbors
variable {V α : Type*} (G : SimpleGraph V) (χ : G.EdgeLabeling α)

/-- The set `N_S(v)` of neighbors `u` of `v` whose edge `s(v, u)` has color in `S`. -/
def coloredNeighbors (S : Set α) (v : V) : Set V :=
  {u : V | ∃ h : G.Adj v u, χ ⟨s(v, u), h⟩ ∈ S}

lemma coloredNeighbors_def (S : Set α) (v : V) :
    coloredNeighbors G χ S v = {u : V | ∃ h : G.Adj v u, χ ⟨s(v, u), h⟩ ∈ S} := (rfl)

@[simp, grind =]
theorem mem_coloredNeighbors_iff {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    {S : Set α} {v u : V} :
    u ∈ coloredNeighbors G χ S v ↔ ∃ h : G.Adj v u, χ ⟨s(v, u), h⟩ ∈ S := Iff.rfl

/-- The set `N_S(v, U)` of `S`-colored neighbors of `v` lying in `U`. -/
def coloredNeighborsIn (S : Set α) (v : V) (U : Set V) : Set V :=
  coloredNeighbors G χ S v ∩ U

lemma coloredNeighborsIn_def (S : Set α) (v : V) (U : Set V) :
    coloredNeighborsIn G χ S v U = coloredNeighbors G χ S v ∩ U := (rfl)

@[simp, grind =]
theorem mem_coloredNeighborsIn_iff {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    {S : Set α} {v : V} {U : Set V} {u : V} :
    u ∈ coloredNeighborsIn G χ S v U ↔ u ∈ coloredNeighbors G χ S v ∧ u ∈ U := Iff.rfl

@[simp] theorem coloredNeighbors_empty (v : V) : coloredNeighbors G χ ∅ v = ∅ := by ext u; simp

@[simp] theorem coloredNeighborsIn_empty_left (v : V) (U : Set V) :
    coloredNeighborsIn G χ ∅ v U = ∅ := by ext u; simp

@[simp] theorem coloredNeighborsIn_empty_right (S : Set α) (v : V) :
    coloredNeighborsIn G χ S v ∅ = ∅ := by ext u; simp

@[simp] theorem coloredNeighborsIn_univ (S : Set α) (v : V) :
    coloredNeighborsIn G χ S v Set.univ = coloredNeighbors G χ S v := by ext u; simp

theorem coloredNeighbors_mono {S₁ S₂ : Set α} (h : S₁ ⊆ S₂) (v : V) :
    coloredNeighbors G χ S₁ v ⊆ coloredNeighbors G χ S₂ v := fun _ ⟨hadj, hc⟩ ↦ ⟨hadj, h hc⟩

theorem coloredNeighborsIn_mono {S₁ S₂ : Set α} {U₁ U₂ : Set V} (hS : S₁ ⊆ S₂) (hU : U₁ ⊆ U₂)
    (v : V) : coloredNeighborsIn G χ S₁ v U₁ ⊆ coloredNeighborsIn G χ S₂ v U₂ :=
  fun _ ⟨h₁, h₂⟩ ↦ ⟨coloredNeighbors_mono G χ hS v h₁, hU h₂⟩

theorem coloredNeighbors_subset_neighborSet (S : Set α) (v : V) :
    coloredNeighbors G χ S v ⊆ G.neighborSet v := fun _ ⟨h, _⟩ ↦ h

theorem coloredNeighborsIn_subset_coloredNeighbors (S : Set α) (v : V) (U : Set V) :
    coloredNeighborsIn G χ S v U ⊆ coloredNeighbors G χ S v := Set.inter_subset_left

theorem coloredNeighborsIn_subset_right (S : Set α) (v : V) (U : Set V) :
    coloredNeighborsIn G χ S v U ⊆ U := Set.inter_subset_right

theorem coloredNeighborsIn_subset_neighborSet (S : Set α) (v : V) (U : Set V) :
    coloredNeighborsIn G χ S v U ⊆ G.neighborSet v :=
  (coloredNeighborsIn_subset_coloredNeighbors G χ S v U).trans
    (coloredNeighbors_subset_neighborSet G χ S v)

@[simp] theorem coloredNeighbors_allColorSet (v : V) :
    coloredNeighbors G χ (allColorSet G χ) v = G.neighborSet v := by
  ext u; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, mem_allColorSet_of_adj G χ h⟩⟩

theorem disjoint_coloredNeighbors {S₁ S₂ : Set α} (h : Disjoint S₁ S₂) (v : V) :
    Disjoint (coloredNeighbors G χ S₁ v) (coloredNeighbors G χ S₂ v) :=
  Set.disjoint_left.mpr fun _ ⟨_, hc₁⟩ ⟨_, hc₂⟩ ↦ Set.disjoint_left.mp h hc₁ hc₂

theorem disjoint_coloredNeighborsIn {S₁ S₂ : Set α} (h : Disjoint S₁ S₂) (v : V) (U : Set V) :
    Disjoint (coloredNeighborsIn G χ S₁ v U) (coloredNeighborsIn G χ S₂ v U) :=
  (disjoint_coloredNeighbors G χ h v).mono Set.inter_subset_left Set.inter_subset_left

@[simp] theorem coloredNeighbors_union (S₁ S₂ : Set α) (v : V) :
    coloredNeighbors G χ (S₁ ∪ S₂) v =
      coloredNeighbors G χ S₁ v ∪ coloredNeighbors G χ S₂ v := by
  ext u; simp only [mem_coloredNeighbors_iff, Set.mem_union]
  exact ⟨fun ⟨h, hc⟩ ↦ hc.elim (fun h₁ ↦ .inl ⟨h, h₁⟩) (fun h₂ ↦ .inr ⟨h, h₂⟩),
    fun hu ↦ hu.elim (fun ⟨h, h₁⟩ ↦ ⟨h, .inl h₁⟩) (fun ⟨h, h₂⟩ ↦ ⟨h, .inr h₂⟩)⟩

@[simp] theorem coloredNeighbors_inter (S₁ S₂ : Set α) (v : V) :
    coloredNeighbors G χ (S₁ ∩ S₂) v =
      coloredNeighbors G χ S₁ v ∩ coloredNeighbors G χ S₂ v := by
  ext u; simp only [mem_coloredNeighbors_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨h, h₁, h₂⟩ ↦ ⟨⟨h, h₁⟩, ⟨h, h₂⟩⟩, fun ⟨⟨h, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨h, h₁, h₂⟩⟩

@[simp] theorem coloredNeighbors_sdiff (S₁ S₂ : Set α) (v : V) :
    coloredNeighbors G χ (S₁ \ S₂) v =
      coloredNeighbors G χ S₁ v \ coloredNeighbors G χ S₂ v := by
  ext u; simp only [mem_coloredNeighbors_iff, Set.mem_sdiff]
  exact ⟨fun ⟨h, h₁, h₂⟩ ↦ ⟨⟨h, h₁⟩, fun ⟨_, h₃⟩ ↦ h₂ h₃⟩,
    fun ⟨⟨h, h₁⟩, hn⟩ ↦ ⟨h, h₁, fun h₂ ↦ hn ⟨h, h₂⟩⟩⟩

theorem coloredNeighborsIn_union_left (S₁ S₂ : Set α) (v : V) (U : Set V) :
    coloredNeighborsIn G χ (S₁ ∪ S₂) v U =
      coloredNeighborsIn G χ S₁ v U ∪ coloredNeighborsIn G χ S₂ v U := by
  ext u; simp only [mem_coloredNeighborsIn_iff, coloredNeighbors_union, Set.mem_union]; tauto

theorem coloredNeighborsIn_sdiff_left (S₁ S₂ : Set α) (v : V) (U : Set V) :
    coloredNeighborsIn G χ (S₁ \ S₂) v U =
      coloredNeighborsIn G χ S₁ v U \ coloredNeighborsIn G χ S₂ v U := by
  ext u; simp only [mem_coloredNeighborsIn_iff, coloredNeighbors_sdiff, Set.mem_sdiff]; tauto

theorem finite_coloredNeighbors [Finite V] (S : Set α) (v : V) :
    (coloredNeighbors G χ S v).Finite := Set.toFinite _

theorem finite_coloredNeighborsIn [Finite V] (S : Set α) (v : V) (U : Set V) :
    (coloredNeighborsIn G χ S v U).Finite := Set.toFinite _

/-- Partition identity for neighbors of `v` by membership of edge colors in `S`. -/
theorem ncard_neighborSet_eq_coloredNeighbors_add [Finite V] (S : Set α) (v : V) :
    (G.neighborSet v).ncard =
      (coloredNeighbors G χ S v).ncard +
        (coloredNeighbors G χ (allColorSet G χ \ S) v).ncard := by
  have hUnion : G.neighborSet v =
      coloredNeighbors G χ S v ∪ coloredNeighbors G χ (allColorSet G χ \ S) v := by
    ext u; simp only [mem_neighborSet, Set.mem_union, mem_coloredNeighbors_iff, Set.mem_sdiff]
    refine ⟨fun h ↦ by_cases (fun hc : χ ⟨s(v, u), h⟩ ∈ S ↦ .inl ⟨h, hc⟩)
      (fun hc ↦ .inr ⟨h, mem_allColorSet_of_adj G χ h, hc⟩),
      fun hu ↦ hu.elim (fun ⟨h, _⟩ ↦ h) (fun ⟨h, _⟩ ↦ h)⟩
  rw [hUnion, Set.ncard_union_eq (disjoint_coloredNeighbors G χ disjoint_sdiff_self_right v)
    (finite_coloredNeighbors G χ S v) (finite_coloredNeighbors G χ (allColorSet G χ \ S) v)]

end ColoredNeighbors

section ProperColoredNeighbors
variable {V α : Type*} {G : SimpleGraph V} {χ : G.EdgeLabeling α}

/-- Under a proper edge coloring, incident edges at `v` receive distinct colors. -/
theorem inj_coloredNeighbors (hχ : G.IsProperEdgeColoring χ) (v : V) :
    ∀ ⦃u₁ u₂ : V⦄ (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂),
      χ ⟨s(v, u₁), h₁⟩ = χ ⟨s(v, u₂), h₂⟩ → u₁ = u₂ :=
  (isProperEdgeColoring_iff_forall_adj.mp hχ) v

private lemma finite_coloredNeighbors_of_finite (hχ : G.IsProperEdgeColoring χ) {S : Set α}
    (hS : S.Finite) (v : V) : (coloredNeighbors G χ S v).Finite := by
  by_contra hInf
  have hEnc := (ENat.card_le_card_of_injective
    (f := fun u : coloredNeighbors G χ S v ↦
      (⟨χ ⟨s(v, u.1), (mem_coloredNeighbors_iff.mp u.2).1⟩,
        (mem_coloredNeighbors_iff.mp u.2).2⟩ : S))
    (fun ⟨_, hu₁⟩ ⟨_, hu₂⟩ heq ↦ by
      obtain ⟨h₁, _⟩ := mem_coloredNeighbors_iff.mp hu₁
      obtain ⟨h₂, _⟩ := mem_coloredNeighbors_iff.mp hu₂
      exact Subtype.ext (inj_coloredNeighbors hχ v h₁ h₂ (congrArg Subtype.val heq)))).trans_lt
    (by rw [ENat.card_coe_set_eq]; exact hS.encard_lt_top)
  rw [ENat.card_coe_set_eq, Set.encard_lt_top_iff] at hEnc; exact hInf hEnc

/-- Under a proper edge coloring, `(coloredNeighbors G χ S v).ncard ≤ S.ncard` for finite `S`. -/
theorem ncard_coloredNeighbors_le (hχ : G.IsProperEdgeColoring χ) {S : Set α} (hS : S.Finite)
    (v : V) : (coloredNeighbors G χ S v).ncard ≤ S.ncard := by
  have hEnc : (coloredNeighbors G χ S v).encard ≤ S.encard := by
    rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
    exact ENat.card_le_card_of_injective
      (f := fun u : coloredNeighbors G χ S v ↦
        (⟨χ ⟨s(v, u.1), (mem_coloredNeighbors_iff.mp u.2).1⟩,
          (mem_coloredNeighbors_iff.mp u.2).2⟩ : S))
      fun ⟨_, hu₁⟩ ⟨_, hu₂⟩ heq ↦ by
        obtain ⟨h₁, _⟩ := mem_coloredNeighbors_iff.mp hu₁
        obtain ⟨h₂, _⟩ := mem_coloredNeighbors_iff.mp hu₂
        exact Subtype.ext (inj_coloredNeighbors hχ v h₁ h₂ (congrArg Subtype.val heq))
  rw [← Nat.cast_le (α := ℕ∞), hS.cast_ncard_eq,
    (finite_coloredNeighbors_of_finite hχ hS v).cast_ncard_eq]; exact hEnc

/-- Under a proper edge coloring, `(coloredNeighborsIn G χ S v U).ncard ≤ S.ncard` for finite
`S`. -/
theorem ncard_coloredNeighborsIn_le (hχ : G.IsProperEdgeColoring χ) {S : Set α} (hS : S.Finite)
    (v : V) (U : Set V) : (coloredNeighborsIn G χ S v U).ncard ≤ S.ncard :=
  (Set.ncard_le_ncard (coloredNeighborsIn_subset_coloredNeighbors G χ S v U)
    (finite_coloredNeighbors_of_finite hχ hS v)).trans (ncard_coloredNeighbors_le hχ hS v)

/-- Degree-deficit lower bound `|N(v)| + |S ∩ B| ≤ |N_S(v)| + |B|` when `C \ B ⊆ S`. -/
theorem ncard_neighborSet_add_inter_le [Finite V] (hχ : G.IsProperEdgeColoring χ) {S B : Set α}
    (hB : B.Finite) (hCS : allColorSet G χ \ B ⊆ S) (v : V) :
    (G.neighborSet v).ncard + (S ∩ B).ncard ≤ (coloredNeighbors G χ S v).ncard + B.ncard := by
  have hFin₁ : (allColorSet G χ \ S).Finite := (finite_allColorSet G χ).sdiff
  have hSub : (allColorSet G χ \ S) ∪ (S ∩ B) ⊆ B := by
    rintro c (⟨hcC, hcS⟩ | ⟨_, hcB⟩)
    · by_contra hcB; exact hcS (hCS ⟨hcC, hcB⟩)
    · exact hcB
  have hDisj : Disjoint (allColorSet G χ \ S) (S ∩ B) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.1
  have hBnd : (allColorSet G χ \ S).ncard + (S ∩ B).ncard ≤ B.ncard := by
    rw [← Set.ncard_union_eq hDisj hFin₁ (hB.subset Set.inter_subset_right)]
    exact Set.ncard_le_ncard hSub hB
  have hCol := ncard_coloredNeighbors_le hχ hFin₁ v
  have hPart := ncard_neighborSet_eq_coloredNeighbors_add G χ S v; omega

/-- Degree-deficit lower bound `|N(v)| + |S \ (C \ B)| ≤ |N_S(v)| + |B|` when
`C \ B ⊆ S ⊆ C`. -/
theorem ncard_neighborSet_add_sdiff_le [Finite V] (hχ : G.IsProperEdgeColoring χ) {S B : Set α}
    (hB : B.Finite) (hCS : allColorSet G χ \ B ⊆ S) (hSC : S ⊆ allColorSet G χ) (v : V) :
    (G.neighborSet v).ncard + (S \ (allColorSet G χ \ B)).ncard ≤
      (coloredNeighbors G χ S v).ncard + B.ncard := by
  have hEq : S \ (allColorSet G χ \ B) = S ∩ B := by
    ext c; simp only [Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨fun ⟨hcS, hcNot⟩ ↦ ⟨hcS, by_contra fun hcB ↦ hcNot ⟨hSC hcS, hcB⟩⟩,
      fun ⟨hcS, hcB⟩ ↦ ⟨hcS, fun ⟨_, hcNot⟩ ↦ hcNot hcB⟩⟩
  rw [hEq]; exact ncard_neighborSet_add_inter_le hχ hB hCS v

/-- Finite color exclusion bound for `coloredNeighbors`. -/
theorem ncard_coloredNeighbors_le_sdiff_add [Finite V] (hχ : G.IsProperEdgeColoring χ) (S : Set α)
    {T : Set α} (hT : T.Finite) (v : V) :
    (coloredNeighbors G χ S v).ncard ≤ (coloredNeighbors G χ (S \ T) v).ncard + T.ncard := by
  have hSub : coloredNeighbors G χ S v ⊆
      coloredNeighbors G χ (S \ T) v ∪ coloredNeighbors G χ T v := by
    rintro u hu
    obtain ⟨h, hc⟩ := mem_coloredNeighbors_iff.mp hu
    exact by_cases (fun hcT : χ ⟨s(v, u), h⟩ ∈ T ↦ .inr ⟨h, hcT⟩) (fun hcT ↦ .inl ⟨h, hc, hcT⟩)
  exact ((Set.ncard_le_ncard hSub ((finite_coloredNeighbors G χ (S \ T) v).union
    (finite_coloredNeighbors G χ T v))).trans (Set.ncard_union_le _ _)).trans
    (Nat.add_le_add_left (ncard_coloredNeighbors_le hχ hT v) _)

theorem ncard_coloredNeighbors_le_sdiff_singleton_add_one [Finite V]
    (hχ : G.IsProperEdgeColoring χ) (S : Set α) (c : α) (v : V) :
    (coloredNeighbors G χ S v).ncard ≤ (coloredNeighbors G χ (S \ {c}) v).ncard + 1 := by
  simpa using ncard_coloredNeighbors_le_sdiff_add hχ S (Set.finite_singleton c) v

/-- Finite color exclusion bound for `coloredNeighborsIn`. -/
theorem ncard_coloredNeighborsIn_le_sdiff_add [Finite V] (hχ : G.IsProperEdgeColoring χ)
    (S : Set α) {T : Set α} (hT : T.Finite) (v : V) (U : Set V) :
    (coloredNeighborsIn G χ S v U).ncard ≤
      (coloredNeighborsIn G χ (S \ T) v U).ncard + T.ncard := by
  have hSub : coloredNeighborsIn G χ S v U ⊆
      coloredNeighborsIn G χ (S \ T) v U ∪ coloredNeighborsIn G χ T v U := by
    rintro u hu
    obtain ⟨huN, huU⟩ := mem_coloredNeighborsIn_iff.mp hu
    obtain ⟨h, hc⟩ := mem_coloredNeighbors_iff.mp huN
    exact by_cases (fun hcT : χ ⟨s(v, u), h⟩ ∈ T ↦ .inr ⟨⟨h, hcT⟩, huU⟩)
      (fun hcT ↦ .inl ⟨⟨h, hc, hcT⟩, huU⟩)
  exact ((Set.ncard_le_ncard hSub ((finite_coloredNeighborsIn G χ (S \ T) v U).union
    (finite_coloredNeighborsIn G χ T v U))).trans (Set.ncard_union_le _ _)).trans
    (Nat.add_le_add_left (ncard_coloredNeighborsIn_le hχ hT v U) _)

theorem ncard_coloredNeighborsIn_le_sdiff_singleton_add_one [Finite V]
    (hχ : G.IsProperEdgeColoring χ) (S : Set α) (c : α) (v : V) (U : Set V) :
    (coloredNeighborsIn G χ S v U).ncard ≤
      (coloredNeighborsIn G χ (S \ {c}) v U).ncard + 1 := by
  simpa using ncard_coloredNeighborsIn_le_sdiff_add hχ S (Set.finite_singleton c) v U

end ProperColoredNeighbors

section Benchmarks

/-- Rainbow and non-rainbow color-count sanity checks on `pathGraph 4`. -/
theorem pathGraph_four_rainbow_and_twoColor_check :
    let G := pathGraph 4
    let χ₁ : G.EdgeLabeling (Sym2 (Fin 4)) := fun e ↦ e.1
    let χ₂ : G.EdgeLabeling Bool := fun _ ↦ false
    IsRainbowSubgraph (⊤ : G.Subgraph) χ₁ ∧ ¬ IsRainbowSubgraph (⊤ : G.Subgraph) χ₂ := by
  intro G χ₁ χ₂
  refine ⟨fun _ _ _ _ hc ↦ Subtype.ext hc, fun h ↦ ?_⟩
  have he₁ : s((0 : Fin 4), 1) ∈ G.edgeSet := by simp [G, pathGraph_adj]
  have he₂ : s((1 : Fin 4), 2) ∈ G.edgeSet := by simp [G, pathGraph_adj]
  have hEq : (⟨s((0 : Fin 4), 1), he₁⟩ : G.edgeSet) = ⟨s((1 : Fin 4), 2), he₂⟩ :=
    h (Subgraph.mem_edgeSet.mpr (by simp [G, pathGraph_adj]))
      (Subgraph.mem_edgeSet.mpr (by simp [G, pathGraph_adj])) rfl
  have hSym := congrArg Subtype.val hEq
  rw [Sym2.eq_iff] at hSym
  rcases hSym with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)

end Benchmarks

end Papers.arxiv_2602_23801
