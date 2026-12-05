module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Girth
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma

/-!
# Core Hypergraph Definitions for Polychromatic Colorings and Heavy Restricted Subhypergraphs

This module formalizes the foundational definitions from the introduction of
*"Note on polychromatic coloring of hereditary hypergraph families II"* (`arXiv:2604.24412v1`) on
top of Mathlib's `Hypergraph V` and the hypergraph coloring APIs from `PaperLib`:

1. **`h`-heavy hypergraphs (`IsHeavy`)**: all hyperedges have extended cardinality at least `h`,
   guarding infinite hyperedges against `Set.ncard = 0`.
2. **Trace hypergraph (`trace`)**: `trace H X` has vertex set `V(H) ∩ X` and hyperedge set
   `{e ∩ X | e ∈ E(H)}` (including `∅` if some `e ∈ E(H)` is disjoint from `X`), together with
   its bridge to `Hypergraph.trace` when `1 ≤ h` and `IsHeavy (trace H X) h`.
3. **Restricted subhypergraphs (`IsRestrictedSubhypergraph`)** and **`h`-heavy part (`heavyPart`)**:
   subhypergraphs of traces, transitivity, and the reduction from arbitrary `h`-heavy restricted
   subhypergraphs to `heavyPart (trace H X) h`.
4. **Polychromatic `k`-colorings (`IsPolychromaticColoring`, `IsPolychromaticColorable`)**:
   vertex `Fin k`-colorings hitting every color on every edge, with exact equivalences at `k = 2`
   to `Hypergraph.IsTwoColorable` and `Hypergraph.HasPropertyB`.

## Main declarations

- `Papers.arxiv_2604_24412.IsHeavy`, `isHeavy_def`, `isHeavy_iff`, `IsHeavy.mono`,
  `isHeavy_of_isUniform`, `isHeavy_iff_forall_ncard_of_finite`.
- `Papers.arxiv_2604_24412.trace`, `trace_vertexSet`, `trace_edgeSet`,
  `mem_trace_edgeSet_iff`, `trace_inter_vertexSet`, `trace_eq_horizonTrace_of_isHeavy`.
- `Papers.arxiv_2604_24412.IsRestrictedSubhypergraph`, `isRestrictedSubhypergraph_def`,
  `isRestrictedSubhypergraph_iff`, `heavyPart`, `isHeavy_heavyPart`,
  `exists_isSubhypergraph_heavyPart_of_isRestrictedSubhypergraph`.
- `Papers.arxiv_2604_24412.IsPolychromaticColoring`,
  `Papers.arxiv_2604_24412.IsPolychromaticColorable`,
  `isPolychromaticColorable_iff_subtype`,
  `isPolychromaticColorable_two_iff_isTwoColorable`,
  `isPolychromaticColorable_two_iff_hasPropertyB`.

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex` (Introduction):
  `IsHeavy`, `trace`, `IsRestrictedSubhypergraph`, `IsPolychromaticColoring`,
  `IsPolychromaticColorable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_24412

open Hypergraph

section Heavy

variable {V : Type*}

/-- A hypergraph `H` is *`h`-heavy* if every hyperedge `e ∈ E(H)` has extended cardinality
at least `(h : ℕ∞)`. Using `Set.encard` ensures infinite edges are treated as having size
`⊤ ≥ h` rather than the `0` value returned by `Set.ncard` on infinite sets. -/
def IsHeavy (H : Hypergraph V) (h : ℕ) : Prop :=
  ∀ e ∈ E(H), (h : ℕ∞) ≤ e.encard

/-- Definitional unfolding of `IsHeavy`. -/
lemma isHeavy_def (H : Hypergraph V) (h : ℕ) :
    IsHeavy H h ↔ ∀ e ∈ E(H), (h : ℕ∞) ≤ e.encard := Iff.rfl

/-- Characterization of `IsHeavy`. -/
@[simp, grind =]
theorem isHeavy_iff {H : Hypergraph V} {h : ℕ} :
    IsHeavy H h ↔ ∀ e ∈ E(H), (h : ℕ∞) ≤ e.encard := Iff.rfl

/-- Every hypergraph is `0`-heavy. -/
theorem isHeavy_zero (H : Hypergraph V) : IsHeavy H 0 := by
  simp [isHeavy_def]

/-- The empty hypergraph `⊥` is `h`-heavy for every `h : ℕ`. -/
theorem bot_isHeavy (h : ℕ) : IsHeavy (⊥ : Hypergraph V) h := by
  simp [isHeavy_def]

/-- If `h₁ ≤ h₂` and `H` is `h₂`-heavy, then `H` is `h₁`-heavy. -/
theorem IsHeavy.mono {H : Hypergraph V} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (hh : IsHeavy H h₂) :
    IsHeavy H h₁ :=
  fun e he ↦ le_trans (Nat.cast_le.mpr hle) (hh e he)

/-- Any subhypergraph of an `h`-heavy hypergraph is `h`-heavy. -/
theorem IsHeavy.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {h : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (hh : IsHeavy H₂ h) : IsHeavy H₁ h :=
  fun e he ↦ hh e (hsub.2 he)

/-- Every `h`-heavy hypergraph with `1 ≤ h` has nonempty hyperedges. -/
theorem IsHeavy.hasNonemptyEdges {H : Hypergraph V} {h : ℕ} (hh : IsHeavy H h) (hr : 1 ≤ h) :
    H.HasNonemptyEdges := by
  intro e he
  have h1 : (1 : ℕ∞) ≤ e.encard := le_trans (Nat.cast_le.mpr hr) (hh e he)
  exact Set.encard_pos.mp (lt_of_lt_of_le (by decide) h1)

/-- Every `m`-uniform hypergraph with `h ≤ m` is `h`-heavy. -/
theorem isHeavy_of_isUniform {H : Hypergraph V} {h m : ℕ} (hu : H.IsUniform m) (hm : h ≤ m) :
    IsHeavy H h := by
  intro e he
  have hfin := hu.finite_of_mem he
  rw [← hfin.cast_ncard_eq, hu.ncard_eq he]
  exact Nat.cast_le.mpr hm

/-- When every hyperedge of `H` is finite, `IsHeavy H h` holds if and only if every hyperedge
`e ∈ E(H)` has `h ≤ e.ncard`. -/
theorem isHeavy_iff_forall_ncard_of_finite {H : Hypergraph V} {h : ℕ}
    (hfin : ∀ e ∈ E(H), e.Finite) :
    IsHeavy H h ↔ ∀ e ∈ E(H), h ≤ e.ncard := by
  refine forall₂_congr fun e he ↦ ?_
  rw [← (hfin e he).cast_ncard_eq, Nat.cast_le]

end Heavy

section Trace

variable {V : Type*}

/-- The *trace* `trace H X` of a hypergraph `H` on a set `X : Set V`: vertex set `V(H) ∩ X`
and hyperedge set `{e ∩ X | e ∈ E(H)}` (preserving empty intersections if any edge is disjoint
from `X`). When `X ⊆ V(H)`, the vertex set is `X` itself. -/
def trace (H : Hypergraph V) (X : Set V) : Hypergraph V where
  vertexSet := V(H) ∩ X
  edgeSet := (· ∩ X) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩
    exact Set.inter_subset_inter_left X (H.subset_vertexSet_of_mem_edgeSet he)

/-- Definitional vertex set of `trace H X`. -/
@[simp]
theorem trace_vertexSet (H : Hypergraph V) (X : Set V) :
    V(trace H X) = V(H) ∩ X := rfl

/-- When `X ⊆ V(H)`, the vertex set of `trace H X` equals `X`. -/
theorem trace_vertexSet_of_subset {H : Hypergraph V} {X : Set V} (hX : X ⊆ V(H)) :
    V(trace H X) = X :=
  Set.inter_eq_right.mpr hX

/-- Definitional edge set of `trace H X`. -/
theorem trace_edgeSet (H : Hypergraph V) (X : Set V) :
    E(trace H X) = (· ∩ X) '' E(H) := rfl

/-- Membership characterization for hyperedges of `trace H X`. -/
@[simp, grind =]
theorem mem_trace_edgeSet_iff {H : Hypergraph V} {X : Set V} {f : Set V} :
    f ∈ E(trace H X) ↔ ∃ e ∈ E(H), e ∩ X = f := Iff.rfl

/-- Restricting `X` to `V(H) ∩ X` does not change `trace H X`. -/
@[simp]
theorem trace_inter_vertexSet (H : Hypergraph V) (X : Set V) :
    trace H (V(H) ∩ X) = trace H X := by
  ext v
  · simp
  · simp only [mem_trace_edgeSet_iff]
    refine exists_congr fun e ↦ and_congr_right fun he ↦ ?_
    have heV : e ∩ V(H) = e := Set.inter_eq_left.mpr (H.subset_vertexSet_of_mem_edgeSet he)
    rw [← Set.inter_assoc, heV]

/-- Taking the trace twice intersects the restriction sets: `trace (trace H X) Y = trace H (X ∩ Y)`.
-/
theorem trace_trace (H : Hypergraph V) (X Y : Set V) :
    trace (trace H X) Y = trace H (X ∩ Y) := by
  ext v
  · simp [Set.inter_assoc]
  · simp only [mem_trace_edgeSet_iff]
    constructor
    · rintro ⟨f, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨e, he, by rw [Set.inter_assoc]⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e ∩ X, ⟨e, he, rfl⟩, by rw [Set.inter_assoc]⟩

/-- Whenever `trace H X` has nonempty edges, it agrees identically with `Hypergraph.trace H X`. -/
theorem trace_eq_horizonTrace_of_hasNonemptyEdges {H : Hypergraph V} {X : Set V}
    (hne : (trace H X).HasNonemptyEdges) :
    trace H X = H.trace X := by
  ext v
  · rfl
  · simp only [mem_trace_edgeSet_iff, Hypergraph.mem_trace_edgeSet_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, hne _ ⟨e, he, rfl⟩, rfl⟩
    · rintro ⟨e, he, -, rfl⟩
      exact ⟨e, he, rfl⟩

/-- Whenever `1 ≤ h` and `trace H X` is `h`-heavy, `trace H X = H.trace X`. -/
theorem trace_eq_horizonTrace_of_isHeavy {H : Hypergraph V} {X : Set V} {h : ℕ}
    (hr : 1 ≤ h) (hh : IsHeavy (trace H X) h) :
    trace H X = H.trace X :=
  trace_eq_horizonTrace_of_hasNonemptyEdges (hh.hasNonemptyEdges hr)

end Trace

section RestrictedSubhypergraph

variable {V : Type*}

/-- A hypergraph `H'` is a *restricted subhypergraph* of `H` if there exists `X ⊆ V(H)` such that
`H'` is a subhypergraph of the trace `trace H X`. -/
def IsRestrictedSubhypergraph (H' H : Hypergraph V) : Prop :=
  ∃ X ⊆ V(H), H'.IsSubhypergraph (trace H X)

/-- Definitional unfolding of `IsRestrictedSubhypergraph`. -/
lemma isRestrictedSubhypergraph_def (H' H : Hypergraph V) :
    IsRestrictedSubhypergraph H' H ↔ ∃ X ⊆ V(H), H'.IsSubhypergraph (trace H X) := Iff.rfl

/-- Characterization of `IsRestrictedSubhypergraph`. -/
@[simp, grind =]
theorem isRestrictedSubhypergraph_iff {H' H : Hypergraph V} :
    IsRestrictedSubhypergraph H' H ↔ ∃ X ⊆ V(H), H'.IsSubhypergraph (trace H X) := Iff.rfl

/-- Equivalent characterization quantifying over arbitrary sets `X : Set V`. -/
theorem isRestrictedSubhypergraph_iff_exists_set {H' H : Hypergraph V} :
    IsRestrictedSubhypergraph H' H ↔ ∃ X : Set V, H'.IsSubhypergraph (trace H X) := by
  constructor
  · rintro ⟨X, -, hsub⟩
    exact ⟨X, hsub⟩
  · rintro ⟨X, hsub⟩
    refine ⟨V(H) ∩ X, Set.inter_subset_left, ?_⟩
    rwa [trace_inter_vertexSet]

/-- Every hypergraph is a restricted subhypergraph of itself. -/
theorem IsRestrictedSubhypergraph.refl (H : Hypergraph V) : IsRestrictedSubhypergraph H H := by
  refine ⟨V(H), Set.Subset.rfl, ?_, ?_⟩
  · simp
  · rintro e he
    refine ⟨e, he, ?_⟩
    exact Set.inter_eq_left.mpr (H.subset_vertexSet_of_mem_edgeSet he)

/-- A subhypergraph of a restricted subhypergraph is a restricted subhypergraph. -/
theorem IsRestrictedSubhypergraph.of_isSubhypergraph {H₁ H₂ H : Hypergraph V}
    (h12 : H₁.IsSubhypergraph H₂) (h2 : IsRestrictedSubhypergraph H₂ H) :
    IsRestrictedSubhypergraph H₁ H :=
  let ⟨X, hX, hsub⟩ := h2
  ⟨X, hX, h12.trans hsub⟩

/-- A restricted subhypergraph of a restricted subhypergraph is a restricted subhypergraph. -/
theorem IsRestrictedSubhypergraph.trans {H₁ H₂ H₃ : Hypergraph V}
    (h12 : IsRestrictedSubhypergraph H₁ H₂) (h23 : IsRestrictedSubhypergraph H₂ H₃) :
    IsRestrictedSubhypergraph H₁ H₃ := by
  obtain ⟨X₁, -, hsub₁⟩ := h12
  obtain ⟨X₂, -, hsub₂⟩ := h23
  refine ⟨V(H₃) ∩ (X₂ ∩ X₁), Set.inter_subset_left, ?_, ?_⟩
  · rw [trace_inter_vertexSet, trace_vertexSet]
    intro v hv
    have hv₁ := hsub₁.1 hv
    have hv₂ := hsub₂.1 hv₁.1
    exact ⟨hv₂.1, hv₂.2, hv₁.2⟩
  · rw [trace_inter_vertexSet]
    intro f hf
    obtain ⟨g, hg, rfl⟩ := hsub₁.2 hf
    obtain ⟨e, he, rfl⟩ := hsub₂.2 hg
    exact ⟨e, he, by dsimp only; rw [Set.inter_assoc]⟩

/-- The *`h`-heavy part* of a hypergraph `H`: the spanning subhypergraph retaining only
hyperedges of extended cardinality at least `(h : ℕ∞)`. -/
def heavyPart (H : Hypergraph V) (h : ℕ) : Hypergraph V :=
  H.spanningSub {e ∈ E(H) | (h : ℕ∞) ≤ e.encard}

/-- Definitional unfolding of `heavyPart`. -/
lemma heavyPart_def (H : Hypergraph V) (h : ℕ) :
    heavyPart H h = H.spanningSub {e ∈ E(H) | (h : ℕ∞) ≤ e.encard} := rfl

/-- The vertex set of `heavyPart H h` equals `V(H)`. -/
@[simp]
theorem heavyPart_vertexSet (H : Hypergraph V) (h : ℕ) :
    V(heavyPart H h) = V(H) := rfl

/-- Membership characterization for hyperedges of `heavyPart H h`. -/
@[simp, grind =]
theorem mem_heavyPart_edgeSet_iff {H : Hypergraph V} {h : ℕ} {e : Set V} :
    e ∈ E(heavyPart H h) ↔ e ∈ E(H) ∧ (h : ℕ∞) ≤ e.encard := by
  simp [heavyPart_def]

/-- Every hypergraph `heavyPart H h` is `h`-heavy. -/
theorem isHeavy_heavyPart (H : Hypergraph V) (h : ℕ) : IsHeavy (heavyPart H h) h :=
  fun _ he ↦ (mem_heavyPart_edgeSet_iff.mp he).2

/-- Every `heavyPart H h` is a subhypergraph of `H`. -/
theorem isSubhypergraph_heavyPart (H : Hypergraph V) (h : ℕ) :
    (heavyPart H h).IsSubhypergraph H :=
  H.isSubhypergraph_spanningSub _

/-- Every `h`-heavy restricted subhypergraph `H'` of `H` is a subhypergraph of
`heavyPart (trace H X) h` for some `X ⊆ V(H)`. -/
theorem exists_isSubhypergraph_heavyPart_of_isRestrictedSubhypergraph {H' H : Hypergraph V}
    {h : ℕ} (hrest : IsRestrictedSubhypergraph H' H) (hh : IsHeavy H' h) :
    ∃ X ⊆ V(H), H'.IsSubhypergraph (heavyPart (trace H X) h) := by
  obtain ⟨X, hX, hsub⟩ := hrest
  refine ⟨X, hX, hsub.1, fun e he ↦ ?_⟩
  exact mem_heavyPart_edgeSet_iff.mpr ⟨hsub.2 he, hh e he⟩

end RestrictedSubhypergraph

section PolychromaticColoring

variable {V : Type*}

/-- A coloring `c : V → Fin k` is *polychromatic* for a hypergraph `H` if every hyperedge
`e ∈ E(H)` contains at least one vertex of each color `j : Fin k`. -/
def IsPolychromaticColoring (H : Hypergraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ e ∈ E(H), ∀ j : Fin k, ∃ v ∈ e, c v = j

/-- Definitional unfolding of `IsPolychromaticColoring`. -/
lemma isPolychromaticColoring_def (H : Hypergraph V) (k : ℕ) (c : V → Fin k) :
    IsPolychromaticColoring H k c ↔ ∀ e ∈ E(H), ∀ j : Fin k, ∃ v ∈ e, c v = j := Iff.rfl

/-- Membership characterization for `IsPolychromaticColoring`. -/
@[simp, grind =]
theorem isPolychromaticColoring_iff {H : Hypergraph V} {k : ℕ} {c : V → Fin k} :
    IsPolychromaticColoring H k c ↔ ∀ e ∈ E(H), ∀ j : Fin k, ∃ v ∈ e, c v = j := Iff.rfl

/-- A hypergraph `H` is *polychromatic `k`-colorable* if it admits a polychromatic coloring with
`Fin k` colors. -/
def IsPolychromaticColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsPolychromaticColoring H k c

/-- Definitional unfolding of `IsPolychromaticColorable`. -/
lemma isPolychromaticColorable_def (H : Hypergraph V) (k : ℕ) :
    IsPolychromaticColorable H k ↔ ∃ c : V → Fin k, IsPolychromaticColoring H k c := Iff.rfl

/-- For `1 ≤ k`, polychromatic `k`-colorability via ambient maps `V → Fin k` is equivalent to
polychromatic `k`-colorability via vertex-set maps `V(H) → Fin k`. -/
theorem isPolychromaticColorable_iff_subtype (H : Hypergraph V) {k : ℕ} (hk : 1 ≤ k) :
    IsPolychromaticColorable H k ↔
      ∃ c : V(H) → Fin k, ∀ e ∈ E(H), ∀ j : Fin k, ∃ v : V(H), (v : V) ∈ e ∧ c v = j := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ c v.1, fun e he j ↦ ?_⟩
    obtain ⟨v, hv, hcv⟩ := hc e he j
    exact ⟨⟨v, H.subset_vertexSet_of_mem_edgeSet he hv⟩, hv, hcv⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ if hv : v ∈ V(H) then c ⟨v, hv⟩ else ⟨0, hk⟩, fun e he j ↦ ?_⟩
    obtain ⟨⟨v, hvV⟩, hv, hcv⟩ := hc e he j
    exact ⟨v, hv, by simp [hvV, hcv]⟩

/-- A polychromatic `k`-coloring of `H₂` restricts to any subhypergraph `H₁`. -/
theorem IsPolychromaticColoring.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {k : ℕ} {c : V → Fin k}
    (hsub : H₁.IsSubhypergraph H₂) (hc : IsPolychromaticColoring H₂ k c) :
    IsPolychromaticColoring H₁ k c :=
  fun e he ↦ hc e (hsub.2 he)

/-- Any subhypergraph of a polychromatic `k`-colorable hypergraph is polychromatic `k`-colorable.
-/
theorem IsPolychromaticColorable.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {k : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (hc : IsPolychromaticColorable H₂ k) :
    IsPolychromaticColorable H₁ k :=
  let ⟨c, h⟩ := hc
  ⟨c, h.of_isSubhypergraph hsub⟩

/-- Any hypergraph with `E(H) = ∅` is polychromatic `k`-colorable for `1 ≤ k`. -/
theorem isPolychromaticColorable_of_empty_edges {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k)
    (hE : E(H) = ∅) : IsPolychromaticColorable H k :=
  ⟨fun _ ↦ ⟨0, hk⟩, fun _ he ↦ (hE ▸ he).elim⟩

/-- If `1 ≤ k₁ ≤ k₂` and `H` is polychromatic `k₂`-colorable, then `H` is polychromatic
`k₁`-colorable. -/
theorem IsPolychromaticColorable.mono {H : Hypergraph V} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (h12 : k₁ ≤ k₂) (hc : IsPolychromaticColorable H k₂) :
    IsPolychromaticColorable H k₁ := by
  obtain ⟨c, hcol⟩ := hc
  refine ⟨fun v ↦ if hv : (c v).1 < k₁ then ⟨(c v).1, hv⟩ else ⟨0, hk₁⟩, fun e he j ↦ ?_⟩
  obtain ⟨v, hv, hcv⟩ := hcol e he ⟨j.1, lt_of_lt_of_le j.2 h12⟩
  refine ⟨v, hv, ?_⟩
  have hj : (c v).1 < k₁ := by simp [hcv, j.2]
  simp [hcv]

/-- A hypergraph is polychromatic `2`-colorable if and only if it is `2`-colorable in the sense of
`Hypergraph.IsTwoColorable`. -/
theorem isPolychromaticColorable_two_iff_isTwoColorable (H : Hypergraph V) :
    IsPolychromaticColorable H 2 ↔ H.IsTwoColorable := by
  rw [H.isTwoColorable_iff_fin_two, isPolychromaticColorable_def]
  refine exists_congr fun c ↦ ?_
  constructor
  · intro hc e he
    obtain ⟨u, hu, hcu⟩ := hc e he 0
    obtain ⟨v, hv, hcv⟩ := hc e he 1
    exact ⟨u, hu, v, hv, by simp [hcu, hcv]⟩
  · intro hc e he j
    obtain ⟨u, hu, v, hv, huv⟩ := hc e he
    have hu01 : c u = 0 ∨ c u = 1 := by omega
    have hv01 : c v = 0 ∨ c v = 1 := by omega
    fin_cases j
    · rcases hu01 with hu0 | hu1
      · exact ⟨u, hu, hu0⟩
      · rcases hv01 with hv0 | hv1
        · exact ⟨v, hv, hv0⟩
        · exact (huv (hu1.trans hv1.symm)).elim
    · rcases hu01 with hu0 | hu1
      · rcases hv01 with hv0 | hv1
        · exact (huv (hu0.trans hv0.symm)).elim
        · exact ⟨v, hv, hv1⟩
      · exact ⟨u, hu, hu1⟩

/-- A hypergraph is polychromatic `2`-colorable if and only if it has Property B
(`Hypergraph.HasPropertyB`). -/
theorem isPolychromaticColorable_two_iff_hasPropertyB (H : Hypergraph V) :
    IsPolychromaticColorable H 2 ↔ H.HasPropertyB := by
  let toBool : Fin 2 → Bool := fun j ↦ j = 1
  let ofBool : Bool → Fin 2 := fun b ↦ if b then 1 else 0
  rw [isPolychromaticColorable_def, Hypergraph.hasPropertyB_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ toBool (c v), fun e he ↦ ?_⟩
    obtain ⟨u, hu, hcu⟩ := hc e he 1
    obtain ⟨v, hv, hcv⟩ := hc e he 0
    exact ⟨⟨u, hu, by simp [toBool, hcu]⟩, ⟨v, hv, by simp [toBool, hcv]⟩⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ ofBool (c v), fun e he j ↦ ?_⟩
    obtain ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩ := hc e he
    fin_cases j
    · exact ⟨v, hv, by simp [ofBool, hcv]⟩
    · exact ⟨u, hu, by simp [ofBool, hcu]⟩

end PolychromaticColoring

section NonVacuityWitnesses

/-- Separation witnesses on `Fin 3`: the `2`-uniform complete hypergraph on `Fin 3` (`K₃`) is
`2`-heavy and not `2`-colorable; its trace on `{0, 1}` is not `2`-heavy (it contains singleton
edges), whereas `heavyPart (trace K₃ {0, 1}) 2` has single edge `{0, 1}` and is polychromatic
`2`-colorable. -/
theorem exists_heavy_trace_and_polychromatic_witnesses_fin_three :
    ∃ H : Hypergraph (Fin 3),
      IsHeavy H 2 ∧ ¬ IsPolychromaticColorable H 2 ∧
      IsPolychromaticColorable (heavyPart (trace H {0, 1}) 2) 2 ∧
      ¬ IsHeavy (trace H {0, 1}) 2 := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {1, 2}, {0, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · rintro e (rfl | rfl | rfl) <;>
    · rw [Set.encard_pair (by decide)]
      exact le_rfl
  · rintro ⟨c, hc⟩
    have hneq : ∀ {a b : Fin 3}, ({a, b} : Set (Fin 3)) ∈ E(H) → c a ≠ c b := by
      intro a b hab hEq
      obtain ⟨u, hu, hu0⟩ := hc {a, b} hab 0
      obtain ⟨v, hv, hv1⟩ := hc {a, b} hab 1
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
    have h01 : c 0 ≠ c 1 := hneq (Or.inl rfl)
    have h12 : c 1 ≠ c 2 := hneq (Or.inr (Or.inl rfl))
    have h02 : c 0 ≠ c 2 := hneq (Or.inr (Or.inr rfl))
    have h0 : c 0 = 0 ∨ c 0 = 1 := by omega
    have h1 : c 1 = 0 ∨ c 1 = 1 := by omega
    have h2 : c 2 = 0 ∨ c 2 = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
  · refine ⟨fun i ↦ if i = 0 then 0 else 1, fun f hf j ↦ ?_⟩
    obtain ⟨⟨e, he, rfl⟩, hheavy⟩ := mem_heavyPart_edgeSet_iff.mp hf
    dsimp only at hheavy ⊢
    have heq : e ∩ ({0, 1} : Set (Fin 3)) = {0, 1} := by
      rcases he with rfl | rfl | rfl
      · ext x; simp
      · exfalso
        have hsub : ({1, 2} : Set (Fin 3)) ∩ {0, 1} = {1} := by
          ext x; fin_cases x <;> decide
        rw [hsub, Set.encard_singleton] at hheavy
        exact absurd hheavy (by decide)
      · exfalso
        have hsub : ({0, 2} : Set (Fin 3)) ∩ {0, 1} = {0} := by
          ext x; fin_cases x <;> decide
        rw [hsub, Set.encard_singleton] at hheavy
        exact absurd hheavy (by decide)
    rw [heq]
    fin_cases j
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨1, by simp, by decide⟩
  · intro hh
    have hmem : ({1} : Set (Fin 3)) ∈ E(trace H {0, 1}) := by
      refine ⟨{1, 2}, Or.inr (Or.inl rfl), ?_⟩
      ext x; fin_cases x <;> decide
    have hc := hh {1} hmem
    rw [Set.encard_singleton] at hc
    exact absurd hc (by decide)

end NonVacuityWitnesses

end Papers.arxiv_2604_24412

end
