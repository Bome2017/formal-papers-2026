module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Graciela Nasini, Paola Tolomei,
and Luis Miguel Torres, "Double-Partition Coloring problem: a unified approach for conflict-free
coloring of hypergraphs and other coloring problems in graphs", arXiv:2610.09154 (v1),
https://arxiv.org/abs/2610.09154. Original paper copyright (c) 2026 Mauro Lucci, Graciela Nasini,
Paola Tolomei, Luis Miguel Torres, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_09154.SetCovering
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two-Way Branching Scheme, Chromatic Completeness, Termination, and Infeasible Child Example

This module formalizes the Branch-and-Price branching scheme for the Double-Partition Coloring
Problem from `arXiv:2610.09154v1` under standard Lean axioms, covering leaf VCP transformation,
fractional branching selection quantities, two-way branching children with exact chromatic
completeness, finite termination and PCP/CFCP child feasibility, and the 3-vertex path example with
infeasible child branches.

## Main declarations

- **Leaf VCP transformation (`Papers.arxiv_2610_09154`)**:
  `forall_ncard_eq_one_iff_singletonPartition`, `isRepresentativeSet_singletonPartition_iff`,
  `isFeasibleRepresentativeSet_singletonPartition_iff`,
  `isDPCPFeasible_singletonPartition_left_iff`,
  `isDoublePartitionColorable_singletonPartition_left_iff`,
  `doublePartitionChromaticNumber_singletonPartition_left`,
  `doublePartitionChromaticNumber_of_forall_ncard_eq_one`.
- **Fractional branching selection quantities (`Papers.arxiv_2610_09154`)**:
  `fracColoredVertices`, `fracPartActiveCount`, `fracPartActiveCount_le_ncard`,
  `fracVertexWeight`, `mem_fracColoredVertices_iff_pos_fracVertexWeight`,
  `one_le_fracVertexWeight_of_singleton_mem`.
- **Two-way branching subinstances & chromatic completeness (`Papers.arxiv_2610_09154`)**:
  `extendByNone`, `branchColorSurviving`, `branchColorGraph`, `branchColorP`, `branchColorQ`,
  `singleton_mem_branchColorP`, `isDoublePartitionColoring_extendByNone_branchColor_iff`,
  `isDoublePartitionColoring_branchColor_iff`, `branchUncolorGraph`, `branchUncolorP`,
  `branchUncolorQ`, `isDoublePartitionColoring_extendByNone_branchUncolor_iff`,
  `isDoublePartitionColoring_branchUncolor_iff`, `isDoublePartitionColorable_branch_iff`,
  `isDPCPFeasible_branch_iff`, `doublePartitionChromaticNumber_branch`.
- **Finite termination & PCP/CFCP child feasibility (`Papers.arxiv_2610_09154`)**:
  `natCard_branchColorSurviving_lt`, `natCard_compl_singleton_lt`,
  `restrictPartition_singletonPartition`, `isDPCPFeasible_of_forall_isIndepSet`,
  `forall_isIndepSet_restrictPartition`, `isDPCPFeasible_children_of_forall_isIndepSet`.
- **Infeasible child branches on `P₃` (`Papers.arxiv_2610_09154`)**:
  `pathThreeGraph`, `branchExP`, `branchExQ`, `isPartition_branchExP`, `isPartition_branchExQ`,
  `isDoublePartitionColorable_pathThreeGraph_one`, `isDPCPFeasible_pathThreeGraph`,
  `doublePartitionChromaticNumber_pathThreeGraph`, `not_isDPCPFeasible_branchColor_one`,
  `not_isDPCPFeasible_branchUncolor_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{subsec:branching}` (lines 1430–1486): leaf VCP transformation (`∀ p ∈ P, p.ncard = 1`),
  fractional branching selection quantities (`fracColoredVertices`, `fracPartActiveCount`,
  `fracVertexWeight`), two-way branching children `(G¹, P¹, Q¹)` and `(G², P², Q²)`, exact
  chromatic completeness, strict vertex decrease, and PCP/CFCP child feasibility.
- `\label{example:infeasible:branch}` (lines 1487–1495): feasible 3-vertex path instance
  `(pathThreeGraph, branchExP, branchExQ)` with infeasible colored child at `v₂` and infeasible
  uncolored child at `v₃`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph

/-! ### 1. Leaf VCP Transformation (`∀ p ∈ P, p.ncard = 1`) -/

section LeafTransformation

variable {V : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- A partition `P` of `V` consists of singletons (`∀ p ∈ P, p.ncard = 1`) if and only if
`P = singletonPartition V`. -/
theorem forall_ncard_eq_one_iff_singletonPartition (hP : Setoid.IsPartition P) :
    (∀ p ∈ P, p.ncard = 1) ↔ P = singletonPartition V := by
  refine ⟨fun h1 ↦ Set.ext fun p ↦ ?_, fun h ↦ h ▸ fun p hp ↦ by
    obtain ⟨v, rfl⟩ := mem_singletonPartition_iff.mp hp; exact Set.ncard_singleton v⟩
  rw [mem_singletonPartition_iff]
  refine ⟨fun hp ↦ Set.ncard_eq_one.mp (h1 p hp), ?_⟩
  rintro ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (h1 (partOf hP v) (partOf_mem hP v))
  have hvw : v = w := Set.mem_singleton_iff.mp (hw ▸ mem_partOf hP v)
  exact hvw ▸ hw ▸ partOf_mem hP v

/-- `Set.univ` is the unique set of representatives of `singletonPartition V`. -/
@[simp, grind =]
theorem isRepresentativeSet_singletonPartition_iff {W : Set V} :
    IsRepresentativeSet (singletonPartition V) W ↔ W = Set.univ := by
  refine ⟨fun hW ↦ Set.eq_univ_of_forall fun v ↦ ?_, fun h ↦ h ▸ fun p hp ↦ ?_⟩
  · obtain ⟨u, ⟨huW, huv⟩, -⟩ := hW {v} (singleton_mem_singletonPartition v)
    exact Set.mem_singleton_iff.mp huv ▸ huW
  · obtain ⟨v, rfl⟩ := mem_singletonPartition_iff.mp hp
    exact ⟨v, ⟨trivial, rfl⟩, fun _ hu ↦ hu.2⟩

/-- Feasible representative sets for `(G, singletonPartition V, Q)` are characterized by
`W = Set.univ` together with `∀ q ∈ Q, G.IsIndepSet q`. -/
theorem isFeasibleRepresentativeSet_singletonPartition_iff {W : Set V} :
    IsFeasibleRepresentativeSet G (singletonPartition V) Q W ↔
      W = Set.univ ∧ ∀ q ∈ Q, G.IsIndepSet q := by
  rw [isFeasibleRepresentativeSet_iff, isRepresentativeSet_singletonPartition_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, fun q hq ↦ by simpa using h q hq⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, fun q hq ↦ by simpa using h q hq⟩

/-- On a finite vertex set `V` with partition `Q`, `(G, singletonPartition V, Q)` is feasible if
and only if every `q ∈ Q` is an independent set in `G`. -/
theorem isDPCPFeasible_singletonPartition_left_iff [Finite V] (hQ : Setoid.IsPartition Q) :
    IsDPCPFeasible G (singletonPartition V) Q ↔ ∀ q ∈ Q, G.IsIndepSet q := by
  rw [isDPCPFeasible_iff_exists_feasibleRepresentativeSet hQ]
  simp [isFeasibleRepresentativeSet_singletonPartition_iff]

/-- When `Q` partitions `V`, `(G, singletonPartition V, Q)` is `k`-double-partition colorable iff
every `q ∈ Q` is independent and `quotientGraph G Q Set.univ` is `k`-colorable. -/
theorem isDoublePartitionColorable_singletonPartition_left_iff (hQ : Setoid.IsPartition Q) {k : ℕ} :
    IsDoublePartitionColorable G (singletonPartition V) Q k ↔
      (∀ q ∈ Q, G.IsIndepSet q) ∧ (quotientGraph G Q Set.univ).Colorable k := by
  rw [isDoublePartitionColorable_iff_exists_quotientGraph_colorable hQ]
  refine ⟨fun ⟨W, hW, hk⟩ ↦ ?_, fun ⟨hind, hk⟩ ↦
    ⟨Set.univ, isFeasibleRepresentativeSet_singletonPartition_iff.mpr ⟨rfl, hind⟩, hk⟩⟩
  rcases isFeasibleRepresentativeSet_singletonPartition_iff.mp hW with ⟨rfl, hind⟩
  exact ⟨hind, hk⟩

/-- When `Q` partitions `V` into `G`-independent sets, `doublePartitionChromaticNumber` on
`singletonPartition V` equals the ordinary chromatic number of `quotientGraph G Q Set.univ`. -/
theorem doublePartitionChromaticNumber_singletonPartition_left (hQ : Setoid.IsPartition Q)
    (hind : ∀ q ∈ Q, G.IsIndepSet q) :
    doublePartitionChromaticNumber G (singletonPartition V) Q =
      (quotientGraph G Q Set.univ).chromaticNumber := by
  rw [doublePartitionChromaticNumber_eq_iInf_quotientGraph hQ]
  exact le_antisymm
    (iInf₂_le Set.univ (isFeasibleRepresentativeSet_singletonPartition_iff.mpr ⟨rfl, hind⟩))
    (le_iInf₂ fun W hW ↦ by rw [(isFeasibleRepresentativeSet_singletonPartition_iff.mp hW).1])

/-- Leaf VCP reduction: if `∀ p ∈ P, p.ncard = 1` and `∀ q ∈ Q, G.IsIndepSet q`, then
`doublePartitionChromaticNumber G P Q = (quotientGraph G Q Set.univ).chromaticNumber`. -/
theorem doublePartitionChromaticNumber_of_forall_ncard_eq_one (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) (h1 : ∀ p ∈ P, p.ncard = 1) (hind : ∀ q ∈ Q, G.IsIndepSet q) :
    doublePartitionChromaticNumber G P Q = (quotientGraph G Q Set.univ).chromaticNumber := by
  rw [(forall_ncard_eq_one_iff_singletonPartition hP).mp h1,
    doublePartitionChromaticNumber_singletonPartition_left hQ hind]

end LeafTransformation

/-! ### 2. Fractional Branching Selection Quantities -/

section FractionalSelection

variable {V : Type*} [Finite V] {G : SimpleGraph V} {P Q : Set (Set V)}

/-- Set of vertices `\bigcup_{S \in \mathscr{S}(G) : x_S > 0} S` appearing with positive weight in a
fractional solution `x`. -/
def fracColoredVertices (G : SimpleGraph V) (x : Finset V → ℝ) : Set V :=
  {v : V | ∃ S ∈ indepFinsets G, v ∈ S ∧ 0 < x S}

@[simp, grind =]
theorem mem_fracColoredVertices_iff {x : Finset V → ℝ} {v : V} :
    v ∈ fracColoredVertices G x ↔ ∃ S ∈ indepFinsets G, v ∈ S ∧ 0 < x S := Iff.rfl

/-- Number of fractionally active vertices `|p ∩ \bigcup_{S : x_S > 0} S|` inside a part `p`. -/
noncomputable def fracPartActiveCount (G : SimpleGraph V) (x : Finset V → ℝ) (p : Set V) : ℕ :=
  (p ∩ fracColoredVertices G x).ncard

/-- `fracPartActiveCount G x p` never exceeds `p.ncard`. -/
theorem fracPartActiveCount_le_ncard (G : SimpleGraph V) (x : Finset V → ℝ) (p : Set V) :
    fracPartActiveCount G x p ≤ p.ncard :=
  Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite p)

/-- Fractional assignment weight `\sum_{S \in \mathscr{S}(G) : v \in S} x_S` of vertex `v`. -/
noncomputable def fracVertexWeight (G : SimpleGraph V) (x : Finset V → ℝ) (v : V) : ℝ := by
  classical exact ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ v ∈ S), x S

/-- Under nonnegativity of `x` on `indepFinsets G`, a vertex lies in `fracColoredVertices G x` iff
its fractional assignment weight `fracVertexWeight G x v` is strictly positive. -/
theorem mem_fracColoredVertices_iff_pos_fracVertexWeight {x : Finset V → ℝ}
    (hnn : ∀ S ∈ indepFinsets G, 0 ≤ x S) {v : V} :
    v ∈ fracColoredVertices G x ↔ 0 < fracVertexWeight G x v := by
  classical
  change (∃ S ∈ indepFinsets G, v ∈ S ∧ 0 < x S) ↔
    0 < ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ v ∈ S), x S
  refine ⟨fun ⟨S, hS, hvS, hxS⟩ ↦ hxS.trans_le (Finset.single_le_sum
    (fun T hT ↦ hnn T (Finset.mem_filter.mp hT).1) (Finset.mem_filter.mpr ⟨hS, hvS⟩)),
    fun hpos ↦ ?_⟩
  by_contra hnot
  have hle0 : ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ v ∈ S), x S ≤ 0 :=
    Finset.sum_nonpos fun S hS ↦ le_of_not_gt fun hx ↦
      hnot ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2, hx⟩
  exact hpos.not_ge hle0

/-- Any singleton part `{v} ∈ P` has fractional assignment weight `≥ 1` under `IsDPCPLRFeasible`. -/
theorem one_le_fracVertexWeight_of_singleton_mem {x : Finset V → ℝ}
    (hx : IsDPCPLRFeasible G P Q x) {v : V} (hv : ({v} : Set V) ∈ P) :
    1 ≤ fracVertexWeight G x v := by
  classical
  have h4a := hx.2.2.1 {v} hv
  rwa [show ((indepFinsets G).filter fun S : Finset V ↦ (({v} : Set V) ∩ (S : Set V)).Nonempty) =
    (indepFinsets G).filter (fun S : Finset V ↦ v ∈ S) by ext S; simp] at h4a

end FractionalSelection

/-! ### 3. Two-Way Branching Subinstances and Exact Chromatic Completeness -/

section BranchingSubinstances

variable {V α : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- Extend a partial coloring `c' : U → Option α` on `U : Set V` by `none` outside `U`. -/
noncomputable def extendByNone {U : Set V} (c' : U → Option α) (u : V) : Option α := by
  classical exact if hu : u ∈ U then c' ⟨u, hu⟩ else none

@[simp]
theorem extendByNone_coe {U : Set V} (c' : U → Option α) (x : U) :
    extendByNone c' x.1 = c' x := by simp [extendByNone, x.2]

theorem extendByNone_of_notMem {U : Set V} (c' : U → Option α) {u : V} (hu : u ∉ U) :
    extendByNone c' u = none := by simp [extendByNone, hu]

theorem extendByNone_comp_val {U : Set V} {c : V → Option α} (hnone : ∀ u ∉ U, c u = none) :
    extendByNone (fun x : U ↦ c x.1) = c := by
  ext u; by_cases hu : u ∈ U <;> simp [extendByNone, hu, hnone]

@[simp]
theorem usedColors_extendByNone {U : Set V} (c' : U → Option α) :
    usedColors (extendByNone c') = usedColors c' := by
  ext a; simp only [mem_usedColors_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨x.1, (extendByNone_coe c' x).trans hx⟩⟩
  by_cases huU : u ∈ U
  · exact ⟨⟨u, huU⟩, (extendByNone_coe c' ⟨u, huU⟩).symm.trans hu⟩
  · rw [extendByNone_of_notMem c' huU] at hu; simp at hu

theorem usedColors_comp_val_of_forall_notMem {U : Set V} {c : V → Option α}
    (hnone : ∀ u ∉ U, c u = none) : usedColors (fun x : U ↦ c x.1) = usedColors c := by
  rw [← usedColors_extendByNone (fun x : U ↦ c x.1), extendByNone_comp_val hnone]

private lemma isDoublePartitionColoring_extendByNone_iff {U : Set V}
    (hPU : ∀ p ∈ P, (p ∩ U).Nonempty) {c' : U → Option α} :
    IsDoublePartitionColoring G P Q (extendByNone c') ↔
      IsDoublePartitionColoring (G.induce U) (restrictPartition P U)
        (restrictPartition Q U) c' := by
  refine ⟨fun hc ↦ ⟨?_, ?_, ?_⟩, fun hc' ↦ ⟨?_, ?_, ?_⟩⟩
  · intro x y hadj a hcx hcy
    exact hc.1 hadj a ((extendByNone_coe c' x).trans hcx) ((extendByNone_coe c' y).trans hcy)
  · rintro _ ⟨-, p, hp, rfl⟩
    obtain ⟨u, ⟨hup, hcu⟩, huniq⟩ := hc.existsUnique_part hp
    have huU : u ∈ U := by
      by_contra hnu; rw [extendByNone_of_notMem c' hnu] at hcu; simp at hcu
    exact ⟨⟨u, huU⟩, ⟨hup, extendByNone_coe c' ⟨u, huU⟩ ▸ hcu⟩, fun y ⟨hyp, hcy⟩ ↦
      Subtype.ext (huniq y.1 ⟨hyp, (extendByNone_coe c' y).symm ▸ hcy⟩)⟩
  · rintro _ ⟨-, q, hq, rfl⟩ x y hxq hyq a b hcx hcy
    exact hc.eq_of_mem_part hq hxq hyq
      ((extendByNone_coe c' x).trans hcx) ((extendByNone_coe c' y).trans hcy)
  · intro u w hadj a hcu hcw
    have huU : u ∈ U := by by_contra hnu; rw [extendByNone_of_notMem c' hnu] at hcu; simp at hcu
    have hwU : w ∈ U := by by_contra hnw; rw [extendByNone_of_notMem c' hnw] at hcw; simp at hcw
    exact hc'.1 (show (G.induce U).Adj ⟨u, huU⟩ ⟨w, hwU⟩ from hadj) a
      ((extendByNone_coe c' ⟨u, huU⟩).symm.trans hcu)
      ((extendByNone_coe c' ⟨w, hwU⟩).symm.trans hcw)
  · intro p hp
    obtain ⟨w₀, hw₀p, hw₀U⟩ := hPU p hp
    obtain ⟨x, ⟨hxp, hcx⟩, huniq⟩ :=
      hc'.existsUnique_part ⟨⟨⟨w₀, hw₀U⟩, hw₀p⟩, p, hp, rfl⟩
    refine ⟨x.1, ⟨hxp, (extendByNone_coe c' x).symm ▸ hcx⟩, fun u ⟨hup, hcu⟩ ↦ ?_⟩
    have huU : u ∈ U := by by_contra hnu; rw [extendByNone_of_notMem c' hnu] at hcu; simp at hcu
    exact congrArg Subtype.val (huniq ⟨u, huU⟩ ⟨hup, extendByNone_coe c' ⟨u, huU⟩ ▸ hcu⟩)
  · intro q hq u w huq hwq a b hcu hcw
    have huU : u ∈ U := by by_contra hnu; rw [extendByNone_of_notMem c' hnu] at hcu; simp at hcu
    have hwU : w ∈ U := by by_contra hnw; rw [extendByNone_of_notMem c' hnw] at hcw; simp at hcw
    exact hc'.eq_of_mem_part ⟨⟨⟨u, huU⟩, huq⟩, q, hq, rfl⟩ huq hwq
      ((extendByNone_coe c' ⟨u, huU⟩).symm.trans hcu)
      ((extendByNone_coe c' ⟨w, hwU⟩).symm.trans hcw)

/-- Surviving vertex set `(partOf hP v \ {v})ᶜ` in the colored child branch `(G¹, P¹, Q¹)`. -/
def branchColorSurviving (hP : Setoid.IsPartition P) (v : V) : Set V := (partOf hP v \ {v})ᶜ
@[simp, grind =] theorem mem_branchColorSurviving_iff {hP : Setoid.IsPartition P} {v u : V} :
    u ∈ branchColorSurviving hP v ↔ (u ∈ partOf hP v → u = v) := by simp [branchColorSurviving]
theorem self_mem_branchColorSurviving (hP : Setoid.IsPartition P) (v : V) :
    v ∈ branchColorSurviving hP v := by simp

/-- Induced graph `G¹ = G \ (P_{i(v)} \ {v})` of the colored child branch. -/
abbrev branchColorGraph (G : SimpleGraph V) (hP : Setoid.IsPartition P) (v : V) :
    SimpleGraph (branchColorSurviving hP v) := G.induce (branchColorSurviving hP v)
/-- First partition `P¹` of the colored child branch. -/
def branchColorP (P : Set (Set V)) (hP : Setoid.IsPartition P) (v : V) :
    Set (Set (branchColorSurviving hP v)) := restrictPartition P (branchColorSurviving hP v)
/-- Second partition `Q¹` of the colored child branch. -/
def branchColorQ (Q : Set (Set V)) (hP : Setoid.IsPartition P) (v : V) :
    Set (Set (branchColorSurviving hP v)) := restrictPartition Q (branchColorSurviving hP v)
theorem isPartition_branchColorP (hP : Setoid.IsPartition P) (v : V) :
    Setoid.IsPartition (branchColorP P hP v) := isPartition_restrictPartition hP _
theorem isPartition_branchColorQ (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) (v : V) :
    Setoid.IsPartition (branchColorQ Q hP v) := isPartition_restrictPartition hQ _

/-- In the colored child branch, the part of `v` becomes the singleton `{⟨v, _⟩} ∈ branchColorP`. -/
theorem singleton_mem_branchColorP (hP : Setoid.IsPartition P) (v : V) :
    ({⟨v, self_mem_branchColorSurviving hP v⟩} : Set (branchColorSurviving hP v)) ∈
      branchColorP P hP v := by
  refine ⟨Set.singleton_nonempty _, partOf hP v, partOf_mem hP v, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff]
  exact ⟨fun hx ↦ by rw [hx]; exact mem_partOf hP v,
    fun hxp ↦ (mem_branchColorSurviving_iff.mp x.2) hxp⟩

private lemma inter_branchColorSurviving_nonempty (hP : Setoid.IsPartition P) (v : V)
    (p : Set V) (hp : p ∈ P) : (p ∩ branchColorSurviving hP v).Nonempty := by
  by_cases heq : p = partOf hP v
  · exact ⟨v, heq ▸ mem_partOf hP v, self_mem_branchColorSurviving hP v⟩
  · obtain ⟨w, hwp⟩ := Setoid.nonempty_of_mem_partition hP hp
    exact ⟨w, hwp, mem_branchColorSurviving_iff.mpr fun hwpv ↦
      False.elim (Set.disjoint_left.mp (hP.pairwiseDisjoint hp (partOf_mem hP v) heq) hwp hwpv)⟩

/-- Extending `c'` by `none` outside `branchColorSurviving hP v` bijects double-partition colorings
of `(G¹, P¹, Q¹)` with double-partition colorings of `(G, P, Q)` in which `v` is colored. -/
theorem isDoublePartitionColoring_extendByNone_branchColor_iff (hP : Setoid.IsPartition P) (v : V)
    {c' : branchColorSurviving hP v → Option α} :
    IsDoublePartitionColoring (branchColorGraph G hP v) (branchColorP P hP v)
        (branchColorQ Q hP v) c' ↔
      IsDoublePartitionColoring G P Q (extendByNone c') ∧ (extendByNone c' v).isSome := by
  rw [isDoublePartitionColoring_extendByNone_iff (inter_branchColorSurviving_nonempty hP v)]
  refine ⟨fun hc' ↦ ⟨hc', ?_⟩, fun h ↦ h.1⟩
  rw [extendByNone_coe c' ⟨v, self_mem_branchColorSurviving hP v⟩]
  exact hc'.isSome_of_singleton_mem (singleton_mem_branchColorP hP v)

/-- Restricting `c : V → Option α` to `branchColorSurviving hP v` characterizes double-partition
colorings of `(G, P, Q)` with `(c v).isSome` (forcing `c = none` on `partOf hP v \ {v}`) while
preserving `usedColors`. -/
theorem isDoublePartitionColoring_branchColor_iff (hP : Setoid.IsPartition P) (v : V)
    {c : V → Option α} :
    (IsDoublePartitionColoring G P Q c ∧ (c v).isSome) ↔
      IsDoublePartitionColoring (branchColorGraph G hP v) (branchColorP P hP v)
        (branchColorQ Q hP v) (fun x ↦ c x.1) ∧ ∀ u ∉ branchColorSurviving hP v, c u = none := by
  refine ⟨fun ⟨hc, hv⟩ ↦ ?_, fun ⟨hc', hnone⟩ ↦ ?_⟩
  · have hnone : ∀ u ∉ branchColorSurviving hP v, c u = none := fun u hu ↦ by
      rw [mem_branchColorSurviving_iff, not_imp] at hu
      by_contra hcu
      exact hu.2 (hc.eq_of_mem_same_part (partOf_mem hP v) hu.1 (mem_partOf hP v)
        (Option.ne_none_iff_isSome.mp hcu) hv)
    refine ⟨?_, hnone⟩
    have hext := extendByNone_comp_val hnone
    exact (isDoublePartitionColoring_extendByNone_branchColor_iff hP v).mpr
      ⟨hext.symm ▸ hc, hext.symm ▸ hv⟩
  · have hext := extendByNone_comp_val hnone
    simpa [hext] using (isDoublePartitionColoring_extendByNone_branchColor_iff hP v).mp hc'

/-- Induced graph `G² = G \ {v}` of the uncolored child branch. -/
abbrev branchUncolorGraph (G : SimpleGraph V) (v : V) : SimpleGraph ({v}ᶜ : Set V) :=
  G.induce ({v}ᶜ : Set V)

/-- First partition `P²` of the uncolored child branch. -/
def branchUncolorP (P : Set (Set V)) (v : V) : Set (Set ({v}ᶜ : Set V)) :=
  restrictPartition P ({v}ᶜ : Set V)

/-- Second partition `Q²` of the uncolored child branch. -/
def branchUncolorQ (Q : Set (Set V)) (v : V) : Set (Set ({v}ᶜ : Set V)) :=
  restrictPartition Q ({v}ᶜ : Set V)

theorem isPartition_branchUncolorP (hP : Setoid.IsPartition P) (v : V) :
    Setoid.IsPartition (branchUncolorP P v) := isPartition_restrictPartition hP _

theorem isPartition_branchUncolorQ (hQ : Setoid.IsPartition Q) (v : V) :
    Setoid.IsPartition (branchUncolorQ Q v) := isPartition_restrictPartition hQ _

private lemma inter_compl_singleton_nonempty (hP : Setoid.IsPartition P) {v : V}
    (hv2 : (partOf hP v \ {v}).Nonempty) (p : Set V) (hp : p ∈ P) :
    (p ∩ ({v}ᶜ : Set V)).Nonempty := by
  by_cases heq : p = partOf hP v
  · obtain ⟨w, hwp, hwv⟩ := hv2; exact ⟨w, heq ▸ hwp, hwv⟩
  · obtain ⟨w, hwp⟩ := Setoid.nonempty_of_mem_partition hP hp
    refine ⟨w, hwp, fun hwv ↦ ?_⟩
    exact Set.disjoint_left.mp (hP.pairwiseDisjoint hp (partOf_mem hP v) heq)
      hwp ((Set.mem_singleton_iff.mp hwv) ▸ mem_partOf hP v)

/-- When `(partOf hP v \ {v}).Nonempty`, extending `c'` by `none` at `v` bijects double-partition
colorings of `(G², P², Q²)` with double-partition colorings of `(G, P, Q)` leaving `v` uncolored. -/
theorem isDoublePartitionColoring_extendByNone_branchUncolor_iff (hP : Setoid.IsPartition P) {v : V}
    (hv2 : (partOf hP v \ {v}).Nonempty) {c' : ({v}ᶜ : Set V) → Option α} :
    IsDoublePartitionColoring (branchUncolorGraph G v) (branchUncolorP P v)
        (branchUncolorQ Q v) c' ↔
      IsDoublePartitionColoring G P Q (extendByNone c') ∧ extendByNone c' v = none := by
  rw [isDoublePartitionColoring_extendByNone_iff (inter_compl_singleton_nonempty hP hv2)]
  exact ⟨fun hc' ↦ ⟨hc', extendByNone_of_notMem c' (by simp)⟩, fun h ↦ h.1⟩

/-- When `(partOf hP v \ {v}).Nonempty`, `c : V → Option α` is a double-partition coloring of
`(G, P, Q)` with `c v = none` iff its restriction to `{v}ᶜ` is a double-partition coloring of
`(G², P², Q²)` and `c v = none` (preserving `usedColors`). -/
theorem isDoublePartitionColoring_branchUncolor_iff (hP : Setoid.IsPartition P) {v : V}
    (hv2 : (partOf hP v \ {v}).Nonempty) {c : V → Option α} :
    (IsDoublePartitionColoring G P Q c ∧ c v = none) ↔
      IsDoublePartitionColoring (branchUncolorGraph G v) (branchUncolorP P v)
        (branchUncolorQ Q v) (fun x ↦ c x.1) ∧ c v = none := by
  have hnone_of : c v = none → ∀ u ∉ ({v}ᶜ : Set V), c u = none :=
    fun hv u hu ↦ Set.mem_singleton_iff.mp (Set.notMem_compl_iff.mp hu) ▸ hv
  refine ⟨fun ⟨hc, hv⟩ ↦ ?_, fun ⟨hc', hv⟩ ↦ ?_⟩
  · have hext := extendByNone_comp_val (hnone_of hv)
    exact ⟨(isDoublePartitionColoring_extendByNone_branchUncolor_iff hP hv2).mpr
      ⟨hext.symm ▸ hc, hext.symm ▸ hv⟩, hv⟩
  · have hext := extendByNone_comp_val (hnone_of hv)
    simpa [hext] using (isDoublePartitionColoring_extendByNone_branchUncolor_iff hP hv2).mp hc'

/-- Exact branching completeness for `k`-colorability: `(G, P, Q)` is `k`-double-partition
colorable iff at least one of its two branching children `(G¹, P¹, Q¹)` or `(G², P², Q²)` is. -/
theorem isDoublePartitionColorable_branch_iff (hP : Setoid.IsPartition P) {v : V}
    (hv2 : (partOf hP v \ {v}).Nonempty) {k : ℕ} :
    IsDoublePartitionColorable G P Q k ↔
      IsDoublePartitionColorable (branchColorGraph G hP v) (branchColorP P hP v)
        (branchColorQ Q hP v) k ∨
      IsDoublePartitionColorable (branchUncolorGraph G v) (branchUncolorP P v)
        (branchUncolorQ Q v) k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · by_cases hv : (c v).isSome
    · exact Or.inl ⟨fun x ↦ c x.1, ((isDoublePartitionColoring_branchColor_iff hP v).mp ⟨hc, hv⟩).1⟩
    · rw [Option.not_isSome_iff_eq_none] at hv
      exact Or.inr ⟨fun x ↦ c x.1,
        ((isDoublePartitionColoring_branchUncolor_iff hP hv2).mp ⟨hc, hv⟩).1⟩
  · rintro (⟨c₁, hc₁⟩ | ⟨c₂, hc₂⟩)
    · exact ⟨extendByNone c₁,
        ((isDoublePartitionColoring_extendByNone_branchColor_iff hP v).mp hc₁).1⟩
    · exact ⟨extendByNone c₂,
        ((isDoublePartitionColoring_extendByNone_branchUncolor_iff hP hv2).mp hc₂).1⟩

/-- `(G, P, Q)` is feasible iff at least one of its two branching children is feasible. -/
theorem isDPCPFeasible_branch_iff (hP : Setoid.IsPartition P) {v : V}
    (hv2 : (partOf hP v \ {v}).Nonempty) :
    IsDPCPFeasible G P Q ↔
      IsDPCPFeasible (branchColorGraph G hP v) (branchColorP P hP v) (branchColorQ Q hP v) ∨
      IsDPCPFeasible (branchUncolorGraph G v) (branchUncolorP P v) (branchUncolorQ Q v) := by
  simp only [isDPCPFeasible_iff, isDoublePartitionColorable_branch_iff hP hv2, exists_or]

/-- Exact chromatic minimum across the two branching children:
`doublePartitionChromaticNumber G P Q = min χ(G¹, P¹, Q¹) χ(G², P², Q²)`. -/
theorem doublePartitionChromaticNumber_branch (hP : Setoid.IsPartition P) {v : V}
    (hv2 : (partOf hP v \ {v}).Nonempty) :
    doublePartitionChromaticNumber G P Q =
      min (doublePartitionChromaticNumber (branchColorGraph G hP v) (branchColorP P hP v)
            (branchColorQ Q hP v))
          (doublePartitionChromaticNumber (branchUncolorGraph G v) (branchUncolorP P v)
            (branchUncolorQ Q v)) := by
  refine le_antisymm (le_min ?_ ?_) (le_iInf₂ fun k hk ↦ ?_)
  · exact le_iInf₂ fun k hk ↦ doublePartitionChromaticNumber_le_iff.mpr
      ((isDoublePartitionColorable_branch_iff hP hv2).mpr (Or.inl hk))
  · exact le_iInf₂ fun k hk ↦ doublePartitionChromaticNumber_le_iff.mpr
      ((isDoublePartitionColorable_branch_iff hP hv2).mpr (Or.inr hk))
  · rcases (isDoublePartitionColorable_branch_iff hP hv2).mp hk with h1 | h2
    · exact (min_le_left _ _).trans h1.doublePartitionChromaticNumber_le
    · exact (min_le_right _ _).trans h2.doublePartitionChromaticNumber_le

end BranchingSubinstances

/-! ### 4. Finite Termination and PCP/CFCP Child Feasibility -/

section TerminationAndChildFeasibility

variable {V : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- In the colored child branch at `v` with `(partOf hP v \ {v}).Nonempty`, the vertex count
strictly decreases. -/
theorem natCard_branchColorSurviving_lt [Finite V] (hP : Setoid.IsPartition P) {v : V}
    (hv2 : (partOf hP v \ {v}).Nonempty) :
    Nat.card (branchColorSurviving hP v) < Nat.card V := by
  obtain ⟨w, hwp, hwv⟩ := hv2
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard
    ⟨Set.subset_univ _, fun hall ↦ hwv ((mem_branchColorSurviving_iff.mp (hall trivial)) hwp)⟩
    Set.finite_univ

/-- In the uncolored child branch at `v`, the vertex count strictly decreases. -/
theorem natCard_compl_singleton_lt [Finite V] (v : V) :
    Nat.card ({v}ᶜ : Set V) < Nat.card V := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard
    ⟨Set.subset_univ _, fun hall ↦ by simpa using hall (Set.mem_univ v)⟩ Set.finite_univ

/-- Restricting `singletonPartition V` to any `U : Set V` yields `singletonPartition U`. -/
@[simp]
theorem restrictPartition_singletonPartition (U : Set V) :
    restrictPartition (singletonPartition V) U = singletonPartition U := by
  ext q; simp only [mem_restrictPartition_iff, mem_singletonPartition_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx⟩, _, ⟨v, rfl⟩, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    exact ⟨x, Set.ext fun y ↦ by simp [← hx, Subtype.ext_iff]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Set.singleton_nonempty x, {x.1}, ⟨x.1, rfl⟩, Set.ext fun y ↦ by simp [Subtype.ext_iff]⟩

/-- Any finite DPCP instance `(G, P, Q)` whose `Q`-parts are all independent sets in `G` (including
every PCP and CFCP instance) is feasible. -/
theorem isDPCPFeasible_of_forall_isIndepSet [Finite V] (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) (hind : ∀ q ∈ Q, G.IsIndepSet q) :
    IsDPCPFeasible G P Q := by
  obtain ⟨W, hW⟩ := exists_isRepresentativeSet hP
  exact (isDPCPFeasible_iff_exists_feasibleRepresentativeSet hQ).mpr
    ⟨W, hW, fun q hq ↦ (hind q hq).mono Set.inter_subset_right⟩

/-- Restricting a family `Q` of `G`-independent subsets to any `U : Set V` yields `(G.induce U)`
independent subsets. -/
theorem forall_isIndepSet_restrictPartition {U : Set V} (hind : ∀ q ∈ Q, G.IsIndepSet q) :
    ∀ q' ∈ restrictPartition Q U, (G.induce U).IsIndepSet q' := by
  rintro _ ⟨-, q, hq, rfl⟩ x hx y hy hne hadj
  exact hind q hq hx hy (Subtype.coe_ne_coe.mpr hne) hadj

/-- Whenever `∀ q ∈ Q, G.IsIndepSet q` (covering all PCP and CFCP instances), both branching
children satisfy the same `Q`-independence property and are feasible DPCP instances. -/
theorem isDPCPFeasible_children_of_forall_isIndepSet [Finite V] (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) (hind : ∀ q ∈ Q, G.IsIndepSet q) (v : V) :
    (∀ q ∈ branchColorQ Q hP v, (branchColorGraph G hP v).IsIndepSet q) ∧
      IsDPCPFeasible (branchColorGraph G hP v) (branchColorP P hP v) (branchColorQ Q hP v) ∧
      (∀ q ∈ branchUncolorQ Q v, (branchUncolorGraph G v).IsIndepSet q) ∧
      IsDPCPFeasible (branchUncolorGraph G v) (branchUncolorP P v) (branchUncolorQ Q v) := by
  have h1 := forall_isIndepSet_restrictPartition (U := branchColorSurviving hP v) hind
  have h2 := forall_isIndepSet_restrictPartition (U := ({v}ᶜ : Set V)) hind
  exact ⟨h1, isDPCPFeasible_of_forall_isIndepSet (isPartition_branchColorP hP v)
      (isPartition_branchColorQ hP hQ v) h1,
    h2, isDPCPFeasible_of_forall_isIndepSet (isPartition_branchUncolorP hP v)
      (isPartition_branchUncolorQ hQ v) h2⟩

end TerminationAndChildFeasibility

/-! ### 5. Infeasible Child Branches on `P₃` -/

section InfeasibleChildExample

/-- The 3-vertex path graph `P₃` on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by intro u v h; omega⟩
  loopless := ⟨by intro u h; omega⟩

/-- First partition `P = {{0}, {1, 2}}` of the 3-vertex path example. -/
def branchExP : Set (Set (Fin 3)) := {{0}, {1, 2}}
/-- Second partition `Q = {{0, 1}, {2}}` of the 3-vertex path example. -/
def branchExQ : Set (Set (Fin 3)) := {{0, 1}, {2}}

theorem isPartition_branchExP : Setoid.IsPartition branchExP := by
  refine ⟨fun h ↦ ?_, fun v ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp h with h0 | h12
    · exact Set.singleton_ne_empty 0 h0.symm
    · exact (Set.insert_nonempty 1 {2}).ne_empty (Set.mem_singleton_iff.mp h12).symm
  · fin_cases v
    · refine ⟨{0}, ⟨by simp [branchExP], by simp⟩, fun p ⟨hp, h0⟩ ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hp with rfl | hp; · rfl
      rw [Set.mem_singleton_iff.mp hp] at h0; simp at h0
    · refine ⟨{1, 2}, ⟨by simp [branchExP], by simp⟩, fun p ⟨hp, h1⟩ ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hp with rfl | hp; · simp at h1
      exact Set.mem_singleton_iff.mp hp
    · refine ⟨{1, 2}, ⟨by simp [branchExP], by simp⟩, fun p ⟨hp, h2⟩ ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hp with rfl | hp; · simp at h2
      exact Set.mem_singleton_iff.mp hp

theorem isPartition_branchExQ : Setoid.IsPartition branchExQ := by
  refine ⟨fun h ↦ ?_, fun v ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp h with h01 | h2
    · exact (Set.insert_nonempty 0 {1}).ne_empty h01.symm
    · exact Set.singleton_ne_empty 2 (Set.mem_singleton_iff.mp h2).symm
  · fin_cases v
    · refine ⟨{0, 1}, ⟨by simp [branchExQ], by simp⟩, fun q ⟨hq, h0⟩ ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hq with rfl | hq; · rfl
      rw [Set.mem_singleton_iff.mp hq] at h0; simp at h0
    · refine ⟨{0, 1}, ⟨by simp [branchExQ], by simp⟩, fun q ⟨hq, h1⟩ ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hq with rfl | hq; · rfl
      rw [Set.mem_singleton_iff.mp hq] at h1; simp at h1
    · refine ⟨{2}, ⟨by simp [branchExQ], by simp⟩, fun q ⟨hq, h2⟩ ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hq with rfl | hq; · simp at h2
      exact Set.mem_singleton_iff.mp hq

/-- Assigning distinct colors to `0` (`v₁`) and `2` (`v₃`) (or the same color, since `0` and `2`
are non-adjacent in `P₃`) witnesses feasibility of `(pathThreeGraph, branchExP, branchExQ)`. -/
theorem isDoublePartitionColorable_pathThreeGraph_one :
    IsDoublePartitionColorable pathThreeGraph branchExP branchExQ 1 := by
  have hrep : IsRepresentativeSet branchExP ({0, 2} : Set (Fin 3)) := by
    intro p hp; simp only [branchExP, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, ⟨by simp, rfl⟩, fun u hu ↦ hu.2⟩
    · refine ⟨2, ⟨by simp, by simp⟩, fun u ⟨hu1, hu2⟩ ↦ ?_⟩
      fin_cases u <;> simp at hu1 hu2 ⊢
  refine hrep.isDoublePartitionColorable_one_of_isIndepSet fun u hu v hv _ hadj ↦ ?_
  change _ ∨ _ ∨ _ ∨ _ at hadj
  fin_cases u <;> fin_cases v <;> simp at hu hv hadj

/-- The 3-vertex path instance `(pathThreeGraph, branchExP, branchExQ)` is feasible (and admits
a 2-coloring assigning distinct colors to `v₁` and `v₃`, with chromatic number `1`). -/
theorem isDPCPFeasible_pathThreeGraph :
    IsDPCPFeasible pathThreeGraph branchExP branchExQ :=
  ⟨1, isDoublePartitionColorable_pathThreeGraph_one⟩

/-- The double-partition chromatic number of `(pathThreeGraph, branchExP, branchExQ)` is `1`
(since `{0, 2}` is an independent representative set), and it is also `2`-colorable. -/
theorem doublePartitionChromaticNumber_pathThreeGraph :
    doublePartitionChromaticNumber pathThreeGraph branchExP branchExQ = 1 ∧
      IsDoublePartitionColorable pathThreeGraph branchExP branchExQ 2 :=
  ⟨le_antisymm isDoublePartitionColorable_pathThreeGraph_one.doublePartitionChromaticNumber_le
    (one_le_doublePartitionChromaticNumber_of_nonempty ⟨{0}, by simp [branchExP]⟩),
   isDoublePartitionColorable_pathThreeGraph_one.mono (by omega)⟩

/-- Branching on `v₂ = 1` produces an infeasible colored child `(G¹, P¹, Q¹)`. -/
theorem not_isDPCPFeasible_branchColor_one :
    ¬ IsDPCPFeasible (branchColorGraph pathThreeGraph isPartition_branchExP 1)
        (branchColorP branchExP isPartition_branchExP 1)
        (branchColorQ branchExQ isPartition_branchExP 1) := by
  rintro ⟨k, c', hc'⟩
  obtain ⟨hc, hv1⟩ := (isDoublePartitionColoring_extendByNone_branchColor_iff
    (G := pathThreeGraph) (P := branchExP) (Q := branchExQ) isPartition_branchExP 1).mp hc'
  have hv0 : (extendByNone c' 0).isSome := hc.isSome_of_singleton_mem (by simp [branchExP])
  have hadj01 : pathThreeGraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  exact hc.not_isSome_of_adj_of_mem_part (q := {0, 1}) (by simp [branchExQ])
    (by simp) (by simp) hadj01 hv0 hv1

/-- Branching on `v₃ = 2` produces an infeasible uncolored child `(G², P², Q²)`. -/
theorem not_isDPCPFeasible_branchUncolor_two :
    ¬ IsDPCPFeasible (branchUncolorGraph pathThreeGraph 2)
        (branchUncolorP branchExP 2) (branchUncolorQ branchExQ 2) := by
  have hp12 : partOf isPartition_branchExP 2 = {1, 2} :=
    partOf_eq_of_mem isPartition_branchExP (by simp [branchExP]) (by simp)
  have hv2 : (partOf isPartition_branchExP 2 \ {2}).Nonempty :=
    ⟨1, hp12.symm ▸ (by simp : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3))), by decide⟩
  rintro ⟨k, c', hc'⟩
  obtain ⟨hc, hv2_none⟩ := (isDoublePartitionColoring_extendByNone_branchUncolor_iff
    (G := pathThreeGraph) (P := branchExP) (Q := branchExQ) isPartition_branchExP hv2).mp hc'
  have hv0 : (extendByNone c' 0).isSome := hc.isSome_of_singleton_mem (by simp [branchExP])
  obtain ⟨w, ⟨hw, hcw⟩, -⟩ := hc.existsUnique_part (p := {1, 2}) (by simp [branchExP])
  have hw1 : w = 1 := by
    rcases Set.mem_insert_iff.mp hw with rfl | hw2; · rfl
    rw [Set.mem_singleton_iff.mp hw2, hv2_none] at hcw; simp at hcw
  rw [hw1] at hcw
  have hadj01 : pathThreeGraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  exact hc.not_isSome_of_adj_of_mem_part (q := {0, 1}) (by simp [branchExQ])
    (by simp) (by simp) hadj01 hv0 hcw

end InfeasibleChildExample

end Papers.arxiv_2610_09154
