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

public import Papers.arxiv_2610_09154.Components

/-!
# Singleton Preprocessing Rules, Irreducible Normal Form, and Feasibility Example

This module formalizes the three singleton-part preprocessing rules, their irreducible normal-form
characterization, the 5-vertex counterexample to the post-lemma stability remark, and the 7-vertex
auxiliary-graph feasibility example for the Double-Partition Coloring Problem (DPCP) from Section 4
of `arXiv:2610.09154v1` under standard Lean axioms. It also re-exports `Components`, which contains
the connected-component bounds, decomposition formulas, disconnected example, and isolated-vertex
elimination rules of Section 4.

## Main declarations

- **Singleton preprocessing rules (`Papers.arxiv_2610_09154`)**:
  `partOf_diff_singleton_nonempty_of_two_le_ncard`,
  `restrictPartition_compl_singleton_eq_image`,
  `restrictPartition_compl_singleton_eq_image_of_mem_partOf`,
  `not_isDPCPFeasible_of_singleton_adj_singleton`,
  `doublePartitionChromaticNumber_eq_top_of_singleton_adj_singleton`,
  `isDoublePartitionColorable_induce_compl_singleton_iff_of_adj`,
  `isDPCPFeasible_induce_compl_singleton_iff_of_adj`,
  `doublePartitionChromaticNumber_induce_compl_singleton_of_adj`,
  `doublePartitionChromaticNumber_induce_compl_singleton_of_adj_of_ncard`,
  `contractPairGraph`, `induce_compl_singleton_le_contractPairGraph`,
  `isDoublePartitionColorable_contractPairGraph_iff_of_not_adj`,
  `isDPCPFeasible_contractPairGraph_iff_of_not_adj`,
  `doublePartitionChromaticNumber_contractPairGraph_of_not_adj`,
  `neighborSet_inter_partOf_eq_empty_and_notMem_of_irreducible`,
  `singletonCounterexampleGraph`, `singletonCounterexampleP`, `singletonCounterexampleQ`,
  `isPartition_singletonCounterexampleP`, `isPartition_singletonCounterexampleQ`,
  `isClique_singletonCounterexampleP`, `isDPCPFeasible_singletonCounterexample`,
  `singletonCounterexample_irreducible`,
  `not_isIndepSet_partOf_zero_singletonCounterexample`.
- **7-vertex inline-TikZ feasibility example (`Papers.arxiv_2610_09154`)**:
  `feasibilityExampleGraph`, `feasibilityExampleP`, `feasibilityExampleQ`,
  `isPartition_feasibilityExampleP`, `isPartition_feasibilityExampleQ`,
  `isClique_feasibilityExampleP`, `ncard_feasibilityExampleP`,
  `indepNum_feasibilityGraph_feasibilityExample`, `isDPCPFeasible_feasibilityExample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{th:singletons}` (lines 654–689): singleton-part infeasibility criterion, vertex-deletion
  equivalence when `|P_{i(v)}| ≥ 2`, non-adjacent singleton pair contraction `contractPairGraph`,
  and irreducible normal-form characterization.
- `\label{fig:ex-feasibility}` and `\label{fig.dpcp}` (lines 872–998): 7-vertex inline-TikZ
  example verifying `α(\tilde{G}) = |P| = 3` and DPCP feasibility.

## Formalization Notes

In `main.tex` (`arXiv:2610.09154v1`, Section 4, line 689), the
prose observation immediately following `\label{th:singletons}` states that iteratively applying
the three singleton rules yields either an infeasible instance or an instance in which `Q_{j(v)}`
is a stable set whenever `|P_{i(v)}| = 1`. Exhausting the three rules actually guarantees that
`v` itself has no neighbors in `Q_{j(v)}` and no other singleton of `P` lies in `Q_{j(v)}`
(`neighborSet_inter_partOf_eq_empty_and_notMem_of_irreducible`); two non-singleton parts of `P`
can still contribute an edge inside `Q_{j(v)}`. A 5-vertex feasible clique-partitioned instance
(`singletonCounterexampleGraph`, `singletonCounterexampleP`, `singletonCounterexampleQ`) with
`P = {{0}, {1, 2}, {3, 4}}`, `Q = {{0, 1, 3}, {2}, {4}}`, and edges `{1, 2}`, `{3, 4}`, `{1, 3}`
admits no reduction from `\label{th:singletons}`, yet `Q_{j(0)} = {0, 1, 3}` contains the edge
`{1, 3}` (`not_isIndepSet_partOf_zero_singletonCounterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph

private lemma isPartition_fibers {V ι : Type*} (idx : V → ι) (hsurj : Function.Surjective idx) :
    Setoid.IsPartition (Set.range fun i ↦ {v : V | idx v = i}) := by
  refine ⟨?_, fun v ↦ ⟨{w | idx w = idx v}, ⟨⟨idx v, rfl⟩, rfl⟩, ?_⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨v, rfl⟩ := hsurj i
    exact (Set.ext_iff.mp hi v).mp rfl
  · rintro _ ⟨⟨i, rfl⟩, hvi⟩
    change idx v = i at hvi
    rw [hvi]

/-! ### 1. Singleton Preprocessing Rules and Normal-Form Characterization -/

section SingletonPreprocessing

variable {V : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- If `2 ≤ (partOf hP v).ncard`, then `partOf hP v \ {v}` is nonempty. -/
theorem partOf_diff_singleton_nonempty_of_two_le_ncard (hP : Setoid.IsPartition P) {v : V}
    (hcard : 2 ≤ (partOf hP v).ncard) : (partOf hP v \ {v}).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  have heq : partOf hP v = {v} := Set.Subset.antisymm (Set.sdiff_eq_empty.mp hemp)
    (Set.singleton_subset_iff.mpr (mem_partOf hP v))
  rw [heq, Set.ncard_singleton] at hcard
  omega

private lemma preimage_compl_singleton_nonempty_of_diff_nonempty (hP : Setoid.IsPartition P)
    {v : V} (hv : (partOf hP v \ {v}).Nonempty) {p : Set V} (hp : p ∈ P) :
    ((Subtype.val : ({v}ᶜ : Set V) → V) ⁻¹' p).Nonempty := by
  by_cases hvp : v ∈ p
  · obtain ⟨w, hwp, hwne⟩ := partOf_eq_of_mem hP hp hvp ▸ hv
    exact ⟨⟨w, hwne⟩, hwp⟩
  · obtain ⟨w, hwp⟩ := Setoid.nonempty_of_mem_partition hP hp
    exact ⟨⟨w, fun hwv ↦ hvp (hwv ▸ hwp)⟩, hwp⟩

/-- When `partOf hP v \ {v}` is nonempty, no part of `P` collapses to `∅` upon deleting `v`, so
`restrictPartition P {v}ᶜ` equals `(Subtype.val ⁻¹' ·) '' P`. -/
theorem restrictPartition_compl_singleton_eq_image (hP : Setoid.IsPartition P) {v : V}
    (hv : (partOf hP v \ {v}).Nonempty) :
    restrictPartition P {v}ᶜ = (fun p ↦ Subtype.val ⁻¹' p) '' P := by
  ext q
  simp only [mem_restrictPartition_iff, Set.mem_image]
  refine ⟨fun ⟨_, p, hp, hq⟩ ↦ ⟨p, hp, hq.symm⟩, fun ⟨p, hp, hq⟩ ↦ ⟨?_, p, hp, hq.symm⟩⟩
  exact hq ▸ preimage_compl_singleton_nonempty_of_diff_nonempty hP hv hp

/-- If `v ∈ partOf hQ u` with `v ≠ u`, then `u ∈ partOf hQ v \ {v}`, so
`restrictPartition Q {v}ᶜ = (Subtype.val ⁻¹' ·) '' Q`. -/
theorem restrictPartition_compl_singleton_eq_image_of_mem_partOf (hQ : Setoid.IsPartition Q)
    {u v : V} (hv : v ∈ partOf hQ u) (hne : v ≠ u) :
    restrictPartition Q {v}ᶜ = (fun q ↦ Subtype.val ⁻¹' q) '' Q := by
  apply restrictPartition_compl_singleton_eq_image hQ
  rw [partOf_eq_of_mem hQ (partOf_mem hQ u) hv]
  exact ⟨u, mem_partOf hQ u, hne.symm⟩

/-- First singleton reduction rule: if `{u} ∈ P`, `v ∈ partOf hQ u`, `G.Adj u v`, and
`partOf hP v = {v}`, then `(G, P, Q)` is infeasible. -/
theorem not_isDPCPFeasible_of_singleton_adj_singleton (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) {u v : V} (hu : ({u} : Set V) ∈ P) (hv : v ∈ partOf hQ u)
    (hadj : G.Adj u v) (hpv : partOf hP v = {v}) : ¬ IsDPCPFeasible G P Q := by
  rintro ⟨_, c, hc⟩
  have hcu : (c u).isSome := hc.isSome_of_singleton_mem hu
  have hcv : (c v).isSome := hc.isSome_of_singleton_mem ((partOf_eq_singleton_iff hP).mp hpv)
  exact hc.not_isSome_of_adj_of_mem_part (partOf_mem hQ u) (mem_partOf hQ u) hv hadj hcu hcv

/-- Under the hypotheses of `not_isDPCPFeasible_of_singleton_adj_singleton`, the double-partition
chromatic number is `⊤`. -/
theorem doublePartitionChromaticNumber_eq_top_of_singleton_adj_singleton
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) {u v : V}
    (hu : ({u} : Set V) ∈ P) (hv : v ∈ partOf hQ u) (hadj : G.Adj u v)
    (hpv : partOf hP v = {v}) : doublePartitionChromaticNumber G P Q = ⊤ :=
  doublePartitionChromaticNumber_eq_top_iff.mpr
    (not_isDPCPFeasible_of_singleton_adj_singleton hP hQ hu hv hadj hpv)

/-- Second singleton reduction rule (`k`-colorability): if `{u} ∈ P`, `v ∈ partOf hQ u`,
`G.Adj u v`, and `(partOf hP v \ {v}).Nonempty`, then `v` cannot be colored in any valid solution,
so `k`-double-partition colorability is preserved and reflected upon deleting `v`. -/
theorem isDoublePartitionColorable_induce_compl_singleton_iff_of_adj
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) {u v : V}
    (hu : ({u} : Set V) ∈ P) (hv : v ∈ partOf hQ u) (hadj : G.Adj u v)
    (hpv : (partOf hP v \ {v}).Nonempty) {k : ℕ} :
    IsDoublePartitionColorable G P Q k ↔
      IsDoublePartitionColorable (G.induce {v}ᶜ) (restrictPartition P {v}ᶜ)
        (restrictPartition Q {v}ᶜ) k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hnotv : ¬ (c v).isSome := hc.not_isSome_of_adj_of_mem_part
      (partOf_mem hQ u) (mem_partOf hQ u) hv hadj (hc.isSome_of_singleton_mem hu)
    refine ⟨fun x ↦ c x.1, fun x y hxy a hcx hcy ↦ hc.1 hxy a hcx hcy, ?_, ?_⟩
    · rintro _ ⟨_, p, hp, rfl⟩
      obtain ⟨w, ⟨hwp, hcw⟩, huniq⟩ := hc.existsUnique_part hp
      have hwv : w ≠ v := fun h ↦ hnotv (h ▸ hcw)
      exact ⟨⟨w, hwv⟩, ⟨hwp, hcw⟩, fun x hx ↦ Subtype.ext (huniq x.1 hx)⟩
    · rintro _ ⟨_, q, hq, rfl⟩ x y hx hy a b hcx hcy
      exact hc.eq_of_mem_part hq hx hy hcx hcy
  · rintro ⟨c', hc'⟩
    classical
    let c : V → Option (Fin k) := fun w ↦ if hw : w ∈ ({v}ᶜ : Set V) then c' ⟨w, hw⟩ else none
    have hisSome : ∀ w : V, (c w).isSome ↔ ∃ hw : w ∈ ({v}ᶜ : Set V), (c' ⟨w, hw⟩).isSome := by
      intro w; dsimp only [c]; split_ifs with hw <;> simp [hw]
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x y hxy a hcx hcy
      dsimp only [c] at hcx hcy
      split_ifs at hcx with hx; split_ifs at hcy with hy
      have hxy' : (G.induce {v}ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact hc'.1 hxy' a hcx hcy
    · intro p hp
      have hp' : Subtype.val ⁻¹' p ∈ restrictPartition P {v}ᶜ :=
        ⟨preimage_compl_singleton_nonempty_of_diff_nonempty hP hpv hp, p, hp, rfl⟩
      obtain ⟨x, ⟨hxp, hcx⟩, huniq⟩ := hc'.existsUnique_part hp'
      refine ⟨x.1, ⟨hxp, (hisSome x.1).mpr ⟨x.2, hcx⟩⟩, fun w ⟨hwp, hcw⟩ ↦ ?_⟩
      obtain ⟨hw, hcw'⟩ := (hisSome w).mp hcw
      exact congrArg Subtype.val (huniq ⟨w, hw⟩ ⟨hwp, hcw'⟩)
    · intro q hq x y hxq hyq a b hcx hcy
      dsimp only [c] at hcx hcy
      split_ifs at hcx with hx; split_ifs at hcy with hy
      have hq' : Subtype.val ⁻¹' q ∈ restrictPartition Q {v}ᶜ := ⟨⟨⟨x, hx⟩, hxq⟩, q, hq, rfl⟩
      exact hc'.eq_of_mem_part hq' hxq hyq hcx hcy

/-- Second singleton reduction rule (feasibility): deleting a neighbor `v ∈ partOf hQ u` of a
singleton `{u} ∈ P` with `(partOf hP v \ {v}).Nonempty` preserves and reflects feasibility. -/
theorem isDPCPFeasible_induce_compl_singleton_iff_of_adj (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) {u v : V} (hu : ({u} : Set V) ∈ P) (hv : v ∈ partOf hQ u)
    (hadj : G.Adj u v) (hpv : (partOf hP v \ {v}).Nonempty) :
    IsDPCPFeasible G P Q ↔
      IsDPCPFeasible (G.induce {v}ᶜ) (restrictPartition P {v}ᶜ) (restrictPartition Q {v}ᶜ) :=
  exists_congr fun _ ↦
    isDoublePartitionColorable_induce_compl_singleton_iff_of_adj hP hQ hu hv hadj hpv

/-- Second singleton reduction rule (chromatic number): deleting a neighbor `v ∈ partOf hQ u` of a
singleton `{u} ∈ P` with `(partOf hP v \ {v}).Nonempty` preserves the double-partition chromatic
number. -/
theorem doublePartitionChromaticNumber_induce_compl_singleton_of_adj
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) {u v : V}
    (hu : ({u} : Set V) ∈ P) (hv : v ∈ partOf hQ u) (hadj : G.Adj u v)
    (hpv : (partOf hP v \ {v}).Nonempty) :
    doublePartitionChromaticNumber G P Q =
      doublePartitionChromaticNumber (G.induce {v}ᶜ) (restrictPartition P {v}ᶜ)
        (restrictPartition Q {v}ᶜ) := by
  simp only [doublePartitionChromaticNumber_def, Set.mem_ofPred_eq,
    isDoublePartitionColorable_induce_compl_singleton_iff_of_adj hP hQ hu hv hadj hpv]

/-- Finite-cardinality version of `doublePartitionChromaticNumber_induce_compl_singleton_of_adj`
under `2 ≤ (partOf hP v).ncard`. -/
theorem doublePartitionChromaticNumber_induce_compl_singleton_of_adj_of_ncard
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) {u v : V}
    (hu : ({u} : Set V) ∈ P) (hv : v ∈ partOf hQ u) (hadj : G.Adj u v)
    (hcard : 2 ≤ (partOf hP v).ncard) :
    doublePartitionChromaticNumber G P Q =
      doublePartitionChromaticNumber (G.induce {v}ᶜ) (restrictPartition P {v}ᶜ)
        (restrictPartition Q {v}ᶜ) :=
  doublePartitionChromaticNumber_induce_compl_singleton_of_adj hP hQ hu hv hadj
    (partOf_diff_singleton_nonempty_of_two_le_ncard hP hcard)

/-- The graph on `({v}ᶜ : Set V)` obtained by contracting vertex `v` into `u`: `v` is removed and
every neighbor of `v` different from `u` becomes adjacent to `u`. -/
def contractPairGraph (G : SimpleGraph V) (u v : V) : SimpleGraph ({v}ᶜ : Set V) where
  Adj x y :=
    x ≠ y ∧ ((x.1 = u ∧ (G.Adj u y.1 ∨ G.Adj v y.1)) ∨
      (y.1 = u ∧ (G.Adj u x.1 ∨ G.Adj v x.1)) ∨ (x.1 ≠ u ∧ y.1 ≠ u ∧ G.Adj x.1 y.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, match h with
    | Or.inl hx => Or.inr (Or.inl hx)
    | Or.inr (Or.inl hy) => Or.inl hy
    | Or.inr (Or.inr ⟨hx, hy, hadj⟩) => Or.inr (Or.inr ⟨hy, hx, hadj.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem contractPairGraph_def (G : SimpleGraph V) (u v : V) :
    (contractPairGraph G u v).Adj = fun x y ↦
      x ≠ y ∧ ((x.1 = u ∧ (G.Adj u y.1 ∨ G.Adj v y.1)) ∨
        (y.1 = u ∧ (G.Adj u x.1 ∨ G.Adj v x.1)) ∨ (x.1 ≠ u ∧ y.1 ≠ u ∧ G.Adj x.1 y.1)) := rfl

@[simp, grind =]
theorem contractPairGraph_adj {u v : V} {x y : ({v}ᶜ : Set V)} :
    (contractPairGraph G u v).Adj x y ↔
      x ≠ y ∧ ((x.1 = u ∧ (G.Adj u y.1 ∨ G.Adj v y.1)) ∨
        (y.1 = u ∧ (G.Adj u x.1 ∨ G.Adj v x.1)) ∨ (x.1 ≠ u ∧ y.1 ≠ u ∧ G.Adj x.1 y.1)) := Iff.rfl

/-- `G.induce {v}ᶜ` is a spanning subgraph of `contractPairGraph G u v`. -/
theorem induce_compl_singleton_le_contractPairGraph (G : SimpleGraph V) (u v : V) :
    G.induce {v}ᶜ ≤ contractPairGraph G u v := by
  intro x y hadj
  refine ⟨fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h), ?_⟩
  by_cases hxu : x.1 = u
  · exact Or.inl ⟨hxu, Or.inl (hxu ▸ hadj)⟩
  · by_cases hyu : y.1 = u
    · exact Or.inr (Or.inl ⟨hyu, Or.inl (hyu ▸ hadj.symm)⟩)
    · exact Or.inr (Or.inr ⟨hxu, hyu, hadj⟩)

/-- Third singleton reduction rule (`k`-colorability): if `{u} ∈ P`, `v ∈ partOf hQ u`, `v ≠ u`,
`¬ G.Adj u v`, and `partOf hP v = {v}`, then `u` and `v` receive the same color in every valid
coloring, so contracting `v` into `u` preserves and reflects `k`-double-partition colorability. -/
theorem isDoublePartitionColorable_contractPairGraph_iff_of_not_adj
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) {u v : V}
    (hu : ({u} : Set V) ∈ P) (hv : v ∈ partOf hQ u) (hne : v ≠ u) (hnadj : ¬ G.Adj u v)
    (hpv : partOf hP v = {v}) {k : ℕ} :
    IsDoublePartitionColorable G P Q k ↔
      IsDoublePartitionColorable (contractPairGraph G u v) (restrictPartition P {v}ᶜ)
        (restrictPartition Q {v}ᶜ) k := by
  have hsv : ({v} : Set V) ∈ P := (partOf_eq_singleton_iff hP).mp hpv
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hcuv : c u = c v := hc.color_eq_of_mem_part (partOf_mem hQ u) (mem_partOf hQ u) hv
      (hc.isSome_of_singleton_mem hu) (hc.isSome_of_singleton_mem hsv)
    refine ⟨fun x ↦ c x.1, ?_, ?_, ?_⟩
    · rintro x y ⟨-, hcases⟩ a hcx hcy
      rcases hcases with ⟨hxu, hadj | hadj⟩ | ⟨hyu, hadj | hadj⟩ | ⟨-, -, hadj⟩
      · exact hc.1 hadj a (hxu ▸ hcx) hcy
      · exact hc.1 hadj a (hcuv ▸ hxu ▸ hcx) hcy
      · exact hc.1 hadj.symm a hcx (hyu ▸ hcy)
      · exact hc.1 hadj.symm a hcx (hcuv ▸ hyu ▸ hcy)
      · exact hc.1 hadj a hcx hcy
    · rintro _ ⟨⟨x₀, hx₀⟩, p, hp, rfl⟩
      have hne_pv : p ≠ {v} := fun h ↦ x₀.2 (h ▸ hx₀)
      have hv_not : v ∉ p := notMem_of_singleton_mem_of_ne hP hsv hp hne_pv
      obtain ⟨w, ⟨hwp, hcw⟩, huniq⟩ := hc.existsUnique_part hp
      exact ⟨⟨w, fun hwv ↦ hv_not (hwv ▸ hwp)⟩, ⟨hwp, hcw⟩,
        fun x hx ↦ Subtype.ext (huniq x.1 hx)⟩
    · rintro _ ⟨_, q, hq, rfl⟩ x y hx hy a b hcx hcy
      exact hc.eq_of_mem_part hq hx hy hcx hcy
  · rintro ⟨c', hc'⟩
    classical
    let u' : ({v}ᶜ : Set V) := ⟨u, hne.symm⟩
    have hu'_mem : ({u'} : Set ({v}ᶜ : Set V)) ∈ restrictPartition P {v}ᶜ := by
      refine ⟨Set.singleton_nonempty u', {u}, hu, ?_⟩
      ext x; simp [u', Subtype.ext_iff]
    have hcu' : (c' u').isSome := hc'.isSome_of_singleton_mem hu'_mem
    let c : V → Option (Fin k) := fun w ↦ if hw : w ∈ ({v}ᶜ : Set V) then c' ⟨w, hw⟩ else c' u'
    have hc_compl : ∀ z : ({v}ᶜ : Set V), c z.1 = c' z := fun z ↦ by
      dsimp only [c]; split_ifs with hz
      · rfl
      · exact (hz z.2).elim
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x y hadj a hcx hcy
      dsimp only [c] at hcx hcy
      split_ifs at hcx with hx <;> split_ifs at hcy with hy
      · have hadjG' : (G.induce {v}ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
        exact hc'.1 (induce_compl_singleton_le_contractPairGraph G u v hadjG') a hcx hcy
      · have hy_eq : y = v := not_not.mp hy
        have hxu : x ≠ u := fun h ↦ hnadj (h ▸ hy_eq ▸ hadj)
        have hadj' : (contractPairGraph G u v).Adj ⟨x, hx⟩ u' :=
          ⟨fun h ↦ hxu (congrArg Subtype.val h),
            Or.inr (Or.inl ⟨rfl, Or.inr (hy_eq ▸ hadj.symm)⟩)⟩
        exact hc'.1 hadj' a hcx hcy
      · have hx_eq : x = v := not_not.mp hx
        have hyu : y ≠ u := fun h ↦ hnadj (hx_eq ▸ h ▸ hadj.symm)
        have hadj' : (contractPairGraph G u v).Adj u' ⟨y, hy⟩ :=
          ⟨fun h ↦ hyu.symm (congrArg Subtype.val h),
            Or.inl ⟨rfl, Or.inr (hx_eq ▸ hadj)⟩⟩
        exact hc'.1 hadj' a hcx hcy
      · exact (G.ne_of_adj hadj ((not_not.mp hx).trans (not_not.mp hy).symm)).elim
    · intro p hp
      by_cases hp_eq : p = {v}
      · subst hp_eq
        refine ⟨v, ⟨rfl, by simp [c, hcu']⟩, fun w ⟨hw, _⟩ ↦ Set.mem_singleton_iff.mp hw⟩
      · have hv_not : v ∉ p := notMem_of_singleton_mem_of_ne hP hsv hp hp_eq
        obtain ⟨w₀, hw₀⟩ := Setoid.nonempty_of_mem_partition hP hp
        have hp' : Subtype.val ⁻¹' p ∈ restrictPartition P {v}ᶜ :=
          ⟨⟨⟨w₀, fun h ↦ hv_not (h ▸ hw₀)⟩, hw₀⟩, p, hp, rfl⟩
        obtain ⟨x, ⟨hxp, hcx⟩, huniq⟩ := hc'.existsUnique_part hp'
        refine ⟨x.1, ⟨hxp, by rwa [hc_compl x]⟩, fun w ⟨hwp, hcw⟩ ↦ ?_⟩
        have hw : w ∈ ({v}ᶜ : Set V) := fun h ↦ hv_not (h ▸ hwp)
        exact congrArg Subtype.val (huniq ⟨w, hw⟩ ⟨hwp, by rwa [← hc_compl ⟨w, hw⟩]⟩)
    · intro q hq x y hxq hyq a b hcx hcy
      have hlift : ∀ z ∈ q, ∀ d, c z = some d →
          ∃ z' : ({v}ᶜ : Set V), z'.1 ∈ q ∧ c' z' = some d := by
        intro z hzq d hcz
        dsimp only [c] at hcz
        split_ifs at hcz with hz
        · exact ⟨⟨z, hz⟩, hzq, hcz⟩
        · have hzv : z = v := not_not.mp hz
          have hqu : q = partOf hQ u := (partOf_eq_of_mem hQ hq (hzv ▸ hzq)).symm.trans
            (partOf_eq_of_mem hQ (partOf_mem hQ u) hv)
          exact ⟨u', hqu ▸ mem_partOf hQ u, hcz⟩
      obtain ⟨x', hx'q, hcx'⟩ := hlift x hxq a hcx
      obtain ⟨y', hy'q, hcy'⟩ := hlift y hyq b hcy
      have hq' : Subtype.val ⁻¹' q ∈ restrictPartition Q {v}ᶜ := ⟨⟨x', hx'q⟩, q, hq, rfl⟩
      exact hc'.eq_of_mem_part hq' hx'q hy'q hcx' hcy'

/-- Third singleton reduction rule (feasibility): contracting a non-adjacent singleton pair
`{u}, {v} ∈ P` sharing `partOf hQ u` preserves and reflects feasibility. -/
theorem isDPCPFeasible_contractPairGraph_iff_of_not_adj (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) {u v : V} (hu : ({u} : Set V) ∈ P) (hv : v ∈ partOf hQ u)
    (hne : v ≠ u) (hnadj : ¬ G.Adj u v) (hpv : partOf hP v = {v}) :
    IsDPCPFeasible G P Q ↔
      IsDPCPFeasible (contractPairGraph G u v) (restrictPartition P {v}ᶜ)
        (restrictPartition Q {v}ᶜ) :=
  exists_congr fun _ ↦
    isDoublePartitionColorable_contractPairGraph_iff_of_not_adj hP hQ hu hv hne hnadj hpv

/-- Third singleton reduction rule (chromatic number): contracting a non-adjacent singleton pair
`{u}, {v} ∈ P` sharing `partOf hQ u` preserves the double-partition chromatic number. -/
theorem doublePartitionChromaticNumber_contractPairGraph_of_not_adj
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) {u v : V}
    (hu : ({u} : Set V) ∈ P) (hv : v ∈ partOf hQ u) (hne : v ≠ u) (hnadj : ¬ G.Adj u v)
    (hpv : partOf hP v = {v}) :
    doublePartitionChromaticNumber G P Q =
      doublePartitionChromaticNumber (contractPairGraph G u v) (restrictPartition P {v}ᶜ)
        (restrictPartition Q {v}ᶜ) := by
  simp only [doublePartitionChromaticNumber_def, Set.mem_ofPred_eq,
    isDoublePartitionColorable_contractPairGraph_iff_of_not_adj hP hQ hu hv hne hnadj hpv]

/-- Exact irreducible normal-form property: when `(G, P, Q)` is feasible and neither the
vertex-deletion rule nor the pair-contraction rule applies to any `{u} ∈ P` and
`v ∈ partOf hQ u \ {u}`, every `{u} ∈ P` has no neighbors in `partOf hQ u` and shares `partOf hQ u`
with no other singleton part of `P`. -/
theorem neighborSet_inter_partOf_eq_empty_and_notMem_of_irreducible
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) (hfeas : IsDPCPFeasible G P Q)
    (hno2 : ∀ u, ({u} : Set V) ∈ P → ∀ v ∈ partOf hQ u, v ≠ u →
      ¬ (G.Adj u v ∧ (partOf hP v \ {v}).Nonempty))
    (hno3 : ∀ u, ({u} : Set V) ∈ P → ∀ v ∈ partOf hQ u, v ≠ u →
      ¬ (¬ G.Adj u v ∧ partOf hP v = {v}))
    {u : V} (hu : ({u} : Set V) ∈ P) :
    G.neighborSet u ∩ partOf hQ u = ∅ ∧ ∀ v ∈ partOf hQ u \ {u}, ({v} : Set V) ∉ P := by
  have hdisj : G.neighborSet u ∩ partOf hQ u = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro v ⟨hadj, hv⟩
    have hne : v ≠ u := (G.ne_of_adj hadj).symm
    by_cases hpv : partOf hP v = {v}
    · exact not_isDPCPFeasible_of_singleton_adj_singleton hP hQ hu hv hadj hpv hfeas
    · have hdiff : (partOf hP v \ {v}).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        exact hpv (Set.Subset.antisymm (Set.sdiff_eq_empty.mp hemp)
          (Set.singleton_subset_iff.mpr (mem_partOf hP v)))
      exact hno2 u hu v hv hne ⟨hadj, hdiff⟩
  refine ⟨hdisj, fun v ⟨hv, hne⟩ hsv ↦ ?_⟩
  have hnadj : ¬ G.Adj u v := fun hadj ↦ Set.eq_empty_iff_forall_notMem.mp hdisj v ⟨hadj, hv⟩
  exact hno3 u hu v hv hne ⟨hnadj, (partOf_eq_singleton_iff hP).mpr hsv⟩

/-- Five-vertex graph with edges `{1, 2}`, `{3, 4}`, and `{1, 3}` showing that exhausting the
singleton preprocessing rules need not make `partOf hQ u` an independent set for `{u} ∈ P`. -/
def singletonCounterexampleGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u, v) ∈ ([(1, 2), (3, 4), (1, 3)] : List (Fin 5 × Fin 5)) ∨
    (v, u) ∈ ([(1, 2), (3, 4), (1, 3)] : List (Fin 5 × Fin 5))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `singletonCounterexampleGraph`. -/
instance instDecidableRelSingletonCounterexampleAdj :
    DecidableRel singletonCounterexampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u, v) ∈ _ ∨ (v, u) ∈ _))

/-- First partition `{{0}, {1, 2}, {3, 4}}` on `Fin 5` for the singleton-rule counterexample. -/
def singletonCounterexampleP : Set (Set (Fin 5)) := {{0}, {1, 2}, {3, 4}}

/-- Second partition `{{0, 1, 3}, {2}, {4}}` on `Fin 5` for the singleton-rule counterexample. -/
def singletonCounterexampleQ : Set (Set (Fin 5)) := {{0, 1, 3}, {2}, {4}}

/-- `singletonCounterexampleP` is a partition of `Fin 5`. -/
theorem isPartition_singletonCounterexampleP : Setoid.IsPartition singletonCounterexampleP := by
  let idx : Fin 5 → Fin 3 := fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2
  have h0 : {v : Fin 5 | idx v = 0} = {0} := by ext v; fin_cases v <;> simp [idx]
  have h1 : {v : Fin 5 | idx v = 1} = {1, 2} := by ext v; fin_cases v <;> simp [idx]
  have h2 : {v : Fin 5 | idx v = 2} = {3, 4} := by ext v; fin_cases v <;> simp [idx]
  have heq : singletonCounterexampleP = Set.range fun i ↦ {v : Fin 5 | idx v = i} := by
    ext p
    simp only [singletonCounterexampleP, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases h with rfl | rfl | rfl
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    · subst hi; fin_cases i
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  rw [heq]
  exact isPartition_fibers idx (by decide)

/-- `singletonCounterexampleQ` is a partition of `Fin 5`. -/
theorem isPartition_singletonCounterexampleQ : Setoid.IsPartition singletonCounterexampleQ := by
  let idx : Fin 5 → Fin 3 := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 2
  have h0 : {v : Fin 5 | idx v = 0} = {0, 1, 3} := by ext v; fin_cases v <;> simp [idx]
  have h1 : {v : Fin 5 | idx v = 1} = {2} := by ext v; fin_cases v <;> simp [idx]
  have h2 : {v : Fin 5 | idx v = 2} = {4} := by ext v; fin_cases v <;> simp [idx]
  have heq : singletonCounterexampleQ = Set.range fun i ↦ {v : Fin 5 | idx v = i} := by
    ext p
    simp only [singletonCounterexampleQ, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases h with rfl | rfl | rfl
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    · subst hi; fin_cases i
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  rw [heq]
  exact isPartition_fibers idx (by decide)

/-- Every part of `singletonCounterexampleP` induces a clique in `singletonCounterexampleGraph`. -/
theorem isClique_singletonCounterexampleP :
    ∀ p ∈ singletonCounterexampleP, singletonCounterexampleGraph.IsClique p := by
  rintro p (rfl | rfl | rfl) u hu v hv hne <;>
    (simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv;
     rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
       first | contradiction | decide)

/-- The 5-vertex counterexample instance is feasible (in fact 1-colorable via `{0, 2, 4}`). -/
theorem isDPCPFeasible_singletonCounterexample :
    IsDPCPFeasible singletonCounterexampleGraph singletonCounterexampleP
      singletonCounterexampleQ := by
  refine ⟨1, ?_⟩
  let s : Finset (Fin 5) := {0, 2, 4}
  have hrep : IsRepresentativeSet singletonCounterexampleP (s : Set (Fin 5)) := by
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, ⟨by decide, rfl⟩, fun v hv ↦ hv.2⟩
    · refine ⟨2, ⟨by decide, by simp⟩, fun v ⟨hvW, hvp⟩ ↦ ?_⟩
      fin_cases v <;> simp_all [s]
    · refine ⟨4, ⟨by decide, by simp⟩, fun v ⟨hvW, hvp⟩ ↦ ?_⟩
      fin_cases v <;> simp_all [s]
  have hno_adj : ∀ u ∈ s, ∀ v ∈ s, ¬ singletonCounterexampleGraph.Adj u v := by decide
  have hind : singletonCounterexampleGraph.IsIndepSet (s : Set (Fin 5)) :=
    fun u hu v hv _ ↦ hno_adj u hu v hv
  exact hrep.isDoublePartitionColorable_one_of_isIndepSet hind

private lemma singleton_not_pair {V : Type*} {x a b : V} (hab : a ≠ b)
    (h : ({x} : Set V) = {a, b}) : False := by
  have ha : a ∈ ({x} : Set V) := h.symm ▸ by simp
  have hb : b ∈ ({x} : Set V) := h.symm ▸ by simp
  exact hab ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)

/-- None of the three singleton preprocessing rules applies to `(singletonCounterexampleGraph,
singletonCounterexampleP, singletonCounterexampleQ)`. -/
theorem singletonCounterexample_irreducible {u v : Fin 5}
    (hu : ({u} : Set (Fin 5)) ∈ singletonCounterexampleP)
    (hv : v ∈ partOf isPartition_singletonCounterexampleQ u) (hne : v ≠ u) :
    ¬ singletonCounterexampleGraph.Adj u v ∧
      partOf isPartition_singletonCounterexampleP v ≠ {v} := by
  have hu0 : u = 0 := by
    rcases hu with h | h | h
    · exact Set.singleton_injective h
    · exact (singleton_not_pair (by decide) h).elim
    · exact (singleton_not_pair (by decide) h).elim
  subst hu0
  have hq0 : partOf isPartition_singletonCounterexampleQ 0 = {0, 1, 3} :=
    partOf_eq_of_mem isPartition_singletonCounterexampleQ (by simp [singletonCounterexampleQ])
      (by simp)
  rw [hq0] at hv
  have hno0 : ∀ w : Fin 5, ¬ singletonCounterexampleGraph.Adj 0 w := by decide
  refine ⟨hno0 v, fun hpv ↦ ?_⟩
  have hsv : ({v} : Set (Fin 5)) ∈ singletonCounterexampleP :=
    (partOf_eq_singleton_iff isPartition_singletonCounterexampleP).mp hpv
  rcases hsv with h | h | h
  · exact hne (Set.singleton_injective h)
  · exact singleton_not_pair (by decide) h
  · exact singleton_not_pair (by decide) h

/-- Although `{0} ∈ singletonCounterexampleP` and no singleton reduction rule applies, the part
`partOf isPartition_singletonCounterexampleQ 0 = {0, 1, 3}` is not an independent set in
`singletonCounterexampleGraph` because `1` and `3` are adjacent. -/
theorem not_isIndepSet_partOf_zero_singletonCounterexample :
    ({0} : Set (Fin 5)) ∈ singletonCounterexampleP ∧
      ¬ singletonCounterexampleGraph.IsIndepSet
        (partOf isPartition_singletonCounterexampleQ 0) := by
  refine ⟨by simp [singletonCounterexampleP], fun hind ↦ ?_⟩
  have hq0 : partOf isPartition_singletonCounterexampleQ 0 = {0, 1, 3} :=
    partOf_eq_of_mem isPartition_singletonCounterexampleQ (by simp [singletonCounterexampleQ])
      (by simp)
  rw [hq0] at hind
  exact hind (by simp : (1 : Fin 5) ∈ ({0, 1, 3} : Set (Fin 5)))
    (by simp : (3 : Fin 5) ∈ ({0, 1, 3} : Set (Fin 5))) (by decide)
    (by decide : singletonCounterexampleGraph.Adj 1 3)

end SingletonPreprocessing

/-! ### 2. Seven-Vertex Inline-TikZ Feasibility Example -/

section FeasibilityExample

/-- Seven-vertex graph with 11 edges illustrating the stability-number feasibility characterization
on `feasibilityGraph`. -/
def feasibilityExampleGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u, v) ∈ ([(0, 2), (0, 3), (1, 3), (1, 2), (2, 4), (1, 4),
      (0, 5), (3, 5), (4, 5), (4, 6), (5, 6)] : List (Fin 7 × Fin 7)) ∨
    (v, u) ∈ ([(0, 2), (0, 3), (1, 3), (1, 2), (2, 4), (1, 4),
      (0, 5), (3, 5), (4, 5), (4, 6), (5, 6)] : List (Fin 7 × Fin 7))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `feasibilityExampleGraph`. -/
instance instDecidableRelFeasibilityExampleAdj :
    DecidableRel feasibilityExampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u, v) ∈ _ ∨ (v, u) ∈ _))

/-- First partition `{{4, 5, 6}, {0, 3}, {1, 2}}` on `Fin 7` for the feasibility example. -/
def feasibilityExampleP : Set (Set (Fin 7)) := {{4, 5, 6}, {0, 3}, {1, 2}}

/-- Second partition `{{6}, {1, 4}, {0, 5}, {2, 3}}` on `Fin 7` for the feasibility example. -/
def feasibilityExampleQ : Set (Set (Fin 7)) := {{6}, {1, 4}, {0, 5}, {2, 3}}

/-- `feasibilityExampleP` is a partition of `Fin 7`. -/
theorem isPartition_feasibilityExampleP : Setoid.IsPartition feasibilityExampleP := by
  let idx : Fin 7 → Fin 3 := fun | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 0
  have h0 : {v : Fin 7 | idx v = 0} = {4, 5, 6} := by ext v; fin_cases v <;> simp [idx]
  have h1 : {v : Fin 7 | idx v = 1} = {0, 3} := by ext v; fin_cases v <;> simp [idx]
  have h2 : {v : Fin 7 | idx v = 2} = {1, 2} := by ext v; fin_cases v <;> simp [idx]
  have heq : feasibilityExampleP = Set.range fun i ↦ {v : Fin 7 | idx v = i} := by
    ext p
    simp only [feasibilityExampleP, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  rw [heq]
  exact isPartition_fibers idx (by decide)

/-- `feasibilityExampleQ` is a partition of `Fin 7`. -/
theorem isPartition_feasibilityExampleQ : Setoid.IsPartition feasibilityExampleQ := by
  let idx : Fin 7 → Fin 4 := fun | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 3 | 4 => 1 | 5 => 2 | 6 => 0
  have h0 : {v : Fin 7 | idx v = 0} = {6} := by ext v; fin_cases v <;> simp [idx]
  have h1 : {v : Fin 7 | idx v = 1} = {1, 4} := by ext v; fin_cases v <;> simp [idx]
  have h2 : {v : Fin 7 | idx v = 2} = {0, 5} := by ext v; fin_cases v <;> simp [idx]
  have h3 : {v : Fin 7 | idx v = 3} = {2, 3} := by ext v; fin_cases v <;> simp [idx]
  have heq : feasibilityExampleQ = Set.range fun i ↦ {v : Fin 7 | idx v = i} := by
    ext p
    simp only [feasibilityExampleQ, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
  rw [heq]
  exact isPartition_fibers idx (by decide)

/-- Every part in `feasibilityExampleP` induces a clique in `feasibilityExampleGraph`. -/
theorem isClique_feasibilityExampleP :
    ∀ p ∈ feasibilityExampleP, feasibilityExampleGraph.IsClique p := by
  rintro p (rfl | rfl | rfl) u hu v hv hne <;>
    (simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv;
     rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
       first | contradiction | decide)

/-- `feasibilityExampleP` has `3` parts. -/
theorem ncard_feasibilityExampleP : feasibilityExampleP.ncard = 3 := by
  have h01 : ({4, 5, 6} : Set (Fin 7)) ≠ {0, 3} := fun h ↦ by
    have : (4 : Fin 7) ∈ ({0, 3} : Set (Fin 7)) := h ▸ by simp
    simp at this
  have h02 : ({4, 5, 6} : Set (Fin 7)) ≠ {1, 2} := fun h ↦ by
    have : (4 : Fin 7) ∈ ({1, 2} : Set (Fin 7)) := h ▸ by simp
    simp at this
  have h12 : ({0, 3} : Set (Fin 7)) ≠ {1, 2} := fun h ↦ by
    have : (0 : Fin 7) ∈ ({1, 2} : Set (Fin 7)) := h ▸ by simp
    simp at this
  simp [feasibilityExampleP, Set.ncard_insert_of_notMem, h01, h02, h12]

/-- The auxiliary feasibility graph of the 7-vertex example has stability number `3`. -/
theorem indepNum_feasibilityGraph_feasibilityExample :
    (feasibilityGraph feasibilityExampleGraph feasibilityExampleP feasibilityExampleQ).indepNum =
      3 := by
  refine le_antisymm ?_ ?_
  · exact (indepNum_feasibilityGraph_le_ncard isPartition_feasibilityExampleP
      isClique_feasibilityExampleP).trans_eq ncard_feasibilityExampleP
  · let s : Finset (Fin 7) := {2, 3, 6}
    have hno_adj : ∀ u ∈ s, ∀ v ∈ s, ¬ feasibilityExampleGraph.Adj u v := by decide
    have hs : (feasibilityGraph feasibilityExampleGraph feasibilityExampleP
        feasibilityExampleQ).IsIndepSet (s : Set (Fin 7)) :=
      fun u hu v hv _ hadj ↦ hno_adj u hu v hv hadj.1
    calc
      3 = s.card := by decide
      _ ≤ _ := hs.card_le_indepNum

/-- The 7-vertex example instance is DPCP feasible. -/
theorem isDPCPFeasible_feasibilityExample :
    IsDPCPFeasible feasibilityExampleGraph feasibilityExampleP feasibilityExampleQ :=
  (isDPCPFeasible_iff_indepNum_feasibilityGraph_eq isPartition_feasibilityExampleP
    isPartition_feasibilityExampleQ isClique_feasibilityExampleP).mpr
    (indepNum_feasibilityGraph_feasibilityExample.trans ncard_feasibilityExampleP.symm)

end FeasibilityExample

end Papers.arxiv_2610_09154
