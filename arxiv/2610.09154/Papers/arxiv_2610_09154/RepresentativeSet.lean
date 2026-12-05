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

public import Papers.arxiv_2610_09154.Defs

/-!
# Representative Sets, Quotient Chromatic Formula, and Stability Feasibility Criterion

This module formalizes sets of representatives, feasible sets of representatives, single-part
boundary regimes, the smallest infeasible DPCP instance on `K₂`, the contracted quotient graph
`G[W]/Q` characterization of the double-partition chromatic number, and the polynomial-size
auxiliary-graph stability-number characterization of DPCP feasibility from `arXiv:2610.09154v1`
under standard Lean axioms.

## Main declarations

- **Representative sets (`Papers.arxiv_2610_09154`)**:
  `IsRepresentativeSet`, `isRepresentativeSet_iff_ncard_inter_eq_one`,
  `IsRepresentativeSet.ncard_eq`, `IsFeasibleRepresentativeSet`, `activeParts`,
  `IsDoublePartitionColoring.isFeasibleRepresentativeSet_coloredSet`,
  `IsFeasibleRepresentativeSet.exists_isDoublePartitionColoring`,
  `isDPCPFeasible_iff_exists_feasibleRepresentativeSet`,
  `IsDPCPFeasible.doublePartitionChromaticNumber_le_min_ncard`,
  `isPartitionColorable_ncard`, `partitionChromaticNumber_le_ncard`.
- **Single-part boundary regimes & minimal infeasible instance (`Papers.arxiv_2610_09154`)**:
  `isDPCPFeasible_singleton_univ_left`, `doublePartitionChromaticNumber_singleton_univ_left`,
  `indepNum_le_ncard_of_forall_isClique`, `isDPCPFeasible_singleton_univ_right_iff`,
  `doublePartitionChromaticNumber_singleton_univ_right_of_feasible`,
  `not_isDPCPFeasible_top_fin_two_singleton_univ`,
  `doublePartitionChromaticNumber_top_fin_two_singleton_univ`, `isDPCPFeasible_of_subsingleton`.
- **Contracted quotient graph & two-step optimization formula (`Papers.arxiv_2610_09154`)**:
  `quotientGraph`, `isDoublePartitionColorable_iff_exists_quotientGraph_colorable`,
  `doublePartitionChromaticNumber_eq_iInf_quotientGraph`,
  `IsDPCPFeasible.exists_feasibleRepresentativeSet_chromaticNumber_eq`.
- **Auxiliary feasibility graph & stability number criterion (`Papers.arxiv_2610_09154`)**:
  `feasibilityGraph`, `indepNum_feasibilityGraph_le_ncard`,
  `isDPCPFeasible_iff_indepNum_feasibilityGraph_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{nm_igual1}` (lines 637–642): single-part boundary regimes `P = {Set.univ}` and
  `Q = {Set.univ}` (`isDPCPFeasible_singleton_univ_left`,
  `doublePartitionChromaticNumber_singleton_univ_left`, `indepNum_le_ncard_of_forall_isClique`,
  `isDPCPFeasible_singleton_univ_right_iff`,
  `doublePartitionChromaticNumber_singleton_univ_right_of_feasible`).
- `\label{sec:feasibility:DPCP}` and `\label{lemma.feasible.solutions}` (lines 802–823): smallest
  infeasible DPCP instance on `K₂`, sets of representatives (`IsRepresentativeSet`,
  `IsFeasibleRepresentativeSet`), and feasibility equivalence.
- `\label{prop.2.step.heuristic}` (lines 831–848): contracted quotient graph `quotientGraph`
  (`G[W]/Q`) and minimum chromatic number identity
  `doublePartitionChromaticNumber_eq_iInf_quotientGraph` and
  `IsDPCPFeasible.exists_feasibleRepresentativeSet_chromaticNumber_eq`.
- `\label{Gtilde}` (lines 856–868): auxiliary graph `feasibilityGraph` (`\tilde{G}`) and stability
  characterization `isDPCPFeasible_iff_indepNum_feasibilityGraph_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph

/-! ### 1. Sets of Representatives and Feasible Sets of Representatives -/

section Representatives

variable {V α : Type*} {G : SimpleGraph V} {P Q : Set (Set V)} {W : Set V}

/-- A subset `W : Set V` is a *set of representatives* of `P` if it intersects every `p ∈ P` in
a unique vertex. -/
def IsRepresentativeSet (P : Set (Set V)) (W : Set V) : Prop :=
  ∀ p ∈ P, ∃! v : V, v ∈ W ∧ v ∈ p

theorem isRepresentativeSet_def (P : Set (Set V)) (W : Set V) :
    IsRepresentativeSet P W = (∀ p ∈ P, ∃! v : V, v ∈ W ∧ v ∈ p) := rfl

@[grind =]
theorem isRepresentativeSet_iff :
    IsRepresentativeSet P W ↔ ∀ p ∈ P, ∃! v : V, v ∈ W ∧ v ∈ p := Iff.rfl

/-- `W` is a set of representatives of `P` if and only if `(W ∩ p).ncard = 1` for all `p ∈ P`. -/
theorem isRepresentativeSet_iff_ncard_inter_eq_one :
    IsRepresentativeSet P W ↔ ∀ p ∈ P, (W ∩ p).ncard = 1 := by
  refine forall₂_congr fun p _ ↦ ?_
  rw [Set.ncard_eq_one]
  refine ⟨fun ⟨v, hv, huniq⟩ ↦ ⟨v, Set.ext fun u ↦
      ⟨fun hu ↦ Set.mem_singleton_iff.mpr (huniq u hu),
       fun hu ↦ Set.mem_singleton_iff.mp hu ▸ hv⟩⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  have hmem : ∀ u : V, u ∈ W ∧ u ∈ p ↔ u = v := fun u ↦ by
    change u ∈ W ∩ p ↔ u = v; rw [hv, Set.mem_singleton_iff]
  exact ⟨v, (hmem v).mpr rfl, fun u hu ↦ (hmem u).mp hu⟩

/-- If `P` partitions `V` and `W` is a set of representatives of `P`, then `partOf hP` maps `W`
bijectively onto `P`. -/
theorem IsRepresentativeSet.bijOn_partOf (hP : Setoid.IsPartition P)
    (hW : IsRepresentativeSet P W) : Set.BijOn (partOf hP) W P := by
  refine ⟨fun w _ ↦ partOf_mem hP w, fun u hu v hv huv ↦ ?_, fun p hp ↦ ?_⟩
  · exact (hW (partOf hP v) (partOf_mem hP v)).unique
      ⟨hu, huv ▸ mem_partOf hP u⟩ ⟨hv, mem_partOf hP v⟩
  · obtain ⟨v, ⟨hvW, hvp⟩, -⟩ := hW p hp
    exact ⟨v, hvW, partOf_eq_of_mem hP hp hvp⟩

/-- For any partition `P` of `V` and representative set `W` of `P`, `W.ncard = P.ncard`. -/
theorem IsRepresentativeSet.ncard_eq (hP : Setoid.IsPartition P)
    (hW : IsRepresentativeSet P W) : W.ncard = P.ncard := (hW.bijOn_partOf hP).ncard_eq

/-- Every partition `P` of `V` admits a set of representatives. -/
theorem exists_isRepresentativeSet (hP : Setoid.IsPartition P) :
    ∃ W : Set V, IsRepresentativeSet P W := by
  let rep : P → V := fun p ↦ (Setoid.nonempty_of_mem_partition hP p.2).choose
  have hmem : ∀ p : P, rep p ∈ p.1 := fun p ↦ (Setoid.nonempty_of_mem_partition hP p.2).choose_spec
  refine ⟨Set.range rep, fun p hp ↦ ⟨rep ⟨p, hp⟩, ⟨⟨⟨p, hp⟩, rfl⟩, hmem ⟨p, hp⟩⟩, ?_⟩⟩
  rintro v ⟨⟨q, rfl⟩, hvp⟩
  congr 1; exact Subtype.ext (Setoid.eq_of_mem_eqv_class hP.2 q.2 (hmem q) hp hvp)

/-- An independent representative set `W` of `P` yields a 1-color double-partition coloring for any
`Q`. -/
theorem IsRepresentativeSet.isDoublePartitionColorable_one_of_isIndepSet
    (hW : IsRepresentativeSet P W) (hind : G.IsIndepSet W) :
    IsDoublePartitionColorable G P Q 1 := by
  classical
  let c : V → Option (Fin 1) := fun v ↦ if v ∈ W then some 0 else none
  refine ⟨c, ?_, fun p hp ↦ ?_, fun _ _ _ _ _ _ a b _ _ ↦ Subsingleton.elim a b⟩
  · intro u v hadj _ hcu hcv
    dsimp only [c] at hcu hcv
    split_ifs at hcu with hu; split_ifs at hcv with hv
    exact hind hu hv (G.ne_of_adj hadj) hadj
  · obtain ⟨v, ⟨hvW, hvp⟩, huniq⟩ := hW p hp
    refine ⟨v, ⟨hvp, by simp [c, hvW]⟩, fun u ⟨hup, hcu⟩ ↦ huniq u ⟨?_, hup⟩⟩
    dsimp only [c] at hcu
    split_ifs at hcu with huW
    · exact huW
    · simp at hcu

/-- A subset `W : Set V` is a *feasible set of representatives* for `(G, P, Q)` if `W` is a set
of representatives of `P` and `W ∩ q` is an independent set in `G` for every `q ∈ Q`. -/
def IsFeasibleRepresentativeSet (G : SimpleGraph V) (P Q : Set (Set V)) (W : Set V) : Prop :=
  IsRepresentativeSet P W ∧ ∀ q ∈ Q, G.IsIndepSet (W ∩ q)

theorem isFeasibleRepresentativeSet_def (G : SimpleGraph V) (P Q : Set (Set V)) (W : Set V) :
    IsFeasibleRepresentativeSet G P Q W =
      (IsRepresentativeSet P W ∧ ∀ q ∈ Q, G.IsIndepSet (W ∩ q)) := rfl

@[grind =]
theorem isFeasibleRepresentativeSet_iff :
    IsFeasibleRepresentativeSet G P Q W ↔
      IsRepresentativeSet P W ∧ ∀ q ∈ Q, G.IsIndepSet (W ∩ q) := Iff.rfl

/-- The subset of parts `q ∈ Q` intersecting `W` nonemptily. -/
def activeParts (Q : Set (Set V)) (W : Set V) : Set (Set V) := {q ∈ Q | (W ∩ q).Nonempty}

theorem activeParts_def (Q : Set (Set V)) (W : Set V) :
    activeParts Q W = {q ∈ Q | (W ∩ q).Nonempty} := rfl

@[simp, grind =]
theorem mem_activeParts_iff {q : Set V} :
    q ∈ activeParts Q W ↔ q ∈ Q ∧ (W ∩ q).Nonempty := Iff.rfl

theorem activeParts_subset : activeParts Q W ⊆ Q := fun _ h ↦ h.1

/-- For a partition `Q`, the active parts of `Q` meeting `W` are precisely `partOf hQ '' W`. -/
theorem activeParts_eq_image_partOf (hQ : Setoid.IsPartition Q) :
    activeParts Q W = partOf hQ '' W := by
  ext q; simp only [mem_activeParts_iff, Set.mem_image]
  exact ⟨fun ⟨hq, w, hwW, hwq⟩ ↦ ⟨w, hwW, partOf_eq_of_mem hQ hq hwq⟩,
    fun ⟨w, hwW, hqw⟩ ↦ hqw ▸ ⟨partOf_mem hQ w, w, hwW, mem_partOf hQ w⟩⟩

/-- When `V` is finite and `P, Q` partition `V`, the number of `Q`-parts meeting a representative
set `W` of `P` is at most `min P.ncard Q.ncard`. -/
theorem IsRepresentativeSet.ncard_activeParts_le_min [Finite V]
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) (hW : IsRepresentativeSet P W) :
    (activeParts Q W).ncard ≤ min P.ncard Q.ncard := by
  refine le_min ?_ (Set.ncard_le_ncard activeParts_subset)
  rw [activeParts_eq_image_partOf hQ, ← hW.ncard_eq hP]
  exact Set.ncard_image_le (Set.toFinite W)

/-- The set of colored vertices of any double-partition coloring is a feasible set of
representatives. -/
theorem IsDoublePartitionColoring.isFeasibleRepresentativeSet_coloredSet {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) :
    IsFeasibleRepresentativeSet G P Q (coloredSet c) := by
  refine ⟨fun p hp ↦ ?_, fun q hq u hu v hv _ hadj ↦ ?_⟩
  · obtain ⟨v, ⟨hvp, hcv⟩, huniq⟩ := hc.existsUnique_part hp
    exact ⟨v, ⟨hcv, hvp⟩, fun w ⟨hcw, hwp⟩ ↦ huniq w ⟨hwp, hcw⟩⟩
  · exact hc.not_isSome_of_adj_of_mem_part hq hu.2 hv.2 hadj hu.1 hv.1

/-- Given a partition `Q` of `V` and a feasible set of representatives `W`, assigning to each
`v ∈ W` its active part `partOf hQ v ∈ activeParts Q W` defines a double-partition coloring with
`coloredSet` equal to `W` and using every active part as a color. -/
theorem IsFeasibleRepresentativeSet.exists_coloring_activeParts
    (hQ : Setoid.IsPartition Q) (hW : IsFeasibleRepresentativeSet G P Q W) :
    ∃ c : V → Option (activeParts Q W),
      IsDoublePartitionColoring G P Q c ∧ coloredSet c = W ∧ usedColors c = Set.univ := by
  classical
  let c : V → Option (activeParts Q W) := fun v ↦
    if hv : v ∈ W then some ⟨partOf hQ v, partOf_mem hQ v, v, hv, mem_partOf hQ v⟩ else none
  have hisSome : ∀ v : V, (c v).isSome ↔ v ∈ W := fun v ↦ by
    dsimp only [c]; split_ifs with hv <;> simp [hv]
  refine ⟨c, ⟨?_, ?_, ?_⟩, Set.ext hisSome, ?_⟩
  · intro u v hadj _ hcu hcv
    dsimp only [c] at hcu hcv; split_ifs at hcu with hu; split_ifs at hcv with hv
    rw [Option.some.injEq] at hcu hcv
    have hpart : partOf hQ u = partOf hQ v := congrArg Subtype.val (hcu.trans hcv.symm)
    exact hW.2 (partOf hQ u) (partOf_mem hQ u) ⟨hu, mem_partOf hQ u⟩
      ⟨hv, hpart ▸ mem_partOf hQ v⟩ (G.ne_of_adj hadj) hadj
  · intro p hp
    obtain ⟨v, ⟨hvW, hvp⟩, huniq⟩ := hW.1 p hp
    exact ⟨v, ⟨hvp, (hisSome v).mpr hvW⟩, fun u ⟨hup, hcu⟩ ↦ huniq u ⟨(hisSome u).mp hcu, hup⟩⟩
  · intro q hq u v huq hvq x y hcu hcv
    dsimp only [c] at hcu hcv; split_ifs at hcu with huW; split_ifs at hcv with hvW
    rw [Option.some.injEq] at hcu hcv
    have hx : x.1 = q := (congrArg Subtype.val hcu).symm.trans (partOf_eq_of_mem hQ hq huq)
    have hy : y.1 = q := (congrArg Subtype.val hcv).symm.trans (partOf_eq_of_mem hQ hq hvq)
    exact Subtype.ext (hx.trans hy.symm)
  · ext ⟨q, hq, w, hwW, hwq⟩
    simp only [mem_usedColors_iff, Set.mem_univ, iff_true]
    refine ⟨w, ?_⟩
    simp only [c, hwW, ↓reduceDIte, Option.some.injEq]
    exact Subtype.ext (partOf_eq_of_mem hQ hq hwq)

/-- On a finite vertex type `V`, any feasible set of representatives `W` induces a
double-partition coloring into `Fin (activeParts Q W).ncard` with `coloredSet c = W`. -/
theorem IsFeasibleRepresentativeSet.exists_isDoublePartitionColoring [Finite V]
    (hQ : Setoid.IsPartition Q) (hW : IsFeasibleRepresentativeSet G P Q W) :
    ∃ c : V → Option (Fin (activeParts Q W).ncard),
      IsDoublePartitionColoring G P Q c ∧ coloredSet c = W := by
  obtain ⟨c₀, hc₀, hcol, hused⟩ := hW.exists_coloring_activeParts hQ
  have hcard : (usedColors c₀).ncard = (activeParts Q W).ncard := by
    rw [hused, Set.ncard_univ, Nat.card_coe_set_eq]
  obtain ⟨c, hc, hcol', -⟩ := hc₀.exists_fin_of_ncard_usedColors_eq (finite_usedColors c₀) hcard
  exact ⟨c, hc, hcol'.trans hcol⟩

/-- On a finite vertex type `V` with partitions `P` and `Q`, any feasible set of representatives
`W` induces a double-partition coloring into `Fin (min P.ncard Q.ncard)` with `coloredSet c = W`. -/
theorem IsFeasibleRepresentativeSet.exists_isDoublePartitionColoring_min [Finite V]
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    (hW : IsFeasibleRepresentativeSet G P Q W) :
    ∃ c : V → Option (Fin (min P.ncard Q.ncard)),
      IsDoublePartitionColoring G P Q c ∧ coloredSet c = W := by
  obtain ⟨c, hc, hcol⟩ := hW.exists_isDoublePartitionColoring hQ
  have hle := hW.1.ncard_activeParts_le_min hP hQ
  exact ⟨fun v ↦ (c v).map (Fin.castLE hle), hc.map_injective (Fin.castLE_injective hle),
    (coloredSet_map _ c).trans hcol⟩

/-- On a finite vertex type `V` with partition `Q`, `(G, P, Q)` is feasible if and only if it
admits a feasible set of representatives. -/
theorem isDPCPFeasible_iff_exists_feasibleRepresentativeSet [Finite V]
    (hQ : Setoid.IsPartition Q) :
    IsDPCPFeasible G P Q ↔ ∃ W : Set V, IsFeasibleRepresentativeSet G P Q W := by
  refine ⟨fun ⟨_, c, hc⟩ ↦ ⟨coloredSet c, hc.isFeasibleRepresentativeSet_coloredSet⟩, ?_⟩
  rintro ⟨W, hW⟩
  obtain ⟨c, hc, -⟩ := hW.exists_isDoublePartitionColoring hQ
  exact ⟨_, c, hc⟩

/-- Every feasible finite DPCP instance `(G, P, Q)` satisfies
`doublePartitionChromaticNumber G P Q ≤ min P.ncard Q.ncard`. -/
theorem IsDPCPFeasible.doublePartitionChromaticNumber_le_min_ncard [Finite V]
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) (hfeas : IsDPCPFeasible G P Q) :
    doublePartitionChromaticNumber G P Q ≤ min P.ncard Q.ncard := by
  obtain ⟨W, hW⟩ := (isDPCPFeasible_iff_exists_feasibleRepresentativeSet hQ).mp hfeas
  obtain ⟨c, hc, -⟩ := hW.exists_isDoublePartitionColoring_min hP hQ
  exact doublePartitionChromaticNumber_le_iff.mpr ⟨c, hc⟩

/-- Every finite PCP instance `(G, P)` with `hP : Setoid.IsPartition P` is colorable with `P.ncard`
colors. -/
theorem isPartitionColorable_ncard [Finite V] (hP : Setoid.IsPartition P) :
    IsPartitionColorable G P P.ncard := by
  obtain ⟨W, hW⟩ := exists_isRepresentativeSet hP
  have hfeasW : IsFeasibleRepresentativeSet G P (singletonPartition V) W := ⟨hW, fun q hq ↦ by
    obtain ⟨v, rfl⟩ := mem_singletonPartition_iff.mp hq
    exact (Set.subsingleton_singleton.anti Set.inter_subset_right).pairwise _⟩
  obtain ⟨c, hc, -⟩ :=
    hfeasW.exists_isDoublePartitionColoring_min hP (isPartition_singletonPartition V)
  exact (isDoublePartitionColorable_singleton_right.mp ⟨c, hc⟩).mono (min_le_left _ _)

/-- On a finite graph `G` with vertex partition `P`, `partitionChromaticNumber G P ≤ P.ncard`. -/
theorem partitionChromaticNumber_le_ncard [Finite V] (hP : Setoid.IsPartition P) :
    partitionChromaticNumber G P ≤ P.ncard :=
  partitionChromaticNumber_le_iff.mpr (isPartitionColorable_ncard hP)

end Representatives

/-! ### 2. Single-Part Boundary Regimes and Minimal Infeasible Instance -/

section SinglePartAndMinimalInfeasible

variable {V : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- On any nonempty vertex type `V`, the single-part instance `(G, {Set.univ}, Q)` is feasible
with 1 color. -/
theorem isDoublePartitionColorable_singleton_univ_left [Nonempty V]
    (G : SimpleGraph V) (Q : Set (Set V)) : IsDoublePartitionColorable G {Set.univ} Q 1 := by
  let v₀ : V := Classical.arbitrary V
  have hrep : IsRepresentativeSet ({Set.univ} : Set (Set V)) {v₀} := fun p hp ↦ by
    rw [Set.mem_singleton_iff.mp hp]
    exact ⟨v₀, ⟨rfl, trivial⟩, fun _ hu ↦ hu.1⟩
  exact hrep.isDoublePartitionColorable_one_of_isIndepSet (Set.subsingleton_singleton.pairwise _)

/-- On any nonempty vertex type `V`, `(G, {Set.univ}, Q)` is always feasible. -/
theorem isDPCPFeasible_singleton_univ_left [Nonempty V] (G : SimpleGraph V) (Q : Set (Set V)) :
    IsDPCPFeasible G {Set.univ} Q := ⟨1, isDoublePartitionColorable_singleton_univ_left G Q⟩

/-- On any nonempty vertex type `V`, `doublePartitionChromaticNumber G {Set.univ} Q = 1`. -/
@[simp]
theorem doublePartitionChromaticNumber_singleton_univ_left [Nonempty V] (G : SimpleGraph V)
    (Q : Set (Set V)) : doublePartitionChromaticNumber G {Set.univ} Q = 1 :=
  le_antisymm
    (isDoublePartitionColorable_singleton_univ_left G Q).doublePartitionChromaticNumber_le
    (one_le_doublePartitionChromaticNumber_of_nonempty (Set.singleton_nonempty Set.univ))

/-- If `P` partitions a finite vertex set `V` into cliques of `G`, then `G.indepNum ≤ P.ncard`. -/
theorem indepNum_le_ncard_of_forall_isClique [Finite V] (hP : Setoid.IsPartition P)
    (hcliq : ∀ p ∈ P, G.IsClique p) : G.indepNum ≤ P.ncard := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hinj : Set.InjOn (partOf hP) (s : Set V) := fun u hu v hv huv ↦ by
    by_contra hne
    exact hs.isIndepSet hu hv hne
      (hcliq (partOf hP v) (partOf_mem hP v) (huv ▸ mem_partOf hP u) (mem_partOf hP v) hne)
  have hsub : partOf hP '' (s : Set V) ⊆ P := by rintro _ ⟨v, -, rfl⟩; exact partOf_mem hP v
  calc
    G.indepNum = s.card := hs.card_eq.symm
    _ = (s : Set V).ncard := (Set.ncard_coe_finset s).symm
    _ = (partOf hP '' (s : Set V)).ncard := hinj.ncard_image.symm
    _ ≤ P.ncard := Set.ncard_le_ncard hsub (finite_of_isPartition hP)

/-- When `P` partitions a finite vertex set `V` into cliques of `G` and `Q = {Set.univ}`,
`(G, P, {Set.univ})` is feasible if and only if `G.indepNum = P.ncard`. -/
theorem isDPCPFeasible_singleton_univ_right_iff [Finite V] (hP : Setoid.IsPartition P)
    (hcliq : ∀ p ∈ P, G.IsClique p) :
    IsDPCPFeasible G P {Set.univ} ↔ G.indepNum = P.ncard := by
  refine ⟨?_, fun hind ↦ ?_⟩
  · rintro ⟨_, c, hc⟩
    have hfeasW := hc.isFeasibleRepresentativeSet_coloredSet
    have hind : G.IsIndepSet (coloredSet c) := by
      simpa using hfeasW.2 Set.univ (Set.mem_singleton Set.univ)
    let s : Finset V := (Set.toFinite (coloredSet c)).toFinset
    have hs_ind : G.IsIndepSet (s : Set V) := by simpa [s] using hind
    have hle : P.ncard ≤ G.indepNum := by
      calc
        P.ncard = (coloredSet c).ncard := (hfeasW.1.ncard_eq hP).symm
        _ = (s : Set V).ncard := by simp [s]
        _ = s.card := Set.ncard_coe_finset s
        _ ≤ G.indepNum := hs_ind.card_le_indepNum
    exact le_antisymm (indepNum_le_ncard_of_forall_isClique hP hcliq) hle
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    let W : Set V := (s : Set V)
    have hinj : Set.InjOn (partOf hP) W := fun u hu v hv huv ↦ by
      by_contra hne
      exact hs.isIndepSet hu hv hne
        (hcliq (partOf hP v) (partOf_mem hP v) (huv ▸ mem_partOf hP u) (mem_partOf hP v) hne)
    have hsub : partOf hP '' W ⊆ P := by rintro _ ⟨v, -, rfl⟩; exact partOf_mem hP v
    have himg_eq : partOf hP '' W = P := Set.eq_of_subset_of_ncard_le hsub
      (by rw [hinj.ncard_image]; simp [W, hs.card_eq, hind]) (finite_of_isPartition hP)
    have hrep : IsRepresentativeSet P W := fun p hp ↦ by
      obtain ⟨v, hvW, hvp_eq⟩ : p ∈ partOf hP '' W := himg_eq.symm ▸ hp
      exact ⟨v, ⟨hvW, (partOf_eq_iff_mem hP hp).mp hvp_eq⟩,
        fun u ⟨huW, hup⟩ ↦ hinj huW hvW ((partOf_eq_of_mem hP hp hup).trans hvp_eq.symm)⟩
    exact ⟨1, hrep.isDoublePartitionColorable_one_of_isIndepSet hs.isIndepSet⟩

/-- Whenever `[Nonempty V]`, `hP : Setoid.IsPartition P`, and `(G, P, {Set.univ})` is feasible,
its double-partition chromatic number equals `1`. -/
theorem doublePartitionChromaticNumber_singleton_univ_right_of_feasible [Nonempty V]
    (hP : Setoid.IsPartition P) (hfeas : IsDPCPFeasible G P {Set.univ}) :
    doublePartitionChromaticNumber G P {Set.univ} = 1 := by
  apply le_antisymm
  · obtain ⟨k, c, hc⟩ := hfeas
    rw [← Nat.cast_one, doublePartitionChromaticNumber_le_iff]
    refine ⟨fun v ↦ (c v).map (fun _ ↦ 0), ?_, fun p hp ↦ by simpa using hc.existsUnique_part hp,
      fun _ _ _ _ _ _ a b _ _ ↦ Subsingleton.elim a b⟩
    intro u v hadj _ hcu hcv
    rw [Option.map_eq_some_iff] at hcu hcv
    rcases hcu with ⟨a, hcu, -⟩; rcases hcv with ⟨b, hcv, -⟩
    have hab := hc.eq_of_mem_part (Set.mem_singleton Set.univ) trivial trivial hcu hcv
    exact hc.1 hadj a hcu (hab ▸ hcv)
  · exact one_le_doublePartitionChromaticNumber_of_nonempty (nonempty_of_isPartition hP)

/-- The complete graph `K₂` (`⊤ : SimpleGraph (Fin 2)`) with `P = singletonPartition (Fin 2)` and
`Q = {Set.univ}` is infeasible for the Double-Partition Coloring Problem. -/
theorem not_isDPCPFeasible_top_fin_two_singleton_univ :
    ¬ IsDPCPFeasible (⊤ : SimpleGraph (Fin 2)) (singletonPartition (Fin 2)) {Set.univ} := by
  rintro ⟨_, c, hc⟩
  have hc0 : (c 0).isSome := hc.isSome_of_singleton_mem (singleton_mem_singletonPartition 0)
  have hc1 : (c 1).isSome := hc.isSome_of_singleton_mem (singleton_mem_singletonPartition 1)
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  exact hc.not_isSome_of_adj_of_mem_part (Set.mem_singleton Set.univ) trivial trivial hadj hc0 hc1

/-- On the smallest infeasible DPCP instance `(K₂, {{0}, {1}}, {{0, 1}})`, the double-partition
chromatic number is `⊤`. -/
@[simp]
theorem doublePartitionChromaticNumber_top_fin_two_singleton_univ :
    doublePartitionChromaticNumber (⊤ : SimpleGraph (Fin 2))
      (singletonPartition (Fin 2)) {Set.univ} = ⊤ :=
  doublePartitionChromaticNumber_eq_top_iff.mpr not_isDPCPFeasible_top_fin_two_singleton_univ

/-- Minimality of `K₂` among infeasible DPCP instances: on any `[Subsingleton V]`, every graph `G`
and partition `P` of `V` is 1-double-partition colorable for arbitrary `Q`. -/
theorem isDoublePartitionColorable_one_of_subsingleton [Subsingleton V]
    (G : SimpleGraph V) (hP : Setoid.IsPartition P) (Q : Set (Set V)) :
    IsDoublePartitionColorable G P Q 1 := by
  have hrep : IsRepresentativeSet P Set.univ := fun p hp ↦ by
    obtain ⟨v, hv⟩ := Setoid.nonempty_of_mem_partition hP hp
    exact ⟨v, ⟨trivial, hv⟩, fun u _ ↦ Subsingleton.elim u v⟩
  exact hrep.isDoublePartitionColorable_one_of_isIndepSet
    fun u _ v _ hne ↦ False.elim (hne (Subsingleton.elim u v))

/-- On any `[Subsingleton V]`, every DPCP instance `(G, P, Q)` with `hP : Setoid.IsPartition P`
is feasible. -/
theorem isDPCPFeasible_of_subsingleton [Subsingleton V]
    (G : SimpleGraph V) (hP : Setoid.IsPartition P) (Q : Set (Set V)) :
    IsDPCPFeasible G P Q := ⟨1, isDoublePartitionColorable_one_of_subsingleton G hP Q⟩

/-- On any `[Subsingleton V]`, `doublePartitionChromaticNumber G P Q ≤ 1` whenever `P` partitions
`V`. -/
theorem doublePartitionChromaticNumber_le_one_of_subsingleton [Subsingleton V]
    (G : SimpleGraph V) (hP : Setoid.IsPartition P) (Q : Set (Set V)) :
    doublePartitionChromaticNumber G P Q ≤ 1 :=
  (isDoublePartitionColorable_one_of_subsingleton G hP Q).doublePartitionChromaticNumber_le

end SinglePartAndMinimalInfeasible

/-! ### 3. Contracted Quotient Graph `G[W]/Q` and Two-Step Chromatic Formula -/

section QuotientGraph

variable {V : Type*} {G : SimpleGraph V} {P Q : Set (Set V)} {W : Set V}

/-- Given a subset `W : Set V`, `quotientGraph G Q W` (`G[W]/Q`) is the simple graph on the active
parts `activeParts Q W = {q ∈ Q | (W ∩ q).Nonempty}` in which two distinct active parts `q₁ ≠ q₂`
are adjacent if and only if some vertex of `W ∩ q₁` is adjacent in `G` to some vertex of `W ∩ q₂`.
-/
def quotientGraph (G : SimpleGraph V) (Q : Set (Set V)) (W : Set V) :
    SimpleGraph (activeParts Q W) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ v₁ ∈ W ∩ q₁.1, ∃ v₂ ∈ W ∩ q₂.1, G.Adj v₁ v₂
  symm := ⟨fun _ _ ⟨hne, v₁, hv₁, v₂, hv₂, hadj⟩ ↦ ⟨hne.symm, v₂, hv₂, v₁, hv₁, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem quotientGraph_def (G : SimpleGraph V) (Q : Set (Set V)) (W : Set V) :
    (quotientGraph G Q W).Adj =
      fun q₁ q₂ ↦ q₁ ≠ q₂ ∧ ∃ v₁ ∈ W ∩ q₁.1, ∃ v₂ ∈ W ∩ q₂.1, G.Adj v₁ v₂ := rfl

@[simp, grind =]
theorem quotientGraph_adj {q₁ q₂ : activeParts Q W} :
    (quotientGraph G Q W).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ v₁ ∈ W ∩ q₁.1, ∃ v₂ ∈ W ∩ q₂.1, G.Adj v₁ v₂ := Iff.rfl

/-- When `W` is a feasible set of representatives, two active parts `q₁, q₂` are adjacent in
`quotientGraph G Q W` if and only if some `v₁ ∈ W ∩ q₁` and `v₂ ∈ W ∩ q₂` are adjacent in `G`
(since intra-part stability automatically excludes `q₁ = q₂`). -/
theorem IsFeasibleRepresentativeSet.quotientGraph_adj_iff
    (hW : IsFeasibleRepresentativeSet G P Q W) {q₁ q₂ : activeParts Q W} :
    (quotientGraph G Q W).Adj q₁ q₂ ↔ ∃ v₁ ∈ W ∩ q₁.1, ∃ v₂ ∈ W ∩ q₂.1, G.Adj v₁ v₂ := by
  refine ⟨fun h ↦ h.2, fun ⟨v₁, hv₁, v₂, hv₂, hadj⟩ ↦ ⟨?_, v₁, hv₁, v₂, hv₂, hadj⟩⟩
  rintro rfl
  exact hW.2 q₁.1 q₁.2.1 hv₁ hv₂ (G.ne_of_adj hadj) hadj

/-- Every double-partition coloring `c` of `(G, P, Q)` with palette `α` induces a proper total
coloring of `quotientGraph G Q (coloredSet c)` with palette `α`. -/
noncomputable def IsDoublePartitionColoring.toQuotientColoring {α : Type*} {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) :
    (quotientGraph G Q (coloredSet c)).Coloring α :=
  Coloring.mk
    (fun q ↦ (c q.2.2.choose).get q.2.2.choose_spec.1)
    (fun {q₁ q₂} ⟨_, v₁, hv₁, v₂, hv₂, hadj⟩ heq ↦ by
      have hw₁ := q₁.2.2.choose_spec
      have hw₂ := q₂.2.2.choose_spec
      have hc₁ : c q₁.2.2.choose = some ((c q₁.2.2.choose).get hw₁.1) :=
        (Option.some_get hw₁.1).symm
      have hc₂ : c q₂.2.2.choose = some ((c q₂.2.2.choose).get hw₂.1) :=
        (Option.some_get hw₂.1).symm
      obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.mp hv₁.1
      obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.mp hv₂.1
      have h₁ : a₁ = (c q₁.2.2.choose).get hw₁.1 :=
        hc.eq_of_mem_part q₁.2.1 hv₁.2 hw₁.2 ha₁ hc₁
      have h₂ : a₂ = (c q₂.2.2.choose).get hw₂.1 :=
        hc.eq_of_mem_part q₂.2.1 hv₂.2 hw₂.2 ha₂ hc₂
      exact hc.isPartialProperColoring.ne_of_adj hadj ha₁ ha₂ (h₁.trans (heq.trans h₂.symm)))

/-- Conversely, when `Q` partitions `V` and `W` is a feasible set of representatives, any proper
total coloring `C` of `quotientGraph G Q W` lifts to a double-partition coloring of `(G, P, Q)`
with `coloredSet` equal to `W`. -/
theorem IsFeasibleRepresentativeSet.exists_doublePartitionColoring_of_quotientColoring
    {α : Type*} (hQ : Setoid.IsPartition Q) (hW : IsFeasibleRepresentativeSet G P Q W)
    (C : (quotientGraph G Q W).Coloring α) :
    ∃ c : V → Option α, IsDoublePartitionColoring G P Q c ∧ coloredSet c = W := by
  classical
  let c : V → Option α := fun v ↦
    if hv : v ∈ W then some (C ⟨partOf hQ v, partOf_mem hQ v, v, hv, mem_partOf hQ v⟩) else none
  have hisSome : ∀ v : V, (c v).isSome ↔ v ∈ W := fun v ↦ by
    dsimp only [c]; split_ifs with hv <;> simp [hv]
  refine ⟨c, ⟨?_, ?_, ?_⟩, Set.ext hisSome⟩
  · intro u v hadj a hcu hcv
    dsimp only [c] at hcu hcv; split_ifs at hcu with hu; split_ifs at hcv with hv
    rw [Option.some.injEq] at hcu hcv
    let q₁ : activeParts Q W := ⟨partOf hQ u, partOf_mem hQ u, u, hu, mem_partOf hQ u⟩
    let q₂ : activeParts Q W := ⟨partOf hQ v, partOf_mem hQ v, v, hv, mem_partOf hQ v⟩
    have hq_ne : q₁ ≠ q₂ := fun hq ↦ by
      have hpu : partOf hQ u = partOf hQ v := congrArg Subtype.val hq
      exact hW.2 (partOf hQ u) (partOf_mem hQ u) ⟨hu, mem_partOf hQ u⟩
        ⟨hv, hpu.symm ▸ mem_partOf hQ v⟩ (G.ne_of_adj hadj) hadj
    exact C.valid ⟨hq_ne, u, ⟨hu, mem_partOf hQ u⟩, v, ⟨hv, mem_partOf hQ v⟩, hadj⟩
      (hcu.trans hcv.symm)
  · intro p hp
    obtain ⟨v, ⟨hvW, hvp⟩, huniq⟩ := hW.1 p hp
    exact ⟨v, ⟨hvp, (hisSome v).mpr hvW⟩, fun u ⟨hup, hcu⟩ ↦ huniq u ⟨(hisSome u).mp hcu, hup⟩⟩
  · intro q hq u v huq hvq a b hcu hcv
    dsimp only [c] at hcu hcv; split_ifs at hcu with huW; split_ifs at hcv with hvW
    rw [Option.some.injEq] at hcu hcv
    have hsub : (⟨partOf hQ u, partOf_mem hQ u, u, huW, mem_partOf hQ u⟩ : activeParts Q W) =
        ⟨partOf hQ v, partOf_mem hQ v, v, hvW, mem_partOf hQ v⟩ :=
      Subtype.ext ((partOf_eq_of_mem hQ hq huq).trans (partOf_eq_of_mem hQ hq hvq).symm)
    exact hcu.symm.trans (congrArg C hsub |>.trans hcv)

/-- When `Q` partitions `V`, `(G, P, Q)` is `k`-double-partition colorable if and only if there
exists a feasible set of representatives `W` such that `quotientGraph G Q W` is `k`-colorable. -/
theorem isDoublePartitionColorable_iff_exists_quotientGraph_colorable
    (hQ : Setoid.IsPartition Q) {k : ℕ} :
    IsDoublePartitionColorable G P Q k ↔
      ∃ W : Set V, IsFeasibleRepresentativeSet G P Q W ∧ (quotientGraph G Q W).Colorable k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨coloredSet c, hc.isFeasibleRepresentativeSet_coloredSet,
    ⟨hc.toQuotientColoring⟩⟩, ?_⟩
  rintro ⟨W, hW, ⟨C⟩⟩
  obtain ⟨c, hc, -⟩ := hW.exists_doublePartitionColoring_of_quotientColoring hQ C
  exact ⟨c, hc⟩

/-- Two-step optimization formula: for any partition `Q` of `V`, the double-partition chromatic
number of `(G, P, Q)` equals the infimum of `(quotientGraph G Q W).chromaticNumber` over all
feasible sets of representatives `W`. -/
theorem doublePartitionChromaticNumber_eq_iInf_quotientGraph (hQ : Setoid.IsPartition Q) :
    doublePartitionChromaticNumber G P Q =
      ⨅ (W : Set V) (_ : IsFeasibleRepresentativeSet G P Q W),
        (quotientGraph G Q W).chromaticNumber := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun W hW ↦ ?_
    rw [chromaticNumber_eq_biInf]
    exact le_iInf₂ fun k hk ↦ doublePartitionChromaticNumber_le_iff.mpr
      ((isDoublePartitionColorable_iff_exists_quotientGraph_colorable hQ).mpr ⟨W, hW, hk⟩)
  · rw [le_doublePartitionChromaticNumber_iff]
    intro k hk
    obtain ⟨W, hW, hkW⟩ := (isDoublePartitionColorable_iff_exists_quotientGraph_colorable hQ).mp hk
    exact iInf₂_le_of_le W hW hkW.chromaticNumber_le

/-- When `(G, P, Q)` is feasible and `Q` partitions `V`, the infimum over feasible representative
sets `W` is attained as a minimum. -/
theorem IsDPCPFeasible.exists_feasibleRepresentativeSet_chromaticNumber_eq
    (hQ : Setoid.IsPartition Q) (hfeas : IsDPCPFeasible G P Q) :
    ∃ W : Set V, IsFeasibleRepresentativeSet G P Q W ∧
      (quotientGraph G Q W).chromaticNumber = doublePartitionChromaticNumber G P Q := by
  obtain ⟨W, hW, hkW⟩ :=
    (isDoublePartitionColorable_iff_exists_quotientGraph_colorable hQ).mp
      hfeas.isDoublePartitionColorable_toNat
  refine ⟨W, hW, le_antisymm ?_ ?_⟩
  · exact hkW.chromaticNumber_le.trans_eq hfeas.natCast_toNat_doublePartitionChromaticNumber
  · rw [doublePartitionChromaticNumber_eq_iInf_quotientGraph hQ]
    exact iInf₂_le W hW

end QuotientGraph

/-! ### 4. Auxiliary Feasibility Graph `\tilde{G}` and Stability-Number Characterization -/

section FeasibilityGraph

variable {V : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- The auxiliary graph `feasibilityGraph G P Q` (`\tilde{G}`) obtained from `G` by retaining only
edges whose endpoints belong to a common part of `P` or a common part of `Q`. -/
def feasibilityGraph (G : SimpleGraph V) (P Q : Set (Set V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((∃ p ∈ P, u ∈ p ∧ v ∈ p) ∨ (∃ q ∈ Q, u ∈ q ∧ v ∈ q))
  symm := ⟨fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.elim
    (fun ⟨p, hp, hu, hv⟩ ↦ Or.inl ⟨p, hp, hv, hu⟩)
    (fun ⟨q, hq, hu, hv⟩ ↦ Or.inr ⟨q, hq, hv, hu⟩)⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

theorem feasibilityGraph_def (G : SimpleGraph V) (P Q : Set (Set V)) :
    (feasibilityGraph G P Q).Adj =
      fun u v ↦ G.Adj u v ∧ ((∃ p ∈ P, u ∈ p ∧ v ∈ p) ∨ (∃ q ∈ Q, u ∈ q ∧ v ∈ q)) := rfl

@[simp, grind =]
theorem feasibilityGraph_adj {u v : V} :
    (feasibilityGraph G P Q).Adj u v ↔
      G.Adj u v ∧ ((∃ p ∈ P, u ∈ p ∧ v ∈ p) ∨ (∃ q ∈ Q, u ∈ q ∧ v ∈ q)) := Iff.rfl

/-- `feasibilityGraph G P Q` is a spanning subgraph of `G`. -/
theorem feasibilityGraph_le : feasibilityGraph G P Q ≤ G := fun _ _ h ↦ h.1

/-- If every `p ∈ P` induces a clique in `G`, then every `p ∈ P` also induces a clique in
`feasibilityGraph G P Q`. -/
theorem isClique_feasibilityGraph_of_isClique (hcliq : ∀ p ∈ P, G.IsClique p) {p : Set V}
    (hp : p ∈ P) : (feasibilityGraph G P Q).IsClique p :=
  fun _ hu _ hv hne ↦ ⟨hcliq p hp hu hv hne, Or.inl ⟨p, hp, hu, hv⟩⟩

/-- When `P` partitions a finite vertex set `V` into cliques of `G`, the stability number of
`feasibilityGraph G P Q` is at most `P.ncard`. -/
theorem indepNum_feasibilityGraph_le_ncard [Finite V] (hP : Setoid.IsPartition P)
    (hcliq : ∀ p ∈ P, G.IsClique p) : (feasibilityGraph G P Q).indepNum ≤ P.ncard :=
  indepNum_le_ncard_of_forall_isClique hP fun _ hp ↦
    isClique_feasibilityGraph_of_isClique hcliq hp

/-- Stability-number characterization of DPCP feasibility: when `V` is finite, `P` and `Q`
partition `V`, and every `p ∈ P` induces a clique in `G`, `(G, P, Q)` is feasible if and only if
`(feasibilityGraph G P Q).indepNum = P.ncard`. -/
theorem isDPCPFeasible_iff_indepNum_feasibilityGraph_eq [Finite V]
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) (hcliq : ∀ p ∈ P, G.IsClique p) :
    IsDPCPFeasible G P Q ↔ (feasibilityGraph G P Q).indepNum = P.ncard := by
  rw [isDPCPFeasible_iff_exists_feasibleRepresentativeSet hQ]
  refine ⟨?_, fun hind ↦ ?_⟩
  · rintro ⟨W, hW⟩
    have hindW : (feasibilityGraph G P Q).IsIndepSet W := by
      intro u hu v hv hne ⟨hadj, hcase⟩
      rcases hcase with ⟨p, hp, hup, hvp⟩ | ⟨q, hq, huq, hvq⟩
      · exact hne ((hW.1 p hp).unique ⟨hu, hup⟩ ⟨hv, hvp⟩)
      · exact hW.2 q hq ⟨hu, huq⟩ ⟨hv, hvq⟩ hne hadj
    let s : Finset V := (Set.toFinite W).toFinset
    have hs_ind : (feasibilityGraph G P Q).IsIndepSet (s : Set V) := by simpa [s] using hindW
    have hle : P.ncard ≤ (feasibilityGraph G P Q).indepNum := by
      calc
        P.ncard = W.ncard := (hW.1.ncard_eq hP).symm
        _ = (s : Set V).ncard := by simp [s]
        _ = s.card := Set.ncard_coe_finset s
        _ ≤ (feasibilityGraph G P Q).indepNum := hs_ind.card_le_indepNum
    exact le_antisymm (indepNum_feasibilityGraph_le_ncard hP hcliq) hle
  · obtain ⟨s, hs⟩ := (feasibilityGraph G P Q).exists_isNIndepSet_indepNum
    let W : Set V := (s : Set V)
    have hcliq' : ∀ p ∈ P, (feasibilityGraph G P Q).IsClique p := fun _ hp ↦
      isClique_feasibilityGraph_of_isClique hcliq hp
    have hinj : Set.InjOn (partOf hP) W := fun u hu v hv huv ↦ by
      by_contra hne
      exact hs.isIndepSet hu hv hne
        (hcliq' (partOf hP v) (partOf_mem hP v) (huv ▸ mem_partOf hP u) (mem_partOf hP v) hne)
    have hsub : partOf hP '' W ⊆ P := by rintro _ ⟨v, -, rfl⟩; exact partOf_mem hP v
    have himg_eq : partOf hP '' W = P := Set.eq_of_subset_of_ncard_le hsub
      (by rw [hinj.ncard_image]; simp [W, hs.card_eq, hind]) (finite_of_isPartition hP)
    have hrep : IsRepresentativeSet P W := fun p hp ↦ by
      obtain ⟨v, hvW, hvp_eq⟩ : p ∈ partOf hP '' W := himg_eq.symm ▸ hp
      exact ⟨v, ⟨hvW, (partOf_eq_iff_mem hP hp).mp hvp_eq⟩,
        fun u ⟨huW, hup⟩ ↦ hinj huW hvW ((partOf_eq_of_mem hP hp hup).trans hvp_eq.symm)⟩
    refine ⟨W, hrep, fun q hq u hu v hv hne hadj ↦
      hs.isIndepSet hu.1 hv.1 hne ⟨hadj, Or.inr ⟨q, hq, hu.2, hv.2⟩⟩⟩

end FeasibilityGraph

end Papers.arxiv_2610_09154
