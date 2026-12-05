module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Tianyu Huang, Xiangzhou Liu,
   Chaoliang Tang, Zongqun Xu,
   "Quasi-kernels in Hereditary Classes and Applications to Break Digraphs",
   arXiv:2606.16571, https://arxiv.org/abs/2606.16571. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Break

/-!
# Preliminaries, Conjecture Bridges, and Sharpness Counterexamples (`arXiv:2606.16571`)

This module formalizes the foundational definitions, preliminary lemmas, open-conjecture bridges,
and source-convention counterexamples from Sections 1, 2, and 7 of Jiangdong Ai, Tianyu Huang,
Xiangzhou Liu, Chaoliang Tang, and Zongqun Xu, *"Quasi-kernels in Hereditary Classes and
Applications to Break Digraphs"* (`arXiv:2606.16571`, `main-3.tex`),
under standard Lean axioms:

1. **Section 2 preliminaries**: set-level closed out-neighborhood decompositions and additive
   cardinality/weight identities (`closedOutImage_eq_union_openOutNeighborSet`,
   `ncard_closedOutImage_eq_add`, `finsum_mem_closedOutImage_eq_add`), equivalence of outgoing
   `2`-kernels (`Digraph.IsStepKernel 2`) with independent sets reaching every vertex by a simple
   directed path of length at most `2` and with incoming quasi-kernels of the reverse digraph
   (`isStepKernel_two_iff_indep_and_path_le_two`, `isStepKernel_two_iff_reverse_isQuasiKernel`),
   out-kernel characterizations (`isStepKernel_one_iff_outKernel`,
   `isStepKernel_one_iff_closedOutImage_eq_univ`), singleton-king equivalence and existence of
   kings in nonempty finite tournaments (`isStepKernel_two_singleton_iff_isKing`,
   `tournament_exists_isKing`), the Chvátal–Lovász quasi-kernel theorem
   (`chvatal_lovasz_exists_quasiKernel`), induced-subdigraph heredity for break partitions and
   break digraphs (`isBreakDigraph_iff_exists_partition`, `isBreak_induce_inter`,
   `isBreakDigraph_induce`), and independent-fiber partition characterization of blow-ups
   (`isBlowupOf_iff_indepSet_partition`).
2. **Section 1 Small Quasi-Kernel Conjecture bridges and `Fin 7` counterexample**: equivalence of
   `Digraph.SmallQuasiKernelConjecture` with the `Digraph.IsSourceFree` outgoing `2`-kernel
   formulation and, via arc reversal, with Erdős–Székely's `Digraph.IsSinkFree` incoming
   `Digraph.IsQuasiKernel` formulation (`smallQuasiKernelConjecture_iff_isSourceFree`,
   `smallQuasiKernelConjecture_iff_incoming_isSinkFree`), together with the explicit `7`-vertex
   weakly connected oriented sink-free digraph `sinkFreeOutCounterexampleFinSeven` whose every
   outgoing `2`-kernel has size at least `4 > 7 / 2`
   (`not_outgoing_smallQuasiKernel_of_isSinkFree`).
3. **Section 7 Break Small Quasi-Kernel Conjecture bridges and `Fin 3` counterexample**:
   characterizations and implication from `Digraph.SmallQuasiKernelConjecture` for
   `Digraph.BreakSmallQuasiKernelConjecture` (`breakSmallQuasiKernelConjecture_iff`,
   `breakSmallQuasiKernelConjecture_iff_finite`, `smallQuasiKernel_implies_breakSmallQuasiKernel`),
   and verification on the `3`-vertex weakly connected oriented break digraph
   `Digraph.inStarBreakFinThree` that omitting `Digraph.IsSourceFree` forces every outgoing
   `2`-kernel to have size at least `2 > 3 / 2` (`not_unrestricted_breakSmallQuasiKernel`,
   `not_unrestricted_connected_breakSmallQuasiKernel`).

## Main declarations

- `Papers.arxiv_2606_16571.closedOutImage_eq_union_openOutNeighborSet`
- `Papers.arxiv_2606_16571.ncard_closedOutImage_eq_add`
- `Papers.arxiv_2606_16571.finsum_mem_closedOutImage_eq_add`
- `Papers.arxiv_2606_16571.isStepKernel_two_iff_indep_and_path_le_two`
- `Papers.arxiv_2606_16571.isStepKernel_two_iff_reverse_isQuasiKernel`
- `Papers.arxiv_2606_16571.isStepKernel_one_iff_outKernel`
- `Papers.arxiv_2606_16571.isStepKernel_one_iff_closedOutImage_eq_univ`
- `Papers.arxiv_2606_16571.isStepKernel_two_singleton_iff_isKing`
- `Papers.arxiv_2606_16571.tournament_exists_isKing`
- `Papers.arxiv_2606_16571.chvatal_lovasz_exists_quasiKernel`
- `Papers.arxiv_2606_16571.isBreakDigraph_iff_exists_partition`
- `Papers.arxiv_2606_16571.isBreak_induce_inter`
- `Papers.arxiv_2606_16571.isBreakDigraph_induce`
- `Papers.arxiv_2606_16571.isBlowupOf_iff_indepSet_partition`
- `Papers.arxiv_2606_16571.smallQuasiKernelConjecture_iff_isSourceFree`
- `Papers.arxiv_2606_16571.smallQuasiKernelConjecture_iff_incoming_isSinkFree`
- `Papers.arxiv_2606_16571.sinkFreeOutCounterexampleFinSeven`
- `Papers.arxiv_2606_16571.isOriented_sinkFreeOutCounterexampleFinSeven`
- `Papers.arxiv_2606_16571.connected_sinkFreeOutCounterexampleFinSeven`
- `Papers.arxiv_2606_16571.isSinkFree_sinkFreeOutCounterexampleFinSeven`
- `Papers.arxiv_2606_16571.four_le_ncard_of_isStepKernel_two_sinkFreeOutCounterexampleFinSeven`
- `Papers.arxiv_2606_16571.not_outgoing_smallQuasiKernel_of_isSinkFree`
- `Papers.arxiv_2606_16571.breakSmallQuasiKernelConjecture_iff`
- `Papers.arxiv_2606_16571.breakSmallQuasiKernelConjecture_iff_finite`
- `Papers.arxiv_2606_16571.smallQuasiKernel_implies_breakSmallQuasiKernel`
- `Papers.arxiv_2606_16571.inStarBreakFinThree_properties`
- `Papers.arxiv_2606_16571.two_le_ncard_of_isStepKernel_two_inStarBreakFinThree`
- `Papers.arxiv_2606_16571.not_unrestricted_breakSmallQuasiKernel`
- `Papers.arxiv_2606_16571.not_unrestricted_connected_breakSmallQuasiKernel`

## Source correspondence

- `main-3.tex`, Section 1:
  - Outgoing `2`-step path definition of quasi-kernels (lines 59–61):
    `isStepKernel_two_iff_indep_and_path_le_two`, `isStepKernel_two_iff_reverse_isQuasiKernel`.
  - Conjecture 1.1 (lines 69–71):
    `smallQuasiKernelConjecture_iff_isSourceFree`,
    `smallQuasiKernelConjecture_iff_incoming_isSinkFree`,
    `sinkFreeOutCounterexampleFinSeven`, `sinkFreeOutCounterexampleFinSeven_def`,
    `sinkFreeOutCounterexampleFinSeven_adj`, `isOriented_sinkFreeOutCounterexampleFinSeven`,
    `connected_sinkFreeOutCounterexampleFinSeven`, `isSinkFree_sinkFreeOutCounterexampleFinSeven`,
    `four_le_ncard_of_isStepKernel_two_sinkFreeOutCounterexampleFinSeven`,
    `not_outgoing_smallQuasiKernel_of_isSinkFree`.
- `main-3.tex`, Section 2:
  - Set neighborhoods and weight sums (lines 162–191):
    `closedOutImage_eq_union_openOutNeighborSet`, `ncard_closedOutImage_eq_add`,
    `finsum_mem_closedOutImage_eq_add`.
  - Out-kernels and kings (lines 193–198):
    `isStepKernel_one_iff_outKernel`, `isStepKernel_one_iff_closedOutImage_eq_univ`,
    `isStepKernel_two_singleton_iff_isKing`.
  - Lemma 2.1 (lines 200–210): `tournament_exists_isKing`.
  - Theorem 2.2 (lines 214–216): `chvatal_lovasz_exists_quasiKernel`.
  - Definition 2.3 (lines 222–230): `isBreakDigraph_iff_exists_partition`.
  - Lemma 2.4 (lines 234–246): `isBreak_induce_inter`,
    `isBreakDigraph_induce`.
  - Definition 2.5 (lines 250–261): `isBlowupOf_iff_indepSet_partition`.
- `main-3.tex`, Section 7:
  - Conjecture 7.1 (lines 986–989): `breakSmallQuasiKernelConjecture_iff`,
    `breakSmallQuasiKernelConjecture_iff_finite`, `smallQuasiKernel_implies_breakSmallQuasiKernel`,
    `inStarBreakFinThree_properties`, `two_le_ncard_of_isStepKernel_two_inStarBreakFinThree`,
    `not_unrestricted_breakSmallQuasiKernel`, `not_unrestricted_connected_breakSmallQuasiKernel`.

## Formalization notes

- **Section 1, Conjecture 1.1 (`main-3.tex` line 70, `arXiv:2606.16571`)**:
  Sections 1 (lines 59–61) and 2 (lines 183–185) define a quasi-kernel `Q` by outgoing directed
  paths of length at most `2` from `Q` (`Digraph.IsStepKernel 2 Q`), and the paper's small
  quasi-kernel theorems (e.g., Section 1 lines 102 and 115) accordingly assume `D` is source-free.
  Conjecture 1.1 quotes Erdős and Székely's `sink-free` hypothesis (which corresponds to incoming
  `2`-step reachability into `Q`, i.e., `Digraph.IsQuasiKernel Q`). Arc reversal identifies the
  source-free outgoing formulation with the sink-free incoming formulation
  (`smallQuasiKernelConjecture_iff_incoming_isSinkFree`), whereas the literal `sink-free` statement
  under outgoing reachability does not hold on `Fin 7`: the oriented, weakly connected, sink-free
  digraph `sinkFreeOutCounterexampleFinSeven` (consisting of a directed `3`-cycle on `{4, 5, 6}`
  together with arcs `0, 1, 2, 3 → 4`) has four sources `0, 1, 2, 3` that must belong to every
  outgoing `2`-kernel, forcing `|Q| ≥ 4 > 7 / 2` (`not_outgoing_smallQuasiKernel_of_isSinkFree`).
- **Section 7, Conjecture 7.1 (`main-3.tex` lines 986–989, `arXiv:2606.16571`)**:
  Conjecture 7.1 states that every break digraph on `n` vertices has a quasi-kernel of size at
  most `n / 2`, omitting the `source-free` hypothesis present in the break-digraph bounds earlier
  in the paper. Without `Digraph.IsSourceFree`, the `3`-vertex oriented, weakly connected break
  digraph `Digraph.inStarBreakFinThree` (with arcs `0 → 2` and `1 → 2` and break `S = {0, 1}`,
  `T = {2}`) requires every outgoing `2`-kernel to contain both sources `0` and `1`, giving
  `|Q| ≥ 2 > 3 / 2` (`not_unrestricted_breakSmallQuasiKernel`). Including `Digraph.IsSourceFree`
  yields `Digraph.BreakSmallQuasiKernelConjecture`.
-/

public section

open Function

namespace Papers.arxiv_2606_16571

/-! ### 1. Private Helpers -/

private lemma prelim_isStableSet_iff_isIndepSet {V : Type*} {D : Digraph V} {K : Set V} :
    D.IsStableSet K ↔ D.IsIndepSet K := by
  rw [Digraph.isStableSet_iff, Digraph.isIndepSet_iff]

private lemma prelim_connected_of_center {V : Type*} [Nonempty V] {D : Digraph V}
    (hl : D.IsLoopless) (c : V) (hc : ∀ u : V, u = c ∨ D.Adj c u ∨ D.Adj u c) :
    D.toSimpleGraphInclusive.Connected := by
  have hreach : ∀ u : V, D.toSimpleGraphInclusive.Reachable c u := fun u ↦ by
    rcases hc u with heq | hcu | huc
    · subst heq
      exact .rfl
    · exact SimpleGraph.Adj.reachable ⟨hl.ne_of_adj hcu, .inl hcu⟩
    · exact SimpleGraph.Adj.reachable ⟨(hl.ne_of_adj huc).symm, .inr huc⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-! ### 2. Neighborhoods, Out-Kernels, Quasi-Kernels, Kings, Break Digraphs, and Blow-Ups -/

/-- For any digraph `D` and vertex subset `X`, the closed out-image `D.closedOutImage X` equals the
disjoint union `X ∪ D.openOutNeighborSet X` ($N_D^+[X] = X \cup N_D^+(X)$). -/
theorem closedOutImage_eq_union_openOutNeighborSet {V : Type*} (D : Digraph V) (X : Set V) :
    D.closedOutImage X = X ∪ D.openOutNeighborSet X := by
  rw [← D.closedOutNeighborSet_def]
  ext y
  rw [Digraph.mem_closedOutImage_iff, Digraph.mem_closedOutNeighborSet_iff]

/-- On a finite vertex type `V`, the cardinality of `D.closedOutImage X` decomposes additively as
`X.ncard + (D.openOutNeighborSet X).ncard`. -/
theorem ncard_closedOutImage_eq_add {V : Type*} [Finite V] (D : Digraph V) (X : Set V) :
    (D.closedOutImage X).ncard = X.ncard + (D.openOutNeighborSet X).ncard := by
  rw [closedOutImage_eq_union_openOutNeighborSet]
  exact Set.ncard_union_eq (D.disjoint_openOutNeighborSet X) X.toFinite
    (D.openOutNeighborSet X).toFinite

/-- On a finite vertex type `V`, the weight sum of `f : V → ℕ` over `D.closedOutImage X` equals the
sum of its weights over `X` and `D.openOutNeighborSet X`. -/
theorem finsum_mem_closedOutImage_eq_add {V : Type*} [Finite V] (D : Digraph V) (f : V → ℕ)
    (X : Set V) :
    (∑ᶠ v ∈ D.closedOutImage X, f v) =
      (∑ᶠ v ∈ X, f v) + (∑ᶠ v ∈ D.openOutNeighborSet X, f v) := by
  rw [closedOutImage_eq_union_openOutNeighborSet]
  exact finsum_mem_union (D.disjoint_openOutNeighborSet X) X.toFinite
    (D.openOutNeighborSet X).toFinite

/-- Outgoing path characterization of `2`-kernels: `K` is a `2`-kernel of `D` if and only if `K`
is an independent set of `D` and every vertex `v` is reachable from some `x ∈ K` by a simple
directed path of length at most `2`. -/
theorem isStepKernel_two_iff_indep_and_path_le_two {V : Type*} {D : Digraph V} {K : Set V} :
    D.IsStepKernel 2 K ↔
      D.IsIndepSet K ∧
        ∀ v : V, ∃ x ∈ K, ∃ p : TauCeti.ArrowWalk D.AdjHom x v, p.IsPath ∧ p.length ≤ 2 := by
  rw [Digraph.isStepKernel_iff, prelim_isStableSet_iff_isIndepSet,
    Digraph.stepCovers_iff_exists_isPath]
  exact and_congr_right' ⟨fun h v ↦ h (Set.mem_univ v), fun h v _ ↦ h v⟩

/-- Converse duality between outgoing `2`-kernels (`Digraph.IsStepKernel 2`) and incoming
quasi-kernels (`Digraph.IsQuasiKernel`): `K` is an outgoing `2`-kernel of `D` if and only if `K` is
an incoming quasi-kernel of `D.reverse`. -/
theorem isStepKernel_two_iff_reverse_isQuasiKernel {V : Type*} {D : Digraph V} {K : Set V} :
    D.IsStepKernel 2 K ↔ D.reverse.IsQuasiKernel K := by
  rw [Digraph.isStepKernel_iff, prelim_isStableSet_iff_isIndepSet, Digraph.stepCovers_two_iff,
    Digraph.isQuasiKernel_iff_forall, Digraph.isIndepSet_reverse_iff]
  refine and_congr_right' ⟨fun h u ↦ ?_, fun h y _ ↦ ?_⟩
  · rcases h u (Set.mem_univ u) with hu | ⟨x, hx, hxu⟩ | ⟨x, hx, w, hxw, hwu⟩
    exacts [.inl hu, .inr (.inl ⟨x, hx, hxu⟩), .inr (.inr ⟨w, hwu, x, hx, hxw⟩)]
  · rcases h y with hy | ⟨v, hv, hvy⟩ | ⟨w, hwy, v, hv, hvw⟩
    exacts [.inl hy, .inr (.inl ⟨v, hv, hvy⟩), .inr (.inr ⟨v, hv, w, hvw, hwy⟩)]

/-- Closed out-neighborhood characterization of out-kernels (`1`-kernels): `K` is a `1`-kernel of
`D` if and only if `K` is independent in `D` and `D.closedOutImage K = Set.univ`. -/
theorem isStepKernel_one_iff_closedOutImage_eq_univ {V : Type*} {D : Digraph V} {K : Set V} :
    D.IsStepKernel 1 K ↔ D.IsIndepSet K ∧ D.closedOutImage K = Set.univ := by
  rw [Digraph.isStepKernel_one_iff, prelim_isStableSet_iff_isIndepSet]

/-- Pointwise out-kernel characterization: `K` is a `1`-kernel of `D` if and only if `K` is
independent in `D` and every vertex outside `K` has an in-neighbor in `K`. -/
theorem isStepKernel_one_iff_outKernel {V : Type*} {D : Digraph V} {K : Set V} :
    D.IsStepKernel 1 K ↔ D.IsIndepSet K ∧ ∀ v : V, v ∉ K → ∃ u ∈ K, D.Adj u v := by
  rw [isStepKernel_one_iff_closedOutImage_eq_univ, Set.eq_univ_iff_forall]
  refine and_congr_right' ⟨fun h v hvK ↦ ?_, fun h v ↦ ?_⟩
  · exact (Digraph.mem_closedOutImage_iff.mp (h v)).resolve_left hvK
  · by_cases hvK : v ∈ K
    · exact Digraph.mem_closedOutImage_iff.mpr (.inl hvK)
    · exact Digraph.mem_closedOutImage_iff.mpr (.inr (h v hvK))

/-- In a loopless digraph `D`, a singleton `{v}` is a `2`-kernel if and only if `v` is a king of
`D`. -/
theorem isStepKernel_two_singleton_iff_isKing {V : Type*} {D : Digraph V} {v : V}
    (hD : D.IsLoopless) : D.IsStepKernel 2 {v} ↔ D.IsKing v := by
  rw [isStepKernel_two_iff_reverse_isQuasiKernel,
    Digraph.isQuasiKernel_singleton_iff_reverse_isKing, Digraph.reverse_reverse,
    Digraph.reverse_adj]
  exact and_iff_right (hD v)

/-- Every nonempty finite tournament possesses at least one king. -/
theorem tournament_exists_isKing {V : Type*} [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) : ∃ v : V, D.IsKing v :=
  hD.exists_isKing

/-- **Chvátal–Lovász theorem**: every finite loopless digraph admits at least one `2`-kernel. -/
theorem chvatal_lovasz_exists_quasiKernel {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : ∃ K : Set V, D.IsStepKernel 2 K :=
  hD.exists_isStepKernel_two

/-- Explicit disjoint-partition characterization of break digraphs: `D` is a break digraph if and
only if `D` is oriented and `Set.univ` decomposes into disjoint sets `S` and `T` with `D.induce S`
acyclic and `D.induce T` a tournament. -/
theorem isBreakDigraph_iff_exists_partition {V : Type*} {D : Digraph V} :
    D.IsBreakDigraph ↔
      D.IsOriented ∧ ∃ S T : Set V, Disjoint S T ∧ S ∪ T = Set.univ ∧
        (D.induce S).IsAcyclic ∧ (D.induce T).IsTournament := by
  rw [Digraph.isBreakDigraph_iff]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨hS.isOriented, S, Sᶜ, disjoint_compl_right, Set.union_compl_self S,
      hS.isAcyclic, hS.isTournament⟩
  · rintro ⟨hor, S, T, hdisj, huniv, hacyc, htour⟩
    have hT : T = Sᶜ := by
      ext x
      exact ⟨fun hxT hxS ↦ Set.disjoint_left.mp hdisj hxS hxT,
        fun hxS ↦ (Set.eq_univ_iff_forall.mp huniv x).resolve_left hxS⟩
    subst hT
    exact ⟨S, Digraph.isBreak_iff.mpr ⟨hor, hacyc, htour⟩⟩

/-- Restricting a break `S` of `D` to any vertex subset `X` partitions `X` into the disjoint union
`(X ∩ S) ∪ (X ∩ Sᶜ)` where `D.induce (X ∩ S)` is acyclic, `D.induce (X ∩ Sᶜ)` is a tournament, and
`Subtype.val ⁻¹' (X ∩ S)` is a break of `D.induce X`. -/
theorem isBreak_induce_inter {V : Type*} {D : Digraph V} {S : Set V} (hS : D.IsBreak S)
    (X : Set V) :
    (X ∩ S) ∪ (X ∩ Sᶜ) = X ∧
      Disjoint (X ∩ S) (X ∩ Sᶜ) ∧
      (D.induce (X ∩ S)).IsAcyclic ∧
      (D.induce (X ∩ Sᶜ)).IsTournament ∧
      (D.induce X).IsBreak (Subtype.val ⁻¹' (X ∩ S)) := by
  refine ⟨Set.inter_union_compl X S,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2, ?_, ?_, ?_⟩
  · let ι : (D.induce (X ∩ S)).Hom (D.induce S) :=
      ⟨fun x ↦ ⟨x.1, x.2.2⟩, fun {a b} hadj ↦ by simpa only [Digraph.induce_adj] using hadj⟩
    exact ι.isAcyclic_of_codomain hS.isAcyclic
  · rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hS.isLoopless.induce _, fun a b hab ↦ ?_⟩
    have hab' : (⟨a.1, a.2.2⟩ : (Sᶜ : Set V)) ≠ ⟨b.1, b.2.2⟩ :=
      fun heq ↦ hab (Subtype.ext (congrArg (Subtype.val : (Sᶜ : Set V) → V) heq))
    simpa only [Digraph.induce_adj] using hS.isTournament.adj_iff_not_adj hab'
  · have hpre : (Subtype.val ⁻¹' (X ∩ S) : Set X) = Subtype.val ⁻¹' S := by
      ext x
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩
    rw [hpre]
    exact hS.induce X

/-- Every induced subdigraph of a break digraph is again a break digraph. -/
theorem isBreakDigraph_induce {V : Type*} {D : Digraph V} (hD : D.IsBreakDigraph) (X : Set V) :
    (D.induce X).IsBreakDigraph :=
  hD.induce X

/-- Characterization of `G.IsBlowupOf H` by a pairwise-disjoint covering family `B : V → Set W` of
nonempty independent sets in `G` whose arcs between distinct fibers replicate the arcs of `H`. -/
theorem isBlowupOf_iff_indepSet_partition {V W : Type*} {G : Digraph W} {H : Digraph V} :
    G.IsBlowupOf H ↔
      ∃ B : V → Set W, (∀ v : V, (B v).Nonempty ∧ G.IsIndepSet (B v)) ∧
        Pairwise (Disjoint on B) ∧ (⋃ v : V, B v) = Set.univ ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∀ ⦃x y : W⦄, x ∈ B u → y ∈ B v → (G.Adj x y ↔ H.Adj u v) := by
  rw [Digraph.isBlowupOf_iff]
  constructor
  · rintro ⟨B, hne, hdisj, huniv, hadj⟩
    refine ⟨B, fun v ↦ ⟨hne v, Digraph.isIndepSet_iff.mpr fun x hx y hy hxy ↦
      ((hadj hx hy).mp hxy).1 rfl⟩, hdisj, huniv,
      fun u v huv x y hx hy ↦ (hadj hx hy).trans (and_iff_right huv)⟩
  · rintro ⟨B, hB, hdisj, huniv, hcross⟩
    refine ⟨B, fun v ↦ (hB v).1, hdisj, huniv, fun u v x y hx hy ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      exact ⟨fun hxy ↦ (Digraph.isIndepSet_iff.mp (hB u).2 hx hy hxy).elim,
        fun h ↦ (h.1 rfl).elim⟩
    · exact (hcross huv hx hy).trans (and_iff_right huv).symm

/-! ### 3. Small Quasi-Kernel Conjecture Bridges and the `Fin 7` Counterexample -/

/-- `Digraph.SmallQuasiKernelConjecture` holds if and only if every finite loopless source-free
digraph on `Fin n` admits an outgoing `2`-kernel of cardinality at most `n / 2`. -/
theorem smallQuasiKernelConjecture_iff_isSourceFree :
    Digraph.SmallQuasiKernelConjecture ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.IsSourceFree →
        ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (n : ℝ) / 2 := by
  rw [Digraph.smallQuasiKernelConjecture_iff]
  simp_rw [Digraph.isSourceFree_def]

/-- Converse-duality equivalence: `Digraph.SmallQuasiKernelConjecture` (source-free digraphs under
outgoing `2`-step reachability) is equivalent to Erdős and Székely's sink-free formulation under
incoming `2`-step reachability (`Digraph.IsQuasiKernel`). -/
theorem smallQuasiKernelConjecture_iff_incoming_isSinkFree :
    Digraph.SmallQuasiKernelConjecture ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.IsSinkFree →
        ∃ Q : Set (Fin n), D.IsQuasiKernel Q ∧ (Q.ncard : ℝ) ≤ (n : ℝ) / 2 := by
  rw [smallQuasiKernelConjecture_iff_isSourceFree]
  constructor
  · intro h n D hl hsf
    obtain ⟨Q, hQ, hle⟩ := h n D.reverse (Digraph.isLoopless_reverse_iff.mpr hl)
      (Digraph.isSourceFree_reverse_iff.mpr hsf)
    have hQ' : D.IsQuasiKernel Q := by
      have hrev := isStepKernel_two_iff_reverse_isQuasiKernel.mp hQ
      rwa [Digraph.reverse_reverse] at hrev
    exact ⟨Q, hQ', hle⟩
  · intro h n D hl hsf
    obtain ⟨Q, hQ, hle⟩ := h n D.reverse (Digraph.isLoopless_reverse_iff.mpr hl)
      (Digraph.isSinkFree_reverse_iff.mpr hsf)
    exact ⟨Q, isStepKernel_two_iff_reverse_isQuasiKernel.mpr hQ, hle⟩

/-- Concrete `7`-vertex oriented sink-free digraph on `Fin 7`, consisting of four sources
`0, 1, 2, 3` with arcs into `4` together with the directed `3`-cycle `4 → 5 → 6 → 4`. -/
@[expose] def sinkFreeOutCounterexampleFinSeven : Digraph (Fin 7) where
  Adj u v := (u.1 < 4 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 4)

/-- Definitional unfolding of `sinkFreeOutCounterexampleFinSeven`. -/
lemma sinkFreeOutCounterexampleFinSeven_def :
    sinkFreeOutCounterexampleFinSeven =
      ⟨fun u v ↦
        (u.1 < 4 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 4)⟩ := rfl

/-- Adjacency characterization in `sinkFreeOutCounterexampleFinSeven`. -/
@[simp, grind =]
theorem sinkFreeOutCounterexampleFinSeven_adj (u v : Fin 7) :
    sinkFreeOutCounterexampleFinSeven.Adj u v ↔
      (u.1 < 4 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 4) := .rfl

/-- `sinkFreeOutCounterexampleFinSeven` is an oriented (hence loopless) digraph. -/
theorem isOriented_sinkFreeOutCounterexampleFinSeven :
    sinkFreeOutCounterexampleFinSeven.IsOriented := by
  intro u v huv hvu
  fin_cases u <;> fin_cases v <;> simp_all

/-- The underlying simple graph of `sinkFreeOutCounterexampleFinSeven` is connected. -/
theorem connected_sinkFreeOutCounterexampleFinSeven :
    sinkFreeOutCounterexampleFinSeven.toSimpleGraphInclusive.Connected := by
  refine prelim_connected_of_center isOriented_sinkFreeOutCounterexampleFinSeven.isLoopless 4
    fun u ↦ ?_
  fin_cases u <;> simp

/-- `sinkFreeOutCounterexampleFinSeven` is sink-free (every vertex has at least one out-neighbor).
-/
theorem isSinkFree_sinkFreeOutCounterexampleFinSeven :
    sinkFreeOutCounterexampleFinSeven.IsSinkFree := by
  rw [Digraph.isSinkFree_iff]
  intro v
  fin_cases v
  exacts [⟨4, by simp⟩, ⟨4, by simp⟩, ⟨4, by simp⟩, ⟨4, by simp⟩,
    ⟨5, by simp⟩, ⟨6, by simp⟩, ⟨4, by simp⟩]

private lemma prelim_isSource_of_lt_four {i : Fin 7} (hi : i.1 < 4) :
    sinkFreeOutCounterexampleFinSeven.IsSource i := by
  rw [Digraph.isSource_iff]
  intro u hui
  rw [sinkFreeOutCounterexampleFinSeven_adj] at hui
  rcases hui with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

/-- Every outgoing `2`-kernel `Q` of `sinkFreeOutCounterexampleFinSeven` contains all four sources
`{0, 1, 2, 3}` and therefore satisfies `4 ≤ Q.ncard` and `(7 : ℝ) / 2 < (Q.ncard : ℝ)`. -/
theorem four_le_ncard_of_isStepKernel_two_sinkFreeOutCounterexampleFinSeven {Q : Set (Fin 7)}
    (hQ : sinkFreeOutCounterexampleFinSeven.IsStepKernel 2 Q) :
    ({0, 1, 2, 3} : Set (Fin 7)) ⊆ Q ∧ 4 ≤ Q.ncard ∧ (7 : ℝ) / 2 < (Q.ncard : ℝ) := by
  have hsub : ({0, 1, 2, 3} : Set (Fin 7)) ⊆ Q := by
    rintro x (rfl | rfl | rfl | rfl) <;>
      exact hQ.mem_of_isSource (prelim_isSource_of_lt_four (by decide))
  have hcard4 : ({0, 1, 2, 3} : Set (Fin 7)).ncard = 4 := by
    have heq : ({0, 1, 2, 3} : Set (Fin 7)) = ((({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7))) :=
      by ext x; simp
    rw [heq, Set.ncard_coe_finset]
    decide
  have hle : 4 ≤ Q.ncard := hcard4 ▸ Set.ncard_le_ncard hsub (Set.toFinite Q)
  have hcast : (4 : ℝ) ≤ (Q.ncard : ℝ) := by exact_mod_cast hle
  exact ⟨hsub, hle, by linarith⟩

/-- Under outgoing `2`-step reachability (`Digraph.IsStepKernel 2`), replacing `IsSourceFree` by
`IsSinkFree` refutes the `n / 2` bound even for finite oriented digraphs. -/
theorem not_outgoing_smallQuasiKernel_of_isSinkFree :
    ¬ ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsOriented → D.IsSinkFree →
      ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (n : ℝ) / 2 := by
  intro hall
  obtain ⟨Q, hQ, hle⟩ := hall 7 sinkFreeOutCounterexampleFinSeven
    isOriented_sinkFreeOutCounterexampleFinSeven isSinkFree_sinkFreeOutCounterexampleFinSeven
  obtain ⟨-, -, hgt⟩ := four_le_ncard_of_isStepKernel_two_sinkFreeOutCounterexampleFinSeven hQ
  norm_num at hle
  linarith

/-! ### 4. Break Small Quasi-Kernel Conjecture Bridges and the `Fin 3` Counterexample -/

/-- Characterization of `Digraph.BreakSmallQuasiKernelConjecture` on `Fin n` under the
`Digraph.IsSourceFree` hypothesis. -/
theorem breakSmallQuasiKernelConjecture_iff :
    Digraph.BreakSmallQuasiKernelConjecture ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsBreakDigraph → D.IsSourceFree →
        ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (n : ℝ) / 2 :=
  Digraph.breakSmallQuasiKernelConjecture_iff

/-- Universe-polymorphic `[Finite V]` characterization of `Digraph.BreakSmallQuasiKernelConjecture`.
-/
theorem breakSmallQuasiKernelConjecture_iff_finite.{u} :
    Digraph.BreakSmallQuasiKernelConjecture ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V), D.IsBreakDigraph → D.IsSourceFree →
        ∃ Q : Set V, D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 :=
  Digraph.breakSmallQuasiKernelConjecture_iff_finite.{u}

/-- `Digraph.SmallQuasiKernelConjecture` implies `Digraph.BreakSmallQuasiKernelConjecture`. -/
theorem smallQuasiKernel_implies_breakSmallQuasiKernel
    (h : Digraph.SmallQuasiKernelConjecture) : Digraph.BreakSmallQuasiKernelConjecture :=
  h.breakSmallQuasiKernelConjecture

/-- `Digraph.inStarBreakFinThree` (with arcs `0 → 2` and `1 → 2` on `Fin 3`) is loopless, oriented,
weakly connected, and a break digraph with acyclic part `{0, 1}` and singleton tournament
complement `{2}`. -/
theorem inStarBreakFinThree_properties :
    Digraph.inStarBreakFinThree.IsLoopless ∧
      Digraph.inStarBreakFinThree.IsOriented ∧
      Digraph.inStarBreakFinThree.toSimpleGraphInclusive.Connected ∧
      Digraph.inStarBreakFinThree.IsBreak ({0, 1} : Set (Fin 3)) ∧
      (({0, 1} : Set (Fin 3))ᶜ = ({2} : Set (Fin 3))) ∧
      Digraph.inStarBreakFinThree.IsBreakDigraph := by
  have hB := Digraph.isBreak_inStarBreakFinThree
  refine ⟨hB.isLoopless, hB.isOriented, ?_, hB, ?_, Digraph.isBreakDigraph_inStarBreakFinThree⟩
  · refine prelim_connected_of_center hB.isLoopless 2 fun u ↦ ?_
    fin_cases u <;> simp
  · ext x
    fin_cases x <;> simp

/-- Every outgoing `2`-kernel `Q` of `Digraph.inStarBreakFinThree` contains `{0, 1}` and satisfies
`2 ≤ Q.ncard` and `(3 : ℝ) / 2 < (Q.ncard : ℝ)`. -/
theorem two_le_ncard_of_isStepKernel_two_inStarBreakFinThree {Q : Set (Fin 3)}
    (hQ : Digraph.inStarBreakFinThree.IsStepKernel 2 Q) :
    ({0, 1} : Set (Fin 3)) ⊆ Q ∧ 2 ≤ Q.ncard ∧ (3 : ℝ) / 2 < (Q.ncard : ℝ) := by
  have hsrc0 : Digraph.inStarBreakFinThree.IsSource 0 := by
    rw [Digraph.isSource_iff]
    intro u hu
    exact absurd hu.2 (by decide)
  have hsrc1 : Digraph.inStarBreakFinThree.IsSource 1 := by
    rw [Digraph.isSource_iff]
    intro u hu
    exact absurd hu.2 (by decide)
  have hsub : ({0, 1} : Set (Fin 3)) ⊆ Q := by
    rintro x (rfl | rfl)
    exacts [hQ.mem_of_isSource hsrc0, hQ.mem_of_isSource hsrc1]
  have hle : 2 ≤ Q.ncard := by
    have hp : ({0, 1} : Set (Fin 3)).ncard = 2 := Set.ncard_pair (by decide)
    exact hp ▸ Set.ncard_le_ncard hsub (Set.toFinite Q)
  exact ⟨hsub, hle, Digraph.half_lt_ncard_of_isStepKernel_two_inStarBreakFinThree hQ⟩

/-- Without the `Digraph.IsSourceFree` hypothesis, not every finite break digraph on `n` vertices
admits a `2`-kernel of cardinality at most `n / 2`. -/
theorem not_unrestricted_breakSmallQuasiKernel :
    ¬ ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsBreakDigraph →
      ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (n : ℝ) / 2 :=
  Digraph.not_forall_breakDigraph_ncard_le_half

/-- Even among finite weakly connected break digraphs, omitting `Digraph.IsSourceFree` refutes the
`n / 2` bound for `2`-kernels. -/
theorem not_unrestricted_connected_breakSmallQuasiKernel :
    ¬ ∀ (n : ℕ) (D : Digraph (Fin n)),
      D.IsBreakDigraph → D.toSimpleGraphInclusive.Connected →
        ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (n : ℝ) / 2 := by
  intro hall
  obtain ⟨-, -, hconn, -, -, hBD⟩ := inStarBreakFinThree_properties
  obtain ⟨Q, hQ, hle⟩ := hall 3 Digraph.inStarBreakFinThree hBD hconn
  obtain ⟨-, -, hgt⟩ := two_le_ncard_of_isStepKernel_two_inStarBreakFinThree hQ
  norm_num at hle
  linarith

end Papers.arxiv_2606_16571
