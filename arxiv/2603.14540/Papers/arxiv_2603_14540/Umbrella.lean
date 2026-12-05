module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14540.CantorOdometerExample
public import Papers.arxiv_2603_14540.ClopenPartitions
public import Papers.arxiv_2603_14540.CompactifiedOdometerExample
public import Papers.arxiv_2603_14540.EssentialMinimality
public import Papers.arxiv_2603_14540.GlobalPeriodicity
public import Papers.arxiv_2603_14540.HDiagram
public import Papers.arxiv_2603_14540.HDiagramPaths
public import Papers.arxiv_2603_14540.SeparatedBratteli
public import Papers.arxiv_2603_14540.ShiftAndBitwiseNotExamples

/-!
# Combinatorial Approximations of Dynamical Systems: A Separated Graph Approach

Root umbrella module for the Lean 4 formalization of Joan Claramunt, *Combinatorial
approximations of dynamical systems: a separated graph approach* (`arXiv:2603.14540v1`), using
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Module inventory

* `Papers.arxiv_2603_14540.ClopenPartitions`: refined and $h$-refined sequences of clopen
  partitions (Section 2.1).
* `Papers.arxiv_2603_14540.SeparatedBratteli`: separated graphs, separated Bratteli diagrams,
  and separated graph examples (Section 2.2).
* `Papers.arxiv_2603_14540.HDiagram`: two-colored $h$-diagrams, unique outgoing blue/red
  edges, and level cardinalities (Section 3).
* `Papers.arxiv_2603_14540.HDiagramPaths`: blue/red rhombi, finite alternating paths, and
  canonical homeomorphism from infinite blue paths to $X$ (Section 3).
* `Papers.arxiv_2603_14540.GlobalPeriodicity`: combinatorial characterization of global
  periodicity $h^m = \mathrm{id}_X$ (Section 4.1).
* `Papers.arxiv_2603_14540.EssentialMinimality`: combinatorial characterization of essential
  minimality and minimality via property `(EM)` (Section 4.2).
* `Papers.arxiv_2603_14540.ShiftAndBitwiseNotExamples`: worked examples for the two-sided
  full shift and bit-wise NOT on $\{0,1\}^{\mathbb{Z}}$ (Sections 2.1, 3.1, 3.2, 4.1).
* `Papers.arxiv_2603_14540.CantorOdometerExample`: worked example for the Cantor odometer
  `PiNat.odometer` on $\{0,1\}^{\mathbb{N}_0}$ and proof of minimality (Sections 2.1, 3.3, 4.2).
* `Papers.arxiv_2603_14540.CompactifiedOdometerExample`: worked example for the shift map on
  `OnePoint ℤ` and proof of essential minimality with unique minimal set $\{\infty\}$
  (Sections 2.1, 3.4, 4.2).
-/

public section

namespace Papers.arxiv_2603_14540

/-- **Main Theorem (Introduction, lines 519–525)**: Let $X$ be a nonempty compact metric space,
$h : X \simeqₜ X$ a homeomorphism, and $P$ an $h$-refined clopen partition sequence giving an
associated $h$-diagram. Then:
- $(X, h)$ is essentially minimal if and only if the $h$-diagram is essentially minimal;
- for any $m \in \mathbb{N}$, $h^m = \mathrm{id}_X$ if and only if the $h$-diagram has global
  periodicity $m$. -/
theorem main_hDiagram_characterization {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsHRefinedPartitionSeq h P) :
    (IsEssentiallyMinimal h ↔ IsEssentiallyMinimalDiagram h P) ∧
      (∀ m : ℕ, h ^ m = 1 ↔ HasGlobalPeriodicity h P m) :=
  ⟨isEssentiallyMinimal_iff_isEssentiallyMinimalDiagram hP,
    pow_eq_one_iff_hasGlobalPeriodicity hP⟩

/-- Existence and characterization form of the Introduction main theorem: on any nonempty totally
disconnected compact metric space $X$, every homeomorphism $h : X \simeqₜ X$ admits an $h$-refined
clopen partition sequence $P$ whose $h$-diagram characterizes both essential minimality and global
periodicity. -/
theorem exists_hDiagram_characterization {X : Type*} [MetricSpace X] [CompactSpace X]
    [TotallyDisconnectedSpace X] [Nonempty X] (h : X ≃ₜ X) :
    ∃ P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X),
      IsHRefinedPartitionSeq h P ∧
      (IsEssentiallyMinimal h ↔ IsEssentiallyMinimalDiagram h P) ∧
      (∀ m : ℕ, h ^ m = 1 ↔ HasGlobalPeriodicity h P m) :=
  let ⟨P, hP⟩ := exists_isHRefinedPartitionSeq h
  ⟨P, hP, main_hDiagram_characterization hP⟩

end Papers.arxiv_2603_14540
