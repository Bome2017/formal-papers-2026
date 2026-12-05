module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Borrill, "Circumventing the FLP
   Impossibility Result with Open Atomic Ethernet", arXiv:2602.20444,
   https://arxiv.org/abs/2602.20444. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Distributed.FLP.Impossibility
public import CslibFrontier.Computability.Distributed.FailureDetectors.Consensus
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Liveness
public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy
public import CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit

/-!
# Upstream Distributed-Computing Foundations for `arXiv:2602.20444`

This module faithfully recalls the established distributed-computing theorems cited in Paul
Borrill's *"Circumventing the FLP Impossibility Result with Open Atomic Ethernet"*
(`arXiv:2602.20444`) directly from `Cslib` and `CslibFrontier` inside
`namespace Papers.arxiv_2602_20444`:

* **Section 1 (`main.tex:234–239`) — FLP Impossibility (Fischer–Lynch–Paterson, 1985):**
  impossibility of deterministic asynchronous consensus tolerating `f ≥ 1` crash faults among
  `n ≥ 2` processes, together with the bivalency / non-uniformity non-terminating execution.
* **Section 2 (`main.tex:260`) — Relaxations of Asynchrony:**
  Chandra–Toueg unreliable failure-detector consensus (`◇S` / `◇P`) and
  Dwork–Lynch–Stockmeyer partial-synchrony consensus (crash/omission and Byzantine).
* **Section 4.2 & Section 5 (`main.tex:343, 393`) — Herlihy's Consensus Hierarchy (1991):**
  Level-1 impossibility for atomic read/write registers (`consensus number = 1`) and Level-2
  impossibility for commuting-or-overwriting primitives including single-location `swap`
  (`consensus number ≤ 2`, contrasted with two-location memory-to-memory swap in
  `MemSwapHierarchy.lean`).
* **Section 6 (`main.tex:420–422, 434`) — Hard Partition Cut Impossibility:**
  impossibility of non-blocking atomic commit across a hard network partition cut.

All results hold strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_20444

open Cslib.FLP
open Cslib.Distributed.FailureDetectors
open Cslib.Distributed.PartialSynchrony
open Cslib.Distributed.SharedMemory
open Cslib.Distributed.AtomicCommit

/-! ### Section 1: FLP Impossibility Theorem (`main.tex:234–239`) -/

/-- **Theorem [FLP, 1985]** (`main.tex:234–236`): no deterministic message-passing protocol can
guarantee binary consensus among `n ≥ 2` processes in an asynchronous system if even one process
may crash. Directly recalls `Cslib.FLP.Consensus.one_not_exists`. -/
theorem flp_impossibility_one {P M S : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (hc : 2 ≤ Fintype.card P) :
    ¬ ∃ a : Cslib.FLP.Algorithm P M S, a.Consensus 1 :=
  Cslib.FLP.Consensus.one_not_exists hc

/-- **Theorem [FLP, 1985] (general `f ≥ 1`)** (`main.tex:234–236`): no deterministic protocol can
guarantee consensus among `n ≥ 2` processes in an asynchronous system tolerating `f ≥ 1` crash
failures. Directly recalls `Cslib.FLP.Consensus.ge_one_not_exists`. -/
theorem flp_impossibility {P M S : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    {f : ℕ} (hc : 2 ≤ Fintype.card P) (hf : 1 ≤ f) :
    ¬ ∃ a : Cslib.FLP.Algorithm P M S, a.Consensus f :=
  Cslib.FLP.Consensus.ge_one_not_exists hc hf

/-- **FLP bivalency / non-uniformity argument** (`main.tex:239`): any deterministic asynchronous
protocol satisfying `PseudoConsensus 1` among `n ≥ 2` processes admits a fair fault-free
execution in which no process ever decides. Directly recalls
`Cslib.FLP.OnePseudoConsensus.not_terminating`. -/
theorem flp_bivalent_non_terminating {P M S : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    {a : Cslib.FLP.Algorithm P M S} (hpc1 : a.PseudoConsensus 1) (hc : 2 ≤ Fintype.card P) :
    ∃ inp ss xs, a.AdmissibleRun inp 0 ss xs ∧ ∀ p, ¬ Cslib.FLP.ProcTermination p ss xs :=
  Cslib.FLP.OnePseudoConsensus.not_terminating hpc1 hc

/-! ### Section 2: Failure Detectors and Partial Synchrony (`main.tex:260`) -/

/-- **Chandra–Toueg failure-detector consensus** (`main.tex:260`, [Chandra–Toueg, JACM 1996]):
unreliable eventually strong failure detectors (`◇S`) suffice to solve deterministic consensus
in asynchronous round systems iff `n ≤ 1` or `2t < n`. Directly recalls
`Cslib.Distributed.FailureDetectors.exists_solvesFDAsyncRoundConsensus_eventuallyStrong_iff`. -/
theorem chandra_toueg_consensus_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [DecidableEq P] [Nontrivial V] (t : ℕ) :
    (∃ (S M : Type v) (π : FDAsyncRoundProtocol P V S M),
      π.SolvesFDAsyncRoundConsensus t IsEventuallyStrong) ↔
      Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P :=
  exists_solvesFDAsyncRoundConsensus_eventuallyStrong_iff P V t

/-- **Dwork–Lynch–Stockmeyer partial-synchrony omission consensus** (`main.tex:260`,
[Dwork–Lynch–Stockmeyer, JACM 1988]): deterministic consensus tolerating `t` crash/omission faults
under partial synchrony is solvable iff `n ≤ 1` or `2t < n`. Directly recalls
`Cslib.Distributed.PartialSynchrony.exists_solvesOmissionPartialSync_iff`. -/
theorem dls_omission_consensus_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [Nontrivial V] (t : ℕ) :
    (∃ (S M : Type v) (π : PartialSyncProtocol P V S M), π.SolvesOmissionPartialSync t) ↔
      Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P :=
  exists_solvesOmissionPartialSync_iff P V t

/-- **Dwork–Lynch–Stockmeyer partial-synchrony Byzantine consensus** (`main.tex:260`,
[Dwork–Lynch–Stockmeyer, JACM 1988]): deterministic consensus tolerating `t` Byzantine faults under
partial synchrony is solvable iff `n ≤ 1` or `3t < n`. Directly recalls
`Cslib.Distributed.PartialSynchrony.exists_solvesByzantinePartialSync_iff`. -/
theorem dls_byzantine_consensus_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [DecidableEq P] [Nontrivial V] (t : ℕ) :
    (∃ (S M : Type v) (π : PartialSyncProtocol P V S M), π.SolvesByzantinePartialSync t) ↔
      Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P :=
  exists_solvesByzantinePartialSync_iff P V t

/-! ### Section 4.2 & Section 5: Herlihy's Consensus Hierarchy Level 1 & Level 2 (`main.tex:343`) -/

/-- **Herlihy Level-1 impossibility for read/write registers** (`main.tex:343`, [Herlihy, TOPLAS
1991]): read/write registers have consensus number `1` and cannot solve wait-free binary consensus
between `n ≥ 2` processes. Directly recalls `not_waitFreeConsensus_registers`. -/
theorem herlihy_register_impossibility {P I S : Type*} {Val : I → Type*}
    [Fintype P] [DecidableEq P] [DecidableEq I] {init : ∀ i, Val i}
    (π : Cslib.Distributed.SharedMemory.Protocol P (fun i ↦ registerObj (init i)) S Bool)
    (hcard : 2 ≤ Fintype.card P) :
    ¬ π.SolvesWaitFreeConsensus :=
  not_waitFreeConsensus_registers π hcard

/-- **Sharp Level-1 characterization** (`main.tex:343`): wait-free binary consensus is solvable
using only atomic read/write registers iff `Fintype.card P ≤ 1`. Directly recalls
`exists_register_consensus_iff`. -/
theorem herlihy_register_consensus_iff {P : Type*} [Fintype P] [DecidableEq P] :
    (∃ (I : Type) (_ : DecidableEq I) (Val : I → Type) (init : ∀ i, Val i) (S : Type)
      (π : Cslib.Distributed.SharedMemory.Protocol P (fun i ↦ registerObj (init i)) S Bool),
      π.SolvesWaitFreeConsensus) ↔ Fintype.card P ≤ 1 :=
  exists_register_consensus_iff

/-- **Precision separation for single-location `swapObj`** (`main.tex:343, 393`): single-location
register-to-memory `swapObj` is overwriting (`IsCommutingOrOverwriting`) and therefore cannot solve
wait-free binary consensus for `n ≥ 3` processes (consensus number `≤ 2`), strictly separating it
from two-location memory-to-memory swap (`MemSwapHierarchy.lean`, consensus number `∞`). -/
theorem herlihy_single_swap_impossibility_three {P I S : Type*} {Val : I → Type*}
    [Fintype P] [DecidableEq P] [DecidableEq I] {init : ∀ i, Val i}
    (π : Cslib.Distributed.SharedMemory.Protocol P (fun i ↦ swapObj (init i)) S Bool)
    (hcard : 3 ≤ Fintype.card P) :
    ¬ π.SolvesWaitFreeConsensus :=
  not_waitFreeConsensus_rmw_of_three_le (fun i ↦ isCommutingOrOverwriting_swapObj (init i)) π hcard

/-! ### Section 6: Hard Partition Cut Impossibility (`main.tex:420–422, 434`) -/

/-- **Hard partition cut impossibility** (`main.tex:422, 434`): OAE does not defeat hard full-graph
partitions — no atomic commit protocol can guarantee non-blocking partition-cut resilience across
a nonempty two-way partition `(G₁, G₂)`. Directly recalls
`Cslib.Distributed.AtomicCommit.not_nonblocking_atomicCommit_of_partitionCut`. -/
theorem hard_partition_atomic_commit_impossible {P S M : Type*} [DecidableEq P] [DecidableEq M]
    {G₁ G₂ : Finset P} (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty) (hdisj : Disjoint G₁ G₂)
    (π : CommitProtocol P S M) :
    ¬ π.IsPartitionCutResilient G₁ G₂ :=
  not_nonblocking_atomicCommit_of_partitionCut hG₁ hG₂ hdisj π

/-- **Hard partition cut impossibility over any `n ≥ 2` sites** (`main.tex:422, 434`). Directly
recalls `Cslib.Distributed.AtomicCommit.not_exists_partitionCutResilient_atomicCommit`. -/
theorem hard_partition_cut_impossible_of_two_le {P S M : Type*} [DecidableEq P] [DecidableEq M]
    [Fintype P] (hcard : 2 ≤ Fintype.card P) (π : CommitProtocol P S M) :
    ¬ (∀ G₁ G₂ : Finset P, G₁.Nonempty → G₂.Nonempty → Disjoint G₁ G₂ →
        G₁ ∪ G₂ = Finset.univ → π.IsPartitionCutResilient G₁ G₂) :=
  not_exists_partitionCutResilient_atomicCommit hcard π

end Papers.arxiv_2602_20444
