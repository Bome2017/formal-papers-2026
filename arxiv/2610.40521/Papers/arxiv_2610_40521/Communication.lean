module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Oded Lachish, Nikhil
   S. Mande, "Directed Cut-Query Complexity of Finding a King", arXiv:2610.40521 (v1),
   https://arxiv.org/abs/2610.40521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40521.Structure
import Mathlib.Data.Nat.Log

/-!
# Two-Party Communication Simulation of Directed Cut Queries

This module formalizes Section 4 (`\label{sec:communication}`) of Ziad Ismaili Alaoui, Oded
Lachish, and Nikhil S. Mande, *Directed Cut-Query Complexity of Finding a King*
(`arXiv:2610.40521v1`):

1. **Edge-partitioned two-party model**:
   - `EdgePartition n`: a boolean assignment `aliceOwns : Fin n → Fin n → Bool` partitioning
     the unordered pairs of vertices between Alice and Bob (`aliceOwns u v = aliceOwns v u`).
   - `aliceCutCount` and `bobCutCount`: the number of directed cut edges from $S$ to
     $[n] \setminus S$ owned by Alice and Bob respectively, satisfying
     `cutCount_eq_aliceCutCount_add_bobCutCount` ($c_T(S) = c_A(T, S) + c_B(T, S)$) and
     `aliceCutCount_le_choose_two`, `bobCutCount_le_choose_two`
     ($c_A(T, S), c_B(T, S) \le \binom{n}{2}$).
2. **Deterministic communication protocols and simulation (`\label{sec:communication}`)**:
   - `EdgeCommProtocol`: inductive deterministic two-party communication protocol where each
     round exchanges a bounded integer message in `Fin B` (costing `Nat.clog 2 B` bits per
     message) depending only on the sender's owned edges.
   - `simulateCutQuery`: simulates any deterministic cut-query tree on an edge-partitioned
     tournament by exchanging Alice's and Bob's partial cut counts (`≤ n.choose 2`) at each
     query, proving `simulateCutQuery_eval_and_bits`.
   - `ddcKing_comm_simulation_bound`: combining `simulateCutQuery` with the equivalence
     `solvesKing_iff_solvesMod` (`\label{cor:equivalence}`), any $q$-query deterministic
     cut-query algorithm solving `KING_n` yields a deterministic two-party communication protocol
     solving `MOD_n` with at most $2 q \lceil \log_2(\binom{n}{2} + 1) \rceil$ bits of
     communication.

## Main declarations

- `Papers.«arxiv-2610.40521».EdgePartition`
- `Papers.«arxiv-2610.40521».aliceCutCount`, `Papers.«arxiv-2610.40521».bobCutCount`
- `Papers.«arxiv-2610.40521».cutCount_eq_aliceCutCount_add_bobCutCount`
- `Papers.«arxiv-2610.40521».EdgeCommProtocol`
- `Papers.«arxiv-2610.40521».simulateCutQuery`
- `Papers.«arxiv-2610.40521».ddcKing_comm_simulation_bound`

## Source correspondence

- `main.tex`:
  - `\label{sec:communication}` (`main.tex:303-309`): `EdgePartition`, `aliceCutCount`,
    `bobCutCount`, `cutCount_eq_aliceCutCount_add_bobCutCount`, `EdgeCommProtocol`,
    `simulateCutQuery`, `ddcKing_comm_simulation_bound`.
-/

public section

open Finset

namespace Papers.arxiv_2610_40521

section EdgePartitionCuts

/-- A partition of unordered vertex pairs of `Fin n` between Alice (`true`) and Bob (`false`). -/
@[ext]
structure EdgePartition (n : ℕ) where
  /-- Indicator of whether Alice owns the unordered pair `{u, v}`. -/
  aliceOwns : Fin n → Fin n → Bool
  /-- Symmetry on unordered pairs. -/
  symm : ∀ u v : Fin n, aliceOwns u v = aliceOwns v u

/-- Number of directed edges of `D` from `S` to `Sᶜ` owned by Alice under `P`. -/
noncomputable def aliceCutCount {n : ℕ} (P : EdgePartition n) (D : Digraph (Fin n))
    (S : Finset (Fin n)) : ℕ := by
  classical
  exact #{p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2 ∧ P.aliceOwns p.1 p.2 = true}

/-- Number of directed edges of `D` from `S` to `Sᶜ` owned by Bob under `P`. -/
noncomputable def bobCutCount {n : ℕ} (P : EdgePartition n) (D : Digraph (Fin n))
    (S : Finset (Fin n)) : ℕ := by
  classical
  exact #{p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2 ∧ P.aliceOwns p.1 p.2 = false}

/-- `aliceCutCount P D S` depends only on `D`'s adjacency on pairs owned by Alice. -/
lemma aliceCutCount_congr {n : ℕ} (P : EdgePartition n) {D₁ D₂ : Digraph (Fin n)}
    (hA : ∀ u v : Fin n, P.aliceOwns u v = true → (D₁.Adj u v ↔ D₂.Adj u v))
    (S : Finset (Fin n)) :
    aliceCutCount P D₁ S = aliceCutCount P D₂ S := by
  classical
  unfold aliceCutCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, (hA p.1 p.2 h4).mp h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, (hA p.1 p.2 h4).mpr h3, h4⟩⟩

/-- `bobCutCount P D S` depends only on `D`'s adjacency on pairs owned by Bob. -/
lemma bobCutCount_congr {n : ℕ} (P : EdgePartition n) {D₁ D₂ : Digraph (Fin n)}
    (hB : ∀ u v : Fin n, P.aliceOwns u v = false → (D₁.Adj u v ↔ D₂.Adj u v))
    (S : Finset (Fin n)) :
    bobCutCount P D₁ S = bobCutCount P D₂ S := by
  classical
  unfold bobCutCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, (hB p.1 p.2 h4).mp h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, (hB p.1 p.2 h4).mpr h3, h4⟩⟩

/-- Decomposition of the directed cut count `cutCount D S` into Alice's and Bob's cut counts
(`main.tex:306`). -/
theorem cutCount_eq_aliceCutCount_add_bobCutCount {n : ℕ} (P : EdgePartition n)
    (D : Digraph (Fin n)) (S : Finset (Fin n)) :
    cutCount D S = aliceCutCount P D S + bobCutCount P D S := by
  classical
  rw [cutCount_eq_card_filter]
  unfold aliceCutCount bobCutCount
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2)
    (p := fun p : Fin n × Fin n ↦ P.aliceOwns p.1 p.2 = true)
  convert hsplit.symm using 2
  · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  · congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
    tauto

/-- Alice's cut count on any tournament is at most `n.choose 2` (`main.tex:306`). -/
theorem aliceCutCount_le_choose_two {n : ℕ} (P : EdgePartition n) {D : Digraph (Fin n)}
    (hD : D.IsTournament) (S : Finset (Fin n)) :
    aliceCutCount P D S ≤ n.choose 2 := by
  have hsum : cutCount D S ≤ n.choose 2 := by
    have harc := hD.arcCount_eq_choose_two
    rw [Fintype.card_fin] at harc
    have hle_arc : cutCount D S ≤ D.arcCount := by
      classical
      rw [cutCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
      exact Finset.card_le_card fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2.2
    omega
  have hdecomp := cutCount_eq_aliceCutCount_add_bobCutCount P D S
  omega

/-- Bob's cut count on any tournament is at most `n.choose 2` (`main.tex:306`). -/
theorem bobCutCount_le_choose_two {n : ℕ} (P : EdgePartition n) {D : Digraph (Fin n)}
    (hD : D.IsTournament) (S : Finset (Fin n)) :
    bobCutCount P D S ≤ n.choose 2 := by
  have hsum : cutCount D S ≤ n.choose 2 := by
    have harc := hD.arcCount_eq_choose_two
    rw [Fintype.card_fin] at harc
    have hle_arc : cutCount D S ≤ D.arcCount := by
      classical
      rw [cutCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
      exact Finset.card_le_card fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2.2
    omega
  have hdecomp := cutCount_eq_aliceCutCount_add_bobCutCount P D S
  omega

end EdgePartitionCuts

section TwoPartyProtocol

/-- A deterministic two-party communication protocol on edge-partitioned `n`-vertex digraphs
with output in `α`. In each internal node, either Alice or Bob computes a message in `Fin B`
from their owned edges and both parties transition on the sent message. -/
inductive EdgeCommProtocol (n : ℕ) (P : EdgePartition n) (α : Type*) : Type _
  | output (ans : α) : EdgeCommProtocol n P α
  | aliceSend {B : ℕ} (msg : Digraph (Fin n) → Fin B)
      (hmsg : ∀ D₁ D₂ : Digraph (Fin n),
        (∀ u v, P.aliceOwns u v = true → (D₁.Adj u v ↔ D₂.Adj u v)) → msg D₁ = msg D₂)
      (next : Fin B → EdgeCommProtocol n P α) : EdgeCommProtocol n P α
  | bobSend {B : ℕ} (msg : Digraph (Fin n) → Fin B)
      (hmsg : ∀ D₁ D₂ : Digraph (Fin n),
        (∀ u v, P.aliceOwns u v = false → (D₁.Adj u v ↔ D₂.Adj u v)) → msg D₁ = msg D₂)
      (next : Fin B → EdgeCommProtocol n P α) : EdgeCommProtocol n P α

namespace EdgeCommProtocol

/-- Evaluate a deterministic two-party communication protocol on `D`. -/
def eval {n : ℕ} {P : EdgePartition n} {α : Type*} :
    EdgeCommProtocol n P α → Digraph (Fin n) → α
  | .output ans, _ => ans
  | .aliceSend msg _ next, D => (next (msg D)).eval D
  | .bobSend msg _ next, D => (next (msg D)).eval D

/-- Bit complexity of a deterministic two-party protocol on input `D`, charging `Nat.clog 2 B`
bits for each message in `Fin B`. -/
def bitsUsed {n : ℕ} {P : EdgePartition n} {α : Type*} :
    EdgeCommProtocol n P α → Digraph (Fin n) → ℕ
  | .output _, _ => 0
  | .aliceSend (B := B) msg _ next, D => Nat.clog 2 B + (next (msg D)).bitsUsed D
  | .bobSend (B := B) msg _ next, D => Nat.clog 2 B + (next (msg D)).bitsUsed D

end EdgeCommProtocol

/-- Simulate a deterministic directed cut-query tree `alg` by a deterministic two-party
communication protocol over edge partition `P` (`main.tex:306`): at each query `S`, Alice sends
`min (aliceCutCount P D S) (n.choose 2)` and Bob sends `min (bobCutCount P D S) (n.choose 2)`,
requiring `2 * Nat.clog 2 (n.choose 2 + 1)` bits per query. -/
noncomputable def simulateCutQuery {n : ℕ} (P : EdgePartition n) {α : Type*} :
    CutQueryTree (Fin n) α → EdgeCommProtocol n P α
  | .output ans => .output ans
  | .query S next =>
    .aliceSend
      (B := n.choose 2 + 1)
      (fun D ↦ ⟨min (aliceCutCount P D S) (n.choose 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      (fun D₁ D₂ hA ↦ by
        ext
        simp [aliceCutCount_congr P hA S])
      fun mA ↦
        .bobSend
          (B := n.choose 2 + 1)
          (fun D ↦ ⟨min (bobCutCount P D S) (n.choose 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
          (fun D₁ D₂ hB ↦ by
            ext
            simp [bobCutCount_congr P hB S])
          fun mB ↦ simulateCutQuery P (next (mA.1 + mB.1))

/-- On every `n`-vertex tournament `D`, `simulateCutQuery P alg` outputs `alg.eval (cutCount D)`
and uses `2 * alg.queriesMade (cutCount D) * Nat.clog 2 (n.choose 2 + 1)` bits of communication
(`main.tex:306`). -/
theorem simulateCutQuery_eval_and_bits {n : ℕ} (P : EdgePartition n) {α : Type*}
    {D : Digraph (Fin n)} (hD : D.IsTournament) (alg : CutQueryTree (Fin n) α) :
    (simulateCutQuery P alg).eval D = alg.eval (cutCount D) ∧
    (simulateCutQuery P alg).bitsUsed D =
      2 * alg.queriesMade (cutCount D) * Nat.clog 2 (n.choose 2 + 1) := by
  induction alg with
  | output ans =>
    simp [simulateCutQuery, EdgeCommProtocol.eval, EdgeCommProtocol.bitsUsed]
  | query S next ih =>
    simp only [simulateCutQuery, EdgeCommProtocol.eval, EdgeCommProtocol.bitsUsed,
      CutQueryTree.eval_query, CutQueryTree.queriesMade_query]
    have hA : min (aliceCutCount P D S) (n.choose 2) = aliceCutCount P D S :=
      Nat.min_eq_left (aliceCutCount_le_choose_two P hD S)
    have hB : min (bobCutCount P D S) (n.choose 2) = bobCutCount P D S :=
      Nat.min_eq_left (bobCutCount_le_choose_two P hD S)
    rw [hA, hB, ← cutCount_eq_aliceCutCount_add_bobCutCount P D S]
    obtain ⟨heval, hbits⟩ := ih (cutCount D S)
    refine ⟨heval, ?_⟩
    rw [hbits]
    ring

/-- **Alternative lower bound reduction via communication (`\label{sec:communication}`)**:
if `alg` is a deterministic directed cut-query algorithm solving `KING_n` in at most `q` queries,
then for every edge partition `P` of `Fin n`, `simulateCutQuery P alg` is a deterministic
two-party communication protocol computing a maximum-outdegree vertex on every `n`-vertex
tournament using at most `2 * q * Nat.clog 2 (n.choose 2 + 1)` bits of communication. -/
theorem ddcKing_comm_simulation_bound {n q : ℕ} {alg : CutQueryTree (Fin n) (Fin n)}
    (hsol : SolvesKing n alg) (hq : alg.worstCaseQueries ≤ q) (P : EdgePartition n) :
    (∀ D : Digraph (Fin n), D.IsTournament →
      IsMaxOutDegree D ((simulateCutQuery P alg).eval D)) ∧
    (∀ D : Digraph (Fin n), D.IsTournament →
      (simulateCutQuery P alg).bitsUsed D ≤ 2 * q * Nat.clog 2 (n.choose 2 + 1)) := by
  have hmod : SolvesMod n alg := (solvesKing_iff_solvesMod n alg).mp hsol
  rw [solvesMod_iff] at hmod
  refine ⟨fun D hD ↦ ?_, fun D hD ↦ ?_⟩
  · rw [(simulateCutQuery_eval_and_bits P hD alg).1]
    exact hmod D hD
  · rw [(simulateCutQuery_eval_and_bits P hD alg).2]
    have hqD : alg.queriesMade (cutCount D) ≤ q :=
      (alg.queriesMade_le_worstCaseQueries hD).trans hq
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hqD)

end TwoPartyProtocol

section NonVacuityWitnesses

/-- Transitive tournament on `Fin 3` where `0 → 1`, `0 → 2`, and `1 → 2`. -/
def transTournamentFinThree : Digraph (Fin 3) where
  Adj i j := i.1 < j.1

/-- `transTournamentFinThree` is a tournament on `Fin 3`. -/
theorem transTournamentFinThree_isTournament : transTournamentFinThree.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun x h ↦ lt_irrefl _ h, fun x y hxy ↦ ?_⟩
  dsimp [transTournamentFinThree]
  have hne : x.1 ≠ y.1 := Fin.val_ne_of_ne hxy
  omega

/-- Concrete non-vacuity sanity check: `Covers` and `Covers.not_isKing` hold nontrivially on
`transTournamentFinThree`, while `0` is a king with maximum outdegree. -/
theorem transTournamentFinThree_cover_and_king :
    Covers transTournamentFinThree 0 2 ∧
      ¬ transTournamentFinThree.IsKing 2 ∧
      transTournamentFinThree.IsKing 0 ∧
      IsMaxOutDegree transTournamentFinThree 0 := by
  have hcov : Covers transTournamentFinThree 0 2 := by
    rw [covers_iff]
    refine ⟨show (0 : ℕ) < 2 by omega, fun x hx ↦ ?_⟩
    dsimp [transTournamentFinThree] at hx
    omega
  refine ⟨hcov, hcov.not_isKing transTournamentFinThree_isTournament, fun w ↦ ?_,
    isMaxOutDegree_iff.mpr fun w ↦ ?_⟩
  · by_cases hw : w = 0
    · exact Or.inl hw
    · right; left
      dsimp [transTournamentFinThree]
      have hw_ne : w.1 ≠ 0 := fun h ↦ hw (Fin.ext h)
      omega
  · classical
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx ⊢
    dsimp [transTournamentFinThree] at hx ⊢
    exact ⟨hx.1, Nat.zero_lt_of_lt hx.2⟩

/-- Concrete non-vacuity sanity check: on `Digraph.cycTournamentFinThree`, there exists a
deterministic cut-query algorithm solving `KING 3` in at most `2` queries whose two-party
communication simulation under the trivial partition computes a maximum-outdegree vertex. -/
theorem cycTournamentFinThree_joint_witness :
    let P : EdgePartition 3 := ⟨fun _ _ ↦ true, fun _ _ ↦ rfl⟩
    ∃ alg : CutQueryTree (Fin 3) (Fin 3),
      SolvesKing 3 alg ∧
      alg.worstCaseQueries ≤ 2 ∧
      IsMaxOutDegree Digraph.cycTournamentFinThree
        ((simulateCutQuery P alg).eval Digraph.cycTournamentFinThree) := by
  intro P
  obtain ⟨alg, hsol, hq⟩ := exists_solvesKing_queries_le (by omega : 1 ≤ 3)
  have hcomm := (ddcKing_comm_simulation_bound hsol hq P).1
    Digraph.cycTournamentFinThree Digraph.isTournament_cycTournamentFinThree
  exact ⟨alg, hsol, by simpa using hq, hcomm⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_40521
