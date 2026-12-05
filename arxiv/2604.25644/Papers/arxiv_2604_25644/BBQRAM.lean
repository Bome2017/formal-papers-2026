module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Berti, Francesco Ghisoni,
   "Efficient Complex-Valued State Preparation on Bucket Brigade QRAM", arXiv:2604.25644v1,
   https://arxiv.org/abs/2604.25644v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bucket Brigade QRAM Query Semantics and Pipelined Routing Cost

This module formalizes Section 3.3 (`def:bbqram_query`, `lem:bbqram_cost`) of *Efficient
Complex-Valued State Preparation on Bucket Brigade QRAM* (`arXiv:2604.25644v1`) by Alessandro Berti
and Francesco Ghisoni.

## Main definitions

* `Papers.arxiv_2604_25644.BBQRAM`: a depth-`n` Bucket Brigade QRAM with `2^n` memory cells
  each storing a `t`-bit string (`2^n - 1` internal routing switches).
* `Papers.arxiv_2604_25644.bbqramQuery`: coherent BBQRAM query gate (`def:bbqram_query`) built
  directly from `Cslib.Quantum.xorQuery`.
* `Papers.arxiv_2604_25644.switchConfigStep`, `Papers.arxiv_2604_25644.addrArrivalStep`,
  `Papers.arxiv_2604_25644.busDescentStep`, `Papers.arxiv_2604_25644.pipelinedRetrievalTime`:
  explicit collision-free pipelined routing schedule on the depth-`n` binary switch tree.
* `Papers.arxiv_2604_25644.magnitudeQueryTime`, `Papers.arxiv_2604_25644.complexQueryTime`:
  total BBQRAM query latency for `2k` and `2k + 2` retrievals.

## Main results

* `Papers.arxiv_2604_25644.bbqramQuery_eval_ket`,
  `Papers.arxiv_2604_25644.bbqramQuery_eval_twice`,
  `Papers.arxiv_2604_25644.bbqramQuery_eval_superposition`: coherent query action and
  self-inverse uncomputation.
* `Papers.arxiv_2604_25644.addrArrivalStep_gt_switchConfigStep`,
  `Papers.arxiv_2604_25644.busDescentStep_gt_switchConfigStep`,
  `Papers.arxiv_2604_25644.addrArrivalStep_injective_at_depth`: causality and collision-freedom
  of pipelined routing.
* `Papers.arxiv_2604_25644.pipelinedRetrievalTime_isBigO_log2`: Lemma `lem:bbqram_cost`
  (`O(log_2 N)` pipelined retrieval time for `N = 2^n` memory cells).
* `Papers.arxiv_2604_25644.magnitudeQueryTime_isBigO_sq_log2`,
  `Papers.arxiv_2604_25644.complexQueryTime_isBigO_sq_log2`: `O(log_2^2 K)` total BBQRAM query
  time for `2k` and `2k + 2` queries on `K = 2^k` cells.
-/

public section

namespace Papers.arxiv_2604_25644

open Cslib Cslib.Quantum Filter

/-! ### BBQRAM architecture and query gate (`def:bbqram_query`) -/

/-- A Bucket Brigade QRAM of depth `n` and cell width `t`: a complete binary tree with `2^n`
memory cells storing `t`-bit strings and `2^n - 1` internal routing switches. -/
@[ext]
structure BBQRAM (n t : ℕ) where
  /-- Classical bit-string contents stored at each of the `2^n` memory-cell addresses. -/
  cell : Fin (2 ^ n) → BitString t

/-- Number of memory cells `N = 2^n` in a depth-`n` BBQRAM. -/
def BBQRAM.cellCount {n t : ℕ} (_ : BBQRAM n t) : ℕ :=
  2 ^ n

/-- Number of internal routing switches `N - 1 = 2^n - 1` in a depth-`n` BBQRAM. -/
def BBQRAM.switchCount {n t : ℕ} (_ : BBQRAM n t) : ℕ :=
  2 ^ n - 1

/-- Total classical memory footprint `t · 2^n` bits stored in the leaves of the BBQRAM. -/
def BBQRAM.memoryBits {n t : ℕ} (_ : BBQRAM n t) : ℕ :=
  t * 2 ^ n

/-- Explicit formula for `BBQRAM.cellCount`. -/
@[simp]
theorem BBQRAM.cellCount_eq {n t : ℕ} (Q : BBQRAM n t) : Q.cellCount = 2 ^ n := by
  unfold BBQRAM.cellCount; rfl

/-- Explicit formula for `BBQRAM.switchCount`. -/
@[simp]
theorem BBQRAM.switchCount_eq {n t : ℕ} (Q : BBQRAM n t) : Q.switchCount = 2 ^ n - 1 := by
  unfold BBQRAM.switchCount; rfl

/-- Explicit formula for `BBQRAM.memoryBits`. -/
@[simp]
theorem BBQRAM.memoryBits_eq {n t : ℕ} (Q : BBQRAM n t) : Q.memoryBits = t * 2 ^ n := by
  unfold BBQRAM.memoryBits; rfl

/-- Total number of nodes (internal switches plus memory cells) equals `2 · 2^n - 1`. -/
theorem BBQRAM.totalNodes {n t : ℕ} (Q : BBQRAM n t) :
    Q.switchCount + Q.cellCount = 2 * 2 ^ n - 1 := by
  simp only [BBQRAM.switchCount, BBQRAM.cellCount]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Coherent BBQRAM query (`def:bbqram_query`): implements
`|i⟩_a^n |b⟩_d^t ↦ |i⟩_a^n |b ⊕ x_i⟩_d^t` on address and data wires `A : Fin (n + t) ↪ Fin m`,
built directly on `Cslib.Quantum.xorQuery`. -/
noncomputable def bbqramQuery {n t m : ℕ} (Q : BBQRAM n t) (A : Fin (n + t) ↪ Fin m) :
    PlacedGate m :=
  xorQuery (fun i ↦ Q.cell (BitString.equivFin n i)) A

/-- Action of a BBQRAM query on computational basis states (`def:bbqram_query`):
`|i⟩_a |b⟩_d |w⟩ ↦ |i⟩_a |b ⊕ cell(i)⟩_d |w⟩`. -/
theorem bbqramQuery_eval_ket {n t m : ℕ} (Q : BBQRAM n t) (A : Fin (n + t) ↪ Fin m)
    (i : Fin (2 ^ n)) (b : BitString t) (w : {j // ¬∃ r, A r = j} → Bool) :
    (bbqramQuery Q A).eval
        (ket ((queryRegisters A).symm ((BitString.equivFin n).symm i, b, w))) =
      ket ((queryRegisters A).symm ((BitString.equivFin n).symm i, b + Q.cell i, w)) := by
  simpa [bbqramQuery] using xorQuery_eval_ket (fun x ↦ Q.cell (BitString.equivFin n x)) A
    ((BitString.equivFin n).symm i) b w

/-- A BBQRAM query is self-inverse (applying it a second time uncomputes the data register). -/
theorem bbqramQuery_eval_twice {n t m : ℕ} (Q : BBQRAM n t) (A : Fin (n + t) ↪ Fin m)
    (ψ : Qubits m) :
    (bbqramQuery Q A).eval ((bbqramQuery Q A).eval ψ) = ψ :=
  xorQuery_eval_twice (fun x ↦ Q.cell (BitString.equivFin n x)) A ψ

/-- Action of a BBQRAM query on a coherent superposition over addresses with zeroed data
register. -/
theorem bbqramQuery_eval_superposition {n t m : ℕ} (Q : BBQRAM n t) (A : Fin (n + t) ↪ Fin m)
    (c : Fin (2 ^ n) → ℂ) (w : {j // ¬∃ r, A r = j} → Bool) :
    (bbqramQuery Q A).eval
        (∑ i : Fin (2 ^ n),
          c i • ket ((queryRegisters A).symm ((BitString.equivFin n).symm i, 0, w))) =
      ∑ i : Fin (2 ^ n),
        c i • ket ((queryRegisters A).symm ((BitString.equivFin n).symm i, Q.cell i, w)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, bbqramQuery_eval_ket, zero_add]

/-! ### Pipelined routing schedule and retrieval cost (`lem:bbqram_cost`) -/

/-- Time step at which the routing switch at tree depth `d` is configured by address bit `d`. -/
def switchConfigStep (d : ℕ) : ℕ :=
  2 * d

/-- Time step at which address packet `r` (launched at time `r`) reaches tree depth `d ≤ r`. -/
def addrArrivalStep (r d : ℕ) : ℕ :=
  r + d

/-- Time step at which the data bus (launched at time `n`) reaches tree depth `d ≤ n` on descent. -/
def busDescentStep (n d : ℕ) : ℕ :=
  n + d

/-- Time step at which the data bus interacts with the addressed memory cell at depth `n`. -/
def leafInteractStep (n : ℕ) : ℕ :=
  2 * n + 1

/-- Time step at which the returning data bus passes tree depth `d ≤ n` on ascent. -/
def busAscentStep (n d : ℕ) : ℕ :=
  3 * n + 1 - d

/-- Total logical latency of one pipelined BBQRAM retrieval (descent, leaf read, bus return,
and switch unrouting) in a binary switch tree of depth `n`. -/
def pipelinedRetrievalTime (n : ℕ) : ℕ :=
  4 * n + 1

/-- Routing causality for address packets: when address packet `r` arrives at depth `d < r`,
the switch at depth `d` was strictly earlier configured by address packet `d`. -/
theorem addrArrivalStep_gt_switchConfigStep {r d : ℕ} (h : d < r) :
    switchConfigStep d < addrArrivalStep r d := by
  simp only [switchConfigStep, addrArrivalStep]
  omega

/-- Routing causality for the data bus: every switch at depth `d < n` is configured strictly
before the data bus reaches depth `d`. -/
theorem busDescentStep_gt_switchConfigStep {n d : ℕ} (h : d < n) :
    switchConfigStep d < busDescentStep n d := by
  simp only [switchConfigStep, busDescentStep]
  omega

/-- Collision-freedom among address packets: distinct address packets never occupy the same
tree depth at the same time step. -/
theorem addrArrivalStep_injective_at_depth {r₁ r₂ d : ℕ}
    (h : addrArrivalStep r₁ d = addrArrivalStep r₂ d) :
    r₁ = r₂ := by
  simp only [addrArrivalStep] at h
  omega

/-- Collision-freedom between address packets and the descending data bus. -/
theorem addrArrivalStep_lt_busDescentStep {n r d : ℕ} (hr : r < n) :
    addrArrivalStep r d < busDescentStep n d := by
  simp only [addrArrivalStep, busDescentStep]
  omega

/-- The leaf interaction happens strictly after the bus arrives at depth `n`, and the bus returns
to the root before unrouting completes. -/
theorem bus_schedule_ordered (n : ℕ) :
    busDescentStep n n < leafInteractStep n ∧
      leafInteractStep n ≤ busAscentStep n 0 ∧
      busAscentStep n 0 ≤ pipelinedRetrievalTime n := by
  simp only [busDescentStep, leafInteractStep, busAscentStep, pipelinedRetrievalTime]
  omega

/-- Base-2 logarithm of `2 ^ n` equals `n`. -/
theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- **Lemma `lem:bbqram_cost` (BBQRAM retrieval cost)**: with pipelined routing, retrieving a
memory cell (or superposition of cells) from a BBQRAM with `N = 2^n` cells costs `O(log_2 N)`
time. -/
theorem pipelinedRetrievalTime_isBigO_log2 :
    (fun n : ℕ ↦ (pipelinedRetrievalTime n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.logb 2 ((2 ^ n : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [logb_two_pow, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simp only [pipelinedRetrievalTime, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  linarith

/-- Total BBQRAM query time for the `2k` queries of the magnitude-preparation loop
(`thm:magnitude_prep`). -/
def magnitudeQueryTime (k : ℕ) : ℕ :=
  (2 * k) * pipelinedRetrievalTime k

/-- Total BBQRAM query time for the `2k + 2` queries of the real signed and complex
state-preparation procedures (`cor:real_signed`, `thm:state_prep_complex`). -/
def complexQueryTime (k : ℕ) : ℕ :=
  (2 * k + 2) * pipelinedRetrievalTime k

/-- Magnitude-preparation BBQRAM query time is `O(log_2^2 K)` for `K = 2^k`. -/
theorem magnitudeQueryTime_isBigO_sq_log2 :
    (fun k : ℕ ↦ (magnitudeQueryTime k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 10 ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [logb_two_pow, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (sq_nonneg _)]
  simp only [magnitudeQueryTime, pipelinedRetrievalTime, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  nlinarith

/-- Complex (and real signed) state-preparation BBQRAM query time is `O(log_2^2 K)` for
`K = 2^k`. -/
theorem complexQueryTime_isBigO_sq_log2 :
    (fun k : ℕ ↦ (complexQueryTime k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 20 ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [logb_two_pow, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (sq_nonneg _)]
  simp only [complexQueryTime, pipelinedRetrievalTime, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  nlinarith

end Papers.arxiv_2604_25644
