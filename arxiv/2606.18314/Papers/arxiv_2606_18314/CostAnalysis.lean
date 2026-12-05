module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Repair
   Entropy in Dynamic Geometric Nearest-Neighbour Structures", arXiv:2606.18314,
   https://arxiv.org/abs/2606.18314. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Memory
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_18314.RepairAlgorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Repair--Rebuild Crossover, Expiry Heap, and Per-Step Cost (`prop:cross` and `thm:cost`)

Formalizes Proposition 1 (`\label{prop:cross}`, `main.tex:233-239`), the cumulative expiry clock
invariant (`main.tex:476-480`), and Theorem 2 (`\label{thm:cost}`, `main.tex:482-493`) for
`arXiv:2606.18314`:

* **Proposition 1 (`proposition_crossover`, `proposition_crossover_nat`)**: for incremental repair
  cost `h(|F_t|, H)` non-decreasing in both arguments and rebuild cost `g(N) + τ(b_N)` independent
  of `|F_t|` and `H`, there exists a pressure threshold `P*(H) ∈ [0, 1]`, non-increasing in `H`,
  above which rebuild strictly beats incremental repair and below which incremental repair is no
  slower than rebuild.
* **Cumulative expiry clock (`cumulative_clock_safety`, `repairFrontier_subset_expired`)**:
  accumulating per-step bounds `S_t = ∑_{s < t} ε_s`, a certificate computed at clock `S_{t₀}`
  stays valid whenever `S_t < S_{t₀} + c_i / 4`, so popping all expired keys
  `S_{t₀} + c_i / 4 ≤ S_t` misses no failed certificate.
* **Word-RAM binary heap and Theorem 2 (`binaryHeap_batch_cost`, `card_gridBlockPoints_le_mul`,
  `theorem_cost_step_isBigO`, `theorem_cost_cheaper_of_isLittleO`, `theorem_cost_cheaper_iff`)**:
  backing expiry maintenance with the verified Word-RAM indexed binary heap
  (`Cslib.DataStructure.PriorityQueue.BinaryHeap.Memory`) and bounded cell occupancy `M` gives
  per-step cost `O(|F_t| log N)`, which is asymptotically cheaper than a `Θ(N)` rebuild precisely
  when `|F_t| = o(N / log N)`.
-/

public section

namespace Papers.arxiv_2606_18314

open Filter Asymptotics
open Cslib.DataStructure.PriorityQueue

/-! ### 1. Proposition 1: Repair--rebuild crossover (`prop:cross`) -/

/-- Pressure crossover threshold $P^\ast(H) \in [0, 1]$ for continuous frontier size
(`prop:cross`, `main.tex:233-239`). -/
noncomputable def crossoverThreshold (h : ℝ → ℝ → ℝ) (rebuildCost : ℝ) (N : ℕ) (H : ℝ) : ℝ :=
  sInf (insert (1 : ℝ) {P : ℝ | P ∈ Set.Icc (0 : ℝ) 1 ∧ rebuildCost < h (P * (N : ℝ)) H})

private theorem crossoverSet_nonempty (h : ℝ → ℝ → ℝ) (rebuildCost : ℝ) (N : ℕ) (H : ℝ) :
    (insert (1 : ℝ) {P : ℝ | P ∈ Set.Icc (0 : ℝ) 1 ∧ rebuildCost < h (P * (N : ℝ)) H}).Nonempty :=
  ⟨1, Set.mem_insert 1 _⟩

private theorem crossoverSet_bddBelow (h : ℝ → ℝ → ℝ) (rebuildCost : ℝ) (N : ℕ) (H : ℝ) :
    BddBelow (insert (1 : ℝ)
      {P : ℝ | P ∈ Set.Icc (0 : ℝ) 1 ∧ rebuildCost < h (P * (N : ℝ)) H}) := by
  refine ⟨0, fun x hx ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hx'
  · norm_num
  · exact hx'.1.1

/-- Upper bound on `crossoverThreshold`: any pressure `P ∈ [0, 1]` where rebuild strictly beats
incremental repair bounds `crossoverThreshold` from above. -/
theorem crossoverThreshold_le_of_lt {h : ℝ → ℝ → ℝ} {R : ℝ} {N : ℕ} {H P : ℝ}
    (hP : P ∈ Set.Icc (0 : ℝ) 1) (hlt : R < h (P * (N : ℝ)) H) :
    crossoverThreshold h R N H ≤ P :=
  csInf_le (crossoverSet_bddBelow h R N H) (Set.mem_insert_of_mem 1 ⟨hP, hlt⟩)

/-- `crossoverThreshold` is at most `1`. -/
theorem crossoverThreshold_le_one (h : ℝ → ℝ → ℝ) (R : ℝ) (N : ℕ) (H : ℝ) :
    crossoverThreshold h R N H ≤ 1 :=
  csInf_le (crossoverSet_bddBelow h R N H) (Set.mem_insert 1 _)

/-- Lower bound on `crossoverThreshold`: any `a ≤ 1` below every winning rebuild pressure is at
most `crossoverThreshold`. -/
theorem le_crossoverThreshold_of_forall {h : ℝ → ℝ → ℝ} {R : ℝ} {N : ℕ} {H a : ℝ}
    (ha1 : a ≤ 1) (hle : ∀ P ∈ Set.Icc (0 : ℝ) 1, R < h (P * (N : ℝ)) H → a ≤ P) :
    a ≤ crossoverThreshold h R N H := by
  refine le_csInf (crossoverSet_nonempty h R N H) fun x hx ↦ ?_
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨hIcc, hlt⟩
  · exact ha1
  · exact hle x hIcc hlt

/-- **Proposition 1 (`prop:cross`, `main.tex:233-239`)**: for `h` non-decreasing in both frontier
size and entropy, and rebuild cost `g N + τ (b N)` independent of `|F_t|` and `H`, the pressure
threshold `P*(H) = crossoverThreshold h (g N + τ (b N)) N H` lies in `[0, 1]`, is non-increasing
in `H`, satisfies `g N + τ (b N) < h (P * N) H` for all `P ∈ (P*(H), 1]`, and satisfies
`h (P * N) H ≤ g N + τ (b N)` for all `P ∈ [0, P*(H))`. -/
theorem proposition_crossover {h : ℝ → ℝ → ℝ}
    (hmono_size : ∀ H, Monotone (fun s ↦ h s H))
    (hmono_ent : ∀ s, Monotone (fun H ↦ h s H))
    (g τ : ℝ → ℝ) (b : ℕ → ℝ) (N : ℕ) :
    let R := g (N : ℝ) + τ (b N)
    let Pstar := crossoverThreshold h R N
    (∀ H, Pstar H ∈ Set.Icc (0 : ℝ) 1) ∧
    Antitone Pstar ∧
    (∀ H P, P ∈ Set.Icc (0 : ℝ) 1 → Pstar H < P → R < h (P * (N : ℝ)) H) ∧
    (∀ H P, P ∈ Set.Icc (0 : ℝ) 1 → P < Pstar H → h (P * (N : ℝ)) H ≤ R) := by
  dsimp only
  set R := g (N : ℝ) + τ (b N)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H
    refine ⟨le_csInf (crossoverSet_nonempty h R N H) fun x hx ↦ ?_,
      csInf_le (crossoverSet_bddBelow h R N H) (Set.mem_insert 1 _)⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · norm_num
    · exact hx'.1.1
  · intro H₁ H₂ h12
    refine csInf_le_csInf (crossoverSet_bddBelow h R N H₂) (crossoverSet_nonempty h R N H₁) ?_
    intro P hP
    rcases Set.mem_insert_iff.mp hP with rfl | ⟨hIcc, hlt⟩
    · exact Set.mem_insert 1 _
    · exact Set.mem_insert_of_mem 1 ⟨hIcc, hlt.trans_le (hmono_ent (P * (N : ℝ)) h12)⟩
  · intro H P hPIcc hlt
    rw [crossoverThreshold, csInf_lt_iff (crossoverSet_bddBelow h R N H)
      (crossoverSet_nonempty h R N H)] at hlt
    obtain ⟨P', hP'mem, hP'lt⟩ := hlt
    rcases Set.mem_insert_iff.mp hP'mem with rfl | ⟨_, hRlt⟩
    · linarith [hPIcc.2]
    · have hmul : P' * (N : ℝ) ≤ P * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hP'lt.le (Nat.cast_nonneg N)
      exact hRlt.trans_le (hmono_size H hmul)
  · intro H P hPIcc hlt
    by_contra hnot
    push Not at hnot
    have hmem : P ∈ insert (1 : ℝ) {Q : ℝ | Q ∈ Set.Icc (0 : ℝ) 1 ∧ R < h (Q * (N : ℝ)) H} :=
      Set.mem_insert_of_mem 1 ⟨hPIcc, hnot⟩
    have hle : crossoverThreshold h R N H ≤ P := csInf_le (crossoverSet_bddBelow h R N H) hmem
    linarith

/-- Discrete-pressure crossover threshold $P^\ast(H) \in [0, 1]$ for `ℕ`-indexed frontier size
`h(|F_t|, H)` (`prop:cross`, `main.tex:233-239`). -/
noncomputable def crossoverThresholdNat (h : ℕ → ℝ → ℝ) (rebuildCost : ℝ) (N : ℕ) (H : ℝ) : ℝ :=
  sInf (insert (1 : ℝ) {P : ℝ | P ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ k : ℕ, k ≤ N ∧ (k : ℝ) / (N : ℝ) ≤ P ∧ rebuildCost < h k H})

/-- Discrete-pressure form of Proposition 1 (`prop:cross`) for `P_t = |F_t| / N`. -/
theorem proposition_crossover_nat {h : ℕ → ℝ → ℝ}
    (hmono_size : ∀ H, Monotone (fun k ↦ h k H))
    (hmono_ent : ∀ k, Monotone (fun H ↦ h k H))
    (g τ : ℝ → ℝ) (b : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    let R := g (N : ℝ) + τ (b N)
    let Pstar := crossoverThresholdNat h R N
    (∀ H, Pstar H ∈ Set.Icc (0 : ℝ) 1) ∧
    Antitone Pstar ∧
    (∀ H (k : ℕ), k ≤ N → Pstar H < (k : ℝ) / (N : ℝ) → R < h k H) ∧
    (∀ H (k : ℕ), k ≤ N → (k : ℝ) / (N : ℝ) < Pstar H → h k H ≤ R) := by
  dsimp only
  set R := g (N : ℝ) + τ (b N)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hne : ∀ H, (insert (1 : ℝ) {P : ℝ | P ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ k : ℕ, k ≤ N ∧ (k : ℝ) / (N : ℝ) ≤ P ∧ R < h k H}).Nonempty :=
    fun _ ↦ ⟨1, Set.mem_insert 1 _⟩
  have hbdd : ∀ H, BddBelow (insert (1 : ℝ) {P : ℝ | P ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ k : ℕ, k ≤ N ∧ (k : ℝ) / (N : ℝ) ≤ P ∧ R < h k H}) := by
    intro H
    refine ⟨0, fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · norm_num
    · exact hx'.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H
    refine ⟨le_csInf (hne H) fun x hx ↦ ?_, csInf_le (hbdd H) (Set.mem_insert 1 _)⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · norm_num
    · exact hx'.1.1
  · intro H₁ H₂ h12
    refine csInf_le_csInf (hbdd H₂) (hne H₁) fun P hP ↦ ?_
    rcases Set.mem_insert_iff.mp hP with rfl | ⟨hIcc, k, hkN, hkP, hlt⟩
    · exact Set.mem_insert 1 _
    · exact Set.mem_insert_of_mem 1 ⟨hIcc, k, hkN, hkP, hlt.trans_le (hmono_ent k h12)⟩
  · intro H k hkN hlt
    rw [crossoverThresholdNat, csInf_lt_iff (hbdd H) (hne H)] at hlt
    obtain ⟨P', hP'mem, hP'lt⟩ := hlt
    have hkdiv_le : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hkN)
    rcases Set.mem_insert_iff.mp hP'mem with rfl | ⟨_, k', _, hk'P', hRlt⟩
    · linarith
    · have hk'lt : (k' : ℝ) < (k : ℝ) := by
        have hdiv : (k' : ℝ) / (N : ℝ) < (k : ℝ) / (N : ℝ) := hk'P'.trans_lt hP'lt
        exact (div_lt_div_iff_of_pos_right hNpos).mp hdiv
      have hk'le : k' ≤ k := Nat.le_of_lt (by exact_mod_cast hk'lt)
      exact hRlt.trans_le (hmono_size H hk'le)
  · intro H k hkN hlt
    by_contra hnot
    push Not at hnot
    have hkIcc : (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hkN)⟩
    have hmem : (k : ℝ) / (N : ℝ) ∈ insert (1 : ℝ) {P : ℝ | P ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ k' : ℕ, k' ≤ N ∧ (k' : ℝ) / (N : ℝ) ≤ P ∧ R < h k' H} :=
      Set.mem_insert_of_mem 1 ⟨hkIcc, k, hkN, le_rfl, hnot⟩
    have hle : crossoverThresholdNat h R N H ≤ (k : ℝ) / (N : ℝ) := csInf_le (hbdd H) hmem
    linarith

/-! ### 2. Cumulative displacement clock and expiry keys (`main.tex:476-480`) -/

section CumulativeClock

variable {X : Type*} [PseudoMetricSpace X]

/-- Cumulative displacement clock $S_t = \sum_{s < t} \varepsilon_s$ (`main.tex:476`). -/
def cumClock (ε : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, ε s

/-- Cumulative clock step recurrence. -/
theorem cumClock_succ (ε : ℕ → ℝ) (t : ℕ) : cumClock ε (t + 1) = cumClock ε t + ε t :=
  Finset.sum_range_succ ε t

/-- Triangle inequality across steps: every point moves by at most `S_t - S_{t₀}` from step `t₀`
to step `t ≥ t₀`. -/
theorem dist_le_cumClock_sub {N : ℕ} {p : ℕ → Fin N → X} {ε : ℕ → ℝ}
    (hstep : ∀ s (j : Fin N), dist (p s j) (p (s + 1) j) ≤ ε s)
    {t₀ t : ℕ} (ht : t₀ ≤ t) (j : Fin N) :
    dist (p t₀ j) (p t j) ≤ cumClock ε t - cumClock ε t₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, cumClock_succ]
    have htri := dist_triangle (p t₀ j) (p (t₀ + k) j) (p (t₀ + k + 1) j)
    have hlast := hstep (t₀ + k) j
    have hih := ih (Nat.le_add_right t₀ k)
    linarith

/-- **Cumulative expiry invariant (`main.tex:477-480`)**: a certificate computed at clock value
`S_{t₀}` remains valid while `S_t < S_{t₀} + c_i / 4`, i.e., before its expiry key
`S_{t₀} + cert.validityRadius` reaches `S_t`. -/
theorem cumulative_clock_safety {N : ℕ} {p : ℕ → Fin N → X} {ε : ℕ → ℝ}
    (hstep : ∀ s (j : Fin N), dist (p s j) (p (s + 1) j) ≤ ε s)
    {t₀ t : ℕ} (ht : t₀ ≤ t) {i : Fin N} {cert : NNCertificate N}
    (hcert : IsValidNNCertificate (p t₀) i cert)
    (hunexpired : cumClock ε t < cumClock ε t₀ + cert.validityRadius)
    {j : Fin N} (hj : IsNearestNeighbor (p t) i j) :
    j = cert.nn := by
  have hsafe : 4 * (cumClock ε t - cumClock ε t₀) < cert.clearance := by
    have h4 := cert.four_mul_validityRadius
    linarith
  exact lemma_safe hcert (dist_le_cumClock_sub hstep ht) hsafe hj

/-- Every certificate that fails between step `t₀` and step `t ≥ t₀` has an expired key
`S_{t₀} + c_i / 4 ≤ S_t` (`main.tex:479-480`). -/
theorem repairFrontier_subset_expired {N : ℕ} (hN : 3 ≤ N) {p : ℕ → Fin N → X} {ε : ℕ → ℝ}
    (hstep : ∀ s (j : Fin N), dist (p s j) (p (s + 1) j) ≤ ε s)
    {t₀ t : ℕ} (ht : t₀ ≤ t) :
    repairFrontier (p t₀) (p t) hN ⊆
      (by classical exact Finset.univ.filter (fun i ↦
        cumClock ε t₀ + (canonicalNNCert (p t₀) i hN).validityRadius ≤ cumClock ε t)) := by
  classical
  intro i hi
  rw [mem_repairFrontier_iff] at hi
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ i, ?_⟩
  by_contra hnot
  push Not at hnot
  exact hi (cumulative_clock_safety hstep ht (canonicalNNCert_valid (p t₀) i hN) hnot
    (canonicalNNCert_valid (p t) i hN).isNearestNeighbor)

end CumulativeClock

/-! ### 3. Word-RAM binary heap cost, bounded cell occupancy, and Theorem 2 (`thm:cost`) -/

/-- Bounded cell occupancy implies the radius-`r` grid block contains at most `(2r + 1)^d * M`
points (`main.tex:484, 490`). -/
theorem card_gridBlockPoints_le_mul {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (κ : Fin d → ℤ) (r M : ℕ)
    (hocc : ∀ κ' : Fin d → ℤ,
      (by classical exact (Finset.univ.filter (fun j ↦ gridCell h (p j) = κ')).card) ≤ M) :
    (gridBlockPoints p h κ r).card ≤ (2 * r + 1) ^ d * M := by
  classical
  have hsub : gridBlockPoints p h κ r ⊆
      (cellBlock κ r).biUnion (fun κ' ↦ Finset.univ.filter (fun j ↦ gridCell h (p j) = κ')) := by
    intro j hj
    rw [mem_gridBlockPoints_iff] at hj
    exact Finset.mem_biUnion.mpr
      ⟨gridCell h (p j), hj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  calc (gridBlockPoints p h κ r).card
      ≤ ((cellBlock κ r).biUnion
          (fun κ' ↦ Finset.univ.filter (fun j ↦ gridCell h (p j) = κ'))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ κ' ∈ cellBlock κ r, (Finset.univ.filter (fun j ↦ gridCell h (p j) = κ')).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _κ' ∈ cellBlock κ r, M := Finset.sum_le_sum fun κ' _ ↦ hocc κ'
    _ = (cellBlock κ r).card * M := by simp
    _ = (2 * r + 1) ^ d * M := by rw [card_cellBlock]

/-- Unit-$3^d$ block specialization of `card_gridBlockPoints_le_mul` (`main.tex:189, 490`). -/
theorem card_gridBlockPoints_one_le_mul {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (κ : Fin d → ℤ) (M : ℕ)
    (hocc : ∀ κ' : Fin d → ℤ,
      (by classical exact (Finset.univ.filter (fun j ↦ gridCell h (p j) = κ')).card) ≤ M) :
    (gridBlockPoints p h κ 1).card ≤ 3 ^ d * M := by
  simpa using card_gridBlockPoints_le_mul p h κ 1 M hocc

/-- Admissibility of a sequential batch of `IndexedMinPQ` operations starting from state `s`. -/
def ValidOpBatch {N : ℕ} (K : ℕ) :
    IndexedMinPQ.State N → List (IndexedMinPQ.Op N) → Prop
  | _, [] => True
  | s, o :: os =>
      IndexedMinPQ.valid K s o ∧ ValidOpBatch K (IndexedMinPQ.step s o).1 os

/-- An empty operation batch is always valid. -/
theorem validOpBatch_nil {N : ℕ} (K : ℕ) (s : IndexedMinPQ.State N) :
    ValidOpBatch K s [] := trivial

/-- Constructor lemma for `ValidOpBatch` on a non-empty operation list. -/
theorem validOpBatch_cons {N : ℕ} {K : ℕ} {s : IndexedMinPQ.State N}
    {o : IndexedMinPQ.Op N} {os : List (IndexedMinPQ.Op N)}
    (ho : IndexedMinPQ.valid K s o)
    (hos : ValidOpBatch K (IndexedMinPQ.step s o).1 os) :
    ValidOpBatch K s (o :: os) := ⟨ho, hos⟩

/-- Sequential Word-RAM execution of a valid batch of binary-heap operations (`extractMin`,
`insert`, etc.) on `Cslib.DataStructure.PriorityQueue.BinaryHeap.Memory`: preserves `Inv L` and
incurs total memory cost at most `ops.length * BinaryHeap.Memory.opCost N`
(`≤ ops.length * (14 * (Nat.log 2 N + 1))`). -/
theorem binaryHeap_batch_cost {w N K : ℕ} {L : BinaryHeap.Memory.Layout N}
    (hL : L.Valid w K) (ops : List (IndexedMinPQ.Op N)) :
    ∀ {s : Cslib.DataStructure.Memory.State},
      BinaryHeap.Memory.Inv L s →
      ValidOpBatch K (BinaryHeap.Memory.abs L s) ops →
      ∃ (s' : Cslib.DataStructure.Memory.State) (cost : ℕ),
        BinaryHeap.Memory.Inv L s' ∧
        cost ≤ ops.length * BinaryHeap.Memory.opCost N ∧
        cost ≤ ops.length * (14 * (Nat.log 2 N + 1)) := by
  induction ops with
  | nil =>
    intro s hs _
    exact ⟨s, 0, hs, Nat.zero_le _, Nat.zero_le _⟩
  | cons o os ih =>
    intro s hs ⟨hv, hrest⟩
    obtain ⟨_, hstepCost, hpost⟩ := BinaryHeap.Memory.methods_run hL hs o hv
    set s₁ := (Cslib.DataStructure.Memory.spec w).clientState s (BinaryHeap.Memory.ops L o)
    set c₁ := (Cslib.DataStructure.Memory.spec w).totalCost Cslib.DataStructure.Memory.charge s
      ((Cslib.DataStructure.Memory.spec w).clientHistory s (BinaryHeap.Memory.ops L o))
    have hinv₁ : BinaryHeap.Memory.Inv L s₁ := hpost.2.1
    have habs₁ :
        BinaryHeap.Memory.abs L s₁ = (IndexedMinPQ.step (BinaryHeap.Memory.abs L s) o).1 :=
      (congrArg Prod.fst hpost.1).symm
    obtain ⟨s', cRest, hinv', hcRest, _⟩ := ih hinv₁ (habs₁ ▸ hrest)
    have htot : c₁ + cRest ≤ (o :: os).length * BinaryHeap.Memory.opCost N := by
      simp only [List.length_cons, Nat.add_mul, one_mul]
      omega
    have htot_log : c₁ + cRest ≤ (o :: os).length * (14 * (Nat.log 2 N + 1)) :=
      htot.trans (Nat.mul_le_mul_left _ (BinaryHeap.Memory.opCost_le N))
    exact ⟨s', c₁ + cRest, hinv', htot, htot_log⟩

/-- Per-step operational work bound for expiry-heap maintenance (`thm:cost`, `main.tex:489-491`):
`f` pops + `f` reinsertions on the Word-RAM binary heap plus `f` bounded-occupancy $3^d$-block
scans of at most `3 ^ d * M` neighbours each. -/
def expiryMaintenanceStepCost (N d M f : ℕ) : ℕ :=
  2 * f * BinaryHeap.Memory.opCost N + f * (3 ^ d * M)

/-- Explicit upper bound on `expiryMaintenanceStepCost` in terms of `Nat.log 2 N`. -/
theorem expiryMaintenanceStepCost_le (N d M f : ℕ) :
    expiryMaintenanceStepCost N d M f ≤ f * (28 * (Nat.log 2 N + 1) + 3 ^ d * M) := by
  have hop := BinaryHeap.Memory.opCost_le N
  unfold expiryMaintenanceStepCost
  have h1 : 2 * f * BinaryHeap.Memory.opCost N ≤ f * (28 * (Nat.log 2 N + 1)) := by
    calc 2 * f * BinaryHeap.Memory.opCost N
        ≤ 2 * f * (14 * (Nat.log 2 N + 1)) := Nat.mul_le_mul_left _ hop
      _ = f * (28 * (Nat.log 2 N + 1)) := by ring
  calc 2 * f * BinaryHeap.Memory.opCost N + f * (3 ^ d * M)
      ≤ f * (28 * (Nat.log 2 N + 1)) + f * (3 ^ d * M) := Nat.add_le_add_right h1 _
    _ = f * (28 * (Nat.log 2 N + 1) + 3 ^ d * M) := by ring

private theorem nat_log_two_le_log_div (N : ℕ) (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
  have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N := by positivity
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hpos hpowR
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

/-- **Theorem 2, part 1 (`thm:cost`, `main.tex:484-485`)**: with fixed dimension `d` and bounded
cell occupancy `M`, one expiry-heap maintenance step on `f N` expired points costs
`O(f N * log N)`. -/
theorem theorem_cost_step_isBigO (d M : ℕ) (f : ℕ → ℕ) :
    (fun N : ℕ ↦ (expiryMaintenanceStepCost N d M (f N) : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (f N : ℝ) * Real.log N) := by
  let C : ℝ := (56 + (3 ^ d * M : ℝ)) / Real.log 2
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound C (eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
  have hlogNge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogNpos : 0 < Real.log (N : ℝ) := hlog2pos.trans_le hlogNge
  have hcost_nonneg : (0 : ℝ) ≤ expiryMaintenanceStepCost N d M (f N) := Nat.cast_nonneg _
  have hfn_nonneg : (0 : ℝ) ≤ (f N : ℝ) * Real.log N :=
    mul_nonneg (Nat.cast_nonneg _) hlogNpos.le
  rw [Real.norm_of_nonneg hcost_nonneg, Real.norm_of_nonneg hfn_nonneg]
  have hstep : (expiryMaintenanceStepCost N d M (f N) : ℝ) ≤
      (f N : ℝ) * (28 * ((Nat.log 2 N : ℝ) + 1) + (3 ^ d * M : ℝ)) := by
    exact_mod_cast expiryMaintenanceStepCost_le N d M (f N)
  have hnatlog : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 :=
    nat_log_two_le_log_div N (by omega)
  have hone : (1 : ℝ) ≤ Real.log N / Real.log 2 := (one_le_div hlog2pos).mpr hlogNge
  have hbracket :
      28 * ((Nat.log 2 N : ℝ) + 1) + (3 ^ d * M : ℝ) ≤ C * Real.log N := by
    have h3 : (3 ^ d * M : ℝ) ≤ (3 ^ d * M : ℝ) * (Real.log N / Real.log 2) := by
      have hnonneg : (0 : ℝ) ≤ (3 ^ d * M : ℝ) := by positivity
      calc (3 ^ d * M : ℝ) = (3 ^ d * M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (3 ^ d * M : ℝ) * (Real.log N / Real.log 2) := mul_le_mul_of_nonneg_left hone hnonneg
    have hCeq : C * Real.log N =
        56 * (Real.log N / Real.log 2) + (3 ^ d * M : ℝ) * (Real.log N / Real.log 2) := by
      dsimp only [C]
      ring
    linarith
  calc (expiryMaintenanceStepCost N d M (f N) : ℝ)
      ≤ (f N : ℝ) * (28 * ((Nat.log 2 N : ℝ) + 1) + (3 ^ d * M : ℝ)) := hstep
    _ ≤ (f N : ℝ) * (C * Real.log N) := mul_le_mul_of_nonneg_left hbracket (Nat.cast_nonneg _)
    _ = C * ((f N : ℝ) * Real.log N) := by ring

/-- Algebraic equivalence of the asymptotic threshold (`thm:cost`, `main.tex:486, 492`):
`f N * log N = o(N) ↔ f N = o(N / log N)`. -/
theorem isLittleO_mul_log_iff_isLittleO_div_log (f : ℕ → ℝ) :
    (fun N : ℕ ↦ f N * Real.log N) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) ↔
      f =o[atTop] (fun N : ℕ ↦ (N : ℝ) / Real.log N) := by
  rw [isLittleO_iff, isLittleO_iff]
  constructor
  · intro h c hc
    filter_upwards [h hc, eventually_ge_atTop 2] with N hN hN2
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    rw [norm_mul, Real.norm_of_nonneg hlogpos.le] at hN
    rw [norm_div, Real.norm_of_nonneg hlogpos.le]
    have hdiv := (le_div_iff₀ hlogpos).mpr hN
    simpa [mul_div_assoc] using hdiv
  · intro h c hc
    filter_upwards [h hc, eventually_ge_atTop 2] with N hN hN2
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    rw [norm_div, Real.norm_of_nonneg hlogpos.le] at hN
    rw [norm_mul, Real.norm_of_nonneg hlogpos.le]
    have hN' : ‖f N‖ ≤ (c * ‖(N : ℝ)‖) / Real.log (N : ℝ) := by
      simpa [mul_div_assoc] using hN
    exact (le_div_iff₀ hlogpos).mp hN'

/-- **Theorem 2, part 2 (`thm:cost`, `main.tex:485-486`)**: any incremental repair with cost
`O(|F_t| log N)` is asymptotically strictly cheaper (`o`) than a `Θ(N)` full rebuild whenever
`|F_t| = o(N / log N)`. -/
theorem theorem_cost_cheaper_of_isLittleO {f : ℕ → ℕ} {incrCost rebuildCost : ℕ → ℝ}
    (hincr : incrCost =O[atTop] fun N ↦ (f N : ℝ) * Real.log N)
    (hrebuild : rebuildCost =Θ[atTop] fun N ↦ (N : ℝ))
    (hsmall : (fun N : ℕ ↦ (f N : ℝ)) =o[atTop] fun N ↦ (N : ℝ) / Real.log N) :
    incrCost =o[atTop] rebuildCost :=
  hincr.trans_isLittleO (((isLittleO_mul_log_iff_isLittleO_div_log
    (fun N ↦ (f N : ℝ))).mpr hsmall).trans_isBigO hrebuild.2)

/-- **Theorem 2, exact threshold (`thm:cost`, `main.tex:485-486`)**: when incremental repair costs
`Θ(|F_t| log N)` and full rebuild costs `Θ(N)`, incremental repair is asymptotically strictly
cheaper if and only if `|F_t| = o(N / log N)`. -/
theorem theorem_cost_cheaper_iff {f : ℕ → ℕ} {incrCost rebuildCost : ℕ → ℝ}
    (hincr : incrCost =Θ[atTop] fun N ↦ (f N : ℝ) * Real.log N)
    (hrebuild : rebuildCost =Θ[atTop] fun N ↦ (N : ℝ)) :
    incrCost =o[atTop] rebuildCost ↔
      (fun N : ℕ ↦ (f N : ℝ)) =o[atTop] fun N ↦ (N : ℝ) / Real.log N := by
  constructor
  · intro ho
    have hmul : (fun N : ℕ ↦ (f N : ℝ) * Real.log N) =o[atTop] fun N ↦ (N : ℝ) :=
      hincr.2.trans_isLittleO (ho.trans_isBigO hrebuild.1)
    exact (isLittleO_mul_log_iff_isLittleO_div_log (fun N ↦ (f N : ℝ))).mp hmul
  · exact theorem_cost_cheaper_of_isLittleO hincr.1 hrebuild

end Papers.arxiv_2606_18314
