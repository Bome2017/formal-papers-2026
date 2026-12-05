module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wan Fokkink, Georgios Karlos, Andy S.
   Tatman, "A Fault-Tolerant Version of Safra's Termination Detection Algorithm",
   arXiv:2602.00272, https://arxiv.org/abs/2602.00272. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-!
# Cyclic Ring Order, `furthest`, and Alive-Successor Traversal

This module provides the cyclic ring primitives on `Fin N` used by both the improved
failure-sensitive Safra termination detection algorithm (Section 4) and its fault-tolerant variant
(Section 5) in Wan Fokkink, Georgios Karlos, and Andy S. Tatman, *A Fault-Tolerant Version of
Safra's Termination Detection Algorithm* (`arXiv:2602.00272`).

## Main definitions

* `Papers.arxiv_2602_00272.ringNext`: clockwise ring successor `(i + 1) mod N`.
* `Papers.arxiv_2602_00272.lastNode`: highest-ID node `N - 1 : Fin N`.
* `Papers.arxiv_2602_00272.ringDist`: clockwise distance from `i` to `j` in `0, …, N - 1`.
* `Papers.arxiv_2602_00272.furthest`: the paper's `furthest_i(j, k)` operator (`main.tex:164`).
* `Papers.arxiv_2602_00272.RingBetween`: strict clockwise betweenness in the ring.
* `Papers.arxiv_2602_00272.nextAliveFrom`: successor traversal of `NewSuccessor_i`
  (`main.tex:448-450`) skipping all nodes in `skip : Finset (Fin N)`.

## Main results

* `Papers.arxiv_2602_00272.ringDist_le_iff`: `ringDist i j ≤ ringDist i k` matches the
  three-clause disjunction defining `furthest_i(j, k)` (`main.tex:164`).
* `Papers.arxiv_2602_00272.ringDist_furthest`: `ringDist i (furthest i j k)` equals
  `max (ringDist i j) (ringDist i k)`.
* `Papers.arxiv_2602_00272.nextAliveFrom_spec`,
  `Papers.arxiv_2602_00272.ringDist_nextAliveFrom_le`: soundness and minimality of
  `NewSuccessor_i`'s ring traversal.
-/

public section

namespace Papers.arxiv_2602_00272

section RingArithmetic

variable {N : ℕ}

/-- Clockwise ring successor `(i + 1) mod N` on `Fin N`. -/
@[expose]
def ringNext [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩

/-- Highest-ID node `N - 1` in a ring of `N` nodes. -/
@[expose]
def lastNode [NeZero N] : Fin N :=
  ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) Nat.one_pos⟩

/-- Clockwise distance from `i` to `j` on the ring `Fin N`, taking values in `0, …, N - 1`. -/
@[expose]
def ringDist (i j : Fin N) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else j.val + N - i.val

/-- The operator `furthest_i(j, k)` from `main.tex:164`: returns `k` if
`i ≤ j ≤ k ∨ k < i ≤ j ∨ j ≤ k < i`, and `j` otherwise. -/
@[expose]
def furthest (i j k : Fin N) : Fin N :=
  if (i ≤ j ∧ j ≤ k) ∨ (k < i ∧ i ≤ j) ∨ (j ≤ k ∧ k < i) then k else j

/-- Node `x` lies strictly clockwise between `i` and `j` in the ring `Fin N`. -/
@[expose]
def RingBetween (i j x : Fin N) : Prop :=
  0 < ringDist i x ∧ ringDist i x < ringDist i j

instance instDecidableRingBetween (i j x : Fin N) : Decidable (RingBetween i j x) :=
  inferInstanceAs (Decidable (0 < ringDist i x ∧ ringDist i x < ringDist i j))

@[simp]
theorem ringNext_val [NeZero N] (i : Fin N) : (ringNext i).val = (i.val + 1) % N := rfl

@[simp]
theorem lastNode_val [NeZero N] : (lastNode (N := N)).val = N - 1 := rfl

theorem ringDist_of_le {i j : Fin N} (h : i.val ≤ j.val) : ringDist i j = j.val - i.val := by
  simp [ringDist, h]

theorem ringDist_of_gt {i j : Fin N} (h : j.val < i.val) : ringDist i j = j.val + N - i.val := by
  simp [ringDist, Nat.not_le.mpr h]

theorem ringDist_cases (i j : Fin N) :
    (i.val ≤ j.val ∧ ringDist i j = j.val - i.val) ∨
      (j.val < i.val ∧ ringDist i j = j.val + N - i.val) := by
  by_cases h : i.val ≤ j.val
  · exact Or.inl ⟨h, ringDist_of_le h⟩
  · exact Or.inr ⟨Nat.lt_of_not_le h, ringDist_of_gt (Nat.lt_of_not_le h)⟩

theorem ringBetween_iff (i j x : Fin N) :
    RingBetween i j x ↔ 0 < ringDist i x ∧ ringDist i x < ringDist i j := Iff.rfl

@[simp]
theorem ringDist_self (i : Fin N) : ringDist i i = 0 := by
  simp [ringDist]

theorem ringDist_lt (i j : Fin N) : ringDist i j < N := by
  unfold ringDist
  split_ifs <;> omega

theorem ringDist_eq_zero_iff (i j : Fin N) : ringDist i j = 0 ↔ j = i := by
  constructor
  · intro h
    unfold ringDist at h
    ext
    split_ifs at h <;> omega
  · rintro rfl
    exact ringDist_self _

theorem ringDist_pos_iff (i j : Fin N) : 0 < ringDist i j ↔ j ≠ i := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ringDist_eq_zero_iff]

theorem ringDist_injective (i : Fin N) : Function.Injective (ringDist i) := by
  intro j k h
  unfold ringDist at h
  ext
  split_ifs at h <;> omega

theorem ringDist_add_symm {i j : Fin N} (h : i ≠ j) :
    ringDist i j + ringDist j i = N := by
  unfold ringDist
  have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
  split_ifs <;> omega

theorem ringDist_le_iff (i j k : Fin N) :
    ringDist i j ≤ ringDist i k ↔
      (i ≤ j ∧ j ≤ k) ∨ (k < i ∧ i ≤ j) ∨ (j ≤ k ∧ k < i) := by
  unfold ringDist
  simp only [Fin.le_def, Fin.lt_def]
  split_ifs <;> omega

theorem ringDist_furthest (i j k : Fin N) :
    ringDist i (furthest i j k) = max (ringDist i j) (ringDist i k) := by
  unfold furthest
  split_ifs with h
  · exact (max_eq_right ((ringDist_le_iff i j k).mpr h)).symm
  · exact (max_eq_left (Nat.le_of_not_le (mt (ringDist_le_iff i j k).mp h))).symm

theorem furthest_eq_right_of_ringDist_le {i j k : Fin N} (h : ringDist i j ≤ ringDist i k) :
    furthest i j k = k := by
  unfold furthest
  split_ifs with hc
  · rfl
  · exact absurd ((ringDist_le_iff i j k).mp h) hc

theorem furthest_eq_left_of_ringDist_gt {i j k : Fin N} (h : ringDist i k < ringDist i j) :
    furthest i j k = j := by
  unfold furthest
  split_ifs with hc
  · exact absurd ((ringDist_le_iff i j k).mpr hc) (Nat.not_le.mpr h)
  · rfl

@[simp]
theorem furthest_self_left (i k : Fin N) : furthest i i k = k := by
  apply ringDist_injective i
  simp [ringDist_furthest]

@[simp]
theorem furthest_self_right (i j : Fin N) : furthest i j i = j := by
  apply ringDist_injective i
  simp [ringDist_furthest]

theorem furthest_comm (i j k : Fin N) : furthest i j k = furthest i k j := by
  apply ringDist_injective i
  simp [ringDist_furthest, max_comm]

theorem furthest_assoc (i j k l : Fin N) :
    furthest i (furthest i j k) l = furthest i j (furthest i k l) := by
  apply ringDist_injective i
  simp [ringDist_furthest, max_assoc]

@[simp]
theorem furthest_idem (i j : Fin N) : furthest i j j = j := by
  apply ringDist_injective i
  simp [ringDist_furthest]

theorem furthest_eq_self_iff (i j k : Fin N) :
    furthest i j k = i ↔ j = i ∧ k = i := by
  rw [← ringDist_eq_zero_iff i (furthest i j k), ringDist_furthest,
    Nat.max_eq_zero_iff, ringDist_eq_zero_iff, ringDist_eq_zero_iff]

theorem ringDist_ringNext [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    ringDist i (ringNext i) = 1 := by
  simp only [ringDist, ringNext]
  by_cases hlast : i.val + 1 = N
  · simp only [hlast, Nat.mod_self]
    split_ifs <;> omega
  · have hlt : i.val + 1 < N := by omega
    simp only [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega

theorem ringNext_ne_self [NeZero N] (hN : 2 ≤ N) (i : Fin N) : ringNext i ≠ i := by
  intro h
  have hd := ringDist_ringNext hN i
  rw [h, ringDist_self] at hd
  omega

theorem ringNext_val_lt_iff [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    ringNext i < i ↔ i.val + 1 = N := by
  unfold ringNext
  rw [Fin.lt_def]
  dsimp only
  by_cases hlast : i.val + 1 = N
  · rw [hlast, Nat.mod_self]
    constructor <;> intro <;> omega
  · have hlt : i.val + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    constructor <;> intro <;> omega

/-- When `j` is clockwise at or before `k` starting from `i`, clockwise distances add without
wrap-around. -/
theorem ringDist_add_of_le {i j k : Fin N} (h : ringDist i j ≤ ringDist i k) :
    ringDist i j + ringDist j k = ringDist i k := by
  unfold ringDist at h ⊢
  split_ifs at h ⊢ <;> omega

/-- When `j` is strictly clockwise after `k` starting from `i`, clockwise distances wrap by `N`. -/
theorem ringDist_add_of_gt {i j k : Fin N} (h : ringDist i k < ringDist i j) :
    ringDist i j + ringDist j k = ringDist i k + N := by
  unfold ringDist at h ⊢
  split_ifs at h ⊢ <;> omega

/-- Clockwise distance from `ringNext i` to `k` when `k ≠ i`. -/
theorem ringDist_ringNext_left [NeZero N] {i k : Fin N} (hki : k ≠ i) :
    ringDist (ringNext i) k + 1 = ringDist i k := by
  have hN : 2 ≤ N := by
    by_contra hlt
    have hi := i.isLt
    have hk := k.isLt
    exact hki (Fin.ext (by omega))
  have hpos : 1 ≤ ringDist i k := (ringDist_pos_iff i k).mpr hki
  have hle : ringDist i (ringNext i) ≤ ringDist i k := by
    rw [ringDist_ringNext hN i]; exact hpos
  have hadd := ringDist_add_of_le hle
  rw [ringDist_ringNext hN i] at hadd
  omega

/-- Adding `ringDist i j` to `seq * N + i` yields the next progress coordinate at `j`. -/
theorem progress_add_ringDist (i j : Fin N) (r : ℕ) :
    r * N + i.val + ringDist i j =
      (if j < i then r + 1 else r) * N + j.val := by
  unfold ringDist
  by_cases hij : i.val ≤ j.val
  · have hnot : ¬ j < i := by rw [Fin.lt_def]; omega
    simp only [hij, hnot, ↓reduceIte]
    omega
  · have hlt : j < i := by rw [Fin.lt_def]; omega
    simp only [hij, hlt, ↓reduceIte, Nat.add_mul, Nat.one_mul]
    omega

/-- Clockwise distance from `0` to `j` is simply `j.val`. -/
@[simp]
theorem ringDist_zero [NeZero N] (j : Fin N) : ringDist (0 : Fin N) j = j.val := by
  simp [ringDist]

/-- Clockwise distance from `0` to `lastNode` is `N - 1`. -/
theorem ringDist_zero_lastNode [NeZero N] : ringDist (0 : Fin N) (lastNode (N := N)) = N - 1 := by
  simp [lastNode]

/-- `ringNext` shifts cyclic distance by `+1` modulo `N`. -/
theorem ringDist_ringNext_right [NeZero N] (i j : Fin N) :
    ringDist i (ringNext j) = (ringDist i j + 1) % N := by
  simp only [ringDist, ringNext]
  by_cases hj : j.val + 1 = N
  · simp only [hj, Nat.mod_self]
    by_cases hi : i.val = 0
    · simp only [hi, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      rw [show j.val + 1 = N by omega, Nat.mod_self]
    · have hle1 : ¬ i.val ≤ 0 := by omega
      have hle2 : i.val ≤ j.val := by omega
      simp only [hle1, hle2, ↓reduceIte, Nat.zero_add]
      rw [show j.val - i.val + 1 = N - i.val by omega, Nat.mod_eq_of_lt (by omega)]
  · have hjlt : j.val + 1 < N := by omega
    simp only [Nat.mod_eq_of_lt hjlt]
    by_cases hij : i.val ≤ j.val
    · have hij' : i.val ≤ j.val + 1 := by omega
      simp only [hij, hij', ↓reduceIte]
      rw [show j.val + 1 - i.val = j.val - i.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · by_cases hij' : i.val ≤ j.val + 1
      · have heq : j.val + 1 = i.val := by omega
        simp only [hij, hij', ↓reduceIte]
        rw [show j.val + N - i.val + 1 = N by omega, Nat.mod_self]
        omega
      · simp only [hij, hij', ↓reduceIte]
        rw [show j.val + 1 + N - i.val = j.val + N - i.val + 1 by omega,
          Nat.mod_eq_of_lt (by omega)]

/-- Iterating `ringNext` `k` steps from `i` moves to clockwise distance `k` (for `k < N`). -/
@[expose]
def ringAdvance [NeZero N] (i : Fin N) (k : ℕ) : Fin N :=
  ⟨(i.val + k) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩

@[simp]
theorem ringAdvance_zero [NeZero N] (i : Fin N) : ringAdvance i 0 = i := by
  ext
  simp [ringAdvance, Nat.mod_eq_of_lt i.isLt]

theorem ringAdvance_one [NeZero N] (i : Fin N) : ringAdvance i 1 = ringNext i := rfl

theorem ringAdvance_succ [NeZero N] (i : Fin N) (k : ℕ) :
    ringAdvance i (k + 1) = ringNext (ringAdvance i k) := by
  ext
  simp only [ringAdvance, ringNext, Nat.mod_add_mod, add_assoc]

theorem ringDist_ringAdvance [NeZero N] (i : Fin N) {k : ℕ} (hk : k < N) :
    ringDist i (ringAdvance i k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ringAdvance_succ, ringDist_ringNext_right, ih (by omega), Nat.mod_eq_of_lt hk]

theorem ringAdvance_ringDist [NeZero N] (i j : Fin N) :
    ringAdvance i (ringDist i j) = j := by
  apply ringDist_injective i
  exact ringDist_ringAdvance i (ringDist_lt i j)

theorem ringAdvance_self [NeZero N] (i : Fin N) : ringAdvance i N = i := by
  ext
  simp [ringAdvance, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

end RingArithmetic

section NextAlive

variable {N : ℕ}

/-- Bounded helper implementing the `while next_i ∈ skip do next_i ← (next_i + 1) mod N` loop of
`NewSuccessor_i` (`main.tex:448-450`), starting from `cur` with fuel `fuel`. -/
@[expose]
def nextAliveLoop [NeZero N] (skip : Finset (Fin N)) : ℕ → Fin N → Fin N
  | 0, cur => cur
  | fuel + 1, cur =>
    if cur ∈ skip then nextAliveLoop skip fuel (ringNext cur) else cur

/-- Compute the new ring successor of `i` starting from `start` by stepping once (`ringNext start`)
and then skipping every node in `skip` (`NewSuccessor_i`, Algorithm 10, `main.tex:448-450`). -/
@[expose]
def nextAliveFrom [NeZero N] (start : Fin N) (skip : Finset (Fin N)) : Fin N :=
  nextAliveLoop skip N (ringNext start)

private theorem nextAliveLoop_eq_advance [NeZero N] (skip : Finset (Fin N))
    (fuel : ℕ) (cur : Fin N) :
    ∃ m ≤ fuel,
      nextAliveLoop skip fuel cur = ringAdvance cur m ∧
      (∀ t < m, ringAdvance cur t ∈ skip) ∧
      (m < fuel → ringAdvance cur m ∉ skip) := by
  induction fuel generalizing cur with
  | zero =>
    exact ⟨0, le_rfl, by simp [nextAliveLoop], fun _ h => absurd h (Nat.not_lt_zero _),
      fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ fuel ih =>
    unfold nextAliveLoop
    split_ifs with hmem
    · obtain ⟨m, hmle, heq, hall, hstop⟩ := ih (ringNext cur)
      have hstep : ∀ k, ringAdvance cur (k + 1) = ringAdvance (ringNext cur) k := fun k => by
        ext
        simp only [ringAdvance, ringNext, Nat.mod_add_mod, add_assoc, Nat.add_comm 1 k]
      refine ⟨m + 1, Nat.succ_le_succ hmle, ?_, ?_, ?_⟩
      · rw [heq, ← hstep m]
      · intro t ht
        rcases t with _ | t
        · simpa using hmem
        · rw [hstep t]
          exact hall t (Nat.succ_lt_succ_iff.mp ht)
      · intro hlt
        rw [hstep m]
        exact hstop (Nat.succ_lt_succ_iff.mp hlt)
    · refine ⟨0, Nat.zero_le _, by simp, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ => by simpa using hmem⟩

private theorem ringAdvance_ringAdvance [NeZero N] (i : Fin N) (a b : ℕ) :
    ringAdvance (ringAdvance i a) b = ringAdvance i (a + b) := by
  ext
  simp only [ringAdvance, Nat.mod_add_mod, add_assoc]

/-- Characterization of `nextAliveFrom` when starting from a node `start` whose strictly between
interval from `i` is already contained in `skip` and `start ∈ skip` (or `start = i`): the returned
node `nxt := nextAliveFrom start skip` satisfies `nxt ∉ skip`, every node strictly clockwise between
`i` and `nxt` lies in `skip`, and if `nxt = i` then every node other than `i` lies in `skip`. -/
theorem nextAliveFrom_spec [NeZero N] {i start : Fin N} {skip : Finset (Fin N)}
    (hi : i ∉ skip)
    (hbet : ∀ x : Fin N, RingBetween i start x → x ∈ skip)
    (hstart : start = i ∨ start ∈ skip) :
    let nxt := nextAliveFrom start skip
    nxt ∉ skip ∧
      (∀ x : Fin N, RingBetween i nxt x → x ∈ skip) ∧
      (nxt = i → ∀ x : Fin N, x ≠ i → x ∈ skip) ∧
      (nxt ≠ i → ringDist i start < ringDist i nxt) := by
  dsimp only [nextAliveFrom]
  obtain ⟨m, hmle, heq, hall, hstop⟩ := nextAliveLoop_eq_advance skip N (ringNext start)
  let d₀ := ringDist i start
  have hd₀_lt : d₀ < N := ringDist_lt i start
  have hcur : ringNext start = ringAdvance i (d₀ + 1) := by
    rw [ringAdvance_succ, ringAdvance_ringDist]
  have hadv : ∀ t, ringAdvance (ringNext start) t = ringAdvance i (d₀ + 1 + t) := fun t => by
    rw [hcur, ringAdvance_ringAdvance]
  have hnot_all : d₀ + 1 + m ≤ N := by
    by_contra hgt
    have ht_lt : N - (d₀ + 1) < m := by omega
    have hmem := hall (N - (d₀ + 1)) ht_lt
    rw [hadv, show d₀ + 1 + (N - (d₀ + 1)) = N by omega, ringAdvance_self] at hmem
    exact hi hmem
  have hm_lt : m < N := by omega
  have hnxt_notMem : nextAliveLoop skip N (ringNext start) ∉ skip := by
    rw [heq]; exact hstop hm_lt
  refine ⟨hnxt_notMem, ?_, ?_, ?_⟩
  · intro x hx
    unfold RingBetween at hx
    rw [heq, hadv] at hx
    rcases Nat.lt_or_eq_of_le hnot_all with hlt | heqN
    · rw [ringDist_ringAdvance i hlt] at hx
      let dx := ringDist i x
      rcases Nat.lt_or_ge dx d₀ with hxd | hxd
      · exact hbet x ⟨hx.1, hxd⟩
      · rcases Nat.eq_or_lt_of_le hxd with hxeq | hxgt
        · have hxstart : x = start := ringDist_injective i hxeq.symm
          subst hxstart
          rcases hstart with rfl | hsm
          · exact absurd hx.1 (by simp)
          · exact hsm
        · have ht : dx - (d₀ + 1) < m := by omega
          have hmem := hall (dx - (d₀ + 1)) ht
          rw [hadv, show d₀ + 1 + (dx - (d₀ + 1)) = dx by omega, ringAdvance_ringDist] at hmem
          exact hmem
    · rw [heqN, ringAdvance_self, ringDist_self] at hx
      omega
  · intro hself x hxne
    rw [heq, hadv] at hself
    have heqN : d₀ + 1 + m = N := by
      rcases Nat.lt_or_eq_of_le hnot_all with hlt | heqN
      · exfalso
        have hd := ringDist_ringAdvance i hlt
        rw [hself, ringDist_self] at hd
        omega
      · exact heqN
    let dx := ringDist i x
    have hdx_pos : 0 < dx := (ringDist_pos_iff i x).mpr hxne
    have hdx_lt : dx < N := ringDist_lt i x
    rcases Nat.lt_or_ge dx d₀ with hxd | hxd
    · exact hbet x ⟨hdx_pos, hxd⟩
    · rcases Nat.eq_or_lt_of_le hxd with hxeq | hxgt
      · have hxstart : x = start := ringDist_injective i hxeq.symm
        subst hxstart
        rcases hstart with rfl | hsm
        · exact absurd rfl hxne
        · exact hsm
      · have ht : dx - (d₀ + 1) < m := by omega
        have hmem := hall (dx - (d₀ + 1)) ht
        rw [hadv, show d₀ + 1 + (dx - (d₀ + 1)) = dx by omega, ringAdvance_ringDist] at hmem
        exact hmem
  · intro hne
    rw [heq, hadv] at hne ⊢
    rcases Nat.lt_or_eq_of_le hnot_all with hlt | heqN
    · rw [ringDist_ringAdvance i hlt]
      omega
    · exfalso
      rw [heqN, ringAdvance_self] at hne
      exact hne rfl

/-- If `a ∉ skip` and `a ≠ i`, then `nextAliveFrom` does not jump past `a`. -/
theorem ringDist_nextAliveFrom_le [NeZero N] {i start a : Fin N} {skip : Finset (Fin N)}
    (hi : i ∉ skip)
    (hbet : ∀ x : Fin N, RingBetween i start x → x ∈ skip)
    (hstart : start = i ∨ start ∈ skip)
    (ha : a ∉ skip) (hai : a ≠ i) :
    let nxt := nextAliveFrom start skip
    nxt ≠ i ∧ ringDist i nxt ≤ ringDist i a := by
  obtain ⟨_, hbet', hself, _⟩ := nextAliveFrom_spec hi hbet hstart
  refine ⟨fun h => ha (hself h a hai), ?_⟩
  by_contra hgt
  exact ha (hbet' a ⟨(ringDist_pos_iff i a).mpr hai, Nat.lt_of_not_le hgt⟩)

/-- If `nxt` satisfies the clockwise-skip invariant and `nxt < i`, then every node strictly greater
than `i` and every node strictly less than `nxt` lies in `skip`. -/
theorem mem_of_lt_of_ringBetween {i nxt : Fin N} {skip : Finset (Fin N)}
    (hbet : ∀ x : Fin N, RingBetween i nxt x → x ∈ skip)
    (hlt : nxt < i) :
    (∀ x : Fin N, i < x → x ∈ skip) ∧ (∀ x : Fin N, x < nxt → x ∈ skip) := by
  rw [Fin.lt_def] at hlt
  constructor
  · intro x hx
    rw [Fin.lt_def] at hx
    apply hbet x
    unfold RingBetween ringDist
    split_ifs <;> omega
  · intro x hx
    rw [Fin.lt_def] at hx
    apply hbet x
    unfold RingBetween ringDist
    split_ifs <;> omega

/-- Conversely, if `i` is not equal to `nxt`, `nxt` is not in `skip`, and every node between `i`
and `nxt` is in `skip`, then `ringDist i j < ringDist i nxt` implies `j = i ∨ j ∈ skip`. -/
theorem eq_self_or_mem_of_ringDist_lt {i nxt j : Fin N} {skip : Finset (Fin N)}
    (hbet : ∀ x : Fin N, RingBetween i nxt x → x ∈ skip)
    (hj : ringDist i j < ringDist i nxt) :
    j = i ∨ j ∈ skip := by
  by_cases hji : j = i
  · exact Or.inl hji
  · exact Or.inr (hbet j ⟨(ringDist_pos_iff i j).mpr hji, hj⟩)

end NextAlive

end Papers.arxiv_2602_00272
