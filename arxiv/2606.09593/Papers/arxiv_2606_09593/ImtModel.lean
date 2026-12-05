module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian C. Moore, Fernando Paredes Garcia,
   "Parent-Hash DAG: A Cost Analysis of Constant-Time Append for On-Chain Registries",
   arXiv:2606.09593, https://arxiv.org/abs/2606.09593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incremental Merkle Tree (IMT) Frontier Model, Lemma 3, Corollary 1, and Proposition 1

This module formalizes Sections 2.3, 3.2, and 4.1 of Moore and Paredes Garcia
(`arXiv:2606.09593`, `main.tex`), establishing:

* Binary Hamming weight `popcount` and its equivalence with `Cslib.BitString.weight` under
  `Cslib.BitString.equivFin` (`popcount_mod_pow_eq_bitString_weight`,
  `popcount_mod_pow_eq_sum_bits`).
* The executable IMT frontier-update loop (`imtFrontierLoop`) maintaining the active node index
  $x_k$, frontier array $\mathbf{f} = [f_0, \dots, f_{d-1}]$, running hash, and level-type trace
  (`writeLevel` vs `readLevel`).
* Loop recurrence $x_k = \lfloor i / 2^k \rfloor$ (`imtActiveIndex_eq_div`) and mutation condition
  (`imtFrontierLoop_writes_iff`).
* **Lemma 3** (`lemma:writes`, `main.tex:843-903`): exact frontier write count
  $W(i, d) = d - \mathrm{pop}(i \bmod 2^d)$.
* **Corollary 1** (`cor:sstore`, `main.tex:905-914`): total warm-SSTORE count
  $S(i, d) = W(i, d) + 2 = d - \mathrm{pop}(i \bmod 2^d) + 2$.
* Exact level-type gas decomposition $g_{\mathrm{IMT}}(i, d) = c_0 + c_L W(i, d) + c_R(d - W(i, d))$
  and **Proposition 1** (`prop:imt`, `main.tex:724-732`): $g_{\mathrm{IMT}} = O(d)$ under both
  Mathlib's `Asymptotics.IsBigO` and `Cslib.CostIsBigO`.
* Extremal leaf-index identities ($i = 0$, $i = 2^k$, $i = 2^d - 1$) and exact sweep small-index
  means at $d = 5$ ($15/4 = 3.75$) and $d = 6$ ($23/5 = 4.6$) (`main.tex:1203-1206`).
-/

public section

open Filter

namespace Papers.arxiv_2606_09593

/-! ### Binary Hamming Weight (`popcount`) and `Cslib.BitString` Equivalence -/

/-- Binary Hamming weight (popcount) $\mathrm{pop}(n)$ of a natural number, defined as the sum of
its base-2 digits (`main.tex:431`, `851`). -/
def popcount (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- `popcount 0 = 0`. -/
@[simp]
theorem popcount_zero : popcount 0 = 0 := by
  simp [popcount]

/-- `popcount 1 = 1`. -/
@[simp]
theorem popcount_one : popcount 1 = 1 := by
  decide

/-- Binary step recurrence: `popcount n = n % 2 + popcount (n / 2)`. -/
theorem popcount_eq_mod_add_div (n : ℕ) : popcount n = n % 2 + popcount (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp [popcount]
  · unfold popcount
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn), List.sum_cons]

/-- `popcount (2 * n) = popcount n`. -/
theorem popcount_two_mul (n : ℕ) : popcount (2 * n) = popcount n := by
  rw [popcount_eq_mod_add_div]
  simp

/-- `popcount (2 * n + 1) = popcount n + 1`. -/
theorem popcount_two_mul_add_one (n : ℕ) : popcount (2 * n + 1) = popcount n + 1 := by
  rw [popcount_eq_mod_add_div]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, add_comm]

/-- Low-$d$-bit popcount equals the explicit sum of the first $d$ binary digits
$\sum_{k=0}^{d-1} (\lfloor i / 2^k \rfloor \bmod 2)$ (`main.tex:867`, `898-899`). -/
theorem popcount_mod_pow_eq_sum_bits (d i : ℕ) :
    popcount (i % 2 ^ d) = ∑ k ∈ Finset.range d, (i / 2 ^ k) % 2 := by
  induction d generalizing i with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
      have hdiv : (i % 2 ^ (d + 1)) / 2 = (i / 2) % 2 ^ d := by
        rw [pow_succ']
        exact Nat.mod_mul_right_div_self i 2 (2 ^ d)
      have hmod : (i % 2 ^ (d + 1)) % 2 = i % 2 := by
        rw [pow_succ']
        exact Nat.mod_mul_right_mod i 2 (2 ^ d)
      rw [popcount_eq_mod_add_div, hmod, hdiv, ih (i / 2)]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, add_comm (i % 2)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]

/-- The low-$d$-bit Hamming weight satisfies $\mathrm{pop}(i \bmod 2^d) \le d$. -/
theorem popcount_mod_pow_le (d i : ℕ) : popcount (i % 2 ^ d) ≤ d := by
  rw [popcount_mod_pow_eq_sum_bits]
  calc
    ∑ k ∈ Finset.range d, (i / 2 ^ k) % 2
        ≤ ∑ _k ∈ Finset.range d, 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          omega
    _ = d := by simp

/-- Bit `k` of `Cslib.BitString.equivFin d x` agrees with `x k`. -/
theorem equivFin_div_pow_mod_two {d : ℕ} (x : Cslib.BitString d) (k : Fin d) :
    ((Cslib.BitString.equivFin d x : ℕ) / 2 ^ (k : ℕ)) % 2 = (x k).toNat := by
  induction d with
  | zero => exact k.elim0
  | succ n ih =>
      have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
      have hval : (Cslib.BitString.equivFin (n + 1) x : ℕ) =
          (x 0).toNat + 2 * (Cslib.BitString.equivFin n (Fin.tail x) : ℕ) := by
        conv_lhs => rw [← hcons]
        exact Cslib.BitString.val_equivFin_cons (x 0) (Fin.tail x)
      refine Fin.cases ?_ ?_ k
      · rw [hval]
        simp only [Fin.val_zero, pow_zero, Nat.div_one]
        cases x 0 <;> simp
      · intro j
        rw [hval]
        simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have hdiv : ((x 0).toNat + 2 * (Cslib.BitString.equivFin n (Fin.tail x) : ℕ)) / 2 =
            (Cslib.BitString.equivFin n (Fin.tail x) : ℕ) := by
          cases x 0 <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)
        rw [hdiv]
        simpa [Fin.tail] using ih (Fin.tail x) j

/-- Equivalence between `popcount (i % 2 ^ d)` and `Cslib.BitString.weight` of the $d$-bit word
corresponding to `i % 2 ^ d` under `Cslib.BitString.equivFin d`. -/
theorem popcount_mod_pow_eq_bitString_weight (d i : ℕ) :
    popcount (i % 2 ^ d) =
      Cslib.BitString.weight
        ((Cslib.BitString.equivFin d).symm ⟨i % 2 ^ d, Nat.mod_lt i (by positivity)⟩) := by
  let x : Cslib.BitString d :=
    (Cslib.BitString.equivFin d).symm ⟨i % 2 ^ d, Nat.mod_lt i (by positivity)⟩
  have hxval : (Cslib.BitString.equivFin d x : ℕ) = i % 2 ^ d := by
    simp [x]
  rw [Cslib.BitString.weight_eq_sum_toNat, popcount_mod_pow_eq_sum_bits,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hbit := equivFin_div_pow_mod_two x k
  rw [hxval] at hbit
  rw [← hbit]
  have hpow : 2 ^ d = 2 ^ (k : ℕ) * 2 ^ (d - (k : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt k.isLt)]
  have hpos : 1 ≤ d - (k : ℕ) := Nat.sub_pos_of_lt k.isLt
  have htwo : 2 ∣ 2 ^ (d - (k : ℕ)) := dvd_pow_self 2 (by omega)
  rw [hpow, Nat.mod_mul_right_div_self]
  exact (Nat.mod_mod_of_dvd (i / 2 ^ (k : ℕ)) htwo).symm

/-! ### Executable IMT Frontier-Update Loop and Lemma 3 (`lemma:writes`) -/

/-- Level operation type executed during one iteration of the IMT frontier-update loop
(`main.tex:337-344`, `1045-1050`). -/
inductive ImtLevelType where
  /-- Left-child level ($x_k$ even): writes `filledSubtrees[k]`, reads zero hash, hashes. -/
  | writeLevel
  /-- Right-child level ($x_k$ odd): reads `filledSubtrees[k]`, hashes without writing. -/
  | readLevel
  deriving DecidableEq, Repr

/-- State of the IMT frontier-update loop during an insertion (`main.tex:859-889`). -/
structure ImtLoopState (H : Type*) (d : ℕ) where
  /-- Running internal node hash being propagated upward. -/
  currentHash : H
  /-- Active node index $x_k$ at the current level. -/
  activeIndex : ℕ
  /-- Frontier cache array $\mathbf{f} = [f_0, \dots, f_{d-1}]$. -/
  frontier : Fin d → H
  /-- Trace of level types executed so far (in level order). -/
  levelTrace : List ImtLevelType

/-- One level iteration of the IMT frontier-update loop at level `k : Fin d` (`main.tex:860-889`).
If `st.activeIndex % 2 = 0` (left child), stores `st.currentHash` into `frontier k`, hashes with
`zeros k`, and records `.writeLevel`; otherwise reads `frontier k`, hashes with `st.currentHash`,
and records `.readLevel`. In both cases updates `activeIndex ↦ activeIndex / 2`. -/
def imtLoopStep {H : Type*} {d : ℕ} (hashPair : H → H → H) (zeros : Fin d → H)
    (st : ImtLoopState H d) (k : Fin d) : ImtLoopState H d :=
  if st.activeIndex % 2 = 0 then
    { currentHash := hashPair st.currentHash (zeros k)
      activeIndex := st.activeIndex / 2
      frontier := Function.update st.frontier k st.currentHash
      levelTrace := st.levelTrace ++ [.writeLevel] }
  else
    { currentHash := hashPair (st.frontier k) st.currentHash
      activeIndex := st.activeIndex / 2
      frontier := st.frontier
      levelTrace := st.levelTrace ++ [.readLevel] }

/-- Full $d$-level IMT frontier-update loop executing levels $k = 0, 1, \dots, d - 1$ from leaf
to root (`main.tex:862-864`). -/
def imtFrontierLoop {H : Type*} {d : ℕ} (hashPair : H → H → H) (zeros : Fin d → H)
    (frontier₀ : Fin d → H) (leaf : H) (i : ℕ) : ImtLoopState H d :=
  (List.finRange d).foldl (imtLoopStep hashPair zeros)
    { currentHash := leaf
      activeIndex := i
      frontier := frontier₀
      levelTrace := [] }

/-- Active node index recurrence $x_0 = i$, $x_{k+1} = \lfloor x_k / 2 \rfloor$
(`main.tex:871-879`). -/
def imtActiveIndex (i : ℕ) : ℕ → ℕ
  | 0 => i
  | k + 1 => imtActiveIndex i k / 2

/-- **Lemma 3, step (ii) (`main.tex:876-879`)**: unrolling the loop recurrence yields
$x_k = \lfloor i / 2^k \rfloor$. -/
theorem imtActiveIndex_eq_div (i k : ℕ) : imtActiveIndex i k = i / 2 ^ k := by
  induction k with
  | zero => simp [imtActiveIndex]
  | succ k ih =>
      rw [imtActiveIndex, ih, Nat.div_div_eq_div_mul, ← pow_succ]

/-- Pure level-type trace of the IMT frontier loop over the first `m` levels starting from leaf
index `i` (independent of hash values and frontier contents). -/
def imtLevelTrace (m i : ℕ) : List ImtLevelType :=
  (List.range m).map fun k => if (i / 2 ^ k) % 2 = 0 then .writeLevel else .readLevel

private theorem foldl_imtLoopStep_aux {H : Type*} {d : ℕ}
    (hashPair : H → H → H) (zeros : Fin d → H)
    (ks : List (Fin d)) (st : ImtLoopState H d) :
    (ks.foldl (imtLoopStep hashPair zeros) st).activeIndex = st.activeIndex / 2 ^ ks.length ∧
    (ks.foldl (imtLoopStep hashPair zeros) st).levelTrace =
      st.levelTrace ++
        (List.range ks.length).map fun j =>
          if (st.activeIndex / 2 ^ j) % 2 = 0 then .writeLevel else .readLevel := by
  induction ks generalizing st with
  | nil => simp
  | cons k rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hstep_idx : (imtLoopStep hashPair zeros st k).activeIndex = st.activeIndex / 2 := by
        unfold imtLoopStep
        split_ifs <;> rfl
      have hstep_tr : (imtLoopStep hashPair zeros st k).levelTrace =
          st.levelTrace ++ [if st.activeIndex % 2 = 0 then .writeLevel else .readLevel] := by
        unfold imtLoopStep
        split_ifs <;> rfl
      rcases ih (imtLoopStep hashPair zeros st k) with ⟨hidx, htr⟩
      constructor
      · rw [hidx, hstep_idx, Nat.div_div_eq_div_mul, pow_succ']
      · rw [htr, hstep_tr, hstep_idx, List.range_succ_eq_map, List.map_cons, List.map_map,
          List.append_assoc, List.singleton_append]
        congr 1
        simp only [pow_zero, Nat.div_one, List.cons.injEq, true_and]
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]

/-- Exact characterization of the executable `imtFrontierLoop` level trace (`main.tex:881-891`):
at level $k \in \{0, \dots, d-1\}$, the loop writes `filledSubtrees[k]` iff
$\lfloor i / 2^k \rfloor \bmod 2 = 0$. -/
theorem imtFrontierLoop_levelTrace {H : Type*} {d : ℕ}
    (hashPair : H → H → H) (zeros : Fin d → H)
    (frontier₀ : Fin d → H) (leaf : H) (i : ℕ) :
    (imtFrontierLoop hashPair zeros frontier₀ leaf i).levelTrace = imtLevelTrace d i := by
  unfold imtFrontierLoop imtLevelTrace
  have h := (foldl_imtLoopStep_aux hashPair zeros (List.finRange d)
    { currentHash := leaf, activeIndex := i, frontier := frontier₀, levelTrace := [] }).2
  simpa [List.length_finRange] using h

/-- Predicate testing whether a level step is a write level. -/
def ImtLevelType.isWrite : ImtLevelType → Bool
  | .writeLevel => true
  | .readLevel => false

/-- Predicate testing whether a level step is a read level. -/
def ImtLevelType.isRead : ImtLevelType → Bool
  | .writeLevel => false
  | .readLevel => true

/-- Frontier write count $W(i, d)$: number of `filledSubtrees[k]` slots written during the
$d$-level frontier update loop at leaf index $i$ (`main.tex:843-903`). -/
def imtWriteCount (d i : ℕ) : ℕ :=
  (imtLevelTrace d i).countP ImtLevelType.isWrite

/-- Frontier read count: number of read-only (right-child) levels during the $d$-level loop. -/
def imtReadCount (d i : ℕ) : ℕ :=
  (imtLevelTrace d i).countP ImtLevelType.isRead

/-- The write count extracted from executing `imtFrontierLoop` equals `imtWriteCount d i`. -/
theorem imtFrontierLoop_writeCount {H : Type*} {d : ℕ}
    (hashPair : H → H → H) (zeros : Fin d → H)
    (frontier₀ : Fin d → H) (leaf : H) (i : ℕ) :
    (imtFrontierLoop hashPair zeros frontier₀ leaf i).levelTrace.countP ImtLevelType.isWrite =
      imtWriteCount d i := by
  rw [imtFrontierLoop_levelTrace, imtWriteCount]

/-- `imtWriteCount d i` expressed as the sum of write indicators $\sum_{k=0}^{d-1} (1 - b_k(i))$
(`main.tex:894-897`). -/
theorem imtWriteCount_eq_sum_indicator (d i : ℕ) :
    imtWriteCount d i = ∑ k ∈ Finset.range d, (1 - (i / 2 ^ k) % 2) := by
  unfold imtWriteCount imtLevelTrace
  induction d with
  | zero => simp
  | succ d ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.countP_append,
        List.countP_singleton, Finset.sum_range_succ, ih]
      congr 1
      have hmod : (i / 2 ^ d) % 2 = 0 ∨ (i / 2 ^ d) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hmod with h0 | h1
      · simp [h0, ImtLevelType.isWrite]
      · simp [h1, ImtLevelType.isWrite]

/-- `imtWriteCount d i + popcount (i % 2 ^ d) = d` (avoiding `ℕ` subtraction truncation). -/
theorem imtWriteCount_add_popcount (d i : ℕ) :
    imtWriteCount d i + popcount (i % 2 ^ d) = d := by
  rw [imtWriteCount_eq_sum_indicator, popcount_mod_pow_eq_sum_bits, ← Finset.sum_add_distrib]
  have hsum : ∀ k ∈ Finset.range d, 1 - (i / 2 ^ k) % 2 + (i / 2 ^ k) % 2 = 1 := by
    intro k _
    have hlt : (i / 2 ^ k) % 2 ≤ 1 := by omega
    omega
  rw [Finset.sum_congr rfl hsum]
  simp

/-- **Lemma 3 (Frontier Write Count, `lemma:writes`, `main.tex:843-903`)**:
for any leaf index $i$ and depth $d$, the number of `filledSubtrees[k]` slots written during the
frontier-update loop is $W(i, d) = d - \mathrm{pop}(i \bmod 2^d)$. -/
theorem imt_frontier_write_count (d i : ℕ) :
    imtWriteCount d i = d - popcount (i % 2 ^ d) := by
  have h := imtWriteCount_add_popcount d i
  omega

/-- Specialization of Lemma 3 to $i \in [0, 2^d)$: $W(i, d) = d - \mathrm{pop}(i)$. -/
theorem imt_frontier_write_count_lt_pow {d i : ℕ} (hi : i < 2 ^ d) :
    imtWriteCount d i = d - popcount i := by
  rw [imt_frontier_write_count, Nat.mod_eq_of_lt hi]

/-- `imtWriteCount d i ≤ d`. -/
theorem imtWriteCount_le (d i : ℕ) : imtWriteCount d i ≤ d := by
  have h := imtWriteCount_add_popcount d i
  omega

/-- The number of read levels equals $d - W(i, d) = \mathrm{pop}(i \bmod 2^d)$. -/
theorem imtReadCount_eq (d i : ℕ) :
    imtReadCount d i = d - imtWriteCount d i ∧ imtReadCount d i = popcount (i % 2 ^ d) := by
  have hsum : imtWriteCount d i + imtReadCount d i = d := by
    unfold imtWriteCount imtReadCount imtLevelTrace
    induction d with
    | zero => simp
    | succ d ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.countP_append,
          List.countP_append, List.countP_singleton, List.countP_singleton]
        by_cases h0 : (i / 2 ^ d) % 2 = 0
        · simp only [h0, ↓reduceIte, ImtLevelType.isWrite, ImtLevelType.isRead, Bool.false_eq_true]
          omega
        · simp only [h0, ↓reduceIte, ImtLevelType.isWrite, ImtLevelType.isRead, Bool.false_eq_true]
          omega
  have hpop := imtWriteCount_add_popcount d i
  omega

/-! ### Corollary 1 (Total Warm-SSTORE Count, `cor:sstore`) -/

/-- Total warm-SSTORE count $S(i, d)$ per IMT insert: frontier writes plus the `2` unconditional
writes to `root` and `nextIndex` (`main.tex:905-914`). -/
def imtSstoreCount (d i : ℕ) : ℕ :=
  imtWriteCount d i + 2

/-- **Corollary 1 (Total Warm-SSTORE Count, `cor:sstore`, `main.tex:905-914`)**:
$S(i, d) = W(i, d) + 2 = d - \mathrm{pop}(i \bmod 2^d) + 2$. -/
theorem imt_total_warm_sstore_count (d i : ℕ) :
    imtSstoreCount d i = imtWriteCount d i + 2 ∧
    imtSstoreCount d i = d - popcount (i % 2 ^ d) + 2 :=
  ⟨rfl, by rw [imtSstoreCount, imt_frontier_write_count]⟩

/-! ### Level-Type Gas Model and Proposition 1 (`prop:imt`, `main.tex:716-736`, `1045-1083`) -/

/-- Per-insert gas cost parameters for the IMT level-type decomposition (`main.tex:422-428`,
`1052-1057`). -/
@[ext]
structure ImtCostParams where
  /-- Fixed per-insert overhead $c_0$ (base tx, calldata, event, `root` & `nextIndex` writes). -/
  c₀ : ℕ
  /-- Marginal cost $c_L$ of a write (left-child) level. -/
  cL : ℕ
  /-- Marginal cost $c_R$ of a read (right-child) level. -/
  cR : ℕ
  deriving DecidableEq, Repr

/-- Per-level marginal gas cost of one frontier loop iteration. -/
def ImtCostParams.levelCost (cfg : ImtCostParams) : ImtLevelType → ℕ
  | .writeLevel => cfg.cL
  | .readLevel => cfg.cR

/-- Exact per-insert IMT gas cost computed directly by summing per-level costs across
`imtLevelTrace d i` plus fixed overhead $c_0$ (`main.tex:1052`, `1069-1078`). -/
def imtGas (cfg : ImtCostParams) (d i : ℕ) : ℕ :=
  cfg.c₀ + ((imtLevelTrace d i).map cfg.levelCost).sum

/-- Exact level-type gas decomposition (`main.tex:1052`, `1069-1078`):
$g_{\mathrm{IMT}}(i, d) = c_0 + c_L \cdot W(i, d) + c_R \cdot (d - W(i, d))$. -/
theorem imt_gas_level_decomp (cfg : ImtCostParams) (d i : ℕ) :
    imtGas cfg d i =
      cfg.c₀ + cfg.cL * imtWriteCount d i + cfg.cR * (d - imtWriteCount d i) := by
  have htrace : ∀ l : List ImtLevelType,
      (l.map cfg.levelCost).sum =
        cfg.cL * l.countP ImtLevelType.isWrite + cfg.cR * l.countP ImtLevelType.isRead := by
    intro l
    induction l with
    | nil => simp
    | cons op rest ih =>
        cases op <;>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ImtCostParams.levelCost,
            ImtLevelType.isWrite, ImtLevelType.isRead, ↓reduceIte, Bool.false_eq_true, ih] <;>
          ring
  unfold imtGas
  rw [htrace (imtLevelTrace d i)]
  change cfg.c₀ + (cfg.cL * imtWriteCount d i + cfg.cR * imtReadCount d i) =
    cfg.c₀ + cfg.cL * imtWriteCount d i + cfg.cR * (d - imtWriteCount d i)
  rw [(imtReadCount_eq d i).1]
  ring

/-- Linear depth bound on IMT per-insert gas:
$g_{\mathrm{IMT}}(i, d) \le c_0 + \max(c_L, c_R) \cdot d$. -/
theorem imt_gas_le_linear (cfg : ImtCostParams) (d i : ℕ) :
    imtGas cfg d i ≤ cfg.c₀ + max cfg.cL cfg.cR * d := by
  rw [imt_gas_level_decomp]
  have hw : imtWriteCount d i ≤ d := imtWriteCount_le d i
  have hL : cfg.cL ≤ max cfg.cL cfg.cR := le_max_left _ _
  have hR : cfg.cR ≤ max cfg.cL cfg.cR := le_max_right _ _
  have h1 : cfg.cL * imtWriteCount d i ≤ max cfg.cL cfg.cR * imtWriteCount d i :=
    Nat.mul_le_mul_right _ hL
  have h2 : cfg.cR * (d - imtWriteCount d i) ≤ max cfg.cL cfg.cR * (d - imtWriteCount d i) :=
    Nat.mul_le_mul_right _ hR
  have hsum : max cfg.cL cfg.cR * imtWriteCount d i +
      max cfg.cL cfg.cR * (d - imtWriteCount d i) = max cfg.cL cfg.cR * d := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hw]
  omega

/-- **Proposition 1 ($O(d)$ Gas Complexity of IMT Append — `Cslib.CostIsBigO`, `prop:imt`,
`main.tex:724-732`)**: IMT per-insert gas is $O(d)$ in tree depth uniformly over all leaf
indices. -/
theorem imt_gas_costIsBigO_depth (cfg : ImtCostParams) :
    Cslib.CostIsBigO Filter.atTop (fun d : ℕ => (d : ℝ))
      (fun p : ℕ × ℕ => p.1)
      (fun p : ℕ × ℕ => imtGas cfg p.1 p.2) :=
  Cslib.CostIsBigO.of_le_add_mul cfg.c₀ (max cfg.cL cfg.cR) fun p =>
    imt_gas_le_linear cfg p.1 p.2

/-- **Proposition 1 ($O(d)$ Gas Complexity of IMT Append — `Asymptotics.IsBigO`, `prop:imt`,
`main.tex:724-732`)**: for any leaf-index schedule `idx : ℕ → ℕ`,
$g_{\mathrm{IMT}}(\mathrm{idx}(d), d) = O(d)$ as $d \to \infty$. -/
theorem imt_gas_isBigO_depth (cfg : ImtCostParams) (idx : ℕ → ℕ) :
    (fun d : ℕ => (imtGas cfg d (idx d) : ℝ)) =O[Filter.atTop] (fun d : ℕ => (d : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((cfg.c₀ + max cfg.cL cfg.cR : ℕ) : ℝ),
    Filter.eventually_atTop.mpr ⟨1, fun d hd => ?_⟩⟩
  have hle : imtGas cfg d (idx d) ≤ cfg.c₀ + max cfg.cL cfg.cR * d :=
    imt_gas_le_linear cfg d (idx d)
  have hleR : (imtGas cfg d (idx d) : ℝ) ≤
      (cfg.c₀ : ℝ) + ((max cfg.cL cfg.cR : ℕ) : ℝ) * (d : ℝ) := by
    exact_mod_cast hle
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    Nat.cast_add]
  nlinarith

/-! ### Extremal Leaf Indices and Sweep Low-Index Means (`main.tex:1203-1206`, `1348-1351`) -/

/-- Popcount of a power of two is `1`. -/
theorem popcount_two_pow (k : ℕ) : popcount (2 ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ', popcount_two_mul, ih]

/-- Popcount of $2^d - 1$ (all $d$ low bits set) is $d$. -/
theorem popcount_pow_sub_one (d : ℕ) : popcount (2 ^ d - 1) = d := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have hstep : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by
        rw [pow_succ']
        omega
      rw [hstep, popcount_two_mul_add_one, ih]

/-- At leaf index $i = 0$, every level is a write level: $W(0, d) = d$. -/
theorem imtWriteCount_zero (d : ℕ) : imtWriteCount d 0 = d := by
  rw [imt_frontier_write_count]
  simp

/-- At leaf index $i = 2^k$ ($k < d$), $\mathrm{pop}(2^k) = 1$, so $W(2^k, d) = d - 1$
(`main.tex:1349-1350`). -/
theorem imtWriteCount_two_pow {d k : ℕ} (hk : k < d) : imtWriteCount d (2 ^ k) = d - 1 := by
  have hlt : 2 ^ k < 2 ^ d := Nat.pow_lt_pow_right (by decide) hk
  rw [imt_frontier_write_count_lt_pow hlt, popcount_two_pow]

/-- At leaf index $i = 2^d - 1$ (all $d$ low bits equal to $1$), $W(2^d - 1, d) = 0$
(`main.tex:1350-1351`). -/
theorem imtWriteCount_pow_sub_one (d : ℕ) : imtWriteCount d (2 ^ d - 1) = 0 := by
  have hlt : 2 ^ d - 1 < 2 ^ d := Nat.sub_lt (by positivity) (by decide)
  rw [imt_frontier_write_count_lt_pow hlt, popcount_pow_sub_one, Nat.sub_self]

/-- Exact mean write-level count for the proportional depth sweep's sampled post-cold indices
$i \in \{1, 2, 3, 4\}$ at depth $d = 5$: $15 / 4 = 3.75$ (`main.tex:1203-1204`). -/
theorem sweep_mean_writeCount_depth5 :
    (∑ i ∈ Finset.Icc 1 4, (imtWriteCount 5 i : ℝ)) / 4 = 15 / 4 := by
  have h1 : imtWriteCount 5 1 = 4 := by decide
  have h2 : imtWriteCount 5 2 = 4 := by decide
  have h3 : imtWriteCount 5 3 = 3 := by decide
  have h4 : imtWriteCount 5 4 = 4 := by decide
  have hset : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, h1, h2, h3, h4]
  norm_num

/-- Exact mean write-level count for the proportional depth sweep's sampled post-cold indices
$i \in \{1, 2, 3, 4, 5\}$ at depth $d = 6$: $23 / 5 = 4.6$ (`main.tex:1205`). -/
theorem sweep_mean_writeCount_depth6 :
    (∑ i ∈ Finset.Icc 1 5, (imtWriteCount 6 i : ℝ)) / 5 = 23 / 5 := by
  have h1 : imtWriteCount 6 1 = 5 := by decide
  have h2 : imtWriteCount 6 2 = 5 := by decide
  have h3 : imtWriteCount 6 3 = 4 := by decide
  have h4 : imtWriteCount 6 4 = 5 := by decide
  have h5 : imtWriteCount 6 5 = 4 := by decide
  have hset : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, h1, h2, h3, h4, h5]
  norm_num

end Papers.arxiv_2606_09593
