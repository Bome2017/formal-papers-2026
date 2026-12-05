module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_16877.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.BoxMove
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Linear Dimension Bounds

This module proves the combinatorial box-dimension lemmas and the sharp general linear rank
bound $r \le 3 \Delta + 6$ for $GL(r)$-configurations of positive box dimension $\Delta$,
together with the classification of zero-dimensional and extremal configurations and the
rank-10 worked example.

## Main declarations

* `Papers.arxiv_2602_16877.greedyPartition` and `Papers.arxiv_2602_16877.nextGreedyPartition`:
  the dominance-maximal and second-maximal partitions of $r$ with parts at most $q$.
* `Papers.arxiv_2602_16877.columnBoxDim_lt_of_strictlyDominates` and
  `Papers.arxiv_2602_16877.columnBoxDim_eq_greedy_iff`: strict anti-monotonicity of column box
  dimension under dominance and uniqueness of the greedy minimizer.
* `Papers.arxiv_2602_16877.prop_mincolconfig`: minimal nonzero box dimension for fixed column
  widths $q_1 + q_2 + q_3 = r$.
* `Papers.arxiv_2602_16877.glConfig_boxDim_eq_zero_iff`: classification of ordered
  configurations with $\Delta = 0$.
* `Papers.arxiv_2602_16877.glConfig_rank_le_of_boxDim_pos`,
  `Papers.arxiv_2602_16877.glConfig_rank_eq_iff`, and
  `Papers.arxiv_2602_16877.exists_glConfig_rank_eq`: the sharp bound $r \le 3 \Delta + 6$,
  uniqueness of the equality configuration, and realization for every positive even $\Delta$.
* `Papers.arxiv_2602_16877.ex_gl_dim`: explicit rank-10 configuration with box dimension $4$.

## Source correspondence

* `sec/2_minchar.tex` (`ex_gl_dim`, `thm_GLrboundsec2`)
* `sec/3_glbound.tex` (`prop_mincoldim`, `prop_mincolconfig`, zero-dimension classification,
  `thm_GLrbound`)
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16877

/-! ### Private sorting and arithmetic helpers -/

private theorem sort_ge_eq_of_pairwise {s : Multiset ℕ} {l : List ℕ}
    (hl : l.Pairwise (· ≥ ·)) (hcoe : (l : Multiset ℕ) = s) :
    s.sort (· ≥ ·) = l :=
  (Multiset.coe_eq_coe.mp ((Multiset.sort_eq s (· ≥ ·)).trans hcoe.symm)).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) (Multiset.pairwise_sort s (· ≥ ·)) hl

private theorem list_sum_le_length_mul {l : List ℕ} {q : ℕ} (hl : ∀ x ∈ l, x ≤ q) :
    l.sum ≤ l.length * q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht := ih fun x hx => hl x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem list_eq_replicate_of_sum_eq {l : List ℕ} {q : ℕ}
    (hl : ∀ x ∈ l, x ≤ q) (hsum : l.sum = l.length * q) :
    l = List.replicate l.length q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht := list_sum_le_length_mul (l := t) fun x hx => hl x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at hsum
    rw [show a = q by omega, List.length_cons, List.replicate_succ]
    exact congrArg (q :: ·) (ih (fun x hx => hl x (by simp [hx])) (by omega))

private theorem colDim_le_boxDim {r : ℕ} (c : GLConfig r) (i : Fin 3) :
    c.colDim i ≤ c.boxDim := by
  rw [GLConfig.boxDim_def]
  fin_cases i <;> simp <;> omega

private theorem div_div_eq_of_mul {r k : ℕ} (hr : k * (r / k) = r) (hpos : 0 < r / k) :
    r / (r / k) = k := by
  conv_lhs => arg 1; rw [← hr]
  exact Nat.mul_div_cancel k hpos

/-! ### Dominance order and column box dimension -/

/-- A single upward box move strictly increases the sum of squares of parts. -/
theorem sumSqParts_lt_of_isBoxMove {r : ℕ} {p₂ p₁ : Nat.Partition r} (h : p₂.IsBoxMove p₁) :
    sumSqParts p₂ < sumSqParts p₁ := by
  obtain ⟨a, b, hba, heq⟩ := Nat.Partition.isBoxMove_iff.mp h
  have hsum := congrArg (fun m : Multiset ℕ => (m.map (· ^ 2)).sum) heq
  have hfilt : ((({a + 1, b} : Multiset ℕ).filter (· ≠ 0)).map (· ^ 2)).sum =
      (a + 1) ^ 2 + b ^ 2 := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [Multiset.filter_singleton]
    · simp [Multiset.filter_singleton, hb.ne']
  simp only [Multiset.map_add, Multiset.sum_add, hfilt] at hsum
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hsum
  rw [sumSqParts_def, sumSqParts_def]
  nlinarith

/-- Strict dominance strictly increases the sum of squares of parts. -/
theorem sumSqParts_lt_of_strictlyDominates {r : ℕ} {p₁ p₂ : Nat.Partition r}
    (h : p₁.StrictlyDominates p₂) : sumSqParts p₂ < sumSqParts p₁ := by
  have htr := Nat.Partition.strictlyDominates_iff_transGen_isBoxMove.mp h
  clear h
  induction htr with
  | single hm => exact sumSqParts_lt_of_isBoxMove hm
  | tail _ hm ih => exact ih.trans (sumSqParts_lt_of_isBoxMove hm)

/-- Dominance weakly increases the sum of squares of parts. -/
theorem sumSqParts_le_of_dominates {r : ℕ} {p₁ p₂ : Nat.Partition r}
    (h : p₁.Dominates p₂) : sumSqParts p₂ ≤ sumSqParts p₁ := by
  rcases eq_or_ne p₁ p₂ with rfl | hne
  · exact le_rfl
  · exact (sumSqParts_lt_of_strictlyDominates
      (Nat.Partition.strictlyDominates_iff.mpr ⟨h, hne⟩)).le

/-- Strict dominance strictly decreases the column box dimension when the dominating partition has
all parts at most `q`. -/
theorem columnBoxDim_lt_of_strictlyDominates {r q : ℕ} {p₁ p₂ : Nat.Partition r}
    (hp₁ : ∀ x ∈ p₁.parts, x ≤ q) (h : p₁.StrictlyDominates p₂) :
    columnBoxDim r q p₁ < columnBoxDim r q p₂ := by
  have hle := sumSqParts_le_mul p₁ hp₁
  have hlt := sumSqParts_lt_of_strictlyDominates h
  rw [columnBoxDim_def, columnBoxDim_def]
  omega

/-- Dominance weakly decreases the column box dimension. -/
theorem columnBoxDim_le_of_dominates {r q : ℕ} {p₁ p₂ : Nat.Partition r}
    (h : p₁.Dominates p₂) : columnBoxDim r q p₁ ≤ columnBoxDim r q p₂ := by
  rw [columnBoxDim_def, columnBoxDim_def]
  exact Nat.sub_le_sub_left (sumSqParts_le_of_dominates h) (r * q)

/-! ### Greedy partition and column minimality -/

/-- The greedy partition $(q, \dots, q, r \bmod q)$ of `r` with all parts at most `q`. -/
def greedyPartition (r q : ℕ) (hq : 0 < q) : Nat.Partition r where
  parts := Multiset.replicate (r / q) q + if r % q = 0 then 0 else {r % q}
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h1 | h2
    · rwa [(Multiset.mem_replicate.mp h1).2]
    · split_ifs at h2 with hmod
      · simp at h2
      · rw [Multiset.mem_singleton.mp h2]; omega
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have hrem : (if r % q = 0 then (0 : Multiset ℕ) else {r % q}).sum = r % q := by
      split_ifs with hmod <;> simp [hmod]
    rw [hrem, mul_comm]
    exact Nat.div_add_mod r q

/-- Explicit multiset of parts of `greedyPartition`. -/
@[simp]
theorem greedyPartition_parts (r q : ℕ) (hq : 0 < q) :
    (greedyPartition r q hq).parts =
      Multiset.replicate (r / q) q + if r % q = 0 then 0 else {r % q} := (rfl)

/-- When `q ∣ r`, `greedyPartition r q hq` consists of `r / q` copies of `q`. -/
theorem greedyPartition_parts_of_dvd {r q : ℕ} (hq : 0 < q) (hdvd : q ∣ r) :
    (greedyPartition r q hq).parts = Multiset.replicate (r / q) q := by
  simp [Nat.mod_eq_zero_of_dvd hdvd]

/-- Every part of `greedyPartition r q hq` is at most `q`. -/
theorem greedyPartition_part_le (r q : ℕ) (hq : 0 < q) {x : ℕ}
    (hx : x ∈ (greedyPartition r q hq).parts) : x ≤ q := by
  rw [greedyPartition_parts] at hx
  rcases Multiset.mem_add.mp hx with h1 | h2
  · exact (Multiset.mem_replicate.mp h1).2.le
  · split_ifs at h2 with hmod
    · simp at h2
    · rw [Multiset.mem_singleton.mp h2]; exact (Nat.mod_lt r hq).le

/-- Decreasingly sorted parts of `greedyPartition r q hq`. -/
theorem greedyPartition_sort_parts (r q : ℕ) (hq : 0 < q) :
    (greedyPartition r q hq).parts.sort (· ≥ ·) =
      List.replicate (r / q) q ++ if r % q = 0 then [] else [r % q] := by
  refine sort_ge_eq_of_pairwise ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), by split_ifs <;> simp, fun a ha b hb => ?_⟩
    rw [(List.mem_replicate.mp ha).2]
    split_ifs at hb with hmod
    · simp at hb
    · rw [List.mem_singleton.mp hb]; exact (Nat.mod_lt r hq).le
  · rw [greedyPartition_parts, ← Multiset.coe_add, Multiset.coe_replicate]
    split_ifs <;> simp

/-- Column box dimension of `greedyPartition r q hq` equals `(r % q) * (q - r % q)`. -/
theorem columnBoxDim_greedyPartition (r q : ℕ) (hq : 0 < q) :
    columnBoxDim r q (greedyPartition r q hq) = (r % q) * (q - r % q) := by
  rw [columnBoxDim_eq_sum_mul_sub _ (fun _ hx => greedyPartition_part_le r q hq hx),
    greedyPartition_parts, Multiset.map_add, Multiset.sum_add]
  split_ifs with hmod <;> simp [hmod]

/-- `greedyPartition r q hq` dominates every partition of `r` with all parts at most `q`. -/
theorem greedyPartition_dominates {r q : ℕ} (hq : 0 < q) (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) : (greedyPartition r q hq).Dominates p := by
  rw [Nat.Partition.dominates_iff]
  intro k
  rw [greedyPartition_sort_parts]
  rcases le_or_gt k (r / q) with hk | hk
  · rw [List.take_append_of_le_length (by simp [hk]), List.take_replicate, Nat.min_eq_left hk,
      List.sum_replicate, smul_eq_mul]
    exact (list_sum_le_length_mul (l := (p.parts.sort (· ≥ ·)).take k) fun x hx =>
      hp x ((Multiset.mem_sort _).mp (List.mem_of_mem_take hx))).trans
        (Nat.mul_le_mul_right q (List.length_take_le k _))
  · have hlen : (List.replicate (r / q) q ++ if r % q = 0 then [] else [r % q]).length ≤ k := by
      split_ifs <;> simp <;> omega
    rw [List.take_of_length_le hlen, ← greedyPartition_sort_parts r q hq,
      Nat.Partition.sum_sort_parts]
    exact ((List.take_sublist k _).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq
      (Nat.Partition.sum_sort_parts p)

/-- Lower bound `(r % q) * (q - r % q) ≤ columnBoxDim r q p` for partitions with parts at
most `q`. -/
theorem greedyPartition_le_columnBoxDim {r q : ℕ} (hq : 0 < q) (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) : (r % q) * (q - r % q) ≤ columnBoxDim r q p := by
  rw [← columnBoxDim_greedyPartition r q hq]
  exact columnBoxDim_le_of_dominates (greedyPartition_dominates hq p hp)

/-- Uniqueness of the greedy minimizer for column box dimension. -/
theorem columnBoxDim_eq_greedy_iff {r q : ℕ} (hq : 0 < q) (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) :
    columnBoxDim r q p = (r % q) * (q - r % q) ↔ p = greedyPartition r q hq := by
  refine ⟨fun heq => ?_, fun h => h ▸ columnBoxDim_greedyPartition r q hq⟩
  by_contra hne
  have hlt := columnBoxDim_lt_of_strictlyDominates
    (fun _ hx => greedyPartition_part_le r q hq hx)
    (Nat.Partition.strictlyDominates_iff.mpr ⟨greedyPartition_dominates hq p hp, Ne.symm hne⟩)
  rw [columnBoxDim_greedyPartition, heq] at hlt
  exact lt_irrefl _ hlt

/-- Column box dimension lower bound in terms of the centered remainder `nearRem r q`:
$|c| (q - |c|) \le \Delta_i$. -/
theorem abs_nearRem_mul_sub_le_columnBoxDim {r q : ℕ} (hq : 0 < q) (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) :
    |nearRem r q| * ((q : ℤ) - |nearRem r q|) ≤ (columnBoxDim r q p : ℤ) := by
  rw [abs_nearRem_mul_sub hq, ← Nat.cast_sub (Nat.mod_lt r hq).le, ← Nat.cast_mul]
  exact_mod_cast greedyPartition_le_columnBoxDim hq p hp

/-! ### Next-greedy partition when `q ∣ r` -/

/-- When `q ∣ r`, `2 ≤ q`, and `0 < r` (in particular whenever `q < r`), the partition
`(q, ..., q, q - 1, 1)` of `r` with `r / q - 1` copies of `q`, one part `q - 1`, and one part `1`.
-/
def nextGreedyPartition (r q : ℕ) (hdvd : q ∣ r) (hq : 2 ≤ q) (hr : 0 < r) : Nat.Partition r where
  parts := Multiset.replicate (r / q - 1) q + {q - 1, 1}
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h1 | h2
    · rw [(Multiset.mem_replicate.mp h1).2]; omega
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
      rcases h2 with rfl | rfl <;> omega
  parts_sum := by
    have hdiv_pos : 1 ≤ r / q := Nat.div_pos (Nat.le_of_dvd hr hdvd) (by omega)
    have hsub : (r / q - 1) * q + q = r := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hdiv_pos, Nat.div_mul_cancel hdvd]
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega

/-- Explicit multiset of parts of `nextGreedyPartition`. -/
@[simp]
theorem nextGreedyPartition_parts (r q : ℕ) (hdvd : q ∣ r) (hq : 2 ≤ q) (hr : 0 < r) :
    (nextGreedyPartition r q hdvd hq hr).parts =
      Multiset.replicate (r / q - 1) q + {q - 1, 1} := (rfl)

/-- Every part of `nextGreedyPartition` is at most `q`. -/
theorem nextGreedyPartition_part_le (r q : ℕ) (hdvd : q ∣ r) (hq : 2 ≤ q) (hr : 0 < r)
    {x : ℕ} (hx : x ∈ (nextGreedyPartition r q hdvd hq hr).parts) : x ≤ q := by
  rw [nextGreedyPartition_parts] at hx
  rcases Multiset.mem_add.mp hx with h1 | h2
  · exact (Multiset.mem_replicate.mp h1).2.le
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
    rcases h2 with rfl | rfl <;> omega

/-- Decreasingly sorted parts of `nextGreedyPartition`. -/
theorem nextGreedyPartition_sort_parts (r q : ℕ) (hdvd : q ∣ r) (hq : 2 ≤ q) (hr : 0 < r) :
    (nextGreedyPartition r q hdvd hq hr).parts.sort (· ≥ ·) =
      List.replicate (r / q - 1) q ++ [q - 1, 1] := by
  refine sort_ge_eq_of_pairwise ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), by simp; omega, fun a ha b hb => ?_⟩
    rw [(List.mem_replicate.mp ha).2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> omega
  · rw [nextGreedyPartition_parts, ← Multiset.coe_add, Multiset.coe_replicate]; rfl

/-- Column box dimension of `nextGreedyPartition` equals `2 * q - 2`. -/
theorem columnBoxDim_nextGreedyPartition (r q : ℕ) (hdvd : q ∣ r) (hq : 2 ≤ q) (hr : 0 < r) :
    columnBoxDim r q (nextGreedyPartition r q hdvd hq hr) = 2 * q - 2 := by
  rw [columnBoxDim_eq_sum_mul_sub _ (fun _ hx => nextGreedyPartition_part_le r q hdvd hq hr hx),
    nextGreedyPartition_parts, Multiset.map_add, Multiset.sum_add]
  simp only [Multiset.map_replicate, Nat.sub_self, mul_zero, Multiset.sum_replicate, smul_eq_mul,
    zero_add, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  rw [show q - (q - 1) = 1 by omega]
  omega

/-- `nextGreedyPartition` dominates every partition of `r` with parts at most `q` other than
`greedyPartition`. -/
theorem nextGreedyPartition_dominates {r q : ℕ} (hdvd : q ∣ r) (hq : 2 ≤ q) (hr : 0 < r)
    (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q)
    (hne : p ≠ greedyPartition r q (by omega)) :
    (nextGreedyPartition r q hdvd hq hr).Dominates p := by
  have hdiv_pos : 1 ≤ r / q := Nat.div_pos (Nat.le_of_dvd hr hdvd) (by omega)
  have hmul : (r / q) * q = r := Nat.div_mul_cancel hdvd
  rw [Nat.Partition.dominates_iff]
  intro k
  rw [nextGreedyPartition_sort_parts]
  set l := p.parts.sort (· ≥ ·)
  have hl_sum : l.sum = r := Nat.Partition.sum_sort_parts p
  have hl_le : ∀ x ∈ l, x ≤ q := fun x hx => hp x ((Multiset.mem_sort _).mp hx)
  by_cases hk1 : k ≤ r / q - 1
  · rw [List.take_append_of_le_length (by simp [hk1]), List.take_replicate, Nat.min_eq_left hk1,
      List.sum_replicate, smul_eq_mul]
    exact (list_sum_le_length_mul (l := l.take k) fun x hx =>
      hl_le x (List.mem_of_mem_take hx)).trans (Nat.mul_le_mul_right q (List.length_take_le k _))
  · by_cases hk2 : r / q + 1 ≤ k
    · have hlen : (List.replicate (r / q - 1) q ++ [q - 1, 1]).length ≤ k := by simp; omega
      rw [List.take_of_length_le hlen, ← nextGreedyPartition_sort_parts r q hdvd hq hr,
        Nat.Partition.sum_sort_parts]
      exact ((List.take_sublist k l).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq hl_sum
    · have hk_eq : k = r / q := by omega
      subst hk_eq
      have htake : (List.replicate (r / q - 1) q ++ [q - 1, 1]).take (r / q) =
          List.replicate (r / q - 1) q ++ [q - 1] := by
        rw [List.take_append, List.length_replicate,
          List.take_of_length_le (by rw [List.length_replicate]; omega),
          show r / q - (r / q - 1) = 1 by omega]
        rfl
      have hsub : (r / q - 1) * q + q = r := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hdiv_pos, hmul]
      rw [htake, List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton]
      have hlt : (l.take (r / q)).sum < r := by
        by_contra hge
        have hle_sum : (l.take (r / q)).sum ≤ r :=
          ((List.take_sublist (r / q) l).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq hl_sum
        have hdrop_zero : (l.drop (r / q)).sum = 0 := by
          have := congrArg List.sum (List.take_append_drop (r / q) l)
          rw [List.sum_append, hl_sum] at this; omega
        have hdrop_nil : l.drop (r / q) = [] := by
          cases hd : l.drop (r / q) with
          | nil => rfl
          | cons a t =>
            have ha_pos : 0 < a := p.parts_pos ((Multiset.mem_sort _).mp
              (List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self)))
            rw [hd, List.sum_cons] at hdrop_zero; omega
        have hlen_le : l.length ≤ r / q := List.drop_eq_nil_iff.mp hdrop_nil
        have hsum_le : r ≤ l.length * q := hl_sum ▸ list_sum_le_length_mul hl_le
        have hlen_eq : l.length = r / q := by nlinarith
        have hl_rep : l = List.replicate (r / q) q :=
          hlen_eq ▸ list_eq_replicate_of_sum_eq hl_le (by rw [hl_sum, hlen_eq, hmul])
        exact hne (Nat.Partition.ext (by
          rw [greedyPartition_parts_of_dvd (by omega) hdvd, ← Multiset.sort_eq p.parts (· ≥ ·)]
          change (l : Multiset ℕ) = _; rw [hl_rep, Multiset.coe_replicate]))
      omega

/-- Any partition with parts at most `q` distinct from `greedyPartition` has column box dimension
at least `2 * q - 2` when `q ∣ r`, `2 ≤ q`, and `0 < r`. -/
theorem two_mul_sub_two_le_columnBoxDim_of_ne_greedy {r q : ℕ} (hdvd : q ∣ r) (hq : 2 ≤ q)
    (hr : 0 < r) (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q)
    (hne : p ≠ greedyPartition r q (by omega)) :
    2 * q - 2 ≤ columnBoxDim r q p := by
  rw [← columnBoxDim_nextGreedyPartition r q hdvd hq hr]
  exact columnBoxDim_le_of_dominates (nextGreedyPartition_dominates hdvd hq hr p hp hne)

/-- Uniqueness of `nextGreedyPartition` among non-greedy partitions achieving box dimension
`2 * q - 2`. -/
theorem columnBoxDim_eq_nextGreedy_iff {r q : ℕ} (hdvd : q ∣ r) (hq : 2 ≤ q) (hr : 0 < r)
    (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q)
    (hne : p ≠ greedyPartition r q (by omega)) :
    columnBoxDim r q p = 2 * q - 2 ↔ p = nextGreedyPartition r q hdvd hq hr := by
  refine ⟨fun heq => ?_, fun h => h ▸ columnBoxDim_nextGreedyPartition r q hdvd hq hr⟩
  by_contra hne'
  have hlt := columnBoxDim_lt_of_strictlyDominates
    (fun _ hx => nextGreedyPartition_part_le r q hdvd hq hr hx)
    (Nat.Partition.strictlyDominates_iff.mpr
      ⟨nextGreedyPartition_dominates hdvd hq hr p hp hne, Ne.symm hne'⟩)
  rw [columnBoxDim_nextGreedyPartition, heq] at hlt
  exact lt_irrefl _ hlt

/-! ### Minimal nonzero box dimension for fixed column widths -/

private theorem two_mul_sub_two_le_boxDim_of_forall_mod_zero {r : ℕ} (c : GLConfig r)
    (hmod : ∀ i, r % c.q i = 0) (hpos : 0 < c.boxDim)
    {i₀ : Fin 3} (hmin : ∀ i, 1 < c.q i → c.q i₀ ≤ c.q i) :
    2 * c.q i₀ - 2 ≤ c.boxDim := by
  have hr : 0 < r := by
    have := c.q_pos 0; have := c.q_pos 1; have := c.q_pos 2; have := c.q_sum; omega
  have hex : ∃ j : Fin 3, 0 < c.colDim j := by
    by_contra h
    push Not at h
    have := h 0; have := h 1; have := h 2; rw [GLConfig.boxDim_def] at hpos; omega
  obtain ⟨j, hj_pos⟩ := hex
  have hj_gt : 1 < c.q j := by
    by_contra hj_le
    have hj1 : c.q j = 1 := by have := c.q_pos j; omega
    have hle1 : ∀ x ∈ (c.col j).parts, x ≤ 1 := fun x hx => hj1 ▸ c.part_le j x hx
    have hsum1 : columnBoxDim r 1 (c.col j) = 0 := by
      rw [columnBoxDim_eq_sum_mul_sub _ hle1]
      exact Multiset.sum_eq_zero fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        have := (c.col j).parts_pos hx; have := hle1 x hx
        rw [show x = 1 by omega]; simp
    rw [GLConfig.colDim_def, hj1, hsum1] at hj_pos
    exact lt_irrefl 0 hj_pos
  have hne : c.col j ≠ greedyPartition r (c.q j) (by omega) := fun heq => by
    rw [GLConfig.colDim_def, heq, columnBoxDim_greedyPartition, hmod j] at hj_pos; simp at hj_pos
  have hbound := two_mul_sub_two_le_columnBoxDim_of_ne_greedy (Nat.dvd_of_mod_eq_zero (hmod j))
    (by omega) hr (c.col j) (c.part_le j) hne
  have hcol_le := colDim_le_boxDim c j
  rw [GLConfig.colDim_def] at hcol_le
  have := hmin j hj_gt
  omega

/-- Minimal nonzero box dimension for fixed column widths $q_1 + q_2 + q_3 = r$ with $r > 3$.
If some $q_i$ fails to divide $r$, the minimum is $\sum_i (r \bmod q_i)(q_i - r \bmod q_i)$;
if every $q_i$ divides $r$, the minimum is $2 m - 2$ for the smallest $q_i > 1$. -/
theorem prop_mincolconfig {r : ℕ} {q : Fin 3 → ℕ}
    (hq_pos : ∀ i, 0 < q i) (hq_sum : q 0 + q 1 + q 2 = r) (hr : 3 < r) :
    ((∃ i, r % q i ≠ 0) →
      (∀ c : GLConfig r, c.q = q → ∑ i : Fin 3, (r % q i) * (q i - r % q i) ≤ c.boxDim) ∧
      (∃ c : GLConfig r, c.q = q ∧ 0 < c.boxDim ∧
        c.boxDim = ∑ i : Fin 3, (r % q i) * (q i - r % q i))) ∧
    ((∀ i, r % q i = 0) →
      ∃ i₀ : Fin 3, 1 < q i₀ ∧ (∀ i, 1 < q i → q i₀ ≤ q i) ∧
        (∀ c : GLConfig r, c.q = q → 0 < c.boxDim → 2 * q i₀ - 2 ≤ c.boxDim) ∧
        (∃ c : GLConfig r, c.q = q ∧ 0 < c.boxDim ∧ c.boxDim = 2 * q i₀ - 2)) := by
  constructor
  · rintro ⟨j, hj⟩
    have hlt := Nat.mod_lt r (hq_pos j)
    have hpos_sum : 0 < ∑ i : Fin 3, (r % q i) * (q i - r % q i) :=
      lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (Finset.single_le_sum
        (f := fun i => (r % q i) * (q i - r % q i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    refine ⟨fun c hc => ?_, ⟨q, hq_pos, hq_sum, fun i => greedyPartition r (q i) (hq_pos i),
      fun i _ hx => greedyPartition_part_le r (q i) (hq_pos i) hx⟩, rfl, ?_, ?_⟩
    · have hcol : ∀ i : Fin 3, (r % q i) * (q i - r % q i) ≤ c.colDim i := fun i => by
        rw [GLConfig.colDim_def, hc]
        exact greedyPartition_le_columnBoxDim (hq_pos i) (c.col i) (hc ▸ c.part_le i)
      rw [Fin.sum_univ_three, GLConfig.boxDim_def]
      have := hcol 0; have := hcol 1; have := hcol 2; omega
    · rw [GLConfig.boxDim_def]
      simp only [GLConfig.colDim_def, columnBoxDim_greedyPartition]
      rw [Fin.sum_univ_three] at hpos_sum
      exact hpos_sum
    · rw [Fin.sum_univ_three, GLConfig.boxDim_def]
      simp only [GLConfig.colDim_def, columnBoxDim_greedyPartition]
  · intro hmod
    have hne : (Finset.univ.filter fun i : Fin 3 => 1 < q i).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hle : ∀ i : Fin 3, q i ≤ 1 := fun i => by
        have hnot : i ∉ Finset.univ.filter fun i : Fin 3 => 1 < q i := by rw [h]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
      have := hle 0; have := hle 1; have := hle 2; omega
    obtain ⟨i₀, hi₀_mem, hmin'⟩ := Finset.exists_min_image _ q hne
    have hi₀ : 1 < q i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hmin : ∀ i, 1 < q i → q i₀ ≤ q i := fun i hi =>
      hmin' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    let colFn : Fin 3 → Nat.Partition r := fun i =>
      if h : i = i₀ then
        nextGreedyPartition r (q i) (Nat.dvd_of_mod_eq_zero (hmod i)) (by rw [h]; omega) (by omega)
      else greedyPartition r (q i) (hq_pos i)
    have hdim : ∀ i : Fin 3, columnBoxDim r (q i) (colFn i) =
        if i = i₀ then 2 * q i₀ - 2 else 0 := fun i => by
      dsimp only [colFn]; split_ifs with h
      · subst h; exact columnBoxDim_nextGreedyPartition r (q i) _ _ (by omega)
      · rw [columnBoxDim_greedyPartition, hmod i, zero_mul]
    let c₀ : GLConfig r := ⟨q, hq_pos, hq_sum, colFn, fun i x hx => by
      dsimp only [colFn] at hx; split_ifs at hx with h
      · exact nextGreedyPartition_part_le r (q i) _ _ (by omega) hx
      · exact greedyPartition_part_le r (q i) (hq_pos i) hx⟩
    have hbox : c₀.boxDim = 2 * q i₀ - 2 := by
      rw [GLConfig.boxDim_def]; simp only [GLConfig.colDim_def, c₀, hdim]; fin_cases i₀ <;> simp
    exact ⟨i₀, hi₀, hmin,
      fun c hc hpos => hc ▸ two_mul_sub_two_le_boxDim_of_forall_mod_zero c (hc.symm ▸ hmod) hpos
        (hc.symm ▸ hmin),
      c₀, rfl, by omega, hbox⟩

/-! ### Classification of zero box dimension configurations -/

/-- An ordered $GL(r)$-configuration has box dimension zero if and only if its widths are
$(r/3, r/3, r/3)$, $(r/2, r/4, r/4)$, or $(r/2, r/3, r/6)$ (with the corresponding divisibility)
and every column is the greedy partition. -/
theorem glConfig_boxDim_eq_zero_iff {r : ℕ} (c : GLConfig r) (hord : c.IsOrdered) :
    c.boxDim = 0 ↔
      ((3 ∣ r ∧ c.q 0 = r / 3 ∧ c.q 1 = r / 3 ∧ c.q 2 = r / 3) ∨
        (4 ∣ r ∧ c.q 0 = r / 2 ∧ c.q 1 = r / 4 ∧ c.q 2 = r / 4) ∨
        (6 ∣ r ∧ c.q 0 = r / 2 ∧ c.q 1 = r / 3 ∧ c.q 2 = r / 6)) ∧
      ∀ i : Fin 3, c.col i = greedyPartition r (c.q i) (c.q_pos i) := by
  have hq0 := c.q_pos 0; have hq1 := c.q_pos 1; have hq2 := c.q_pos 2
  have hsum := c.q_sum
  obtain ⟨h10, h21⟩ := (GLConfig.isOrdered_iff c).mp hord
  constructor
  · intro hzero
    have hcol0 : ∀ i : Fin 3, c.colDim i = 0 := fun i => by have := colDim_le_boxDim c i; omega
    have hmod : ∀ i : Fin 3, r % c.q i = 0 := fun i => by
      have hle := greedyPartition_le_columnBoxDim (c.q_pos i) (c.col i) (c.part_le i)
      have hci := hcol0 i; rw [GLConfig.colDim_def] at hci
      have hlt := Nat.mod_lt r (c.q_pos i)
      rcases Nat.mul_eq_zero.mp (by omega : (r % c.q i) * (c.q i - r % c.q i) = 0) with h | h <;>
        omega
    refine ⟨?_, fun i => (columnBoxDim_eq_greedy_iff (c.q_pos i) (c.col i) (c.part_le i)).mp
      (by rw [← GLConfig.colDim_def, hcol0 i, hmod i, zero_mul])⟩
    have hm0 : (r / c.q 0) * c.q 0 = r := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hmod 0))
    have hm1 : (r / c.q 1) * c.q 1 = r := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hmod 1))
    have hm0_ge : 2 ≤ r / c.q 0 := by nlinarith
    have hm0_le : r / c.q 0 ≤ 3 := by nlinarith
    rcases (by omega : r / c.q 0 = 2 ∨ r / c.q 0 = 3) with h2 | h3
    · rw [h2] at hm0
      have hm1_ge : 3 ≤ r / c.q 1 := by nlinarith
      have hm1_le : r / c.q 1 ≤ 4 := by nlinarith
      rcases (by omega : r / c.q 1 = 3 ∨ r / c.q 1 = 4) with h31 | h41
      · rw [h31] at hm1
        exact Or.inr (Or.inr ⟨⟨c.q 2, by omega⟩, by omega, by omega, by omega⟩)
      · rw [h41] at hm1
        exact Or.inr (Or.inl ⟨⟨c.q 1, by omega⟩, by omega, by omega, by omega⟩)
    · rw [h3] at hm0
      exact Or.inl ⟨⟨c.q 0, by omega⟩, by omega, by omega, by omega⟩
  · rintro ⟨hw, hgreedy⟩
    have hmod : ∀ i : Fin 3, r % c.q i = 0 := by
      rcases hw with ⟨⟨k, hk⟩, h0, h1, h2⟩ | ⟨⟨k, hk⟩, h0, h1, h2⟩ | ⟨⟨k, hk⟩, h0, h1, h2⟩
      · intro i; fin_cases i
        · exact Nat.mod_eq_zero_of_dvd ⟨3, by simp only [Fin.zero_eta, h0]; omega⟩
        · exact Nat.mod_eq_zero_of_dvd ⟨3, by simp only [Fin.mk_one, h1]; omega⟩
        · exact Nat.mod_eq_zero_of_dvd ⟨3, by simp only [Fin.reduceFinMk, h2]; omega⟩
      · intro i; fin_cases i
        · exact Nat.mod_eq_zero_of_dvd ⟨2, by simp only [Fin.zero_eta, h0]; omega⟩
        · exact Nat.mod_eq_zero_of_dvd ⟨4, by simp only [Fin.mk_one, h1]; omega⟩
        · exact Nat.mod_eq_zero_of_dvd ⟨4, by simp only [Fin.reduceFinMk, h2]; omega⟩
      · intro i; fin_cases i
        · exact Nat.mod_eq_zero_of_dvd ⟨2, by simp only [Fin.zero_eta, h0]; omega⟩
        · exact Nat.mod_eq_zero_of_dvd ⟨3, by simp only [Fin.mk_one, h1]; omega⟩
        · exact Nat.mod_eq_zero_of_dvd ⟨6, by simp only [Fin.reduceFinMk, h2]; omega⟩
    rw [GLConfig.boxDim_def]
    simp only [GLConfig.colDim_def, hgreedy, columnBoxDim_greedyPartition, hmod, zero_mul, add_zero]

/-! ### General linear rank bound $r \le 3 \Delta + 6$ -/

private theorem abs_nearRem_mul_sub_le_boxDim {r : ℕ} (c : GLConfig r) (i : Fin 3) :
    |nearRem r (c.q i)| * ((c.q i : ℤ) - |nearRem r (c.q i)|) ≤ (c.boxDim : ℤ) := by
  have hcol := abs_nearRem_mul_sub_le_columnBoxDim (c.q_pos i) (c.col i) (c.part_le i)
  have hcast : (c.colDim i : ℤ) ≤ (c.boxDim : ℤ) := by exact_mod_cast colDim_le_boxDim c i
  rw [GLConfig.colDim_def] at hcast
  exact hcol.trans hcast

private theorem abs_nearRem_mul_q_le_two_boxDim {r : ℕ} (c : GLConfig r) (i : Fin 3) :
    |nearRem r (c.q i)| * (c.q i : ℤ) ≤ 2 * (c.boxDim : ℤ) := by
  have h1 := abs_nearRem_mul_sub_le_boxDim c i
  have h2 := two_mul_abs_nearRem_le (r := r) (c.q_pos i)
  have hnn : 0 ≤ |nearRem r (c.q i)| := abs_nonneg _
  nlinarith

private theorem ordered_two_mul_q0_eq {r : ℕ} (c : GLConfig r) (hord : c.IsOrdered)
    (hpos : 0 < c.boxDim) (hle : 3 * c.boxDim + 6 ≤ r) : 2 * c.q 0 = r := by
  obtain ⟨h10, h21⟩ := (GLConfig.isOrdered_iff c).mp hord
  have hq0 := c.q_pos 0; have hq1 := c.q_pos 1; have hq2 := c.q_pos 2; have hsum := c.q_sum
  have heven : c.boxDim % 2 = 0 := Nat.even_iff.mp c.even_boxDim
  have hle_z : 3 * (c.boxDim : ℤ) + 6 ≤ (r : ℤ) := by exact_mod_cast hle
  set n₁ := nearQuot r (c.q 0)
  set c₁ := nearRem r (c.q 0)
  have hdec₁ : (n₁ : ℤ) * (c.q 0 : ℤ) + c₁ = (r : ℤ) := nearQuot_mul_add_nearRem r (c.q 0)
  have hb₁ : -(c.q 0 : ℤ) < 2 * c₁ ∧ 2 * c₁ ≤ (c.q 0 : ℤ) := nearRem_bounds (r := r) hq0
  have hΔ₁_sub : |c₁| * ((c.q 0 : ℤ) - |c₁|) ≤ (c.boxDim : ℤ) := abs_nearRem_mul_sub_le_boxDim c 0
  have hΔ₁_q : |c₁| * (c.q 0 : ℤ) ≤ 2 * (c.boxDim : ℤ) := abs_nearRem_mul_q_le_two_boxDim c 0
  have hn₁_cases : n₁ = 2 ∨ n₁ = 3 := by
    by_contra h
    rcases (by omega : n₁ = 0 ∨ n₁ = 1 ∨ 4 ≤ n₁) with h0 | h1 | h4
    · rw [h0, Nat.cast_zero, zero_mul, zero_add] at hdec₁; omega
    · rw [h1, Nat.cast_one, one_mul] at hdec₁
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ c₁)] at hΔ₁_q
      have : 2 * (r : ℤ) ≤ 3 * (c.q 0 : ℤ) := by omega
      nlinarith
    · have : (4 : ℤ) ≤ (n₁ : ℤ) := by exact_mod_cast h4
      have : (r : ℤ) ≤ 3 * (c.q 0 : ℤ) := by omega
      nlinarith
  rcases hn₁_cases with h2 | h3
  · rw [h2] at hdec₁
    have h2r : 2 * (r : ℤ) ≤ 5 * (c.q 0 : ℤ) := by omega
    rcases (by omega : c₁ ≤ -2 ∨ c₁ = -1 ∨ c₁ = 0 ∨ c₁ = 1 ∨ 2 ≤ c₁) with
        hc | hc | hc | hc | hc
    · rw [abs_of_neg (by omega)] at hΔ₁_q; nlinarith
    · rw [abs_of_neg (by omega : c₁ < 0), hc] at hΔ₁_sub; rw [hc] at hdec₁; omega
    · omega
    · rw [abs_of_pos (by omega : 0 < c₁), hc] at hΔ₁_sub; rw [hc] at hdec₁; omega
    · rw [abs_of_pos (by omega)] at hΔ₁_q; nlinarith
  · exfalso
    rw [h3] at hdec₁
    have h3q : (r : ℤ) ≤ 3 * (c.q 0 : ℤ) := by omega
    rw [abs_of_nonpos (by omega : c₁ ≤ 0)] at hΔ₁_sub hΔ₁_q
    rcases (by omega : c₁ ≤ -3 ∨ c₁ = -2 ∨ c₁ = -1 ∨ c₁ = 0) with hc | hc | hc | hc
    · nlinarith
    · rw [hc] at hdec₁ hΔ₁_sub; omega
    · rw [hc] at hdec₁ hΔ₁_sub; omega
    · rw [hc, add_zero] at hdec₁
      have hmod : ∀ i : Fin 3, r % c.q i = 0 := fun i => by
        fin_cases i <;> exact Nat.mod_eq_zero_of_dvd ⟨3, by simp; omega⟩
      have hlb := two_mul_sub_two_le_boxDim_of_forall_mod_zero c hmod hpos (i₀ := 0)
        (fun i _ => by fin_cases i <;> simp <;> omega)
      omega

private theorem ordered_three_mul_q1_eq {r : ℕ} (c : GLConfig r) (hord : c.IsOrdered)
    (hpos : 0 < c.boxDim) (hle : 3 * c.boxDim + 6 ≤ r) (h2q0 : 2 * c.q 0 = r) :
    3 * c.q 1 = r := by
  obtain ⟨h10, h21⟩ := (GLConfig.isOrdered_iff c).mp hord
  have hq0 := c.q_pos 0; have hq1 := c.q_pos 1; have hq2 := c.q_pos 2; have hsum := c.q_sum
  have heven : c.boxDim % 2 = 0 := Nat.even_iff.mp c.even_boxDim
  have hle_z : 3 * (c.boxDim : ℤ) + 6 ≤ (r : ℤ) := by exact_mod_cast hle
  set n₂ := nearQuot r (c.q 1)
  set c₂ := nearRem r (c.q 1)
  have hdec₂ : (n₂ : ℤ) * (c.q 1 : ℤ) + c₂ = (r : ℤ) := nearQuot_mul_add_nearRem r (c.q 1)
  have hb₂ : -(c.q 1 : ℤ) < 2 * c₂ ∧ 2 * c₂ ≤ (c.q 1 : ℤ) := nearRem_bounds (r := r) hq1
  have hΔ₂_sub : |c₂| * ((c.q 1 : ℤ) - |c₂|) ≤ (c.boxDim : ℤ) := abs_nearRem_mul_sub_le_boxDim c 1
  have hΔ₂_q : |c₂| * (c.q 1 : ℤ) ≤ 2 * (c.boxDim : ℤ) := abs_nearRem_mul_q_le_two_boxDim c 1
  have hn₂_cases : n₂ = 3 ∨ n₂ = 4 := by
    by_contra h
    rcases (by omega : n₂ = 0 ∨ n₂ = 1 ∨ n₂ = 2 ∨ 5 ≤ n₂) with h0 | h1 | h2 | h5
    · rw [h0, Nat.cast_zero, zero_mul, zero_add] at hdec₂; omega
    · rw [h1, Nat.cast_one, one_mul] at hdec₂; omega
    · rw [h2] at hdec₂
      have : 2 ≤ c₂ := by omega
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ c₂)] at hΔ₂_q
      have : 2 * (r : ℤ) ≤ 5 * (c.q 1 : ℤ) := by omega
      nlinarith
    · have : (5 : ℤ) ≤ (n₂ : ℤ) := by exact_mod_cast h5
      have : (r : ℤ) ≤ 4 * (c.q 1 : ℤ) := by omega
      nlinarith
  rcases hn₂_cases with h3 | h4
  · rw [h3] at hdec₂
    have h2r : 2 * (r : ℤ) ≤ 7 * (c.q 1 : ℤ) := by omega
    rcases (by omega : c₂ ≤ -3 ∨ c₂ = -2 ∨ c₂ = -1 ∨ c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2 ∨ 3 ≤ c₂) with
        hc | hc | hc | hc | hc | hc | hc
    · rw [abs_of_neg (by omega)] at hΔ₂_q; nlinarith
    · rw [abs_of_neg (by omega : c₂ < 0), hc] at hΔ₂_sub; rw [hc] at hdec₂; omega
    · rw [abs_of_neg (by omega : c₂ < 0), hc] at hΔ₂_sub; rw [hc] at hdec₂; omega
    · omega
    · rw [abs_of_pos (by omega : 0 < c₂), hc] at hΔ₂_sub; rw [hc] at hdec₂; omega
    · rw [abs_of_pos (by omega : 0 < c₂), hc] at hΔ₂_sub; rw [hc] at hdec₂ hb₂; omega
    · rw [abs_of_pos (by omega)] at hΔ₂_q; nlinarith
  · exfalso
    rw [h4] at hdec₂
    have h4q : (r : ℤ) ≤ 4 * (c.q 1 : ℤ) := by omega
    rw [abs_of_nonpos (by omega : c₂ ≤ 0)] at hΔ₂_sub hΔ₂_q
    rcases (by omega : c₂ ≤ -3 ∨ c₂ = -2 ∨ c₂ = -1 ∨ c₂ = 0) with hc | hc | hc | hc
    · nlinarith
    · rw [hc] at hdec₂ hΔ₂_sub; omega
    · rw [hc] at hdec₂; omega
    · rw [hc, add_zero] at hdec₂
      have hmod : ∀ i : Fin 3, r % c.q i = 0 := fun i => by
        fin_cases i
        · exact Nat.mod_eq_zero_of_dvd ⟨2, by simp; omega⟩
        · exact Nat.mod_eq_zero_of_dvd ⟨4, by simp; omega⟩
        · exact Nat.mod_eq_zero_of_dvd ⟨4, by simp; omega⟩
      have hlb := two_mul_sub_two_le_boxDim_of_forall_mod_zero c hmod hpos (i₀ := 2)
        (fun i _ => by fin_cases i <;> simp <;> omega)
      omega

private theorem ordered_rank_ge_imp_eq {r : ℕ} (c : GLConfig r) (hord : c.IsOrdered)
    (hpos : 0 < c.boxDim) (hle : 3 * c.boxDim + 6 ≤ r) :
    r = 3 * c.boxDim + 6 ∧ 6 ∣ r ∧ 12 ≤ r ∧
      c.q 0 = r / 2 ∧ c.q 1 = r / 3 ∧ c.q 2 = r / 6 ∧
      (c.col 0).parts = Multiset.replicate 2 (r / 2) ∧
      (c.col 1).parts = Multiset.replicate 3 (r / 3) ∧
      (c.col 2).parts = Multiset.replicate 5 (r / 6) + {r / 6 - 1, 1} := by
  have h2q0 := ordered_two_mul_q0_eq c hord hpos hle
  have h3q1 := ordered_three_mul_q1_eq c hord hpos hle h2q0
  have hq0 := c.q_pos 0; have hq1 := c.q_pos 1; have hq2 := c.q_pos 2; have hsum := c.q_sum
  have heven : c.boxDim % 2 = 0 := Nat.even_iff.mp c.even_boxDim
  have hr12 : 12 ≤ r := by omega
  have hmod : ∀ i : Fin 3, r % c.q i = 0 := fun i => by
    fin_cases i
    · exact Nat.mod_eq_zero_of_dvd ⟨2, by simp; omega⟩
    · exact Nat.mod_eq_zero_of_dvd ⟨3, by simp; omega⟩
    · exact Nat.mod_eq_zero_of_dvd ⟨6, by simp; omega⟩
  have hlb := two_mul_sub_two_le_boxDim_of_forall_mod_zero c hmod hpos (i₀ := 2)
    (fun i _ => by fin_cases i <;> simp <;> omega)
  have hΔ_eq : c.boxDim = 2 * c.q 2 - 2 := by omega
  have hcol_greedy : ∀ i : Fin 3, i ≠ 2 → c.col i = greedyPartition r (c.q i) (c.q_pos i) := by
    intro i hi; by_contra hne
    have hqi : 2 * c.q 2 < 2 * c.q i := by fin_cases i <;> simp_all <;> omega
    have hb := two_mul_sub_two_le_columnBoxDim_of_ne_greedy (Nat.dvd_of_mod_eq_zero (hmod i))
      (by omega) (by omega) (c.col i) (c.part_le i) hne
    have hle_box := colDim_le_boxDim c i; rw [GLConfig.colDim_def] at hle_box; omega
  have hcol0 := hcol_greedy 0 (by decide)
  have hcol1 := hcol_greedy 1 (by decide)
  have hcd0 : c.colDim 0 = 0 := by
    rw [GLConfig.colDim_def, hcol0, columnBoxDim_greedyPartition, hmod 0, zero_mul]
  have hcd1 : c.colDim 1 = 0 := by
    rw [GLConfig.colDim_def, hcol1, columnBoxDim_greedyPartition, hmod 1, zero_mul]
  have hcd2 : c.colDim 2 = 2 * c.q 2 - 2 := by rw [GLConfig.boxDim_def, hcd0, hcd1] at hΔ_eq; omega
  have hcol2_ne : c.col 2 ≠ greedyPartition r (c.q 2) hq2 := fun heq => by
    rw [GLConfig.colDim_def, heq, columnBoxDim_greedyPartition, hmod 2, zero_mul] at hcd2; omega
  have hcol2 := (columnBoxDim_eq_nextGreedy_iff (Nat.dvd_of_mod_eq_zero (hmod 2)) (by omega)
    (by omega) (c.col 2) (c.part_le 2) hcol2_ne).mp (by rw [← GLConfig.colDim_def]; exact hcd2)
  have hq0_eq : c.q 0 = r / 2 := by omega
  have hq1_eq : c.q 1 = r / 3 := by omega
  have hq2_eq : c.q 2 = r / 6 := by omega
  refine ⟨by omega, ⟨c.q 2, by omega⟩, hr12, hq0_eq, hq1_eq, hq2_eq, ?_, ?_, ?_⟩
  · rw [hcol0, greedyPartition_parts_of_dvd hq0 (Nat.dvd_of_mod_eq_zero (hmod 0)), hq0_eq,
      div_div_eq_of_mul (by omega) (by omega)]
  · rw [hcol1, greedyPartition_parts_of_dvd hq1 (Nat.dvd_of_mod_eq_zero (hmod 1)), hq1_eq,
      div_div_eq_of_mul (by omega) (by omega)]
  · rw [hcol2, nextGreedyPartition_parts, hq2_eq, div_div_eq_of_mul (by omega) (by omega)]

/-- Any $GL(r)$-configuration of positive box dimension satisfies $r \le 3 \Delta + 6$. -/
theorem glConfig_rank_le_of_boxDim_pos {r : ℕ} (c : GLConfig r) (hpos : 0 < c.boxDim) :
    r ≤ 3 * c.boxDim + 6 := by
  obtain ⟨σ, hord⟩ := c.exists_perm_isOrdered
  set c' := c.permute σ
  have hdim : c'.boxDim = c.boxDim := c.permute_boxDim σ
  rw [← hdim] at hpos ⊢
  by_contra hlt
  have heq := (ordered_rank_ge_imp_eq c' hord hpos (by omega)).1
  omega

/-- Equality characterization in the general linear rank bound: an ordered $GL(r)$-configuration
with positive box dimension attains $r = 3 \Delta + 6$ if and only if $6 \mid r$, $r \ge 12$,
the column widths are $(r/2, r/3, r/6)$, and the three columns are $(r/2, r/2)$,
$(r/3, r/3, r/3)$, and $(r/6, r/6, r/6, r/6, r/6, r/6 - 1, 1)$. -/
theorem glConfig_rank_eq_iff {r : ℕ} (c : GLConfig r) (hord : c.IsOrdered)
    (hpos : 0 < c.boxDim) :
    r = 3 * c.boxDim + 6 ↔
      6 ∣ r ∧ 12 ≤ r ∧
      c.q 0 = r / 2 ∧ c.q 1 = r / 3 ∧ c.q 2 = r / 6 ∧
      (c.col 0).parts = Multiset.replicate 2 (r / 2) ∧
      (c.col 1).parts = Multiset.replicate 3 (r / 3) ∧
      (c.col 2).parts = Multiset.replicate 5 (r / 6) + {r / 6 - 1, 1} := by
  refine ⟨fun heq => (ordered_rank_ge_imp_eq c hord hpos heq.ge).2, ?_⟩
  rintro ⟨⟨k, hk⟩, hr12, hq0, hq1, hq2, hp0, hp1, hp2⟩
  have hd0 : c.colDim 0 = 0 := by
    rw [GLConfig.colDim_def, columnBoxDim_eq_sum_mul_sub _ (c.part_le 0), hp0, hq0]; simp
  have hd1 : c.colDim 1 = 0 := by
    rw [GLConfig.colDim_def, columnBoxDim_eq_sum_mul_sub _ (c.part_le 1), hp1, hq1]; simp
  have hd2 : c.colDim 2 = 2 * k - 2 := by
    rw [GLConfig.colDim_def, columnBoxDim_eq_sum_mul_sub _ (c.part_le 2), hp2, hq2,
      Multiset.map_add, Multiset.sum_add]
    simp only [Multiset.map_replicate, Nat.sub_self, mul_zero, Multiset.sum_replicate, smul_eq_mul,
      zero_add, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    rw [show r / 6 = k by omega, show k - (k - 1) = 1 by omega]; omega
  rw [GLConfig.boxDim_def, hd0, hd1, hd2]
  omega

/-- For every positive even integer $\Delta$, there exists an ordered
$GL(3 \Delta + 6)$-configuration realizing the sharp bound with box dimension $\Delta$. -/
theorem exists_glConfig_rank_eq {Δ : ℕ} (heven : Even Δ) (hpos : 0 < Δ) :
    ∃ c : GLConfig (3 * Δ + 6), c.IsOrdered ∧ c.boxDim = Δ := by
  obtain ⟨t, ht⟩ := heven
  let m := t + 1
  let q : Fin 3 → ℕ := ![3 * m, 2 * m, m]
  let col : Fin 3 → Nat.Partition (3 * Δ + 6) :=
    ![greedyPartition (3 * Δ + 6) (3 * m) (by omega),
      greedyPartition (3 * Δ + 6) (2 * m) (by omega),
      nextGreedyPartition (3 * Δ + 6) m ⟨6, by omega⟩ (by omega) (by omega)]
  refine ⟨⟨q, fun i => by fin_cases i <;> simp [q] <;> omega, by simp [q]; omega, col,
    fun i x hx => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, q, col, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hx ⊢
      · exact greedyPartition_part_le _ _ _ hx
      · exact greedyPartition_part_le _ _ _ hx
      · exact nextGreedyPartition_part_le _ _ _ _ _ hx⟩,
    (GLConfig.isOrdered_iff _).mpr ⟨by simp [q]; omega, by simp [q]; omega⟩, ?_⟩
  rw [GLConfig.boxDim_def]
  simp only [GLConfig.colDim_def, q, col, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, columnBoxDim_greedyPartition,
    columnBoxDim_nextGreedyPartition]
  rw [Nat.mod_eq_zero_of_dvd ⟨2, by omega⟩, Nat.mod_eq_zero_of_dvd ⟨3, by omega⟩]
  omega

/-! ### Worked rank-10 example -/

/-- Explicit rank-10 $GL(10)$-configuration with widths $(5, 3, 2)$ and columns $(5, 5)$,
$(3, 3, 3, 1)$, and $(2, 2, 2, 2, 1, 1)$. -/
def ex_gl_dim : GLConfig 10 where
  q := ![5, 3, 2]
  q_pos := by intro i; fin_cases i <;> decide
  q_sum := by decide
  col :=
    ![⟨{5, 5}, by intro x hx; simp at hx; omega, by decide⟩,
      ⟨{3, 3, 3, 1}, by intro x hx; simp at hx; omega, by decide⟩,
      ⟨{2, 2, 2, 2, 1, 1}, by intro x hx; simp at hx; omega, by decide⟩]
  part_le := by intro i x hx; fin_cases i <;> simp at hx ⊢ <;> omega

/-- The column widths of `ex_gl_dim` are `(5, 3, 2)`. -/
theorem ex_gl_dim_q : ex_gl_dim.q = ![5, 3, 2] := (rfl)

/-- The column partitions of `ex_gl_dim` are `(5, 5)`, `(3, 3, 3, 1)`, and `(2, 2, 2, 2, 1, 1)`. -/
theorem ex_gl_dim_parts :
    (ex_gl_dim.col 0).parts = {5, 5} ∧
    (ex_gl_dim.col 1).parts = {3, 3, 3, 1} ∧
    (ex_gl_dim.col 2).parts = {2, 2, 2, 2, 1, 1} :=
  ⟨(rfl), (rfl), (rfl)⟩

/-- `ex_gl_dim` is ordered ($5 \ge 3 \ge 2$). -/
theorem ex_gl_dim_isOrdered : ex_gl_dim.IsOrdered := by
  rw [GLConfig.isOrdered_iff]; decide

/-- The three column box dimensions of `ex_gl_dim` are $0$, $2$, and $2$. -/
theorem ex_gl_dim_colDim :
    ex_gl_dim.colDim 0 = 0 ∧ ex_gl_dim.colDim 1 = 2 ∧ ex_gl_dim.colDim 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [GLConfig.colDim_def, columnBoxDim_def, sumSqParts_def, ex_gl_dim]

/-- The total box dimension of `ex_gl_dim` is $4$. -/
theorem ex_gl_dim_boxDim : ex_gl_dim.boxDim = 4 := by
  rw [GLConfig.boxDim_def]
  have ⟨h0, h1, h2⟩ := ex_gl_dim_colDim
  omega

end Papers.arxiv_2602_16877
