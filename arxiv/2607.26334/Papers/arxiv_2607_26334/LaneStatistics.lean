module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley and Doron Zeilberger,
"The Combinatorics of Multi-Lane Merging", arXiv:2607.26334 (v1),
https://arxiv.org/abs/2607.26334.
Original paper copyright (c) 2026 Aurora Hiveley and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2607_26334/README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2607_26334.Bijection

/-!
# Lane Length Statistics, OEIS Identities, and Tabulated Moments

This module formalizes Section 6 (`\label{sec:stats}`, `main.tex:569-620`) of Aurora Hiveley and
Doron Zeilberger, *"The Combinatorics of Multi-Lane Merging"*, `arXiv:2607.26334v1`.

For `k` lanes and `n` arriving cars, `laneLengthSum k n i` sums `arrivalEndState A i` over all `k^n`
arrival sequences `A : Fin n → Fin k`, and `expectedLaneLength k n i` divides by `k^n` in `ℚ`.
Using the closed-form Theorem 1 and majority-voting equivalence, we prove:

1. **Fullest-box / OEIS A265080 identity (`main.tex:574-575`)**: the summed length of the rightmost
   lane equals `∑ V : VotingSeq n k, Finset.univ.sup (voteCounts V)`, the total number of balls in
   the fullest box across all `k^n` outcomes of throwing `n` balls into `k` boxes.
2. **Conservation across lanes (`main.tex:590`)**: `∑ i, laneLengthSum k n i = n * k ^ n` (so for
   `k = 2`, the left-lane sum is `n * 2 ^ n - laneLengthSum 2 n 0`).
3. **Leftmost-lane / OEIS A019538 identities and divergence (`main.tex:592-593`)**: whenever
   `n < 2 * k` (in particular for the first `k` entries `1 ≤ n ≤ k` of each row in Table 3), the
   leftmost-lane sum equals the number of surjective maps `Fin n → Fin k` (ordered set partitions of
   `n` into `k` nonempty parts, OEIS A019538; `= 0` for `n < k` and `= k!` for `n = k`), whereas at
   `k = 2, n = 4` (`n = 2 * k`) the sequences diverge (`20 ≠ 14`).
4. **Fast partition-sum reduction and complete verification of Tables 1–3**: we reduce
   `laneLengthSum k n i` to summing `x_i * F(x_1, ..., x_k)` over weakly decreasing `k`-tuples of
   sum `n` (`≤ 18` partitions for `k ≤ 5, n ≤ 8`), verifying the Bardenova et al. OEIS A230137 row
   (`n = 0..14`) and every entry of Table 1, Table 2, and
   Table 3.

## Main declarations

- `Papers.arxiv_2607_26334.laneLengthSum`, `Papers.arxiv_2607_26334.expectedLaneLength`: total
  and expected length of lane `i` across all `k`-lane arrival sequences of length `n`.
- `Papers.arxiv_2607_26334.laneLengthSum_eq_votingSum`,
  `Papers.arxiv_2607_26334.sum_laneLengthSum`,
  `Papers.arxiv_2607_26334.sum_expectedLaneLength`: voting reformulation and total-car
  conservation.
- `Papers.arxiv_2607_26334.laneLengthSum_rightmost_eq_sum_sup_voteCounts`: OEIS A265080
  fullest-box identity (`main.tex:574-575`).
- `Papers.arxiv_2607_26334.laneLengthSum_leftmost_eq_card_surjective`,
  `Papers.arxiv_2607_26334.laneLengthSum_leftmost_eq_zero_of_lt`,
  `Papers.arxiv_2607_26334.laneLengthSum_leftmost_self`,
  `Papers.arxiv_2607_26334.laneLengthSum_leftmost_ne_card_surjective_witness`: OEIS A019538
  leftmost-lane agreement for `n ≤ k` (and `n < 2 * k`) and divergence for `n > k`
  (`main.tex:592-593`).
- `Papers.arxiv_2607_26334.antitoneLists`, `Papers.arxiv_2607_26334.closedFormList`,
  `Papers.arxiv_2607_26334.laneLengthSumEval`, `Papers.arxiv_2607_26334.laneLengthSum_eq_eval`:
  exact partition-sum reduction via `closedForm`.
- `Papers.arxiv_2607_26334.oeis_A230137_initial`, `Papers.arxiv_2607_26334.table1_rightLaneSum`,
  `Papers.arxiv_2607_26334.table2_secondLaneSum`,
  `Papers.arxiv_2607_26334.table3_leftmostLaneSum`: verified tables (`main.tex:572, 576-619`).

## Source correspondence

Source file: `main.tex` (`arXiv:2607.26334v1`)

- OEIS A230137 sequence (`main.tex:571-572`): `Papers.arxiv_2607_26334.oeis_A230137_initial`.
- OEIS A265080 fullest-box comment (`main.tex:574-575`):
  `Papers.arxiv_2607_26334.laneLengthSum_rightmost_eq_sum_sup_voteCounts`.
- Table 1 (`\label{tab:RKn}`, `main.tex:576-588`):
  `Papers.arxiv_2607_26334.table1_rightLaneSum`.
- Conservation across lanes (`main.tex:590`): `Papers.arxiv_2607_26334.sum_laneLengthSum`,
  `Papers.arxiv_2607_26334.laneLengthSum_two_lanes_add`.
- OEIS A019538 leftmost-lane agreement and divergence (`main.tex:592-593`):
  `Papers.arxiv_2607_26334.laneLengthSum_leftmost_eq_card_surjective`,
  `Papers.arxiv_2607_26334.laneLengthSum_leftmost_ne_card_surjective_witness`.
- Table 2 (`\label{tab:2Kn}`, `main.tex:594-606`):
  `Papers.arxiv_2607_26334.table2_secondLaneSum`.
- Table 3 (`\label{tab:LastKn}`, `main.tex:607-619`):
  `Papers.arxiv_2607_26334.table3_leftmostLaneSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_26334

/-! ### Summed and Expected Lane Lengths -/

/-- Total length of lane `i` summed across all `k^n` `k`-lane arrival sequences of length `n`
(the numerator of the expected length of lane `i`, `main.tex:571-619`). -/
def laneLengthSum (k n : ℕ) (i : Fin k) : ℕ :=
  ∑ A : ArrivalSeq n k, arrivalEndState A i

theorem laneLengthSum_def (k n : ℕ) (i : Fin k) :
    laneLengthSum k n i = ∑ A : ArrivalSeq n k, arrivalEndState A i :=
  rfl

@[simp]
theorem laneLengthSum_zero_cars (k : ℕ) (i : Fin k) :
    laneLengthSum k 0 i = 0 := by
  simp only [laneLengthSum, arrivalEndState_zero, Finset.sum_const_zero]

/-- Expected length of lane `i` under the uniform distribution on `k`-lane arrival sequences of
length `n` (`main.tex:571, 590`). -/
def expectedLaneLength (k n : ℕ) (i : Fin k) : ℚ :=
  (laneLengthSum k n i : ℚ) / (k : ℚ) ^ n

@[simp]
theorem expectedLaneLength_zero_cars (k : ℕ) (i : Fin k) :
    expectedLaneLength k 0 i = 0 := by
  simp only [expectedLaneLength, laneLengthSum_zero_cars, Nat.cast_zero, pow_zero, div_one]

/-- Reformulation of `laneLengthSum k n i` via `k`-candidate majority voting sequences: the summed
length of lane `i` equals the summed popularity-sorted vote count of rank `i`. -/
theorem laneLengthSum_eq_votingSum (k n : ℕ) (i : Fin k) :
    laneLengthSum k n i = ∑ V : VotingSeq n k, votingEndState V i := by
  rw [laneLengthSum_def, ← (multiLaneEquiv n k).sum_comp (fun V ↦ votingEndState V i)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [votingEndState_multiLaneEquiv]

/-- **Total-Car Conservation (`main.tex:590`)**: summing `laneLengthSum k n i` over all `k` lanes
yields `n * k ^ n`. -/
theorem sum_laneLengthSum {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∑ i : Fin k, laneLengthSum k n i = n * k ^ n := by
  simp only [laneLengthSum_def]
  rw [Finset.sum_comm]
  have hrow : ∀ A : ArrivalSeq n k, ∑ i : Fin k, arrivalEndState A i = n :=
    fun _ ↦ sum_arrivalEndState hk
  rw [Finset.sum_congr rfl fun A _ ↦ hrow A, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- For `k = 2` lanes, the right-lane and left-lane sums add to `n * 2 ^ n` (`main.tex:590`). -/
theorem laneLengthSum_two_lanes_add (n : ℕ) :
    laneLengthSum 2 n 0 + laneLengthSum 2 n 1 = n * 2 ^ n := by
  have h := sum_laneLengthSum (by decide : 0 < 2) n
  rw [Fin.sum_univ_two] at h
  exact h

/-- Expected lane lengths sum to `n` across all `k > 0` lanes. -/
theorem sum_expectedLaneLength {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∑ i : Fin k, expectedLaneLength k n i = (n : ℚ) := by
  simp only [expectedLaneLength, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_laneLengthSum hk, Nat.cast_mul, Nat.cast_pow]
  have hk_ne : ((k : ℚ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk))
  exact mul_inv_cancel_right₀ hk_ne (n : ℚ)

/-! ### OEIS A265080 Fullest-Box Identity (`main.tex:574-575`) -/

/-- The top coordinate of `sortCountsDesc c` equals the maximum entry `Finset.univ.sup c`. -/
theorem sortCountsDesc_zero_eq_sup {k : ℕ} (hk : 0 < k) (c : Fin k → ℕ) :
    sortCountsDesc c ⟨0, hk⟩ = Finset.univ.sup c := by
  apply le_antisymm
  · have hmem : sortCountsDesc c ⟨0, hk⟩ ∈ (List.ofFn c : Multiset ℕ) := by
      rw [← coe_ofFn_sortCountsDesc c, Multiset.mem_coe]
      exact List.mem_ofFn.mpr ⟨⟨0, hk⟩, rfl⟩
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem) with ⟨d, hd⟩
    rw [← hd]
    exact Finset.le_sup (f := c) (Finset.mem_univ d)
  · refine Finset.sup_le fun d _ ↦ ?_
    have hmem : c d ∈ (List.ofFn (sortCountsDesc c) : Multiset ℕ) := by
      rw [coe_ofFn_sortCountsDesc c, Multiset.mem_coe]
      exact List.mem_ofFn.mpr ⟨d, rfl⟩
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem) with ⟨j, hj⟩
    rw [← hj]
    exact sortCountsDesc_antitone c (Fin.le_def.mpr (Nat.zero_le j.val))

/-- **OEIS A265080 Fullest-Box Identity (`main.tex:574-575`)**: for `0 < k`, the summed length of
the rightmost lane across all `k`-lane arrival sequences of length `n` equals the sum over all
`V : Fin n → Fin k` of `Finset.univ.sup (voteCounts V)` (total balls in the fullest box across all
outcomes of throwing `n` balls into `k` boxes). -/
theorem laneLengthSum_rightmost_eq_sum_sup_voteCounts {k : ℕ} (hk : 0 < k) (n : ℕ) :
    laneLengthSum k n ⟨0, hk⟩ = ∑ V : VotingSeq n k, Finset.univ.sup (voteCounts V) := by
  rw [laneLengthSum_eq_votingSum]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [votingEndState_def, sortCountsDesc_zero_eq_sup hk]

/-! ### OEIS A019538 Leftmost-Lane Identities and Divergence (`main.tex:592-593`) -/

/-- The bottom coordinate of `sortCountsDesc c` is positive iff every entry of `c` is positive. -/
theorem pos_sortCountsDesc_last_iff {k : ℕ} (hk : 0 < k) (c : Fin k → ℕ) :
    0 < sortCountsDesc c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ↔ ∀ d : Fin k, 0 < c d := by
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  constructor
  · intro hpos d
    have hmem : c d ∈ (List.ofFn (sortCountsDesc c) : Multiset ℕ) := by
      rw [coe_ofFn_sortCountsDesc c, Multiset.mem_coe]
      exact List.mem_ofFn.mpr ⟨d, rfl⟩
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem) with ⟨j, hj⟩
    have hj_le : j ≤ lastIdx := Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)
    exact hpos.trans_le ((sortCountsDesc_antitone c hj_le).trans_eq hj)
  · intro hall
    have hmem : sortCountsDesc c lastIdx ∈ (List.ofFn c : Multiset ℕ) := by
      rw [← coe_ofFn_sortCountsDesc c, Multiset.mem_coe]
      exact List.mem_ofFn.mpr ⟨lastIdx, rfl⟩
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem) with ⟨d, hd⟩
    exact hd ▸ hall d

/-- A voting sequence `V : Fin n → Fin k` is surjective iff every candidate receives at least one
vote (`0 < voteCounts V d`). -/
theorem surjective_iff_forall_voteCounts_pos {n k : ℕ} (V : Fin n → Fin k) :
    Function.Surjective V ↔ ∀ d : Fin k, 0 < voteCounts V d := by
  constructor
  · intro hsurj d
    obtain ⟨t, rfl⟩ := hsurj d
    rw [voteCounts_eq_card_filter]
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
  · intro hpos d
    have hc : 0 < (Finset.univ.filter fun t : Fin n ↦ V t = d).card := by
      rw [← voteCounts_eq_card_filter]
      exact hpos d
    rcases Finset.card_pos.mp hc with ⟨t, ht⟩
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩

/-- **OEIS A019538 Leftmost-Lane Agreement (`main.tex:592-593`)**: whenever `0 < k` and `n < 2 * k`
(in particular for all `1 ≤ n ≤ k`, i.e., the first `k` entries in row `k` of Table 3), the summed
length of the leftmost lane equals the number of surjective functions `Fin n → Fin k` (ordered set
partitions of `n` into `k` nonempty parts). -/
theorem laneLengthSum_leftmost_eq_card_surjective {k : ℕ} (hk : 0 < k) {n : ℕ} (hn : n < 2 * k)
    [DecidablePred fun f : Fin n → Fin k ↦ Function.Surjective f] :
    laneLengthSum k n ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ =
      (Finset.univ.filter fun f : Fin n → Fin k ↦ Function.Surjective f).card := by
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  rw [laneLengthSum_eq_votingSum]
  have hterm :
      ∀ V : VotingSeq n k,
        votingEndState V lastIdx = if Function.Surjective V then 1 else 0 := by
    intro V
    have hle1 : votingEndState V lastIdx ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ votingEndState V lastIdx := Nat.lt_of_not_ge hgt
      have hall2 : ∀ j : Fin k, 2 ≤ votingEndState V j := fun j ↦
        hge2.trans (votingEndState_antitone V (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)))
      have hsum_ge : 2 * k ≤ ∑ j : Fin k, votingEndState V j := by
        have hc : ∑ _ : Fin k, 2 = 2 * k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        rw [← hc]
        exact Finset.sum_le_sum fun j _ ↦ hall2 j
      have hsum_eq : ∑ j : Fin k, votingEndState V j = n := by
        rw [votingEndState_def, sum_sortCountsDesc, voteCounts_def, sum_voteCountsAt_uncond,
          Fin.val_last]
      omega
    have hpos_iff : 0 < votingEndState V lastIdx ↔ Function.Surjective V := by
      rw [votingEndState_def, pos_sortCountsDesc_last_iff hk, surjective_iff_forall_voteCounts_pos]
    by_cases hsurj : Function.Surjective V
    · have hpos : 0 < votingEndState V lastIdx := hpos_iff.mpr hsurj
      rw [ite_eq_left hsurj]
      omega
    · have hnp : ¬ 0 < votingEndState V lastIdx := fun hp ↦ hsurj (hpos_iff.mp hp)
      rw [ite_eq_right hsurj]
      omega
  rw [Finset.sum_congr rfl fun V _ ↦ hterm V, Finset.sum_boole, Nat.cast_id]

/-- When `n < k`, the leftmost lane is always empty (`laneLengthSum k n ⟨k - 1, _⟩ = 0`, matching
the triangular zero entries in Table 3). -/
theorem laneLengthSum_leftmost_eq_zero_of_lt {k : ℕ} (hk : 0 < k) {n : ℕ} (hlt : n < k) :
    laneLengthSum k n ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 0 := by
  classical
  rw [laneLengthSum_leftmost_eq_card_surjective hk (by omega), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hsurj : Function.Surjective f := (Finset.mem_filter.mp hf).2
  have hle : Fintype.card (Fin k) ≤ Fintype.card (Fin n) := Fintype.card_le_of_surjective f hsurj
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  omega

/-- On the diagonal `n = k` (`0 < k`), the leftmost-lane sum equals `k!` (`2, 6, 24, 120, ...` in
Table 3). -/
theorem laneLengthSum_leftmost_self {k : ℕ} (hk : 0 < k) :
    laneLengthSum k k ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = k.factorial := by
  classical
  rw [laneLengthSum_leftmost_eq_card_surjective hk (by omega)]
  have hfilt :
      (Finset.univ.filter fun f : Fin k → Fin k ↦ Function.Surjective f) =
        Finset.univ.filter fun f : Fin k → Fin k ↦ voteCounts f = fun _ ↦ 1 := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, surjective_iff_forall_voteCounts_pos]
    constructor
    · intro hpos
      have hsum : ∑ d : Fin k, voteCounts f d = ∑ _ : Fin k, 1 := by
        rw [voteCounts_def, sum_voteCountsAt_uncond, Fin.val_last, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have heq :=
        (Finset.sum_eq_sum_iff_of_le (fun d _ ↦ Nat.succ_le_of_lt (hpos d))).mp hsum.symm
      ext d
      exact (heq d (Finset.mem_univ d)).symm
    · intro heq d
      rw [heq]
      exact Nat.zero_lt_one
  have hsum1 : ∑ _ : Fin k, (1 : ℕ) = k := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hfilt, card_voteCounts_eq_multinomial (fun _ : Fin k ↦ 1) hsum1]
  simp only [Nat.multinomial, hsum1, Nat.factorial_one, Finset.prod_const_one, Nat.div_one]

/-! ### Computable Closed-Form Partition-Sum Evaluator -/

/-- Kernel-exposed list deduplication on `List ℕ`. -/
def distinctVals : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x ∈ distinctVals xs then distinctVals xs else x :: distinctVals xs

private theorem mem_distinctVals_iff (L : List ℕ) (m : ℕ) :
    m ∈ distinctVals L ↔ m ∈ L := by
  induction L generalizing m with
  | nil =>
    simp only [distinctVals, List.not_mem_nil]
  | cons x xs ih =>
    simp only [distinctVals, List.mem_cons]
    by_cases hx : x ∈ distinctVals xs
    · rw [ite_eq_left hx, ih m]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hmx ↦ hmx ▸ (ih x).mp hx) id⟩
    · rw [ite_eq_right hx, List.mem_cons, ih m]

private theorem nodup_distinctVals : ∀ L : List ℕ, (distinctVals L).Nodup
  | [] => List.Pairwise.nil
  | x :: xs => by
    simp only [distinctVals]
    by_cases hx : x ∈ distinctVals xs
    · rw [ite_eq_left hx]
      exact nodup_distinctVals xs
    · rw [ite_eq_right hx]
      exact List.nodup_cons.mpr ⟨hx, nodup_distinctVals xs⟩

/-- Direct list evaluation of `closedForm`:
`(n! / ∏ x_i!) * (k! / ∏ p_r!)` on `L = [x_1, ..., x_k]`. -/
def closedFormList (L : List ℕ) : ℕ :=
  (L.sum.factorial / (L.map Nat.factorial).prod) *
    (L.length.factorial /
      ((distinctVals L).map fun m ↦ (L.count m).factorial).prod)

/-- Agreement between `closedFormList (List.ofFn x)` and `closedForm x`. -/
theorem closedFormList_ofFn {k : ℕ} (x : Fin k → ℕ) :
    closedFormList (List.ofFn x) = closedForm x := by
  rw [closedForm_def, multinomial_parts_freqPartition]
  set L := List.ofFn x
  have hsum1 : L.sum = ∑ i : Fin k, x i := List.sum_ofFn
  have hprod1 : (L.map Nat.factorial).prod = ∏ i : Fin k, (x i).factorial := by
    dsimp only [L]
    rw [List.ofFn_eq_map, List.map_map]
    rfl
  have htoFin : (distinctVals L).toFinset = Finset.image x Finset.univ := by
    ext m
    simp only [List.mem_toFinset, mem_distinctVals_iff, L, List.mem_ofFn, Finset.mem_image,
      Finset.mem_univ, true_and]
  have hsum2 : ∑ m ∈ Finset.image x Finset.univ, freqOf x m = L.length := by
    rw [List.length_ofFn]
    exact (freqPartition x).parts_sum
  have hcnt : ∀ m : ℕ, L.count m = freqOf x m := by
    intro m
    rw [freqOf_eq_count_ofFn, Multiset.coe_count]
  have hprod2 :
      ((distinctVals L).map fun m ↦ (L.count m).factorial).prod =
        ∏ m ∈ Finset.image x Finset.univ, (freqOf x m).factorial := by
    rw [← htoFin, List.prod_toFinset _ (nodup_distinctVals L)]
    exact congrArg List.prod (List.map_congr_left fun m _ ↦ congrArg Nat.factorial (hcnt m))
  simp only [closedFormList, Nat.multinomial, hsum1, hprod1, hsum2, hprod2]

/-- Duplicate-free generator of all weakly decreasing `List ℕ` of length `k`, sum `n`, and entries
bounded above by `bound`. -/
def antitoneLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | k + 1, n, bound =>
    (List.range (min n bound + 1)).flatMap fun h ↦
      (antitoneLists k (n - h) h).map (h :: ·)

private theorem nodup_flatMap_cons {hs : List ℕ} (hnd : hs.Nodup)
    (f : ℕ → List (List ℕ)) (hf : ∀ h ∈ hs, (f h).Nodup) :
    (hs.flatMap fun h ↦ (f h).map (h :: ·)).Nodup := by
  induction hs with
  | nil =>
    exact List.Pairwise.nil
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨(hf a List.mem_cons_self).map fun _ _ h ↦ (List.cons.inj h).2,
      ih htl_nd fun h hh ↦ hf h (List.mem_cons_of_mem a hh), ?_⟩
    intro L1 hL1 L2 hL2 heq
    subst heq
    rcases List.mem_map.mp hL1 with ⟨xs, _, rfl⟩
    rcases List.mem_flatMap.mp hL2 with ⟨b, hb_tl, hb_map⟩
    rcases List.mem_map.mp hb_map with ⟨ys, _, hcons⟩
    exact ha_not ((List.cons.inj hcons).1 ▸ hb_tl)

theorem nodup_antitoneLists : ∀ k n bound : ℕ, (antitoneLists k n bound).Nodup
  | 0, 0, _ => List.nodup_singleton []
  | 0, _ + 1, _ => List.Pairwise.nil
  | k + 1, n, _ =>
    nodup_flatMap_cons List.nodup_range (fun h ↦ antitoneLists k (n - h) h)
      fun h _ ↦ nodup_antitoneLists k (n - h) h

theorem mem_antitoneLists_iff :
    ∀ {k n bound : ℕ} {L : List ℕ},
      L ∈ antitoneLists k n bound ↔
        L.length = k ∧ L.sum = n ∧ L.Pairwise (fun a b : ℕ ↦ b ≤ a) ∧ ∀ a ∈ L, a ≤ bound
  | 0, 0, _, L => by
    simp only [antitoneLists, List.mem_singleton, List.length_eq_zero_iff]
    refine ⟨?_, fun h ↦ h.1⟩
    rintro rfl
    exact ⟨rfl, rfl, List.Pairwise.nil, fun _ hm ↦ (List.not_mem_nil hm).elim⟩
  | 0, m + 1, _, L => by
    simp only [antitoneLists, List.not_mem_nil, List.length_eq_zero_iff, false_iff]
    rintro ⟨rfl, hsum, _, _⟩
    exact Nat.succ_ne_zero m hsum.symm
  | k + 1, n, bound, L => by
    simp only [antitoneLists, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨h, hh_lt, xs, hxs_mem, rfl⟩
      obtain ⟨hlen, hsum, hpw, hle_h⟩ := mem_antitoneLists_iff.mp hxs_mem
      have hh_min : h ≤ min n bound := Nat.lt_succ_iff.mp hh_lt
      have hh_n : h ≤ n := le_trans hh_min (min_le_left n bound)
      have hh_b : h ≤ bound := le_trans hh_min (min_le_right n bound)
      refine ⟨by rw [List.length_cons, hlen], ?_, List.pairwise_cons.mpr ⟨hle_h, hpw⟩, ?_⟩
      · rw [List.sum_cons, hsum, Nat.add_sub_of_le hh_n]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | haxs
        · exact hh_b
        · exact (hle_h a haxs).trans hh_b
    · rintro ⟨hlen, hsum, hpw, hle_b⟩
      rcases L with _ | ⟨h, xs⟩
      · exact absurd hlen (Nat.zero_ne_add_one k)
      · rw [List.length_cons] at hlen
        rw [List.sum_cons] at hsum
        rcases List.pairwise_cons.mp hpw with ⟨hle_h, hpw_xs⟩
        have hh_n : h ≤ n := by omega
        have hh_b : h ≤ bound := hle_b h List.mem_cons_self
        refine ⟨h, Nat.lt_succ_of_le (le_min hh_n hh_b), xs, ?_, rfl⟩
        exact mem_antitoneLists_iff.mpr ⟨Nat.succ.inj hlen, by omega, hpw_xs, hle_h⟩

/-- Fast partition-sum evaluator for `laneLengthSum k n i`: sums `L[i] * closedFormList L` over the
small list `antitoneLists k n n` (`≤ 18` partitions for `k ≤ 5, n ≤ 8`). -/
def laneLengthSumEval (k n idx : ℕ) : ℕ :=
  ((antitoneLists k n n).map fun L ↦ L.getD idx 0 * closedFormList L).sum

/-- **Closed-Form Partition-Sum Formula for `laneLengthSum`**: for `0 < k`, `laneLengthSum k n i`
equals `laneLengthSumEval k n i.val`. -/
theorem laneLengthSum_eq_eval {k : ℕ} (hk : 0 < k) (n : ℕ) (i : Fin k) :
    laneLengthSum k n i = laneLengthSumEval k n i.val := by
  rw [laneLengthSum_def, laneLengthSumEval, ← List.sum_toFinset _ (nodup_antitoneLists k n n)]
  have hmaps :
      ((Finset.univ : Finset (ArrivalSeq n k)) : Set (ArrivalSeq n k)).MapsTo
        (fun A ↦ List.ofFn (arrivalEndState A)) (antitoneLists k n n).toFinset := by
    intro A _
    rw [Finset.mem_coe, List.mem_toFinset, mem_antitoneLists_iff]
    have hsum : ∑ j : Fin k, arrivalEndState A j = n := sum_arrivalEndState hk
    refine ⟨List.length_ofFn, by rw [List.sum_ofFn, hsum], ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [List.length_ofFn] at ha hb
      simpa only [List.getElem_ofFn] using arrivalEndState_antitone A (Fin.le_def.mpr hab.le)
    · intro m hm
      rcases List.mem_ofFn.mp hm with ⟨j, rfl⟩
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  obtain ⟨hlen, hsum, hpw, _⟩ := mem_antitoneLists_iff.mp (List.mem_toFinset.mp hL)
  let x : Fin k → ℕ := fun j ↦ L.getD j.val 0
  have hofFn_x : List.ofFn x = L := by
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun r hr1 hr2 ↦ ?_
    rw [List.getElem_ofFn]
    change L.getD r 0 = L[r]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2, Option.getD_some]
  have hx_anti : Antitone x := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have ha : a.val < L.length := hlen ▸ a.isLt
      have hb : b.val < L.length := hlen ▸ b.isLt
      have hrel := (List.pairwise_iff_getElem.mp hpw) a.val b.val ha hb (Fin.lt_def.mp hlt)
      have hga : x a = L[a.val] := by
        change L.getD a.val 0 = L[a.val]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      have hgb : x b = L[b.val] := by
        change L.getD b.val 0 = L[b.val]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      rw [hga, hgb]
      exact hrel
  have hx_sum : ∑ j : Fin k, x j = n := by
    rw [← List.sum_ofFn, hofFn_x, hsum]
  have hfilt :
      (Finset.univ.filter fun A : ArrivalSeq n k ↦ List.ofFn (arrivalEndState A) = L) =
        Finset.univ.filter fun A : ArrivalSeq n k ↦ arrivalEndState A = x := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hofFn_x]
    exact ⟨fun h ↦ List.ofFn_injective h, congrArg List.ofFn⟩
  have hconst :
      ∀ A ∈ Finset.univ.filter (fun A : ArrivalSeq n k ↦ arrivalEndState A = x),
        arrivalEndState A i = L.getD i.val 0 :=
    fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
  rw [hfilt, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    card_arrivalEndState_eq_closedForm x hx_anti hx_sum, ← closedFormList_ofFn x, hofFn_x,
    mul_comm]

/-! ### Explicit Divergence Witness at `k = 2, n = 4` (`main.tex:592-593`) -/

/-- **Explicit OEIS A019538 Divergence Witness (`main.tex:592-593`)**: once `n = 2 * k` (`k = 2,
n = 4`), the leftmost-lane sum is `20` (Table 3) whereas the number of surjections `Fin 4 → Fin 2`
(ordered set partitions of `4` into `2` parts, OEIS A019538) is `2^4 - 2 = 14`. -/
theorem laneLengthSum_leftmost_ne_card_surjective_witness :
    laneLengthSum 2 4 1 = 20 ∧
      (Finset.univ.filter fun f : Fin 4 → Fin 2 ↦ ∀ d : Fin 2, ∃ t : Fin 4, f t = d).card = 14 ∧
      laneLengthSum 2 4 1 ≠
        (Finset.univ.filter fun f : Fin 4 → Fin 2 ↦ ∀ d : Fin 2, ∃ t : Fin 4, f t = d).card := by
  have hsum : laneLengthSum 2 4 1 = 20 := by
    rw [laneLengthSum_eq_eval (by decide : 0 < 2) 4 1]
    decide
  have hsurj :
      (Finset.univ.filter fun f : Fin 4 → Fin 2 ↦ ∀ d : Fin 2, ∃ t : Fin 4, f t = d).card =
        14 := by
    decide
  refine ⟨hsum, hsurj, ?_⟩
  rw [hsum, hsurj]
  decide

/-! ### Verified OEIS A230137 Sequence and Tables 1, 2, 3 (`main.tex:572, 576-619`) -/

/-- Bardenova et al. right-lane numerator sequence (`OEIS A230137`, `main.tex:572`) for `n = 0..14`:
`[0, 2, 6, 18, 44, 110, 252, 588, 1304, 2934, 6380, 14036, 30120, 65260, 138712]`. -/
theorem oeis_A230137_initial :
    (List.range 15).map (fun n ↦ laneLengthSum 2 n 0) =
      [0, 2, 6, 18, 44, 110, 252, 588, 1304, 2934, 6380, 14036, 30120, 65260, 138712] := by
  have hmap :
      (List.range 15).map (fun n ↦ laneLengthSum 2 n 0) =
        (List.range 15).map (fun n ↦ laneLengthSumEval 2 n 0) :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 2) n 0
  rw [hmap]
  decide

/-- **Table 1 (`\label{tab:RKn}`, `main.tex:576-588`)**: summed length of the rightmost lane
(`i = 0`) in a `k`-lane arrival sequence of length `n` for `k ∈ {2, 3, 4, 5}` and `n = 1..7`
(OEIS A230137, A265083, A265084, A265085). -/
theorem table1_rightLaneSum :
    ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 2 n 0) =
        [2, 6, 18, 44, 110, 252, 588] ∧
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 3 n 0) =
        [3, 12, 51, 192, 675, 2358, 8043] ∧
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 4 n 0) =
        [4, 20, 108, 544, 2540, 11544, 52192] ∧
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 5 n 0) =
        [5, 30, 195, 1220, 7145, 40230, 224175] := by
  have hk2 :
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 2 n 0) =
        [1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSumEval 2 n 0 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 2) n 0
  have hk3 :
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 3 n 0) =
        [1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSumEval 3 n 0 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 3) n 0
  have hk4 :
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 4 n 0) =
        [1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSumEval 4 n 0 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 4) n 0
  have hk5 :
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 5 n 0) =
        [1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSumEval 5 n 0 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 5) n 0
  rw [hk2, hk3, hk4, hk5]
  decide

/-- **Table 2 (`\label{tab:2Kn}`, `main.tex:594-606`)**: summed length of the second lane from the
right (`i = 1`) in a `k`-lane arrival sequence of length `n` for `k ∈ {2, 3, 4, 5}` and
`n = 1..7`. -/
theorem table2_secondLaneSum :
    ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 2 n 1) =
        [0, 2, 6, 20, 50, 132, 308] ∧
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 3 n 1) =
        [0, 6, 24, 96, 390, 1386, 4830] ∧
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 4 n 1) =
        [0, 12, 60, 288, 1500, 7392, 33432] ∧
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 5 n 1) =
        [0, 20, 120, 680, 4220, 26220, 151340] := by
  have hk2 :
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 2 n 1) =
        [1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSumEval 2 n 1 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 2) n 1
  have hk3 :
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 3 n 1) =
        [1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSumEval 3 n 1 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 3) n 1
  have hk4 :
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 4 n 1) =
        [1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSumEval 4 n 1 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 4) n 1
  have hk5 :
      ([1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSum 5 n 1) =
        [1, 2, 3, 4, 5, 6, 7].map fun n ↦ laneLengthSumEval 5 n 1 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 5) n 1
  rw [hk2, hk3, hk4, hk5]
  decide

/-- **Table 3 (`\label{tab:LastKn}`, `main.tex:607-619`)**: summed length of the leftmost lane
(`i = k - 1`) in a `k`-lane arrival sequence of length `n` for `k ∈ {2, 3, 4, 5}` and
`n = 1..8`. -/
theorem table3_leftmostLaneSum :
    ([1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSum 2 n 1) =
        [0, 2, 6, 20, 50, 132, 308, 744] ∧
      ([1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSum 3 n 2) =
        [0, 0, 6, 36, 150, 630, 2436, 8736] ∧
      ([1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSum 4 n 3) =
        [0, 0, 0, 24, 240, 1560, 8400, 43344] ∧
      ([1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSum 5 n 4) =
        [0, 0, 0, 0, 120, 1800, 16800, 126000] := by
  have hk2 :
      ([1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSum 2 n 1) =
        [1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSumEval 2 n 1 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 2) n 1
  have hk3 :
      ([1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSum 3 n 2) =
        [1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSumEval 3 n 2 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 3) n 2
  have hk4 :
      ([1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSum 4 n 3) =
        [1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSumEval 4 n 3 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 4) n 3
  have hk5 :
      ([1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSum 5 n 4) =
        [1, 2, 3, 4, 5, 6, 7, 8].map fun n ↦ laneLengthSumEval 5 n 4 :=
    List.map_congr_left fun n _ ↦ laneLengthSum_eq_eval (by decide : 0 < 5) n 4
  rw [hk2, hk3, hk4, hk5]
  decide

end Papers.arxiv_2607_26334
