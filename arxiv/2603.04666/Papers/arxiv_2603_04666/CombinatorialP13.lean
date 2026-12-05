module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Timothy Huber, James
   McLaughlin, Dongxi Ye, "The $p$-Dissection of a Product of Quintuple Products",
   arXiv:2603.04666, https://arxiv.org/abs/2603.04666, DOI:
   https://doi.org/10.1007/s40993-026-00794-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04666.Case1Mod12Sign

import PaperLib.NumberTheory.QSeries.Winquist

/-!
# Section 5 (Part 1): Distinct-Partition Parity API and the $p = 13$ Combinatorial Example

Distinct-partition parity sets on `Nat.Partition`, reusable kernel-decidable dynamic-programming
evaluators for truncated partition generating series, quotient-to-residue generating-series bridges,
and the $p = 13$, $b = 1$ combinatorial dissection (`\label{p13ex}`, `\eqref{p-13partitionseq1}`,
`\eqref{p-13partitionseq2}`) in Section 5 (`\label{sec:combinatorial}`) of `arXiv:2603.04666v1`.
-/

public section

namespace Papers.arxiv_2603_04666

open scoped LaurentSeries PowerSeries
open HahnSeries (single)
open LaurentSeries (quintupleSeries dissect dissectComponent)
open QSeries (quintupleProd HasAbsLaurentSum hasAbsLaurentSum_single hasAbsLaurentSum_add
  hasAbsLaurentSum_sub hasAbsLaurentSum_mul hasAbsLaurentSum_pow hasAbsLaurentSum_quintupleSeries)

/-! ### Part 1: Distinct-Partition Parity Sets and Signed Difference $D_S(n)$ -/

/-- Partitions of `n` into an even number of distinct parts satisfying `P`. -/
def evenDistinctPartitions (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter fun π ↦ (∀ x ∈ π.parts, P x) ∧ Even π.parts.card

theorem evenDistinctPartitions_def (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    evenDistinctPartitions P n = (Nat.Partition.distincts n).filter
      fun π ↦ (∀ x ∈ π.parts, P x) ∧ Even π.parts.card := by rfl

/-- Partitions of `n` into an odd number of distinct parts satisfying `P`. -/
def oddDistinctPartitions (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter fun π ↦ (∀ x ∈ π.parts, P x) ∧ Odd π.parts.card

theorem oddDistinctPartitions_def (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    oddDistinctPartitions P n = (Nat.Partition.distincts n).filter
      fun π ↦ (∀ x ∈ π.parts, P x) ∧ Odd π.parts.card := by rfl

/-- Signed distinct-partition difference $D_P(n)$ between even- and odd-length distinct-part
partitions of `n` with parts satisfying `P`. -/
def distinctSignedDiff (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℤ :=
  ((evenDistinctPartitions P n).card : ℤ) - ((oddDistinctPartitions P n).card : ℤ)

theorem distinctSignedDiff_def (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : distinctSignedDiff P n =
    ((evenDistinctPartitions P n).card : ℤ) - ((oddDistinctPartitions P n).card : ℤ) := by rfl

/-- `evenDistinctPartitions P n` and `oddDistinctPartitions P n` are disjoint. -/
theorem disjoint_evenDistinctPartitions_oddDistinctPartitions (P : ℕ → Prop) [DecidablePred P]
    (n : ℕ) : Disjoint (evenDistinctPartitions P n) (oddDistinctPartitions P n) := by
  rw [Finset.disjoint_left]; intro π hE hO
  exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp (oddDistinctPartitions_def P n ▸ hO)).2.2)
    (Finset.mem_filter.mp (evenDistinctPartitions_def P n ▸ hE)).2.2

/-- `evenDistinctPartitions P n` and `oddDistinctPartitions P n` partition
`Nat.Partition.distincts n ∩ Nat.Partition.restricted n P`. -/
theorem evenDistinctPartitions_union_oddDistinctPartitions (P : ℕ → Prop) [DecidablePred P]
    (n : ℕ) : evenDistinctPartitions P n ∪ oddDistinctPartitions P n =
      Nat.Partition.distincts n ∩ Nat.Partition.restricted n P := by
  ext π; simp only [evenDistinctPartitions_def, oddDistinctPartitions_def, Finset.mem_union,
    Finset.mem_filter, Finset.mem_inter, Nat.Partition.restricted, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨hd, hP, _⟩ ↦ ⟨hd, hP⟩) (fun ⟨hd, hP, _⟩ ↦ ⟨hd, hP⟩),
    fun ⟨hd, hP⟩ ↦ (Nat.even_or_odd π.parts.card).imp (⟨hd, hP, ·⟩) (⟨hd, hP, ·⟩)⟩

/-- Base value $D_P(0) = 1$ corresponding to the empty partition of `0`. -/
@[simp]
theorem distinctSignedDiff_zero (P : ℕ → Prop) [DecidablePred P] : distinctSignedDiff P 0 = 1 := by
  rw [distinctSignedDiff_def, show evenDistinctPartitions P 0 = Finset.univ by
      ext π; simp [evenDistinctPartitions_def, Nat.Partition.distincts],
    show oddDistinctPartitions P 0 = ∅ by ext π; simp [oddDistinctPartitions_def],
    Finset.card_univ, Fintype.card_unique]; rfl

/-- The `n`-th coefficient of `PowerSeries.distinctPartitionSeries P` equals the sum of the
even-length and odd-length distinct-partition counts for `P`. -/
theorem coeff_distinctPartitionSeries_eq_add (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.distinctPartitionSeries P) =
      ((evenDistinctPartitions P n).card : ℤ) + ((oddDistinctPartitions P n).card : ℤ) := by
  rw [PowerSeries.coeff_distinctPartitionSeries,
    ← evenDistinctPartitions_union_oddDistinctPartitions P n,
    Finset.card_union_of_disjoint (disjoint_evenDistinctPartitions_oddDistinctPartitions P n),
    Nat.cast_add]

/-- The `n`-th coefficient of `PowerSeries.distinctSignedPartitionSeries P` equals
`distinctSignedDiff P n`. -/
theorem coeff_distinctSignedPartitionSeries_eq_distinctSignedDiff (P : ℕ → Prop) [DecidablePred P]
    (n : ℕ) : PowerSeries.coeff n (PowerSeries.distinctSignedPartitionSeries P) =
      distinctSignedDiff P n := by
  rw [PowerSeries.coeff_distinctSignedPartitionSeries,
    ← evenDistinctPartitions_union_oddDistinctPartitions P n,
    Finset.sum_union (disjoint_evenDistinctPartitions_oddDistinctPartitions P n),
    distinctSignedDiff_def, Finset.sum_congr (s₁ := evenDistinctPartitions P n) rfl
      (fun π hπ ↦ ((Finset.mem_filter.mp (evenDistinctPartitions_def P n ▸ hπ)).2.2).neg_one_pow),
    Finset.sum_congr (s₁ := oddDistinctPartitions P n) rfl
      (fun π hπ ↦ ((Finset.mem_filter.mp (oddDistinctPartitions_def P n ▸ hπ)).2.2).neg_one_pow)]
  simp [sub_eq_add_neg]

/-! ### Part 2: Fast Kernel-Decidable Truncated DP Evaluators -/

/-- Truncated degree-`N` DP coefficient list for $\prod_{m=1,\, b(m)}^N (1 + X^m)$ over `ℤ`. -/
@[expose] def dpDistinctList (b : ℕ → Bool) (N : ℕ) : List ℤ := (List.range' 1 N).foldl
  (fun l m ↦ if b m then List.zipWith (· + ·) l (List.replicate m 0 ++ l) else l)
  (1 :: List.replicate N 0)

/-- Truncated degree-`N` DP coefficient list for $\prod_{m=1,\, b(m)}^N (1 - X^m)$ over `ℤ`. -/
@[expose] def dpDistinctSignedList (b : ℕ → Bool) (N : ℕ) : List ℤ := (List.range' 1 N).foldl
  (fun l m ↦ if b m then List.zipWith (· - ·) l (List.replicate m 0 ++ l) else l)
  (1 :: List.replicate N 0)

/-- Truncated degree-`N` DP coefficient list for $\prod_{m=1,\, b(m)}^N (1 - X^m)^{-1}$ over `ℤ`. -/
@[expose] def dpRestrictedList (b : ℕ → Bool) (N : ℕ) : List ℤ := (List.range' 1 N).foldl (fun l m ↦
  if b m then (fun acc ↦ List.zipWith (· + ·) l (List.replicate m 0 ++ acc))^[N / m] l else l)
  (1 :: List.replicate N 0)

private lemma zipWith_replicate_append_spec (op : ℤ → ℤ → ℤ) {N m : ℕ} {l acc : List ℤ}
    (hl : l.length = N + 1) (hacc : acc.length = N + 1) :
    (List.zipWith op l (List.replicate m 0 ++ acc)).length = N + 1 ∧
      ∀ k ≤ N, (List.zipWith op l (List.replicate m 0 ++ acc)).getD k 0 =
        op (l.getD k 0) (if m ≤ k then acc.getD (k - m) 0 else 0) := by
  have hlen : (List.zipWith op l (List.replicate m 0 ++ acc)).length = N + 1 := by
    rw [List.length_zipWith, hl, List.length_append, List.length_replicate, hacc]; omega
  refine ⟨hlen, fun k hk ↦ ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ (by omega)]; congr 1; by_cases hmk : m ≤ k
  · rw [ite_eq_left hmk, List.getD_eq_getElem _ _ (by omega),
      List.getElem_append_right (by rw [List.length_replicate]; exact hmk)]
    simp only [List.length_replicate]
  · rw [ite_eq_right hmk, List.getElem_append_left (by rw [List.length_replicate]; omega),
      List.getElem_replicate]

private lemma dp_fold_spec (P : ℕ → Prop) [DecidablePred P] (N : ℕ) (step : List ℤ → ℕ → List ℤ)
    (F : ℕ → ℤ⟦X⟧) (hstep : ∀ {m : ℕ} {l : List ℤ} {f : ℤ⟦X⟧}, 0 < m → l.length = N + 1 →
      (∀ k ≤ N, l.getD k 0 = PowerSeries.coeff k f) →
      (step l m).length = N + 1 ∧ ∀ k ≤ N, (step l m).getD k 0 = PowerSeries.coeff k (f * F m)) :
    ∀ M ≤ N,
      let res := (List.range' 1 M).foldl (fun l m ↦ if decide (P m) then step l m else l)
        (1 :: List.replicate N 0);
      res.length = N + 1 ∧
        ∀ k ≤ N, res.getD k 0 = PowerSeries.coeff k (∏ m ∈ (Finset.Icc 1 M).filter P, F m) := by
  intro M hMN; induction M with
  | zero =>
    refine ⟨by simp, fun k hk ↦ ?_⟩
    rw [List.range'_zero, List.foldl_nil, show (Finset.Icc 1 0).filter P = ∅ by simp,
      Finset.prod_empty, PowerSeries.coeff_one]
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_cons_succ,
      List.getElem_replicate, ite_eq_right hk0]
  | succ M ih =>
    obtain ⟨hlen, hval⟩ := ih (by omega); dsimp only
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul,
      Nat.add_comm 1 M, Finset.prod_filter]; rw [Finset.prod_filter] at hval
    rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by rw [Finset.mem_Icc]; omega), mul_comm]
    by_cases hPM : P (M + 1)
    · rw [ite_eq_left (decide_eq_true hPM), ite_eq_left hPM]; exact hstep (Nat.succ_pos M) hlen hval
    · rw [ite_eq_right (by simpa using hPM), ite_eq_right hPM, mul_one]; exact ⟨hlen, hval⟩

private lemma iterate_unbounded_spec {N m : ℕ} (hm : 0 < m) {l : List ℤ} {f : ℤ⟦X⟧}
    (hlen : l.length = N + 1) (hl : ∀ k ≤ N, l.getD k 0 = PowerSeries.coeff k f) :
    ((fun acc ↦ List.zipWith (· + ·) l (List.replicate m 0 ++ acc))^[N / m] l).length = N + 1 ∧
      ∀ k ≤ N,
        ((fun acc ↦ List.zipWith (· + ·) l (List.replicate m 0 ++ acc))^[N / m] l).getD k 0 =
          PowerSeries.coeff k (f * PowerSeries.invOneSubXPowInt m) := by
  set g := f * PowerSeries.invOneSubXPowInt m
  have hrec (k : ℕ) : PowerSeries.coeff k g =
      PowerSeries.coeff k f + (if m ≤ k then PowerSeries.coeff (k - m) g else 0) := by
    have hc := congrArg (PowerSeries.coeff k) (show g * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ m) = f by
      dsimp [g]; rw [mul_assoc, PowerSeries.invOneSubXPowInt_mul_one_sub hm, mul_one])
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow'] at hc; linarith
  let step : List ℤ → List ℤ := fun acc ↦ List.zipWith (· + ·) l (List.replicate m 0 ++ acc)
  have hiter (r : ℕ) : (step^[r] l).length = N + 1 ∧
      ∀ k ≤ N, k < (r + 1) * m → (step^[r] l).getD k 0 = PowerSeries.coeff k g := by
    induction r with
    | zero =>
      refine ⟨hlen, fun k hk hkm ↦ ?_⟩; simp only [Function.iterate_zero, id_eq, zero_add,
        one_mul] at hkm ⊢; rw [hl k hk, hrec k, ite_eq_right (by omega), add_zero]
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hs_len, hs_get⟩ := zipWith_replicate_append_spec (· + ·) hlen ih.1 (m := m)
      refine ⟨hs_len, fun k hk hkm ↦ ?_⟩
      rw [show step (step^[r] l) = List.zipWith (· + ·) l (List.replicate m 0 ++ step^[r] l) from
        rfl, hs_get k hk, hl k hk, hrec k]
      congr 1; split_ifs with hmk
      · exact ih.2 (k - m) (by omega) (by rw [add_mul, one_mul] at hkm; omega)
      · rfl
  exact ⟨(hiter (N / m)).1, fun k hk ↦ (hiter (N / m)).2 k hk
    (by linarith [Nat.div_add_mod N m, Nat.mod_lt N hm])⟩

private lemma coeff_eq_of_X_pow_dvd_sub_one_mul {f g : ℤ⟦X⟧} {N k : ℕ} (hk : k ≤ N)
    (hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ (N + 1) ∣ g - 1) :
    PowerSeries.coeff k (f * g) = PowerSeries.coeff k f := by
  rw [show f * g = f + f * (g - 1) by ring, map_add,
    PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hdvd f) k (by omega), add_zero]

private lemma step_linear_spec {N m : ℕ} {l : List ℤ} {f : ℤ⟦X⟧} (op : ℤ → ℤ → ℤ) (s : ℤ)
    (hop : ∀ a b, op a b = a + s * b) (hlen : l.length = N + 1)
    (hval : ∀ k ≤ N, l.getD k 0 = PowerSeries.coeff k f) :
    (List.zipWith op l (List.replicate m 0 ++ l)).length = N + 1 ∧
      ∀ j ≤ N, (List.zipWith op l (List.replicate m 0 ++ l)).getD j 0 =
        PowerSeries.coeff j (f * (1 + s • (PowerSeries.X : ℤ⟦X⟧) ^ m)) := by
  obtain ⟨hlen', hget'⟩ := zipWith_replicate_append_spec op hlen hlen; refine ⟨hlen', fun j hj ↦ ?_⟩
  rw [hget' j hj, hop, hval j hj, mul_add, mul_one, mul_smul_comm, map_add, map_zsmul,
    PowerSeries.coeff_mul_X_pow', smul_eq_mul]
  congr 2; split_ifs with hle; exacts [hval (j - m) (by omega), rfl]

private lemma split_le_gt (P : ℕ → Prop) (N m : ℕ) : P m ↔ (P m ∧ m ≤ N) ∨ (P m ∧ N < m) :=
  ⟨fun hm ↦ (le_or_gt m N).imp (⟨hm, ·⟩) (⟨hm, ·⟩), fun h ↦ h.elim And.left And.left⟩
private lemma mem_filter_Icc_iff (P : ℕ → Prop) [DecidablePred P] (N m : ℕ) (hm : 1 ≤ m) :
    (P m ∧ m ≤ N) ↔ m ∈ (Finset.Icc 1 N).filter P := by
  simp [Finset.mem_filter, Finset.mem_Icc, hm, and_comm]
private lemma not_lt_trunc {P : ℕ → Prop} {N m : ℕ} : ¬ ((P m ∧ m ≤ N) ∧ P m ∧ N < m) :=
  fun h ↦ not_lt_of_ge h.1.2 h.2.2
private lemma not_gt_trunc {P : ℕ → Prop} {N m : ℕ} : 1 ≤ m → m ≤ N → ¬ (P m ∧ N < m) :=
  fun _ h1 h2 ↦ not_lt_of_ge h1 h2.2

/-- Truncated DP evaluation of `PowerSeries.coeff k (PowerSeries.distinctPartitionSeries P)`. -/
theorem coeff_distinctPartitionSeries_eq_dp (P : ℕ → Prop) [DecidablePred P] {N k : ℕ}
    (hk : k ≤ N) : PowerSeries.coeff k (PowerSeries.distinctPartitionSeries P) =
      (dpDistinctList (fun m ↦ decide (P m)) N).getD k 0 := by
  rw [PowerSeries.distinctPartitionSeries_congr (fun m _ ↦ split_le_gt P N m),
    PowerSeries.distinctPartitionSeries_or_of_disjoint (fun _ ↦ not_lt_trunc),
    coeff_eq_of_X_pow_dvd_sub_one_mul hk
      (PowerSeries.X_pow_dvd_distinctPartitionSeries_sub_one (fun _ ↦ not_gt_trunc)),
    PowerSeries.distinctPartitionSeries_eq_prod_of_finite (s := (Finset.Icc 1 N).filter P)
      (fun _ hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) (mem_filter_Icc_iff P N)]
  exact ((dp_fold_spec P N _ (fun m ↦ 1 + (PowerSeries.X : ℤ⟦X⟧) ^ m) (fun {m l f} _ h1 h2 ↦ by
    simpa only [one_zsmul] using step_linear_spec (· + ·) 1 (fun _ _ ↦ by ring) h1 h2)
    N le_rfl).2 k hk).symm

/-- Truncated DP evaluation of
`PowerSeries.coeff k (PowerSeries.distinctSignedPartitionSeries P)`. -/
theorem coeff_distinctSignedPartitionSeries_eq_dp (P : ℕ → Prop) [DecidablePred P] {N k : ℕ}
    (hk : k ≤ N) : PowerSeries.coeff k (PowerSeries.distinctSignedPartitionSeries P) =
      (dpDistinctSignedList (fun m ↦ decide (P m)) N).getD k 0 := by
  rw [PowerSeries.distinctSignedPartitionSeries_congr (fun m _ ↦ split_le_gt P N m),
    PowerSeries.distinctSignedPartitionSeries_or_of_disjoint (fun _ ↦ not_lt_trunc),
    coeff_eq_of_X_pow_dvd_sub_one_mul hk
      (PowerSeries.X_pow_dvd_distinctSignedPartitionSeries_sub_one (fun _ ↦ not_gt_trunc)),
    PowerSeries.distinctSignedPartitionSeries_eq_prod_of_finite (s := (Finset.Icc 1 N).filter P)
      (fun _ hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) (mem_filter_Icc_iff P N)]
  exact ((dp_fold_spec P N _ (fun m ↦ 1 - (PowerSeries.X : ℤ⟦X⟧) ^ m) (fun {m l f} _ h1 h2 ↦ by
    simpa only [neg_one_zsmul, ← sub_eq_add_neg] using
      step_linear_spec (· - ·) (-1) (fun _ _ ↦ by ring) h1 h2) N le_rfl).2 k hk).symm

/-- Truncated DP evaluation of `PowerSeries.coeff k (PowerSeries.restrictedPartitionSeries P)`. -/
theorem coeff_restrictedPartitionSeries_eq_dp (P : ℕ → Prop) [DecidablePred P] {N k : ℕ}
    (hk : k ≤ N) : PowerSeries.coeff k (PowerSeries.restrictedPartitionSeries P) =
      (dpRestrictedList (fun m ↦ decide (P m)) N).getD k 0 := by
  rw [PowerSeries.restrictedPartitionSeries_congr (fun m _ ↦ split_le_gt P N m),
    PowerSeries.restrictedPartitionSeries_or_of_disjoint (fun _ ↦ not_lt_trunc),
    coeff_eq_of_X_pow_dvd_sub_one_mul hk
      (PowerSeries.X_pow_dvd_restrictedPartitionSeries_sub_one (fun _ ↦ not_gt_trunc)),
    PowerSeries.restrictedPartitionSeries_eq_prod_of_finite (s := (Finset.Icc 1 N).filter P)
      (fun _ hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) (mem_filter_Icc_iff P N)]
  exact ((dp_fold_spec P N _ PowerSeries.invOneSubXPowInt
    (fun hm hlen hval ↦ iterate_unbounded_spec hm hlen hval) N le_rfl).2 k hk).symm

/-- Truncated DP evaluation of `distinctSignedDiff P n`. -/
theorem distinctSignedDiff_eq_dp (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    distinctSignedDiff P n = (dpDistinctSignedList (fun m ↦ decide (P m)) n).getD n 0 := by
  rw [← coeff_distinctSignedPartitionSeries_eq_distinctSignedDiff,
    coeff_distinctSignedPartitionSeries_eq_dp P le_rfl]

private lemma dp_distinct_sum_diff (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((evenDistinctPartitions P n).card : ℤ) + ((oddDistinctPartitions P n).card : ℤ) =
      (dpDistinctList (fun m ↦ decide (P m)) n).getD n 0 ∧
    ((evenDistinctPartitions P n).card : ℤ) - ((oddDistinctPartitions P n).card : ℤ) =
      (dpDistinctSignedList (fun m ↦ decide (P m)) n).getD n 0 := by
  rw [← coeff_distinctPartitionSeries_eq_add, coeff_distinctPartitionSeries_eq_dp P le_rfl,
    ← distinctSignedDiff_def, distinctSignedDiff_eq_dp]; exact ⟨rfl, rfl⟩

/-- Truncated DP evaluation of `(evenDistinctPartitions P n).card`. -/
theorem card_evenDistinctPartitions_eq (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (evenDistinctPartitions P n).card = (((dpDistinctList (fun m ↦ decide (P m)) n).getD n 0 +
      (dpDistinctSignedList (fun m ↦ decide (P m)) n).getD n 0) / 2).toNat := by
  have ⟨h1, h2⟩ := dp_distinct_sum_diff P n; omega
/-- Truncated DP evaluation of `(oddDistinctPartitions P n).card`. -/
theorem card_oddDistinctPartitions_eq (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (oddDistinctPartitions P n).card = (((dpDistinctList (fun m ↦ decide (P m)) n).getD n 0 -
      (dpDistinctSignedList (fun m ↦ decide (P m)) n).getD n 0) / 2).toNat := by
  have ⟨h1, h2⟩ := dp_distinct_sum_diff P n; omega
/-- Truncated DP evaluation of `(Nat.Partition.distincts k ∩ Nat.Partition.restricted k P).card`. -/
theorem card_distinct_restricted_eq_dp (P : ℕ → Prop) [DecidablePred P] {N k : ℕ} (hk : k ≤ N) :
    (Nat.Partition.distincts k ∩ Nat.Partition.restricted k P).card =
      ((dpDistinctList (fun m ↦ decide (P m)) N).getD k 0).toNat := by
  have hc := coeff_distinctPartitionSeries_eq_dp P hk
  rw [PowerSeries.coeff_distinctPartitionSeries] at hc; omega
/-- Truncated DP evaluation of `(Nat.Partition.restricted k P).card`. -/
theorem card_restricted_eq_dp (P : ℕ → Prop) [DecidablePred P] {N k : ℕ} (hk : k ≤ N) :
    (Nat.Partition.restricted k P).card =
      ((dpRestrictedList (fun m ↦ decide (P m)) N).getD k 0).toNat := by
  have hc := coeff_restrictedPartitionSeries_eq_dp P hk
  rw [PowerSeries.coeff_restrictedPartitionSeries] at hc; omega

/-! ### Part 3: Reusable Quotient-to-Residue Generating-Series Bridges -/

private lemma arith_iff_mod_eq {r M m : ℕ} (hrM : r < M) : (r ≤ m ∧ M ∣ m - r) ↔ m % M = r :=
  ⟨fun ⟨_, k, _⟩ ↦ by
    rw [show m = r + M * k by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrM],
   fun _ ↦ by have := Nat.div_add_mod m M; exact ⟨by omega, m / M, by omega⟩⟩

private lemma mod_eq_iff_mod_two_mul {r P m : ℕ} (hr : r < P) :
    m % P = r ↔ m % (2 * P) = r ∨ m % (2 * P) = r + P := by
  have h2 : m % P = (m % (2 * P)) % P := by
    conv_lhs => rw [← Nat.mod_add_div m (2 * P),
      show 2 * P * (m / (2 * P)) = P * (2 * (m / (2 * P))) by ring]
    rw [Nat.add_mul_mod_self_left]
  have := Nat.mod_lt m (show 0 < 2 * P by omega); rw [h2]; by_cases h : m % (2 * P) < P
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show m % (2 * P) = (m % (2 * P) - P) + P * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]; omega

private lemma quintupleProd_nat_eq_poch {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq0 : q ≠ 0)
    {l P : ℕ} (h2l : 2 * l < P) : quintupleProd (q ^ (l : ℤ)) (q ^ P) =
      TauCeti.qPochhammerInf (q ^ l) (q ^ P) * TauCeti.qPochhammerInf (q ^ (P - l)) (q ^ P) *
        TauCeti.qPochhammerInf (q ^ P) (q ^ P) *
        TauCeti.qPochhammerInf (q ^ (P + 2 * l)) (q ^ (2 * P)) *
        TauCeti.qPochhammerInf (q ^ (P - 2 * l)) (q ^ (2 * P)) := by
  rw [QSeries.quintupleProd_def, QSeries.thetaBracket_def, zpow_natCast,
    show q ^ P / q ^ l = q ^ (P - l) by
      rw [div_eq_iff (pow_ne_zero l hq0), ← pow_add, Nat.sub_add_cancel (by omega)],
    show q ^ P * (q ^ l) ^ 2 = q ^ (P + 2 * l) by rw [← pow_mul, ← pow_add, mul_comm l 2],
    show q ^ P / (q ^ l) ^ 2 = q ^ (P - 2 * l) by
      rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero l hq0)), ← pow_mul, mul_comm l 2, ← pow_add,
        Nat.sub_add_cancel (by omega)],
    show (q ^ P) ^ 2 = q ^ (2 * P) by rw [← pow_mul, mul_comm]]

/-- Formal Laurent identity expressing $Q(X^l, X^p) / (X^p; X^p)_\infty$ as the signed
distinct-partition series on $\{l, l + p, p - l, 2 p - l, p - 2 l, p + 2 l\} \pmod{2 p}$. -/
theorem quintuple_mul_expand_partition_eq_distinctSigned {p : ℕ+} {l : ℕ} (hl0 : 0 < l)
    (h2l : 2 * l < (p : ℕ)) (h3l : 3 * l ≠ (p : ℕ)) :
    quintupleSeries (l : ℤ) p * LaurentSeries.expand ℤ p (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) =
      (PowerSeries.distinctSignedPartitionSeries (fun m ↦ 0 < m ∧ m % (2 * (p : ℕ)) ∈
        ([l, l + (p : ℕ), (p : ℕ) - l, 2 * (p : ℕ) - l, (p : ℕ) - 2 * l,
          (p : ℕ) + 2 * l] : List ℕ)) : ℤ⸨X⸩) := by
  set P : ℕ := (p : ℕ); have hP : 0 < P := p.pos
  let Q₁ (m : ℕ) := l ≤ m ∧ P ∣ m - l; let Q₂ (m : ℕ) := P - l ≤ m ∧ P ∣ m - (P - l)
  let Q₃ (m : ℕ) := P - 2 * l ≤ m ∧ 2 * P ∣ m - (P - 2 * l)
  let Q₄ (m : ℕ) := P + 2 * l ≤ m ∧ 2 * P ∣ m - (P + 2 * l)
  have hQ₁ (m : ℕ) : Q₁ m ↔ m % (2 * P) = l ∨ m % (2 * P) = l + P :=
    (arith_iff_mod_eq (by omega)).trans (mod_eq_iff_mod_two_mul (by omega))
  have hQ₂ (m : ℕ) : Q₂ m ↔ m % (2 * P) = P - l ∨ m % (2 * P) = 2 * P - l := by
    rw [show Q₂ m ↔ m % P = P - l from arith_iff_mod_eq (by omega),
      mod_eq_iff_mod_two_mul (by omega), show P - l + P = 2 * P - l by omega]
  have hQ₃ (m : ℕ) : Q₃ m ↔ m % (2 * P) = P - 2 * l := arith_iff_mod_eq (by omega)
  have hQ₄ (m : ℕ) : Q₄ m ↔ m % (2 * P) = P + 2 * l := arith_iff_mod_eq (by omega)
  have hfac : PowerSeries.distinctSignedPartitionSeries (fun m ↦
      0 < m ∧ m % (2 * P) ∈ [l, l + P, P - l, 2 * P - l, P - 2 * l, P + 2 * l]) =
      PowerSeries.distinctSignedPartitionSeries Q₁ * PowerSeries.distinctSignedPartitionSeries Q₂ *
        PowerSeries.distinctSignedPartitionSeries Q₃ *
        PowerSeries.distinctSignedPartitionSeries Q₄ := by
    rw [← PowerSeries.distinctSignedPartitionSeries_or_of_disjoint
        (fun m ⟨h1, h2⟩ ↦ by rw [hQ₁, hQ₂] at *; omega),
      ← PowerSeries.distinctSignedPartitionSeries_or_of_disjoint
        (fun m ⟨h12, h3⟩ ↦ by rw [hQ₁, hQ₂, hQ₃] at *; omega),
      ← PowerSeries.distinctSignedPartitionSeries_or_of_disjoint
        (fun m ⟨h123, h4⟩ ↦ by rw [hQ₁, hQ₂, hQ₃, hQ₄] at *; omega)]
    exact PowerSeries.distinctSignedPartitionSeries_congr fun m hm ↦ by
      simp only [hQ₁, hQ₂, hQ₃, hQ₄, show 0 < m from hm, true_and, List.mem_cons,
        List.not_mem_nil, or_false]; omega
  rw [hfac, PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_mul]
  refine QSeries.eq_of_hasAbsLaurentSum_complex
    (h := fun q ↦ quintupleProd (q ^ (l : ℤ)) (q ^ P) * (TauCeti.qPochhammerInf (q ^ P) (q ^ P))⁻¹)
    (fun q hq0 hq ↦ hasAbsLaurentSum_mul (norm_pos_iff.mp hq0)
      (hasAbsLaurentSum_quintupleSeries hq (norm_pos_iff.mp hq0) (l : ℤ) p)
      (QSeries.hasAbsLaurentSum_expand p (QSeries.hasAbsLaurentSum_partitionSeries
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hP.ne'))))
    fun q hq0 hq ↦ ?_
  have hq_ne := norm_pos_iff.mp hq0
  have hqp : ‖q ^ P‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hP.ne'
  have hRHS := hasAbsLaurentSum_mul hq_ne (hasAbsLaurentSum_mul hq_ne
    (hasAbsLaurentSum_mul hq_ne (QSeries.hasAbsLaurentSum_distinctSigned_arith hl0 hP hq)
      (QSeries.hasAbsLaurentSum_distinctSigned_arith (a := P - l) (by omega) hP hq))
    (QSeries.hasAbsLaurentSum_distinctSigned_arith (a := P - 2 * l) (p := 2 * P)
      (by omega) (by omega) hq))
    (QSeries.hasAbsLaurentSum_distinctSigned_arith (a := P + 2 * l) (p := 2 * P)
      (by omega) (by omega) hq)
  have hneP := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqp hqp
  rwa [show TauCeti.qPochhammerInf (q ^ l) (q ^ P) * TauCeti.qPochhammerInf (q ^ (P - l)) (q ^ P) *
      TauCeti.qPochhammerInf (q ^ (P - 2 * l)) (q ^ (2 * P)) *
      TauCeti.qPochhammerInf (q ^ (P + 2 * l)) (q ^ (2 * P)) =
      quintupleProd (q ^ (l : ℤ)) (q ^ P) * (TauCeti.qPochhammerInf (q ^ P) (q ^ P))⁻¹ by
    rw [quintupleProd_nat_eq_poch hq_ne h2l]; field_simp [hneP]] at hRHS

private lemma mod_pred_add_one {m P : ℕ} (hm : 1 ≤ m) (hP : 0 < P) :
    (m - 1) % P + 1 = if m % P = 0 then P else m % P := by
  by_cases h0 : m % P = 0
  · obtain ⟨_ | k, hj⟩ := Nat.dvd_of_mod_eq_zero h0; · omega
    rw [ite_eq_left h0, show m - 1 = (P - 1) + P * k by rw [hj, mul_add, mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ite_eq_right h0]
    have hmP : 0 < m % P ∧ m % P < P := ⟨Nat.pos_of_ne_zero h0, Nat.mod_lt m hP⟩
    rw [show m - 1 = P * (m / P) + (m % P - 1) by have := Nat.div_add_mod m P; omega,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega

/-- Formal Laurent identity expressing `quintupleDivQPoch p l` as the restricted-partition series
excluding $\{0, p, l, l + p, p - l, 2 p - l, p - 2 l, p + 2 l\} \pmod{2 p}$. -/
theorem quintupleDivQPoch_eq_restricted_mod {p : ℕ+} {l : ℕ} (hl0 : 0 < l)
    (h2l : 2 * l < (p : ℕ)) (h3l : 3 * l ≠ (p : ℕ)) (h4l : 4 * l ≠ (p : ℕ)) :
    quintupleDivQPoch p l = (PowerSeries.restrictedPartitionSeries (fun m ↦ 0 < m ∧
      m % (2 * (p : ℕ)) ∉ ([0, (p : ℕ), l, l + (p : ℕ), (p : ℕ) - l, 2 * (p : ℕ) - l,
        (p : ℕ) - 2 * l, (p : ℕ) + 2 * l] : List ℕ)) : ℤ⸨X⸩) := by
  set P : ℕ := (p : ℕ); have hP : 0 < P := p.pos
  rw [quintupleDivQPoch_eq_coe_product hl0 h2l h3l h4l]; congr 1
  rw [PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries (by omega) (by omega),
    PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries (by omega) (by omega)]
  let P₁ (m : ℕ) := 2 * l ≤ m ∧ 2 * P ∣ m - 2 * l
  let P₂ (m : ℕ) := 2 * P - 2 * l ≤ m ∧ 2 * P ∣ m - (2 * P - 2 * l)
  let P₃ (m : ℕ) := (m - 1) % P + 1 ∈ Finset.Icc 1 (P - 1) \ {l, 2 * l, P - l, P - 2 * l}
  have hP₁ (m : ℕ) : P₁ m ↔ m % (2 * P) = 2 * l := arith_iff_mod_eq (by omega)
  have hP₂ (m : ℕ) : P₂ m ↔ m % (2 * P) = 2 * P - 2 * l := arith_iff_mod_eq (by omega)
  have hP₃ (m : ℕ) (hm : 1 ≤ m) : P₃ m ↔ m % (2 * P) ∉
      [0, P, l, l + P, 2 * l, 2 * P - 2 * l, P - l, 2 * P - l, P - 2 * l, P + 2 * l] := by
    have h0 : m % P = 0 ↔ m % (2 * P) = 0 ∨ m % (2 * P) = P := by
      simpa using mod_eq_iff_mod_two_mul (r := 0) (P := P) (m := m) hP
    have h1 := mod_eq_iff_mod_two_mul (r := l) (P := P) (m := m) (by omega)
    have h2 := mod_eq_iff_mod_two_mul (r := 2 * l) (P := P) (m := m) h2l
    have h3 := mod_eq_iff_mod_two_mul (r := P - l) (P := P) (m := m) (by omega)
    have h4 : m % P = P - 2 * l ↔ m % (2 * P) = P - 2 * l ∨ m % (2 * P) = 2 * P - 2 * l := by
      simpa [show P - 2 * l + P = 2 * P - 2 * l by omega] using
        mod_eq_iff_mod_two_mul (r := P - 2 * l) (P := P) (m := m) (by omega)
    have hmP := Nat.mod_lt m hP; dsimp only [P₃]; rw [mod_pred_add_one hm hP]
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
      List.mem_cons, List.not_mem_nil, or_false]; split_ifs with hz <;> (rw [h0] at hz; omega)
  rw [← PowerSeries.restrictedPartitionSeries_or_of_disjoint (P := P₁) (Q := P₂)
      (fun m ⟨h1, h2⟩ ↦ by rw [hP₁] at h1; rw [hP₂] at h2; omega),
    ← PowerSeries.restrictedPartitionSeries_or_of_disjoint (P := fun m ↦ P₁ m ∨ P₂ m) (Q := P₃)
      (fun m ⟨h12, h3⟩ ↦ by
        have hm1 : 1 ≤ m := h12.elim (fun h ↦ by have := h.1; omega) (fun h ↦ by have := h.1; omega)
        rw [hP₁, hP₂] at h12; rw [hP₃ m hm1] at h3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; omega)]
  exact PowerSeries.restrictedPartitionSeries_congr fun m hm ↦ by
    rw [hP₁, hP₂, hP₃ m hm]; simp only [show 0 < m from hm, true_and, List.mem_cons,
      List.not_mem_nil, or_false]; omega

/-! ### Part 4: The $p = 13$, $b = 1$ Dissection and Combinatorial Interpretations -/

private abbrev redSign (h : ℤ) : ℤ := if 2 * (h % 13) ≤ 13 then 1 else -1
private abbrev redShift (h : ℤ) : ℤ := 13 * (-3 * (h / 13) * (h % 13) -
  (h / 13) * (3 * (h / 13) - 1) * 13 / 2 + if 2 * (h % 13) ≤ 13 then 0 else 13 - 2 * (h % 13))
private abbrev redArg (h : ℤ) : ℤ :=
  13 * (h % 13 + if 2 * (h % 13) ≤ 13 then 0 else 13 - 2 * (h % 13))

private lemma reduce_quintuple_169 (h : ℤ) : quintupleSeries (R := ℤ) (13 * h) 169 =
    redSign h • (single (redShift h) 1 * quintupleSeries (redArg h) 169) := by
  have h13 : ((13 : ℕ+) : ℤ) = 13 := rfl
  have hexp (x : ℤ) : quintupleSeries (R := ℤ) (13 * x) 169 =
      LaurentSeries.expand ℤ 13 (quintupleSeries x 13) := by
    rw [LaurentSeries.quintupleSeries_expand, h13, show (13 : ℕ+) * 13 = 169 by decide]
  rw [hexp h, quintupleSeries_step_reduce_ite 13 h, h13, map_zsmul, map_mul,
    LaurentSeries.expand_single, h13, ← hexp]

private lemma p13_summand_eval (k : ℤ) :
    (single (paramGamma ((13 : ℕ+) : ℕ) 2 1 k) (1 : ℤ) : ℤ⸨X⸩) *
      (quintupleSeries ((2 * (((13 : ℕ+) : ℕ) : ℤ) ^ 2 -
          paramAlpha ((13 : ℕ+) : ℕ) 2 3 1 k) / 3) ((13 : ℕ+) ^ 2) *
        quintupleSeries ((paramBeta ((13 : ℕ+) : ℕ) 2 3 k -
          (((13 : ℕ+) : ℕ) : ℤ) ^ 2) / 3) ((13 : ℕ+) ^ 2)) =
    (redSign (2 - 2 * k) * redSign (3 * k + 2)) •
      (single (6 * k + k * (3 * k - 1) / 2 * 13 + redShift (2 - 2 * k) + redShift (3 * k + 2)) 1 *
        (quintupleSeries (redArg (2 - 2 * k)) 169 * quintupleSeries (redArg (3 * k + 2)) 169)) := by
  trans single (6 * k + k * (3 * k - 1) / 2 * 13) 1 *
    (quintupleSeries (13 * (2 - 2 * k)) 169 * quintupleSeries (13 * (3 * k + 2)) 169)
  · rw [paramGamma_def, (two_mul_sq_sub_paramAlpha_ediv_three (p := ((13 : ℕ+) : ℕ)) (by decide)
        (m := 2) (n := 3) (by decide) (by decide) (by decide) 1 k).2.2,
      (paramBeta_sub_sq_ediv_three (p := ((13 : ℕ+) : ℕ)) (by decide)
        (m := 2) (n := 3) (by decide) (by decide) (by decide) k).2.2,
      show ((13 : ℕ+) ^ 2 : ℕ+) = 169 by decide, show (((13 : ℕ+) : ℕ) : ℤ) = 13 from rfl]
    exact congrArg₂ (· * ·) (congrArg (fun e ↦ (single e (1 : ℤ) : ℤ⸨X⸩)) (by ring))
      (congrArg₂ (· * ·) (congrArg (fun e ↦ quintupleSeries (R := ℤ) e 169) (by norm_num; ring))
        (congrArg (fun e ↦ quintupleSeries (R := ℤ) e 169) (by norm_num; ring)))
  · rw [reduce_quintuple_169 (2 - 2 * k), reduce_quintuple_169 (3 * k + 2),
      smul_mul_smul_comm, mul_smul_comm]; congr 1
    rw [mul_assoc (single _ 1), mul_left_comm _ (single (redShift (3 * k + 2)) 1), ← mul_assoc,
      ← mul_assoc, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one]

private lemma tsum_of_hasAbsLaurentSum_nonneg {𝕜 : Type*} [NormedField 𝕜]
    {F : ℤ⸨X⸩} {q S : 𝕜} (hF : HasAbsLaurentSum F q S) (hneg : ∀ n : ℤ, n < 0 → F.coeff n = 0) :
    (∑' k : ℕ, (F.coeff k : 𝕜) * q ^ k) = S := by
  have hzero : ∀ n : ℤ, n ∉ Set.range (Nat.cast : ℕ → ℤ) → (F.coeff n : 𝕜) * q ^ n = 0 :=
    fun n hn ↦ by
      rw [hneg n (by by_contra hge; exact hn ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩),
        Int.cast_zero, zero_mul]
  exact (((Nat.cast_injective.hasSum_iff hzero).mpr hF.2).congr_fun fun k ↦ by
    dsimp only [Function.comp_apply]; rw [zpow_natCast]).tsum_eq

/-- Explicit 13-term formal Laurent dissection of `quintuplePairSeries 13 2 3 1` in `ℤ⸨X⸩`. -/
theorem quintuplePairSeries_p13_dissect : quintuplePairSeries 13 2 3 1 =
    quintupleSeries 26 169 ^ 2 - single 27 1 * (quintupleSeries 52 169 * quintupleSeries 78 169) -
      single 2 1 * quintupleSeries 39 169 ^ 2 -
      single 3 1 * (quintupleSeries 13 169 * quintupleSeries 39 169) +
      single 17 1 * (quintupleSeries 52 169 * quintupleSeries 65 169) +
      single 5 1 * (quintupleSeries 26 169 * quintupleSeries 52 169) +
      single 19 1 * (quintupleSeries 0 169 * quintupleSeries 65 169) -
      single 7 1 * (quintupleSeries 13 169 * quintupleSeries 52 169) -
      single 34 1 * (quintupleSeries 65 169 * quintupleSeries 78 169) +
      single 9 1 * (quintupleSeries 0 169 * quintupleSeries 13 169) -
      single 23 1 * (quintupleSeries 39 169 * quintupleSeries 78 169) -
      single 24 1 * (quintupleSeries 13 169 * quintupleSeries 78 169) +
      single 12 1 * (quintupleSeries 26 169 * quintupleSeries 65 169) := by
  rw [quintuplePairSeries_dissect_one_mod_twelve_two 13 (by decide) (by decide) (m := 2) (n := 3)
    (by decide) (by decide) (by decide) 1, show Finset.range ((13 : ℕ+) : ℕ) = Finset.range 13
    from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, p13_summand_eval]
  norm_num [redSign, redShift, redArg, one_zsmul, neg_one_zsmul, HahnSeries.single_zero_one,
    LaurentSeries.quintupleSeries_zero]; ring

/-- Analytic 13-term dissection of $Q(q^2, q^{13}) Q(q^3, q^{13})$ for `‖q‖ < 1` and `q ≠ 0`. -/
theorem quintupleProd_p13_dissect {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    quintupleProd (q ^ 2) (q ^ 13) * quintupleProd (q ^ 3) (q ^ 13) =
      quintupleProd (q ^ 26) (q ^ 169) ^ 2 -
        q ^ 27 * (quintupleProd (q ^ 52) (q ^ 169) * quintupleProd (q ^ 78) (q ^ 169)) -
        q ^ 2 * quintupleProd (q ^ 39) (q ^ 169) ^ 2 -
        q ^ 3 * (quintupleProd (q ^ 13) (q ^ 169) * quintupleProd (q ^ 39) (q ^ 169)) +
        q ^ 17 * (quintupleProd (q ^ 52) (q ^ 169) * quintupleProd (q ^ 65) (q ^ 169)) +
        q ^ 5 * (quintupleProd (q ^ 26) (q ^ 169) * quintupleProd (q ^ 52) (q ^ 169)) +
        q ^ 19 * (quintupleProd 1 (q ^ 169) * quintupleProd (q ^ 65) (q ^ 169)) -
        q ^ 7 * (quintupleProd (q ^ 13) (q ^ 169) * quintupleProd (q ^ 52) (q ^ 169)) -
        q ^ 34 * (quintupleProd (q ^ 65) (q ^ 169) * quintupleProd (q ^ 78) (q ^ 169)) +
        q ^ 9 * (quintupleProd 1 (q ^ 169) * quintupleProd (q ^ 13) (q ^ 169)) -
        q ^ 23 * (quintupleProd (q ^ 39) (q ^ 169) * quintupleProd (q ^ 78) (q ^ 169)) -
        q ^ 24 * (quintupleProd (q ^ 13) (q ^ 169) * quintupleProd (q ^ 78) (q ^ 169)) +
        q ^ 12 * (quintupleProd (q ^ 26) (q ^ 169) * quintupleProd (q ^ 65) (q ^ 169)) := by
  have hL := hasAbsLaurentSum_quintuplePairSeries hq hq0 13 2 3 1
  rw [show (1 : ℤ) * 2 = (2 : ℕ) by decide, show (1 : ℤ) * 3 = (3 : ℕ) by decide, zpow_natCast,
    zpow_natCast, show ((13 : ℕ+) : ℕ) = 13 from rfl, quintuplePairSeries_p13_dissect] at hL
  have hQ (a : ℕ) := by simpa [zpow_natCast] using hasAbsLaurentSum_quintupleSeries hq hq0 a 169
  have hS (e : ℕ) := by simpa [zpow_natCast] using hasAbsLaurentSum_single (e : ℤ) 1 q
  have hT (e a b : ℕ) := hasAbsLaurentSum_mul hq0 (hS e) (hasAbsLaurentSum_mul hq0 (hQ a) (hQ b))
  rw [← pow_zero q]
  exact hL.2.unique (hasAbsLaurentSum_add (hasAbsLaurentSum_sub (hasAbsLaurentSum_sub
    (hasAbsLaurentSum_add (hasAbsLaurentSum_sub (hasAbsLaurentSum_sub (hasAbsLaurentSum_add
      (hasAbsLaurentSum_add (hasAbsLaurentSum_add (hasAbsLaurentSum_sub (hasAbsLaurentSum_sub
        (hasAbsLaurentSum_sub (hasAbsLaurentSum_pow hq0 (hQ 26) 2) (hT 27 52 78))
        (hasAbsLaurentSum_mul hq0 (hS 2) (hasAbsLaurentSum_pow hq0 (hQ 39) 2))) (hT 3 13 39))
        (hT 17 52 65)) (hT 5 26 52)) (hT 19 0 65)) (hT 7 13 52)) (hT 34 65 78)) (hT 9 0 13))
    (hT 23 39 78)) (hT 24 13 78)) (hT 12 26 65)).2

/-- Allowed part set $A$ for the $p = 13$, $b = 1$ quintuple quotient. -/
@[expose] def partSetA13 (m : ℕ) : Prop :=
  0 < m ∧ m % 26 ∈ ([2, 3, 7, 9, 10, 11, 15, 16, 17, 19, 23, 24] : List ℕ)
instance instDecidablePredPartSetA13 : DecidablePred partSetA13 :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∈ _))
theorem partSetA13_iff_modEq (m : ℕ) : partSetA13 m ↔ 0 < m ∧
    ((m : ℤ) ≡ 2 [ZMOD 26] ∨ (m : ℤ) ≡ -2 [ZMOD 26] ∨ (m : ℤ) ≡ 3 [ZMOD 26] ∨
      (m : ℤ) ≡ -3 [ZMOD 26] ∨ (m : ℤ) ≡ 7 [ZMOD 26] ∨ (m : ℤ) ≡ -7 [ZMOD 26] ∨
      (m : ℤ) ≡ 9 [ZMOD 26] ∨ (m : ℤ) ≡ -9 [ZMOD 26] ∨ (m : ℤ) ≡ 10 [ZMOD 26] ∨
      (m : ℤ) ≡ -10 [ZMOD 26] ∨ (m : ℤ) ≡ 11 [ZMOD 26] ∨ (m : ℤ) ≡ -11 [ZMOD 26]) := by
  unfold partSetA13; simp only [Int.ModEq, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Allowed part set $B$ for the first bi-partition factor of $p_{13, 5}(k)$. -/
@[expose] def partSetB13 (m : ℕ) : Prop :=
  0 < m ∧ m % 26 ∉ ([0, 2, 9, 11, 13, 15, 17, 24] : List ℕ)
instance instDecidablePredPartSetB13 : DecidablePred partSetB13 :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∉ _))
theorem partSetB13_iff_modEq (m : ℕ) : partSetB13 m ↔ 0 < m ∧
    (m : ℤ) % 26 ≠ 0 ∧ ¬ ((m : ℤ) ≡ 2 [ZMOD 26]) ∧ ¬ ((m : ℤ) ≡ -2 [ZMOD 26]) ∧
      ¬ ((m : ℤ) ≡ 9 [ZMOD 26]) ∧ ¬ ((m : ℤ) ≡ -9 [ZMOD 26]) ∧
      ¬ ((m : ℤ) ≡ 11 [ZMOD 26]) ∧ ¬ ((m : ℤ) ≡ -11 [ZMOD 26]) ∧ ¬ ((m : ℤ) ≡ 13 [ZMOD 26]) := by
  unfold partSetB13; simp only [Int.ModEq, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Allowed part set $C$ for the second bi-partition factor of $p_{13, 5}(k)$. -/
@[expose] def partSetC13 (m : ℕ) : Prop :=
  0 < m ∧ m % 26 ∉ ([0, 4, 5, 9, 13, 17, 21, 22] : List ℕ)
instance instDecidablePredPartSetC13 : DecidablePred partSetC13 :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∉ _))
theorem partSetC13_iff_modEq (m : ℕ) : partSetC13 m ↔ 0 < m ∧
    (m : ℤ) % 26 ≠ 0 ∧ ¬ ((m : ℤ) ≡ 4 [ZMOD 26]) ∧ ¬ ((m : ℤ) ≡ -4 [ZMOD 26]) ∧
      ¬ ((m : ℤ) ≡ 5 [ZMOD 26]) ∧ ¬ ((m : ℤ) ≡ -5 [ZMOD 26]) ∧
      ¬ ((m : ℤ) ≡ 9 [ZMOD 26]) ∧ ¬ ((m : ℤ) ≡ -9 [ZMOD 26]) ∧ ¬ ((m : ℤ) ≡ 13 [ZMOD 26]) := by
  unfold partSetC13; simp only [Int.ModEq, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Formal generating-series identity equating `quintupleQuotientSeries 13 2 3 1` with the signed
distinct-partition series on `partSetA13`. -/
theorem quintupleQuotientSeries_p13_eq_distinctSigned : quintupleQuotientSeries 13 2 3 1 =
    (PowerSeries.distinctSignedPartitionSeries partSetA13 : ℤ⸨X⸩) := by
  have h13 : ((13 : ℕ+) : ℕ) = 13 := rfl
  rw [show quintupleQuotientSeries 13 2 3 1 = (quintupleSeries ((2 : ℕ) : ℤ) 13 *
        LaurentSeries.expand ℤ 13 (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩)) *
      (quintupleSeries ((3 : ℕ) : ℤ) 13 *
        LaurentSeries.expand ℤ 13 (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩)) by
      rw [quintupleQuotientSeries_def, quintuplePairSeries_def]; norm_num; ring,
    quintuple_mul_expand_partition_eq_distinctSigned (p := 13) (l := 2) (by decide) (by decide)
      (by decide),
    quintuple_mul_expand_partition_eq_distinctSigned (p := 13) (l := 3) (by decide) (by decide)
      (by decide), ← PowerSeries.coe_mul]; congr 1
  rw [← PowerSeries.distinctSignedPartitionSeries_or_of_disjoint (fun m ⟨h1, h2⟩ ↦ by
    simp only [h13, show 2 * 13 = 26 by decide, List.mem_cons, List.not_mem_nil,
      or_false] at h1 h2; omega)]
  exact PowerSeries.distinctSignedPartitionSeries_congr fun m _ ↦ by
    unfold partSetA13; simp only [h13, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Negative-degree coefficients of `quintupleQuotientSeries 13 2 3 1` vanish. -/
theorem coeffB_p13_of_neg {t : ℤ} (ht : t < 0) : coeffB 13 2 3 1 t = 0 := by
  rw [coeffB_def, quintupleQuotientSeries_p13_eq_distinctSigned, HahnSeries.ofPowerSeries_apply,
    HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, rfl⟩; exact absurd ht (not_lt.mpr (Nat.cast_nonneg n))

/-- Nonnegative-degree coefficients of `quintupleQuotientSeries 13 2 3 1` equal
`distinctSignedDiff partSetA13 k`. -/
theorem coeffB_p13_eq_distinctSignedDiff (k : ℕ) :
    coeffB 13 2 3 1 (k : ℤ) = distinctSignedDiff partSetA13 k := by
  rw [coeffB_def, quintupleQuotientSeries_p13_eq_distinctSigned,
    LaurentSeries.coeff_coe_powerSeries, coeff_distinctSignedPartitionSeries_eq_distinctSignedDiff]

/-- Analytic generating-series identity for
$Q(q^2, q^{13}) Q(q^3, q^{13}) / (q^{13}; q^{13})_\infty^2$. -/
theorem quintupleProd_quotient_p13_eq_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    quintupleProd (q ^ 2) (q ^ 13) * quintupleProd (q ^ 3) (q ^ 13) /
        TauCeti.qPochhammerInf (q ^ 13) (q ^ 13) ^ 2 =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 13) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 13) *
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 13) * TauCeti.qPochhammerInf (q ^ 11) (q ^ 13)) *
      (TauCeti.qPochhammerInf (q ^ 7) (q ^ 26) * TauCeti.qPochhammerInf (q ^ 9) (q ^ 26) *
        TauCeti.qPochhammerInf (q ^ 17) (q ^ 26) * TauCeti.qPochhammerInf (q ^ 19) (q ^ 26)) ∧
    quintupleProd (q ^ 2) (q ^ 13) * quintupleProd (q ^ 3) (q ^ 13) /
        TauCeti.qPochhammerInf (q ^ 13) (q ^ 13) ^ 2 =
      ∑' k : ℕ, (distinctSignedDiff partSetA13 k : 𝕜) * q ^ k := by
  refine ⟨?_, ?_⟩
  · have hqp : ‖q ^ 13‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqp hqp
    have hq2 := quintupleProd_nat_eq_poch hq0 (l := 2) (P := 13) (by decide)
    have hq3 := quintupleProd_nat_eq_poch hq0 (l := 3) (P := 13) (by decide)
    simp only [zpow_natCast] at hq2 hq3; rw [hq2, hq3]; norm_num; field_simp [hne]
  · have hbil := hasAbsLaurentSum_quintupleQuotientSeries hq hq0 13 2 3 1
    simp only [one_mul, zpow_ofNat, show ((13 : ℕ+) : ℕ) = 13 from rfl] at hbil
    rw [← tsum_of_hasAbsLaurentSum_nonneg hbil fun n hn ↦ by
        rw [coeff_quintupleQuotientSeries, coeffB_p13_of_neg hn]]
    exact tsum_congr fun k ↦ by rw [coeff_quintupleQuotientSeries, coeffB_p13_eq_distinctSignedDiff]

/-- Combinatorial vanishing $D_A(13 k + 6) = 0$ and $D_A(13 k + 9) = 0$ for all `k : ℕ`. -/
theorem distinctSignedDiff_p13_vanishing (k : ℕ) :
    distinctSignedDiff partSetA13 (13 * k + 6) = 0 ∧
      distinctSignedDiff partSetA13 (13 * k + 9) = 0 := by
  have hpair := fun t : ℤ ↦ coeffA_eq_zero_one_mod_twelve 13 (by decide) (by decide)
    (m := 2) (n := 3) (b := 1) (w := 9) (by decide) (by decide) (by decide) t
  have hcomp (r : ℤ) (hr : ∀ t : ℤ, coeffA 13 2 3 1 (((13 : ℕ+) : ℤ) * t + r) = 0) :
      (quintupleQuotientSeries 13 2 3 1).coeff (((13 : ℕ+) : ℤ) * (k : ℤ) + r) = 0 :=
    (LaurentSeries.dissectComponent_eq_zero_iff 13 r _).mp (by
      rw [quintupleQuotientSeries_def, sq, ← map_mul, LaurentSeries.dissectComponent_mul_expand,
        (LaurentSeries.dissectComponent_eq_zero_iff 13 r _).mpr
          (fun t ↦ by rw [← coeffA_def]; exact hr t), zero_mul]) k
  rw [← coeffB_p13_eq_distinctSignedDiff, ← coeffB_p13_eq_distinctSignedDiff, coeffB_def,
    coeffB_def, show ((13 * k + 6 : ℕ) : ℤ) = ((13 : ℕ+) : ℤ) * (k : ℤ) + 6 by push_cast; rfl,
    show ((13 * k + 9 : ℕ) : ℤ) = ((13 : ℕ+) : ℤ) * (k : ℤ) + 9 by push_cast; rfl]
  exact ⟨hcomp 6 fun t ↦ by simpa using (hpair t).2, hcomp 9 fun t ↦ by simpa using (hpair t).1⟩

/-- Concrete count `(evenDistinctPartitions partSetA13 74).card = 158`. -/
theorem card_evenDistinctPartitions_p13_74 : (evenDistinctPartitions partSetA13 74).card = 158 := by
  rw [card_evenDistinctPartitions_eq]; decide
/-- Concrete count `(oddDistinctPartitions partSetA13 74).card = 158`. -/
theorem card_oddDistinctPartitions_p13_74 : (oddDistinctPartitions partSetA13 74).card = 158 := by
  rw [card_oddDistinctPartitions_eq]; decide
/-- Concrete evaluation $D_A(74) = 0$ at `74 = 13 * 5 + 9`. -/
theorem distinctSignedDiff_p13_74 : distinctSignedDiff partSetA13 74 = 0 := by
  rw [distinctSignedDiff_def, card_evenDistinctPartitions_p13_74,
    card_oddDistinctPartitions_p13_74]; rfl

/-- Bi-partition count $p_{13, 5}(k)$ for pairs of restricted partitions in `partSetB13` and
`partSetC13` of total weight `k`. -/
def biPartitionCount13_5 (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1),
  (Nat.Partition.restricted i partSetB13).card * (Nat.Partition.restricted (k - i) partSetC13).card
theorem biPartitionCount13_5_def (k : ℕ) : biPartitionCount13_5 k = ∑ i ∈ Finset.range (k + 1),
    (Nat.Partition.restricted i partSetB13).card *
      (Nat.Partition.restricted (k - i) partSetC13).card := by rfl

/-- Cartesian-product finset form of `biPartitionCount13_5`. -/
theorem biPartitionCount13_5_eq_sum_card_product (k : ℕ) :
    biPartitionCount13_5 k = ∑ i ∈ Finset.range (k + 1),
      (Nat.Partition.restricted i partSetB13 ×ˢ
        Nat.Partition.restricted (k - i) partSetC13).card := by
  rw [biPartitionCount13_5_def]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_product _ _).symm

private lemma qdiv_p13_two_and_four :
    quintupleDivQPoch 13 2 = (PowerSeries.restrictedPartitionSeries partSetB13 : ℤ⸨X⸩) ∧
      quintupleDivQPoch 13 4 = (PowerSeries.restrictedPartitionSeries partSetC13 : ℤ⸨X⸩) := by
  refine ⟨?_, ?_⟩ <;> rw [quintupleDivQPoch_eq_restricted_mod (by decide) (by decide)
    (by decide) (by decide)] <;> congr 1 <;> refine PowerSeries.restrictedPartitionSeries_congr
      fun m _ ↦ ?_
  · unfold partSetB13; simp only [show ((13 : ℕ+) : ℕ) = 13 from rfl, List.mem_cons,
      List.not_mem_nil, or_false]; omega
  · unfold partSetC13; simp only [show ((13 : ℕ+) : ℕ) = 13 from rfl, List.mem_cons,
      List.not_mem_nil, or_false]; omega

/-- Formal $(13, 5)$-dissection of `quintupleQuotientSeries 13 2 3 1`. -/
theorem dissect_five_quintupleQuotientSeries_p13 :
    dissect 13 5 (quintupleQuotientSeries 13 2 3 1) =
      ((PowerSeries.restrictedPartitionSeries partSetB13 *
          PowerSeries.restrictedPartitionSeries partSetC13 : ℤ⟦X⟧) : ℤ⸨X⸩) := by
  have hd := dissectComponent_one_mod_twelve_two 13 (by decide) (by decide) (m := 2) (n := 3)
    (b := 1) (r := 5) (κ := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [p13_summand_eval 3] at hd; norm_num [redSign, redShift, redArg, one_zsmul] at hd
  have hdis_pair : dissect 13 5 (quintuplePairSeries 13 2 3 1) =
      quintupleSeries 2 13 * quintupleSeries 4 13 := by
    have hd1 : dissect 13 5 (dissectComponent 13 5 (quintuplePairSeries 13 2 3 1)) =
        dissect 13 5 (quintuplePairSeries 13 2 3 1) := by
      ext k; rw [LaurentSeries.coeff_dissect, LaurentSeries.coeff_dissectComponent,
        ite_eq_left ⟨k, by ring⟩, LaurentSeries.coeff_dissect]
    rw [← hd1, hd, mul_comm (quintupleSeries 52 169), show quintupleSeries (R := ℤ) 26 169 *
        quintupleSeries 52 169 = LaurentSeries.expand ℤ 13 (quintupleSeries 2 13 *
          quintupleSeries 4 13) by
      rw [map_mul, LaurentSeries.quintupleSeries_expand, LaurentSeries.quintupleSeries_expand]
      rfl, LaurentSeries.dissect_single_mul_expand, ite_eq_left (by decide),
      show (5 - 5 : ℤ) / ((13 : ℕ+) : ℤ) = 0 by decide, HahnSeries.single_zero_one, one_mul]
  have hpart : (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) =
      (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩) := QSeries.eq_of_hasAbsLaurentSum_complex
    (fun _ _ hq ↦ QSeries.hasAbsLaurentSum_partitionSeries hq)
    (fun _ _ hq ↦ by
      simpa using QSeries.hasAbsLaurentSum_invQPochInfSeries Nat.one_pos Nat.one_pos hq)
  rw [quintupleQuotientSeries_def, sq, ← map_mul, LaurentSeries.dissect_mul_expand, hdis_pair,
    hpart, show (quintupleSeries 2 13 * quintupleSeries 4 13) *
        ((PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩) * (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩)) =
      quintupleDivQPoch 13 2 * quintupleDivQPoch 13 4 by
      simp only [quintupleDivQPoch_def, Nat.cast_ofNat]; ring,
    qdiv_p13_two_and_four.1, qdiv_p13_two_and_four.2, PowerSeries.coe_mul]

/-- Combinatorial bi-partition identity $D_A(13 k + 5) = p_{13, 5}(k)$ for all `k : ℕ`. -/
theorem distinctSignedDiff_p13_mod_five (k : ℕ) :
    distinctSignedDiff partSetA13 (13 * k + 5) = (biPartitionCount13_5 k : ℤ) := by
  rw [← coeffB_p13_eq_distinctSignedDiff, coeffB_def,
    show ((13 * k + 5 : ℕ) : ℤ) = ((13 : ℕ+) : ℤ) * (k : ℤ) + 5 by push_cast; rfl,
    ← LaurentSeries.coeff_dissect 13 5 _ (k : ℤ), dissect_five_quintupleQuotientSeries_p13,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, biPartitionCount13_5_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [PowerSeries.coeff_restrictedPartitionSeries, Nat.cast_mul]

/-- Analytic generating-series identity for the $5 \pmod{13}$ component. -/
theorem tsum_distinctSignedDiff_p13_mod_five {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' k : ℕ, (distinctSignedDiff partSetA13 (13 * k + 5) : 𝕜) * q ^ k) =
        ∑' k : ℕ, (biPartitionCount13_5 k : 𝕜) * q ^ k ∧
      (∑' k : ℕ, (distinctSignedDiff partSetA13 (13 * k + 5) : 𝕜) * q ^ k) =
        ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 13) * TauCeti.qPochhammerInf (q ^ 11) (q ^ 13) *
            TauCeti.qPochhammerInf (q ^ 13) (q ^ 13)) *
          (TauCeti.qPochhammerInf (q ^ 9) (q ^ 26) * TauCeti.qPochhammerInf (q ^ 17) (q ^ 26)) /
          TauCeti.qPochhammerInf q q) *
        ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 13) * TauCeti.qPochhammerInf (q ^ 9) (q ^ 13) *
            TauCeti.qPochhammerInf (q ^ 13) (q ^ 13)) *
          (TauCeti.qPochhammerInf (q ^ 5) (q ^ 26) * TauCeti.qPochhammerInf (q ^ 21) (q ^ 26)) /
          TauCeti.qPochhammerInf q q) := by
  refine ⟨tsum_congr fun k ↦ by rw [distinctSignedDiff_p13_mod_five, Int.cast_natCast], ?_⟩
  have hqdiv (l : ℕ) : HasAbsLaurentSum (quintupleDivQPoch 13 l) q
      (quintupleProd (q ^ l) (q ^ 13) / TauCeti.qPochhammerInf q q) := by
    simpa [pow_one, zpow_natCast, ← quintupleDivQPoch_def, ← div_eq_mul_inv] using
      hasAbsLaurentSum_mul hq0 (hasAbsLaurentSum_quintupleSeries hq hq0 (l : ℤ) 13)
        (QSeries.hasAbsLaurentSum_invQPochInfSeries (𝕜 := 𝕜) Nat.one_pos Nat.one_pos hq)
  have hprod := hasAbsLaurentSum_mul hq0 (hqdiv 2) (hqdiv 4)
  rw [qdiv_p13_two_and_four.1, qdiv_p13_two_and_four.2, ← PowerSeries.coe_mul,
    ← dissect_five_quintupleQuotientSeries_p13] at hprod
  have hq2 := quintupleProd_nat_eq_poch hq0 (l := 2) (P := 13) (by decide)
  have hq4 := quintupleProd_nat_eq_poch hq0 (l := 4) (P := 13) (by decide)
  simp only [zpow_natCast] at hq2 hq4
  rw [tsum_congr fun k ↦ by
      rw [← coeffB_p13_eq_distinctSignedDiff,
        show ((13 * k + 5 : ℕ) : ℤ) = ((13 : ℕ+) : ℤ) * (k : ℤ) + 5 by push_cast; rfl,
        ← coeff_quintupleQuotientSeries, ← LaurentSeries.coeff_dissect 13 5 _ (k : ℤ)],
    tsum_of_hasAbsLaurentSum_nonneg hprod fun n hn ↦ by
      rw [LaurentSeries.coeff_dissect, coeff_quintupleQuotientSeries,
        coeffB_p13_of_neg (by show ((13 : ℕ+) : ℤ) * n + 5 < 0; change 13 * n + 5 < 0; omega)],
    hq2, hq4]; norm_num; ring

/-- Concrete count `(evenDistinctPartitions partSetA13 96).card = 609`. -/
theorem card_evenDistinctPartitions_p13_96 : (evenDistinctPartitions partSetA13 96).card = 609 := by
  rw [card_evenDistinctPartitions_eq]; decide
/-- Concrete count `(oddDistinctPartitions partSetA13 96).card = 547`. -/
theorem card_oddDistinctPartitions_p13_96 : (oddDistinctPartitions partSetA13 96).card = 547 := by
  rw [card_oddDistinctPartitions_eq]; decide
/-- Concrete evaluation $D_A(96) = 609 - 547 = 62$ at `96 = 13 * 7 + 5`. -/
theorem distinctSignedDiff_p13_96 : distinctSignedDiff partSetA13 96 = 62 := by
  rw [distinctSignedDiff_def, card_evenDistinctPartitions_p13_96,
    card_oddDistinctPartitions_p13_96]; rfl
/-- Concrete evaluation $p_{13, 5}(7) = 62$ matching $D_A(96) = 62$. -/
theorem biPartitionCount13_5_seven : biPartitionCount13_5 7 = 62 := by
  have h : ∀ i ∈ Finset.range 8, (Nat.Partition.restricted i partSetB13).card *
      (Nat.Partition.restricted (7 - i) partSetC13).card =
      ((dpRestrictedList (fun m ↦ decide (partSetB13 m)) 7).getD i 0).toNat *
        ((dpRestrictedList (fun m ↦ decide (partSetC13 m)) 7).getD (7 - i) 0).toNat := fun i hi ↦ by
    rw [Finset.mem_range] at hi; rw [card_restricted_eq_dp partSetB13 (N := 7) (by omega),
      card_restricted_eq_dp partSetC13 (N := 7) (by omega)]
  rw [biPartitionCount13_5_def, Finset.sum_congr rfl h]; decide

end Papers.arxiv_2603_04666
