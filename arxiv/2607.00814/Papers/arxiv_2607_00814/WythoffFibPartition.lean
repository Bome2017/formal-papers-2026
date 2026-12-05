module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Martínez, Iker Malaina,
   "Wythoff-Fibonacci Sequences and a Perturbed Greedy Almost-involution",
   arXiv:2607.00814 (v1, 2026-07-01), https://arxiv.org/abs/2607.00814v1. Original paper
   copyright (c) 2026 Luis Martínez, Iker Malaina, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00814.WythoffFibDefs

import Mathlib.Tactic.Linarith

/-!
# Wythoff–Fibonacci Partition of the Positive Integers and Strict Monotonicity

This module completes Section 2 of Martínez and Malaina (`arXiv:2607.00814v1`) under standard Lean
axioms, proving Fibonacci preimage characterizations and predecessor floor identities for the
classical Wythoff sequences, closed-form evaluations of $\mathrm{LWF}$ and $\mathrm{UWF}$ on and
off $\mathfrak{F}$, Theorem 2.1 (`\label{asbsp}`, showing that $A^\star$ and $B^\star$ partition
$\mathbb{N}_{\ge 1}$ via the four-set decomposition $S_1, S_2, S_3, S_4$), Fibonacci parity
membership for $k \ge 5$, strict monotonicity, and index uniqueness.

## Main declarations

* `Papers.arxiv_2607_00814.natSeq_goldenRatio_eq_fib_iff`,
  `Papers.arxiv_2607_00814.natSeq_goldenRatio_sq_eq_fib_iff`,
  `Papers.arxiv_2607_00814.notMem_fibSet_one_of_four_le_of_notMem`,
  `Papers.arxiv_2607_00814.natSeq_goldenRatio_fib_sub_one`,
  `Papers.arxiv_2607_00814.natSeq_goldenRatio_sub_one_fib_sub_one`: Fibonacci preimages,
  non-Fibonacci closure, and Fibonacci-predecessor Wythoff floors.
* `Papers.arxiv_2607_00814.lowerWythoffFib_fib_even`,
  `Papers.arxiv_2607_00814.lowerWythoffFib_fib_odd`,
  `Papers.arxiv_2607_00814.lowerWythoffFib_of_not_mem_fib`,
  `Papers.arxiv_2607_00814.upperWythoffFib_fib_even`,
  `Papers.arxiv_2607_00814.upperWythoffFib_fib_odd`,
  `Papers.arxiv_2607_00814.upperWythoffFib_of_not_mem_fib`,
  `Papers.arxiv_2607_00814.lowerWythoffFib_fib_eq_upper_wythoff`,
  `Papers.arxiv_2607_00814.upperWythoffFib_fib_eq_lower_wythoff`: closed-form evaluations of
  $\mathrm{LWF}$ and $\mathrm{UWF}$ on and off $\mathfrak{F}$.
* `Papers.arxiv_2607_00814.lowerWythoffFib_image_ge_three_eq`,
  `Papers.arxiv_2607_00814.upperWythoffFib_image_ge_three_eq`,
  `Papers.arxiv_2607_00814.lowerWythoffFibSet_partition_ge_five`,
  `Papers.arxiv_2607_00814.lowerWythoffFibSet_disjoint_upperWythoffFibSet`,
  `Papers.arxiv_2607_00814.lowerWythoffFibSet_union_upperWythoffFibSet`,
  `Papers.arxiv_2607_00814.mem_lowerWythoffFibSet_fib_iff`,
  `Papers.arxiv_2607_00814.mem_upperWythoffFibSet_fib_iff`,
  `Papers.arxiv_2607_00814.strictMonoOn_lowerWythoffFib`,
  `Papers.arxiv_2607_00814.strictMonoOn_upperWythoffFib`,
  `Papers.arxiv_2607_00814.existsUnique_wythoffFib`: the $S_1, S_2, S_3, S_4$ decomposition,
  complementary partition of $\mathbb{N}_{\ge 1}$ by $A^\star$ and $B^\star$, Fibonacci parity
  membership, strict monotonicity, and unique-index representation.

## Source correspondence

* Theorem 2.1 (`\label{asbsp}`, `paper.tex`, lines 135–136 and
  148–151):
  `Papers.arxiv_2607_00814.lowerWythoffFib_image_ge_three_eq`,
  `Papers.arxiv_2607_00814.upperWythoffFib_image_ge_three_eq`,
  `Papers.arxiv_2607_00814.disjoint_lowerWythoffFib_upperWythoffFib_ge_three`,
  `Papers.arxiv_2607_00814.lowerWythoffFibSet_partition_ge_five`,
  `Papers.arxiv_2607_00814.lowerWythoffFibSet_disjoint_upperWythoffFibSet`,
  `Papers.arxiv_2607_00814.lowerWythoffFibSet_union_upperWythoffFibSet`,
  `Papers.arxiv_2607_00814.existsUnique_wythoffFib`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_00814

/-!
## Fibonacci preimages and predecessor floor identities
-/

section PreimagesAndPredecessors

private lemma odd_sub_one_of_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) : Odd (k - 1) := by
  obtain ⟨m, rfl⟩ := he
  exact ⟨m - 1, by omega⟩

private lemma odd_sub_two_of_odd {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) : Odd (k - 2) := by
  obtain ⟨m, rfl⟩ := ho
  exact ⟨m - 1, by omega⟩

private lemma four_le_of_three_le_fib {k : ℕ} (h : 3 ≤ Nat.fib k) : 4 ≤ k := by
  by_contra hk
  interval_cases k
  · simp at h
  · simp at h
  · simp at h
  · have hf3 : Nat.fib 3 = 2 := by decide
    omega

private lemma five_le_of_four_le_fib {k : ℕ} (h : 4 ≤ Nat.fib k) : 5 ≤ k := by
  by_contra hk
  interval_cases k
  · simp at h
  · simp at h
  · simp at h
  · have hf3 : Nat.fib 3 = 2 := by decide
    omega
  · have hf4 : Nat.fib 4 = 3 := by decide
    omega

/-- Exact characterization of Fibonacci values in the lower Wythoff sequence: for $k \ge 4$,
$a(n) = F_k$ if and only if $k$ is even and $n = F_{k-1}$. -/
theorem natSeq_goldenRatio_eq_fib_iff {n k : ℕ} (hk : 4 ≤ k) :
    Beatty.natSeq Real.goldenRatio n = Nat.fib k ↔ Even k ∧ n = Nat.fib (k - 1) := by
  constructor
  · intro h
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Beatty.natSeq_zero] at h
        have := Nat.fib_pos.2 (by omega : 0 < k)
        omega
      · exact hn
    rcases Nat.even_or_odd k with he | ho
    · have ha := natSeq_goldenRatio_fib_odd (odd_sub_one_of_even (by omega) he)
      rw [show k - 1 + 1 = k by omega] at ha
      exact ⟨he, Beatty.natSeq_injective Real.one_lt_goldenRatio (h.trans ha.symm)⟩
    · have hb := natSeq_goldenRatio_sq_fib_odd (odd_sub_two_of_odd (by omega) ho)
      rw [show k - 2 + 2 = k by omega] at hb
      exact False.elim (Set.disjoint_left.1 Beatty.disjoint_natSeq_goldenRatio
        ⟨n, hn_pos, h⟩ ⟨Nat.fib (k - 2), Nat.fib_pos.2 (by omega), hb⟩)
  · rintro ⟨he, rfl⟩
    have ha := natSeq_goldenRatio_fib_odd (odd_sub_one_of_even (by omega) he)
    simpa [show k - 1 + 1 = k by omega] using ha

/-- Exact characterization of Fibonacci values in the upper Wythoff sequence: for $k \ge 3$,
$b(n) = F_k$ if and only if $k$ is odd and $n = F_{k-2}$. -/
theorem natSeq_goldenRatio_sq_eq_fib_iff {n k : ℕ} (hk : 3 ≤ k) :
    Beatty.natSeq (Real.goldenRatio ^ 2) n = Nat.fib k ↔ Odd k ∧ n = Nat.fib (k - 2) := by
  constructor
  · intro h
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Beatty.natSeq_zero] at h
        have := Nat.fib_pos.2 (by omega : 0 < k)
        omega
      · exact hn
    rcases Nat.even_or_odd k with he | ho
    · have ha := natSeq_goldenRatio_fib_odd (odd_sub_one_of_even (by omega) he)
      rw [show k - 1 + 1 = k by omega] at ha
      exact False.elim (Set.disjoint_left.1 Beatty.disjoint_natSeq_goldenRatio
        ⟨Nat.fib (k - 1), Nat.fib_pos.2 (by omega), ha⟩ ⟨n, hn_pos, h⟩)
    · have hb := natSeq_goldenRatio_sq_fib_odd (odd_sub_two_of_odd hk ho)
      rw [show k - 2 + 2 = k by omega] at hb
      exact ⟨ho, Beatty.natSeq_injective Beatty.holderConjugate_goldenRatio.symm.lt
        (h.trans hb.symm)⟩
  · rintro ⟨ho, rfl⟩
    have hb := natSeq_goldenRatio_sq_fib_odd (odd_sub_two_of_odd hk ho)
    simpa [show k - 2 + 2 = k by omega] using hb

/-- Non-Fibonacci closure for $n \ge 4$: if $n \ge 4$ and $n \notin \mathfrak{F}_1$, then neither
$a(n)$ nor $b(n)$ belongs to $\mathfrak{F}_1$. -/
theorem notMem_fibSet_one_of_four_le_of_notMem {n : ℕ} (hn : 4 ≤ n) (hnF : n ∉ fibSet 1) :
    Beatty.natSeq Real.goldenRatio n ∉ fibSet 1 ∧
      Beatty.natSeq (Real.goldenRatio ^ 2) n ∉ fibSet 1 := by
  have ha4 : Beatty.natSeq Real.goldenRatio 4 = 6 := Beatty.wythoff_small_values.1.2.2.2.2.1
  have hb4 : Beatty.natSeq (Real.goldenRatio ^ 2) 4 = 10 := by
    rw [Beatty.natSeq_goldenRatio_sq, ha4]
  constructor
  · intro hm
    obtain ⟨k, _, hfk⟩ := mem_fibSet_iff.1 hm
    have hge6 : 6 ≤ Beatty.natSeq Real.goldenRatio n :=
      ha4 ▸ (Beatty.natSeq_strictMono Real.one_lt_goldenRatio).monotone hn
    have hk5 : 5 ≤ k := five_le_of_four_le_fib (by omega)
    obtain ⟨_, rfl⟩ := (natSeq_goldenRatio_eq_fib_iff (by omega)).1 hfk.symm
    exact hnF (mem_fibSet_iff.2 ⟨k - 1, by omega, rfl⟩)
  · intro hm
    obtain ⟨k, _, hfk⟩ := mem_fibSet_iff.1 hm
    have hge10 : 10 ≤ Beatty.natSeq (Real.goldenRatio ^ 2) n :=
      hb4 ▸ (Beatty.natSeq_strictMono Beatty.holderConjugate_goldenRatio.symm.lt).monotone hn
    have hk5 : 5 ≤ k := five_le_of_four_le_fib (by omega)
    obtain ⟨_, rfl⟩ := (natSeq_goldenRatio_sq_eq_fib_iff (by omega)).1 hfk.symm
    exact hnF (mem_fibSet_iff.2 ⟨k - 2, by omega, rfl⟩)

/-- Lower Wythoff floor at Fibonacci predecessors for $k \ge 2$:
$\lfloor \varphi (F_k - 1) \rfloor_+ = F_{k+1} - 2$. -/
theorem natSeq_goldenRatio_fib_sub_one {k : ℕ} (hk : 2 ≤ k) :
    Beatty.natSeq Real.goldenRatio (Nat.fib k - 1) = Nat.fib (k + 1) - 2 := by
  have hfk1 : 1 ≤ Nat.fib k := Nat.fib_pos.2 (by omega)
  have hfk_succ2 : 2 ≤ Nat.fib (k + 1) := by
    have := Nat.fib_mono (by omega : 3 ≤ k + 1)
    have hf3 : Nat.fib 3 = 2 := by decide
    omega
  have hres := goldenRatio_mul_fib_eq k
  have h2sub : 2 - Real.goldenRatio = (Real.goldenRatio ^ 2)⁻¹ := by
    have hsq := Real.goldenRatio_sq
    exact eq_inv_of_mul_eq_one_left (by nlinarith)
  have hinv_le : (Real.goldenRatio ^ k)⁻¹ ≤ (Real.goldenRatio ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos Real.goldenRatio_pos 2) (pow_right_mono₀ Real.one_lt_goldenRatio.le hk)
  have hinv_nn : 0 ≤ (Real.goldenRatio ^ k)⁻¹ :=
    inv_nonneg.2 (pow_nonneg Real.goldenRatio_pos.le k)
  have h2inv_lt : 2 * (Real.goldenRatio ^ 2)⁻¹ < 1 := by
    have hsq := Real.goldenRatio_sq
    have h2 : 2 < Real.goldenRatio ^ 2 := by linarith [Real.one_lt_goldenRatio]
    rw [← div_eq_mul_inv, div_lt_one (pow_pos Real.goldenRatio_pos 2)]
    exact h2
  have herr_bounds :
      -(Real.goldenRatio ^ k)⁻¹ ≤ (-1 : ℝ) ^ (k + 1) * (Real.goldenRatio ^ k)⁻¹ ∧
        (-1 : ℝ) ^ (k + 1) * (Real.goldenRatio ^ k)⁻¹ ≤ (Real.goldenRatio ^ k)⁻¹ := by
    rcases Nat.even_or_odd (k + 1) with he | ho
    · rw [he.neg_one_pow, one_mul]; exact ⟨by linarith, le_rfl⟩
    · rw [ho.neg_one_pow, neg_one_mul]; exact ⟨le_rfl, by linarith⟩
  have hdiff : ((Nat.fib k - 1 : ℕ) : ℝ) * Real.goldenRatio =
      ((Nat.fib (k + 1) - 2 : ℕ) : ℝ) +
        ((2 - Real.goldenRatio) + (-1 : ℝ) ^ (k + 1) * (Real.goldenRatio ^ k)⁻¹) := by
    rw [Nat.cast_sub hfk1, Nat.cast_sub hfk_succ2, Nat.cast_one, Nat.cast_ofNat]
    linarith [hres]
  rw [Beatty.natSeq_def,
    Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le), hdiff]
  constructor <;> linarith

/-- Conjugate Wythoff floor at Fibonacci predecessors for $k \ge 2$:
$\lfloor (\varphi - 1)(F_k - 1) \rfloor_+ = F_{k-1} - 1$. -/
theorem natSeq_goldenRatio_sub_one_fib_sub_one {k : ℕ} (hk : 2 ≤ k) :
    Beatty.natSeq (Real.goldenRatio - 1) (Nat.fib k - 1) = Nat.fib (k - 1) - 1 := by
  rw [Beatty.natSeq_goldenRatio_sub_one, natSeq_goldenRatio_fib_sub_one hk]
  have := Nat.fib_pos.2 (by omega : 0 < k)
  have := Nat.fib_add_one (by omega : k ≠ 0)
  have := Nat.fib_pos.2 (by omega : 0 < k - 1)
  omega

end PreimagesAndPredecessors

/-!
## Closed-form evaluations of `lowerWythoffFib` and `upperWythoffFib`
-/

section Evaluations

/-- For $k \ge 4$, $\mathrm{LWF}(F_k) = b(F_{k-1})$. -/
theorem lowerWythoffFib_fib_eq_upper_wythoff {k : ℕ} (hk : 4 ≤ k) :
    lowerWythoffFib (Nat.fib k) =
      Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib (k - 1)) := by
  have hf4 : Nat.fib 4 = 3 := by decide
  have hge3 : 3 ≤ Nat.fib k := hf4 ▸ Nat.fib_mono hk
  have hz := intCast_lowerWythoffFib_of_three_le hge3
  rw [wythoffFibEps_fib (by omega), wythoff_fib_shift_lower (by omega)] at hz
  exact Int.ofNat.inj hz

/-- For $k \ge 3$, $\mathrm{UWF}(F_k) = a(F_{k+1})$. -/
theorem upperWythoffFib_fib_eq_lower_wythoff {k : ℕ} (hk : 3 ≤ k) :
    upperWythoffFib (Nat.fib k) =
      Beatty.natSeq Real.goldenRatio (Nat.fib (k + 1)) := by
  have hf3 : Nat.fib 3 = 2 := by decide
  have hge2 : 2 ≤ Nat.fib k := hf3 ▸ Nat.fib_mono hk
  have hz := intCast_upperWythoffFib_of_two_le hge2
  rw [wythoffFibEps_fib hk, wythoff_fib_shift_upper (by omega)] at hz
  exact Int.ofNat.inj hz

/-- For even $k \ge 4$, $\mathrm{LWF}(F_k) = F_{k+1}$. -/
theorem lowerWythoffFib_fib_even {k : ℕ} (hk : 4 ≤ k) (he : Even k) :
    lowerWythoffFib (Nat.fib k) = Nat.fib (k + 1) := by
  obtain ⟨m, rfl⟩ := he
  have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
  rw [lowerWythoffFib_fib_eq_upper_wythoff hk, natSeq_goldenRatio_sq_fib_odd hodd,
    show m + m - 1 + 2 = m + m + 1 by omega]

/-- For odd $k \ge 5$, $\mathrm{LWF}(F_k) = F_{k+1} - 1$. -/
theorem lowerWythoffFib_fib_odd {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) :
    lowerWythoffFib (Nat.fib k) = Nat.fib (k + 1) - 1 := by
  obtain ⟨m, rfl⟩ := ho
  have heven : Even (2 * m + 1 - 1) := ⟨m, by omega⟩
  rw [lowerWythoffFib_fib_eq_upper_wythoff (by omega),
    natSeq_goldenRatio_sq_fib_even heven, show 2 * m + 1 - 1 + 2 = 2 * m + 1 + 1 by omega]

/-- For $n \ge 3$ with $n \notin \mathfrak{F}_1$, $\mathrm{LWF}(n) = a(n)$. -/
theorem lowerWythoffFib_of_not_mem_fib {n : ℕ} (hn : 3 ≤ n) (hnF : n ∉ fibSet 1) :
    lowerWythoffFib n = Beatty.natSeq Real.goldenRatio n := by
  have hz := intCast_lowerWythoffFib_of_three_le hn
  rw [wythoffFibEps_eq_zero (by omega) hnF, add_zero] at hz
  exact Int.ofNat.inj hz

/-- For even $k \ge 4$, $\mathrm{UWF}(F_k) = F_{k+2}$. -/
theorem upperWythoffFib_fib_even {k : ℕ} (hk : 4 ≤ k) (he : Even k) :
    upperWythoffFib (Nat.fib k) = Nat.fib (k + 2) := by
  rw [upperWythoffFib_fib_eq_lower_wythoff (by omega),
    natSeq_goldenRatio_fib_odd he.add_one]

/-- For odd $k \ge 3$, $\mathrm{UWF}(F_k) = F_{k+2} - 1$. -/
theorem upperWythoffFib_fib_odd {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    upperWythoffFib (Nat.fib k) = Nat.fib (k + 2) - 1 := by
  rw [upperWythoffFib_fib_eq_lower_wythoff hk,
    natSeq_goldenRatio_fib_even ho.add_one]

/-- For $n \ge 2$ with $n \notin \mathfrak{F}_1$, $\mathrm{UWF}(n) = b(n)$. -/
theorem upperWythoffFib_of_not_mem_fib {n : ℕ} (hn : 2 ≤ n) (hnF : n ∉ fibSet 1) :
    upperWythoffFib n = Beatty.natSeq (Real.goldenRatio ^ 2) n := by
  have hz := intCast_upperWythoffFib_of_two_le hn
  rw [wythoffFibEps_eq_zero hn hnF, add_zero] at hz
  exact Int.ofNat.inj hz

end Evaluations

/-!
## Decomposition into $S_1, S_2, S_3, S_4$, complementary partition, and strict monotonicity
-/

section PartitionAndMonotonicity

private lemma four_le_and_notMem_fibSet_five_of_three_le_notMem {n : ℕ} (hn : 3 ≤ n)
    (hnF : n ∉ fibSet 1) : n ∈ Set.Ici 4 \ fibSet 5 := by
  have hn3 : n ≠ 3 := by
    rintro rfl
    exact hnF (mem_fibSet_iff.2 ⟨4, by omega, by decide⟩)
  exact ⟨Set.mem_Ici.2 (by omega), fun h5 ↦ hnF (fibSet_mono (by omega) h5)⟩

private lemma notMem_fibSet_one_of_mem_Ici_four_diff_fibSet_five {m : ℕ}
    (hm : m ∈ Set.Ici 4 \ fibSet 5) : m ∉ fibSet 1 := by
  rcases hm with ⟨hm4, hm5⟩
  rintro h1
  obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 h1
  exact hm5 (mem_fibSet_iff.2 ⟨k, five_le_of_four_le_fib hm4, rfl⟩)

/-- Decomposition of $\{\mathrm{LWF}(n) \mid n \ge 3\}$ as $S_1 \cup S_2$, where
$S_1 = b(\mathfrak{F}_3)$ and $S_2 = a(\mathbb{Z}_{\ge 4} \setminus \mathfrak{F}_5)$. -/
theorem lowerWythoffFib_image_ge_three_eq :
    lowerWythoffFib '' Set.Ici 3 =
      (Beatty.natSeq (Real.goldenRatio ^ 2) '' fibSet 3) ∪
        (Beatty.natSeq Real.goldenRatio '' (Set.Ici 4 \ fibSet 5)) := by
  ext x
  constructor
  · rintro ⟨n, hn3, rfl⟩
    by_cases hnF : n ∈ fibSet 1
    · obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 hnF
      have hk4 : 4 ≤ k := four_le_of_three_le_fib hn3
      left
      exact ⟨Nat.fib (k - 1), mem_fibSet_iff.2 ⟨k - 1, by omega, rfl⟩,
        (lowerWythoffFib_fib_eq_upper_wythoff hk4).symm⟩
    · right
      exact ⟨n, four_le_and_notMem_fibSet_five_of_three_le_notMem hn3 hnF,
        (lowerWythoffFib_of_not_mem_fib hn3 hnF).symm⟩
  · rintro (⟨m, hm3, rfl⟩ | ⟨m, hm, rfl⟩)
    · obtain ⟨j, hj3, rfl⟩ := mem_fibSet_iff.1 hm3
      have hf4 : Nat.fib 4 = 3 := by decide
      refine ⟨Nat.fib (j + 1), hf4 ▸ Nat.fib_mono (by omega : 4 ≤ j + 1), ?_⟩
      simpa using lowerWythoffFib_fib_eq_upper_wythoff (by omega : 4 ≤ j + 1)
    · have hm4 : 4 ≤ m := hm.1
      have hmF : m ∉ fibSet 1 := notMem_fibSet_one_of_mem_Ici_four_diff_fibSet_five hm
      exact ⟨m, Set.mem_Ici.2 (by omega), lowerWythoffFib_of_not_mem_fib (by omega) hmF⟩

/-- Decomposition of $\{\mathrm{UWF}(n) \mid n \ge 3\}$ as $S_3 \cup S_4$, where
$S_3 = a(\mathfrak{F}_5)$ and $S_4 = b(\mathbb{Z}_{\ge 4} \setminus \mathfrak{F}_5)$. -/
theorem upperWythoffFib_image_ge_three_eq :
    upperWythoffFib '' Set.Ici 3 =
      (Beatty.natSeq Real.goldenRatio '' fibSet 5) ∪
        (Beatty.natSeq (Real.goldenRatio ^ 2) '' (Set.Ici 4 \ fibSet 5)) := by
  ext x
  constructor
  · rintro ⟨n, hn3, rfl⟩
    have hn3' : 3 ≤ n := hn3
    by_cases hnF : n ∈ fibSet 1
    · obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 hnF
      have hk4 : 4 ≤ k := four_le_of_three_le_fib hn3'
      left
      exact ⟨Nat.fib (k + 1), mem_fibSet_iff.2 ⟨k + 1, by omega, rfl⟩,
        (upperWythoffFib_fib_eq_lower_wythoff (by omega)).symm⟩
    · right
      exact ⟨n, four_le_and_notMem_fibSet_five_of_three_le_notMem hn3' hnF,
        (upperWythoffFib_of_not_mem_fib (by omega) hnF).symm⟩
  · rintro (⟨m, hm5, rfl⟩ | ⟨m, hm, rfl⟩)
    · obtain ⟨j, hj5, rfl⟩ := mem_fibSet_iff.1 hm5
      have hf4 : Nat.fib 4 = 3 := by decide
      refine ⟨Nat.fib (j - 1), hf4 ▸ Nat.fib_mono (by omega : 4 ≤ j - 1), ?_⟩
      simpa [show j - 1 + 1 = j by omega] using
        upperWythoffFib_fib_eq_lower_wythoff (by omega : 3 ≤ j - 1)
    · have hm4 : 4 ≤ m := hm.1
      have hmF : m ∉ fibSet 1 := notMem_fibSet_one_of_mem_Ici_four_diff_fibSet_five hm
      exact ⟨m, Set.mem_Ici.2 (by omega), upperWythoffFib_of_not_mem_fib (by omega) hmF⟩

private lemma fibSet_five_subset_Ici_four : fibSet 5 ⊆ Set.Ici 4 := by
  rintro m hm
  obtain ⟨k, hk5, rfl⟩ := mem_fibSet_iff.1 hm
  have hf5 : Nat.fib 5 = 5 := by decide
  have hge5 : 5 ≤ Nat.fib k := hf5 ▸ Nat.fib_mono hk5
  exact le_trans (by omega : 4 ≤ 5) hge5

private lemma fibSet_three_union_diff_eq_Ici_two :
    fibSet 3 ∪ (Set.Ici 4 \ fibSet 5) = Set.Ici 2 := by
  ext m
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_Ici]
  constructor
  · rintro (hm3 | ⟨hm4, _⟩)
    · obtain ⟨k, hk3, rfl⟩ := mem_fibSet_iff.1 hm3
      have hf3 : Nat.fib 3 = 2 := by decide
      exact hf3 ▸ Nat.fib_mono hk3
    · omega
  · intro hm2
    by_cases hm4 : 4 ≤ m
    · by_cases hm5 : m ∈ fibSet 5
      · exact Or.inl (fibSet_mono (by omega) hm5)
      · exact Or.inr ⟨hm4, hm5⟩
    · left
      interval_cases m
      · exact mem_fibSet_iff.2 ⟨3, le_rfl, by decide⟩
      · exact mem_fibSet_iff.2 ⟨4, by omega, by decide⟩

private lemma disjoint_fibSet_three_diff :
    Disjoint (fibSet 3) (Set.Ici 4 \ fibSet 5) := by
  rw [Set.disjoint_left]
  rintro m hm3 ⟨hm4, hm5⟩
  obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 hm3
  exact hm5 (mem_fibSet_iff.2 ⟨k, five_le_of_four_le_fib hm4, rfl⟩)

/-- Disjointness of $\{\mathrm{LWF}(n) \mid n \ge 3\}$ and $\{\mathrm{UWF}(n) \mid n \ge 3\}$. -/
theorem disjoint_lowerWythoffFib_upperWythoffFib_ge_three :
    Disjoint (lowerWythoffFib '' Set.Ici 3) (upperWythoffFib '' Set.Ici 3) := by
  rw [lowerWythoffFib_image_ge_three_eq, upperWythoffFib_image_ge_three_eq, Set.disjoint_left]
  have hdisjAB := Set.disjoint_left.1 Beatty.disjoint_natSeq_goldenRatio
  have hinjA := Beatty.natSeq_injective Real.one_lt_goldenRatio
  have hinjB := Beatty.natSeq_injective Beatty.holderConjugate_goldenRatio.symm.lt
  rintro x (⟨m, hm3, rfl⟩ | ⟨m, hm, rfl⟩) (⟨n, hn5, heq⟩ | ⟨n, hn, heq⟩)
  · have hm_pos : 0 < m := by
      obtain ⟨k, hk3, rfl⟩ := mem_fibSet_iff.1 hm3
      exact Nat.fib_pos.2 (by omega)
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < 4) (fibSet_five_subset_Ici_four hn5)
    exact hdisjAB ⟨n, hn_pos, heq⟩ ⟨m, hm_pos, rfl⟩
  · have hmn : m = n := hinjB heq.symm
    exact Set.disjoint_left.1 disjoint_fibSet_three_diff hm3 (hmn ▸ hn)
  · have hmn : m = n := hinjA heq.symm
    exact hm.2 (hmn ▸ hn5)
  · have hm_pos : 0 < m := lt_of_lt_of_le (by omega : 0 < 4) hm.1
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < 4) hn.1
    exact hdisjAB ⟨m, hm_pos, rfl⟩ ⟨n, hn_pos, heq⟩

/-- The tails $\{\mathrm{LWF}(n) \mid n \ge 3\}$ and $\{\mathrm{UWF}(n) \mid n \ge 3\}$ cover
$\mathbb{Z}_{\ge 5} = \{5, 6, \dots\}$. -/
theorem lowerWythoffFibSet_partition_ge_five :
    lowerWythoffFib '' Set.Ici 3 ∪ upperWythoffFib '' Set.Ici 3 = Set.Ici 5 := by
  have hunionA : fibSet 5 ∪ (Set.Ici 4 \ fibSet 5) = Set.Ici 4 :=
    Set.union_sdiff_cancel fibSet_five_subset_Ici_four
  have hrearr :
      lowerWythoffFib '' Set.Ici 3 ∪ upperWythoffFib '' Set.Ici 3 =
        (Beatty.natSeq Real.goldenRatio '' Set.Ici 4) ∪
          (Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ici 2) := by
    rw [lowerWythoffFib_image_ge_three_eq, upperWythoffFib_image_ge_three_eq]
    calc
      (Beatty.natSeq (Real.goldenRatio ^ 2) '' fibSet 3 ∪
          Beatty.natSeq Real.goldenRatio '' (Set.Ici 4 \ fibSet 5)) ∪
        (Beatty.natSeq Real.goldenRatio '' fibSet 5 ∪
          Beatty.natSeq (Real.goldenRatio ^ 2) '' (Set.Ici 4 \ fibSet 5))
        = (Beatty.natSeq Real.goldenRatio '' fibSet 5 ∪
            Beatty.natSeq Real.goldenRatio '' (Set.Ici 4 \ fibSet 5)) ∪
          (Beatty.natSeq (Real.goldenRatio ^ 2) '' fibSet 3 ∪
            Beatty.natSeq (Real.goldenRatio ^ 2) '' (Set.Ici 4 \ fibSet 5)) := by
          ext y; simp only [Set.mem_union]; tauto
      _ = Beatty.natSeq Real.goldenRatio '' Set.Ici 4 ∪
            Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ici 2 := by
          rw [← Set.image_union, ← Set.image_union, hunionA, fibSet_three_union_diff_eq_Ici_two]
  rw [hrearr]
  obtain ⟨⟨_, ha1, ha2, ha3, ha4, _⟩, ⟨hb1, hb2, _⟩, _, _⟩ := Beatty.wythoff_small_values
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro (⟨m, hm4, rfl⟩ | ⟨m, hm2, rfl⟩)
    · have h6 : 6 ≤ Beatty.natSeq Real.goldenRatio m :=
        ha4 ▸ (Beatty.natSeq_strictMono Real.one_lt_goldenRatio).monotone hm4
      omega
    · exact hb2 ▸
        (Beatty.natSeq_strictMono Beatty.holderConjugate_goldenRatio.symm.lt).monotone hm2
  · intro hx5
    have hcov : x ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ∪
        Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
      rw [Beatty.natSeq_goldenRatio_union]
      exact lt_of_lt_of_le (by omega : 0 < 5) hx5
    rcases hcov with ⟨m, hm0, rfl⟩ | ⟨m, hm0, rfl⟩
    · left
      refine ⟨m, ?_, rfl⟩
      by_contra hm4
      have hm_ge : 1 ≤ m := hm0
      have hm_lt : m < 4 := by omega
      interval_cases m <;> omega
    · right
      refine ⟨m, ?_, rfl⟩
      by_contra hm2
      have hm_ge : 1 ≤ m := hm0
      have hm1 : m = 1 := by omega
      subst hm1
      omega

private lemma image_Ici_one_eq_pair_union (f : ℕ → ℕ) :
    f '' Set.Ici 1 = {f 1, f 2} ∪ f '' Set.Ici 3 := by
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨n, hn1, rfl⟩
    by_cases hn3 : 3 ≤ n
    · exact Or.inr ⟨n, hn3, rfl⟩
    · left
      interval_cases n <;> simp
  · rintro ((rfl | rfl) | ⟨n, hn3, rfl⟩)
    · exact ⟨1, le_rfl, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨n, by omega, rfl⟩

/-- The positive ranges $A^\star = \mathrm{lowerWythoffFibSet}$ and
$B^\star = \mathrm{upperWythoffFibSet}$ are disjoint. -/
theorem lowerWythoffFibSet_disjoint_upperWythoffFibSet :
    Disjoint lowerWythoffFibSet upperWythoffFibSet := by
  rw [lowerWythoffFibSet_def, upperWythoffFibSet_def,
    image_Ici_one_eq_pair_union lowerWythoffFib, image_Ici_one_eq_pair_union upperWythoffFib,
    lowerWythoffFib_one, lowerWythoffFib_two, upperWythoffFib_one, upperWythoffFib_two,
    Set.disjoint_left]
  intro x hxA hxB
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hxA hxB
  rcases hxA with (rfl | rfl) | ⟨n, hn3, rfl⟩ <;>
    rcases hxB with (hx | hx) | ⟨m, hm3, heq⟩
  · omega
  · omega
  · have := eight_le_upperWythoffFib hm3; omega
  · omega
  · omega
  · have := eight_le_upperWythoffFib hm3; omega
  · have := five_le_lowerWythoffFib hn3; omega
  · have := five_le_lowerWythoffFib hn3; omega
  · exact Set.disjoint_left.1 disjoint_lowerWythoffFib_upperWythoffFib_ge_three
      ⟨n, hn3, rfl⟩ ⟨m, hm3, heq⟩

/-- The positive ranges $A^\star = \mathrm{lowerWythoffFibSet}$ and
$B^\star = \mathrm{upperWythoffFibSet}$ cover $\mathbb{N}_{\ge 1}$. -/
theorem lowerWythoffFibSet_union_upperWythoffFibSet :
    lowerWythoffFibSet ∪ upperWythoffFibSet = Set.Ici 1 := by
  rw [lowerWythoffFibSet_def, upperWythoffFibSet_def,
    image_Ici_one_eq_pair_union lowerWythoffFib, image_Ici_one_eq_pair_union upperWythoffFib,
    lowerWythoffFib_one, lowerWythoffFib_two, upperWythoffFib_one, upperWythoffFib_two]
  have htail := lowerWythoffFibSet_partition_ge_five
  ext x
  have hmem_tail :
      x ∈ lowerWythoffFib '' Set.Ici 3 ∨ x ∈ upperWythoffFib '' Set.Ici 3 ↔ 5 ≤ x := by
    simpa only [Set.mem_union, Set.mem_Ici] using Set.ext_iff.1 htail x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ici]
  constructor
  · rintro (((rfl | rfl) | hL) | ((rfl | rfl) | hU))
    · omega
    · omega
    · have := hmem_tail.1 (Or.inl hL); omega
    · omega
    · omega
    · have := hmem_tail.1 (Or.inr hU); omega
  · intro hx1
    by_cases hx5 : 5 ≤ x
    · rcases hmem_tail.2 hx5 with hL | hU
      · exact Or.inl (Or.inr hL)
      · exact Or.inr (Or.inr hU)
    · interval_cases x <;> simp

/-- Every positive integer $j \ge 1$ belongs to $A^\star$ or $B^\star$. -/
theorem mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet {j : ℕ} (hj : 1 ≤ j) :
    j ∈ lowerWythoffFibSet ∨ j ∈ upperWythoffFibSet := by
  have h : j ∈ lowerWythoffFibSet ∪ upperWythoffFibSet := by
    rw [lowerWythoffFibSet_union_upperWythoffFibSet]
    exact hj
  exact h

/-- Complementarity on $\mathbb{N}_{\ge 1}$: $j \notin B^\star$ if and only if $j \in A^\star$. -/
theorem notMem_upperWythoffFibSet_iff_mem_lowerWythoffFibSet {j : ℕ} (hj : 1 ≤ j) :
    j ∉ upperWythoffFibSet ↔ j ∈ lowerWythoffFibSet := by
  constructor
  · intro hnot
    exact (mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet hj).resolve_right hnot
  · intro hA hB
    exact Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet hA hB

/-- Complementarity on $\mathbb{N}_{\ge 1}$: $j \notin A^\star$ if and only if $j \in B^\star$. -/
theorem notMem_lowerWythoffFibSet_iff_mem_upperWythoffFibSet {j : ℕ} (hj : 1 ≤ j) :
    j ∉ lowerWythoffFibSet ↔ j ∈ upperWythoffFibSet := by
  constructor
  · intro hnot
    exact (mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet hj).resolve_left hnot
  · intro hB hA
    exact Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet hA hB

/-- For $k \ge 5$, the Fibonacci number $F_k$ belongs to $A^\star$ if and only if $k$ is odd. -/
theorem mem_lowerWythoffFibSet_fib_iff {k : ℕ} (hk : 5 ≤ k) :
    Nat.fib k ∈ lowerWythoffFibSet ↔ Odd k := by
  have hmem_odd : ∀ m : ℕ, 5 ≤ m → Odd m → Nat.fib m ∈ lowerWythoffFibSet := by
    intro m hm ho
    obtain ⟨r, rfl⟩ := ho
    have he : Even (2 * r) := ⟨r, by omega⟩
    refine mem_lowerWythoffFibSet_iff.2 ⟨Nat.fib (2 * r), Nat.fib_pos.2 (by omega), ?_⟩
    exact lowerWythoffFib_fib_even (by omega) he
  have hmem_even : ∀ m : ℕ, 5 ≤ m → Even m → Nat.fib m ∈ upperWythoffFibSet := by
    intro m hm he
    obtain ⟨r, rfl⟩ := he
    have he' : Even (r + r - 2) := ⟨r - 1, by omega⟩
    refine mem_upperWythoffFibSet_iff.2 ⟨Nat.fib (r + r - 2), Nat.fib_pos.2 (by omega), ?_⟩
    simpa [show r + r - 2 + 2 = r + r by omega] using
      upperWythoffFib_fib_even (by omega : 4 ≤ r + r - 2) he'
  constructor
  · intro hA
    rcases Nat.even_or_odd k with he | ho
    · exact False.elim (Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet
        hA (hmem_even k hk he))
    · exact ho
  · exact hmem_odd k hk

/-- For $k \ge 5$, the Fibonacci number $F_k$ belongs to $B^\star$ if and only if $k$ is even. -/
theorem mem_upperWythoffFibSet_fib_iff {k : ℕ} (hk : 5 ≤ k) :
    Nat.fib k ∈ upperWythoffFibSet ↔ Even k := by
  have hpos : 1 ≤ Nat.fib k := Nat.fib_pos.2 (by omega)
  rw [← notMem_lowerWythoffFibSet_iff_mem_upperWythoffFibSet hpos,
    mem_lowerWythoffFibSet_fib_iff hk, Nat.not_odd_iff_even]

private lemma not_both_mem_fibSet_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ (n ∈ fibSet 1 ∧ n + 1 ∈ fibSet 1) := by
  rintro ⟨hnF, hn1F⟩
  obtain ⟨k, _, hfk⟩ := mem_fibSet_iff.1 hnF
  obtain ⟨m, _, hfm⟩ := mem_fibSet_iff.1 hn1F
  have hk5 : 5 ≤ k := five_le_of_four_le_fib (hfk.symm ▸ hn)
  have hlt : Nat.fib k < Nat.fib m := by omega
  have hkm : k < m := (Nat.fib_lt_fib (by omega : 2 ≤ k)).1 hlt
  have hle : Nat.fib (k + 1) ≤ Nat.fib m := Nat.fib_mono hkm
  have hrec : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
    simpa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] using
      Nat.fib_add_two (n := k - 1)
  have hf4 : Nat.fib 4 = 3 := by decide
  have hfk1 : 3 ≤ Nat.fib (k - 1) := hf4 ▸ Nat.fib_mono (by omega : 4 ≤ k - 1)
  omega

private lemma mem_fibSet_one_of_wythoffFibEps_ne_zero {m : ℕ} (h : wythoffFibEps m ≠ 0) :
    2 ≤ m ∧ m ∈ fibSet 1 := by
  by_contra hnot
  push Not at hnot
  by_cases hm2 : 2 ≤ m
  · exact h (wythoffFibEps_eq_zero hm2 (hnot hm2))
  · exact h (wythoffFibEps_lt_two (by omega))

/-- Every step of `lowerWythoffFib` is strictly increasing:
$\mathrm{LWF}(n) < \mathrm{LWF}(n + 1)$ for all $n \in \mathbb{N}$. -/
theorem lowerWythoffFib_lt_lowerWythoffFib_succ (n : ℕ) :
    lowerWythoffFib n < lowerWythoffFib (n + 1) := by
  by_cases hn4 : 4 ≤ n
  · have hz_n := intCast_lowerWythoffFib_of_three_le (by omega : 3 ≤ n)
    have hz_s := intCast_lowerWythoffFib_of_three_le (by omega : 3 ≤ n + 1)
    have ha_lt : Beatty.natSeq Real.goldenRatio n < Beatty.natSeq Real.goldenRatio (n + 1) :=
      Beatty.natSeq_strictMono Real.one_lt_goldenRatio (Nat.lt_succ_self n)
    by_cases heps : 0 ≤ wythoffFibEps (n + 1) - wythoffFibEps n
    · omega
    · push Not at heps
      have hb_n := wythoffFibEps_mem_bounds n
      have hb_s := wythoffFibEps_mem_bounds (n + 1)
      have hnotboth : ¬ (wythoffFibEps n ≠ 0 ∧ wythoffFibEps (n + 1) ≠ 0) := by
        rintro ⟨h1, h2⟩
        exact not_both_mem_fibSet_of_four_le hn4
          ⟨(mem_fibSet_one_of_wythoffFibEps_ne_zero h1).2,
            (mem_fibSet_one_of_wythoffFibEps_ne_zero h2).2⟩
      have hcases :
          (wythoffFibEps n = 0 ∧ wythoffFibEps (n + 1) = -1) ∨
            (wythoffFibEps n = 1 ∧ wythoffFibEps (n + 1) = 0) := by
        by_cases h0 : wythoffFibEps n = 0
        · exact Or.inl ⟨h0, by omega⟩
        · have hs0 : wythoffFibEps (n + 1) = 0 := by
            by_contra hs
            exact hnotboth ⟨h0, hs⟩
          exact Or.inr ⟨by omega, hs0⟩
      rcases hcases with ⟨he0, hes1⟩ | ⟨he1, hes0⟩
      · have hmem : n + 1 ∈ fibSet 1 :=
          (mem_fibSet_one_of_wythoffFibEps_ne_zero (by omega : wythoffFibEps (n + 1) ≠ 0)).2
        obtain ⟨k, _, hfk⟩ := mem_fibSet_iff.1 hmem
        have hk5 : 5 ≤ k := five_le_of_four_le_fib (by omega : 4 ≤ Nat.fib k)
        have hepsk : wythoffFibEps (n + 1) = (-1 : ℤ) ^ k :=
          wythoffFibEps_eq_neg_one_pow_of_fib (by omega) hfk
        have ho : Odd k := by
          rcases Nat.even_or_odd k with he | ho
          · rw [he.neg_one_pow] at hepsk; omega
          · exact ho
        have han1 : Beatty.natSeq Real.goldenRatio (n + 1) = Nat.fib (k + 1) := by
          rw [← hfk]
          exact natSeq_goldenRatio_fib_odd ho
        have han : Beatty.natSeq Real.goldenRatio n = Nat.fib (k + 1) - 2 := by
          have hn_eq : n = Nat.fib k - 1 := by omega
          rw [hn_eq]
          exact natSeq_goldenRatio_fib_sub_one (by omega)
        have hf6 : 2 ≤ Nat.fib (k + 1) := by
          have hf3 : Nat.fib 3 = 2 := by decide
          exact hf3 ▸ Nat.fib_mono (by omega : 3 ≤ k + 1)
        omega
      · have hmem : n ∈ fibSet 1 :=
          (mem_fibSet_one_of_wythoffFibEps_ne_zero (by omega : wythoffFibEps n ≠ 0)).2
        obtain ⟨k, _, hfk⟩ := mem_fibSet_iff.1 hmem
        have hk5 : 5 ≤ k := five_le_of_four_le_fib (hfk.symm ▸ hn4)
        have hepsk : wythoffFibEps n = (-1 : ℤ) ^ k :=
          wythoffFibEps_eq_neg_one_pow_of_fib (by omega) hfk
        have he : Even k := by
          rcases Nat.even_or_odd k with he | ho
          · exact he
          · rw [ho.neg_one_pow] at hepsk; omega
        have hn_eq_a : n = Beatty.natSeq Real.goldenRatio (Nat.fib (k - 1)) := by
          rw [← hfk]
          exact ((natSeq_goldenRatio_eq_fib_iff (by omega : 4 ≤ k)).2 ⟨he, rfl⟩).symm
        have hdiff := Beatty.intCast_natSeq_goldenRatio_diff_of_pred_eq_natSeq
          (j := n + 1) (n := Nat.fib (k - 1)) (by omega) (Nat.fib_pos.2 (by omega))
          (by simpa using hn_eq_a)
        simp only [Nat.add_sub_cancel] at hdiff
        omega
  · obtain ⟨hl1, hl2, hl3, hl4, _⟩ := lowerWythoffFib_small_values
    interval_cases n <;> simp_all

/-- Every step of `upperWythoffFib` is strictly increasing:
$\mathrm{UWF}(n) < \mathrm{UWF}(n + 1)$ for all $n \in \mathbb{N}$. -/
theorem upperWythoffFib_lt_upperWythoffFib_succ (n : ℕ) :
    upperWythoffFib n < upperWythoffFib (n + 1) := by
  by_cases hn3 : 3 ≤ n
  · have hl := lowerWythoffFib_lt_lowerWythoffFib_succ n
    rw [upperWythoffFib_eq_lowerWythoffFib_add hn3,
      upperWythoffFib_eq_lowerWythoffFib_add (by omega : 3 ≤ n + 1)]
    omega
  · obtain ⟨hu1, hu2, hu3, _⟩ := upperWythoffFib_small_values
    interval_cases n <;> simp_all

/-- Global strict monotonicity of `lowerWythoffFib` on $\mathbb{N}$. -/
theorem strictMono_lowerWythoffFib : StrictMono lowerWythoffFib :=
  strictMono_nat_of_lt_succ lowerWythoffFib_lt_lowerWythoffFib_succ

/-- Global strict monotonicity of `upperWythoffFib` on $\mathbb{N}$. -/
theorem strictMono_upperWythoffFib : StrictMono upperWythoffFib :=
  strictMono_nat_of_lt_succ upperWythoffFib_lt_upperWythoffFib_succ

/-- Strict monotonicity of `lowerWythoffFib` on $\mathbb{N}_{\ge 1}$. -/
theorem strictMonoOn_lowerWythoffFib : StrictMonoOn lowerWythoffFib (Set.Ici 1) :=
  strictMono_lowerWythoffFib.strictMonoOn _

/-- Strict monotonicity of `upperWythoffFib` on $\mathbb{N}_{\ge 1}$. -/
theorem strictMonoOn_upperWythoffFib : StrictMonoOn upperWythoffFib (Set.Ici 1) :=
  strictMono_upperWythoffFib.strictMonoOn _

/-- Injectivity of `lowerWythoffFib` on $\mathbb{N}_{\ge 1}$. -/
theorem lowerWythoffFib_injOn : Set.InjOn lowerWythoffFib (Set.Ici 1) :=
  strictMonoOn_lowerWythoffFib.injOn

/-- Injectivity of `upperWythoffFib` on $\mathbb{N}_{\ge 1}$. -/
theorem upperWythoffFib_injOn : Set.InjOn upperWythoffFib (Set.Ici 1) :=
  strictMonoOn_upperWythoffFib.injOn

/-- Unique-index partition theorem for Wythoff–Fibonacci sequences: every positive integer
$j \ge 1$ occurs in at least and at most one of $\mathrm{LWF}$ or $\mathrm{UWF}$ at a unique
index $n \ge 1$. -/
theorem existsUnique_wythoffFib {j : ℕ} (hj : 1 ≤ j) :
    ∃! n : ℕ, 1 ≤ n ∧ (lowerWythoffFib n = j ∨ upperWythoffFib n = j) := by
  rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet hj with hA | hB
  · obtain ⟨n, hn1, rfl⟩ := mem_lowerWythoffFibSet_iff.1 hA
    refine ⟨n, ⟨hn1, Or.inl rfl⟩, ?_⟩
    rintro m ⟨hm1, hml | hmu⟩
    · exact lowerWythoffFib_injOn hm1 hn1 hml
    · exact False.elim (Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet
        (mem_lowerWythoffFibSet_iff.2 ⟨n, hn1, rfl⟩)
        (mem_upperWythoffFibSet_iff.2 ⟨m, hm1, hmu⟩))
  · obtain ⟨n, hn1, rfl⟩ := mem_upperWythoffFibSet_iff.1 hB
    refine ⟨n, ⟨hn1, Or.inr rfl⟩, ?_⟩
    rintro m ⟨hm1, hml | hmu⟩
    · exact False.elim (Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet
        (mem_lowerWythoffFibSet_iff.2 ⟨m, hm1, hml⟩)
        (mem_upperWythoffFibSet_iff.2 ⟨n, hn1, rfl⟩))
    · exact upperWythoffFib_injOn hm1 hn1 hmu

end PartitionAndMonotonicity

end Papers.arxiv_2607_00814
