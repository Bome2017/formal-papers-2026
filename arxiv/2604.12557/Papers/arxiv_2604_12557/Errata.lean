module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Subhash Chand Bhoria, Pramod Eyyunni, Subhrangsu Santra, "On the number of missing integers in
partitions", arXiv:2604.12557, https://arxiv.org/abs/2604.12557. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_12557.Overpartitions.GeneratingFunctions

/-!
# Source Discrepancies and Counterexamples (`arXiv:2604.12557`)

Formalizes concrete counterexamples on genuine `Nat.Partition` and `Nat.Partition.overpartitions`
carriers demonstrating the two exact mathematical omissions in **Theorem 2.1**
(`\label{P_j(n,m)GFN}`, `\eqref{W_GFN_U}`) and **Theorem 3.1** (`\label{OP_j(n,m)GFN}`,
`\eqref{Main_GFN2}`) of `Missing_integers_BES.tex`:

1. **Omitted `1 ≤ \ell < j` largest-part fiber contribution**:
   - In Theorem 2.1 (`j ≥ 2`), partitions with largest part `1 ≤ \ell < j` have `0` missing
     integers `≥ j` and contribute `1 / (q; q)_{j - 1} - 1`. At `j = 2, w = 1, q = 1/2`, the true
     generating series differs from `\eqref{W_GFN_U}` by `1 / (1/2; 1/2)_1 - 1 = 1 ≠ 0`
     (`theorem_2_1_counterexample_j_two`).
   - In Theorem 3.1 (`j ≥ 2`), overpartitions with largest part `1 ≤ \ell < j` contribute
     `(-q; q)_{j - 1} / (q; q)_{j - 1} - 1`. At `j = 2, w = 1, q = 1/2`, the true generating
     series differs from `\eqref{Main_GFN2}` by `(-1/2; 1/2)_1 / (1/2; 1/2)_1 - 1 = 2 ≠ 0`
     (`theorem_3_1_counterexample_j_two`).
2. **Omitted `|wq| < 1` convergence condition**:
   - At `j = 1, w = 2, q = 1/2` (`|q| = 1/2 < 1`, `w ≠ 0`), the single-part partition `(n)`
     (and its overlined/non-overlined overpartition versions) has `n - 1` missing integers, so
     the `n`-th outer term has norm `≥ 1/2` (for partitions) and `≥ 1` (for overpartitions) and
     fails to converge to `0` (`theorem_2_1_not_summable_of_norm_wq_ge_one`,
     `theorem_3_1_not_summable_of_norm_wq_ge_one`).

## Main declarations

- `Papers.arxiv_2604_12557.theorem_2_1_counterexample_j_two`: disproves unshifted
  `\eqref{W_GFN_U}` at `j = 2, w = 1, q = 1/2`.
- `Papers.arxiv_2604_12557.theorem_2_1_not_summable_of_norm_wq_ge_one`: proves divergence of the
  LHS of `\eqref{W_GFN_U}` at `j = 1, w = 2, q = 1/2`.
- `Papers.arxiv_2604_12557.theorem_3_1_counterexample_j_two`: disproves unshifted
  `\eqref{Main_GFN2}` at `j = 2, w = 1, q = 1/2`.
- `Papers.arxiv_2604_12557.theorem_3_1_not_summable_of_norm_wq_ge_one`: proves divergence of the
  LHS of `\eqref{Main_GFN2}` at `j = 1, w = 2, q = 1/2`.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2604_12557

open Nat.Partition

/-! ### 1. Omitted `1 ≤ \ell < j` Fiber Shift in Theorems 2.1 and 3.1 (`j = 2`) -/

/-- **Counterexample to unshifted Theorem 2.1 (`\label{P_j(n,m)GFN}`, `\eqref{W_GFN_U}`)**:
At `j = 2`, `w = 1`, and `q = 1/2` (`‖q‖ = 1/2 < 1`, `‖w * q‖ = 1/2 < 1`), the true generating
series `\sum_{n \ge 1} \sum_{m \ge 0} P_2(n, m) 1^m (1/2)^n` differs from the right-hand side of
`\eqref{W_GFN_U}` by `1 / (1/2; 1/2)_1 - 1 = 1 ≠ 0`. -/
theorem theorem_2_1_counterexample_j_two :
    let w : ℂ := 1
    let q : ℂ := 1 / 2
    let j : ℕ := 2
    (∑' n : ℕ+, (∑' m : ℕ, (missingPartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ)) ≠
      (w ^ (-j : ℤ) / TauCeti.qPochhammer ((w - 1) / w) q j) *
        (TauCeti.qPochhammerInf ((w - 1) * q) q / TauCeti.qPochhammerInf (w * q) q -
          ∑ l ∈ Finset.range j,
            TauCeti.qPochhammer ((w - 1) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l) := by
  intro w q j
  have hq : ‖q‖ < 1 := by
    dsimp [q]; rw [Complex.norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have hwq : ‖w * q‖ < 1 := by
    dsimp [w, q]; rw [one_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have hp : TauCeti.qPochhammer ((w - 1) / w) q j ≠ 0 := by
    dsimp [w, q, j]
    rw [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have hrep :=
    tsum_missingPartitionCount_repaired hq hwq (by decide : 0 < j) (by norm_num : w ≠ 0) hp
  intro hfalse
  rw [hfalse] at hrep
  have hshift : 1 / TauCeti.qPochhammer q q (j - 1) - 1 = 0 := by linear_combination -hrep
  dsimp [q, j] at hshift
  rw [TauCeti.qPochhammer_one] at hshift
  norm_num at hshift

/-- **Counterexample to unshifted Theorem 3.1 (`\label{OP_j(n,m)GFN}`, `\eqref{Main_GFN2}`)**:
At `j = 2`, `w = 1`, and `q = 1/2` (`‖q‖ = 1/2 < 1`, `‖w * q‖ = 1/2 < 1`), the true generating
series `\sum_{n \ge 1} \sum_{m \ge 0} \overline{P}_2(n, m) 1^m (1/2)^n` differs from the
right-hand side of `\eqref{Main_GFN2}` by `(-1/2; 1/2)_1 / (1/2; 1/2)_1 - 1 = 2 ≠ 0`. -/
theorem theorem_3_1_counterexample_j_two :
    let w : ℂ := 1
    let q : ℂ := 1 / 2
    let j : ℕ := 2
    (∑' n : ℕ+, (∑' m : ℕ, (missingOverpartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ)) ≠
      (2 * w ^ (-j : ℤ) * TauCeti.qPochhammer (-q) q (j - 1) /
          TauCeti.qPochhammer ((w - 2) / w) q j) *
        (TauCeti.qPochhammerInf ((w - 2) * q) q / TauCeti.qPochhammerInf (w * q) q -
          ∑ l ∈ Finset.range j,
            TauCeti.qPochhammer ((w - 2) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l) := by
  intro w q j
  have hq : ‖q‖ < 1 := by
    dsimp [q]; rw [Complex.norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have hwq : ‖w * q‖ < 1 := by
    dsimp [w, q]; rw [one_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have hp : TauCeti.qPochhammer ((w - 2) / w) q j ≠ 0 := by
    dsimp [w, q, j]
    rw [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have hrep :=
    tsum_missingOverpartitionCount_repaired hq hwq (by decide : 0 < j) (by norm_num : w ≠ 0) hp
  intro hfalse
  rw [hfalse] at hrep
  have hshift :
      TauCeti.qPochhammer (-q) q (j - 1) / TauCeti.qPochhammer q q (j - 1) - 1 = 0 := by
    linear_combination -hrep
  dsimp [q, j] at hshift
  rw [TauCeti.qPochhammer_one, TauCeti.qPochhammer_one] at hshift
  norm_num at hshift

/-! ### 2. Omitted `|wq| < 1` Convergence Condition in Theorems 2.1 and 3.1 -/

private def singlePartPartition (n : ℕ+) : Nat.Partition (n : ℕ) where
  parts := {(n : ℕ)}
  parts_pos hx := by
    rw [Multiset.mem_singleton] at hx
    rw [hx]
    exact n.pos
  parts_sum := Multiset.sum_singleton (n : ℕ)

private theorem missingCount_singlePartPartition (n : ℕ+) :
    missingCount (singlePartPartition n) 1 = (n : ℕ) - 1 := by
  have hlp : (singlePartPartition n).largestPart = (n : ℕ) := by
    apply le_antisymm
    · exact (singlePartPartition n).largestPart_le
    · exact le_largestPart_of_mem (Multiset.mem_singleton_self (n : ℕ))
  rw [missingCount_def, missingIntegers_def, max_self, hlp]
  have hfilt : (Finset.Ico 1 (n : ℕ)).filter (· ∉ (singlePartPartition n).parts) =
      Finset.Ico 1 (n : ℕ) := by
    rw [Finset.filter_eq_self]
    intro x hx
    rw [Finset.mem_Ico] at hx
    simp only [singlePartPartition, Multiset.mem_singleton]
    omega
  rw [hfilt, Nat.card_Ico]

private theorem one_le_missingPartitionCount_single (n : ℕ+) :
    1 ≤ missingPartitionCount 1 (n : ℕ) ((n : ℕ) - 1) := by
  rw [missingPartitionCount_def, Finset.one_le_card]
  refine ⟨singlePartPartition n, ?_⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, missingCount_singlePartPartition n⟩

private theorem two_le_missingOverpartitionCount_single (n : ℕ+) :
    2 ≤ missingOverpartitionCount 1 (n : ℕ) ((n : ℕ) - 1) := by
  rw [missingOverpartitionCount_eq_sum_two_pow]
  have hmem : singlePartPartition n ∈
      (Finset.univ : Finset (Nat.Partition (n : ℕ))).filter
        (fun p ↦ missingCount p 1 = (n : ℕ) - 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, missingCount_singlePartPartition n⟩
  have hnd : (singlePartPartition n).numDistinctParts = 1 := by
    simp [numDistinctParts_def, singlePartPartition]
  calc 2 = 2 ^ (singlePartPartition n).numDistinctParts := by rw [hnd, pow_one]
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Nat.Partition (n : ℕ))).filter
          (fun p ↦ missingCount p 1 = (n : ℕ) - 1), 2 ^ p.numDistinctParts :=
        Finset.single_le_sum (f := fun p : Nat.Partition (n : ℕ) ↦ 2 ^ p.numDistinctParts)
          (fun _ _ ↦ Nat.zero_le _) hmem

/-- **Divergence witness for Theorem 2.1 (`\eqref{W_GFN_U}`) when `|wq| ≥ 1`**:
At `j = 1`, `w = 2`, and `q = 1/2` (`‖q‖ = 1/2 < 1`, `w ≠ 0`, `w ≠ 1`, `‖w * q‖ = 1`), the `n`-th
term of the left-hand series has real part `≥ 1/2`, so the outer sum over `n : ℕ+` is not
`Summable`. -/
theorem theorem_2_1_not_summable_of_norm_wq_ge_one :
    let w : ℂ := 2
    let q : ℂ := 1 / 2
    let j : ℕ := 1
    ¬ Summable fun n : ℕ+ ↦
      (∑' m : ℕ, (missingPartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ) := by
  intro w q j hs
  let emb : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  have hemb : Function.Injective emb := fun a b h ↦ Nat.succ.inj (Subtype.mk.inj h)
  have hlim := (hs.comp_injective hemb).tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      ‖(∑' m : ℕ, (missingPartitionCount j (emb k) m : ℂ) * w ^ m) * q ^ (emb k : ℕ)‖ < 1 / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨k, hk⟩ := hev.exists
  let n : ℕ+ := emb k
  have hbound : ∀ m : ℕ, (n : ℕ) + 1 ≤ m → missingPartitionCount j n m = 0 := fun m hm ↦ by
    rw [missingPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hcnt := (Finset.mem_filter.mp hp).2
    have hle1 := missingCount_le_largestPart_sub p j
    have hle2 := p.largestPart_le
    omega
  have hfin : (∑' m : ℕ, (missingPartitionCount j n m : ℂ) * w ^ m) =
      ∑ m ∈ Finset.range ((n : ℕ) + 1), (missingPartitionCount j n m : ℂ) * w ^ m := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [hbound m hm]
  have hre : (1 / 2 : ℝ) ≤
      ((∑' m : ℕ, (missingPartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ)).re := by
    rw [hfin]
    have hq_real : q ^ (n : ℕ) = (((1 / 2 : ℝ) ^ (n : ℕ) : ℝ) : ℂ) := by
      dsimp [q]; push_cast; rfl
    rw [hq_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.re_sum]
    have hmem : (n : ℕ) - 1 ∈ Finset.range ((n : ℕ) + 1) :=
      Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ m ∈ Finset.range ((n : ℕ) + 1),
        0 ≤ ((missingPartitionCount j n m : ℂ) * w ^ m).re := fun m _ ↦ by
      have hw_real : w ^ m = (((2 : ℝ) ^ m : ℝ) : ℂ) := by dsimp [w]; push_cast; rfl
      rw [hw_real, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      positivity
    have hterm : (2 : ℝ) ^ ((n : ℕ) - 1) ≤
        ((missingPartitionCount j n ((n : ℕ) - 1) : ℂ) * w ^ ((n : ℕ) - 1)).re := by
      have hw_real : w ^ ((n : ℕ) - 1) = (((2 : ℝ) ^ ((n : ℕ) - 1) : ℝ) : ℂ) := by
        dsimp [w]; push_cast; rfl
      rw [hw_real, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hcnt : (1 : ℝ) ≤ (missingPartitionCount j n ((n : ℕ) - 1) : ℝ) := by
        exact_mod_cast one_le_missingPartitionCount_single n
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ((n : ℕ) - 1)]
    have hsum_ge := Finset.single_le_sum hnonneg hmem
    have hpow : (2 : ℝ) ^ ((n : ℕ) - 1) * (1 / 2 : ℝ) ^ (n : ℕ) = 1 / 2 := by
      have hpos := n.pos
      generalize hm : (n : ℕ) - 1 = m
      have hsucc : (n : ℕ) = m + 1 := by omega
      rw [hsucc, pow_succ, one_div, inv_pow]
      field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n : ℕ)]
  have hnorm_ge := Complex.re_le_norm
    ((∑' m : ℕ, (missingPartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ))
  change ‖(∑' m : ℕ, (missingPartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ)‖ < 1 / 2 at hk
  linarith

/-- **Divergence witness for Theorem 3.1 (`\eqref{Main_GFN2}`) when `|wq| ≥ 1`**:
At `j = 1`, `w = 2`, and `q = 1/2` (`‖q‖ = 1/2 < 1`, `w ≠ 0`, `w ≠ 2`, `‖w * q‖ = 1`), the `n`-th
term of the left-hand series has real part `≥ 1`, so the outer sum over `n : ℕ+` is not
`Summable`. -/
theorem theorem_3_1_not_summable_of_norm_wq_ge_one :
    let w : ℂ := 2
    let q : ℂ := 1 / 2
    let j : ℕ := 1
    ¬ Summable fun n : ℕ+ ↦
      (∑' m : ℕ, (missingOverpartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ) := by
  intro w q j hs
  let emb : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  have hemb : Function.Injective emb := fun a b h ↦ Nat.succ.inj (Subtype.mk.inj h)
  have hlim := (hs.comp_injective hemb).tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      ‖(∑' m : ℕ, (missingOverpartitionCount j (emb k) m : ℂ) * w ^ m) * q ^ (emb k : ℕ)‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨k, hk⟩ := hev.exists
  let n : ℕ+ := emb k
  have hbound : ∀ m : ℕ, (n : ℕ) + 1 ≤ m → missingOverpartitionCount j n m = 0 := fun m hm ↦ by
    rw [missingOverpartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hcnt := (Finset.mem_filter.mp hx).2
    have hle1 := missingCount_le_largestPart_sub x.1 j
    have hle2 := x.1.largestPart_le
    omega
  have hfin : (∑' m : ℕ, (missingOverpartitionCount j n m : ℂ) * w ^ m) =
      ∑ m ∈ Finset.range ((n : ℕ) + 1), (missingOverpartitionCount j n m : ℂ) * w ^ m := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [hbound m hm]
  have hre : (1 : ℝ) ≤
      ((∑' m : ℕ, (missingOverpartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ)).re := by
    rw [hfin]
    have hq_real : q ^ (n : ℕ) = (((1 / 2 : ℝ) ^ (n : ℕ) : ℝ) : ℂ) := by
      dsimp [q]; push_cast; rfl
    rw [hq_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.re_sum]
    have hmem : (n : ℕ) - 1 ∈ Finset.range ((n : ℕ) + 1) :=
      Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ m ∈ Finset.range ((n : ℕ) + 1),
        0 ≤ ((missingOverpartitionCount j n m : ℂ) * w ^ m).re := fun m _ ↦ by
      have hw_real : w ^ m = (((2 : ℝ) ^ m : ℝ) : ℂ) := by dsimp [w]; push_cast; rfl
      rw [hw_real, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      positivity
    have hterm : (2 : ℝ) * (2 : ℝ) ^ ((n : ℕ) - 1) ≤
        ((missingOverpartitionCount j n ((n : ℕ) - 1) : ℂ) * w ^ ((n : ℕ) - 1)).re := by
      have hw_real : w ^ ((n : ℕ) - 1) = (((2 : ℝ) ^ ((n : ℕ) - 1) : ℝ) : ℂ) := by
        dsimp [w]; push_cast; rfl
      rw [hw_real, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hcnt : (2 : ℝ) ≤ (missingOverpartitionCount j n ((n : ℕ) - 1) : ℝ) := by
        exact_mod_cast two_le_missingOverpartitionCount_single n
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ((n : ℕ) - 1)]
    have hsum_ge := Finset.single_le_sum hnonneg hmem
    have hpow : (2 : ℝ) * (2 : ℝ) ^ ((n : ℕ) - 1) * (1 / 2 : ℝ) ^ (n : ℕ) = 1 := by
      have hpos := n.pos
      generalize hm : (n : ℕ) - 1 = m
      have hsucc : (n : ℕ) = m + 1 := by omega
      rw [hsucc, pow_succ, one_div, inv_pow]
      field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n : ℕ)]
  have hnorm_ge := Complex.re_le_norm
    ((∑' m : ℕ, (missingOverpartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ))
  change ‖(∑' m : ℕ, (missingOverpartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ)‖ < 1 at hk
  linarith

end Papers.arxiv_2604_12557
