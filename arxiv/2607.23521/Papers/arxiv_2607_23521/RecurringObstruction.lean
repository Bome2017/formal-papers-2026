module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_23521/README.md. -/

public import Papers.arxiv_2607_23521.MotzkinCoding

/-!
# Recurring Generation-Gap Obstruction

This module formalizes the recurring obstruction sequence `x_k = 10 * 4 ^ k - 2` (`k ≥ 2`)
constructed from the inter-generation gaps of `Pset` (`arXiv:2607.23521v1`). Every element of
`Pset` at most `x_k` is either small (at most `genUpper k`) or large (in generation `k + 1`,
between `genLower (k + 1)` and `genUpper (k + 1)`). From this dichotomy we prove that
`x_k - 1 ∉ boundedSumset 2 Pset` and `x_k ∉ boundedSumset 4 Pset`, establishing the asymptotic
lower-bound mechanism under standard Lean axioms. All declarations live in
`namespace Papers.arxiv_2607_23521`.

## Main declarations

- `obstructionSeq`, `obstructionSeq_def`, `obstructionSeq_strictMono`, `three_le_obstructionSeq`,
  `ge_212_obstructionSeq`, `tendsto_obstructionSeq_atTop`: the sequence `x_k = 10 * 4 ^ k - 2`,
  its strict monotonicity, threshold bounds, and divergence to `∞`.
- `obstructionSeq_lt_genLower`, `le_genUpper_or_in_gen_succ_of_mem_Pset_le_obstructionSeq`:
  upper bound `x_k < genLower (k + 2)` and small/large generation dichotomy for elements of
  `Pset` at most `x_k`.
- `genUpper_succ_lt_obstructionSeq_sub_one`, `obstructionSeq_sub_one_notMem_Pset`,
  `two_mul_genUpper_succ_lt_obstructionSeq_sub_one`, `two_mul_genUpper_succ_add_two_mul_genUpper`,
  `two_mul_genUpper_succ_add_two_mul_genUpper_lt`,
  `three_mul_genLower_succ_eq_obstructionSeq_add_one`: generation-gap arithmetic bounds and
  exact identities comparing `genUpper k`, `genUpper (k + 1)`, and `genLower (k + 1)` against
  `x_k` and `x_k - 1`.
- `obstructionSeq_sub_one_notMem_boundedSumset_two`, `obstructionSeq_notMem_boundedSumset_four`,
  `recurring_obstruction`: the recurring obstruction showing `x_k ∉ boundedSumset 4 Pset` and
  `x_k - 1 ∉ boundedSumset 2 Pset` for all `k ≥ 2`.

## Source correspondence

- `primitive_dyck_tkuriyama_arxiv.tex` (`arXiv:2607.23521v1`):
  - Section 6 (, , `\eqref{eq:obstruction}`,
    lines 1272–1334): `obstructionSeq`, `obstructionSeq_lt_genLower`,
    `le_genUpper_or_in_gen_succ_of_mem_Pset_le_obstructionSeq`,
    `obstructionSeq_sub_one_notMem_boundedSumset_two`, `obstructionSeq_notMem_boundedSumset_four`,
    and `recurring_obstruction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23521

/-! ### 1. The Obstruction Sequence -/

/-- The recurring obstruction sequence `x_k = 10 * 4 ^ k - 2`. -/
def obstructionSeq (k : ℕ) : ℕ :=
  10 * 4 ^ k - 2

/-- Definitional equality for `obstructionSeq`. -/
theorem obstructionSeq_def (k : ℕ) : obstructionSeq k = 10 * 4 ^ k - 2 :=
  rfl

/-- The obstruction sequence `obstructionSeq` is strictly increasing. -/
theorem obstructionSeq_strictMono : StrictMono obstructionSeq := by
  intro a b hab
  rw [obstructionSeq_def, obstructionSeq_def]
  have hlt : 4 ^ a < 4 ^ b := Nat.pow_lt_pow_right (by omega) hab
  have h1 : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by omega)
  omega

/-- For every `k ≥ 1`, `3 ≤ obstructionSeq k`. -/
theorem three_le_obstructionSeq {k : ℕ} (hk : 1 ≤ k) : 3 ≤ obstructionSeq k :=
  (by decide : 3 ≤ obstructionSeq 1).trans (obstructionSeq_strictMono.monotone hk)

/-- For every `k ≥ 3`, `212 ≤ obstructionSeq k`. -/
theorem ge_212_obstructionSeq {k : ℕ} (hk : 3 ≤ k) : 212 ≤ obstructionSeq k :=
  (by decide : 212 ≤ obstructionSeq 3).trans (obstructionSeq_strictMono.monotone hk)

/-- The obstruction sequence tends to infinity along `Filter.atTop`. -/
theorem tendsto_obstructionSeq_atTop :
    Filter.Tendsto obstructionSeq Filter.atTop Filter.atTop :=
  obstructionSeq_strictMono.tendsto_atTop

/-! ### 2. Small/Large Generation Dichotomy and Arithmetic Bounds -/

/-- For `k ≥ 2`, `obstructionSeq k` lies strictly below the least element `genLower (k + 2)` of
generation `k + 2`. -/
theorem obstructionSeq_lt_genLower {k : ℕ} (hk : 2 ≤ k) :
    obstructionSeq k < genLower (k + 2) := by
  have hlt1 : obstructionSeq k < 3 * 4 ^ (k + 1) := by
    rw [obstructionSeq_def, pow_succ]
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    omega
  have hd : 1 ≤ k + 1 := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_succ_of_le hk)
  exact hlt1.trans (three_mul_four_pow_lt_genLower_succ hd)

/-- Every element `p ∈ Pset` with `p ≤ obstructionSeq k` (`k ≥ 2`) is either small
(`p ≤ genUpper k`) or large (`genLower (k + 1) ≤ p ≤ genUpper (k + 1)`). -/
theorem le_genUpper_or_in_gen_succ_of_mem_Pset_le_obstructionSeq {k p : ℕ}
    (hk : 2 ≤ k) (hp : p ∈ Pset) (hle : p ≤ obstructionSeq k) :
    p ≤ genUpper k ∨ (genLower (k + 1) ≤ p ∧ p ≤ genUpper (k + 1)) := by
  set d : ℕ := (quadDigits p).length
  have hgen : inGeneration d p := (inGeneration_def d p).mpr ⟨hp, rfl⟩
  have hd1 : 1 ≤ d := (inGeneration_iff.mp hgen).1
  obtain ⟨hlo, hhi⟩ := generation_bounds hd1 hgen
  have hlt_gen : p < genLower (k + 2) := lt_of_le_of_lt hle (obstructionSeq_lt_genLower hk)
  have hd_le : d ≤ k + 1 := by
    by_contra hgt
    rcases eq_or_lt_of_le (show k + 2 ≤ d by omega) with heq | hlt_d
    · rw [← heq] at hlo
      omega
    · have hmono : genLower (k + 2) < genLower d :=
        genLower_strictMono (by omega) hlt_d
      omega
  rcases eq_or_lt_of_le hd_le with hd_eq | hdk
  · rw [hd_eq] at hlo hhi
    exact Or.inr ⟨hlo, hhi⟩
  · left
    rcases eq_or_lt_of_le (show d ≤ k by omega) with hd_eq | hlt_k
    · rw [hd_eq] at hhi
      exact hhi
    · exact hhi.trans (genUpper_strictMono hd1 hlt_k).le

/-- Every element `p ∈ Pset` with `p ≤ obstructionSeq k` (`k ≥ 2`) satisfies
`p ≤ genUpper (k + 1)`. -/
private lemma le_genUpper_succ_of_mem_Pset_le_obstructionSeq {k p : ℕ}
    (hk : 2 ≤ k) (hp : p ∈ Pset) (hle : p ≤ obstructionSeq k) :
    p ≤ genUpper (k + 1) := by
  rcases le_genUpper_or_in_gen_succ_of_mem_Pset_le_obstructionSeq hk hp hle with hsmall | hlarge
  · exact hsmall.trans (genUpper_strictMono (by omega) (Nat.lt_succ_self k)).le
  · exact hlarge.2

/-- For `k ≥ 2`, `genUpper (k + 1)` is strictly less than `obstructionSeq k - 1`. -/
theorem genUpper_succ_lt_obstructionSeq_sub_one {k : ℕ} (hk : 2 ≤ k) :
    genUpper (k + 1) < obstructionSeq k - 1 := by
  rw [genUpper_def, Nat.add_sub_cancel, obstructionSeq_def, pow_succ]
  have hpow4 : 16 ≤ 4 ^ k :=
    (by decide : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) hk)
  have hsub : 4 ^ k * 4 - 2 ^ k ≤ 4 ^ k * 4 := Nat.sub_le _ _
  omega

/-- For `k ≥ 2`, `obstructionSeq k - 1` lies in the inter-generation gap
`(genUpper (k + 1), genLower (k + 2))` and therefore does not belong to `Pset`. -/
theorem obstructionSeq_sub_one_notMem_Pset {k : ℕ} (hk : 2 ≤ k) :
    obstructionSeq k - 1 ∉ Pset := by
  intro hmem
  have hgt : genUpper (k + 1) < obstructionSeq k - 1 :=
    genUpper_succ_lt_obstructionSeq_sub_one hk
  have hlt : obstructionSeq k - 1 < genLower (k + 2) :=
    lt_of_le_of_lt (Nat.sub_le _ _) (obstructionSeq_lt_genLower hk)
  exact no_Pset_in_generation_gap_full (d := k + 1) (by omega) hmem ⟨hgt, hlt⟩

/-- For `k ≥ 2`, twice the upper bound `genUpper (k + 1)` is strictly less than
`obstructionSeq k - 1`. -/
theorem two_mul_genUpper_succ_lt_obstructionSeq_sub_one {k : ℕ} (hk : 2 ≤ k) :
    2 * genUpper (k + 1) < obstructionSeq k - 1 := by
  have h2U : 2 * genUpper (k + 1) = 8 * 4 ^ k - 2 ^ (k + 1) := by
    rw [genUpper_def, Nat.add_sub_cancel, pow_succ, pow_succ]
    have h24 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
    omega
  rw [h2U, obstructionSeq_def]
  have hpow4 : 16 ≤ 4 ^ k :=
    (by decide : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) hk)
  have hsub : 8 * 4 ^ k - 2 ^ (k + 1) ≤ 8 * 4 ^ k := Nat.sub_le _ _
  omega

/-- Exact identity `2 * genUpper (k + 1) + 2 * genUpper k = 10 * 4 ^ k - 3 * 2 ^ k` for
every `k ≥ 1`. -/
theorem two_mul_genUpper_succ_add_two_mul_genUpper {k : ℕ} (hk : 1 ≤ k) :
    2 * genUpper (k + 1) + 2 * genUpper k = 10 * 4 ^ k - 3 * 2 ^ k := by
  rw [genUpper_def, genUpper_def, Nat.add_sub_cancel, pow_succ]
  have hpow2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have h24 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
  omega

/-- For `k ≥ 2`, the upper bound `2 * genUpper (k + 1) + 2 * genUpper k` is strictly smaller than
`obstructionSeq k`. -/
theorem two_mul_genUpper_succ_add_two_mul_genUpper_lt {k : ℕ} (hk : 2 ≤ k) :
    2 * genUpper (k + 1) + 2 * genUpper k < obstructionSeq k := by
  rw [two_mul_genUpper_succ_add_two_mul_genUpper (by omega), obstructionSeq_def]
  have hpow2 : 4 ≤ 2 ^ k :=
    (by decide : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) hk)
  have h24 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
  omega

/-- Exact identity `3 * genLower (k + 1) = obstructionSeq k + 1` for every `k : ℕ`. -/
theorem three_mul_genLower_succ_eq_obstructionSeq_add_one (k : ℕ) :
    3 * genLower (k + 1) = obstructionSeq k + 1 := by
  rw [three_mul_genLower_succ, obstructionSeq_def]
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  omega

/-! ### 3. Recurring Generation-Gap Obstruction -/

/-- For every `k ≥ 2`, `obstructionSeq k - 1` cannot be written as a sum of at most two elements
of `Pset`. -/
theorem obstructionSeq_sub_one_notMem_boundedSumset_two {k : ℕ} (hk : 2 ≤ k) :
    obstructionSeq k - 1 ∉ boundedSumset 2 Pset := by
  intro hmem
  obtain ⟨t, ht2, q, hq_mem, hsum⟩ := mem_boundedSumset_iff_exists_fin_sum.mp hmem
  have hpos : 0 < obstructionSeq k - 1 := by
    have h3 : 3 ≤ obstructionSeq k := three_le_obstructionSeq (by omega)
    omega
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht_cases with rfl | rfl | rfl
  · simp at hsum
    omega
  · simp only [Fin.sum_univ_one] at hsum
    exact obstructionSeq_sub_one_notMem_Pset hk (hsum ▸ hq_mem 0)
  · simp only [Fin.sum_univ_two] at hsum
    have hq0_le : q 0 ≤ obstructionSeq k := by omega
    have hq1_le : q 1 ≤ obstructionSeq k := by omega
    have h0 : q 0 ≤ genUpper (k + 1) :=
      le_genUpper_succ_of_mem_Pset_le_obstructionSeq hk (hq_mem 0) hq0_le
    have h1 : q 1 ≤ genUpper (k + 1) :=
      le_genUpper_succ_of_mem_Pset_le_obstructionSeq hk (hq_mem 1) hq1_le
    have hlt : 2 * genUpper (k + 1) < obstructionSeq k - 1 :=
      two_mul_genUpper_succ_lt_obstructionSeq_sub_one hk
    omega

/-- For every `k ≥ 2`, `obstructionSeq k` cannot be written as a sum of at most four elements of
`Pset`. -/
theorem obstructionSeq_notMem_boundedSumset_four {k : ℕ} (hk : 2 ≤ k) :
    obstructionSeq k ∉ boundedSumset 4 Pset := by
  intro hmem
  obtain ⟨t, ht4, q, hq_mem, hsum⟩ := mem_boundedSumset_iff_exists_fin_sum.mp hmem
  have hsmall_lt_large : genUpper k < genLower (k + 1) :=
    (genUpper_lt_three_mul_four_pow (by omega)).trans
      (three_mul_four_pow_lt_genLower_succ (by omega))
  have hU_le : genUpper k ≤ genUpper (k + 1) :=
    (genUpper_strictMono (by omega) (Nat.lt_succ_self k)).le
  have hdich : ∀ i : Fin t,
      q i ≤ genUpper k ∨ (genLower (k + 1) ≤ q i ∧ q i ≤ genUpper (k + 1)) := fun i ↦ by
    have hle : q i ≤ obstructionSeq k :=
      hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact le_genUpper_or_in_gen_succ_of_mem_Pset_le_obstructionSeq hk (hq_mem i) hle
  let big : Finset (Fin t) := Finset.univ.filter fun i ↦ genLower (k + 1) ≤ q i
  let small : Finset (Fin t) := Finset.univ.filter fun i ↦ ¬ genLower (k + 1) ≤ q i
  have hsum_split : (∑ i ∈ big, q i) + (∑ i ∈ small, q i) = obstructionSeq k := by
    simpa [big, small, hsum] using
      Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin t)))
        (p := fun i ↦ genLower (k + 1) ≤ q i) (f := q)
  have hcard_split : big.card + small.card = t := by
    simpa [big, small] using
      Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin t)))
        (p := fun i ↦ genLower (k + 1) ≤ q i) (f := fun _ ↦ (1 : ℕ))
  by_cases hNb : big.card ≤ 2
  · have hbig_sum : ∑ i ∈ big, q i ≤ big.card * genUpper (k + 1) := by
      calc
        ∑ i ∈ big, q i ≤ ∑ _i ∈ big, genUpper (k + 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hge : genLower (k + 1) ≤ q i := (Finset.mem_filter.mp hi).2
          rcases hdich i with hle_s | hlg
          · omega
          · exact hlg.2
        _ = big.card * genUpper (k + 1) := by simp
    have hsmall_sum : ∑ i ∈ small, q i ≤ small.card * genUpper k := by
      calc
        ∑ i ∈ small, q i ≤ ∑ _i ∈ small, genUpper k := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hnot : ¬ genLower (k + 1) ≤ q i := (Finset.mem_filter.mp hi).2
          rcases hdich i with hle_s | hlg
          · exact hle_s
          · exact absurd hlg.1 hnot
        _ = small.card * genUpper k := by simp
    have hcomb :
        big.card * genUpper (k + 1) + small.card * genUpper k ≤
          2 * genUpper (k + 1) + 2 * genUpper k := by
      nlinarith
    have hstrict : 2 * genUpper (k + 1) + 2 * genUpper k < obstructionSeq k :=
      two_mul_genUpper_succ_add_two_mul_genUpper_lt hk
    omega
  · have hNb3 : 3 ≤ big.card := by omega
    have hbig_ge : 3 * genLower (k + 1) ≤ ∑ i ∈ big, q i := by
      calc
        3 * genLower (k + 1) ≤ big.card * genLower (k + 1) :=
          Nat.mul_le_mul_right _ hNb3
        _ = ∑ _i ∈ big, genLower (k + 1) := by simp
        _ ≤ ∑ i ∈ big, q i :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hthree : 3 * genLower (k + 1) = obstructionSeq k + 1 :=
      three_mul_genLower_succ_eq_obstructionSeq_add_one k
    omega

/-- Recurring generation-gap obstruction: for every `k ≥ 2`, `obstructionSeq k` does not lie in
`boundedSumset 4 Pset` and `obstructionSeq k - 1` does not lie in `boundedSumset 2 Pset`. -/
theorem recurring_obstruction {k : ℕ} (hk : 2 ≤ k) :
    obstructionSeq k ∉ boundedSumset 4 Pset ∧ obstructionSeq k - 1 ∉ boundedSumset 2 Pset :=
  ⟨obstructionSeq_notMem_boundedSumset_four hk,
    obstructionSeq_sub_one_notMem_boundedSumset_two hk⟩

end Papers.arxiv_2607_23521
