module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Malik, Rishabh Sarma, "Overpartitions
   with repeated smallest non-overlined part", arXiv:2601.15601 (v2),
   https://arxiv.org/abs/2601.15601. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15601.Defs
public import Papers.arxiv_2601_15601.OverpartitionGenFun
public import Papers.arxiv_2601_15601.MainTheorems

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Applications to Overpartitions

This module formalizes Section 4 ("Applications to overpartitions") of Malik and Sarma's paper
*"Overpartitions with repeated smallest non-overlined part"* (`arXiv:2601.15601v2`, `paper.tex`),
under standard Lean axioms:

- Generating-function specialization and zero value for `\overline{p}_{uu}(n)` (overpartitions
  with no non-overlined `1`'s and `2`'s): `hasSum_noNonOverlinedOneTwoOverpartitionCount`,
  `tsum_noNonOverlinedOneTwoOverpartitionCount`, `noNonOverlinedOneTwoOverpartitionCount_zero`.
- Rearranged `k = 1` and `k = 2` generating-function identities over any complete normed field `𝕜`
  with `‖q‖ < 1`: `genfun_rearranged_k1_sptk`, `genfun_rearranged_k2_sptk`,
  `genfun_rearranged_k1_sptko`, `genfun_rearranged_k1_sptko'`.
- Combinatorial identities obtained by comparing coefficients of `q ^ n` (Corollaries 4.1--4.4):
  `corollary_4_1`, `corollary_4_2`, `corollary_4_3`, `corollary_4_4`.
- Concrete numerical verifications matching Tables 1 and 2 and the Section 4 prose (`n = 4` and
  `n = 5`, including `\overline{p}_{ou}(4) = 2`, `\overline{p}_{ou}'(4) = 2`, `b_e(1, 3) = 1`,
  and `b_o(1, 3) = 2`): `example_table_1`, `example_cor_4_2_n4`, `example_table_2`,
  `example_cor_4_4_n5`, `example_cor_4_4_B_counts`.
- Concrete counterexample theorems witnessing that the four `n = 1`-indexed generating-function
  displays in Section 4 (`paper.tex` lines 528, 531, 533, and 569, for `\overline{p}`,
  `\overline{p}_e`, `\overline{p}_o`, and `\overline{p}_{ou}'`) differ from the corresponding
  infinite products by the `n = 0` term `1`:
  `counterexample_sec4_overpartition_lower_index`,
  `counterexample_sec4_evenOverpartition_lower_index`,
  `counterexample_sec4_oddOverpartition_lower_index`,
  `counterexample_sec4_oddNoNonOverlinedOneDiff_lower_index`.
-/

public section

namespace Papers.arxiv_2601_15601

/-! ### Part 1: `\overline{p}_{uu}` Generating Function and Rearranged Identities -/

section PuuGenFun

private theorem overpartitionAP_one_three_one (n : ℕ) :
    overpartitionAP 1 3 1 n = noNonOverlinedOneTwoOverpartitions n := by
  ext x
  simp only [mem_overpartitionAP, mem_noNonOverlinedOneTwoOverpartitions, and_congr_right_iff]
  intro hov
  constructor
  · rintro ⟨_, h2⟩
    refine ⟨fun h1 ↦ ?_, fun h2mem ↦ ?_⟩
    · have := (h2 1 h1).1; omega
    · have := (h2 2 h2mem).1; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha ↦ ⟨?_, Nat.mod_one _⟩, fun b hb ↦ ⟨?_, Nat.mod_one _⟩⟩
    · have hmem : a ∈ x.1.parts :=
        Multiset.mem_toFinset.mp ((Nat.Partition.isOverpartition_iff.mp hov) ha)
      exact x.1.parts_pos hmem
    · have hmem : b ∈ x.1.parts :=
        Multiset.mem_of_le (Multiset.sub_le_self _ _) (nonOverlinedParts_def x ▸ hb)
      have hpos := x.1.parts_pos hmem
      have hne1 : b ≠ 1 := fun h ↦ h1 (h ▸ hb)
      have hne2 : b ≠ 2 := fun h ↦ h2 (h ▸ hb)
      omega

/-- Generating function (`HasSum` form) for `\overline{p}_{uu}(n)`, the number of overpartitions
with no non-overlined `1`'s and `2`'s (Corollary 4.2 of `arXiv:2601.15601v2`). -/
theorem hasSum_noNonOverlinedOneTwoOverpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (noNonOverlinedOneTwoOverpartitionCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 3) q) := by
  have h := hasSum_overpartitionAPSigned (𝕜 := 𝕜) (a₀ := 1) (b₀ := 3) (d := 1)
    le_rfl (by omega) le_rfl (ε := 1) (by simp) hq
  have heq : ∀ n, (overpartitionAPSigned 1 3 1 1 n : 𝕜) =
      (noNonOverlinedOneTwoOverpartitionCount n : 𝕜) := fun n ↦ by
    rw [overpartitionAPSigned_def, overpartitionAP_one_three_one,
      noNonOverlinedOneTwoOverpartitionCount_def]
    simp
  simpa only [heq, Int.cast_one, neg_mul, one_mul, pow_one] using h

/-- Generating function (`tsum` form) for `\overline{p}_{uu}(n)`, the number of overpartitions
with no non-overlined `1`'s and `2`'s (Corollary 4.2 of `arXiv:2601.15601v2`). -/
theorem tsum_noNonOverlinedOneTwoOverpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (noNonOverlinedOneTwoOverpartitionCount n : 𝕜) * q ^ n =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 3) q :=
  (hasSum_noNonOverlinedOneTwoOverpartitionCount hq).tsum_eq

/-- At `n = 0`, `\overline{p}_{uu}(0) = 1` (the empty overpartition). -/
@[simp]
theorem noNonOverlinedOneTwoOverpartitionCount_zero :
    noNonOverlinedOneTwoOverpartitionCount 0 = 1 := by
  rw [noNonOverlinedOneTwoOverpartitionCount_def]
  have hsub : noNonOverlinedOneTwoOverpartitions 0 = Nat.Partition.overpartitions 0 := by
    ext ⟨p, S⟩
    simp only [mem_noNonOverlinedOneTwoOverpartitions, Nat.Partition.mem_overpartitions,
      and_iff_left_iff_imp]
    intro _
    have hparts : p.parts = 0 := by
      by_contra hne
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      have := p.parts_pos ha
      have hle : a ≤ 0 := p.parts_sum ▸ Multiset.le_sum_of_mem ha
      omega
    have hp1 : 1 ∉ nonOverlinedParts (p, S) := fun h ↦ by
      have h1 := Multiset.mem_of_le (Multiset.sub_le_self _ _) (nonOverlinedParts_def (p, S) ▸ h)
      rw [hparts] at h1
      exact Multiset.notMem_zero 1 h1
    have hp2 : 2 ∉ nonOverlinedParts (p, S) := fun h ↦ by
      have h2 := Multiset.mem_of_le (Multiset.sub_le_self _ _) (nonOverlinedParts_def (p, S) ▸ h)
      rw [hparts] at h2
      exact Multiset.notMem_zero 2 h2
    exact ⟨hp1, hp2⟩
  rw [hsub, ← Nat.Partition.overpartitionCount_def, Nat.Partition.overpartitionCount_zero]

end PuuGenFun

section RearrangedGenFuns

private theorem one_add_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    {z : 𝕜} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have hz_eq : z = -1 := by linear_combination h
  rw [hz_eq, norm_neg, norm_one] at hz
  exact lt_irrefl 1 hz

private theorem norm_pow_lt_one_of_pos {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

private theorem tsum_shift_mul {𝕜 : Type*} [NormedField 𝕜] {f : ℕ → 𝕜} (q : 𝕜) (d : ℕ) :
    (∑' n : ℕ, f n * q ^ (n + (d + 1))) = q ^ d * ∑' n : ℕ, f n * q ^ (n + 1) := by
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [pow_add, pow_add]; ring

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Rearranged `k = 1` generating-function identity relating `sptOverpartitionCount 1` to the
generating function of `\overline{p}_u(n)` (overpartitions with no non-overlined `1`'s). -/
theorem genfun_rearranged_k1_sptk {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sptOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) +
        (∑' n : ℕ, (sptOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 2)) + 1 =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q := by
  have h1q : 1 + q ≠ 0 := one_add_ne_zero_of_norm_lt_one hq
  have hshift : TauCeti.qPochhammerInf (-q) q = (1 + q) * TauCeti.qPochhammerInf (-(q ^ 2)) q := by
    simpa only [sub_neg_eq_add, neg_mul, ← sq] using TauCeti.qPochhammerInf_eq_mul_shift hq (-q)
  have hmain := theorem_2_1 hq le_rfl
  simp only [pBar_one, one_mul, pow_one, Nat.sub_self, TauCeti.qPochhammer_zero,
    TauCeti.qPochhammer_one, sub_neg_eq_add, neg_one_mul] at hmain
  have hmul : (∑' n : ℕ, (sptOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 2)) =
      q * ∑' n : ℕ, (sptOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1) := by
    simpa only [pow_one] using
      tsum_shift_mul (f := fun n ↦ (sptOverpartitionCount 1 (n + 1) : 𝕜)) q 1
  rw [hmul, show (∑' n : ℕ, (sptOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) +
      q * (∑' n : ℕ, (sptOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) + 1 =
      (1 + q) * (∑' n : ℕ, (sptOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) + 1 by ring,
    hmain, hshift]
  field_simp [h1q]
  ring

/-- Rearranged `k = 2` generating-function identity relating `sptOverpartitionCount 2`,
`\overline{p}_{uu}(n)`, and `\overline{p}_u(n)` (Corollary 4.2 of `arXiv:2601.15601v2`). -/
theorem genfun_rearranged_k2_sptk {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 1)) +
        (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 2)) +
        (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 3)) +
        (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 4)) +
        TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 3) q =
      2 * q * (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q) + (1 - q) := by
  have h1q : 1 + q ≠ 0 := one_add_ne_zero_of_norm_lt_one hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
  have h1q2 : 1 + q ^ 2 ≠ 0 := one_add_ne_zero_of_norm_lt_one hq2
  have h1subq2 : 1 - q ^ 2 ≠ 0 := by
    have h := one_add_ne_zero_of_norm_lt_one (z := -(q ^ 2)) (by simpa using hq2)
    simpa only [← sub_eq_add_neg] using h
  have hq3_ne : TauCeti.qPochhammerInf (q ^ 3) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_lt_one_of_pos hq (by omega))
  have hshift_num : TauCeti.qPochhammerInf (-q) q =
      (1 + q) * TauCeti.qPochhammerInf (-(q ^ 2)) q := by
    simpa only [sub_neg_eq_add, neg_mul, ← sq] using TauCeti.qPochhammerInf_eq_mul_shift hq (-q)
  have hshift_den : TauCeti.qPochhammerInf (q ^ 2) q =
      (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 3) q := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ 2)
    have hp : q ^ 2 * q = q ^ 3 := by ring
    rw [hp] at h; exact h
  have hmain := theorem_2_1 hq (by omega : 1 ≤ 2)
  have hpBar2 : pBar 2 q = (q - 1 + q * (1 + q)) / (1 + q ^ 2) := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, pBar_succ_succ]
    simp only [Nat.zero_add, pBar_one, pow_one, mul_one]
  have hpoch1 : TauCeti.qPochhammer q q (2 - 1) = 1 - q := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, TauCeti.qPochhammer_one]
  have hpoch2 : TauCeti.qPochhammer (-q) q 2 = (1 + q) * (1 + q ^ 2) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one, pow_one]
    ring
  have hsign2 : (-1 : 𝕜) ^ 2 = 1 := by ring
  rw [hpBar2, hpoch1, hpoch2, hsign2, one_mul] at hmain
  have hmul2 : (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 2)) =
      q * ∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 1) := by
    simpa only [pow_one] using
      tsum_shift_mul (f := fun n ↦ (sptOverpartitionCount 2 (n + 1) : 𝕜)) q 1
  have hmul3 : (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 3)) =
      q ^ 2 * ∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 1) :=
    tsum_shift_mul (f := fun n ↦ (sptOverpartitionCount 2 (n + 1) : 𝕜)) q 2
  have hmul4 : (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 4)) =
      q ^ 3 * ∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 1) :=
    tsum_shift_mul (f := fun n ↦ (sptOverpartitionCount 2 (n + 1) : 𝕜)) q 3
  rw [hmul2, hmul3, hmul4,
    show (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 1)) +
        q * (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 1)) +
        q ^ 2 * (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 1)) +
        q ^ 3 * (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 1)) =
      (1 + q) * (1 + q ^ 2) *
        (∑' n : ℕ, (sptOverpartitionCount 2 (n + 1) : 𝕜) * q ^ (n + 1)) by ring,
    hmain, hshift_num, hshift_den]
  field_simp [h1q, h1q2, h1subq2, hq3_ne]
  ring

/-- Rearranged `k = 1` generating-function identity relating `sptOddOverpartitionCount 1` to the
generating functions of `\overline{p}_e(n)` and `\overline{p}_{ou}(n)` (overpartitions into odd
parts with no non-overlined `1`'s). -/
theorem genfun_rearranged_k1_sptko {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sptOddOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) +
        (∑' n : ℕ, (sptOddOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 3)) + 2 * q =
      2 * q * (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) +
        q * (TauCeti.qPochhammerInf (-q) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
  have h1q2 : 1 + q ^ 2 ≠ 0 := one_add_ne_zero_of_norm_lt_one hq2
  have hshift : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) =
      (1 + q ^ 2) * TauCeti.qPochhammerInf (-(q ^ 4)) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-(q ^ 2))
    have hpow : -(q ^ 2) * q ^ 2 = -(q ^ 4) := by ring
    rw [sub_neg_eq_add, hpow] at h; exact h
  have hmain := theorem_2_4 hq le_rfl
  simp only [vBar_one, wBar_one, pow_one, Nat.sub_self, TauCeti.qPochhammer_zero,
    TauCeti.qPochhammer_one, sub_neg_eq_add] at hmain
  have hmul : (∑' n : ℕ, (sptOddOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 3)) =
      q ^ 2 * ∑' n : ℕ, (sptOddOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1) :=
    tsum_shift_mul (f := fun n ↦ (sptOddOverpartitionCount 1 (n + 1) : 𝕜)) q 2
  rw [hmul, show (∑' n : ℕ, (sptOddOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) +
      q ^ 2 * (∑' n : ℕ, (sptOddOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) + 2 * q =
      (1 + q ^ 2) * (∑' n : ℕ, (sptOddOverpartitionCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) + 2 * q by
        ring,
    hmain, hshift]
  field_simp [h1q2]
  ring

/-- Rearranged `k = 1` generating-function identity relating `sptOddDiffCount 1` to the signed
generating function of `\overline{p}_{ou}'(n)` (overpartitions into odd parts with no
non-overlined `1`'s). -/
theorem genfun_rearranged_k1_sptko' {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sptOddDiffCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) +
        (∑' n : ℕ, (sptOddDiffCount 1 (n + 1) : 𝕜) * q ^ (n + 3)) =
      2 * q - q * (TauCeti.qPochhammerInf q (q ^ 2) /
        TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
  have h1q : 1 + q ≠ 0 := one_add_ne_zero_of_norm_lt_one hq
  have h1q2 : 1 + q ^ 2 ≠ 0 := one_add_ne_zero_of_norm_lt_one hq2
  have hshift : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      (1 + q) * TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q)
    have hpow : -q * q ^ 2 = -(q ^ 3) := by ring
    rw [sub_neg_eq_add, hpow] at h; exact h
  have hmain := theorem_2_6 hq le_rfl
  simp only [tBar_one, pow_one, Nat.sub_self, TauCeti.qPochhammer_zero,
    TauCeti.qPochhammer_one, sub_neg_eq_add] at hmain
  have hmul : (∑' n : ℕ, (sptOddDiffCount 1 (n + 1) : 𝕜) * q ^ (n + 3)) =
      q ^ 2 * ∑' n : ℕ, (sptOddDiffCount 1 (n + 1) : 𝕜) * q ^ (n + 1) :=
    tsum_shift_mul (f := fun n ↦ (sptOddDiffCount 1 (n + 1) : 𝕜)) q 2
  rw [hmul, show (∑' n : ℕ, (sptOddDiffCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) +
      q ^ 2 * (∑' n : ℕ, (sptOddDiffCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) =
      (1 + q ^ 2) * (∑' n : ℕ, (sptOddDiffCount 1 (n + 1) : 𝕜) * q ^ (n + 1)) by ring,
    hmain, hshift]
  have hcancel :
      (1 + q) * (TauCeti.qPochhammerInf q (q ^ 2) /
          ((1 + q) * TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2))) =
        TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ h1q]
  calc (1 + q ^ 2) * (-(q * (1 + q)) / (1 + q ^ 2) *
          (TauCeti.qPochhammerInf q (q ^ 2) /
            ((1 + q) * TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2))) +
          2 * q * (1 / (1 + q ^ 2)))
      = -(q * ((1 + q) * (TauCeti.qPochhammerInf q (q ^ 2) /
            ((1 + q) * TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2))))) + 2 * q := by
        field_simp [h1q2]
    _ = 2 * q - q * (TauCeti.qPochhammerInf q (q ^ 2) /
          TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2)) := by
        rw [hcancel]; ring

end RearrangedGenFuns

/-! ### Part 2: Power-Series Coefficient Uniqueness and Corollaries -/

private theorem power_series_coeff_eq_zero {c : ℕ → ℝ}
    (hc : ∀ q : ℝ, ‖q‖ < 1 → Summable (fun n ↦ c n * q ^ n) ∧ ∑' n, c n * q ^ n = 0) :
    ∀ n, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hshift : ∀ q : ℝ, ‖q‖ < 1 → q ≠ 0 →
        Summable (fun m ↦ c (m + n) * q ^ m) ∧ ∑' m, c (m + n) * q ^ m = 0 := by
      intro q hq hq0
      obtain ⟨hsum, htsum⟩ := hc q hq
      have hsplit := hsum.sum_add_tsum_nat_add n
      have hfin : ∑ k ∈ Finset.range n, c k * q ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
      rw [hfin, zero_add, htsum] at hsplit
      have htail : Summable fun m ↦ c (m + n) * q ^ (m + n) :=
        hsum.comp_injective (add_left_injective n)
      have hfac : (fun m ↦ c (m + n) * q ^ (m + n)) = fun m ↦ q ^ n * (c (m + n) * q ^ m) := by
        ext m; rw [pow_add]; ring
      rw [hfac] at htail hsplit
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
      have hred : Summable fun m ↦ c (m + n) * q ^ m := by
        simpa only [inv_mul_cancel_left₀ hqn] using htail.mul_left (q ^ n)⁻¹
      rw [tsum_mul_left] at hsplit
      exact ⟨hred, (mul_eq_zero.mp hsplit).resolve_left hqn⟩
    have hhalf : Summable fun m ↦ c (m + n) * (1 / 2 : ℝ) ^ m :=
      (hshift (1 / 2) (by norm_num) (by norm_num)).1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hhalf.tendsto_atTop_zero 1 zero_lt_one
    set M : ℝ := 1 + ∑ k ∈ Finset.range N, ‖c (k + n) * (1 / 2 : ℝ) ^ k‖
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖c (k + n) * (1 / 2 : ℝ) ^ k‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hM_pos : 0 < M := by linarith
    have hbound : ∀ m, ‖c (m + n) * (1 / 2 : ℝ) ^ m‖ ≤ M := fun m ↦ by
      by_cases hm : m < N
      · have := Finset.single_le_sum (f := fun k ↦ ‖c (k + n) * (1 / 2 : ℝ) ^ k‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)
        linarith
      · have hlt := hN m (Nat.le_of_not_lt hm); rw [dist_zero_right] at hlt; linarith
    by_contra hne
    have hpos : 0 < |c n| := abs_pos.mpr hne
    set q : ℝ := min (1 / 4 : ℝ) (|c n| / (8 * M))
    have hq_pos : 0 < q := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hq_le_quarter : q ≤ 1 / 4 := min_le_left _ _
    have hq_le_bound : q ≤ |c n| / (8 * M) := min_le_right _ _
    have hq_norm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq_pos]; linarith
    obtain ⟨hq_sum, hq_tsum⟩ := hshift q hq_norm (ne_of_gt hq_pos)
    have hzero_add := hq_sum.tsum_eq_zero_add
    rw [hq_tsum, zero_add, pow_zero, mul_one] at hzero_add
    have hcn_eq : c n = -∑' m : ℕ, c (m + 1 + n) * q ^ (m + 1) := by linarith
    have h2q_lt : 2 * q < 1 := by linarith
    have h2q_nn : 0 ≤ 2 * q := by linarith
    have hgeom : Summable fun m : ℕ ↦ M * (2 * q) ^ (m + 1) :=
      ((summable_geometric_of_lt_one h2q_nn h2q_lt).mul_left (M * (2 * q))).congr fun m ↦ by
        rw [pow_succ']; ring
    have hterm_le : ∀ m : ℕ, ‖c (m + 1 + n) * q ^ (m + 1)‖ ≤ M * (2 * q) ^ (m + 1) := fun m ↦ by
      have hrew : c (m + 1 + n) * q ^ (m + 1) =
          (c (m + 1 + n) * (1 / 2 : ℝ) ^ (m + 1)) * (2 * q) ^ (m + 1) := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring
      rw [hrew, norm_mul, norm_pow, Real.norm_of_nonneg h2q_nn]
      exact mul_le_mul_of_nonneg_right (hbound (m + 1)) (pow_nonneg h2q_nn _)
    have htail_norm : Summable fun m : ℕ ↦ ‖c (m + 1 + n) * q ^ (m + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
    have hgeom_tsum : ∑' m : ℕ, M * (2 * q) ^ (m + 1) = M * (2 * q) * (1 - 2 * q)⁻¹ := by
      have hrew : (fun m : ℕ ↦ M * (2 * q) ^ (m + 1)) = fun m ↦ (M * (2 * q)) * (2 * q) ^ m := by
        ext m; rw [pow_succ']; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one h2q_nn h2q_lt]
    have hinv_le : (1 - 2 * q)⁻¹ ≤ 2 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans (by norm_num)
    have hfinal : |c n| ≤ |c n| / 2 := calc
      |c n| = ‖-∑' m : ℕ, c (m + 1 + n) * q ^ (m + 1)‖ := by rw [← Real.norm_eq_abs, hcn_eq]
      _ = ‖∑' m : ℕ, c (m + 1 + n) * q ^ (m + 1)‖ := norm_neg _
      _ ≤ ∑' m : ℕ, ‖c (m + 1 + n) * q ^ (m + 1)‖ := norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' m : ℕ, M * (2 * q) ^ (m + 1) := Summable.tsum_le_tsum hterm_le htail_norm hgeom
      _ = M * (2 * q) * (1 - 2 * q)⁻¹ := hgeom_tsum
      _ ≤ M * (2 * q) * 2 :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (le_of_lt hM_pos) h2q_nn)
      _ = 4 * M * q := by ring
      _ ≤ 4 * M * (|c n| / (8 * M)) := mul_le_mul_of_nonneg_left hq_le_bound (by linarith)
      _ = |c n| / 2 := by field_simp [ne_of_gt hM_pos]; ring
    linarith

private theorem power_series_coeff_eq {a b : ℕ → ℝ}
    (h : ∀ q : ℝ, ‖q‖ < 1 →
      Summable (fun n ↦ a n * q ^ n) ∧ Summable (fun n ↦ b n * q ^ n) ∧
        ∑' n, a n * q ^ n = ∑' n, b n * q ^ n) :
    ∀ n, a n = b n := by
  have hzero : ∀ n, a n - b n = 0 := power_series_coeff_eq_zero fun q hq ↦ by
    obtain ⟨ha, hb, heq⟩ := h q hq
    have hsub : (fun n ↦ (a n - b n) * q ^ n) = fun n ↦ a n * q ^ n - b n * q ^ n := by
      ext n; exact sub_mul _ _ _
    rw [hsub]
    exact ⟨ha.sub hb, by rw [ha.tsum_sub hb, heq, sub_self]⟩
  exact fun n ↦ sub_eq_zero.mp (hzero n)

private theorem hasSum_shift_pow {f : ℕ → ℝ} {L q : ℝ} (d : ℕ)
    (hf : HasSum (fun n ↦ f n * q ^ n) L) :
    HasSum (fun n ↦ (if d ≤ n then f (n - d) else 0) * q ^ n) (q ^ d * L) := by
  rw [← hasSum_nat_add_iff' d]
  have hfin : ∑ i ∈ Finset.range d, (if d ≤ i then f (i - d) else 0) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hfin, sub_zero]
  refine (hf.mul_left (q ^ d)).congr_fun fun m ↦ ?_
  simp only [Nat.le_add_left d m, ↓reduceIte, Nat.add_sub_cancel]
  rw [pow_add]; ring

private theorem hasSum_single_pow (k : ℕ) (c q : ℝ) :
    HasSum (fun n : ℕ ↦ (if n = k then c else 0) * q ^ n) (c * q ^ k) :=
  (hasSum_ite_eq k (c * q ^ k)).congr_fun fun n ↦ by split_ifs with h <;> simp [h]

private theorem hasSum_succ_of_zero {f : ℕ → ℝ} {L q : ℝ}
    (hf : HasSum (fun n ↦ f n * q ^ n) L) (h0 : f 0 = 0) :
    HasSum (fun n ↦ f n * q ^ n) (∑' n : ℕ, f (n + 1) * q ^ (n + 1)) := by
  have heq : ∑' n : ℕ, f n * q ^ n = ∑' n : ℕ, f (n + 1) * q ^ (n + 1) := by
    rw [hf.summable.tsum_eq_zero_add, h0, zero_mul, zero_add]
  rw [← heq]; exact hf.summable.hasSum

private theorem hasSum_spt_shift {f : ℕ → ℝ} {L q : ℝ} (d : ℕ)
    (hf : HasSum (fun n ↦ f n * q ^ n) L) (h0 : f 0 = 0) :
    HasSum (fun n ↦ (if d ≤ n then f (n - d) else 0) * q ^ n)
      (∑' n : ℕ, f (n + 1) * q ^ (n + (d + 1))) := by
  have h := hasSum_shift_pow d (hasSum_succ_of_zero hf h0)
  rwa [← tsum_shift_mul q d] at h

/-- Corollary 4.1 (`cor:corsptk` of `paper.tex`): for every `n > 1`,
`sptOverpartitionCount 1 n + sptOverpartitionCount 1 (n - 1)` equals `\overline{p}_u(n)`
(the number of overpartitions of `n` with no non-overlined `1`'s). -/
theorem corollary_4_1 {n : ℕ} (hn : 1 < n) :
    sptOverpartitionCount 1 n + sptOverpartitionCount 1 (n - 1) =
      noNonOverlinedOneOverpartitionCount n := by
  let a : ℕ → ℝ := fun m ↦
    (sptOverpartitionCount 1 m : ℝ) +
      (if 1 ≤ m then (sptOverpartitionCount 1 (m - 1) : ℝ) else 0) +
      (if m = 0 then 1 else 0)
  have hcoeff : ∀ m, a m = (noNonOverlinedOneOverpartitionCount m : ℝ) :=
    power_series_coeff_eq fun q hq ↦ by
      have h1 := hasSum_theorem_2_1 (𝕜 := ℝ) hq le_rfl
      have h0 : (sptOverpartitionCount 1 0 : ℝ) = 0 := by simp
      have hconst : HasSum (fun m : ℕ ↦ (if m = 0 then (1 : ℝ) else 0) * q ^ m) 1 := by
        simpa only [pow_zero, mul_one] using hasSum_single_pow 0 1 q
      have ha_has : HasSum (fun m ↦ a m * q ^ m)
          (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q) := by
        have hsum : HasSum (fun m ↦ a m * q ^ m) _ :=
          (((hasSum_succ_of_zero h1 h0).add (hasSum_spt_shift 1 h1 h0)).add hconst).congr_fun
            fun m ↦ by dsimp only [a]; ring
        rwa [genfun_rearranged_k1_sptk hq] at hsum
      have hb_has := hasSum_noNonOverlinedOneOverpartitionCount (𝕜 := ℝ) hq
      exact ⟨ha_has.summable, hb_has.summable, ha_has.tsum_eq.trans hb_has.tsum_eq.symm⟩
  have hn' := hcoeff n
  have h1le : 1 ≤ n := by omega
  have hne0 : n ≠ 0 := by omega
  simp only [a, h1le, hne0, ↓reduceIte, add_zero] at hn'
  exact_mod_cast hn'

/-- Corollary 4.2 (`cor:corsptk2` of `paper.tex`, `arXiv:2601.15601v2`): for every `n > 1`,
`sptOverpartitionCount 2 n + sptOverpartitionCount 2 (n - 1) + sptOverpartitionCount 2 (n - 2) +
sptOverpartitionCount 2 (n - 3) + noNonOverlinedOneTwoOverpartitionCount n =
2 * noNonOverlinedOneOverpartitionCount (n - 1)`.
Note that for `n = 2`, `n - 3 = 0` in `ℕ` and `sptOverpartitionCount 2 0 = 0`, matching
`\overline{\mathrm{spt}}2(-1) = 0`. -/
theorem corollary_4_2 {n : ℕ} (hn : 1 < n) :
    sptOverpartitionCount 2 n + sptOverpartitionCount 2 (n - 1) +
        sptOverpartitionCount 2 (n - 2) + sptOverpartitionCount 2 (n - 3) +
        noNonOverlinedOneTwoOverpartitionCount n =
      2 * noNonOverlinedOneOverpartitionCount (n - 1) := by
  let a : ℕ → ℝ := fun m ↦
    (sptOverpartitionCount 2 m : ℝ) +
      (if 1 ≤ m then (sptOverpartitionCount 2 (m - 1) : ℝ) else 0) +
      (if 2 ≤ m then (sptOverpartitionCount 2 (m - 2) : ℝ) else 0) +
      (if 3 ≤ m then (sptOverpartitionCount 2 (m - 3) : ℝ) else 0) +
      (noNonOverlinedOneTwoOverpartitionCount m : ℝ)
  let b : ℕ → ℝ := fun m ↦
    (if 1 ≤ m then 2 * (noNonOverlinedOneOverpartitionCount (m - 1) : ℝ) else 0) +
      ((if m = 0 then 1 else 0) - (if m = 1 then 1 else 0))
  have hcoeff : ∀ m, a m = b m := power_series_coeff_eq fun q hq ↦ by
    have h1 := hasSum_theorem_2_1 (𝕜 := ℝ) hq (by omega : 1 ≤ 2)
    have h0 : (sptOverpartitionCount 2 0 : ℝ) = 0 := by simp
    have ha_has : HasSum (fun m ↦ a m * q ^ m)
        (2 * q * (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q) +
          (1 - q)) := by
      have hsum : HasSum (fun m ↦ a m * q ^ m) _ :=
        (((((hasSum_succ_of_zero h1 h0).add (hasSum_spt_shift 1 h1 h0)).add
            (hasSum_spt_shift 2 h1 h0)).add (hasSum_spt_shift 3 h1 h0)).add
          (hasSum_noNonOverlinedOneTwoOverpartitionCount (𝕜 := ℝ) hq)).congr_fun
          fun m ↦ by dsimp only [a]; ring
      rwa [genfun_rearranged_k2_sptk hq] at hsum
    have hno1 : HasSum (fun m ↦ (2 * (noNonOverlinedOneOverpartitionCount m : ℝ)) * q ^ m)
        (2 * (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q)) :=
      ((hasSum_noNonOverlinedOneOverpartitionCount (𝕜 := ℝ) hq).mul_left 2).congr_fun
        fun m ↦ by ring
    have hc0 : HasSum (fun m : ℕ ↦ (if m = 0 then (1 : ℝ) else 0) * q ^ m) 1 := by
      simpa only [pow_zero, mul_one] using hasSum_single_pow 0 1 q
    have hc1 : HasSum (fun m : ℕ ↦ (if m = 1 then (1 : ℝ) else 0) * q ^ m) q := by
      simpa only [pow_one, one_mul] using hasSum_single_pow 1 1 q
    have hb_has : HasSum (fun m ↦ b m * q ^ m)
        (2 * q * (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q) +
          (1 - q)) := by
      have hsum : HasSum (fun m ↦ b m * q ^ m) _ :=
        ((hasSum_shift_pow 1 hno1).add (hc0.sub hc1)).congr_fun fun m ↦ by
          dsimp only [b]; ring
      have hrhs :
          q ^ 1 * (2 * (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q)) +
              (1 - q) =
            2 * q * (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q) +
              (1 - q) := by ring
      rwa [hrhs] at hsum
    exact ⟨ha_has.summable, hb_has.summable, ha_has.tsum_eq.trans hb_has.tsum_eq.symm⟩
  have hn' := hcoeff n
  have h1le : 1 ≤ n := by omega
  have h2le : 2 ≤ n := by omega
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  have h3 : (if 3 ≤ n then (sptOverpartitionCount 2 (n - 3) : ℝ) else 0) =
      (sptOverpartitionCount 2 (n - 3) : ℝ) := by
    split_ifs with h
    · rfl
    · have : n - 3 = 0 := by omega
      rw [this, sptOverpartitionCount_zero, Nat.cast_zero]
  simp only [a, b, h1le, h2le, hne0, hne1, ↓reduceIte, sub_zero, add_zero] at hn'
  rw [h3] at hn'
  exact_mod_cast hn'

/-- Corollary 4.3 (`cor:corsptko` of `paper.tex`, `arXiv:2601.15601v2`): for every `n > 2`,
`sptOddOverpartitionCount 1 n + sptOddOverpartitionCount 1 (n - 2)` equals
`2 * \overline{p}_e(n - 1) + \overline{p}_{ou}(n - 1)`. -/
theorem corollary_4_3 {n : ℕ} (hn : 2 < n) :
    sptOddOverpartitionCount 1 n + sptOddOverpartitionCount 1 (n - 2) =
      2 * evenOverpartitionCount (n - 1) + oddNoNonOverlinedOneCount (n - 1) := by
  let a : ℕ → ℝ := fun m ↦
    (sptOddOverpartitionCount 1 m : ℝ) +
      (if 2 ≤ m then (sptOddOverpartitionCount 1 (m - 2) : ℝ) else 0) +
      (if m = 1 then 2 else 0)
  let b : ℕ → ℝ := fun m ↦
    (if 1 ≤ m then 2 * (evenOverpartitionCount (m - 1) : ℝ) else 0) +
      (if 1 ≤ m then (oddNoNonOverlinedOneCount (m - 1) : ℝ) else 0)
  have hcoeff : ∀ m, a m = b m := power_series_coeff_eq fun q hq ↦ by
    have h1 := hasSum_theorem_2_4 (𝕜 := ℝ) hq le_rfl
    have h0 : (sptOddOverpartitionCount 1 0 : ℝ) = 0 := by simp
    have hlin : HasSum (fun m : ℕ ↦ (if m = 1 then (2 : ℝ) else 0) * q ^ m) (2 * q) := by
      simpa only [pow_one] using hasSum_single_pow 1 2 q
    have ha_has : HasSum (fun m ↦ a m * q ^ m)
        (2 * q * (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) +
          q * (TauCeti.qPochhammerInf (-q) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 3) (q ^ 2))) := by
      have hsum : HasSum (fun m ↦ a m * q ^ m) _ :=
        (((hasSum_succ_of_zero h1 h0).add (hasSum_spt_shift 2 h1 h0)).add hlin).congr_fun
          fun m ↦ by dsimp only [a]; ring
      rwa [genfun_rearranged_k1_sptko hq] at hsum
    have hev : HasSum (fun m ↦ (2 * (evenOverpartitionCount m : ℝ)) * q ^ m)
        (2 * (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) :=
      ((hasSum_evenOverpartitionCount (𝕜 := ℝ) hq).mul_left 2).congr_fun fun m ↦ by ring
    have hb_has : HasSum (fun m ↦ b m * q ^ m)
        (2 * q * (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) +
          q * (TauCeti.qPochhammerInf (-q) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 3) (q ^ 2))) := by
      have hsum : HasSum (fun m ↦ b m * q ^ m) _ := ((hasSum_shift_pow 1 hev).add
        (hasSum_shift_pow 1 (hasSum_oddNoNonOverlinedOneCount (𝕜 := ℝ) hq))).congr_fun fun m ↦ by
          dsimp only [b]; ring
      have hrhs :
          q ^ 1 * (2 * (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) /
              TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) +
            q ^ 1 * (TauCeti.qPochhammerInf (-q) (q ^ 2) /
              TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) =
          2 * q * (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) /
              TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) +
            q * (TauCeti.qPochhammerInf (-q) (q ^ 2) /
              TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) := by ring
      rwa [hrhs] at hsum
    exact ⟨ha_has.summable, hb_has.summable, ha_has.tsum_eq.trans hb_has.tsum_eq.symm⟩
  have hn' := hcoeff n
  have h2le : 2 ≤ n := by omega
  have h1le : 1 ≤ n := by omega
  have hne1 : n ≠ 1 := by omega
  simp only [a, b, h2le, h1le, hne1, ↓reduceIte, add_zero] at hn'
  exact_mod_cast hn'

/-- Corollary 4.4 (`cor:corsptko'` of `paper.tex`, `arXiv:2601.15601v2`): for every `n > 2`,
`sptOddDiffCount 1 n + sptOddDiffCount 1 (n - 2)` equals `-\overline{p}_{ou}'(n - 1)`. -/
theorem corollary_4_4 {n : ℕ} (hn : 2 < n) :
    sptOddDiffCount 1 n + sptOddDiffCount 1 (n - 2) =
      -oddNoNonOverlinedOneDiffCount (n - 1) := by
  let a : ℕ → ℝ := fun m ↦
    (sptOddDiffCount 1 m : ℝ) +
      (if 2 ≤ m then (sptOddDiffCount 1 (m - 2) : ℝ) else 0)
  let b : ℕ → ℝ := fun m ↦
    (if m = 1 then 2 else 0) -
      (if 1 ≤ m then (oddNoNonOverlinedOneDiffCount (m - 1) : ℝ) else 0)
  have hcoeff : ∀ m, a m = b m := power_series_coeff_eq fun q hq ↦ by
    have h1 := hasSum_theorem_2_6 (𝕜 := ℝ) hq le_rfl
    have h0 : (sptOddDiffCount 1 0 : ℝ) = 0 := by simp
    have ha_has : HasSum (fun m ↦ a m * q ^ m)
        (2 * q - q * (TauCeti.qPochhammerInf q (q ^ 2) /
          TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2))) := by
      have hsum : HasSum (fun m ↦ a m * q ^ m) _ :=
        ((hasSum_succ_of_zero h1 h0).add (hasSum_spt_shift 2 h1 h0)).congr_fun
          fun m ↦ by dsimp only [a]; ring
      rwa [genfun_rearranged_k1_sptko' hq] at hsum
    have hlin : HasSum (fun m : ℕ ↦ (if m = 1 then (2 : ℝ) else 0) * q ^ m) (2 * q) := by
      simpa only [pow_one] using hasSum_single_pow 1 2 q
    have hb_has : HasSum (fun m ↦ b m * q ^ m)
        (2 * q - q * (TauCeti.qPochhammerInf q (q ^ 2) /
          TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2))) := by
      have hsum : HasSum (fun m ↦ b m * q ^ m) _ := (hlin.sub
        (hasSum_shift_pow 1 (hasSum_oddNoNonOverlinedOneDiffCount (𝕜 := ℝ) hq))).congr_fun
        fun m ↦ by dsimp only [b]; ring
      simpa only [pow_one] using hsum
    exact ⟨ha_has.summable, hb_has.summable, ha_has.tsum_eq.trans hb_has.tsum_eq.symm⟩
  have hn' := hcoeff n
  have h2le : 2 ≤ n := by omega
  have h1le : 1 ≤ n := by omega
  have hne1 : n ≠ 1 := by omega
  simp only [a, b, h2le, h1le, hne1, ↓reduceIte, zero_sub] at hn'
  exact_mod_cast hn'

/-! ### Part 3: Concrete Numerical Examples -/

private theorem overpartitionAPSigned_zero {a₀ b₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀)
    (hd : 1 ≤ d) {ε : ℤ} (hε : ‖(ε : ℝ)‖ ≤ 1) :
    overpartitionAPSigned a₀ b₀ d ε 0 = 1 := by
  have h := (hasSum_overpartitionAPSigned (𝕜 := ℝ) ha₀ hb₀ hd hε (q := 0) (by simp)).tsum_eq
  rw [tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, mul_zero])] at h
  simp only [pow_zero, mul_one, zero_pow (by omega : a₀ ≠ 0), zero_pow (by omega : b₀ ≠ 0),
    zero_pow (by omega : d ≠ 0), mul_zero, TauCeti.qPochhammerInf_zero_left, div_one] at h
  exact_mod_cast h

private theorem overpartitionAPSigned_eq_zero_of_lt {a₀ d r : ℕ} (ε : ℤ)
    (hr : 0 < r) (hlt : r < a₀) :
    overpartitionAPSigned a₀ a₀ d ε r = 0 := by
  rw [overpartitionAPSigned_def]
  have hempty : overpartitionAP a₀ a₀ d r = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    obtain ⟨hov, h1, h2⟩ := mem_overpartitionAP.mp hx
    have hsub : x.2.val ≤ x.1.parts := by
      rw [Multiset.le_iff_count]; intro a
      by_cases ha : a ∈ x.2
      · rw [Multiset.count_eq_one_of_mem x.2.nodup ha]
        exact Multiset.count_pos.mpr
          (Multiset.mem_toFinset.mp ((Nat.Partition.isOverpartition_iff.mp hov) ha))
      · rw [Multiset.count_eq_zero_of_notMem (show a ∉ x.2.val from ha)]; exact Nat.zero_le _
    have hne : x.1.parts ≠ 0 := fun h0 ↦ by
      have := x.1.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hparts : x.1.parts = x.2.val + nonOverlinedParts x := by
      rw [nonOverlinedParts_def, add_tsub_cancel_of_le hsub]
    have hge : a₀ ≤ a := by
      rw [hparts, Multiset.mem_add] at ha
      exact ha.elim (fun h ↦ (h1 a h).1) (fun h ↦ (h2 a h).1)
    have hle : a ≤ r := x.1.parts_sum ▸ Multiset.le_sum_of_mem ha
    omega
  rw [hempty, Finset.sum_empty]

private theorem overpartitionAPSigned_step {a₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hd : 1 ≤ d)
    {ε : ℤ} (hε : ‖(ε : ℝ)‖ ≤ 1) (n : ℕ) :
    overpartitionAPSigned a₀ a₀ d ε n -
        (if a₀ ≤ n then ε * overpartitionAPSigned a₀ a₀ d ε (n - a₀) else 0) =
      overpartitionAPSigned (a₀ + d) (a₀ + d) d ε n +
        (if a₀ ≤ n then ε * overpartitionAPSigned (a₀ + d) (a₀ + d) d ε (n - a₀) else 0) := by
  let f : ℕ → ℝ := fun m ↦ (overpartitionAPSigned a₀ a₀ d ε m : ℝ)
  let g : ℕ → ℝ := fun m ↦ (overpartitionAPSigned (a₀ + d) (a₀ + d) d ε m : ℝ)
  let lhs : ℕ → ℝ := fun m ↦ f m - if a₀ ≤ m then (ε : ℝ) * f (m - a₀) else 0
  let rhs : ℕ → ℝ := fun m ↦ g m + if a₀ ≤ m then (ε : ℝ) * g (m - a₀) else 0
  have hcoeff : ∀ m, lhs m = rhs m := power_series_coeff_eq fun q hq ↦ by
    have hf := hasSum_overpartitionAPSigned (𝕜 := ℝ) ha₀ ha₀ hd hε hq
    have hg := hasSum_overpartitionAPSigned (𝕜 := ℝ) (a₀ := a₀ + d) (b₀ := a₀ + d)
      (by omega) (by omega) hd hε hq
    have hqd : ‖q ^ d‖ < 1 := norm_pow_lt_one_of_pos hq hd
    have hqa : ‖(ε : ℝ) * q ^ a₀‖ < 1 := by
      rw [norm_mul]
      calc ‖(ε : ℝ)‖ * ‖q ^ a₀‖ ≤ 1 * ‖q ^ a₀‖ :=
              mul_le_mul_of_nonneg_right hε (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact norm_pow_lt_one_of_pos hq ha₀
    have hden_ne : 1 - (ε : ℝ) * q ^ a₀ ≠ 0 := by
      have h := one_add_ne_zero_of_norm_lt_one (z := -((ε : ℝ) * q ^ a₀)) (by simpa using hqa)
      simpa only [← sub_eq_add_neg] using h
    have hnum_sh :
        TauCeti.qPochhammerInf (-(ε : ℝ) * q ^ a₀) (q ^ d) =
          (1 + (ε : ℝ) * q ^ a₀) * TauCeti.qPochhammerInf (-(ε : ℝ) * q ^ (a₀ + d)) (q ^ d) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hqd (-(ε : ℝ) * q ^ a₀)
      have hp : -(ε : ℝ) * q ^ a₀ * q ^ d = -(ε : ℝ) * q ^ (a₀ + d) := by rw [pow_add]; ring
      rw [neg_mul, sub_neg_eq_add, ← neg_mul, hp] at h; exact h
    have hden_sh :
        TauCeti.qPochhammerInf ((ε : ℝ) * q ^ a₀) (q ^ d) =
          (1 - (ε : ℝ) * q ^ a₀) * TauCeti.qPochhammerInf ((ε : ℝ) * q ^ (a₀ + d)) (q ^ d) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hqd ((ε : ℝ) * q ^ a₀)
      have hp : (ε : ℝ) * q ^ a₀ * q ^ d = (ε : ℝ) * q ^ (a₀ + d) := by rw [pow_add]; ring
      rw [hp] at h; exact h
    have halg :
        (TauCeti.qPochhammerInf (-(ε : ℝ) * q ^ a₀) (q ^ d) /
            TauCeti.qPochhammerInf ((ε : ℝ) * q ^ a₀) (q ^ d)) -
          q ^ a₀ * ((ε : ℝ) * (TauCeti.qPochhammerInf (-(ε : ℝ) * q ^ a₀) (q ^ d) /
            TauCeti.qPochhammerInf ((ε : ℝ) * q ^ a₀) (q ^ d))) =
        (TauCeti.qPochhammerInf (-(ε : ℝ) * q ^ (a₀ + d)) (q ^ d) /
            TauCeti.qPochhammerInf ((ε : ℝ) * q ^ (a₀ + d)) (q ^ d)) +
          q ^ a₀ * ((ε : ℝ) * (TauCeti.qPochhammerInf (-(ε : ℝ) * q ^ (a₀ + d)) (q ^ d) /
            TauCeti.qPochhammerInf ((ε : ℝ) * q ^ (a₀ + d)) (q ^ d))) := by
      rw [hnum_sh, hden_sh]
      have hq_cancel :
          (1 + (ε : ℝ) * q ^ a₀) * TauCeti.qPochhammerInf (-(ε : ℝ) * q ^ (a₀ + d)) (q ^ d) /
              ((1 - (ε : ℝ) * q ^ a₀) * TauCeti.qPochhammerInf ((ε : ℝ) * q ^ (a₀ + d)) (q ^ d)) =
            (1 + (ε : ℝ) * q ^ a₀) / (1 - (ε : ℝ) * q ^ a₀) *
              (TauCeti.qPochhammerInf (-(ε : ℝ) * q ^ (a₀ + d)) (q ^ d) /
                TauCeti.qPochhammerInf ((ε : ℝ) * q ^ (a₀ + d)) (q ^ d)) := by
        rw [mul_div_mul_comm]
      rw [hq_cancel]
      field_simp [hden_ne]
    have hf_mul : HasSum (fun m ↦ ((ε : ℝ) * f m) * q ^ m) _ :=
      (hf.mul_left (ε : ℝ)).congr_fun fun m ↦ by dsimp only [f]; ring
    have hg_mul : HasSum (fun m ↦ ((ε : ℝ) * g m) * q ^ m) _ :=
      (hg.mul_left (ε : ℝ)).congr_fun fun m ↦ by dsimp only [g]; ring
    have hlhs : HasSum (fun m ↦ lhs m * q ^ m) _ :=
      (hf.sub (hasSum_shift_pow a₀ hf_mul)).congr_fun fun m ↦ by dsimp only [lhs, f]; ring
    have hrhs : HasSum (fun m ↦ rhs m * q ^ m) _ :=
      (hg.add (hasSum_shift_pow a₀ hg_mul)).congr_fun fun m ↦ by dsimp only [rhs, g]; ring
    exact ⟨hlhs.summable, hrhs.summable, hlhs.tsum_eq.trans (halg.trans hrhs.tsum_eq.symm)⟩
  have hn := hcoeff n
  dsimp only [lhs, rhs, f, g] at hn
  split_ifs at hn ⊢ <;> exact_mod_cast hn

private theorem overpartitionAPSigned_self {a₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hd : 1 ≤ d)
    {ε : ℤ} (hε : ‖(ε : ℝ)‖ ≤ 1) :
    overpartitionAPSigned a₀ a₀ d ε a₀ = 2 * ε := by
  have h := overpartitionAPSigned_step ha₀ hd hε a₀
  simp only [le_refl, ↓reduceIte, Nat.sub_self,
    overpartitionAPSigned_zero ha₀ ha₀ hd hε,
    overpartitionAPSigned_eq_zero_of_lt ε (by omega) (by omega : a₀ < a₀ + d)] at h
  rw [overpartitionAPSigned_zero (a₀ := a₀ + d) (b₀ := a₀ + d) (by omega) (by omega) hd hε] at h
  linarith

private theorem overpartitionAPSigned_221_three :
    overpartitionAPSigned 2 2 1 1 3 = 2 := by
  have h := overpartitionAPSigned_step (a₀ := 2) (d := 1) (by omega) (by omega) (ε := 1) (by simp) 3
  norm_num at h
  rw [overpartitionAPSigned_self (a₀ := 3) (d := 1) (by omega) (by omega) (by simp),
    overpartitionAPSigned_eq_zero_of_lt (a₀ := 2) (d := 1) (r := 1) 1 (by omega) (by omega),
    overpartitionAPSigned_eq_zero_of_lt (a₀ := 3) (d := 1) (r := 1) 1 (by omega) (by omega)] at h
  linarith

private theorem overpartitionAPSigned_331_four :
    overpartitionAPSigned 3 3 1 1 4 = 2 := by
  have h := overpartitionAPSigned_step (a₀ := 3) (d := 1) (by omega) (by omega) (ε := 1) (by simp) 4
  norm_num at h
  rw [overpartitionAPSigned_self (a₀ := 4) (d := 1) (by omega) (by omega) (by simp),
    overpartitionAPSigned_eq_zero_of_lt (a₀ := 3) (d := 1) (r := 1) 1 (by omega) (by omega),
    overpartitionAPSigned_eq_zero_of_lt (a₀ := 4) (d := 1) (r := 1) 1 (by omega) (by omega)] at h
  linarith

private theorem overpartitionAPSigned_222_four {ε : ℤ} (hε : ‖(ε : ℝ)‖ ≤ 1) :
    overpartitionAPSigned 2 2 2 ε 4 = 2 * ε + 2 * ε ^ 2 := by
  have h := overpartitionAPSigned_step (a₀ := 2) (d := 2) (by omega) (by omega) hε 4
  norm_num at h
  rw [overpartitionAPSigned_self (a₀ := 4) (d := 2) (by omega) (by omega) hε,
    overpartitionAPSigned_self (a₀ := 2) (d := 2) (by omega) (by omega) hε,
    overpartitionAPSigned_eq_zero_of_lt (a₀ := 4) (d := 2) (r := 2) ε (by omega) (by omega)] at h
  nlinarith

private theorem evenOverpartitionCount_eq_ap (n : ℕ) :
    (evenOverpartitionCount n : ℤ) = overpartitionAPSigned 2 2 2 1 n := by
  have h := power_series_coeff_eq (a := fun m ↦ (evenOverpartitionCount m : ℝ))
    (b := fun m ↦ (overpartitionAPSigned 2 2 2 1 m : ℝ)) fun q hq ↦ by
    have h1 := hasSum_evenOverpartitionCount (𝕜 := ℝ) hq
    have h2 := hasSum_overpartitionAPSigned (𝕜 := ℝ) (a₀ := 2) (b₀ := 2) (d := 2)
      (by omega) (by omega) (by omega) (ε := 1) (by simp) hq
    simp only [Int.cast_one, neg_mul, one_mul] at h2
    exact ⟨h1.summable, h2.summable, h1.tsum_eq.trans h2.tsum_eq.symm⟩
  exact_mod_cast h n

private theorem noNonOverlinedOneOverpartitionCount_eq_ap_add (n : ℕ) :
    (noNonOverlinedOneOverpartitionCount n : ℤ) =
      overpartitionAPSigned 2 2 1 1 n +
        (if 1 ≤ n then overpartitionAPSigned 2 2 1 1 (n - 1) else 0) := by
  let b : ℕ → ℝ := fun m ↦
    (overpartitionAPSigned 2 2 1 1 m : ℝ) +
      (if 1 ≤ m then (overpartitionAPSigned 2 2 1 1 (m - 1) : ℝ) else 0)
  have h := power_series_coeff_eq
    (a := fun m ↦ (noNonOverlinedOneOverpartitionCount m : ℝ)) (b := b) fun q hq ↦ by
    have h1 := hasSum_noNonOverlinedOneOverpartitionCount (𝕜 := ℝ) hq
    have h2 := hasSum_overpartitionAPSigned (𝕜 := ℝ) (a₀ := 2) (b₀ := 2) (d := 1)
      (by omega) (by omega) le_rfl (ε := 1) (by simp) hq
    simp only [Int.cast_one, neg_mul, one_mul, pow_one] at h2
    have hshift : TauCeti.qPochhammerInf (-q) q =
        (1 + q) * TauCeti.qPochhammerInf (-(q ^ 2)) q := by
      simpa only [sub_neg_eq_add, neg_mul, ← sq] using TauCeti.qPochhammerInf_eq_mul_shift hq (-q)
    have hb : HasSum (fun m ↦ b m * q ^ m)
        (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q) := by
      have hsum : HasSum (fun m ↦ b m * q ^ m) _ :=
        (h2.add (hasSum_shift_pow 1 h2)).congr_fun fun m ↦ by dsimp only [b]; ring
      have hrhs :
          TauCeti.qPochhammerInf (-(q ^ 2)) q / TauCeti.qPochhammerInf (q ^ 2) q +
            q ^ 1 * (TauCeti.qPochhammerInf (-(q ^ 2)) q / TauCeti.qPochhammerInf (q ^ 2) q) =
          TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q := by
        rw [hshift]; ring
      rwa [hrhs] at hsum
    exact ⟨h1.summable, hb.summable, h1.tsum_eq.trans hb.tsum_eq.symm⟩
  have hn := h n
  dsimp only [b] at hn
  split_ifs at hn ⊢ <;> exact_mod_cast hn

private theorem noNonOverlinedOneTwoOverpartitionCount_eq_ap_add (n : ℕ) :
    (noNonOverlinedOneTwoOverpartitionCount n : ℤ) =
      overpartitionAPSigned 3 3 1 1 n +
        (if 1 ≤ n then overpartitionAPSigned 3 3 1 1 (n - 1) else 0) +
        (if 2 ≤ n then overpartitionAPSigned 3 3 1 1 (n - 2) else 0) +
        (if 3 ≤ n then overpartitionAPSigned 3 3 1 1 (n - 3) else 0) := by
  let b : ℕ → ℝ := fun m ↦
    (overpartitionAPSigned 3 3 1 1 m : ℝ) +
      (if 1 ≤ m then (overpartitionAPSigned 3 3 1 1 (m - 1) : ℝ) else 0) +
      (if 2 ≤ m then (overpartitionAPSigned 3 3 1 1 (m - 2) : ℝ) else 0) +
      (if 3 ≤ m then (overpartitionAPSigned 3 3 1 1 (m - 3) : ℝ) else 0)
  have h := power_series_coeff_eq
    (a := fun m ↦ (noNonOverlinedOneTwoOverpartitionCount m : ℝ)) (b := b) fun q hq ↦ by
    have h1 := hasSum_noNonOverlinedOneTwoOverpartitionCount (𝕜 := ℝ) hq
    have h3 := hasSum_overpartitionAPSigned (𝕜 := ℝ) (a₀ := 3) (b₀ := 3) (d := 1)
      (by omega) (by omega) le_rfl (ε := 1) (by simp) hq
    simp only [Int.cast_one, neg_mul, one_mul, pow_one] at h3
    have hshift1 : TauCeti.qPochhammerInf (-q) q =
        (1 + q) * TauCeti.qPochhammerInf (-(q ^ 2)) q := by
      simpa only [sub_neg_eq_add, neg_mul, ← sq] using TauCeti.qPochhammerInf_eq_mul_shift hq (-q)
    have hshift2 : TauCeti.qPochhammerInf (-(q ^ 2)) q =
        (1 + q ^ 2) * TauCeti.qPochhammerInf (-(q ^ 3)) q := by
      have h' := TauCeti.qPochhammerInf_eq_mul_shift hq (-(q ^ 2))
      have hp : -(q ^ 2) * q = -(q ^ 3) := by ring
      rw [sub_neg_eq_add, hp] at h'; exact h'
    have hb : HasSum (fun m ↦ b m * q ^ m)
        (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 3) q) := by
      have hsum : HasSum (fun m ↦ b m * q ^ m) _ :=
        (((h3.add (hasSum_shift_pow 1 h3)).add (hasSum_shift_pow 2 h3)).add
          (hasSum_shift_pow 3 h3)).congr_fun fun m ↦ by dsimp only [b]; ring
      have hrhs :
          TauCeti.qPochhammerInf (-(q ^ 3)) q / TauCeti.qPochhammerInf (q ^ 3) q +
            q ^ 1 * (TauCeti.qPochhammerInf (-(q ^ 3)) q / TauCeti.qPochhammerInf (q ^ 3) q) +
            q ^ 2 * (TauCeti.qPochhammerInf (-(q ^ 3)) q / TauCeti.qPochhammerInf (q ^ 3) q) +
            q ^ 3 * (TauCeti.qPochhammerInf (-(q ^ 3)) q / TauCeti.qPochhammerInf (q ^ 3) q) =
          TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 3) q := by
        rw [hshift1, hshift2]; ring
      rwa [hrhs] at hsum
    exact ⟨h1.summable, hb.summable, h1.tsum_eq.trans hb.tsum_eq.symm⟩
  have hn := h n
  dsimp only [b] at hn
  split_ifs at hn ⊢ <;> exact_mod_cast hn

private theorem sptOddEvenCount_add_sptOddOddCount (k n : ℕ) :
    sptOddEvenCount k n + sptOddOddCount k n = sptOddOverpartitionCount k n := by
  rw [sptOddEvenCount_def, sptOddOddCount_def, sptOddOverpartitionCount_def,
    sptOddEvenSet_def, sptOddOddSet_def]
  have hcompl :
      (sptOddOverpartitions k n).filter HasOddGreaterParts =
        (sptOddOverpartitions k n).filter (fun x ↦ ¬ HasEvenGreaterParts x) := by
    ext x
    simp only [Finset.mem_filter, mem_sptOddOverpartitions]
    refine and_congr_right fun hx ↦ ?_
    obtain ⟨_, s, hs_mem, hs_min, _, _, _⟩ := (isSptOddOverpartition_def k x).mp hx
    have huniq : ∀ s', s' ∈ nonOverlinedParts x → (∀ a ∈ nonOverlinedParts x, s' ≤ a) →
        s' = s := fun s' hs' hmin' ↦ le_antisymm (hmin' s hs_mem) (hs_min s' hs')
    rw [hasOddGreaterParts_def, hasEvenGreaterParts_def]
    exact ⟨fun ⟨s', hs', hm', hodd⟩ ⟨s'', hs'', hm'', heven⟩ ↦
        Nat.not_even_iff_odd.mpr (huniq s' hs' hm' ▸ hodd) (huniq s'' hs'' hm'' ▸ heven),
      fun hne ↦ ⟨s, hs_mem, hs_min, Nat.not_even_iff_odd.mp fun hev ↦ hne ⟨s, hs_mem, hs_min, hev⟩⟩⟩
  have h := Finset.sum_filter_add_sum_filter_not (sptOddOverpartitions k n) HasEvenGreaterParts
    (fun _ ↦ (1 : ℕ))
  simpa only [← hcompl, Finset.sum_const, smul_eq_mul, mul_one] using h

/-- Concrete numerical verification of the first illustrative example (`n = 4`, `k = 1`, Table 1,
Corollary 4.1): `sptOverpartitionCount 1 4 = 3`, `sptOverpartitionCount 1 3 = 3`, and
`noNonOverlinedOneOverpartitionCount 4 = 6`. -/
theorem example_table_1 :
    sptOverpartitionCount 1 4 = 3 ∧
      sptOverpartitionCount 1 3 = 3 ∧
      noNonOverlinedOneOverpartitionCount 4 = 6 ∧
      sptOverpartitionCount 1 4 + sptOverpartitionCount 1 3 =
        noNonOverlinedOneOverpartitionCount 4 := by
  have h4 : sptOverpartitionCount 1 4 = 3 := by
    have hsum := sptOverpartitionCount_eq_sum 1 le_rfl 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_mul] at hsum
    norm_num at hsum
    rw [overpartitionAPSigned_221_three,
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 3) (d := 1) (r := 2) 1 (by omega) (by omega),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 4) (d := 1) (r := 1) 1 (by omega) (by omega),
      overpartitionAPSigned_zero (by omega) (by omega) (by omega) (by simp)] at hsum
    omega
  have h3 : sptOverpartitionCount 1 3 = 3 := by
    have hsum := sptOverpartitionCount_eq_sum 1 le_rfl 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_mul] at hsum
    norm_num at hsum
    rw [overpartitionAPSigned_self (a₀ := 2) (d := 1) (by omega) (by omega) (by simp),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 3) (d := 1) (r := 1) 1 (by omega) (by omega),
      overpartitionAPSigned_zero (by omega) (by omega) (by omega) (by simp)] at hsum
    omega
  have hno1 : noNonOverlinedOneOverpartitionCount 4 = 6 := by
    have hcor := corollary_4_1 (n := 4) (by omega)
    norm_num at hcor; omega
  exact ⟨h4, h3, hno1, by omega⟩

/-- Concrete numerical verification of Corollary 4.2 (`cor:corsptk2`, `arXiv:2601.15601v2`) at
`n = 4`: `sptOverpartitionCount 2 4 = 3`, `sptOverpartitionCount 2 3 = 0`,
`sptOverpartitionCount 2 2 = 1`, `sptOverpartitionCount 2 1 = 0`, `\overline{p}_{uu}(4) = 4`, and
`\overline{p}_u(3) = 4`. -/
theorem example_cor_4_2_n4 :
    sptOverpartitionCount 2 4 = 3 ∧
      sptOverpartitionCount 2 3 = 0 ∧
      sptOverpartitionCount 2 2 = 1 ∧
      sptOverpartitionCount 2 1 = 0 ∧
      noNonOverlinedOneTwoOverpartitionCount 4 = 4 ∧
      noNonOverlinedOneOverpartitionCount 3 = 4 ∧
      sptOverpartitionCount 2 4 + sptOverpartitionCount 2 3 +
          sptOverpartitionCount 2 2 + sptOverpartitionCount 2 1 +
          noNonOverlinedOneTwoOverpartitionCount 4 =
        2 * noNonOverlinedOneOverpartitionCount 3 := by
  have h4 : sptOverpartitionCount 2 4 = 3 := by
    have hsum := sptOverpartitionCount_eq_sum 2 (by omega) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num at hsum
    rw [overpartitionAPSigned_self (a₀ := 2) (d := 1) (by omega) (by omega) (by simp),
      overpartitionAPSigned_zero (by omega) (by omega) (by omega) (by simp)] at hsum
    omega
  have h3 : sptOverpartitionCount 2 3 = 0 := by
    have hsum := sptOverpartitionCount_eq_sum 2 (by omega) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num at hsum
    rw [overpartitionAPSigned_eq_zero_of_lt (a₀ := 2) (d := 1) (r := 1) 1 (by omega) (by omega)]
      at hsum
    omega
  have h2 : sptOverpartitionCount 2 2 = 1 := by
    have hsum := sptOverpartitionCount_eq_sum 2 (by omega) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num at hsum
    rw [overpartitionAPSigned_zero (by omega) (by omega) (by omega) (by simp)] at hsum
    omega
  have h1 : sptOverpartitionCount 2 1 = 0 := by
    have hsum := sptOverpartitionCount_eq_sum 2 (by omega) 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num at hsum
    omega
  have huu4 : noNonOverlinedOneTwoOverpartitionCount 4 = 4 := by
    have h := noNonOverlinedOneTwoOverpartitionCount_eq_ap_add 4
    norm_num at h
    rw [overpartitionAPSigned_331_four,
      overpartitionAPSigned_self (a₀ := 3) (d := 1) (by omega) (by omega) (by simp),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 3) (d := 1) (r := 2) 1 (by omega) (by omega),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 3) (d := 1) (r := 1) 1 (by omega) (by omega)] at h
    omega
  have hu3 : noNonOverlinedOneOverpartitionCount 3 = 4 := by
    have h := noNonOverlinedOneOverpartitionCount_eq_ap_add 3
    norm_num at h
    rw [overpartitionAPSigned_221_three,
      overpartitionAPSigned_self (a₀ := 2) (d := 1) (by omega) (by omega) (by simp)] at h
    omega
  exact ⟨h4, h3, h2, h1, huu4, hu3, by omega⟩

/-- Concrete numerical verification of the second illustrative example (`n = 5`, `k = 1`, Table 2,
Corollary 4.3): `sptOddOverpartitionCount 1 5 = 7`, `sptOddOverpartitionCount 1 3 = 3`,
`evenOverpartitionCount 4 = 4`, and `\overline{p}_{ou}(4) = 2`. -/
theorem example_table_2 :
    sptOddOverpartitionCount 1 5 = 7 ∧
      sptOddOverpartitionCount 1 3 = 3 ∧
      evenOverpartitionCount 4 = 4 ∧
      oddNoNonOverlinedOneCount 4 = 2 ∧
      sptOddOverpartitionCount 1 5 + sptOddOverpartitionCount 1 3 =
        2 * evenOverpartitionCount 4 + oddNoNonOverlinedOneCount 4 := by
  have h5 : sptOddOverpartitionCount 1 5 = 7 := by
    have hsum := sptOddOverpartitionCount_eq_sum 1 le_rfl 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_mul] at hsum
    norm_num at hsum
    rw [overpartitionAPSigned_222_four (by simp),
      overpartitionAPSigned_self (a₀ := 3) (d := 2) (by omega) (by omega) (by simp),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 4) (d := 2) (r := 2) 1 (by omega) (by omega),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 5) (d := 2) (r := 1) 1 (by omega) (by omega),
      overpartitionAPSigned_zero (by omega) (by omega) (by omega) (by simp)] at hsum
    omega
  have h3 : sptOddOverpartitionCount 1 3 = 3 := by
    have hsum := sptOddOverpartitionCount_eq_sum 1 le_rfl 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_mul] at hsum
    norm_num at hsum
    rw [overpartitionAPSigned_self (a₀ := 2) (d := 2) (by omega) (by omega) (by simp),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 3) (d := 2) (r := 1) 1 (by omega) (by omega),
      overpartitionAPSigned_zero (by omega) (by omega) (by omega) (by simp)] at hsum
    omega
  have hev4 : evenOverpartitionCount 4 = 4 := by
    have h := evenOverpartitionCount_eq_ap 4
    rw [overpartitionAPSigned_222_four (by simp)] at h; omega
  have hodd4 : oddNoNonOverlinedOneCount 4 = 2 := by
    have hcor := corollary_4_3 (n := 5) (by omega)
    norm_num at hcor; omega
  exact ⟨h5, h3, hev4, hodd4, by omega⟩

/-- Concrete numerical verification of the signed parity-incongruent difference example (`n = 5`,
`k = 1`, Corollary 4.4): `sptOddDiffCount 1 5 = -1`, `sptOddDiffCount 1 3 = -1`, and
`\overline{p}_{ou}'(4) = 2`. -/
theorem example_cor_4_4_n5 :
    sptOddDiffCount 1 5 = -1 ∧
      sptOddDiffCount 1 3 = -1 ∧
      oddNoNonOverlinedOneDiffCount 4 = 2 ∧
      sptOddDiffCount 1 5 + sptOddDiffCount 1 3 = -oddNoNonOverlinedOneDiffCount 4 := by
  have h5 : sptOddDiffCount 1 5 = -1 := by
    have hsum := sptOddDiffCount_eq_sum 1 le_rfl 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_mul] at hsum
    norm_num at hsum
    rw [overpartitionAPSigned_222_four (by simp),
      overpartitionAPSigned_self (a₀ := 3) (d := 2) (by omega) (by omega) (by simp),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 4) (d := 2) (r := 2) (-1) (by omega) (by omega),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 5) (d := 2) (r := 1) (-1) (by omega) (by omega),
      overpartitionAPSigned_zero (by omega) (by omega) (by omega) (by simp)] at hsum
    omega
  have h3 : sptOddDiffCount 1 3 = -1 := by
    have hsum := sptOddDiffCount_eq_sum 1 le_rfl 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_mul] at hsum
    norm_num at hsum
    rw [overpartitionAPSigned_self (a₀ := 2) (d := 2) (by omega) (by omega) (by simp),
      overpartitionAPSigned_eq_zero_of_lt (a₀ := 3) (d := 2) (r := 1) (-1) (by omega) (by omega),
      overpartitionAPSigned_zero (by omega) (by omega) (by omega) (by simp)] at hsum
    omega
  have hdiff4 : oddNoNonOverlinedOneDiffCount 4 = 2 := by
    have hcor := corollary_4_4 (n := 5) (by omega)
    norm_num at hcor; omega
  exact ⟨h5, h3, hdiff4, by omega⟩

/-- Exact even- and odd-greater-part cardinalities for `k = 1` at `n = 5` and `n = 3` (Corollary
4.4 prose, `paper.tex` line 668, where `B_e(1, 3)` is a misprint for `B_o(1, 3)`):
`b_e(1, 5) = 3`, `b_o(1, 5) = 4`, `b_e(1, 3) = 1`, and `b_o(1, 3) = 2`. -/
theorem example_cor_4_4_B_counts :
    sptOddEvenCount 1 5 = 3 ∧
      sptOddOddCount 1 5 = 4 ∧
      sptOddEvenCount 1 3 = 1 ∧
      sptOddOddCount 1 3 = 2 := by
  have hsum5 := sptOddEvenCount_add_sptOddOddCount 1 5
  have hsum3 := sptOddEvenCount_add_sptOddOddCount 1 3
  have htot5 := example_table_2.1
  have htot3 := example_table_2.2.1
  have hdiff5 := example_cor_4_4_n5.1
  have hdiff3 := example_cor_4_4_n5.2.1
  rw [sptOddDiffCount_def] at hdiff5 hdiff3
  omega

/-! ### Part 4: Lower-Index Counterexamples for Section 4 Displays -/

section LowerIndexCounterexamples

private theorem tsum_succ_ne_of_hasSum_zero_eq_one {𝕜 : Type*} [NormedField 𝕜]
    {f : ℕ → 𝕜} {L : 𝕜} (hf : HasSum f L) (h0 : f 0 = 1) :
    (∑' n : ℕ, f (n + 1)) ≠ L := by
  intro heq
  have hsplit := hf.summable.tsum_eq_zero_add
  rw [hf.tsum_eq, h0, heq] at hsplit
  have h1 : (1 : 𝕜) = 0 := by linear_combination -hsplit
  exact one_ne_zero h1

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Counterexample showing that starting the `\overline{p}(n)` generating function at `n = 1`
(`paper.tex` line 528) omits the constant term `1` and hence never equals
`(-q; q)_∞ / (q; q)_∞` on `‖q‖ < 1`. -/
theorem counterexample_sec4_overpartition_lower_index {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.overpartitionCount (n + 1) : 𝕜) * q ^ (n + 1)) ≠
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q :=
  tsum_succ_ne_of_hasSum_zero_eq_one (hasSum_overpartitionCount hq) (by
    simp [Nat.Partition.overpartitionCount_zero])

/-- Counterexample showing that starting the `\overline{p}_e(n)` generating function at `n = 1`
(`paper.tex` line 531) omits the constant term `1` and hence never equals
`(-q^2; q^2)_∞ / (q^2; q^2)_∞` on `‖q‖ < 1`. -/
theorem counterexample_sec4_evenOverpartition_lower_index {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenOverpartitionCount (n + 1) : 𝕜) * q ^ (n + 1)) ≠
      TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  tsum_succ_ne_of_hasSum_zero_eq_one (hasSum_evenOverpartitionCount hq) (by
    simp [evenOverpartitionCount_zero])

/-- Counterexample showing that starting the `\overline{p}_o(n)` generating function at `n = 1`
(`paper.tex` line 533) omits the constant term `1` and hence never equals
`(-q; q^2)_∞ / (q; q^2)_∞` on `‖q‖ < 1`. -/
theorem counterexample_sec4_oddOverpartition_lower_index {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.oddOverpartitionCount (n + 1) : 𝕜) * q ^ (n + 1)) ≠
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) :=
  tsum_succ_ne_of_hasSum_zero_eq_one (hasSum_oddOverpartitionCount hq) (by
    simp [Nat.Partition.oddOverpartitionCount_zero])

/-- Counterexample showing that starting the `\overline{p}_{ou}'(n)` signed generating function at
`n = 1` (`paper.tex` line 569) omits the constant term `1` and hence never equals
`(q; q^2)_∞ / (-q^3; q^2)_∞` on `‖q‖ < 1`. -/
theorem counterexample_sec4_oddNoNonOverlinedOneDiff_lower_index {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddNoNonOverlinedOneDiffCount (n + 1) : 𝕜) * q ^ (n + 1)) ≠
      TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2) :=
  tsum_succ_ne_of_hasSum_zero_eq_one (hasSum_oddNoNonOverlinedOneDiffCount hq) (by
    simp [oddNoNonOverlinedOneDiffCount_zero])

end LowerIndexCounterexamples

end Papers.arxiv_2601_15601
