module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Sóstai, "A Linear-Size
   Block-Partition Fibonacci Encoding for Gödel Numbering", arXiv:2603.25307 (v1),
   https://arxiv.org/abs/2603.25307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2603_25307.CarrylessPairing
public import Papers.arxiv_2603_25307.Complexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparisons of Encodings and Section 5.3 Indexing Check

Formalization of Section 5.4 (`tab:comparison`), Section 1 and Example 3.4 prime-power Gödel
encoding comparisons, and the Section 5.3 indexing discrepancy witness from `arXiv:2603.25307v1`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_25307.baseKEncode`, `Papers.arxiv_2603_25307.baseKEncode_injOn`,
  `Papers.arxiv_2603_25307.baseKEncode_worstCaseDigits_bounds`: base-`k` positional encoding
  with optimal linear constant `m * log₁₀ k`.
- `Papers.arxiv_2603_25307.worstCaseDigits_div_rightNest_tendsto_zero`,
  `Papers.arxiv_2603_25307.worstCaseDigits_lt_rightNestWorstCaseDigits_eventually`:
  exponential `Θ(m)` vs `Θ(2^m)` separation against right-nested carryless pairing.
- `Papers.arxiv_2603_25307.primePowerEncode`,
  `Papers.arxiv_2603_25307.primePowerEncode_injective`,
  `Papers.arxiv_2603_25307.primePowerEncode_superlinear_digits`,
  `Papers.arxiv_2603_25307.primePowerEncode_s0eqs0_digits`: Gödel's 1931 prime-power encoding,
  its injectivity, super-linear digit growth, and 48-digit value on `S(0)=S(0)`.
- `Papers.arxiv_2603_25307.oneIndexedRightNest`,
  `Papers.arxiv_2603_25307.oneIndexedRightNest_not_injective_two`: counterexample verifying the
  `t_1 = a_m` / `t_{m-1}` indexing discrepancy in Section 5.3.

## Source correspondence

- `main.tex` (`arXiv:2603.25307v1`):
  - Section 1 (`primePowerEncode`, `primePowerEncode_injective`)
  - Section 3.3, Example 3.4 / `ex:s0eqs0` (`primePowerEncode_s0eqs0_digits`)
  - Section 5.4, `tab:comparison` (`baseKEncode`, `baseKEncode_worstCaseDigits_bounds`,
    `worstCaseDigits_div_rightNest_tendsto_zero`,
    `worstCaseDigits_lt_rightNestWorstCaseDigits_eventually`,
    `primePowerEncode_superlinear_digits`)

## Formalization Notes

- Section 5.3 (`main.tex:321`) defines `t_1 = a_m` and `t_{j+1} = π(a_{m-j}, t_j)` for
  `j = 1, ..., m - 1`, then states that the final code is `t_{m-1}` and `M_j = max Z(t_j)` after
  `j` pairings. Literally taking `t_{m-1}` yields `m - 2` pairings and drops `a_1` (failing
  injectivity at `m = 2`), and gives `M_1 = 5 ≠ 21`. Using 0-based `t_0 = a_m` (`rightNest`)
  performs `m - 1` pairings and gives `M_1 = 21, ..., M_4 = 245`
  (`oneIndexedRightNest_not_injective_two`).
-/

public section

namespace Papers.arxiv_2603_25307

/-! ### Base-k Positional Encoding (`tab:comparison`) -/

/-- Base-`k` positional encoding of a finite string over `Fin k` (in little-endian digit
order). -/
def baseKEncode {k : ℕ} (s : List (Fin k)) : ℕ :=
  Nat.ofDigits k (s.map Fin.val)

/-- Definitional equation for `baseKEncode`. -/
theorem baseKEncode_def {k : ℕ} (s : List (Fin k)) :
    baseKEncode s = Nat.ofDigits k (s.map Fin.val) := by
  rfl

/-- `baseKEncode` is injective on fixed-length strings `stringsOfLength k m`
(`tab:comparison`). -/
theorem baseKEncode_injOn (k m : ℕ) :
    Set.InjOn (@baseKEncode k) (stringsOfLength k m) := by
  intro s hs t ht hst
  have hslen : s.length = m := mem_stringsOfLength_iff.mp hs
  have htlen : t.length = m := mem_stringsOfLength_iff.mp ht
  by_cases hk : 1 < k
  · have hmaps : s.map Fin.val = t.map Fin.val := by
      apply Nat.ofDigits_inj_of_len_eq (b := k) hk
      · simp [hslen, htlen]
      · intro d hd
        simp only [List.mem_map] at hd
        rcases hd with ⟨c, _, rfl⟩
        exact c.isLt
      · intro d hd
        simp only [List.mem_map] at hd
        rcases hd with ⟨c, _, rfl⟩
        exact c.isLt
      · exact hst
    exact List.map_injective_iff.mpr Fin.val_injective hmaps
  · apply List.ext_getElem (hslen.trans htlen.symm)
    intro i hi _
    exact Fin.ext (by omega)

/-- Every length-`m` string has `baseKEncode s < k ^ m`, giving optimal constant `m * log₁₀ k`
(`tab:comparison`: "Linear (optimal constant)"). -/
theorem baseKEncode_worstCaseDigits_bounds {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (m : ℝ) * Real.logb 10 (k : ℝ) ≤
        (↑((stringsOfLength k m).sup (fun s ↦ decimalDigits (baseKEncode s))) : ℝ) ∧
      (↑((stringsOfLength k m).sup (fun s ↦ decimalDigits (baseKEncode s))) : ℝ) ≤
        (m : ℝ) * Real.logb 10 (k : ℝ) + 1 := by
  constructor
  · exact info_theoretic_worstCase_lower_bound hk (baseKEncode_injOn k m)
  · have hsup_le :
        (stringsOfLength k m).sup (fun s ↦ decimalDigits (baseKEncode s)) ≤
          decimalDigits (k ^ m - 1) := by
      apply Finset.sup_le
      intro s hs
      apply decimalDigits_mono
      have hlt : baseKEncode s < k ^ (s.map Fin.val).length := by
        rw [baseKEncode_def]
        exact Nat.ofDigits_lt_base_pow_length (by omega) (fun d hd ↦ by
          simp only [List.mem_map] at hd
          rcases hd with ⟨c, _, rfl⟩
          exact c.isLt)
      have hlen : (s.map Fin.val).length = m := by
        simp [mem_stringsOfLength_iff.mp hs]
      rw [hlen] at hlt
      omega
    have hpow_pos : 0 < k ^ m - 1 := by
      have : 2 ≤ k ^ m := by
        calc
          2 ≤ k := hk
          _ = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have hcast :
        (↑((stringsOfLength k m).sup (fun s ↦ decimalDigits (baseKEncode s))) : ℝ) ≤
          (decimalDigits (k ^ m - 1) : ℝ) := by
      exact_mod_cast hsup_le
    have hlog := decimalDigits_le_logb_add_one hpow_pos
    have h10 : (1 : ℝ) < 10 := by norm_num
    have hsub : ((k ^ m - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ m := by
      exact_mod_cast Nat.sub_le (k ^ m) 1
    have hlog_le : Real.logb 10 ((k ^ m - 1 : ℕ) : ℝ) ≤ (m : ℝ) * Real.logb 10 (k : ℝ) := by
      calc
        Real.logb 10 ((k ^ m - 1 : ℕ) : ℝ) ≤ Real.logb 10 ((k : ℝ) ^ m) :=
          Real.logb_le_logb_of_le h10 (by exact_mod_cast hpow_pos) hsub
        _ = (m : ℝ) * Real.logb 10 (k : ℝ) := by rw [Real.logb_pow]
    linarith

/-! ### Exponential Separation Against Right-Nested Carryless Pairing (`tab:comparison`) -/

private theorem logb_ten_goldenRatio_pos : 0 < Real.logb 10 Real.goldenRatio :=
  Real.logb_pos (by norm_num) Real.one_lt_goldenRatio

/-- Exponential separation (`tab:comparison`): for every `k ≥ 2`, the block-partition worst-case
digit count is eventually strictly smaller than right-nested carryless pairing's `Θ(2^m)` worst
case, and their ratio tends to `0`. -/
theorem worstCaseDigits_div_rightNest_tendsto_zero {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun m : ℕ ↦ (worstCaseDigits k m : ℝ) / (rightNestWorstCaseDigits k m : ℝ))
      Filter.atTop (nhds 0) := by
  have hk1 : 1 ≤ k := by omega
  have hlogφ : 0 < Real.logb 10 Real.goldenRatio := logb_ten_goldenRatio_pos
  have hC_pos : 0 < 3 / 2 * Real.logb 10 Real.goldenRatio := by positivity
  have htop :
      Filter.Tendsto
        (fun m : ℕ ↦
          ((m : ℝ) * (blockSize k : ℝ) * Real.logb 10 Real.goldenRatio + 1) /
            ((3 / 2 * Real.logb 10 Real.goldenRatio) * (2 : ℝ) ^ m))
        Filter.atTop (nhds 0) := by
    have h1 :
        Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
      have hlittle : (fun m : ℕ ↦ (m : ℝ)) =o[Filter.atTop] (fun m : ℕ ↦ (2 : ℝ) ^ m) :=
        (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (by norm_num)).congr_left
          (fun m ↦ by simp)
      exact hlittle.tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hlim :
        Filter.Tendsto
          (fun m : ℕ ↦
            ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio /
                (3 / 2 * Real.logb 10 Real.goldenRatio)) *
              ((m : ℝ) / (2 : ℝ) ^ m) +
            (1 / (3 / 2 * Real.logb 10 Real.goldenRatio)) * ((1 : ℝ) / (2 : ℝ) ^ m))
          Filter.atTop (nhds 0) := by
      have ha :
          Filter.Tendsto
            (fun m : ℕ ↦
              ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio /
                  (3 / 2 * Real.logb 10 Real.goldenRatio)) *
                ((m : ℝ) / (2 : ℝ) ^ m))
            Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul h1
      have hb :
          Filter.Tendsto
            (fun m : ℕ ↦
              (1 / (3 / 2 * Real.logb 10 Real.goldenRatio)) * ((1 : ℝ) / (2 : ℝ) ^ m))
            Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul h2
      simpa using ha.add hb
    refine hlim.congr (fun m ↦ ?_)
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · exact Filter.Eventually.of_forall (fun m ↦ by positivity)
  · refine Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hup := (worstCaseDigits_bounds hk1 hm1).2
    obtain ⟨s, hs, hsup⟩ :=
      Finset.exists_mem_eq_sup (shiftedStrings k m) (shiftedStrings_nonempty hk1)
        (fun t ↦ decimalDigits (rightNest t))
    have hlo_rn := (decimalDigits_rightNest_bounds hm hs).1
    have h2pow : 2 ≤ 2 ^ (m - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hnat : 3 * 2 ^ (m - 1) ≤ 7 * 2 ^ (m - 1) - 7 := by omega
    have hcast : (3 : ℝ) * (2 : ℝ) ^ (m - 1) ≤ ((7 * 2 ^ (m - 1) - 7 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hpow_eq : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
      have hsub : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ]
    have hden_lo :
        (3 / 2 * Real.logb 10 Real.goldenRatio) * (2 : ℝ) ^ m <
          (rightNestWorstCaseDigits k m : ℝ) := by
      rw [rightNestWorstCaseDigits_def, hsup]
      have hmul :
          (3 : ℝ) * (2 : ℝ) ^ (m - 1) * Real.logb 10 Real.goldenRatio ≤
            ((7 * 2 ^ (m - 1) - 7 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio :=
        mul_le_mul_of_nonneg_right hcast (le_of_lt hlogφ)
      have hrew :
          (3 / 2 * Real.logb 10 Real.goldenRatio) * (2 : ℝ) ^ m =
            (3 : ℝ) * (2 : ℝ) ^ (m - 1) * Real.logb 10 Real.goldenRatio := by
        rw [← hpow_eq]
        ring
      linarith
    have hden_pos : 0 < (3 / 2 * Real.logb 10 Real.goldenRatio) * (2 : ℝ) ^ m := by positivity
    calc
      (worstCaseDigits k m : ℝ) / (rightNestWorstCaseDigits k m : ℝ)
          ≤ ((m : ℝ) * (blockSize k : ℝ) * Real.logb 10 Real.goldenRatio + 1) /
              (rightNestWorstCaseDigits k m : ℝ) :=
        div_le_div_of_nonneg_right hup (Nat.cast_nonneg _)
      _ ≤ ((m : ℝ) * (blockSize k : ℝ) * Real.logb 10 Real.goldenRatio + 1) /
              ((3 / 2 * Real.logb 10 Real.goldenRatio) * (2 : ℝ) ^ m) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (le_of_lt hden_lo)

/-- Eventually `worstCaseDigits k m < rightNestWorstCaseDigits k m` for all `k ≥ 2`
(`tab:comparison`). -/
theorem worstCaseDigits_lt_rightNestWorstCaseDigits_eventually {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ m in Filter.atTop, worstCaseDigits k m < rightNestWorstCaseDigits k m := by
  have hk1 : 1 ≤ k := by omega
  have hratio := worstCaseDigits_div_rightNest_tendsto_zero hk
  have hlt1 := hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hlt1, Filter.eventually_ge_atTop 2] with m hm hm2
  obtain ⟨s, hs, hsup⟩ :=
    Finset.exists_mem_eq_sup (shiftedStrings k m) (shiftedStrings_nonempty hk1)
      (fun t ↦ decimalDigits (rightNest t))
  have hlogφ : 0 < Real.logb 10 Real.goldenRatio := logb_ten_goldenRatio_pos
  have hlo := (decimalDigits_rightNest_bounds hm2 hs).1
  have hpos_rn : 0 < rightNestWorstCaseDigits k m := by
    rw [rightNestWorstCaseDigits_def, hsup]
    have : (0 : ℝ) < (decimalDigits (rightNest s) : ℝ) := by
      have : 0 ≤ ((7 * 2 ^ (m - 1) - 7 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio := by positivity
      linarith
    exact_mod_cast this
  have hposR : (0 : ℝ) < (rightNestWorstCaseDigits k m : ℝ) := by exact_mod_cast hpos_rn
  have hltR : (worstCaseDigits k m : ℝ) < (rightNestWorstCaseDigits k m : ℝ) :=
    (div_lt_one hposR).mp hm
  exact_mod_cast hltR

/-! ### Gödel's Prime-Power Encoding (`sec:intro`, `ex:s0eqs0`, `tab:comparison`) -/

/-- Gödel's 1931 prime-power encoding `∏_{i=0}^{m-1} p_i^{a_{i+1} + 1}` (`sec:intro`,
`tab:comparison`). -/
noncomputable def primePowerEncode (s : List ℕ) : ℕ :=
  ∏ i : Fin s.length, (Nat.nth Nat.Prime i.val) ^ (s.get i + 1)

/-- Definitional equation for `primePowerEncode`. -/
theorem primePowerEncode_def (s : List ℕ) :
    primePowerEncode s = ∏ i : Fin s.length, (Nat.nth Nat.Prime i.val) ^ (s.get i + 1) := by
  rfl

/-- `primePowerEncode` is positive for every sequence `s`. -/
theorem primePowerEncode_pos (s : List ℕ) : 0 < primePowerEncode s := by
  rw [primePowerEncode_def]
  exact Finset.prod_pos
    (fun i _ ↦ pow_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val).pos _)

private theorem nth_prime_padic_factorization (s : List ℕ) (j : ℕ) :
    (primePowerEncode s).factorization (Nat.nth Nat.Prime j) =
      if hj : j < s.length then s[j] + 1 else 0 := by
  rw [primePowerEncode_def]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin s.length)),
      (Nat.nth Nat.Prime i.val) ^ (s.get i + 1) ≠ 0 :=
    fun i _ ↦ pow_ne_zero _
      (Nat.Prime.ne_zero (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val))
  rw [Nat.factorization_prod_apply hne]
  have hprime : ∀ i : Fin s.length, (Nat.nth Nat.Prime i.val).Prime := fun i ↦
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val
  have hfac : ∀ i : Fin s.length,
      ((Nat.nth Nat.Prime i.val) ^ (s.get i + 1)).factorization (Nat.nth Nat.Prime j) =
        if i.val = j then s.get i + 1 else 0 := by
    intro i
    rw [Nat.factorization_pow]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, (hprime i).factorization,
      Finsupp.single_apply]
    have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
    split_ifs with heq1 heq2 heq2
    · exact mul_one _
    · exact absurd (hinj heq1) heq2
    · exact absurd (congrArg (Nat.nth Nat.Prime) heq2) heq1
    · exact mul_zero _
  simp_rw [hfac]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hine
      have hne_val : i.val ≠ j := fun h ↦ hine (Fin.ext h)
      simp [hne_val]
    · intro hnot
      exact absurd (Finset.mem_univ (⟨j, hj⟩ : Fin s.length)) hnot
  · refine Finset.sum_eq_zero (fun i _ ↦ ?_)
    have hne_val : i.val ≠ j := fun h ↦ hj (h ▸ i.isLt)
    simp [hne_val]

/-- Gödel's prime-power encoding is injective on all finite sequences of natural numbers. -/
theorem primePowerEncode_injective : Function.Injective primePowerEncode := by
  intro s t hst
  have hfac : ∀ j, (primePowerEncode s).factorization (Nat.nth Nat.Prime j) =
      (primePowerEncode t).factorization (Nat.nth Nat.Prime j) :=
    fun j ↦ congrArg (fun n ↦ n.factorization (Nat.nth Nat.Prime j)) hst
  have hlen : s.length = t.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := hfac s.length
      rw [nth_prime_padic_factorization, nth_prime_padic_factorization] at h
      simp [hlt] at h
    · have h := hfac t.length
      rw [nth_prime_padic_factorization, nth_prime_padic_factorization] at h
      simp [hlt] at h
  apply List.ext_getElem hlen
  intro j hs ht
  have h := hfac j
  rw [nth_prime_padic_factorization, nth_prime_padic_factorization] at h
  simp only [hs, ht, ↓reduceDIte] at h
  omega

private theorem nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem two_add_le_nth_prime (n : ℕ) : n + 2 ≤ Nat.nth Nat.Prime n := by
  induction n with
  | zero =>
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
  | succ n ih =>
    have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
      nth_prime_strictMono (Nat.lt_succ_self n)
    omega

/-- Super-linear growth (`tab:comparison`): the prime-power digit count divided by `m` tends to
`+∞` as `m → ∞` (already on the constant-`0` sequence `List.replicate m 0`). -/
theorem primePowerEncode_superlinear_digits :
    Filter.Tendsto
      (fun m : ℕ ↦ (decimalDigits (primePowerEncode (List.replicate m 0)) : ℝ) / (m : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * B)
  let N : ℕ := 10 ^ (K + 1)
  refine Filter.eventually_atTop.mpr ⟨2 * N + 2, fun m hm ↦ ?_⟩
  let s : List ℕ := List.replicate m 0
  have hprod_ge : (10 ^ (K + 1)) ^ (m - N) ≤ primePowerEncode s := by
    rw [primePowerEncode_def]
    have hterm_ge : ∀ i ∈ (Finset.univ : Finset (Fin s.length)),
        (if N ≤ i.val then 10 ^ (K + 1) else 1) ≤ (Nat.nth Nat.Prime i.val) ^ (s.get i + 1) := by
      intro i _
      split_ifs with hi
      · have hs0 : s.get i = 0 := by simp [s]
        rw [hs0, zero_add, pow_one]
        have hp := two_add_le_nth_prime i.val
        have hNi : N ≤ i.val + 2 := by omega
        exact le_trans hNi hp
      · exact Nat.one_le_pow _ _
          (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val).pos
    have hsplit :
        ∏ i : Fin s.length, (if N ≤ i.val then 10 ^ (K + 1) else 1) =
          (10 ^ (K + 1)) ^ (m - N) := by
      have hcard :
          (Finset.univ.filter (fun i : Fin s.length ↦ N ≤ i.val)).card = m - N := by
        have himg :
            (Finset.univ.filter (fun i : Fin s.length ↦ N ≤ i.val)).image
              (Fin.val : Fin s.length → ℕ) = Finset.Ico N m := by
          ext j
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨hi, by simpa [s] using i.isLt⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨j, by simpa [s] using h2⟩, h1, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin s.length ↦ N ≤ i.val)]
      have hleft :
          ∏ i ∈ Finset.univ.filter (fun i : Fin s.length ↦ N ≤ i.val),
              (if N ≤ i.val then 10 ^ (K + 1) else 1) =
            (10 ^ (K + 1)) ^ (m - N) := by
        have hcongr :
            ∏ i ∈ Finset.univ.filter (fun i : Fin s.length ↦ N ≤ i.val),
                (if N ≤ i.val then 10 ^ (K + 1) else 1) =
              ∏ _i ∈ Finset.univ.filter (fun i : Fin s.length ↦ N ≤ i.val), 10 ^ (K + 1) := by
          refine Finset.prod_congr rfl (fun i hi ↦ ?_)
          simp [(Finset.mem_filter.mp hi).2]
        rw [hcongr, Finset.prod_const, hcard]
      have hright :
          ∏ i ∈ Finset.univ.filter (fun i : Fin s.length ↦ ¬ N ≤ i.val),
              (if N ≤ i.val then 10 ^ (K + 1) else 1) = 1 := by
        refine Finset.prod_eq_one (fun i hi ↦ ?_)
        simp [(Finset.mem_filter.mp hi).2]
      rw [hleft, hright, mul_one]
    rw [← hsplit]
    exact Finset.prod_le_prod hterm_ge
  have hpow10 : 10 ^ ((K + 1) * (m - N)) ≤ primePowerEncode s := by
    rw [pow_mul]
    exact hprod_ge
  have hdig : (K + 1) * (m - N) + 1 ≤ decimalDigits (primePowerEncode s) :=
    Nat.succ_le_of_lt (lt_decimalDigits_iff.mpr hpow10)
  have hhalf : m ≤ 2 * (m - N) := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnat : (K + 1) * m ≤ 2 * decimalDigits (primePowerEncode s) := by nlinarith
  have hreal : ((K : ℝ) + 1) * (m : ℝ) ≤ 2 * (decimalDigits (primePowerEncode s) : ℝ) := by
    exact_mod_cast hnat
  have hK2 : B ≤ ((K : ℝ) + 1) / 2 := by linarith
  have hdiv : ((K : ℝ) + 1) / 2 ≤ (decimalDigits (primePowerEncode s) : ℝ) / (m : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hm_pos]
    linarith
  exact le_trans hK2 hdiv

private theorem nth_prime_small :
    Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
      Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧
      Nat.nth Nat.Prime 6 = 17 ∧ Nat.nth Nat.Prime 7 = 19 ∧ Nat.nth Nat.Prime 8 = 23 := by
  have hp0 : Nat.nth Nat.Prime 0 = 2 := by
    have hge : 2 ≤ Nat.nth Nat.Prime 0 :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
    have hle : Nat.nth Nat.Prime 0 ≤ 2 := by
      rw [← Nat.nth_count Nat.prime_two]
      exact nth_prime_strictMono.monotone (Nat.zero_le _)
    omega
  have hsucc : ∀ (p q : ℕ), Nat.Prime q → p < q →
      (∀ x, p < x → x < q → ¬ Nat.Prime x) →
      ∀ n, Nat.nth Nat.Prime n = p → Nat.nth Nat.Prime (n + 1) = q := by
    intro p q hq hpq hno n hn
    have hgt : p < Nat.nth Nat.Prime (n + 1) := hn ▸ nth_prime_strictMono (Nat.lt_succ_self n)
    have hle : Nat.nth Nat.Prime (n + 1) ≤ q := by
      have hcount : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
      have hnc : n + 1 ≤ Nat.count Nat.Prime q := by
        by_contra hlt
        push Not at hlt
        have hlt2 := nth_prime_strictMono.monotone (by omega : Nat.count Nat.Prime q ≤ n)
        rw [hcount, hn] at hlt2
        omega
      rw [← hcount]
      exact nth_prime_strictMono.monotone hnc
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)) (hno _ hgt hlt)
    · exact heq
  have hp1 : Nat.nth Nat.Prime 1 = 3 := hsucc 2 3 (by norm_num) (by omega)
    (fun x hx1 hx2 ↦ by omega) 0 hp0
  have hp2 : Nat.nth Nat.Prime 2 = 5 := hsucc 3 5 (by norm_num) (by omega)
    (fun x hx1 hx2 ↦ by interval_cases x; norm_num) 1 hp1
  have hp3 : Nat.nth Nat.Prime 3 = 7 := hsucc 5 7 (by norm_num) (by omega)
    (fun x hx1 hx2 ↦ by interval_cases x; norm_num) 2 hp2
  have hp4 : Nat.nth Nat.Prime 4 = 11 := hsucc 7 11 (by norm_num) (by omega)
    (fun x hx1 hx2 ↦ by interval_cases x <;> norm_num) 3 hp3
  have hp5 : Nat.nth Nat.Prime 5 = 13 := hsucc 11 13 (by norm_num) (by omega)
    (fun x hx1 hx2 ↦ by interval_cases x; norm_num) 4 hp4
  have hp6 : Nat.nth Nat.Prime 6 = 17 := hsucc 13 17 (by norm_num) (by omega)
    (fun x hx1 hx2 ↦ by interval_cases x <;> norm_num) 5 hp5
  have hp7 : Nat.nth Nat.Prime 7 = 19 := hsucc 17 19 (by norm_num) (by omega)
    (fun x hx1 hx2 ↦ by interval_cases x; norm_num) 6 hp6
  have hp8 : Nat.nth Nat.Prime 8 = 23 := hsucc 19 23 (by norm_num) (by omega)
    (fun x hx1 hx2 ↦ by interval_cases x <;> norm_num) 7 hp7
  exact ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩

/-- Exact prime-power Gödel code comparison for `S(0)=S(0)` (`ex:s0eqs0`): the prime-power code
has `48` digits (described as "approximately 49 digits" in the source), compared to `21` digits for
the block-partition encoding. -/
theorem primePowerEncode_s0eqs0_digits :
    decimalDigits (primePowerEncode [1, 8, 0, 9, 4, 1, 8, 0, 9]) = 48 := by
  have ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := nth_prime_small
  have hval :
      primePowerEncode [1, 8, 0, 9, 4, 1, 8, 0, 9] =
        2 ^ 2 * 3 ^ 9 * 5 ^ 1 * 7 ^ 10 * 11 ^ 5 * 13 ^ 2 * 17 ^ 9 * 19 ^ 1 * 23 ^ 10 := by
    rw [primePowerEncode_def]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.val_zero, Fin.val_succ,
      List.get_eq_getElem, List.length_cons, List.length_nil, Fin.isValue]
    simp [p0, p1, p2, p3, p4, p5, p6, p7, p8]
  rw [hval]
  apply le_antisymm
  · exact decimalDigits_le_iff.mpr (by norm_num)
  · exact Nat.succ_le_of_lt (lt_decimalDigits_iff.mpr (by norm_num))

/-! ### Section 5.3 Indexing Erratum Check -/

/-- Literal 1-indexed right-nested recurrence from Section 5.3 (`main.tex:321`): starting with
`t_1 = a_m` and taking `t_{m-1}` yields `m - 2` pairings rather than `m - 1`, dropping the first
entry `a_1` (here modeled cleanly as `rightNest s.tail` for length `≥ 2`). -/
def oneIndexedRightNest : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | _ :: rest => rightNest rest

/-- Definitional equation for `oneIndexedRightNest`. -/
theorem oneIndexedRightNest_def (s : List ℕ) :
    oneIndexedRightNest s =
      match s with
      | [] => 0
      | [a] => a
      | _ :: rest => rightNest rest := by
  cases s <;> rfl

/-- Witness of the Section 5.3 (`main.tex:321`) indexing discrepancy: taking `t_{m-1}` from
`t_1 = a_m` is non-injective at length `2` (mapping `[1, 5]` and `[2, 5]` both to `5`) and gives
`M_1 = max Z(t_1) = 5 ≠ 21`, whereas `rightNest` (`t_0 = a_m`) separates them and yields
`M_1 = 21` after 1 pairing. -/
theorem oneIndexedRightNest_not_injective_two :
    oneIndexedRightNest [1, 5] = oneIndexedRightNest [2, 5] ∧
      maxZeckIndex (oneIndexedRightNest [5, 5]) = 5 ∧
      rightNest [1, 5] ≠ rightNest [2, 5] ∧
      maxZeckIndex (rightNest [5, 5]) = 21 := by
  refine ⟨rfl, ?_, ?_, example_code5_recurrence.1⟩
  · simp [oneIndexedRightNest, example_code5_params.2.2]
  · intro h
    rw [rightNest_cons_cons, rightNest_singleton, rightNest_cons_cons, rightNest_singleton] at h
    have hinj := @carrylessPair_injective (1, 5) (2, 5) h
    simp at hinj

end Papers.arxiv_2603_25307

end
