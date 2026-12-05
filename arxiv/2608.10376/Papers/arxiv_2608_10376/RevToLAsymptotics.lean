module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, Ali Mohammad Lavasani, Denis
   Pankratov, "Online Interval Selection on a Simple Chain", arXiv:2608.10376,
   https://arxiv.org/abs/2608.10376, DOI: https://doi.org/10.1016/j.tcs.2026.116195. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_10376.Defs
public import Papers.arxiv_2608_10376.OnlineModel
public import Papers.arxiv_2608_10376.RevToLCombinatorics
public import Papers.arxiv_2608_10376.RevToLReduction

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_10376.ChainEquiv

/-!
# Asymptotic Competitive Ratio of Revoke-to-the-Left (`arXiv:2608.10376`)

Proves the limiting normalized sum `DTotal n / (n + 1)! → 1 - Real.exp (-1 / 2)` (`lem:lim`),
the odd/even subsequence monotonicity and alternation behavior (`arxivmain.tex:415`), and the
exact random-order competitive ratio `2 * (1 - Real.exp (-1 / 2))` for `RevtoL` (`thm:rtol`),
including uniform-across-all-chains bounds, unordered unit-interval path-graph invariance, and
concrete `OnlineRevokingAlg` realizations (`revToLeftOnlineAlg`), all under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `revToLeft_ratio_tendsto` (`lem:lim`): `DTotal n / (n + 1)! → 1 - Real.exp (-1 / 2)`.
- `revToLeftRatioSeq`: normalized ratio `DTotal n / (n! * (pathGraph n).indepNum)`.
- `revToLeftRatioSeq_odd_antitone`, `revToLeftRatioSeq_even_antitone`,
  `revToLeftRatioSeq_alternating`: strict monotonicity along odd and even subsequences (`n ≥ 2`
  for evens) and strict alternation between odd and even terms (`m ≥ 1`).
- `revToLeftRatioSeq_odd_tendsto`, `revToLeftRatioSeq_even_tendsto`,
  `revToLeftRatioSeq_tendsto`, `revToLeftRatioSeq_ge_limit`: convergence to
  `2 * (1 - Real.exp (-1 / 2))` from above (`n ≥ 1`).
- `revToLeft_expected_ge_limit`, `revToLeft_randomOrder_compRatio`,
  `revToLeft_randomOrder_compRatio_forall_chain`, `revToLeft_expected_ge_limit_forall_chain`,
  `revToLeft_randomOrder_compRatio_uniform`: non-negative additive-error bounds (`b = 0`) and
  exact random-order competitive ratio `2 * (1 - Real.exp (-1 / 2))` on canonical, family, and
  arbitrary simple chains.
- `expectedChainCard_revToLeft_of_unitIntervalGraph_iso_pathGraph`: invariance of
  `expectedChainCard revToLeftFinset` across unordered non-touching unit-interval realizations of
  `pathGraph n`.
- `revToLeftOnlineAlg_randomOrder_compRatio`, `revToLeftOnlineAlg_randomOrder_compRatio_uniform`:
  random-order competitive ratio for the concrete `OnlineRevokingAlg` realization
  `revToLeftOnlineAlg`.

## Source correspondence

- `arxivmain.tex:354-404` (`lem:lim`): `revToLeft_ratio_tendsto`.
- `arxivmain.tex:415`: `revToLeftRatioSeq`, `revToLeftRatioSeq_odd_antitone`,
  `revToLeftRatioSeq_even_antitone`, `revToLeftRatioSeq_alternating`,
  `revToLeftRatioSeq_odd_tendsto`, `revToLeftRatioSeq_even_tendsto`, `revToLeftRatioSeq_tendsto`,
  `revToLeftRatioSeq_ge_limit`.
- `arxivmain.tex:159-162, 407-413` (`thm:rtol`): `revToLeft_expected_ge_limit`,
  `revToLeft_randomOrder_compRatio`, `revToLeft_randomOrder_compRatio_forall_chain`,
  `revToLeft_expected_ge_limit_forall_chain`, `revToLeft_randomOrder_compRatio_uniform`,
  `expectedChainCard_revToLeft_of_unitIntervalGraph_iso_pathGraph`,
  `revToLeftOnlineAlg_randomOrder_compRatio`, `revToLeftOnlineAlg_randomOrder_compRatio_uniform`.
-/

public section

namespace Papers.arxiv_2608_10376

noncomputable section

open SimpleGraph PaperLib.Combinatorics.IntervalGraph

/-! ### Involution Sequence Series and Limit (`lem:lim`) -/

private def cTerm (n k : ℕ) : ℝ :=
  1 / ((Nat.factorial (n - 2 * k) : ℝ) * (2 : ℝ) ^ k * (Nat.factorial k : ℝ))

private def cSeq (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n / 2 + 1), cTerm n k

private lemma cSeq_rec {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) * cSeq n = cSeq (n - 1) + cSeq (n - 2) := by
  have hsplit : ∀ k ∈ Finset.range (n / 2 + 1), (n : ℝ) * cTerm n k =
      ((n - 2 * k : ℕ) : ℝ) * cTerm n k + (2 * (k : ℝ)) * cTerm n k := fun k hk ↦ by
    have hk' := Finset.mem_range.mp hk
    rw [show (n : ℝ) = ((n - 2 * k : ℕ) : ℝ) + 2 * (k : ℝ) by
      exact_mod_cast (show n = n - 2 * k + 2 * k by omega), add_mul]
  rw [cSeq, Finset.mul_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hfirst : ∑ k ∈ Finset.range (n / 2 + 1), ((n - 2 * k : ℕ) : ℝ) * cTerm n k =
      cSeq (n - 1) := by
    have hterm : ∀ k, 2 * k + 1 ≤ n → ((n - 2 * k : ℕ) : ℝ) * cTerm n k = cTerm (n - 1) k :=
      fun k hk ↦ by
        have hfac : (Nat.factorial (n - 2 * k) : ℝ) =
            ((n - 2 * k : ℕ) : ℝ) * (Nat.factorial (n - 1 - 2 * k) : ℝ) := by
          rw [show n - 2 * k = (n - 1 - 2 * k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        have h1 : ((n - 2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 2 * k ≠ 0)
        simp only [cTerm, hfac]; field_simp
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [show n / 2 = q by omega, Finset.sum_range_succ, cSeq, show (n - 1) / 2 + 1 = q by omega,
        show n - 2 * q = 0 by omega]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ hterm k (by have := Finset.mem_range.mp hk; omega)
    · rw [cSeq, show (n - 1) / 2 = n / 2 by omega]
      exact Finset.sum_congr rfl fun k hk ↦ hterm k (by have := Finset.mem_range.mp hk; omega)
  have hsecond : ∑ k ∈ Finset.range (n / 2 + 1), (2 * (k : ℝ)) * cTerm n k = cSeq (n - 2) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, add_zero, cSeq,
      show (n - 2) / 2 + 1 = n / 2 by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    simp only [cTerm, show n - 2 * (j + 1) = n - 2 - 2 * j by omega, pow_succ', hfac]
    push_cast; field_simp
  rw [hfirst, hsecond]

private lemma factorial_add_two_cast (k : ℕ) :
    (Nat.factorial (k + 2) : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
  rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

private lemma involutionSeq_div_factorial_rec (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) * ((involutionSeq (m + 2) : ℝ) / (Nat.factorial (m + 2) : ℝ)) =
      (involutionSeq (m + 1) : ℝ) / (Nat.factorial (m + 1) : ℝ) +
        (involutionSeq m : ℝ) / (Nat.factorial m : ℝ) := by
  have hrec : (involutionSeq (m + 2) : ℝ) =
      (involutionSeq (m + 1) : ℝ) + ((m + 1 : ℕ) : ℝ) * (involutionSeq m : ℝ) := by
    exact_mod_cast involutionSeq_add_two m
  have hfac1 : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hrec, factorial_add_two_cast, hfac1]; push_cast; field_simp

private lemma involutionSeq_div_factorial_eq_cSeq (n : ℕ) :
    (involutionSeq n : ℝ) / (Nat.factorial n : ℝ) = cSeq n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · simp [cSeq, cTerm]
    · simp [cSeq, cTerm]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have h2 := cSeq_rec (n := m + 2) hn2
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at h2
      exact mul_left_cancel₀ (by positivity : ((m + 2 : ℕ) : ℝ) ≠ 0) (by
        rw [involutionSeq_div_factorial_rec m, h2, ih (m + 1) (by omega), ih m (by omega)])

private lemma involutionSeq_div_factorial_le (n : ℕ) :
    (involutionSeq n : ℝ) / (Nat.factorial n : ℝ) ≤ 32 / (2 : ℝ) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 6 with hn6 | hn6
    · interval_cases n <;> simp [Nat.factorial] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hcalc : 32 / (2 : ℝ) ^ (m + 1) + 32 / (2 : ℝ) ^ m =
          6 * (32 / (2 : ℝ) ^ (m + 2)) := by rw [pow_succ, pow_succ]; ring
      have hsum : ((m + 2 : ℕ) : ℝ) *
          ((involutionSeq (m + 2) : ℝ) / (Nat.factorial (m + 2) : ℝ)) ≤
          6 * (32 / (2 : ℝ) ^ (m + 2)) := by
        rw [involutionSeq_div_factorial_rec m, ← hcalc]
        exact add_le_add (ih (m + 1) (by omega)) (ih m (by omega))
      have hm6 : (6 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn6
      have hnn : 0 ≤ (involutionSeq (m + 2) : ℝ) / (Nat.factorial (m + 2) : ℝ) := by positivity
      nlinarith

private lemma hasSum_involutionSeq (x : ℝ) :
    HasSum (fun n : ℕ ↦ (involutionSeq n : ℝ) * (-x) ^ n / (Nat.factorial n : ℝ))
      (Real.exp (-x + x ^ 2 / 2)) := by
  let f : ℕ → ℝ := fun j ↦ (-x) ^ j / (Nat.factorial j : ℝ)
  let g : ℕ → ℝ := fun m ↦
    if Even m then (x ^ 2 / 2) ^ (m / 2) / (Nat.factorial (m / 2) : ℝ) else 0
  have hf_sum : HasSum f (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have hg_sum : HasSum g (Real.exp (x ^ 2 / 2)) := by
    have hbase : HasSum (fun k : ℕ ↦ (x ^ 2 / 2) ^ k / (Nat.factorial k : ℝ))
        (Real.exp (x ^ 2 / 2)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 2)
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b hab ↦ by dsimp at hab; omega
    have hsupp : ∀ m ∉ Set.range (fun k : ℕ ↦ 2 * k), g m = 0 := fun m hm ↦ by
      have hodd : ¬ Even m := fun ⟨k, hk⟩ ↦ hm ⟨k, by dsimp; omega⟩
      simp [g, hodd]
    exact (hinj.hasSum_iff hsupp).mp (by convert hbase using 1; funext k; simp [g])
  have hg_norm : Summable fun m ↦ ‖g m‖ := by
    have hnn : ∀ m, 0 ≤ g m := fun m ↦ by dsimp [g]; split_ifs <;> positivity
    simpa [Real.norm_of_nonneg (hnn _)] using hg_sum.summable
  have hprod : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), f j * g (n - j))
      (Real.exp (-x + x ^ 2 / 2)) := by
    have h := hasSum_sum_range_mul_of_summable_norm
      (NormedSpace.norm_expSeries_div_summable (-x)) hg_norm
    rwa [hf_sum.tsum_eq, hg_sum.tsum_eq, ← Real.exp_add] at h
  have hterm : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), f j * g (n - j) =
      (involutionSeq n : ℝ) * (-x) ^ n / (Nat.factorial n : ℝ) := fun n ↦ by
    have hrefl : ∑ j ∈ Finset.range (n + 1), f j * g (n - j) =
        ∑ m ∈ Finset.range (n + 1), f (n - m) * g m := by
      have h := Finset.sum_range_reflect (fun j ↦ f j * g (n - j)) (n + 1)
      simp only [Nat.add_sub_cancel] at h
      exact h.symm.trans (Finset.sum_congr rfl fun m hm ↦ by
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))])
    have href : (∑ m ∈ Finset.range (n + 1), f (n - m) * g m) =
        ∑ m ∈ (Finset.range (n + 1)).filter Even, f (n - m) * g m :=
      (Finset.sum_filter_of_ne fun m _ hm ↦ by by_contra hev; exact hm (by simp [g, hev])).symm
    have hbij : ∑ m ∈ (Finset.range (n + 1)).filter Even, f (n - m) * g m =
        ∑ k ∈ Finset.range (n / 2 + 1), (-x) ^ n * cTerm n k := by
      refine (Finset.sum_bij (fun k _ ↦ 2 * k)
        (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨by omega,
          even_two_mul k⟩)
        (fun a _ b _ hab ↦ by omega)
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hm
          rcases hm.2 with ⟨k, rfl⟩; exact ⟨k, Finset.mem_range.mpr (by omega), by ring⟩)
        (fun k hk ↦ by
          have hk' : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
          simp only [f, g, even_two_mul, ↓reduceIte, Nat.mul_div_right k (by omega : 0 < 2),
            cTerm]
          have hpow : (-x) ^ (n - 2 * k) * (x ^ 2) ^ k = (-x) ^ n := by
            rw [show x ^ 2 = (-x) ^ 2 by ring, ← pow_mul, ← pow_add, Nat.sub_add_cancel hk']
          rw [div_pow, ← hpow]; ring)).symm
    rw [hrefl, href, hbij, ← Finset.mul_sum, ← cSeq, ← involutionSeq_div_factorial_eq_cSeq n]
    ring
  simpa only [hterm] using hprod

private lemma partialSum_eq_integral (N : ℕ) :
    (DTotal N : ℝ) / (Nat.factorial (N + 1) : ℝ) =
      ∫ x in (0 : ℝ)..1, (1 - x) * ∑ n ∈ Finset.range N,
        (involutionSeq n : ℝ) * (-x) ^ n / (Nat.factorial n : ℝ) := by
  rw [DTotal_ratio_eq_partialSum N]
  have hint_pow : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, (1 - x) * x ^ n = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := fun n ↦ by
    rw [show (fun x : ℝ ↦ (1 - x) * x ^ n) = fun x : ℝ ↦ x ^ n - x ^ (n + 1) by
      funext x; rw [sub_mul, one_mul, pow_succ'], intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), integral_pow, integral_pow]
    norm_num; field_simp; ring
  have hterm : ∀ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * (involutionSeq n : ℝ) / (Nat.factorial (n + 2) : ℝ) =
        ∫ x in (0 : ℝ)..1,
          (1 - x) * ((involutionSeq n : ℝ) * (-x) ^ n / (Nat.factorial n : ℝ)) := fun n _ ↦ by
    have hin : ∀ x : ℝ, (1 - x) * ((involutionSeq n : ℝ) * (-x) ^ n / (Nat.factorial n : ℝ)) =
        ((-1 : ℝ) ^ n * (involutionSeq n : ℝ) / (Nat.factorial n : ℝ)) * ((1 - x) * x ^ n) :=
      fun x ↦ by rw [show (-x : ℝ) ^ n = (-1 : ℝ) ^ n * x ^ n by rw [← mul_pow]; simp]; ring
    simp_rw [hin]; rw [intervalIntegral.integral_const_mul, hint_pow, factorial_add_two_cast]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum (fun n _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1)]
  exact intervalIntegral.integral_congr fun x _ ↦ (Finset.mul_sum _ _ _).symm

private lemma remainder_norm_bound (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖(1 - x) * (Real.exp (-x + x ^ 2 / 2) - ∑ n ∈ Finset.range N,
        (involutionSeq n : ℝ) * (-x) ^ n / (Nat.factorial n : ℝ))‖ ≤ 64 / (2 : ℝ) ^ N := by
  let term : ℕ → ℝ := fun n ↦ (involutionSeq n : ℝ) * (-x) ^ n / (Nat.factorial n : ℝ)
  have htail : HasSum (fun k ↦ term (k + N))
      (Real.exp (-x + x ^ 2 / 2) - ∑ n ∈ Finset.range N, term n) :=
    (hasSum_nat_add_iff' N).mpr (hasSum_involutionSeq x)
  have hle : ∀ k : ℕ, ‖term (k + N)‖ ≤ (32 / (2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hpowx : |(-x) ^ (k + N)| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_nonneg hx0]; exact pow_le_one₀ hx0 hx1
    have hnn : 0 ≤ (involutionSeq (k + N) : ℝ) / (Nat.factorial (k + N) : ℝ) := by positivity
    rw [Real.norm_eq_abs, show term (k + N) =
      ((involutionSeq (k + N) : ℝ) / (Nat.factorial (k + N) : ℝ)) * (-x) ^ (k + N) by
      simp [term]; ring, abs_mul, abs_of_nonneg hnn]
    exact ((mul_le_mul_of_nonneg_left hpowx hnn).trans_eq (mul_one _)).trans
      ((involutionSeq_div_factorial_le (k + N)).trans_eq (by
        rw [pow_add, one_div, inv_pow]; ring))
  have hgeom : HasSum (fun k : ℕ ↦ (32 / (2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k) (64 / (2 : ℝ) ^ N) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (32 / (2 : ℝ) ^ N) using 1; ring
  have hnorm_sum : Summable fun k ↦ ‖term (k + N)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom.summable
  have htail_norm :
      ‖Real.exp (-x + x ^ 2 / 2) - ∑ n ∈ Finset.range N, term n‖ ≤ 64 / (2 : ℝ) ^ N := by
    rw [← htail.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum hle hgeom.summable).trans_eq hgeom.tsum_eq)
  have h1x : ‖1 - x‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  rw [norm_mul]
  exact (mul_le_mul h1x htail_norm (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

/-- Limiting normalized sum (`lem:lim`, `arxivmain.tex:354`):
`DTotal n / (n + 1)! → 1 - Real.exp (-1 / 2)` as `n → ∞`. -/
theorem revToLeft_ratio_tendsto :
    Filter.Tendsto (fun n : ℕ ↦ (DTotal n : ℝ) / (Nat.factorial (n + 1) : ℝ))
      Filter.atTop (nhds (1 - Real.exp (-1 / 2))) := by
  have hint_tgt :
      ∫ x in (0 : ℝ)..1, (1 - x) * Real.exp (-x + x ^ 2 / 2) = 1 - Real.exp (-1 / 2) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t + t ^ 2 / 2))
          ((1 - x) * Real.exp (-x + x ^ 2 / 2)) x := fun x _ ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ -t + t ^ 2 / 2) (-1 + x) x :=
        (hasDerivAt_id x).neg.add (by simpa using (hasDerivAt_pow 2 x).div_const 2)
      have hexp : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t + t ^ 2 / 2))
          (-(Real.exp (-x + x ^ 2 / 2) * (-1 + x))) x :=
        ((Real.hasDerivAt_exp _).comp x harg).neg
      convert hexp using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num; ring
  have hdiff : ∀ N : ℕ,
      ‖(1 - Real.exp (-1 / 2)) - (DTotal N : ℝ) / (Nat.factorial (N + 1) : ℝ)‖ ≤
        64 / (2 : ℝ) ^ N := fun N ↦ by
    rw [← hint_tgt, partialSum_eq_integral,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      show (fun x : ℝ ↦ (1 - x) * Real.exp (-x + x ^ 2 / 2) - (1 - x) * ∑ n ∈ Finset.range N,
          (involutionSeq n : ℝ) * (-x) ^ n / (Nat.factorial n : ℝ)) = fun x : ℝ ↦ (1 - x) *
          (Real.exp (-x + x ^ 2 / 2) - ∑ n ∈ Finset.range N,
            (involutionSeq n : ℝ) * (-x) ^ n / (Nat.factorial n : ℝ)) by funext x; ring]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 64 / (2 : ℝ) ^ N) fun x hx ↦ ?_).trans_eq (by norm_num)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact remainder_norm_bound N hx.1.le hx.2
  have hzero : Filter.Tendsto (fun N : ℕ ↦ 64 / (2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [one_div, inv_pow, div_eq_mul_inv] using hp.const_mul 64
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ by simpa [norm_sub_rev] using hdiff N) hzero

/-! ### Odd/Even Subsequence Monotonicity and Alternation (`arxivmain.tex:415`) -/

/-- Normalized competitive ratio sequence `D_n / (n! * ⌈n / 2⌉)` (`arxivmain.tex:415`). -/
def revToLeftRatioSeq (n : ℕ) : ℝ :=
  (DTotal n : ℝ) / ((Nat.factorial n : ℝ) * ((pathGraph n).indepNum : ℝ))

/-- Unapplied definitional equation for `revToLeftRatioSeq`. -/
theorem revToLeftRatioSeq_def :
    revToLeftRatioSeq = fun n ↦
      (DTotal n : ℝ) / ((Nat.factorial n : ℝ) * ((pathGraph n).indepNum : ℝ)) :=
  (rfl)

/-- Applied definitional equation for `revToLeftRatioSeq`. -/
@[simp]
theorem revToLeftRatioSeq_apply (n : ℕ) :
    revToLeftRatioSeq n =
      (DTotal n : ℝ) / ((Nat.factorial n : ℝ) * ((pathGraph n).indepNum : ℝ)) :=
  (rfl)

private lemma revToLeftRatioSeq_odd_eq (m : ℕ) :
    revToLeftRatioSeq (2 * m + 1) =
      2 * ((DTotal (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 2) : ℝ)) := by
  rw [revToLeftRatioSeq_apply, pathGraph_indepNum, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show (Nat.factorial (2 * m + 2) : ℝ) = ((2 * m + 2 : ℕ) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ)
      by rw [Nat.factorial_succ]; push_cast; ring]
  push_cast; field_simp

private lemma revToLeftRatioSeq_even_eq (k : ℕ) (hk : 1 ≤ k) :
    revToLeftRatioSeq (2 * k) =
      ((2 * (k : ℝ) + 1) / (k : ℝ)) *
        ((DTotal (2 * k) : ℝ) / (Nat.factorial (2 * k + 1) : ℝ)) := by
  rw [revToLeftRatioSeq_apply, pathGraph_indepNum, show (2 * k + 1) / 2 = k by omega,
    show (Nat.factorial (2 * k + 1) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ)
      by rw [Nat.factorial_succ]; push_cast; ring]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast; field_simp

private lemma involutionSeq_succ_le_mul (n : ℕ) :
    involutionSeq (n + 1) ≤ (n + 1) * involutionSeq n := by
  cases n with
  | zero => simp
  | succ k =>
    have hmono : involutionSeq k ≤ involutionSeq (k + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [involutionSeq_add_two]; exact Nat.le_add_right _ _
    rw [involutionSeq_add_two]; nlinarith

private lemma involutionSeq_le_factorial (n : ℕ) : involutionSeq n ≤ Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    exact (involutionSeq_succ_le_mul k).trans
      ((Nat.mul_le_mul_left _ ih).trans_eq (Nat.factorial_succ k).symm)

private lemma involutionSeq_div_factorial_add_two_le (k : ℕ) :
    (involutionSeq k : ℝ) / (Nat.factorial (k + 2) : ℝ) ≤
      1 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
  have ha : (involutionSeq k : ℝ) ≤ (Nat.factorial k : ℝ) := by
    exact_mod_cast involutionSeq_le_factorial k
  rw [factorial_add_two_cast]
  refine (div_le_div_of_nonneg_right ha (by positivity)).trans_eq ?_
  field_simp

private lemma involutionSeq_le_half_factorial {n : ℕ} (hn : 4 ≤ n) :
    2 * involutionSeq n ≤ Nat.factorial n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 4 ∨ 5 ≤ n) with rfl | hn5
    · simp [Nat.factorial]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      calc
        2 * involutionSeq (k + 1) ≤ (k + 1) * (2 * involutionSeq k) := by
          linarith [involutionSeq_succ_le_mul k]
        _ ≤ (k + 1) * Nat.factorial k := Nat.mul_le_mul_left _ (ih k (by omega) (by omega))
        _ = Nat.factorial (k + 1) := (Nat.factorial_succ k).symm

private lemma involutionSeq_pos (n : ℕ) : 0 < involutionSeq n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · simp
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [involutionSeq_add_two]; have := ih (k + 1) (by omega); omega

private lemma partialSum_ge_one_third {n : ℕ} (hn : 2 ≤ n) :
    (1 / 3 : ℝ) ≤ (DTotal n : ℝ) / (Nat.factorial (n + 1) : ℝ) := by
  rw [DTotal_ratio_eq_partialSum]
  let term : ℕ → ℝ := fun i ↦ (involutionSeq i : ℝ) / (Nat.factorial (i + 2) : ℝ)
  have hterm_anti : ∀ i, term (i + 1) ≤ term i := fun i ↦ by
    have hmul : (involutionSeq (i + 1) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * (involutionSeq i : ℝ) := by
      exact_mod_cast involutionSeq_succ_le_mul i
    have hfac : (Nat.factorial (i + 3) : ℝ) =
        ((i + 3 : ℕ) : ℝ) * (Nat.factorial (i + 2) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < (Nat.factorial (i + 2) : ℝ) := by positivity
    simp only [term, show i + 1 + 2 = i + 3 by omega, hfac]
    rw [div_le_div_iff₀ (by positivity) hpos]
    have h1 := mul_le_mul_of_nonneg_right hmul hpos.le
    have h2 : ((i + 1 : ℕ) : ℝ) * (involutionSeq i : ℝ) * (Nat.factorial (i + 2) : ℝ) ≤
        ((i + 3 : ℕ) : ℝ) * (involutionSeq i : ℝ) * (Nat.factorial (i + 2) : ℝ) := by
      gcongr; norm_num
    exact (h1.trans h2).trans_eq (by ring)
  have heven : ∀ k : ℕ, 1 ≤ k →
      (1 / 3 : ℝ) ≤ ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * term i := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [term, Nat.factorial]
    | succ m hm ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num,
        show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      linarith [hterm_anti (2 * m)]
  rw [Finset.sum_congr rfl fun i _ ↦ (by simp only [term]; ring :
    (-1 : ℝ) ^ i * (involutionSeq i : ℝ) / (Nat.factorial (i + 2) : ℝ) = (-1 : ℝ) ^ i * term i)]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * k by omega]; exact heven k (by omega)
  · rw [show n = 2 * k + 1 by omega, Finset.sum_range_succ,
      show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]
    linarith [heven k (by omega), show 0 ≤ term (2 * k) by positivity]

/-- The odd subsequence of `revToLeftRatioSeq` is strictly decreasing (`arxivmain.tex:415`). -/
theorem revToLeftRatioSeq_odd_antitone :
    ∀ m : ℕ, revToLeftRatioSeq (2 * m + 3) < revToLeftRatioSeq (2 * m + 1) := by
  intro m
  rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega,
    revToLeftRatioSeq_odd_eq (m + 1), revToLeftRatioSeq_odd_eq m,
    show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
    DTotal_ratio_eq_partialSum (2 * m + 3), DTotal_ratio_eq_partialSum (2 * m + 1),
    show 2 * m + 3 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
    show (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num]
  have hmul : (involutionSeq (2 * m + 2) : ℝ) <
      ((2 * m + 4 : ℕ) : ℝ) * (involutionSeq (2 * m + 1) : ℝ) := by
    have hle := involutionSeq_succ_le_mul (2 * m + 1)
    have hpos := involutionSeq_pos (2 * m + 1)
    exact_mod_cast (by nlinarith :
      involutionSeq (2 * m + 2) < (2 * m + 4) * involutionSeq (2 * m + 1))
  have hpos : (0 : ℝ) < (Nat.factorial (2 * m + 3) : ℝ) := by positivity
  have hlt : (involutionSeq (2 * m + 2) : ℝ) / (Nat.factorial (2 * m + 4) : ℝ) <
      (involutionSeq (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ) := by
    rw [show (Nat.factorial (2 * m + 4) : ℝ) =
        ((2 * m + 4 : ℕ) : ℝ) * (Nat.factorial (2 * m + 3) : ℝ) by
      rw [Nat.factorial_succ]; push_cast; ring, div_lt_div_iff₀ (by positivity) hpos]
    exact (mul_lt_mul_of_pos_right hmul hpos).trans_eq (by ring)
  simp only [show 2 * m + 1 + 1 + 2 = 2 * m + 4 by omega,
    show 2 * m + 1 + 2 = 2 * m + 3 by omega, neg_mul, one_mul, neg_div] at hlt ⊢
  linarith

/-- The odd subsequence `m ↦ revToLeftRatioSeq (2 * m + 1)` is antitone (`arxivmain.tex:415`). -/
theorem revToLeftRatioSeq_odd_antitone_seq :
    Antitone (fun m : ℕ ↦ revToLeftRatioSeq (2 * m + 1)) :=
  antitone_nat_of_succ_le fun m ↦ (revToLeftRatioSeq_odd_antitone m).le

/-- The even subsequence of `revToLeftRatioSeq` is strictly decreasing for `n ≥ 2`
(`arxivmain.tex:415`). -/
theorem revToLeftRatioSeq_even_antitone :
    ∀ m : ℕ, 1 ≤ m → revToLeftRatioSeq (2 * m + 2) < revToLeftRatioSeq (2 * m) := by
  intro m hm
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
  · rw [revToLeftRatioSeq_even_eq 2 (by omega), revToLeftRatioSeq_even_eq 1 (by omega),
      table1_data.2.2.2.1.2.1, table1_data.2.1.2.1]
    norm_num [Nat.factorial]
  · rw [show 2 * m + 2 = 2 * (m + 1) by omega,
      revToLeftRatioSeq_even_eq (m + 1) (by omega), revToLeftRatioSeq_even_eq m hm,
      DTotal_ratio_eq_partialSum (2 * (m + 1)), DTotal_ratio_eq_partialSum (2 * m),
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ← DTotal_ratio_eq_partialSum (2 * m),
      show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num,
      show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    set s := (DTotal (2 * m) : ℝ) / (Nat.factorial (2 * m + 1) : ℝ)
    have hs : (1 / 3 : ℝ) ≤ s := partialSum_ge_one_third (by omega)
    have hterm_pos : 0 < (involutionSeq (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ) := by
      have := involutionSeq_pos (2 * m + 1); positivity
    have hterm2_le : (involutionSeq (2 * m) : ℝ) / (Nat.factorial (2 * m + 2) : ℝ) ≤
        1 / (2 * ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1))) := by
      have ha_le : (involutionSeq (2 * m) : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) / 2 := by
        have h : 2 * (involutionSeq (2 * m) : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) := by
          exact_mod_cast involutionSeq_le_half_factorial (by omega)
        linarith
      rw [factorial_add_two_cast]
      refine (div_le_div_of_nonneg_right ha_le (by positivity)).trans_eq ?_
      push_cast; field_simp
    have hbound1 :
        ((2 * ((m : ℝ) + 1) + 1) / ((m : ℝ) + 1)) *
            (s + 1 * (involutionSeq (2 * m) : ℝ) / (Nat.factorial (2 * m + 2) : ℝ) +
              (-1) * (involutionSeq (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ)) <
          ((2 * ((m : ℝ) + 1) + 1) / ((m : ℝ) + 1)) *
            (s + 1 / (2 * ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)))) := by
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      rw [one_mul, neg_mul, one_mul, neg_div]
      linarith [show 0 < (involutionSeq (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ) from
        by simpa [show 2 * m + 1 + 2 = 2 * m + 3 by omega] using hterm_pos]
    have hmain : ((2 * ((m : ℝ) + 1) + 1) / ((m : ℝ) + 1)) *
        (s + 1 / (2 * ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)))) <
        ((2 * (m : ℝ) + 1) / (m : ℝ)) * s := by
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hdiff_id : ((2 * (m : ℝ) + 1) / (m : ℝ)) * s -
          ((2 * ((m : ℝ) + 1) + 1) / ((m : ℝ) + 1)) *
            (s + 1 / (2 * ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)))) =
          (s * (4 * (m : ℝ) + 2) * ((m : ℝ) + 1) - (2 * (m : ℝ) + 3) * (m : ℝ) / 2) /
            ((m : ℝ) * ((m : ℝ) + 1) * (4 * (m : ℝ) + 2) * ((m : ℝ) + 1)) := by
        field_simp; ring
      have h3 : (1 / 3 : ℝ) * (4 * (m : ℝ) + 2) * ((m : ℝ) + 1) ≤
          s * (4 * (m : ℝ) + 2) * ((m : ℝ) + 1) := by gcongr
      have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hpos := div_pos (by nlinarith :
        0 < s * (4 * (m : ℝ) + 2) * ((m : ℝ) + 1) - (2 * (m : ℝ) + 3) * (m : ℝ) / 2)
        (by positivity : 0 < (m : ℝ) * ((m : ℝ) + 1) * (4 * (m : ℝ) + 2) * ((m : ℝ) + 1))
      linarith [hdiff_id]
    push_cast at hbound1 ⊢
    simpa [show 2 * m + 1 + 2 = 2 * m + 3 by omega] using hbound1.trans hmain

/-- The even subsequence `m ↦ revToLeftRatioSeq (2 * m + 2)` is antitone (`arxivmain.tex:415`). -/
theorem revToLeftRatioSeq_even_antitone_seq :
    Antitone (fun m : ℕ ↦ revToLeftRatioSeq (2 * m + 2)) :=
  antitone_nat_of_succ_le fun m ↦ (revToLeftRatioSeq_even_antitone (m + 1) (by omega)).le

/-- Strict alternation between odd and even terms of `revToLeftRatioSeq` for `m ≥ 1`
(`arxivmain.tex:415`). -/
theorem revToLeftRatioSeq_alternating :
    ∀ m : ℕ, 1 ≤ m →
      revToLeftRatioSeq (2 * m + 1) < revToLeftRatioSeq (2 * m + 2) ∧
      revToLeftRatioSeq (2 * m + 3) < revToLeftRatioSeq (2 * m + 2) := by
  intro m hm
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨?_, ?_⟩
  · rw [show 2 * m + 2 = 2 * (m + 1) by omega,
      revToLeftRatioSeq_odd_eq m, revToLeftRatioSeq_even_eq (m + 1) (by omega),
      show 2 * (m + 1) = 2 * m + 2 by omega, DTotal_ratio_eq_partialSum (2 * m + 2),
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      ← DTotal_ratio_eq_partialSum (2 * m + 1),
      show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    set s := (DTotal (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 2) : ℝ)
    have hs : (1 / 3 : ℝ) ≤ s := partialSum_ge_one_third (by omega)
    have htle : (involutionSeq (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ) ≤
        1 / ((2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2)) := by
      rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega]
      exact (involutionSeq_div_factorial_add_two_le (2 * m + 1)).trans_eq (by push_cast; ring)
    have hbd : (2 * (m : ℝ) + 3) *
        ((involutionSeq (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ)) ≤ 1 / 4 :=
      ((mul_le_mul_of_nonneg_left htle (by positivity)).trans_eq
        (by field_simp : (2 * (m : ℝ) + 3) * (1 / ((2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2))) =
          1 / (2 * (m : ℝ) + 2))).trans
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hdiff : ((2 * ((m : ℝ) + 1) + 1) / ((m : ℝ) + 1)) *
          (s + (-1) * (involutionSeq (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ)) - 2 * s =
        (s - (2 * (m : ℝ) + 3) *
          ((involutionSeq (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ))) /
          ((m : ℝ) + 1) := by field_simp; ring
    have hpos : 0 < (s - (2 * (m : ℝ) + 3) *
        ((involutionSeq (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ))) / ((m : ℝ) + 1) :=
      div_pos (by linarith) (by positivity)
    push_cast at hdiff hpos ⊢; linarith [hdiff]
  · rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, show 2 * m + 2 = 2 * (m + 1) by omega,
      revToLeftRatioSeq_odd_eq (m + 1), revToLeftRatioSeq_even_eq (m + 1) (by omega),
      show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega, DTotal_ratio_eq_partialSum (2 * m + 3),
      show 2 * m + 3 = (2 * m + 2) + 1 by omega, Finset.sum_range_succ,
      ← DTotal_ratio_eq_partialSum (2 * m + 2),
      show (-1 : ℝ) ^ (2 * m + 2) = 1 by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num]
    set s := (DTotal (2 * m + 2) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ)
    have hs : (1 / 3 : ℝ) ≤ s := partialSum_ge_one_third (by omega)
    have htle : (involutionSeq (2 * m + 2) : ℝ) / (Nat.factorial (2 * m + 4) : ℝ) ≤
        1 / ((2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 3)) := by
      rw [show 2 * m + 4 = (2 * m + 2) + 2 by omega]
      exact (involutionSeq_div_factorial_add_two_le (2 * m + 2)).trans_eq (by push_cast; ring)
    have hbd : 2 * ((m : ℝ) + 1) *
        ((involutionSeq (2 * m + 2) : ℝ) / (Nat.factorial (2 * m + 4) : ℝ)) ≤ 1 / 5 :=
      ((mul_le_mul_of_nonneg_left htle (by positivity)).trans_eq
        (by field_simp; ring :
          2 * ((m : ℝ) + 1) * (1 / ((2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 3))) =
            ((m : ℝ) + 1) / (((m : ℝ) + 2) * (2 * (m : ℝ) + 3)))).trans
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    have hdiff : ((2 * ((m : ℝ) + 1) + 1) / ((m : ℝ) + 1)) * s -
          2 * (s + 1 * (involutionSeq (2 * m + 2) : ℝ) / (Nat.factorial (2 * m + 4) : ℝ)) =
        (s - 2 * ((m : ℝ) + 1) *
          ((involutionSeq (2 * m + 2) : ℝ) / (Nat.factorial (2 * m + 4) : ℝ))) /
          ((m : ℝ) + 1) := by field_simp; ring
    have hpos : 0 < (s - 2 * ((m : ℝ) + 1) *
        ((involutionSeq (2 * m + 2) : ℝ) / (Nat.factorial (2 * m + 4) : ℝ))) / ((m : ℝ) + 1) :=
      div_pos (by linarith) (by positivity)
    push_cast at hdiff hpos ⊢; linarith [hdiff]

/-- The odd subsequence of `revToLeftRatioSeq` converges to `2 * (1 - Real.exp (-1 / 2))`
(`arxivmain.tex:415`). -/
theorem revToLeftRatioSeq_odd_tendsto :
    Filter.Tendsto (fun m : ℕ ↦ revToLeftRatioSeq (2 * m + 1))
      Filter.atTop (nhds (2 * (1 - Real.exp (-1 / 2)))) := by
  simp_rw [revToLeftRatioSeq_odd_eq]
  exact (revToLeft_ratio_tendsto.comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)).const_mul 2

/-- The even subsequence of `revToLeftRatioSeq` converges to `2 * (1 - Real.exp (-1 / 2))`
(`arxivmain.tex:415`). -/
theorem revToLeftRatioSeq_even_tendsto :
    Filter.Tendsto (fun m : ℕ ↦ revToLeftRatioSeq (2 * m + 2))
      Filter.atTop (nhds (2 * (1 - Real.exp (-1 / 2)))) := by
  have heq : (fun m : ℕ ↦ revToLeftRatioSeq (2 * m + 2)) =
      fun m : ℕ ↦ ((2 * ((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) *
        ((DTotal (2 * (m + 1)) : ℝ) / (Nat.factorial (2 * (m + 1) + 1) : ℝ)) :=
    funext fun m ↦ by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega]
      exact revToLeftRatioSeq_even_eq (m + 1) (by omega)
  have hcoef : Filter.Tendsto (fun m : ℕ ↦ (2 * ((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 2) := by
    rw [show (fun m : ℕ ↦ (2 * ((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) =
        fun m : ℕ ↦ 2 + 1 / ((m : ℝ) + 1) from funext fun m ↦ by
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp]
    have hden : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    simpa [one_div] using
      (tendsto_const_nhds (x := (2 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
  rw [heq]
  exact hcoef.mul (revToLeft_ratio_tendsto.comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩))

/-- The competitive ratio sequence `revToLeftRatioSeq n` converges to
`2 * (1 - Real.exp (-1 / 2))` (`arxivmain.tex:415`). -/
theorem revToLeftRatioSeq_tendsto :
    Filter.Tendsto revToLeftRatioSeq Filter.atTop (nhds (2 * (1 - Real.exp (-1 / 2)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp revToLeftRatioSeq_odd_tendsto ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp revToLeftRatioSeq_even_tendsto ε hε
  refine ⟨2 * max N₁ N₂ + 2, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * (k - 1) + 2 by omega]; exact hN₂ (k - 1) (by omega)
  · rw [show n = 2 * k + 1 by omega]; exact hN₁ k (by omega)

/-- Every term `revToLeftRatioSeq n` (`n ≥ 1`) is at least the limiting ratio
`2 * (1 - Real.exp (-1 / 2))` (`arxivmain.tex:415`). -/
theorem revToLeftRatioSeq_ge_limit :
    ∀ n : ℕ, 1 ≤ n → 2 * (1 - Real.exp (-1 / 2)) ≤ revToLeftRatioSeq n := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * (k - 1) + 2 by omega]
    exact le_of_tendsto revToLeftRatioSeq_even_tendsto
      (Filter.eventually_atTop.mpr ⟨k - 1, fun m hm ↦ revToLeftRatioSeq_even_antitone_seq hm⟩)
  · rw [show n = 2 * k + 1 by omega]
    exact le_of_tendsto revToLeftRatioSeq_odd_tendsto
      (Filter.eventually_atTop.mpr ⟨k, fun m hm ↦ revToLeftRatioSeq_odd_antitone_seq hm⟩)

/-! ### Random-Order Competitive Ratio (`thm:rtol`) -/

/-- Exact lower bound with additive constant `b = 0` (`thm:rtol`, `arxivmain.tex:159-162, 415`):
for every `n`,
`expectedRandomOrderCard revToLeftFinset n ≥ 2 * (1 - Real.exp (-1 / 2)) * OPT(n)`. -/
theorem revToLeft_expected_ge_limit (n : ℕ) :
    expectedRandomOrderCard revToLeftFinset n ≥
      2 * (1 - Real.exp (-1 / 2)) * ((pathGraph n).indepNum : ℝ) := by
  rw [expectedRandomOrderCard_revToLeft n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pathGraph_indepNum]
  · have hind_pos : (0 : ℝ) < ((pathGraph n).indepNum : ℝ) := by
      rw [pathGraph_indepNum]; exact_mod_cast (by omega : 0 < (n + 1) / 2)
    rw [show (DTotal n : ℝ) / (Nat.factorial n : ℝ) =
        revToLeftRatioSeq n * ((pathGraph n).indepNum : ℝ) by
      rw [revToLeftRatioSeq_apply, div_mul_eq_mul_div, mul_div_mul_right _ _ hind_pos.ne']]
    exact mul_le_mul_of_nonneg_right (revToLeftRatioSeq_ge_limit n hn) hind_pos.le

/-- Theorem (`thm:rtol`, `arxivmain.tex:159-162, 407-413`): `RevtoL` achieves exact random-order
competitive ratio `2 * (1 - Real.exp (-1 / 2))` on the canonical simple chain. -/
theorem revToLeft_randomOrder_compRatio :
    HasRandomOrderCompRatio (expectedRandomOrderCard revToLeftFinset)
      (2 * (1 - Real.exp (-1 / 2))) := by
  simp only [hasRandomOrderCompRatio_def, hasRandomOrderCompRatioAtLeast_def]
  refine ⟨⟨0, fun n ↦ by simpa using revToLeft_expected_ge_limit n⟩, fun ρ' hρ' ⟨b, hb⟩ ↦ ?_⟩
  have hdiv : ∀ᶠ n : ℕ in Filter.atTop,
      ρ' - b / ((pathGraph n).indepNum : ℝ) ≤ revToLeftRatioSeq n :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hind_pos : (0 : ℝ) < ((pathGraph n).indepNum : ℝ) := by
        rw [pathGraph_indepNum]; exact_mod_cast (by omega : 0 < (n + 1) / 2)
      have hbn := hb n; rw [expectedRandomOrderCard_revToLeft n] at hbn
      have h1 := div_le_div_of_nonneg_right hbn hind_pos.le
      rw [revToLeftRatioSeq_apply, ← div_div]
      rw [sub_div, mul_div_cancel_right₀ _ hind_pos.ne'] at h1
      exact h1⟩
  have hind_top : Filter.Tendsto (fun n : ℕ ↦ ((pathGraph n).indepNum : ℝ))
      Filter.atTop Filter.atTop := by
    simp_rw [pathGraph_indepNum]
    rw [Filter.tendsto_atTop_atTop]
    intro M; obtain ⟨K, hK⟩ := exists_nat_gt M
    refine ⟨2 * K, fun n hn ↦ ?_⟩
    have hle : (K : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ (n + 1) / 2)
    linarith
  have hlim_rhs : Filter.Tendsto (fun n : ℕ ↦ ρ' - b / ((pathGraph n).indepNum : ℝ))
      Filter.atTop (nhds ρ') := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := b)).div_atTop hind_top)
  linarith [le_of_tendsto_of_tendsto hlim_rhs revToLeftRatioSeq_tendsto hdiv]

/-- Theorem (`thm:rtol`, `arxivmain.tex:159-162, 407-413`) for any family of unit simple chains
`l n : Fin n → ℝ`: `RevtoL` achieves exact random-order competitive ratio
`2 * (1 - Real.exp (-1 / 2))`. -/
theorem revToLeft_randomOrder_compRatio_forall_chain
    (l : ∀ n : ℕ, Fin n → ℝ) (hl : ∀ n, IsSimpleChain (l n)) :
    HasRandomOrderCompRatio (fun n ↦ expectedChainCard revToLeftFinset (l n))
      (2 * (1 - Real.exp (-1 / 2))) := by
  convert revToLeft_randomOrder_compRatio using 1
  funext n
  rw [expectedChainCard_revToLeft (hl n), expectedRandomOrderCard_revToLeft n]

/-- Exact lower bound with additive constant `b = 0` (`thm:rtol`, `arxivmain.tex:159-162, 415`)
across every unit simple chain `l : Fin n → ℝ`:
`expectedChainCard revToLeftFinset l ≥ 2 * (1 - Real.exp (-1 / 2)) * OPT(n)`. -/
theorem revToLeft_expected_ge_limit_forall_chain (n : ℕ) {l : Fin n → ℝ} (hl : IsSimpleChain l) :
    expectedChainCard revToLeftFinset l ≥
      2 * (1 - Real.exp (-1 / 2)) * ((pathGraph n).indepNum : ℝ) := by
  rw [expectedChainCard_revToLeft hl, ← expectedRandomOrderCard_revToLeft n]
  exact revToLeft_expected_ge_limit n

/-- Uniform random-order competitive ratio `2 * (1 - Real.exp (-1 / 2))` across all unit-length
simple chains (`thm:rtol`, `arxivmain.tex:159-162, 407-413`): `b = 0` holds uniformly for all
`n` and `IsSimpleChain l`, and no strictly larger ratio `ρ'` admits such a uniform bound. -/
theorem revToLeft_randomOrder_compRatio_uniform :
    (∃ b : ℝ, ∀ (n : ℕ) (l : Fin n → ℝ), IsSimpleChain l →
      expectedChainCard revToLeftFinset l ≥
        2 * (1 - Real.exp (-1 / 2)) * ((pathGraph n).indepNum : ℝ) - b) ∧
      ∀ ρ' : ℝ, 2 * (1 - Real.exp (-1 / 2)) < ρ' →
        ¬ (∃ b : ℝ, ∀ (n : ℕ) (l : Fin n → ℝ), IsSimpleChain l →
          expectedChainCard revToLeftFinset l ≥ ρ' * ((pathGraph n).indepNum : ℝ) - b) := by
  refine ⟨⟨0, fun n l hl ↦ by simpa using revToLeft_expected_ge_limit_forall_chain n hl⟩, ?_⟩
  rintro ρ' hρ' ⟨b, hb⟩
  have hnot := ((hasRandomOrderCompRatio_def (expectedRandomOrderCard revToLeftFinset) _).mp
    revToLeft_randomOrder_compRatio).2 ρ' hρ'
  rw [hasRandomOrderCompRatioAtLeast_def] at hnot
  refine hnot ⟨b, fun n ↦ ?_⟩
  rw [expectedRandomOrderCard_revToLeft n,
    ← expectedChainCard_revToLeft (isSimpleChain_canonicalSimpleChain n)]
  exact hb n (canonicalSimpleChain n) (isSimpleChain_canonicalSimpleChain n)

/-- On any unordered non-touching unit-interval representation `l : Fin n → ℝ` whose
`SimpleGraph.unitIntervalGraph l` is isomorphic to `pathGraph n`,
`expectedChainCard revToLeftFinset l` still equals `DTotal n / n !`. -/
theorem expectedChainCard_revToLeft_of_unitIntervalGraph_iso_pathGraph
    {n : ℕ} {l : Fin n → ℝ} (hinj : Function.Injective l)
    (hnotouch : ∀ i j : Fin n, |l i - l j| ≠ 1)
    (hiso : Nonempty (unitIntervalGraph l ≃g pathGraph n)) :
    expectedChainCard revToLeftFinset l = (DTotal n : ℝ) / (Nat.factorial n : ℝ) := by
  obtain ⟨π, hsc⟩ := exists_perm_isSimpleChain_of_unitIntervalGraph_iso_pathGraph hinj hnotouch hiso
  rw [← expectedChainCard_revToLeft_comp_perm l π]
  exact expectedChainCard_revToLeft hsc

/-- Concrete online-model version of `thm:rtol` (`arxivmain.tex:159-162, 407-413`):
`revToLeftOnlineAlg` achieves exact random-order competitive ratio `2 * (1 - Real.exp (-1 / 2))`
on the canonical simple chain. -/
theorem revToLeftOnlineAlg_randomOrder_compRatio :
    HasRandomOrderCompRatio
      (fun n ↦ expectedOnlineChainCard revToLeftOnlineAlg (canonicalSimpleChain n))
      (2 * (1 - Real.exp (-1 / 2))) := by
  convert revToLeft_randomOrder_compRatio using 1
  funext n
  rw [expectedOnlineChainCard_revToLeftOnlineAlg (canonicalSimpleChain n),
    expectedChainCard_revToLeft (isSimpleChain_canonicalSimpleChain n),
    expectedRandomOrderCard_revToLeft n]

/-- Uniform online-model random-order competitive ratio `2 * (1 - Real.exp (-1 / 2))` across all
unit-length simple chains (`thm:rtol`, `arxivmain.tex:159-162, 407-413`). -/
theorem revToLeftOnlineAlg_randomOrder_compRatio_uniform :
    (∃ b : ℝ, ∀ (n : ℕ) (l : Fin n → ℝ), IsSimpleChain l →
      expectedOnlineChainCard revToLeftOnlineAlg l ≥
        2 * (1 - Real.exp (-1 / 2)) * ((pathGraph n).indepNum : ℝ) - b) ∧
      ∀ ρ' : ℝ, 2 * (1 - Real.exp (-1 / 2)) < ρ' →
        ¬ (∃ b : ℝ, ∀ (n : ℕ) (l : Fin n → ℝ), IsSimpleChain l →
          expectedOnlineChainCard revToLeftOnlineAlg l ≥
            ρ' * ((pathGraph n).indepNum : ℝ) - b) := by
  simpa only [expectedOnlineChainCard_revToLeftOnlineAlg] using
    revToLeft_randomOrder_compRatio_uniform

end

end Papers.arxiv_2608_10376
