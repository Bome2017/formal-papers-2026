module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "de la Vallée Poussin
   Means of Walsh-Fourier Expansions", arXiv:2605.05135, https://arxiv.org/abs/2605.05135.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Notation
public import Mathlib.Order.SetNotation

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Window Sequences and Dyadic Ratio Dichotomy for Walsh de la Vallée Poussin Means

Formalization of nondecreasing window sequences `λ = {λ_n}_{n ≥ 1}` with `1 ≤ λ_n ≤ n`, the sharp
ratio dichotomy between `n = O(λ_n)` and `⨆ n ≥ 1, n / λ_n = ∞`, recursive extraction of
`2γ`-separated dyadic block indices in the divergence regime, and canonical window benchmarks for
Ushangi Goginava, *"de la Vallée Poussin Means of Walsh-Fourier Expansions"* (arXiv:2605.05135).

## Main declarations

* `Papers.arxiv_2605_05135.IsWalshWindowSeq`,
  `Papers.arxiv_2605_05135.IsWalshWindowSeq.iSup_div_eq_top_iff_forall_gt`,
  `Papers.arxiv_2605_05135.IsWalshWindowSeq.iSup_div_eq_top_iff_not_isBigO`,
  `Papers.arxiv_2605_05135.tendsto_atTop_of_natCast_isBigO`,
  `Papers.arxiv_2605_05135.IsWalshWindowSeq.exists_pos_eventually_le_mul_of_isBigO`:
  window-sequence axioms (`\eqref{eq:lambda-basic}`) and the sharp dichotomy between
  `n = O(λ_n)` (`\eqref{eq:LT-good}`) and `⨆ n ≥ 1, n / λ_n = ∞` (`\eqref{eq:LT-bad}`).
* `Papers.arxiv_2605_05135.IsWalshWindowSeq.exists_divergentWindowIndices`,
  `Papers.arxiv_2605_05135.natLog_lt_sub_two_mul_of_sep`,
  `Papers.arxiv_2605_05135.add_one_le_natLog_sub_of_sep`: recursive extraction of
  `2γ`-separated dyadic indices `N_a` with `λ_{N_a} < 2^{m_a - 2γ_a}` (`\eqref{eq:Na-choice}`,
  `\eqref{eq:ma-separation}`, `\eqref{eq:lambda-small}`).
* `Papers.arxiv_2605_05135.isWalshWindowSeq_id`,
  `Papers.arxiv_2605_05135.isBigO_id_walshWindowSeq`,
  `Papers.arxiv_2605_05135.isWalshWindowSeq_divTwo`,
  `Papers.arxiv_2605_05135.isBigO_divTwo_walshWindowSeq`,
  `Papers.arxiv_2605_05135.isWalshWindowSeq_natSqrt`,
  `Papers.arxiv_2605_05135.tendsto_natSqrt_atTop`,
  `Papers.arxiv_2605_05135.iSup_div_natSqrt_eq_top`,
  `Papers.arxiv_2605_05135.not_isWalshWindowSeq_zero`: concrete window-sequence benchmarks.

## Source correspondence

Corresponds to `walshVP.tex`:
* `\eqref{eq:lambda-basic}` (lines 95–99), `\eqref{eq:LT-good}` (lines 128–130),
  `\eqref{eq:LT-bad}` (lines 146–148), and lines 408–424:
  `IsWalshWindowSeq`, `IsWalshWindowSeq.iSup_div_eq_top_iff_forall_gt`,
  `IsWalshWindowSeq.iSup_div_eq_top_iff_not_isBigO`, `tendsto_atTop_of_natCast_isBigO`,
  `IsWalshWindowSeq.exists_pos_eventually_le_mul_of_isBigO`.
* `\eqref{eq:Na-choice}`, `\eqref{eq:ma-separation}`, `\eqref{eq:lambda-small}` (lines 498–514):
  `IsWalshWindowSeq.exists_divergentWindowIndices`, `natLog_lt_sub_two_mul_of_sep`,
  `add_one_le_natLog_sub_of_sep`.

## Formalization Notes

None.
-/

public noncomputable section

open Asymptotics Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_05135

section WindowSequences

/-- A sequence `lam : ℕ → ℕ` is a Walsh de la Vallée Poussin window sequence if it is
nondecreasing on `{n : ℕ | 1 ≤ n}` and satisfies `1 ≤ lam n ≤ n` for every `n ≥ 1`. -/
def IsWalshWindowSeq (lam : ℕ → ℕ) : Prop :=
  MonotoneOn lam (Set.Ici 1) ∧ ∀ n, 1 ≤ n → 1 ≤ lam n ∧ lam n ≤ n
theorem isWalshWindowSeq_def (lam : ℕ → ℕ) :
    IsWalshWindowSeq lam = (MonotoneOn lam (Set.Ici 1) ∧ ∀ n, 1 ≤ n → 1 ≤ lam n ∧ lam n ≤ n) :=
  (rfl)
@[simp, grind =] theorem isWalshWindowSeq_iff {lam : ℕ → ℕ} :
    IsWalshWindowSeq lam ↔ MonotoneOn lam (Set.Ici 1) ∧ ∀ n, 1 ≤ n → 1 ≤ lam n ∧ lam n ≤ n :=
  Iff.rfl
/-- Every Walsh window sequence is nondecreasing on `Set.Ici 1`. -/
theorem IsWalshWindowSeq.monotoneOn {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam) :
    MonotoneOn lam (Set.Ici 1) := hlam.1
/-- Pointwise monotonicity of a Walsh window sequence for `1 ≤ m ≤ n`. -/
theorem IsWalshWindowSeq.mono {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : lam m ≤ lam n := hlam.1 hm (hm.trans hmn) hmn
/-- Lower bound `1 ≤ lam n` for `1 ≤ n`. -/
theorem IsWalshWindowSeq.one_le {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam) {n : ℕ}
    (hn : 1 ≤ n) : 1 ≤ lam n := (hlam.2 n hn).1
/-- Upper bound `lam n ≤ n` for `1 ≤ n`. -/
theorem IsWalshWindowSeq.le_self {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam) {n : ℕ}
    (hn : 1 ≤ n) : lam n ≤ n := (hlam.2 n hn).2
/-- Strict positivity `0 < lam n` for `1 ≤ n`. -/
theorem IsWalshWindowSeq.pos {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam) {n : ℕ}
    (hn : 1 ≤ n) : 0 < lam n := hlam.one_le hn

private lemma ofReal_div_natCast_eq {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam) {n : ℕ}
    (hn : 1 ≤ n) :
    ENNReal.ofReal ((n : ℝ) / (lam n : ℝ)) = (n : ℝ≥0∞) / (lam n : ℝ≥0∞) := by
  have hpos : (0 : ℝ) < (lam n : ℝ) := Nat.cast_pos.2 (hlam.pos hn)
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- For a Walsh window sequence `lam`, the extended supremum `⨆ n ≥ 1, n / lam n` is `∞` if and
only if the real ratios `(n : ℝ) / (lam n : ℝ)` exceed every real threshold on `Set.Ici 1`. -/
theorem IsWalshWindowSeq.iSup_div_eq_top_iff_forall_gt {lam : ℕ → ℕ}
    (hlam : IsWalshWindowSeq lam) :
    (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞ ↔
      ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧ M < (n : ℝ) / (lam n : ℝ) := by
  constructor
  · intro hsup M
    let r : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
    have hlt : (r : ℝ≥0∞) < ⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞)) :=
      hsup ▸ ENNReal.coe_lt_top
    obtain ⟨n, hn, hnr⟩ := lt_biSup_iff.1 hlt
    have hn1 : 1 ≤ n := mem_Ici.1 hn
    rw [← ofReal_div_natCast_eq hlam hn1, ← ENNReal.ofReal_coe_nnreal] at hnr
    have hreal : (r : ℝ) < (n : ℝ) / (lam n : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos (Nat.cast_pos.2 hn1)
        (Nat.cast_pos.2 (hlam.pos hn1)))).1 hnr
    exact ⟨n, hn1, (le_max_left M 0).trans_lt hreal⟩
  · intro hgt
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨n, hn, hnr⟩ := hgt (r : ℝ)
    have hle : (r : ℝ≥0∞) ≤ (n : ℝ≥0∞) / (lam n : ℝ≥0∞) := by
      rw [← ofReal_div_natCast_eq hlam hn, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hnr.le
    exact hle.trans (le_biSup (fun m : ℕ ↦ (m : ℝ≥0∞) / (lam m : ℝ≥0∞)) (mem_Ici.2 hn))

/-- Sharp dichotomy between the convergence condition `n = O(lam n)` and the divergence condition
`⨆ n ≥ 1, n / lam n = ∞` for any Walsh window sequence `lam`. -/
theorem IsWalshWindowSeq.iSup_div_eq_top_iff_not_isBigO {lam : ℕ → ℕ}
    (hlam : IsWalshWindowSeq lam) :
    (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞ ↔
      ¬ ((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (lam n : ℝ))) := by
  rw [hlam.iSup_div_eq_top_iff_forall_gt]
  constructor
  · intro hgt hO
    obtain ⟨C, hC⟩ := hO.bound
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
    obtain ⟨n, hn1, hnM⟩ := hgt (max C (N₀ : ℝ))
    have hlam_pos : (0 : ℝ) < (lam n : ℝ) := Nat.cast_pos.2 (hlam.pos hn1)
    rcases le_or_gt N₀ n with hNn | hNn
    · have hb := hN₀ n hNn
      simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
      linarith [(div_le_iff₀ hlam_pos).2 hb, le_max_left C (N₀ : ℝ)]
    · have h1 : (1 : ℝ) ≤ (lam n : ℝ) := by exact_mod_cast hlam.one_le hn1
      have hle : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hNn.le
      linarith [(div_le_self (Nat.cast_nonneg n) h1).trans hle, le_max_right C (N₀ : ℝ)]
  · intro hnotO
    by_contra! hle
    obtain ⟨M, hM⟩ := hle
    refine hnotO (IsBigO.of_bound (max M 0) (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩))
    have hlam_pos : (0 : ℝ) < (lam n : ℝ) := Nat.cast_pos.2 (hlam.pos hn)
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact ((div_le_iff₀ hlam_pos).1 (hM n hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (Nat.cast_nonneg _))

/-- If `n = O(lam n)` as `n → ∞`, then `lam n → ∞` as `n → ∞`. -/
theorem tendsto_atTop_of_natCast_isBigO {lam : ℕ → ℕ}
    (hO : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (lam n : ℝ))) :
    Tendsto lam Filter.atTop Filter.atTop := by
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC.bound
  refine Filter.tendsto_atTop.2 fun B ↦ eventually_atTop.2 ⟨max N₀ ⌈C * (B : ℝ)⌉₊, fun n hn ↦ ?_⟩
  have hb := hN₀ n ((le_max_left _ _).trans hn)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  have hCB : C * (B : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N₀ ⌈C * (B : ℝ)⌉₊).trans hn)
  exact_mod_cast le_of_mul_le_mul_left (hCB.trans hb) hC_pos

/-- If `lam` is a Walsh window sequence satisfying `n = O(lam n)`, then there exist `C > 0` and
`n₀ ≥ 1` such that `(n : ℝ) ≤ C * (lam n + 1)` for all `n ≥ n₀`. -/
theorem IsWalshWindowSeq.exists_pos_eventually_le_mul_of_isBigO {lam : ℕ → ℕ}
    (hlam : IsWalshWindowSeq lam)
    (hO : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (lam n : ℝ))) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ≤ C * ((lam n : ℝ) + 1) := by
  have hnot_top : (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) ≠ ∞ :=
    fun h ↦ hlam.iSup_div_eq_top_iff_not_isBigO.1 h hO
  have hnot_gt := mt hlam.iSup_div_eq_top_iff_forall_gt.2 hnot_top
  push Not at hnot_gt
  obtain ⟨M, hM⟩ := hnot_gt
  refine ⟨max M 1, 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), le_rfl, fun n hn ↦ ?_⟩
  have h1 : (n : ℝ) ≤ M * (lam n : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.2 (hlam.pos hn))).1 (hM n hn)
  have h2 : M * (lam n : ℝ) ≤ max M 1 * (lam n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left M 1) (Nat.cast_nonneg _)
  linarith [zero_le_one.trans (le_max_right M 1)]

private lemma exists_ge_and_ratio_gt {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam)
    (hsup : (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞) (B : ℕ) (M : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ B ≤ n ∧ M < (n : ℝ) / (lam n : ℝ) := by
  obtain ⟨n, hn1, hgt⟩ := hlam.iSup_div_eq_top_iff_forall_gt.1 hsup (max M (B : ℝ))
  have h1 : (1 : ℝ) ≤ (lam n : ℝ) := by exact_mod_cast hlam.one_le hn1
  have hBn : (B : ℝ) < (n : ℝ) :=
    (le_max_right M (B : ℝ)).trans_lt (hgt.trans_le (div_le_self (Nat.cast_nonneg n) h1))
  exact ⟨n, hn1, (by exact_mod_cast hBn.le), (le_max_left M (B : ℝ)).trans_lt hgt⟩

/-- When `⨆ n ≥ 1, n / lam n = ∞` and `γ : ℕ → ℕ` satisfies `1 ≤ γ a`, one can extract a strictly
increasing sequence `N : ℕ → ℕ` of positive integers whose binary logarithms `Nat.log 2 (N a)` are
`2 * γ`-separated and satisfy `(N a : ℝ) / (lam (N a) : ℝ) > 2 ^ (2 * γ a + 1)` together with
`lam (N a) < 2 ^ (Nat.log 2 (N a) - 2 * γ a)`. -/
theorem IsWalshWindowSeq.exists_divergentWindowIndices {lam : ℕ → ℕ}
    (hlam : IsWalshWindowSeq lam)
    (hsup : (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞)
    {γ : ℕ → ℕ} (hγ : ∀ a, 1 ≤ γ a) :
    ∃ N : ℕ → ℕ,
      StrictMono N ∧
      (∀ a, 1 ≤ N a) ∧
      (∀ a : ℕ, (2 : ℝ) ^ (2 * γ a + 1) < (N a : ℝ) / (lam (N a) : ℝ)) ∧
      (∀ a, 2 * γ a < Nat.log 2 (N a)) ∧
      (∀ a, Nat.log 2 (N a) + 2 * γ (a + 1) < Nat.log 2 (N (a + 1))) ∧
      (∀ a, lam (N a) < 2 ^ (Nat.log 2 (N a) - 2 * γ a)) := by
  set N : ℕ → ℕ := fun a ↦ Nat.rec
    (Classical.choose (exists_ge_and_ratio_gt hlam hsup 1 ((2 : ℝ) ^ (2 * γ 0 + 1))))
    (fun k prev ↦ Classical.choose (exists_ge_and_ratio_gt hlam hsup
      (2 ^ (Nat.log 2 prev + 2 * γ (k + 1) + 1)) ((2 : ℝ) ^ (2 * γ (k + 1) + 1)))) a
  have h0 : 1 ≤ N 0 ∧ 1 ≤ N 0 ∧ (2 : ℝ) ^ (2 * γ 0 + 1) < ((N 0) : ℝ) / ((lam (N 0)) : ℝ) :=
    Classical.choose_spec (exists_ge_and_ratio_gt hlam hsup 1 ((2 : ℝ) ^ (2 * γ 0 + 1)))
  have hstep : ∀ k, 1 ≤ N (k + 1) ∧
      2 ^ (Nat.log 2 (N k) + 2 * γ (k + 1) + 1) ≤ N (k + 1) ∧
      (2 : ℝ) ^ (2 * γ (k + 1) + 1) < ((N (k + 1)) : ℝ) / ((lam (N (k + 1))) : ℝ) := fun k ↦
    Classical.choose_spec (exists_ge_and_ratio_gt hlam hsup
      (2 ^ (Nat.log 2 (N k) + 2 * γ (k + 1) + 1)) ((2 : ℝ) ^ (2 * γ (k + 1) + 1)))
  have hN_one : ∀ a, 1 ≤ N a := fun a ↦ by
    cases a with | zero => exact h0.1 | succ k => exact (hstep k).1
  have hN_rat : ∀ a : ℕ, (2 : ℝ) ^ (2 * γ a + 1) < ((N a) : ℝ) / ((lam (N a)) : ℝ) := fun a ↦ by
    cases a with | zero => exact h0.2.2 | succ k => exact (hstep k).2.2
  have hN_pow : ∀ a, 2 ^ (2 * γ a + 1) < N a := fun a ↦ by
    have h1 : (1 : ℝ) ≤ (lam (N a) : ℝ) := by exact_mod_cast hlam.one_le (hN_one a)
    have hlt : ((2 ^ (2 * γ a + 1) : ℕ) : ℝ) < (N a : ℝ) := by
      push_cast; exact (hN_rat a).trans_le (div_le_self (Nat.cast_nonneg _) h1)
    exact_mod_cast hlt
  have hN_log : ∀ a, 2 * γ a < Nat.log 2 (N a) := fun a ↦
    Nat.lt_of_succ_le (Nat.le_log_of_pow_le one_lt_two (hN_pow a).le)
  have hN_sep : ∀ a, Nat.log 2 (N a) + 2 * γ (a + 1) < Nat.log 2 (N (a + 1)) := fun a ↦
    Nat.lt_of_succ_le (Nat.le_log_of_pow_le one_lt_two (hstep a).2.1)
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun a ↦
    (Nat.lt_pow_succ_log_self one_lt_two (N a)).trans_le
      ((Nat.pow_le_pow_right (by norm_num) (by have := hγ (a + 1); omega)).trans (hstep a).2.1)
  have hN_lam : ∀ a, lam (N a) < 2 ^ (Nat.log 2 (N a) - 2 * γ a) := fun a ↦ by
    have hpos : (0 : ℝ) < (lam (N a) : ℝ) := Nat.cast_pos.2 (hlam.pos (hN_one a))
    have hmul : (lam (N a) : ℝ) * (2 : ℝ) ^ (2 * γ a + 1) < (N a : ℝ) := by
      linarith [(lt_div_iff₀ hpos).1 (hN_rat a)]
    have hup : (N a : ℝ) < (2 : ℝ) ^ (Nat.log 2 (N a) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two (N a)
    have hpow_eq : (2 : ℝ) ^ (Nat.log 2 (N a) + 1) =
        (2 : ℝ) ^ (Nat.log 2 (N a) - 2 * γ a) * (2 : ℝ) ^ (2 * γ a + 1) := by
      rw [← pow_add]; congr 1; have := hN_log a; omega
    have hlt_real : (lam (N a) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (N a) - 2 * γ a) :=
      lt_of_mul_lt_mul_right (hmul.trans (hup.trans_eq hpow_eq)) (by positivity)
    exact_mod_cast hlt_real
  exact ⟨N, hN_mono, hN_one, hN_rat, hN_log, hN_sep, hN_lam⟩

/-- Transitive separation of binary logarithms: if
`Nat.log 2 (N a) + 2 * γ (a + 1) < Nat.log 2 (N (a + 1))` for every `a`, then
`Nat.log 2 (N a) < Nat.log 2 (N k) - 2 * γ k` whenever `a < k`. -/
theorem natLog_lt_sub_two_mul_of_sep {N γ : ℕ → ℕ}
    (hsep : ∀ a, Nat.log 2 (N a) + 2 * γ (a + 1) < Nat.log 2 (N (a + 1)))
    {a k : ℕ} (hak : a < k) :
    Nat.log 2 (N a) < Nat.log 2 (N k) - 2 * γ k := by
  have hmono : Monotone (fun j ↦ Nat.log 2 (N j)) :=
    monotone_nat_of_le_succ fun j ↦ (Nat.le_add_right _ _).trans (hsep j).le
  have hle : Nat.log 2 (N a) ≤ Nat.log 2 (N (k - 1)) := hmono (Nat.le_sub_one_of_lt hak)
  have hlast := hsep (k - 1)
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt hak)] at hlast
  omega

/-- Linear growth lower bound `a + 1 ≤ Nat.log 2 (N a) - γ a` from initial positivity
`2 * γ 0 < Nat.log 2 (N 0)` and step separation. -/
theorem add_one_le_natLog_sub_of_sep {N γ : ℕ → ℕ} (hγ : ∀ a, 1 ≤ γ a)
    (h0 : 2 * γ 0 < Nat.log 2 (N 0))
    (hsep : ∀ a, Nat.log 2 (N a) + 2 * γ (a + 1) < Nat.log 2 (N (a + 1))) (a : ℕ) :
    a + 1 ≤ Nat.log 2 (N a) - γ a := by
  have hbase : ∀ j, j + 1 ≤ Nat.log 2 (N j) := fun j ↦ by
    induction j with
    | zero => have := hγ 0; omega
    | succ j ih => have := hsep j; have := hγ (j + 1); omega
  cases a with
  | zero => have := hγ 0; omega
  | succ k => have := hbase k; have := hsep k; have := hγ (k + 1); omega

/-- The identity sequence `id` (full Cesàro/Fejér window `λ_n = n`) is a Walsh window sequence. -/
theorem isWalshWindowSeq_id : IsWalshWindowSeq id :=
  ⟨fun _ _ _ _ h ↦ h, fun _ hn ↦ ⟨hn, le_rfl⟩⟩
/-- The identity window `λ_n = n` satisfies `n = O(λ_n)` as `n → ∞`. -/
theorem isBigO_id_walshWindowSeq :
    (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ ((id n : ℕ) : ℝ)) :=
  isBigO_refl _ _
/-- The classical dyadic de la Vallée Poussin half-window `n ↦ (n + 1) / 2` is a Walsh window
sequence. -/
theorem isWalshWindowSeq_divTwo : IsWalshWindowSeq (fun n ↦ (n + 1) / 2) :=
  ⟨fun _ _ _ _ h ↦ by dsimp only; omega,
    fun _ hn ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
/-- The half-window `n ↦ (n + 1) / 2` satisfies `n = O((n + 1) / 2)` as `n → ∞`. -/
theorem isBigO_divTwo_walshWindowSeq :
    (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 2 (eventually_atTop.2 ⟨1, fun n _ ↦ ?_⟩)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
/-- The integer square-root sequence `Nat.sqrt` is a Walsh window sequence. -/
theorem isWalshWindowSeq_natSqrt : IsWalshWindowSeq Nat.sqrt :=
  ⟨fun _ _ _ _ h ↦ Nat.sqrt_le_sqrt h,
    fun n hn ↦ ⟨by simpa using Nat.sqrt_le_sqrt hn, Nat.sqrt_le_self n⟩⟩
/-- The integer square-root window `Nat.sqrt n` tends to `∞` as `n → ∞`. -/
theorem tendsto_natSqrt_atTop : Tendsto Nat.sqrt Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.2 fun B ↦ eventually_atTop.2 ⟨B * B, fun _ hn ↦ by
    simpa [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hn⟩
/-- The integer square-root window `Nat.sqrt` enters the unbounded-ratio divergence regime
`⨆ n ≥ 1, n / Nat.sqrt n = ∞`. -/
theorem iSup_div_natSqrt_eq_top :
    (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (Nat.sqrt n : ℝ≥0∞))) = ∞ := by
  rw [isWalshWindowSeq_natSqrt.iSup_div_eq_top_iff_forall_gt]
  intro M
  let k : ℕ := ⌈max M 0⌉₊ + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  refine ⟨k * k, Nat.mul_le_mul hk hk, ?_⟩
  rw [Nat.sqrt_eq, Nat.cast_mul, mul_div_cancel_right₀ _ hk_pos.ne']
  exact ((le_max_left M 0).trans (Nat.le_ceil _)).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
/-- Negative witness: the identically zero sequence fails `IsWalshWindowSeq`. -/
theorem not_isWalshWindowSeq_zero : ¬ IsWalshWindowSeq (fun _ ↦ 0) :=
  fun h ↦ Nat.not_succ_le_zero 0 (h.one_le le_rfl)

end WindowSequences

end Papers.arxiv_2605_05135
