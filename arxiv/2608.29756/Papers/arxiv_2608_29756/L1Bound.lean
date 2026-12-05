module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_29756.Existence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model-Independent `ℓ₁`-Norm Bound for PRHS Quasi-Probabilities

This file formalizes Appendix B (`main.tex:599-653`) of *Pathwise Random Hamiltonian Simulation*
(`arXiv:2608.29756`), establishing the trivial lower bound `‖q_M‖₁ ≥ 1`, the model-independent
upper bound `‖q_M‖₁ ≤ choose (2 * M - 1) M` (Theorem `thm:l1bound`), Stirling's asymptotic
`choose (2 * M - 1) M ~ 4^M / (2 √(π M))`, and the growth-rate ceiling `η ∈ [1, 16]`
(Corollary `cor:ceiling`).

## Main definitions

- `Papers.arxiv_2608_29756.qL1Norm`: the `ℓ₁`-norm `‖q_M‖₁ := ∑_{α : Fin M → ι} |q_M(α)|`
  (`main.tex:605`).

## Main results

- `Papers.arxiv_2608_29756.one_le_qL1Norm`: trivial floor `1 ≤ ‖q_M‖₁` (`eq:trivial_floor`).
- `Papers.arxiv_2608_29756.qL1Norm_eq_one_iff`: equality holds iff `q_M(α) ≥ 0` for all `α`.
- `Papers.arxiv_2608_29756.qL1Norm_of_unique`: single-term case `Γ = 1` saturates `‖q_M‖₁ = 1`.
- `Papers.arxiv_2608_29756.qL1Norm_le_choose`: Theorem `thm:l1bound` (`main.tex:616-623`).
- `Papers.arxiv_2608_29756.choose_two_mul_sub_one_isEquivalent`: Stirling asymptotic
  `choose (2 * M - 1) M ~ 4^M / (2 √(π M))` (`main.tex:649`).
- `Papers.arxiv_2608_29756.tendsto_choose_two_mul_sub_one_rpow`:
  `choose (2 * M - 1) M ^ (2 / (M - 1)) → 16` (`main.tex:649`).
- `Papers.arxiv_2608_29756.eta_mem_Icc_of_isEquivalent`,
  `Papers.arxiv_2608_29756.eta_mem_Icc_of_tendsto_root`: Corollary `cor:ceiling`
  (`main.tex:643-646`).
-/

namespace Papers.arxiv_2608_29756

open Asymptotics Filter Finset FormalNoncommSeries Real
open scoped BigOperators Topology

public section

/-! ### `ℓ₁`-Norm and Trivial Floor (`main.tex:604-612, 652`) -/

/-- The `ℓ₁`-norm `‖q_M‖₁ := ∑_{α ∈ Ω^M} |q_M(α)|` controlling the sampling overhead
(`main.tex:605`). -/
noncomputable def qL1Norm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (μ : ι → ℝ) : ℝ :=
  ∑ α : Fin M → ι, |qDist M μ α|

/-- Characterization of `qL1Norm` as a sum of absolute values. -/
theorem qL1Norm_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (μ : ι → ℝ) :
    qL1Norm M μ = ∑ α : Fin M → ι, |qDist M μ α| := by
  rfl

/-- Trivial floor `‖q_M‖₁ ≥ 1` (`main.tex:609`, Eq. `eq:trivial_floor`). -/
theorem one_le_qL1Norm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) {μ : ι → ℝ}
    (hμ_sum : ∑ γ : ι, μ γ = 1) :
    1 ≤ qL1Norm M μ := by
  rw [qL1Norm_eq_sum, ← sum_qDist_eq_one M hμ_sum]
  exact sum_le_sum fun α _ ↦ le_abs_self _

/-- Equality `‖q_M‖₁ = 1` holds iff `q_M(α) ≥ 0` for every word `α` (`main.tex:612`). -/
theorem qL1Norm_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) {μ : ι → ℝ}
    (hμ_sum : ∑ γ : ι, μ γ = 1) :
    qL1Norm M μ = 1 ↔ ∀ α : Fin M → ι, 0 ≤ qDist M μ α := by
  rw [qL1Norm_eq_sum]
  constructor
  · intro heq α
    have hdiff : ∑ β : Fin M → ι, (|qDist M μ β| - qDist M μ β) = 0 := by
      rw [sum_sub_distrib, heq, sum_qDist_eq_one M hμ_sum, sub_self]
    have hterm : |qDist M μ α| - qDist M μ α = 0 :=
      (sum_eq_zero_iff_of_nonneg fun β _ ↦ sub_nonneg.mpr (le_abs_self _)).mp hdiff α (mem_univ α)
    exact abs_eq_self.mp (sub_eq_zero.mp hterm)
  · intro hnonneg
    calc
      ∑ α : Fin M → ι, |qDist M μ α|
        = ∑ α : Fin M → ι, qDist M μ α := sum_congr rfl fun α _ ↦ abs_of_nonneg (hnonneg α)
      _ = 1 := sum_qDist_eq_one M hμ_sum

/-- Degenerate single-generator case (`Γ = 1`, `main.tex:652`): `‖q_M‖₁ = 1` identically. -/
theorem qL1Norm_of_unique {ι : Type*} [Unique ι] [DecidableEq ι] (M : ℕ) {μ : ι → ℝ}
    (hμ_sum : ∑ γ : ι, μ γ = 1) :
    qL1Norm M μ = 1 := by
  rw [qL1Norm_eq_sum, Fintype.sum_unique]
  have h1 := sum_qDist_eq_one M hμ_sum
  rw [Fintype.sum_unique] at h1
  rw [h1, abs_one]

/-! ### Theorem 3 (`thm:l1bound`, `main.tex:616-639`) -/

/-- Exact total mass of the unsigned upper-bound distribution `qDistAbs` (`main.tex:636`):
`∑_{α ∈ Ω^M} q̂_M(α) = choose (2 * M - 1) M` for `M ≥ 1` and `∑_γ μ_γ = 1`. -/
theorem sum_qDistAbs_eq_choose {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 1 ≤ M)
    {μ : ι → ℝ} (hμ_sum : ∑ γ : ι, μ γ = 1) :
    ∑ α : Fin M → ι, qDistAbs M μ α = (Nat.choose (2 * M - 1) M : ℝ) := by
  let X : ι → PowerSeries ℝ := fun γ ↦ μ γ • negLogOneSubSeries
  have hX_pow : ∀ γ b c, PowerSeries.coeff c ((X γ) ^ b) =
      (μ γ ^ b * ((b.factorial : ℝ) * (Nat.stirlingFirst c b : ℝ) / (c.factorial : ℝ))) •
        (1 : ℝ) := by
    intro γ b c
    simp only [X, smul_pow, map_smul, coeff_negLogOneSubSeries_pow, smul_eq_mul, mul_one]
  have hS_lt : ∀ c b, c < b → (Nat.stirlingFirst c b : ℝ) = 0 := by
    intro c b hcb
    have hs := signedStirlingFirst_eq_zero_of_lt hcb
    have habs := abs_signedStirlingFirst c b
    rw [hs] at habs
    simp only [Int.cast_zero, abs_zero] at habs
    exact_mod_cast habs.symm
  have hexp := coeff_expPS_sum_eq_sum_runs M μ X (fun _ _ ↦ (1 : ℝ))
    (fun c b ↦ (Nat.stirlingFirst c b : ℝ)) hS_lt hX_pow
  -- Simplify LHS to `[y^M] exp(-M ln(1 - y)) = choose (2M - 1) M`
  have hsumX : ∑ γ : ι, X γ = negLogOneSubSeries := by
    simp only [X, ← sum_smul, hμ_sum, one_smul]
  have hLHS : PowerSeries.coeff M (expPS ((M : ℝ) • ∑ γ : ι, X γ)) =
      (Nat.choose (2 * M - 1) M : ℝ) := by
    rw [hsumX, coeff_expPS]
    have hterm : ∑ n ∈ range (M + 1),
        (1 / (n.factorial : ℝ)) • PowerSeries.coeff M (((M : ℝ) • negLogOneSubSeries) ^ n) =
        ∑ n ∈ range (M + 1),
          ((M : ℝ) ^ n / (n.factorial : ℝ)) * PowerSeries.coeff M (negLogOneSubSeries ^ n) := by
      refine sum_congr rfl fun n _ ↦ ?_
      rw [smul_pow, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hterm, coeff_exp_negLogOneSubSeries M hM M, show M + M - 1 = 2 * M - 1 by omega]
  -- Simplify RHS to `∑_α qDistAbs M μ α`
  have hRHS :
      (∑ α : Fin M → ι,
        (∑ b ∈ Fintype.piFinset (fun l : Fin (runDecompFn α).length ↦
            Icc 1 ((runDecompFn α).get l).2),
          let n := ∑ l : Fin (runDecompFn α).length, b l
          ((M : ℝ) ^ n / (n.factorial : ℝ)) *
            ∏ l : Fin (runDecompFn α).length,
              μ ((runDecompFn α).get l).1 ^ (b l) *
                (((b l).factorial : ℝ) * (Nat.stirlingFirst ((runDecompFn α).get l).2 (b l) : ℝ) /
                  (((runDecompFn α).get l).2.factorial : ℝ))) •
        (((runDecompFn α).reverse.map fun _ ↦ (1 : ℝ)).prod)) =
      ∑ α : Fin M → ι, qDistAbs M μ α := by
    refine sum_congr rfl fun α _ ↦ ?_
    have hprod1 : (((runDecompFn α).reverse.map fun _ ↦ (1 : ℝ)).prod) = 1 :=
      List.prod_eq_one fun x hx ↦ by
        rw [List.mem_map] at hx
        obtain ⟨_, _, rfl⟩ := hx
        rfl
    rw [hprod1, smul_eq_mul, mul_one, qDistAbs_eq_qWeightAbsOfRuns, qWeightAbsOfRuns_eq_sum]
  rw [hLHS, hRHS] at hexp
  exact hexp.symm

/-- **Theorem 3 (`thm:l1bound`, `main.tex:616-623`)**: For every `M ≥ 1`, every generator set `ι`,
and every normalized nonnegative weight distribution `μ`,
`‖q_M‖₁ ≤ choose (2 * M - 1) M`. -/
theorem qL1Norm_le_choose {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 1 ≤ M)
    {μ : ι → ℝ} (hμ_nonneg : ∀ γ, 0 ≤ μ γ) (hμ_sum : ∑ γ : ι, μ γ = 1) :
    qL1Norm M μ ≤ (Nat.choose (2 * M - 1) M : ℝ) := by
  rw [qL1Norm_eq_sum, ← sum_qDistAbs_eq_choose M hM hμ_sum]
  exact sum_le_sum fun α _ ↦ abs_qDist_le M hμ_nonneg α

/-! ### Stirling Asymptotic and Corollary 3.1 (`cor:ceiling`, `main.tex:643-650`) -/

/-- Exact binomial identity `2 * choose (2 * M - 1) M = choose (2 * M) M` for `M ≥ 1`
(`main.tex:649`). -/
theorem two_mul_choose_two_mul_sub_one (M : ℕ) (hM : 1 ≤ M) :
    2 * Nat.choose (2 * M - 1) M = Nat.choose (2 * M) M := by
  have h1 := Nat.add_one_mul_choose_eq (2 * M - 1) (M - 1)
  have h2m : 2 * M - 1 + 1 = 2 * M := by omega
  have hm : M - 1 + 1 = M := by omega
  rw [h2m, hm] at h1
  have hsymm : Nat.choose (2 * M - 1) (M - 1) = Nat.choose (2 * M - 1) M := by
    have h := Nat.choose_symm (show M - 1 ≤ 2 * M - 1 by omega)
    have hsub : 2 * M - 1 - (M - 1) = M := by omega
    rw [hsub] at h
    exact h.symm
  rw [hsymm] at h1
  have hmul : (2 * Nat.choose (2 * M - 1) M) * M = Nat.choose (2 * M) M * M := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- Stirling asymptotic `choose (2 * M - 1) M ~ 4^M / (2 √(π M))` as `M → ∞` (`main.tex:649`). -/
theorem choose_two_mul_sub_one_isEquivalent :
    (fun M : ℕ ↦ (Nat.choose (2 * M - 1) M : ℝ)) ~[atTop]
      fun M : ℕ ↦ (4 : ℝ) ^ M / (2 * Real.sqrt (Real.pi * (M : ℝ))) := by
  rw [isEquivalent_iff_tendsto_one]
  · have hratio : ∀ᶠ M : ℕ in atTop,
        (Nat.choose (2 * M - 1) M : ℝ) / ((4 : ℝ) ^ M / (2 * Real.sqrt (Real.pi * (M : ℝ)))) =
        Stirling.stirlingSeq (2 * M) / (Stirling.stirlingSeq M) ^ 2 * Real.sqrt Real.pi := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hch_half : (Nat.choose (2 * M - 1) M : ℝ) = (Nat.choose (2 * M) M : ℝ) / 2 := by
        have h : (2 : ℝ) * (Nat.choose (2 * M - 1) M : ℝ) = (Nat.choose (2 * M) M : ℝ) := by
          exact_mod_cast two_mul_choose_two_mul_sub_one M hM
        linarith
      have hch_fac : (Nat.choose (2 * M) M : ℝ) =
          ((2 * M).factorial : ℝ) / ((M.factorial : ℝ) ^ 2) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
        have hsub : 2 * M - M = M := by omega
        rw [hsub] at h
        have hR : (Nat.choose (2 * M) M : ℝ) * (M.factorial : ℝ) * (M.factorial : ℝ) =
            ((2 * M).factorial : ℝ) := by exact_mod_cast h
        have hfac0 : (M.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        linarith
      have hst2 : ((2 * M).factorial : ℝ) =
          Stirling.stirlingSeq (2 * M) * Real.sqrt (2 * (2 * (M : ℝ))) *
            ((2 * (M : ℝ)) / Real.exp 1) ^ (2 * M) := by
        rw [Stirling.stirlingSeq]
        have hne1 : Real.sqrt (2 * (2 * (M : ℝ))) ≠ 0 := by positivity
        have hne2 : ((2 * (M : ℝ)) / Real.exp 1) ^ (2 * M) ≠ 0 := by positivity
        push_cast
        field_simp
      have hst1 : (M.factorial : ℝ) =
          Stirling.stirlingSeq M * Real.sqrt (2 * (M : ℝ)) * ((M : ℝ) / Real.exp 1) ^ M := by
        rw [Stirling.stirlingSeq]
        have hne1 : Real.sqrt (2 * (M : ℝ)) ≠ 0 := by positivity
        have hne2 : ((M : ℝ) / Real.exp 1) ^ M ≠ 0 := by positivity
        field_simp
      have hpow2 : ((2 * (M : ℝ)) / Real.exp 1) ^ (2 * M) =
          (4 : ℝ) ^ M * (((M : ℝ) / Real.exp 1) ^ M) ^ 2 := by
        rw [show (2 * (M : ℝ)) / Real.exp 1 = 2 * ((M : ℝ) / Real.exp 1) by ring,
          mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm (2 : ℕ) M, pow_mul]
      have hsqrt_rel : Real.sqrt (2 * (2 * (M : ℝ))) = 2 * Real.sqrt (M : ℝ) := by
        rw [show 2 * (2 * (M : ℝ)) = 2 ^ 2 * (M : ℝ) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      have hsqrt_sq : (Real.sqrt (2 * (M : ℝ))) ^ 2 = 2 * (M : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hsqrt_pi : Real.sqrt (Real.pi * (M : ℝ)) = Real.sqrt Real.pi * Real.sqrt (M : ℝ) :=
        Real.sqrt_mul (le_of_lt Real.pi_pos) _
      rw [hch_half, hch_fac, hst2, hst1, hpow2, hsqrt_rel, hsqrt_pi]
      have hstM0 : Stirling.stirlingSeq M ≠ 0 := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0) with ⟨k, rfl⟩
        exact ne_of_gt (Stirling.stirlingSeq'_pos k)
      have hne_exp : ((M : ℝ) / Real.exp 1) ^ M ≠ 0 := by positivity
      have hne_s2m : Real.sqrt (2 * (M : ℝ)) ≠ 0 := by positivity
      have hne_sm : Real.sqrt (M : ℝ) ≠ 0 := by positivity
      have hne_spi : Real.sqrt Real.pi ≠ 0 := by positivity
      have hne_4 : (4 : ℝ) ^ M ≠ 0 := by positivity
      have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      field_simp
      rw [hsqrt_sq, Real.sq_sqrt (le_of_lt hMpos)]
      ring
    have h2M : Tendsto (fun M : ℕ ↦ Stirling.stirlingSeq (2 * M)) atTop (𝓝 (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
    have hlim : Tendsto (fun M : ℕ ↦
        Stirling.stirlingSeq (2 * M) / (Stirling.stirlingSeq M) ^ 2 * Real.sqrt Real.pi)
        atTop (𝓝 1) := by
      have hsq : Tendsto (fun M : ℕ ↦ (Stirling.stirlingSeq M) ^ 2) atTop
          (𝓝 ((Real.sqrt Real.pi) ^ 2)) :=
        Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
      have hdiv := (h2M.div hsq (by positivity)).mul_const (Real.sqrt Real.pi)
      have hone : Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 * Real.sqrt Real.pi = 1 := by
        have hne : Real.sqrt Real.pi ≠ 0 := by positivity
        field_simp
      rwa [hone] at hdiv
    exact hlim.congr' (hratio.mono fun _ h ↦ h.symm)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity

/-- Root limit `choose (2 * M - 1) M ^ (2 / (M - 1)) → 16` as `M → ∞` (`main.tex:649`). -/
theorem tendsto_choose_two_mul_sub_one_rpow :
    Tendsto (fun M : ℕ ↦ ((Nat.choose (2 * M - 1) M : ℝ)) ^ ((2 : ℝ) / ((M : ℝ) - 1)))
      atTop (𝓝 (16 : ℝ)) := by
  have heq := choose_two_mul_sub_one_isEquivalent
  have hratio : Tendsto (fun M : ℕ ↦
      (Nat.choose (2 * M - 1) M : ℝ) / ((4 : ℝ) ^ M / (2 * Real.sqrt (Real.pi * (M : ℝ)))))
      atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity)).mp heq
  have hlog_ratio : Tendsto (fun M : ℕ ↦
      Real.log ((Nat.choose (2 * M - 1) M : ℝ) /
        ((4 : ℝ) ^ M / (2 * Real.sqrt (Real.pi * (M : ℝ)))))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at h
    exact h
  -- Show `(2 / (M - 1)) * log (choose (2M - 1) M) → log 16`
  have hlog_lim : Tendsto (fun M : ℕ ↦
      ((2 : ℝ) / ((M : ℝ) - 1)) * Real.log (Nat.choose (2 * M - 1) M : ℝ))
      atTop (𝓝 (Real.log 16)) := by
    have hnat_atTop : Tendsto (fun M : ℕ ↦ (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hM1_atTop : Tendsto (fun M : ℕ ↦ (M : ℝ) - 1) atTop atTop :=
      hnat_atTop.atTop_add tendsto_const_nhds
    have h2_div : Tendsto (fun M : ℕ ↦ (2 : ℝ) / ((M : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hM1_atTop
    have hM_div : Tendsto (fun M : ℕ ↦ (2 : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) atTop (𝓝 2) := by
      have h1 : ∀ᶠ M : ℕ in atTop,
          (2 : ℝ) * (M : ℝ) / ((M : ℝ) - 1) = 2 + 2 / ((M : ℝ) - 1) := by
        filter_upwards [eventually_ge_atTop 2] with M hM
        have hne : (M : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          linarith
        field_simp
        ring
      have h2 : Tendsto (fun M : ℕ ↦ (2 : ℝ) + 2 / ((M : ℝ) - 1)) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add h2_div
      rw [add_zero] at h2
      exact h2.congr' (h1.mono fun _ h ↦ h.symm)
    have hlogM_div : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / ((M : ℝ) - 1)) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hnat_atTop
      refine h0.congr fun M ↦ ?_
      simp [sub_eq_add_neg]
    have hdecomp : ∀ᶠ M : ℕ in atTop,
        ((2 : ℝ) / ((M : ℝ) - 1)) * Real.log (Nat.choose (2 * M - 1) M : ℝ) =
        ((2 : ℝ) / ((M : ℝ) - 1)) *
          Real.log ((Nat.choose (2 * M - 1) M : ℝ) /
            ((4 : ℝ) ^ M / (2 * Real.sqrt (Real.pi * (M : ℝ))))) +
        ((2 : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * Real.log 4 -
        ((2 : ℝ) / ((M : ℝ) - 1)) * (Real.log 2 + (1 / 2) * Real.log Real.pi) -
        Real.log (M : ℝ) / ((M : ℝ) - 1) := by
      filter_upwards [eventually_ge_atTop 2] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hch_pos : (0 : ℝ) < (Nat.choose (2 * M - 1) M : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hden_pos : (0 : ℝ) < (4 : ℝ) ^ M / (2 * Real.sqrt (Real.pi * (M : ℝ))) := by positivity
      rw [Real.log_div (ne_of_gt hch_pos) (ne_of_gt hden_pos),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_mul (by norm_num) (by positivity),
        Real.log_sqrt (by positivity), Real.log_mul (ne_of_gt Real.pi_pos) (ne_of_gt hMpos)]
      ring
    have hlim_rhs : Tendsto (fun M : ℕ ↦
        ((2 : ℝ) / ((M : ℝ) - 1)) *
          Real.log ((Nat.choose (2 * M - 1) M : ℝ) /
            ((4 : ℝ) ^ M / (2 * Real.sqrt (Real.pi * (M : ℝ))))) +
        ((2 : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * Real.log 4 -
        ((2 : ℝ) / ((M : ℝ) - 1)) * (Real.log 2 + (1 / 2) * Real.log Real.pi) -
        Real.log (M : ℝ) / ((M : ℝ) - 1)) atTop (𝓝 (Real.log 16)) := by
      have ht1 := h2_div.mul hlog_ratio
      have ht2 := hM_div.mul_const (Real.log 4)
      have ht3 := h2_div.mul_const (Real.log 2 + (1 / 2) * Real.log Real.pi)
      have hall := ((ht1.add ht2).sub ht3).sub hlogM_div
      have hval : 0 * 0 + 2 * Real.log 4 - 0 * (Real.log 2 + (1 / 2) * Real.log Real.pi) - 0 =
          Real.log 16 := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      rwa [hval] at hall
    exact hlim_rhs.congr' (hdecomp.mono fun _ h ↦ h.symm)
  have hexp_lim : Tendsto (fun M : ℕ ↦
      Real.exp (((2 : ℝ) / ((M : ℝ) - 1)) * Real.log (Nat.choose (2 * M - 1) M : ℝ)))
      atTop (𝓝 16) := by
    have h := (Real.continuous_exp.tendsto _).comp hlog_lim
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 16)] at h
    exact h
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hch_pos : (0 : ℝ) < (Nat.choose (2 * M - 1) M : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Real.rpow_def_of_pos hch_pos, mul_comm]

/-- **Corollary 3.1 (`cor:ceiling`, root form, `main.tex:643-646`)**: if
`‖q_M‖₁ ^ (2 / (M - 1)) → η` as `M → ∞`, then `η ∈ [1, 16]`. -/
theorem eta_mem_Icc_of_tendsto_root {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → ℝ}
    (hμ_nonneg : ∀ γ, 0 ≤ μ γ) (hμ_sum : ∑ γ : ι, μ γ = 1) {η : ℝ}
    (hη : Tendsto (fun M : ℕ ↦ (qL1Norm M μ) ^ ((2 : ℝ) / ((M : ℝ) - 1))) atTop (𝓝 η)) :
    η ∈ Set.Icc (1 : ℝ) 16 := by
  constructor
  · refine ge_of_tendsto hη ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hge1 : (1 : ℝ) ≤ qL1Norm M μ := one_le_qL1Norm M hμ_sum
    have hexp : (0 : ℝ) ≤ (2 : ℝ) / ((M : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      exact div_nonneg (by norm_num) (by linarith)
    exact Real.one_le_rpow hge1 hexp
  · refine le_of_tendsto_of_tendsto hη tendsto_choose_two_mul_sub_one_rpow ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hnonneg : 0 ≤ qL1Norm M μ := le_trans zero_le_one (one_le_qL1Norm M hμ_sum)
    have hle : qL1Norm M μ ≤ (Nat.choose (2 * M - 1) M : ℝ) :=
      qL1Norm_le_choose M (by omega) hμ_nonneg hμ_sum
    have hexp : (0 : ℝ) ≤ (2 : ℝ) / ((M : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      exact div_nonneg (by norm_num) (by linarith)
    exact Real.rpow_le_rpow hnonneg hle hexp

/-- **Corollary 3.1 (`cor:ceiling`, asymptotic-equivalence form, `main.tex:643-646`)**:
if `‖q_M‖₁ ~ η ^ ((M - 1) / 2)` as `M → ∞` with `η > 0`, then `η ∈ [1, 16]`. -/
theorem eta_mem_Icc_of_isEquivalent {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → ℝ}
    (hμ_nonneg : ∀ γ, 0 ≤ μ γ) (hμ_sum : ∑ γ : ι, μ γ = 1) {η : ℝ} (hη_pos : 0 < η)
    (heq : (fun M : ℕ ↦ qL1Norm M μ) ~[atTop] fun M : ℕ ↦ η ^ (((M : ℝ) - 1) / 2)) :
    η ∈ Set.Icc (1 : ℝ) 16 := by
  refine eta_mem_Icc_of_tendsto_root hμ_nonneg hμ_sum ?_
  have hratio : Tendsto (fun M : ℕ ↦ qL1Norm M μ / η ^ (((M : ℝ) - 1) / 2)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦
      ne_of_gt (Real.rpow_pos_of_pos hη_pos _))).mp heq
  have hlog_ratio : Tendsto (fun M : ℕ ↦
      Real.log (qL1Norm M μ / η ^ (((M : ℝ) - 1) / 2))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at h
    exact h
  have h2_div : Tendsto (fun M : ℕ ↦ (2 : ℝ) / ((M : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlog_root : Tendsto (fun M : ℕ ↦
      ((2 : ℝ) / ((M : ℝ) - 1)) * Real.log (qL1Norm M μ)) atTop (𝓝 (Real.log η)) := by
    have hsum := (h2_div.mul hlog_ratio).add (tendsto_const_nhds (x := Real.log η))
    rw [mul_zero, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hq_pos : 0 < qL1Norm M μ := lt_of_lt_of_le zero_lt_one (one_le_qL1Norm M hμ_sum)
    have hM1 : (M : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt (Real.rpow_pos_of_pos hη_pos _)),
      Real.log_rpow hη_pos]
    field_simp
    ring
  have hexp_lim : Tendsto (fun M : ℕ ↦
      Real.exp (((2 : ℝ) / ((M : ℝ) - 1)) * Real.log (qL1Norm M μ))) atTop (𝓝 η) := by
    have h := (Real.continuous_exp.tendsto _).comp hlog_root
    rw [Real.exp_log hη_pos] at h
    exact h
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M _
  have hq_pos : 0 < qL1Norm M μ := lt_of_lt_of_le zero_lt_one (one_le_qL1Norm M hμ_sum)
  rw [Real.rpow_def_of_pos hq_pos, mul_comm]

end

end Papers.arxiv_2608_29756
