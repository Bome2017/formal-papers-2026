module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Meng, Bin Cheng, Jianan Li, Man-Hong
   Yung, "Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson Sampling",
   arXiv:2607.22088, https://arxiv.org/abs/2607.22088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22088.Endgame
public import Mathlib.Analysis.Asymptotics.Defs
import Papers.arxiv_2607_22088.Preliminaries
import Papers.arxiv_2607_22088.StepTwo
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Results: Weak Permanent Anti-Concentration and Typical Value (`arXiv:2607.22088`)

Combines Step 2 (`prop_second_step`) and the Endgame (`prop_endgame_inter`) to prove Theorem 1
(`thm:weakPACC`, `main.tex:232-240`) and Corollary 1 (`coro:typicalvalue`, `main.tex:249-256`) of
*Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson Sampling*
(`arXiv:2607.22088`), together with concrete intended-domain non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2607_22088.cWeakPACC`: explicit universal decay exponent `cEndgame / 2 > 0`
  (independent of `α`).

## Main results

* `Papers.arxiv_2607_22088.weak_permanent_anti_concentration`: Theorem 1 (`thm:weakPACC`,
  `main.tex:232-240`), showing `Pr(|Per(M)| < √(n!) / n^{α n}) ≤ n^{-cWeakPACC}` for every `α > 0`
  and all sufficiently large `n`.
* `Papers.arxiv_2607_22088.weak_permanent_anti_concentration_isBigO`: asymptotic `O(1 / n^c)`
  form of Theorem 1 with universal constant `c > 0` independent of `α`.
* `Papers.arxiv_2607_22088.typical_value_gaussian_permanent_rate` and
  `Papers.arxiv_2607_22088.typical_value_gaussian_permanent`: Corollary 1
  (`coro:typicalvalue`, `main.tex:249-256`), proving
  `Pr(n^{(1/2 - α) n} ≤ |Per(M)| ≤ n^{(1/2 + α) n}) → 1` as `n → ∞` for every `α > 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Filter Set
open TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2607_22088

/-- Explicit universal decay exponent `cEndgame / 2 > 0` for Theorem 1 (`thm:weakPACC`),
independent of the slack parameter `α > 0`. -/
def cWeakPACC : ℝ := cEndgame / 2

theorem cWeakPACC_pos : 0 < cWeakPACC := by
  unfold cWeakPACC
  exact half_pos cEndgame_pos

theorem cWeakPACC_le_one : cWeakPACC ≤ 1 := by
  unfold cWeakPACC
  linarith [cEndgame_le]

/-- Membership in `E_{n, 1, λ}` implies `λ ≤ ‖M.permanent‖`. -/
private theorem norm_permanent_ge_of_mem_eventE_full {n : ℕ} {lam : ℝ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ eventE n n le_rfl 1 lam) :
    lam ≤ ‖M.permanent‖ := by
  rw [mem_eventE_iff] at hM
  have hcard_pos : 0 < heavyMinorCount M n le_rfl lam := by
    have h1 : (1 : ℝ) ≤ (heavyMinorCount M n le_rfl lam : ℝ) := hM
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
  rw [heavyMinorCount_eq] at hcard_pos
  rcases Finset.card_pos.mp hcard_pos with ⟨⟨A, hA_mem⟩, hA_filt⟩
  have hA_card : A.card = n := (Finset.mem_powersetCard.mp hA_mem).2
  have hA_heavy : lam ≤ ‖minorPermanent M n le_rfl A hA_card‖ :=
    (Finset.mem_filter.mp hA_filt).2
  have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA_card)
  have hperm_eq : minorPermanent M n le_rfl A hA_card = M.permanent := by
    rw [minorPermanent_congr M n le_rfl hA_univ hA_card (by simp)]
    exact minorPermanent_univ M
  rwa [hperm_eq] at hA_heavy

/-- Upper bound `√(n!) ≤ n^{(1/2) n}` for `n ≥ 1`. -/
private theorem sqrt_factorial_le_rpow {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ (((1 : ℝ) / 2) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  calc Real.sqrt (Nat.factorial n : ℝ)
      ≤ Real.sqrt ((n : ℝ) ^ n) := Real.sqrt_le_sqrt hfac
    _ = ((n : ℝ) ^ (n : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
    _ = (n : ℝ) ^ (((1 : ℝ) / 2) * (n : ℝ)) := by
        rw [← Real.rpow_mul hn_pos.le, mul_comm]

/-- Lower bound `n^{(1/2) n} * exp(-n / 2) ≤ √(n!)` for `n ≥ 1`, from `n^n / n! ≤ exp n`. -/
private theorem rpow_mul_exp_le_sqrt_factorial {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (((1 : ℝ) / 2) * (n : ℝ)) * Real.exp (-(((1 : ℝ) / 2) * (n : ℝ))) ≤
      Real.sqrt (Nat.factorial n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hexp_ge : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) hn_pos.le n
  have hfac_lb : (n : ℝ) ^ n * Real.exp (-(n : ℝ)) ≤ (Nat.factorial n : ℝ) := by
    have h1 : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (Nat.factorial n : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp_ge
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  calc (n : ℝ) ^ (((1 : ℝ) / 2) * (n : ℝ)) * Real.exp (-(((1 : ℝ) / 2) * (n : ℝ)))
      = Real.sqrt ((n : ℝ) ^ n) * Real.sqrt (Real.exp (-(n : ℝ))) := by
          congr 1
          · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm]
          · rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    _ = Real.sqrt ((n : ℝ) ^ n * Real.exp (-(n : ℝ))) := (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt (Nat.factorial n : ℝ) := Real.sqrt_le_sqrt hfac_lb

/-- Theorem 1 (`thm:weakPACC`, `main.tex:232-240`): weak permanent anti-concentration for complex
Gaussian matrices. For every `α > 0`, for all sufficiently large `n`,
`Pr_{M ~ 𝒢^{n × n}}(|Per(M)| < √(n!) / n^{α n}) ≤ n^{-cWeakPACC}`, where `cWeakPACC > 0` is
universal (independent of `α`). -/
theorem weak_permanent_anti_concentration {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (ginibreComplex n n).real
        {M | ‖M.permanent‖ < Real.sqrt (Nat.factorial n : ℝ) / (n : ℝ) ^ (α * (n : ℝ))} ≤
        (n : ℝ) ^ (-cWeakPACC) := by
  let α' : ℝ := α / 2
  let ε : ℝ := min (α' / 2) (1 / 8)
  have hα' : 0 < α' := half_pos hα
  have hε0 : 0 < ε := lt_min (half_pos hα') (by norm_num)
  have hε14 : ε < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε1 : ε < 1 := by linarith
  have hεα : ε ≤ α' / 2 := min_le_left _ _
  -- Step 2 (`prop_second_step`) with parameters `α' = α / 2` and `ε`.
  obtain ⟨ε', hε'0, _, c₂, hc₂, N₁, hN₁⟩ := prop_second_step (α := α') hε0 hε14 hεα
  -- Endgame (`prop_endgame_inter`) with parameter `ε`.
  obtain ⟨N₂, hN₂⟩ := prop_endgame_inter hε0 hε1
  -- Asymptotic thresholds for `n`.
  have hlog_o_id :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
  have hpow_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ cWeakPACC) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop cWeakPACC_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (hlog_o_id.eventually (Iio_mem_nhds hα'))
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp (hpow_top.eventually_ge_atTop 2)
  let N₅ : ℕ := max 2 (Nat.ceil (max (1 / (1 - ε)) (4 / (c₂ * ε') ^ 2)))
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ N₅))), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn5 : N₅ ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn2_nat : 2 ≤ n := le_trans (le_max_left _ _) hn5
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hceil_le : max (1 / (1 - ε)) (4 / (c₂ * ε') ^ 2) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn5)
  -- Apply `prop_second_step` and `prop_endgame_inter`.
  let k₁ : ℕ := Nat.floor ((1 - ε) * (n : ℝ))
  have hk₁_le : k₁ ≤ n := floor_mul_le_self (by linarith) n
  have hk₁_ge1 : 1 ≤ k₁ := by
    have h1 : 1 / (1 - ε) ≤ (n : ℝ) := le_trans (le_max_left _ _) hceil_le
    have h1' : 1 ≤ (1 - ε) * (n : ℝ) := by
      have h1e : 0 < 1 - ε := by linarith
      have := (div_le_iff₀ h1e).mp h1
      linarith
    exact Nat.le_floor (by simpa using h1')
  have hk₁_eps : (k₁ : ℝ) ≤ (1 - ε) * (n : ℝ) := Nat.floor_le (by nlinarith)
  let lam : ℝ := (n : ℝ) ^ (((1 : ℝ) / 2 - α') * (n : ℝ))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hn_pos _
  let lamStar : ℝ := (n : ℝ) ^ (-Real.log (n : ℝ)) * lam
  have hstep2 := hN₁ n hn1
  have hend := hN₂ n hn2 k₁ hk₁_ge1 hk₁_le hk₁_eps lam hlam_pos
  have h1sub_nn : 0 ≤ 1 - (n : ℝ) ^ (-cEndgame) := by
    have : (n : ℝ) ^ (-cEndgame) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (neg_nonpos.mpr cEndgame_pos.le)
    linarith
  have hE_full_ge : (1 - (n : ℝ) ^ (-cEndgame)) * (1 - Real.exp (-c₂ * ε' * (n : ℝ))) ≤
      (ginibreComplex n n).real (eventE n n le_rfl 1 lamStar) := by
    calc (1 - (n : ℝ) ^ (-cEndgame)) * (1 - Real.exp (-c₂ * ε' * (n : ℝ)))
        ≤ (1 - (n : ℝ) ^ (-cEndgame)) * (ginibreComplex n n).real (eventE n k₁ hk₁_le 1 lam) :=
          mul_le_mul_of_nonneg_left hstep2 h1sub_nn
      _ ≤ (ginibreComplex n n).real
            (eventE n k₁ hk₁_le 1 lam ∩ eventE n n le_rfl 1 lamStar) := hend
      _ ≤ (ginibreComplex n n).real (eventE n n le_rfl 1 lamStar) :=
          measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
  -- Compare failure probability with `n^{-cWeakPACC}`.
  have hterm1 : (n : ℝ) ^ (-cEndgame) ≤ (1 / 2) * (n : ℝ) ^ (-cWeakPACC) := by
    have hsplit : (n : ℝ) ^ (-cEndgame) = (n : ℝ) ^ (-cWeakPACC) * (n : ℝ) ^ (-cWeakPACC) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; unfold cWeakPACC; ring
    have hhalf : (n : ℝ) ^ (-cWeakPACC) ≤ 1 / 2 := by
      rw [Real.rpow_neg hn_pos.le, one_div]
      exact inv_anti₀ (by norm_num) (hN₄ n hn4)
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_pos_of_pos hn_pos _).le
  have hterm2 : Real.exp (-c₂ * ε' * (n : ℝ)) ≤ (1 / 2) * (n : ℝ) ^ (-cWeakPACC) := by
    have h4 : 4 / (c₂ * ε') ^ 2 ≤ (n : ℝ) := le_trans (le_max_right _ _) hceil_le
    have hce_pos : 0 < c₂ * ε' := mul_pos hc₂ hε'0
    have hx_nn : 0 ≤ c₂ * ε' * (n : ℝ) := by positivity
    have hquad := Real.quadratic_le_exp_of_nonneg hx_nn
    have hexp_ge : (c₂ * ε' * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (c₂ * ε' * (n : ℝ)) := by linarith
    have hexp_neg : Real.exp (-c₂ * ε' * (n : ℝ)) ≤ 2 / ((c₂ * ε') ^ 2 * (n : ℝ) ^ 2) := by
      have hneg_eq : -c₂ * ε' * (n : ℝ) = -(c₂ * ε' * (n : ℝ)) := by ring
      rw [hneg_eq, Real.exp_neg]
      calc (Real.exp (c₂ * ε' * (n : ℝ)))⁻¹
          ≤ ((c₂ * ε' * (n : ℝ)) ^ 2 / 2)⁻¹ :=
            inv_anti₀ (by positivity) hexp_ge
        _ = 2 / ((c₂ * ε') ^ 2 * (n : ℝ) ^ 2) := by field_simp [hce_pos.ne', hn_pos.ne']
    have h4mul : 4 ≤ (c₂ * ε') ^ 2 * (n : ℝ) := by
      linarith [(div_le_iff₀ (sq_pos_of_pos hce_pos)).mp h4]
    have hinv_le : 2 / ((c₂ * ε') ^ 2 * (n : ℝ) ^ 2) ≤ (1 / 2) * (n : ℝ)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hsq_eq : (1 / 2) * (n : ℝ)⁻¹ * ((c₂ * ε') ^ 2 * (n : ℝ) ^ 2) =
          (1 / 2) * ((c₂ * ε') ^ 2 * (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [hsq_eq]
      linarith
    have hrpow_ge : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-cWeakPACC) := by
      rw [Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
        (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn_ge1 cWeakPACC_le_one)
    calc Real.exp (-c₂ * ε' * (n : ℝ))
        ≤ 2 / ((c₂ * ε') ^ 2 * (n : ℝ) ^ 2) := hexp_neg
      _ ≤ (1 / 2) * (n : ℝ)⁻¹ := hinv_le
      _ ≤ (1 / 2) * (n : ℝ) ^ (-cWeakPACC) := mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)
  have hprob_ge : 1 - (n : ℝ) ^ (-cWeakPACC) ≤
      (ginibreComplex n n).real (eventE n n le_rfl 1 lamStar) := by
    have hprod_nonneg : 0 ≤ (n : ℝ) ^ (-cEndgame) * Real.exp (-c₂ * ε' * (n : ℝ)) := by positivity
    linarith
  -- Compare threshold `√(n!) / n^{α n} ≤ lamStar`.
  have hthr_le : Real.sqrt (Nat.factorial n : ℝ) / (n : ℝ) ^ (α * (n : ℝ)) ≤ lamStar := by
    have hlog_lt : Real.log (n : ℝ) < α' * (n : ℝ) :=
      (div_lt_iff₀ hn_pos).mp (hN₃ n hn3)
    have hexp_le :
        ((1 : ℝ) / 2 - α) * (n : ℝ) ≤ -Real.log (n : ℝ) + ((1 : ℝ) / 2 - α') * (n : ℝ) := by
      dsimp only [α'] at hlog_lt ⊢; linarith
    calc Real.sqrt (Nat.factorial n : ℝ) / (n : ℝ) ^ (α * (n : ℝ))
        ≤ (n : ℝ) ^ (((1 : ℝ) / 2) * (n : ℝ)) / (n : ℝ) ^ (α * (n : ℝ)) :=
          div_le_div_of_nonneg_right (sqrt_factorial_le_rpow (by omega)) (by positivity)
      _ = (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ)) := by
          rw [← Real.rpow_sub hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-Real.log (n : ℝ) + ((1 : ℝ) / 2 - α') * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
      _ = lamStar := by rw [Real.rpow_add hn_pos]
  -- Conclude via complement monotonicity.
  have hsub :
      {M : Matrix (Fin n) (Fin n) ℂ |
          ‖M.permanent‖ < Real.sqrt (Nat.factorial n : ℝ) / (n : ℝ) ^ (α * (n : ℝ))} ⊆
        (eventE n n le_rfl 1 lamStar)ᶜ := by
    intro M hM hMem
    have hge := norm_permanent_ge_of_mem_eventE_full hMem
    exact not_le.mpr hM (hthr_le.trans hge)
  calc (ginibreComplex n n).real
        {M | ‖M.permanent‖ < Real.sqrt (Nat.factorial n : ℝ) / (n : ℝ) ^ (α * (n : ℝ))}
      ≤ (ginibreComplex n n).real (eventE n n le_rfl 1 lamStar)ᶜ :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = 1 - (ginibreComplex n n).real (eventE n n le_rfl 1 lamStar) := by
        rw [measureReal_compl (measurableSet_eventE n n le_rfl 1 lamStar), probReal_univ]
    _ ≤ (n : ℝ) ^ (-cWeakPACC) := by linarith

/-- Asymptotic `O(1 / n^c)` formulation of Theorem 1 (`thm:weakPACC`, `main.tex:232-240`) with
universal constant `c > 0` independent of `α > 0`. -/
theorem weak_permanent_anti_concentration_isBigO :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α →
      (fun n : ℕ ↦ (ginibreComplex n n).real
        {M | ‖M.permanent‖ < Real.sqrt (Nat.factorial n : ℝ) / (n : ℝ) ^ (α * (n : ℝ))})
        =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ c) := by
  refine ⟨cWeakPACC, cWeakPACC_pos, fun α hα ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := weak_permanent_anti_concentration hα
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg measureReal_nonneg, one_mul,
    Real.norm_of_nonneg (by positivity), one_div, ← Real.rpow_neg hn_pos.le]
  exact hN₀ n hn0

/-- Quantitative rate for Corollary 1 (`coro:typicalvalue`, `main.tex:249-256`): for every `α > 0`
and all sufficiently large `n`,
`Pr(n^{(1/2 - α) n} ≤ |Per(M)| ≤ n^{(1/2 + α) n}) ≥ 1 - 2 n^{-cWeakPACC}`. -/
theorem typical_value_gaussian_permanent_rate {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 - 2 * (n : ℝ) ^ (-cWeakPACC) ≤
        (ginibreComplex n n).real
          {M | (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ)) ≤ ‖M.permanent‖ ∧
            ‖M.permanent‖ ≤ (n : ℝ) ^ (((1 : ℝ) / 2 + α) * (n : ℝ))} := by
  obtain ⟨N₁, hN₁⟩ := weak_permanent_anti_concentration (half_pos hα)
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlog_top.eventually_ge_atTop (1 / α))
  let N₃ : ℕ := max 2 (Nat.ceil (cWeakPACC / (2 * α)))
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_ge2 : 2 ≤ n := le_trans (le_max_left _ _) hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  -- Lower tail via `weak_permanent_anti_concentration` at `α / 2`.
  have hlow_thr : (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ)) ≤
      Real.sqrt (Nat.factorial n : ℝ) / (n : ℝ) ^ ((α / 2) * (n : ℝ)) := by
    have hlog_ge : 1 / α ≤ Real.log (n : ℝ) := hN₂ n hn2
    have hmul_log : 1 ≤ α * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hα).mp hlog_ge
      linarith
    have hexp_le : (n : ℝ) ^ (-((α / 2) * (n : ℝ))) ≤ Real.exp (-(((1 : ℝ) / 2) * (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (1 / 2) * (n : ℝ) ≤ ((α / 2) * (n : ℝ)) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hmul_log (by positivity : (0 : ℝ) ≤ (1 / 2) * (n : ℝ))
        linarith
      linarith
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    calc (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ)) * (n : ℝ) ^ ((α / 2) * (n : ℝ))
        = (n : ℝ) ^ (((1 : ℝ) / 2) * (n : ℝ)) * (n : ℝ) ^ (-((α / 2) * (n : ℝ))) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (((1 : ℝ) / 2) * (n : ℝ)) * Real.exp (-(((1 : ℝ) / 2) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.rpow_pos_of_pos hn_pos _).le
      _ ≤ Real.sqrt (Nat.factorial n : ℝ) := rpow_mul_exp_le_sqrt_factorial (by omega)
  have hlow_prob :
      (ginibreComplex n n).real {M | ‖M.permanent‖ < (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ))} ≤
        (n : ℝ) ^ (-cWeakPACC) := by
    have hsub_low :
        {M : Matrix (Fin n) (Fin n) ℂ | ‖M.permanent‖ < (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ))} ⊆
          {M | ‖M.permanent‖ < Real.sqrt (Nat.factorial n : ℝ) / (n : ℝ) ^ ((α / 2) * (n : ℝ))} :=
      fun _ hM ↦ lt_of_lt_of_le hM hlow_thr
    exact (measureReal_mono hsub_low (measure_ne_top _ _)).trans (hN₁ n hn1)
  -- Upper tail via second-moment Markov inequality (`eq:perm_var`).
  let t : ℝ := (n : ℝ) ^ (((1 : ℝ) / 2 + α) * (n : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hn_pos _
  let S : Set (Matrix (Fin n) (Fin n) ℂ) := {M | t ^ 2 ≤ ‖M.permanent‖ ^ 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      ((continuous_norm.measurable.comp continuous_permanent.measurable).pow_const 2)
  have hmarkov : t ^ 2 * (ginibreComplex n n).real S ≤ (Nat.factorial n : ℝ) := by
    calc t ^ 2 * (ginibreComplex n n).real S
        = ∫ _ in S, t ^ 2 ∂ginibreComplex n n := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ M in S, ‖M.permanent‖ ^ 2 ∂ginibreComplex n n :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (integrable_norm_sq_permanent_ginibreComplex n).integrableOn hS_meas fun _ hM ↦ hM
      _ ≤ ∫ M, ‖M.permanent‖ ^ 2 ∂ginibreComplex n n :=
            setIntegral_le_integral (integrable_norm_sq_permanent_ginibreComplex n)
              (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ = (Nat.factorial n : ℝ) := integral_norm_sq_permanent_ginibreComplex n
  have hhigh_prob :
      (ginibreComplex n n).real {M | t < ‖M.permanent‖} ≤ (n : ℝ) ^ (-cWeakPACC) := by
    have hsubS : {M : Matrix (Fin n) (Fin n) ℂ | t < ‖M.permanent‖} ⊆ S := fun M hM ↦
      pow_le_pow_left₀ ht_pos.le hM.le 2
    have hfac_le : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have htsq : t ^ 2 = (n : ℝ) ^ ((1 + 2 * α) * (n : ℝ)) := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
    have hceil_c : cWeakPACC ≤ 2 * α * (n : ℝ) := by
      have h1 : cWeakPACC / (2 * α) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn3)
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * α)).mp h1
      linarith
    calc (ginibreComplex n n).real {M | t < ‖M.permanent‖}
        ≤ (ginibreComplex n n).real S := measureReal_mono hsubS (measure_ne_top _ _)
      _ ≤ (Nat.factorial n : ℝ) / t ^ 2 := (le_div_iff₀ (sq_pos_of_pos ht_pos)).mpr (by linarith)
      _ ≤ (n : ℝ) ^ n / t ^ 2 := div_le_div_of_nonneg_right hfac_le (sq_pos_of_pos ht_pos).le
      _ = (n : ℝ) ^ (-(2 * α * (n : ℝ))) := by
          rw [htsq, ← Real.rpow_natCast, ← Real.rpow_sub hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-cWeakPACC) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  -- Union bound for the complement of the two-sided event.
  let Good : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {M | (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ)) ≤ ‖M.permanent‖ ∧ ‖M.permanent‖ ≤ t}
  have hGood_meas : MeasurableSet Good :=
    (measurableSet_le measurable_const
      (continuous_norm.measurable.comp continuous_permanent.measurable)).inter
    (measurableSet_le
      (continuous_norm.measurable.comp continuous_permanent.measurable) measurable_const)
  have hcompl_sub : Goodᶜ ⊆
      {M | ‖M.permanent‖ < (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ))} ∪ {M | t < ‖M.permanent‖} := by
    intro M hM
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hM
    exact hM
  have hcompl_le : (ginibreComplex n n).real Goodᶜ ≤ 2 * (n : ℝ) ^ (-cWeakPACC) := by
    calc (ginibreComplex n n).real Goodᶜ
        ≤ (ginibreComplex n n).real
            ({M | ‖M.permanent‖ < (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ))} ∪
              {M | t < ‖M.permanent‖}) :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ (ginibreComplex n n).real
            {M | ‖M.permanent‖ < (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ))} +
            (ginibreComplex n n).real {M | t < ‖M.permanent‖} := measureReal_union_le _ _
      _ ≤ (n : ℝ) ^ (-cWeakPACC) + (n : ℝ) ^ (-cWeakPACC) := add_le_add hlow_prob hhigh_prob
      _ = 2 * (n : ℝ) ^ (-cWeakPACC) := by ring
  rw [measureReal_compl hGood_meas, probReal_univ] at hcompl_le
  linarith

/-- Corollary 1 (`coro:typicalvalue`, `main.tex:249-256`): for every `α > 0`, the permanent of a
random complex Gaussian matrix `M ~ 𝒢^{n × n}` satisfies
`n^{(1/2 - α) n} ≤ |Per(M)| ≤ n^{(1/2 + α) n}` with probability tending to `1` as `n → ∞`. -/
theorem typical_value_gaussian_permanent {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun n : ℕ ↦ (ginibreComplex n n).real
        {M | (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ)) ≤ ‖M.permanent‖ ∧
          ‖M.permanent‖ ≤ (n : ℝ) ^ (((1 : ℝ) / 2 + α) * (n : ℝ))})
      Filter.atTop (nhds 1) := by
  obtain ⟨N₀, hN₀⟩ := typical_value_gaussian_permanent_rate hα
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-cWeakPACC)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop cWeakPACC_pos).comp tendsto_natCast_atTop_atTop
  have hlow_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ 1 - 2 * (n : ℝ) ^ (-cWeakPACC)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hpow0.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩
  · exact Filter.Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans probReal_univ.le

/-! ### Intended-domain non-vacuity witnesses -/

private theorem permanent_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [permanent_expand_last_row, Fin.sum_univ_two]
  simp [Matrix.permanent, Fin.succAbove]
  ring

/-- Non-vacuity witness for `eventE`: the explicit non-degenerate `2 × 2` matrix `!![2, 1; 1, 2]`
lies in `eventE 2 1 _ 2 1` (both `1 × 1` minors of row 0 have norm `≥ 1`) and in
`eventE 2 2 le_rfl 1 4` (full permanent `5` has norm `5 ≥ 4`). -/
theorem nonvacuity_eventE_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      M ∈ eventE 2 1 (by omega) 2 1 ∧ M ∈ eventE 2 2 le_rfl 1 4 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ), 1; 1, 2]
  refine ⟨M, ?_, ?_⟩
  · rw [mem_eventE_iff, heavyMinorCount_eq]
    have hsub :
        ({⟨{0}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩,
          ⟨{1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩} :
            Finset {A // A ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))}) ⊆
        (Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))).attach.filter fun A ↦
          (1 : ℝ) ≤
            ‖minorPermanent M 1 (by omega) A.val (Finset.mem_powersetCard.mp A.property).2‖ := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_attach _ _, ?_⟩
      rcases hA with rfl | rfl
      · have hval : minorPermanent M 1 (by omega) ({0} : Finset (Fin 2)) (by simp) = 2 := by
          rw [minorPermanent_eq_of_equiv M 1 (by omega) {0} (by simp)
            (Equiv.ofUnique (Fin 1) ↥({0} : Finset (Fin 2)))]
          simp [Matrix.permanent, M]
        rw [hval]
        norm_num
      · have hval : minorPermanent M 1 (by omega) ({1} : Finset (Fin 2)) (by simp) = 1 := by
          rw [minorPermanent_eq_of_equiv M 1 (by omega) {1} (by simp)
            (Equiv.ofUnique (Fin 1) ↥({1} : Finset (Fin 2)))]
          simp [Matrix.permanent, M]
        rw [hval]
        norm_num
    have hcard := Finset.card_le_card hsub
    have hpair :
        ({⟨{0}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩,
          ⟨{1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩} :
            Finset {A // A ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))}).card = 2 := by
      refine Finset.card_pair ?_
      intro h
      have h0 := congrArg Subtype.val h
      simp [Finset.ext_iff] at h0
    rw [hpair] at hcard
    exact_mod_cast hcard
  · rw [mem_eventE_iff, heavyMinorCount_eq]
    have hperm : M.permanent = 5 := by
      rw [permanent_fin_two]
      norm_num [M]
    have hpos : 1 ≤ ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 2))).attach.filter fun A ↦
        (4 : ℝ) ≤
          ‖minorPermanent M 2 le_rfl A.val (Finset.mem_powersetCard.mp A.property).2‖).card := by
      refine Finset.card_pos.mpr ⟨⟨Finset.univ, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simp⟩⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      rw [minorPermanent_univ, hperm]
      norm_num
    exact_mod_cast hpos

/-- Non-vacuity witness for `eventF`: the `4 × 4` all-ones matrix lies in `eventF 4 2 2 2`
via the two complement-disjoint `2`-element column subsets `{0, 1}` and `{2, 3}`, each having
permanent `2! = 2`. -/
theorem nonvacuity_eventF_four :
    ∃ M : Matrix (Fin 4) (Fin 4) ℂ, M ∈ eventF 4 2 2 2 := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  refine ⟨M, ?_⟩
  rw [mem_eventF_iff]
  let A : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
  have hcard : ∀ i : Fin 2, (A i).card = 4 - 2 := fun i ↦ by fin_cases i <;> decide
  refine ⟨A, hcard, fun i ↦ ?_, ?_⟩
  · have hperm : minorPermanent M 2 (by omega) (A i) (hcard i) = 2 := by
      have hconst : ∀ (B : Finset (Fin 4)) (hB : B.card = 2),
          minorPermanent M 2 (by omega) B hB = 2 := fun B hB ↦ by
        rw [minorPermanent_eq_of_equiv M 2 (by omega) B hB (B.orderIsoOfFin hB).toEquiv]
        rw [permanent_fin_two]
        simp [M]
        norm_num
      exact hconst (A i) (hcard i)
    rw [hperm]
    norm_num
  · intro i₁ i₂ hne
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hne rfl).elim | decide

/-- Non-vacuity witness for the main theorems: concrete positive slack `α = 1 / 4` satisfies the
hypotheses of `weak_permanent_anti_concentration` and `typical_value_gaussian_permanent`. -/
theorem nonvacuity_main_results :
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (ginibreComplex n n).real
        {M | ‖M.permanent‖ <
          Real.sqrt (Nat.factorial n : ℝ) / (n : ℝ) ^ (((1 : ℝ) / 4) * (n : ℝ))} ≤
        (n : ℝ) ^ (-cWeakPACC)) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ (ginibreComplex n n).real
        {M | (n : ℝ) ^ (((1 : ℝ) / 2 - (1 : ℝ) / 4) * (n : ℝ)) ≤ ‖M.permanent‖ ∧
          ‖M.permanent‖ ≤ (n : ℝ) ^ (((1 : ℝ) / 2 + (1 : ℝ) / 4) * (n : ℝ))})
      Filter.atTop (nhds 1) :=
  ⟨weak_permanent_anti_concentration (by norm_num),
    typical_value_gaussian_permanent (by norm_num)⟩

end Papers.arxiv_2607_22088
