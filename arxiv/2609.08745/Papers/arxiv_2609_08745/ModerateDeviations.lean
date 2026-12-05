module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2609_08745.TailConcentration

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2609_08745.Hoeffding

/-!
# Asymptotic Large-Deviation Lower Bound and Moderate Deviation Principle

Formalizes the asymptotic concentration theorems of Section V of `arXiv:2609.08745v1`
(lines 1807–1833 and 1935–1987) under standard Lean axioms:
1. **Asymptotic variance-sensitive concentration / LDP lower bound**
   (`\label{thm:large_deviation_lower_bound}`, lines 1814–1832): `asymptoticRateObj`,
   `asymptoticRateI`, `hasDerivAt_asymptoticRateObj_zero`, `asymptoticRateI_pos`,
   `negScaledLogProb`, and **Theorem 2** (`large_deviation_lower_bound`).
2. **Moderate Deviation Principle** (`\label{theo:mod_dev_conc}`, lines 1940–1987):
   `scaledLogProb`, **Theorem 3** finite-sample/asymptotic moderate-deviation bound
   (`moderate_deviation_bound`), purely Gaussian MDP tail and rate under `n ε_n^3 → 0`
   (`moderate_deviation_gaussian_rate`), and canonical polynomial decay witness `ε_n = n^{-α}`
   for `1 / 3 < α < 1 / 2` (`moderate_deviation_rpow_conditions`).

## Main declarations

* `Papers.arxiv_2609_08745.asymptoticRateObj`, `Papers.arxiv_2609_08745.asymptoticRateI`,
  `Papers.arxiv_2609_08745.asymptoticRateI_pos`, `Papers.arxiv_2609_08745.negScaledLogProb`,
  `Papers.arxiv_2609_08745.large_deviation_lower_bound`.
* `Papers.arxiv_2609_08745.scaledLogProb`,
  `Papers.arxiv_2609_08745.moderate_deviation_bound`,
  `Papers.arxiv_2609_08745.moderate_deviation_gaussian_rate`,
  `Papers.arxiv_2609_08745.moderate_deviation_rpow_conditions`.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2609.08745v1`, Section V,
lines 1807–1833 and 1935–1987). Errata in this portion: none (logarithmic rate statements use
`EReal` so zero-probability tail events map to `±∞` rather than totalized `Real.log 0 = 0`).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2609_08745

/-! ### Asymptotic Rate Function `asymptoticRateI` and Large Deviation Lower Bound -/

section AsymptoticRateLDP

/-- Objective inside the asymptotic large-deviation rate function `I(ε)`
(`\label{thm:large_deviation_lower_bound}`, lines 1818 & 1826):
`I(s, ε) = s ε - (V / 2) s^2 - Ψ(s)`. -/
def asymptoticRateObj (k : ℕ) (V normO ε s : ℝ) : ℝ :=
  s * ε - (V / 2) * s ^ 2 - auxPenaltyPsi k normO s

theorem asymptoticRateObj_def (k : ℕ) (V normO ε : ℝ) :
    asymptoticRateObj k V normO ε =
      fun s ↦ s * ε - (V / 2) * s ^ 2 - auxPenaltyPsi k normO s := by
  rfl

@[simp]
theorem asymptoticRateObj_apply (k : ℕ) (V normO ε s : ℝ) :
    asymptoticRateObj k V normO ε s =
      s * ε - (V / 2) * s ^ 2 - auxPenaltyPsi k normO s := by
  rfl

theorem asymptoticRateObj_zero (k : ℕ) (V normO ε : ℝ) :
    asymptoticRateObj k V normO ε 0 = 0 := by
  simp [asymptoticRateObj_apply]

/-- Optimal asymptotic rate function `I(ε)` (`\label{thm:large_deviation_lower_bound}`, line 1818):
supremum of `asymptoticRateObj k V normO ε` over `[0, 1 / (2 e k^2 normO))`. -/
def asymptoticRateI (k : ℕ) (V normO ε : ℝ) : ℝ :=
  sSup (asymptoticRateObj k V normO ε ''
    Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO)))

theorem asymptoticRateI_def (k : ℕ) (V normO ε : ℝ) :
    asymptoticRateI k V normO ε =
      sSup (asymptoticRateObj k V normO ε ''
        Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO))) := by
  rfl

/-- `asymptoticRateI k V normO ε` coincides with `finiteSampleRateI 1 k V normO ε`. -/
theorem asymptoticRateI_eq_finiteSampleRateI_one (k : ℕ) (V normO ε : ℝ) :
    asymptoticRateI k V normO ε = finiteSampleRateI 1 k V normO ε := by
  rw [asymptoticRateI_def, finiteSampleRateI_def]
  congr 1
  ext y
  simp [asymptoticRateObj_apply, finiteSampleRateObj_apply]

/-- Evaluating `asymptoticRateObj` at any `s ∈ [0, 1 / (2 e k^2 normO))` lower-bounds
`asymptoticRateI`. -/
theorem le_asymptoticRateI {k : ℕ} {V normO ε s : ℝ}
    (hV : 0 ≤ V) (hO : 0 ≤ normO)
    (hs : s ∈ Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO))) :
    asymptoticRateObj k V normO ε s ≤ asymptoticRateI k V normO ε := by
  rw [asymptoticRateI_eq_finiteSampleRateI_one]
  simpa [asymptoticRateObj_apply, finiteSampleRateObj_apply] using
    le_finiteSampleRateI (n := 1) (ε := ε) hV hO hs

/-- Vanishing derivative of `auxPenaltyPsi` at the origin `s = 0` (`Ψ(s) = O(s^3)`). -/
theorem hasDerivAt_auxPenaltyPsi_zero {k : ℕ} {normO : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) :
    HasDerivAt (auxPenaltyPsi k normO) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let B := 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO
  let C₀ := 16 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hnhds : {t : ℝ | |t| ≤ 1 / (2 * B)} ∈ 𝓝 (0 : ℝ) := by
    have hr : 0 < 1 / (2 * B) := by positivity
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℝ) hr) fun t ht ↦ ?_
    simpa [Metric.mem_closedBall, Real.dist_eq] using ht
  have hbound : ∀ᶠ t : ℝ in 𝓝 0,
      ‖t⁻¹ • (auxPenaltyPsi k normO (0 + t) - auxPenaltyPsi k normO 0)‖ ≤ C₀ * t ^ 2 := by
    refine Filter.mem_of_superset hnhds fun t ht ↦ ?_
    change |t| ≤ 1 / (2 * B) at ht
    change ‖t⁻¹ • (auxPenaltyPsi k normO (0 + t) - auxPenaltyPsi k normO 0)‖ ≤ C₀ * t ^ 2
    rw [zero_add, auxPenaltyPsi_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht_pos : 0 < |t| := abs_pos.mpr ht0
      have hBt : B * |t| ≤ 1 / 2 := by
        have hm := mul_le_mul_of_nonneg_left ht hB_pos.le
        calc B * |t| ≤ B * (1 / (2 * B)) := hm
          _ = 1 / 2 := by field_simp [hB_pos.ne']
      have hrad : |(|t|)| * (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO) < 1 := by
        rw [abs_abs]; dsimp [B] at hBt; linarith
      have hs_abs : Summable (auxPenaltyTerm k normO |t|) := summable_auxPenaltyTerm hO.le hrad
      have hterm_norm (m : ℕ) : ‖auxPenaltyTerm k normO t m‖ = auxPenaltyTerm k normO |t| m := by
        rw [auxPenaltyTerm_def, auxPenaltyTerm_def, Real.norm_eq_abs, abs_div,
          abs_mul, abs_mul, abs_mul, abs_mul, abs_pow]
        have h1 : 0 ≤ (2 : ℝ) ^ (m + 3) := by positivity
        have h2 : 0 ≤ ((m + 3 : ℕ) : ℝ) ^ (m + 1) := by positivity
        have h3 : 0 ≤ (k : ℝ) ^ (2 * m + 4) := by positivity
        have h4 : 0 ≤ normO ^ (m + 3) := by positivity
        have h5 : 0 ≤ ((m + 3).factorial : ℝ) := by positivity
        rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg h4,
          abs_of_nonneg h5]
      have hs_norm : Summable (fun m ↦ ‖auxPenaltyTerm k normO t m‖) := by
        simp_rw [hterm_norm]; exact hs_abs
      have hpsi_abs : |auxPenaltyPsi k normO t| ≤ C₀ * |t| ^ 3 := by
        rw [auxPenaltyPsi_def, ← Real.norm_eq_abs]
        calc ‖∑' m : ℕ, auxPenaltyTerm k normO t m‖
            ≤ ∑' m : ℕ, ‖auxPenaltyTerm k normO t m‖ := norm_tsum_le_tsum_norm hs_norm
          _ = auxPenaltyPsi k normO |t| := by simp_rw [hterm_norm, auxPenaltyPsi_def]
          _ ≤ C₀ * |t| ^ 3 := auxPenaltyPsi_le_cubic_of_le hO.le (abs_nonneg t) (by
                dsimp [B] at hBt; linarith)
      calc |t|⁻¹ * |auxPenaltyPsi k normO t|
          ≤ |t|⁻¹ * (C₀ * |t| ^ 3) := mul_le_mul_of_nonneg_left hpsi_abs (by positivity)
        _ = C₀ * |t| ^ 2 := by field_simp [ht_pos.ne']
        _ = C₀ * t ^ 2 := by rw [sq_abs]
  have hzero : Tendsto (fun t : ℝ ↦ C₀ * t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).const_mul C₀
  exact tendsto_nhdsWithin_of_tendsto_nhds (squeeze_zero_norm' hbound hzero)

/-- Derivative at the origin `\frac{d}{ds} I(s, ε)|_{s=0} = ε`
(`\label{thm:large_deviation_lower_bound}`, line 1831). -/
theorem hasDerivAt_asymptoticRateObj_zero {k : ℕ} {V normO : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) (ε : ℝ) :
    HasDerivAt (asymptoticRateObj k V normO ε) ε 0 := by
  rw [asymptoticRateObj_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ s * ε) ε 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const ε
  have hquad : HasDerivAt (fun s : ℝ ↦ (V / 2) * s ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (V / 2)
  have hpsi := hasDerivAt_auxPenaltyPsi_zero hk hO
  have hdiff : HasDerivAt (((fun s : ℝ ↦ s * ε) - fun s : ℝ ↦ (V / 2) * s ^ 2) -
      auxPenaltyPsi k normO) (ε - 0 - 0) 0 := (hlin.sub hquad).sub hpsi
  rw [sub_zero, sub_zero] at hdiff
  exact hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)

/-- Strict positivity `0 < I(ε)` for every `ε > 0` (`\label{thm:large_deviation_lower_bound}`,
lines 1819 & 1831). -/
theorem asymptoticRateI_pos {k : ℕ} {V normO ε : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) (hV : 0 ≤ V) (hε : 0 < ε) :
    0 < asymptoticRateI k V normO ε := by
  rw [asymptoticRateI_eq_finiteSampleRateI_one]
  have hlb := bernstein_finiteSampleRateI_ge (n := 1) hk hO hV hε
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact lt_of_lt_of_le (by positivity) hlb

/-- Extended-real scaled negative log probability `-n⁻¹ log p ∈ EReal`, sending `p ≤ 0` to `⊤`
(`+∞`) so zero-probability tail events avoid the junk totalization `Real.log 0 = 0`. -/
def negScaledLogProb (n : ℕ) (p : ℝ) : EReal :=
  if p ≤ 0 then ⊤ else ((-Real.log p / (n : ℝ) : ℝ) : EReal)

theorem negScaledLogProb_def (n : ℕ) (p : ℝ) :
    negScaledLogProb n p =
      if p ≤ 0 then ⊤ else ((-Real.log p / (n : ℝ) : ℝ) : EReal) := by
  rfl

@[simp]
theorem negScaledLogProb_zero (n : ℕ) : negScaledLogProb n 0 = ⊤ := by
  simp [negScaledLogProb_def]

theorem negScaledLogProb_of_pos (n : ℕ) {p : ℝ} (hp : 0 < p) :
    negScaledLogProb n p = ((-Real.log p / (n : ℝ) : ℝ) : EReal) := by
  rw [negScaledLogProb_def, ite_eq_right_iff.mpr fun h ↦ absurd hp (not_lt.mpr h)]

/-- Core asymptotic large-deviation lower bound along any variance sequence `Vn` with
`n Vn_n → V` (`\label{thm:large_deviation_lower_bound}`, lines 1823–1830). -/
theorem liminf_negScaledLogProb_ge_asymptoticRateI {k : ℕ} {normO V ε : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) {Vn p : ℕ → ℝ}
    (hVn : ∀ n, k ≤ n → 0 ≤ Vn n)
    (hp_le : ∀ n, k ≤ n →
      p n ≤ 2 * Real.exp (-(n : ℝ) * finiteSampleRateI n k (Vn n) normO ε))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Vn n) atTop (𝓝 V)) :
    ((asymptoticRateI k V normO ε : ℝ) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ negScaledLogProb n (p n)) atTop := by
  let D := Set.Ico (0 : ℝ) (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO))
  have hpoint : ∀ s ∈ D,
      ((asymptoticRateObj k V normO ε s : ℝ) : EReal) ≤
        Filter.liminf (fun n : ℕ ↦ negScaledLogProb n (p n)) atTop := by
    intro s hs
    let u : ℕ → ℝ := fun n ↦
      finiteSampleRateObj n k (Vn n) normO ε s - Real.log 2 / (n : ℝ)
    have hle_ev : ∀ᶠ n : ℕ in atTop, ((u n : ℝ) : EReal) ≤ negScaledLogProb n (p n) := by
      refine eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hn)
      rw [negScaledLogProb_def]
      split_ifs with hp0
      · exact le_top
      · have hp_pos : 0 < p n := not_le.mp hp0
        have hI := le_finiteSampleRateI (n := n) (ε := ε) (hVn n hn) hO.le hs
        have hp_bound : p n ≤
            2 * Real.exp (-(n : ℝ) * finiteSampleRateObj n k (Vn n) normO ε s) :=
          (hp_le n hn).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
        have hlog := Real.log_le_log hp_pos hp_bound
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
        refine EReal.coe_le_coe_iff.mpr ?_
        dsimp [u]
        rw [sub_div' hn_pos.ne']
        rw [div_le_div_iff_of_pos_right hn_pos]
        linarith
    have hu_lim : Tendsto u atTop (𝓝 (asymptoticRateObj k V normO ε s)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * Vn n / 2) * s ^ 2) atTop
          (𝓝 ((V / 2) * s ^ 2)) :=
        (hlim.div_const 2).mul_const (s ^ 2)
      have h2 : Tendsto (fun n : ℕ ↦
          s * ε - ((n : ℝ) * Vn n / 2) * s ^ 2 - auxPenaltyPsi k normO s) atTop
          (𝓝 (asymptoticRateObj k V normO ε s)) := by
        rw [asymptoticRateObj_apply]
        exact (tendsto_const_nhds.sub h1).sub tendsto_const_nhds
      have h3 := h2.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
      simpa [u, finiteSampleRateObj_apply] using h3
    have hu_ereal :
        Tendsto (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop
          (𝓝 ((asymptoticRateObj k V normO ε s : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hu_lim
    rw [← hu_ereal.liminf_eq]
    exact Filter.liminf_le_liminf hle_ev
  generalize hM : Filter.liminf (fun n : ℕ ↦ negScaledLogProb n (p n)) atTop = M at hpoint ⊢
  induction M using EReal.rec with
  | bot =>
    have h0 := hpoint 0 (zero_mem_rateDomain hk hO)
    rw [asymptoticRateObj_zero] at h0
    exact absurd h0 (by simp)
  | coe m =>
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [asymptoticRateI_def]
    refine csSup_le ⟨_, ⟨0, zero_mem_rateDomain hk hO, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hpoint s hs)
  | top => exact le_top

end AsymptoticRateLDP

/-! ### Moderate Deviation Principle Core Estimates -/

section ModerateDeviationCore

/-- Extended-real scaled log probability `(scale)⁻¹ log p ∈ EReal`, sending `p ≤ 0` to `⊥` (`-∞`)
so zero-probability tail events satisfy logarithmic upper bounds without `Real.log 0 = 0` junk. -/
def scaledLogProb (scale p : ℝ) : EReal :=
  if p ≤ 0 then ⊥ else ((Real.log p / scale : ℝ) : EReal)

theorem scaledLogProb_def (scale p : ℝ) :
    scaledLogProb scale p =
      if p ≤ 0 then ⊥ else ((Real.log p / scale : ℝ) : EReal) := by
  rfl

@[simp]
theorem scaledLogProb_zero (scale : ℝ) : scaledLogProb scale 0 = ⊥ := by
  simp [scaledLogProb_def]

theorem scaledLogProb_of_pos (scale : ℝ) {p : ℝ} (hp : 0 < p) :
    scaledLogProb scale p = ((Real.log p / scale : ℝ) : EReal) := by
  rw [scaledLogProb_def, ite_eq_right_iff.mpr fun h ↦ absurd hp (not_lt.mpr h)]

/-- Core finite-sample / asymptotic moderate-deviation rate lower bound along any variance sequence
satisfying `|Vn_n - V / n| ≤ C_var / n^2` (`\label{theo:mod_dev_conc}`, lines 1956–1977). -/
theorem moderate_deviation_rate_ge_of_var_approx {k : ℕ} {normO V C_var : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) (hV : 0 < V) (hCvar : 0 ≤ C_var)
    {Vn ε : ℕ → ℝ}
    (hVn_nonneg : ∀ n, k ≤ n → 0 ≤ Vn n)
    (hVn_approx : ∀ n, k ≤ n → |Vn n - (1 / (n : ℝ)) * V| ≤ C_var / (n : ℝ) ^ 2)
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hε_zero : Tendsto ε atTop (𝓝 0)) :
    let C₁ := (256 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3) / V ^ 2
    let C₂ := (2 * C_var) / V
    0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∃ N₀ : ℕ, k ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ((n : ℝ) * (ε n) ^ 2 / (2 * V)) * (1 - C₁ * ε n - C₂ / (n : ℝ)) ≤
        (n : ℝ) * finiteSampleRateI n k (Vn n) normO (ε n) := by
  intro C₁ C₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨hC₁, hC₂, ?_⟩
  have hlim_var : Tendsto (fun n : ℕ ↦ C_var / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C_var
  have hev1 : ∀ᶠ n : ℕ in atTop, C_var / (n : ℝ) ≤ V / 2 :=
    (tendsto_order.mp hlim_var).2 (V / 2) (by positivity) |>.mono fun _ h ↦ h.le
  have hrad_target : 0 < V / (8 * Real.exp 1 * (k : ℝ) ^ 2 * normO) := by positivity
  have hev2 : ∀ᶠ n : ℕ in atTop, ε n ≤ V / (8 * Real.exp 1 * (k : ℝ) ^ 2 * normO) :=
    (tendsto_order.mp hε_zero).2 _ hrad_target |>.mono fun _ h ↦ h.le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev2
  refine ⟨max k (max N₁ N₂), le_max_left _ _, fun n hn ↦ ?_⟩
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  have h1n : 1 ≤ n := hk.trans hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h1n
  have hN₁n : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right k _).trans hn)
  have hN₂n : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right k _).trans hn)
  have hεn_pos : 0 < ε n := hε_pos n h1n
  let W := (n : ℝ) * Vn n
  have hW_diff : |W - V| ≤ C_var / (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hVn_approx n hkn) hn_pos.le
    have hrew1 : (n : ℝ) * |Vn n - (1 / (n : ℝ)) * V| = |W - V| := by
      calc (n : ℝ) * |Vn n - (1 / (n : ℝ)) * V|
          = |(n : ℝ)| * |Vn n - (1 / (n : ℝ)) * V| := by rw [abs_of_pos hn_pos]
        _ = |(n : ℝ) * (Vn n - (1 / (n : ℝ)) * V)| := (abs_mul _ _).symm
        _ = |W - V| := by congr 1; dsimp [W]; field_simp [hn_pos.ne']
    have hrew2 : (n : ℝ) * (C_var / (n : ℝ) ^ 2) = C_var / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rwa [hrew1, hrew2] at h
  have hW_ge : V / 2 ≤ W := by
    have h := (abs_le.mp hW_diff).1
    have hcv := hN₁ n hN₁n
    linarith
  have hW_le : W - V ≤ C_var / (n : ℝ) := (abs_le.mp hW_diff).2
  have hW_pos : 0 < W := by linarith
  let sn := ε n / W
  have hsn_pos : 0 < sn := div_pos hεn_pos hW_pos
  have hsn_le_eps : sn ≤ (2 * ε n) / V := by
    dsimp [sn]
    rw [div_le_div_iff₀ hW_pos hV]
    nlinarith
  have hsn_rad : 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO * sn ≤ 1 / 2 := by
    have heps_le := hN₂ n hN₂n
    have hm := mul_le_mul_of_nonneg_left hsn_le_eps
      (by positivity : 0 ≤ 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO)
    have hbound2 :
        (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO) * ((2 * ε n) / V) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hV]
      have hden_pos : 0 < 8 * Real.exp 1 * (k : ℝ) ^ 2 * normO := by positivity
      have heps' := (le_div_iff₀ hden_pos).mp heps_le
      linarith
    exact hm.trans hbound2
  have hB_pos : 0 < 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO := by positivity
  have hsn_mem : sn ∈ Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO)) := by
    refine ⟨hsn_pos.le, (lt_div_iff₀' hB_pos).mpr ?_⟩
    linarith
  have hI_ge := le_finiteSampleRateI (n := n) (ε := ε n) (hVn_nonneg n hkn) hO.le hsn_mem
  rw [finiteSampleRateObj_apply] at hI_ge
  let C₀ := 16 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hpsi_le : auxPenaltyPsi k normO sn ≤ C₀ * sn ^ 3 :=
    auxPenaltyPsi_le_cubic_of_le hO.le hsn_pos.le hsn_rad
  have hquad_eq : sn * ε n - ((n : ℝ) * Vn n / 2) * sn ^ 2 = (ε n) ^ 2 / (2 * W) := by
    change (ε n / W) * ε n - (W / 2) * (ε n / W) ^ 2 = (ε n) ^ 2 / (2 * W)
    field_simp [hW_pos.ne']
    ring
  have hsn_cub : C₀ * sn ^ 3 ≤ (8 * C₀ / V ^ 3) * (ε n) ^ 3 := by
    have hpow := pow_le_pow_left₀ hsn_pos.le hsn_le_eps 3
    have hm := mul_le_mul_of_nonneg_left hpow hC₀_nonneg
    calc C₀ * sn ^ 3 ≤ C₀ * ((2 * ε n) / V) ^ 3 := hm
      _ = (8 * C₀ / V ^ 3) * (ε n) ^ 3 := by ring
  have hrec : (1 / (2 * V)) * (1 - C₂ / (n : ℝ)) ≤ 1 / (2 * W) := by
    dsimp [C₂]
    rw [show (1 / (2 * V)) * (1 - 2 * C_var / V / (n : ℝ)) =
        1 / (2 * V) - C_var / (V ^ 2 * (n : ℝ)) by field_simp [hV.ne', hn_pos.ne']]
    have hdiff : 1 / (2 * V) - 1 / (2 * W) ≤ C_var / (V ^ 2 * (n : ℝ)) := by
      have h1 : 1 / (2 * V) - 1 / (2 * W) = (W - V) / (2 * V * W) := by
        field_simp [hV.ne', hW_pos.ne']
      rw [h1]
      have hden_ge : V ^ 2 ≤ 2 * V * W := by nlinarith
      calc (W - V) / (2 * V * W)
          ≤ (C_var / (n : ℝ)) / (2 * V * W) :=
            div_le_div_of_nonneg_right hW_le (by positivity)
        _ = C_var / ((2 * V * W) * (n : ℝ)) := by rw [div_div, mul_comm]
        _ ≤ C_var / (V ^ 2 * (n : ℝ)) := by
            rcases hCvar.eq_or_lt with rfl | hC_pos
            · simp
            · exact div_le_div_of_nonneg_left hC_pos.le (by positivity)
                (mul_le_mul_of_nonneg_right hden_ge hn_pos.le)
    linarith
  have hquad_lb :
      ((n : ℝ) * (ε n) ^ 2 / (2 * V)) * (1 - C₂ / (n : ℝ)) ≤
        (n : ℝ) * ((ε n) ^ 2 / (2 * W)) := by
    have hm := mul_le_mul_of_nonneg_left hrec (by positivity : 0 ≤ (n : ℝ) * (ε n) ^ 2)
    calc ((n : ℝ) * (ε n) ^ 2 / (2 * V)) * (1 - C₂ / (n : ℝ))
        = ((n : ℝ) * (ε n) ^ 2) * ((1 / (2 * V)) * (1 - C₂ / (n : ℝ))) := by ring
      _ ≤ ((n : ℝ) * (ε n) ^ 2) * (1 / (2 * W)) := hm
      _ = (n : ℝ) * ((ε n) ^ 2 / (2 * W)) := by ring
  have hcub_eq :
      (n : ℝ) * ((8 * C₀ / V ^ 3) * (ε n) ^ 3) =
        ((n : ℝ) * (ε n) ^ 2 / (2 * V)) * (C₁ * ε n) := by
    dsimp [C₁, C₀]
    field_simp [hV.ne']
    ring
  have hobj_ge :
      (ε n) ^ 2 / (2 * W) - (8 * C₀ / V ^ 3) * (ε n) ^ 3 ≤
        finiteSampleRateI n k (Vn n) normO (ε n) := by
    linarith
  have hn_mul := mul_le_mul_of_nonneg_left hobj_ge hn_pos.le
  rw [mul_sub, hcub_eq] at hn_mul
  linarith

/-- Scaled logarithmic MDP upper bound from a moderate-deviation exponential tail inequality
(`\label{theo:mod_dev_conc}`, line 1981). -/
theorem limsup_scaledLogProb_le_of_mod_dev {V C₁ C₂ : ℝ} (hV : 0 < V)
    {p ε : ℕ → ℝ} {N₀ : ℕ}
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (h_div : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ 2) atTop atTop)
    (hp_bound : ∀ n, max N₀ 1 ≤ n →
      p n ≤ 2 * Real.exp (-(((n : ℝ) * (ε n) ^ 2) / (2 * V)) *
        (1 - C₁ * ε n - C₂ / (n : ℝ)))) :
    Filter.limsup (fun n : ℕ ↦ scaledLogProb ((n : ℝ) * (ε n) ^ 2) (p n)) atTop ≤
      ((-1 / (2 * V) : ℝ) : EReal) := by
  let u : ℕ → ℝ := fun n ↦
    Real.log 2 / ((n : ℝ) * (ε n) ^ 2) -
      (1 / (2 * V)) * (1 - C₁ * ε n - C₂ / (n : ℝ))
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      scaledLogProb ((n : ℝ) * (ε n) ^ 2) (p n) ≤ ((u n : ℝ) : EReal) := by
    refine eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have h1n : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h1n
    have hεn_pos : 0 < ε n := hε_pos n h1n
    have hscale_pos : 0 < (n : ℝ) * (ε n) ^ 2 := by positivity
    rw [scaledLogProb_def]
    split_ifs with hp0
    · exact bot_le
    · have hp_pos : 0 < p n := not_le.mp hp0
      have hlog := Real.log_le_log hp_pos (hp_bound n hn)
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [div_le_iff₀ hscale_pos]
      dsimp [u]
      have hrew :
          (Real.log 2 / ((n : ℝ) * (ε n) ^ 2) -
              (1 / (2 * V)) * (1 - C₁ * ε n - C₂ / (n : ℝ))) *
            ((n : ℝ) * (ε n) ^ 2) =
          Real.log 2 - ((n : ℝ) * (ε n) ^ 2 / (2 * V)) * (1 - C₁ * ε n - C₂ / (n : ℝ)) := by
        field_simp [hscale_pos.ne', hV.ne']
      linarith
  have hu_lim : Tendsto u atTop (𝓝 (-1 / (2 * V))) := by
    have hlog2 : Tendsto (fun n : ℕ ↦ Real.log 2 / ((n : ℝ) * (ε n) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_div
    have h1 : Tendsto (fun n : ℕ ↦ C₁ * ε n) atTop (𝓝 0) := by
      simpa using hε_zero.const_mul C₁
    have h2 : Tendsto (fun n : ℕ ↦ C₂ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C₂
    have h3 : Tendsto (fun n : ℕ ↦ 1 - C₁ * ε n - C₂ / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub h1).sub h2
    have h4 := hlog2.sub (h3.const_mul (1 / (2 * V)))
    simpa [u, neg_div] using h4
  have hu_ereal :
      Tendsto (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop (𝓝 ((-1 / (2 * V) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hu_lim
  rw [← hu_ereal.limsup_eq]
  exact Filter.limsup_le_limsup hle_ev

/-- **Canonical polynomial moderate-deviation scaling** `ε_n = n^{-α}` for `1 / 3 < α < 1 / 2`
(`\label{theo:mod_dev_conc}`, line 1943): verifies `∀ n ≥ 1, 0 < n^{-α}`, `n^{-α} → 0`,
`n (n^{-α})^2 → +∞`, and `n (n^{-α})^3 → 0`. -/
theorem moderate_deviation_rpow_conditions {α : ℝ} (hα₁ : 1 / 3 < α) (hα₂ : α < 1 / 2) :
    (∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ (-α)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-α)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (-α)) ^ 2) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (-α)) ^ 3) atTop (𝓝 0) := by
  have hα_pos : 0 < α := by linarith
  refine ⟨fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-α),
    (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop, ?_, ?_⟩
  · have hexp : 0 < 1 - 2 * α := by linarith
    refine ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).congr' ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc (n : ℝ) ^ (1 - 2 * α)
        = (n : ℝ) ^ ((1 : ℝ) + (-2 * α)) := by ring_nf
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 * α) := Real.rpow_add hn_pos _ _
      _ = (n : ℝ) * ((n : ℝ) ^ (-α)) ^ (2 : ℝ) := by
          rw [Real.rpow_one, show -2 * α = (-α) * 2 by ring,
            Real.rpow_mul hn_pos.le (-α) 2]
      _ = (n : ℝ) * ((n : ℝ) ^ (-α)) ^ (2 : ℕ) := by norm_cast
  · have hexp : 0 < 3 * α - 1 := by linarith
    refine ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).congr' ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc (n : ℝ) ^ (-(3 * α - 1))
        = (n : ℝ) ^ ((1 : ℝ) + (-3 * α)) := by ring_nf
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-3 * α) := Real.rpow_add hn_pos _ _
      _ = (n : ℝ) * ((n : ℝ) ^ (-α)) ^ (3 : ℝ) := by
          rw [Real.rpow_one, show -3 * α = (-α) * 3 by ring,
            Real.rpow_mul hn_pos.le (-α) 3]
      _ = (n : ℝ) * ((n : ℝ) ^ (-α)) ^ (3 : ℕ) := by norm_cast

end ModerateDeviationCore

/-! ### Main Polynomial U-Statistic Theorems 2 and 3 -/

section PolynomialLDPAndMDP

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private lemma nonempty_of_isDensityMatrix {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    Nonempty d := by
  by_contra h
  rw [not_nonempty_iff] at h
  have htr := hρ.trace
  simp [Matrix.trace] at htr

private lemma one_le_maxDeg_of_qVar_polyGrad_pos {P : InterleavedPoly d} {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hV : 0 < qVar ρ (polyGrad P ρ)) : 1 ≤ P.maxDeg := by
  by_contra hdeg
  have hk0 : P.maxDeg = 0 := by omega
  have hnil : P.terms = [] := by
    cases hts : P.terms with
    | nil => rfl
    | cons t _ =>
      have := P.deg_le t (hts ▸ List.mem_cons_self)
      omega
  have hgrad0 : polyGrad P ρ = 0 := by simp [polyGrad_def, hnil]
  have hvar0 : qVar ρ (polyGrad P ρ) = 0 := by
    rw [hgrad0, show (0 : Matrix d d ℂ) = (0 : ℝ) • 1 by simp,
      qVar_eq_zero_of_eq_smul_one hρ.trace rfl]
  linarith

private lemma norm_genericSymKernel_pos_of_qVar_polyGrad_pos {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hV : 0 < qVar ρ (polyGrad P ρ)) : 0 < ‖genericSymKernel P‖ := by
  have : Nonempty d := nonempty_of_isDensityMatrix hρ
  have hk1 : 1 ≤ P.maxDeg := one_le_maxDeg_of_qVar_polyGrad_pos hρ hV
  refine norm_pos_iff.mpr fun hK0 ↦ ?_
  rcases P with ⟨c₀, k, terms, deg_le⟩
  dsimp at hk1 hK0 hV
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  let Q : InterleavedPoly d := ⟨c₀, m + 1, terms, deg_le⟩
  have hm := firstMarginalKernel_genericSymKernel (P := Q) rfl hP hρ.isHermitian hρ.trace
  have hfm0 : firstMarginalKernel (genericSymKernel Q) ρ = 0 := by
    change firstMarginalKernel (genericSymKernel ⟨c₀, m + 1, terms, deg_le⟩) ρ = 0
    rw [hK0, firstMarginalKernel_zero]
  change (m + 1 : ℂ) • firstMarginalKernel (genericSymKernel Q) ρ =
    polyGrad Q ρ + polyPaddingShift Q ρ • 1 at hm
  rw [hfm0, smul_zero] at hm
  have hc : polyPaddingShift Q ρ = ((polyPaddingShift Q ρ).re : ℂ) :=
    Complex.ext rfl (polyPaddingShift_im_eq_zero (P := Q) rfl hP hρ.isHermitian hρ.trace)
  have hgrad : polyGrad Q ρ = (-(polyPaddingShift Q ρ).re) • (1 : Matrix d d ℂ) := by
    have h1 : polyGrad Q ρ = -(polyPaddingShift Q ρ • (1 : Matrix d d ℂ)) :=
      eq_neg_of_add_eq_zero_left hm.symm
    rw [h1, hc]
    ext i j
    simp [Complex.real_smul]
  have hvar0 : qVar ρ (polyGrad Q ρ) = 0 := qVar_eq_zero_of_eq_smul_one hρ.trace hgrad
  exact hV.ne' hvar0

/-- **Theorem 2: Asymptotic variance-sensitive concentration**
(`\label{thm:large_deviation_lower_bound}`, `main.tex` lines 1814–1820): for any real-valued
interleaved polynomial functional `P`, density matrix `ρ` with non-degenerate gradient variance
`0 < Var_ρ(∇f(ρ))`, and precision `0 < ε`, the large-deviation rate function `I(ε)` is strictly
positive and lower-bounds `liminf_{n → ∞} -n⁻¹ log Pr(|Z_{U_{n,k}} - f(ρ)| ≥ ε)`. -/
theorem large_deviation_lower_bound {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hV : 0 < qVar ρ (polyGrad P ρ)) {ε : ℝ} (hε : 0 < ε) :
    0 < asymptoticRateI P.maxDeg (qVar ρ (polyGrad P ρ)) ‖genericSymKernel P‖ ε ∧
      ((asymptoticRateI P.maxDeg (qVar ρ (polyGrad P ρ)) ‖genericSymKernel P‖ ε : ℝ) : EReal) ≤
        Filter.liminf (fun n : ℕ ↦
          negScaledLogProb n
            (bornTailProb (ρ.kroneckerPower (Fin n))
              (isHermitian_uStat (isHermitian_genericSymKernel P))
              (fun z ↦ ε ≤ |z - RCLike.re (evalPoly P ρ)|))) atTop := by
  have : Nonempty d := nonempty_of_isDensityMatrix hρ
  have hk : 1 ≤ P.maxDeg := one_le_maxDeg_of_qVar_polyGrad_pos hρ hV
  have hO : 0 < ‖genericSymKernel P‖ := norm_genericSymKernel_pos_of_qVar_polyGrad_pos hP hρ hV
  refine ⟨asymptoticRateI_pos hk hO hV.le hε, ?_⟩
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hk
  have hlim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (uStat n (genericSymKernel P)))
      atTop (𝓝 (qVar ρ (polyGrad P ρ))) := by
    refine tendsto_mul_qVar_permInvariant_eq_qVar_polyGrad hm_eq hP hρ
      (fun n ↦ uStat n (genericSymKernel P))
      (fun n _ ↦ isHermitian_uStat (isHermitian_genericSymKernel P))
      (fun n _ ↦ isPermInvariant_uStat (isPermInvariant_genericSymKernel P))
      fun n hn σ hσ ↦ ?_
    rw [qExpect_uStat (hm_eq ▸ hn) hσ.trace]
    exact qExpect_genericSymKernel hP hσ.isHermitian hσ.trace
  exact liminf_negScaledLogProb_ge_asymptoticRateI hk hO
    (fun n _ ↦ qVar_nonneg (kroneckerPower_isDensityMatrix hρ)
      (isHermitian_uStat (isHermitian_genericSymKernel P)))
    (fun n hn ↦ two_sided_concentration_poly hk hn hP hρ hO ε) hlim

/-- **Theorem 3 (Part 1): Moderate Deviation Bound** (`\label{theo:mod_dev_conc}`, `main.tex`
lines 1940–1942 & 1981): for a real-valued polynomial functional `P` with `0 < Var_ρ(∇f(ρ))` and
a positive sequence `ε_n → 0` with `n ε_n^2 → +∞`, the two-sided quantum U-statistic failure
probability satisfies the finite-sample moderate-deviation bound with explicit `O(ε_n)` and
`O(n⁻¹)` corrections and obeys the Gaussian MDP upper rate `-1 / (2 Var_ρ(∇f(ρ)))`. -/
theorem moderate_deviation_bound {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hV : 0 < qVar ρ (polyGrad P ρ)) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (h_div : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ 2) atTop atTop) :
    (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∃ N₀ : ℕ, P.maxDeg ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      bornTailProb (ρ.kroneckerPower (Fin n))
          (isHermitian_uStat (isHermitian_genericSymKernel P))
          (fun z ↦ ε n ≤ |z - RCLike.re (evalPoly P ρ)|) ≤
        2 * Real.exp (-(((n : ℝ) * (ε n) ^ 2) / (2 * qVar ρ (polyGrad P ρ))) *
          (1 - C₁ * ε n - C₂ / (n : ℝ)))) ∧
      Filter.limsup (fun n : ℕ ↦
        scaledLogProb ((n : ℝ) * (ε n) ^ 2)
          (bornTailProb (ρ.kroneckerPower (Fin n))
            (isHermitian_uStat (isHermitian_genericSymKernel P))
            (fun z ↦ ε n ≤ |z - RCLike.re (evalPoly P ρ)|))) atTop ≤
        ((-1 / (2 * qVar ρ (polyGrad P ρ)) : ℝ) : EReal) := by
  have : Nonempty d := nonempty_of_isDensityMatrix hρ
  have hk : 1 ≤ P.maxDeg := one_le_maxDeg_of_qVar_polyGrad_pos hρ hV
  have hO : 0 < ‖genericSymKernel P‖ := norm_genericSymKernel_pos_of_qVar_polyGrad_pos hP hρ hV
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨C_var, hCvar, hvar_approx_raw⟩ := qVar_permInvariant_eq_grad_add_O_inv_sq hm_eq hP hρ
  have hVn_approx : ∀ n : ℕ, P.maxDeg ≤ n →
      |qVar (ρ.kroneckerPower (Fin n)) (uStat n (genericSymKernel P)) -
        (1 / (n : ℝ)) * qVar ρ (polyGrad P ρ)| ≤ C_var / (n : ℝ) ^ 2 := by
    intro n hn
    exact hvar_approx_raw n (hm_eq ▸ hn) (uStat n (genericSymKernel P))
      (isHermitian_uStat (isHermitian_genericSymKernel P))
      (isPermInvariant_uStat (isPermInvariant_genericSymKernel P)) fun σ hσ ↦ by
        rw [qExpect_uStat hn hσ.trace]
        exact qExpect_genericSymKernel hP hσ.isHermitian hσ.trace
  have hVn_nonneg : ∀ n : ℕ, P.maxDeg ≤ n →
      0 ≤ qVar (ρ.kroneckerPower (Fin n)) (uStat n (genericSymKernel P)) :=
    fun n _ ↦ qVar_nonneg (kroneckerPower_isDensityMatrix hρ)
      (isHermitian_uStat (isHermitian_genericSymKernel P))
  obtain ⟨hC₁, hC₂, N₀, hN₀_deg, hrate⟩ :=
    moderate_deviation_rate_ge_of_var_approx hk hO hV hCvar hVn_nonneg hVn_approx hε_pos hε_zero
  let C₁ := (256 * Real.exp 1 ^ 3 * (P.maxDeg : ℝ) ^ 4 * ‖genericSymKernel P‖ ^ 3) /
    (qVar ρ (polyGrad P ρ)) ^ 2
  let C₂ := (2 * C_var) / qVar ρ (polyGrad P ρ)
  have hp_bound : ∀ n : ℕ, N₀ ≤ n →
      bornTailProb (ρ.kroneckerPower (Fin n))
          (isHermitian_uStat (isHermitian_genericSymKernel P))
          (fun z ↦ ε n ≤ |z - RCLike.re (evalPoly P ρ)|) ≤
        2 * Real.exp (-(((n : ℝ) * (ε n) ^ 2) / (2 * qVar ρ (polyGrad P ρ))) *
          (1 - C₁ * ε n - C₂ / (n : ℝ))) := by
    intro n hn
    have hkn : P.maxDeg ≤ n := hN₀_deg.trans hn
    have h2s := two_sided_concentration_poly hk hkn hP hρ hO (ε n)
    have hr := hrate n hn
    exact h2s.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  refine ⟨⟨C₁, C₂, hC₁, hC₂, N₀, hN₀_deg, hp_bound⟩, ?_⟩
  exact limsup_scaledLogProb_le_of_mod_dev hV hε_pos hε_zero h_div
    fun n hn ↦ hp_bound n ((le_max_left N₀ 1).trans hn)

/-- **Theorem 3 (Part 2): Purely Gaussian Moderate Deviation Regime under `n ε_n^3 → 0`**
(`\label{theo:mod_dev_conc}`, `main.tex` lines 1943 & 1980–1982): when additionally
`n ε_n^3 → 0` (e.g. `ε_n = n^{-α}` for `1 / 3 < α < 1 / 2`), the `O(n ε_n^3)` and `O(ε_n^2)`
additive errors in the exponent vanish strictly (`r_n → 0`), leaving a purely Gaussian tail
`2 exp(- n ε_n^2 / (2 Var_ρ(∇f(ρ))) + r_n)` and Gaussian MDP rate `-1 / (2 Var_ρ(∇f(ρ)))`. -/
theorem moderate_deviation_gaussian_rate {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hV : 0 < qVar ρ (polyGrad P ρ)) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (h_div : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ 2) atTop atTop)
    (h_cub : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ 3) atTop (𝓝 0)) :
    (∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      bornTailProb (ρ.kroneckerPower (Fin n))
          (isHermitian_uStat (isHermitian_genericSymKernel P))
          (fun z ↦ ε n ≤ |z - RCLike.re (evalPoly P ρ)|) ≤
        2 * Real.exp (-((n : ℝ) * (ε n) ^ 2) / (2 * qVar ρ (polyGrad P ρ)) + r n)) ∧
      Filter.limsup (fun n : ℕ ↦
        scaledLogProb ((n : ℝ) * (ε n) ^ 2)
          (bornTailProb (ρ.kroneckerPower (Fin n))
            (isHermitian_uStat (isHermitian_genericSymKernel P))
            (fun z ↦ ε n ≤ |z - RCLike.re (evalPoly P ρ)|))) atTop ≤
        ((-1 / (2 * qVar ρ (polyGrad P ρ)) : ℝ) : EReal) := by
  obtain ⟨⟨C₁, C₂, _, _, N₀, _, hp_bound⟩, hlimsup⟩ :=
    moderate_deviation_bound hP hρ hV hε_pos hε_zero h_div
  let V := qVar ρ (polyGrad P ρ)
  let r : ℕ → ℝ := fun n ↦
    (C₁ / (2 * V)) * ((n : ℝ) * (ε n) ^ 3) + (C₂ / (2 * V)) * (ε n) ^ 2
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (C₁ / (2 * V)) * ((n : ℝ) * (ε n) ^ 3)) atTop (𝓝 0) := by
      simpa using h_cub.const_mul (C₁ / (2 * V))
    have hsq : Tendsto (fun n : ℕ ↦ (ε n) ^ 2) atTop (𝓝 0) := by
      simpa using hε_zero.pow 2
    have h2 : Tendsto (fun n : ℕ ↦ (C₂ / (2 * V)) * (ε n) ^ 2) atTop (𝓝 0) := by
      simpa using hsq.const_mul (C₂ / (2 * V))
    simpa [r] using h1.add h2
  refine ⟨⟨r, hr_zero, eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩⟩, hlimsup⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hn)
  refine (hp_bound n ((le_max_left N₀ 1).trans hn)).trans ?_
  have hexp_eq :
      -(((n : ℝ) * (ε n) ^ 2) / (2 * V)) * (1 - C₁ * ε n - C₂ / (n : ℝ)) =
        -((n : ℝ) * (ε n) ^ 2) / (2 * V) + r n := by
    dsimp [r]
    field_simp [hV.ne', hn_pos.ne']
    ring
  rw [hexp_eq]

end PolynomialLDPAndMDP

end Papers.arxiv_2609_08745
