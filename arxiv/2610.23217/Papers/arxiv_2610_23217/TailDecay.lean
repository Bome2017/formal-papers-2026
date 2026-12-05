module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.ShapeTransition
public import Papers.arxiv_2610_23217.GeneralTailDecay
public import Papers.arxiv_2610_23217.StretchedExpTailDecay
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.PDF

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Large-`n` Asymptotic Power-Law Decay of Record-Maximum Covariance

This module formalizes the large-`n` asymptotic power-law decay `C_q(n) ~ n^{-ν}` for canonical
exponential (`ProbabilityTheory.exponentialPDFReal 1`), stretched-exponential / Weibull
(`TauCeti.Probability.weibullPDFReal γ 1`), and generalized Pareto / Lomax
(`TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)`) parent distributions in Majumdar,
Sabhapandit, and Schehr (`arXiv:2610.23217v1`), specializing the general asymptotic results from
`Papers.«arxiv-2610.23217».GeneralTailDecay` and
`Papers.«arxiv-2610.23217».StretchedExpTailDecay`.

## Main declarations

- `Papers.«arxiv-2610.23217».tendsto_nat_mul_explicitRecordMaxCov_exponentialPDFReal`: exact
  `1 / n` scaling `n * C_q(n) → q / (1 - q)` (`ν = 1`) for
  `ProbabilityTheory.exponentialPDFReal 1`.
- `Papers.«arxiv-2610.23217».integrableOn_weibullPDFReal_Ioi`,
  `Papers.«arxiv-2610.23217».integral_weibullPDFReal_Ioi_eq_one`,
  `Papers.«arxiv-2610.23217».wetSurvival_weibullPDFReal`,
  `Papers.«arxiv-2610.23217».wetCdf_weibullPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_neg_log_weibullPDFReal_div_rpow`,
  `Papers.«arxiv-2610.23217».integrableOn_wetSurvival_weibullPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_log_explicitRecordMaxCov_weibullPDFReal_div_log`: canonical
  Weibull density `TauCeti.Probability.weibullPDFReal γ 1` (`γ > 0`), survival/CDF formulas, tail
  asymptotic, and logarithmic decay exponent `log C_q(n) / log n → -1` (`ν = 1`).
- `Papers.«arxiv-2610.23217».generalizedParetoPDFReal_eq_lomax`,
  `Papers.«arxiv-2610.23217».integrableOn_generalizedParetoPDFReal_Ioi`,
  `Papers.«arxiv-2610.23217».integral_generalizedParetoPDFReal_Ioi_eq_one`,
  `Papers.«arxiv-2610.23217».wetSurvival_generalizedParetoPDFReal`,
  `Papers.«arxiv-2610.23217».wetCdf_generalizedParetoPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_generalizedParetoPDFReal_mul_rpow`,
  `Papers.«arxiv-2610.23217».integrableOn_wetSurvival_generalizedParetoPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_rpow_mul_explicitRecordMaxCov_generalizedParetoPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_log_explicitRecordMaxCov_generalizedParetoPDFReal_div_log`:
  generalized Pareto / Lomax density
  `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`) and exact scaling
  `n^{1 - 1 / μ} C_q(n) → (q / (1 - q)^{1 - 1 / μ}) (1 / μ) Γ(1 - 1 / μ)` (`ν = 1 - 1 / μ`).

## Source correspondence

- `Draft_prl_sub.tex`, Main Text (line 122, asymptotic decay `C_q(n) ~ n^{-ν}` across exponential,
  stretched-exponential/Weibull, and Pareto tails).

-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_23217

/-! ### 1. Exponential Tail (`ν = 1`) -/

private lemma summable_nat_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := by
  let r : ℝ := (1 + q) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hqr : q / r < 1 := (div_lt_one hr0).mpr (by dsimp only [r]; linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_self_mul_const_pow_of_lt_one (div_nonneg hq0 hr0.le) hqr).eventually
      (gt_mem_nhds zero_lt_one))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hr0.le hr1).comp_injective (add_left_injective N))
  have hlt : ((k + N : ℕ) : ℝ) * (q / r) ^ (k + N) ≤ 1 :=
    (hN (k + N) (Nat.le_add_left N k)).le
  rwa [div_pow, ← mul_div_assoc, div_le_one (pow_pos hr0 _)] at hlt

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ) (c : ι → ℝ)
    (ht : ∀ i ∈ s, Tendsto (g i) atTop (nhds (c i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (ht a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ ht i (Finset.mem_insert.mpr (Or.inr hi)))

/-- Large-`n` `1 / n` asymptotic decay (`ν = 1`) for `ProbabilityTheory.exponentialPDFReal 1`:
`n * C_q(n) → q / (1 - q)` as `n → ∞` (line 122). -/
theorem tendsto_nat_mul_explicitRecordMaxCov_exponentialPDFReal {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * explicitRecordMaxCov q (ProbabilityTheory.exponentialPDFReal 1) n)
      atTop (nhds (q / (1 - q))) := by
  let F : ℕ → ℕ → ℝ := fun n k ↦
    if k ∈ Finset.Icc 1 n then
      q ^ k * (((n : ℝ) / (k : ℝ)) *
        ∑ j ∈ Finset.Icc (n - k + 1) n, (1 - q ^ j) / (j : ℝ))
    else 0
  let G : ℕ → ℝ := fun k ↦ if 1 ≤ k then q ^ k else 0
  have heq_tsum : ∀ n : ℕ,
      (n : ℝ) * explicitRecordMaxCov q (ProbabilityTheory.exponentialPDFReal 1) n =
        ∑' k : ℕ, F n k := fun n ↦ by
    rw [explicitRecordMaxCov_exponentialPDFReal, Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n,
        (n : ℝ) * ((q ^ k / (k : ℝ)) * ∑ j ∈ Finset.Icc (n - k + 1) n, (1 - q ^ j) / (j : ℝ)) =
        ∑ k ∈ Finset.Icc 1 n, F n k :=
      Finset.sum_congr rfl fun k hk ↦ by simp only [F, hk, ↓reduceIte]; ring
    rw [hsum_eq, tsum_eq_sum (s := Finset.Icc 1 n) fun k hk ↦ by
      simp only [F, hk, ↓reduceIte]]
  have hG_sum : ∑' k : ℕ, G k = q / (1 - q) := by
    have hgeom : HasSum (fun k : ℕ ↦ q * q ^ k) (q / (1 - q)) := by
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
    have hG_has : HasSum G (q / (1 - q)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, show G 0 = 0 by simp [G], sub_zero]
      convert hgeom using 1; ext k; simp [G, pow_succ']
    exact hG_has.tsum_eq
  simp_rw [heq_tsum, ← hG_sum]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℕ ↦ 2 * (k : ℝ) * q ^ k) ?_ ?_ ?_
  · simpa [mul_assoc] using (summable_nat_mul_geom hq0.le hq1).mul_left 2
  · intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [F, G]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [show G k = q ^ k by simp [G, hk1]]
      have hev : ∀ᶠ n : ℕ in atTop,
          F n k = q ^ k * ((1 / (k : ℝ)) *
            ∑ i ∈ Finset.range k,
              ((n : ℝ) / ((n - k + 1 + i : ℕ) : ℝ)) * (1 - q ^ (n - k + 1 + i))) := by
        filter_upwards [eventually_ge_atTop k] with n hn
        have hmem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, hn⟩
        simp only [F, hmem, ↓reduceIte]
        congr 1
        have hbij : ∑ j ∈ Finset.Icc (n - k + 1) n, (1 - q ^ j) / (j : ℝ) =
            ∑ i ∈ Finset.range k, (1 - q ^ (n - k + 1 + i)) / ((n - k + 1 + i : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun j _ ↦ j - (n - k + 1))
            (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
            (fun i hi ↦ ⟨n - k + 1 + i,
              Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
            (fun j hj ↦ by
              have := Finset.mem_Icc.mp hj
              rw [show n - k + 1 + (j - (n - k + 1)) = j by omega])
        rw [hbij, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [tendsto_congr' hev]
      have hsum_lim : Tendsto (fun n : ℕ ↦
          ∑ i ∈ Finset.range k,
            ((n : ℝ) / ((n - k + 1 + i : ℕ) : ℝ)) * (1 - q ^ (n - k + 1 + i)))
          atTop (nhds (∑ _i ∈ Finset.range k, (1 : ℝ))) := by
        refine tendsto_finset_sum_nhds _ _ _ fun i _ ↦ ?_
        have hratio :
            Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - k + 1 + i : ℕ) : ℝ)) atTop (nhds 1) := by
          have hev_rat : ∀ᶠ n : ℕ in atTop,
              (n : ℝ) / ((n - k + 1 + i : ℕ) : ℝ) =
                (1 + ((1 + i : ℕ) - (k : ℝ)) / (n : ℝ))⁻¹ := by
            filter_upwards [eventually_ge_atTop (max k 1)] with n hn
            have hnk : k ≤ n := le_of_max_le_left hn
            have hnne : (n : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (by have := le_of_max_le_right hn; omega)
            have hcast : ((n - k + 1 + i : ℕ) : ℝ) = (n : ℝ) + ((1 + i : ℕ) - (k : ℝ)) := by
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hnk]; push_cast; ring
            rw [hcast]; field_simp [hnne]
          rw [tendsto_congr' hev_rat]
          have hc : Tendsto (fun n : ℕ ↦ ((1 + i : ℕ) - (k : ℝ)) / (n : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using (tendsto_const_nhds.add hc).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
        have hqpow : Tendsto (fun n : ℕ ↦ 1 - q ^ (n - k + 1 + i)) atTop (nhds 1) := by
          have h1 : Tendsto (fun n : ℕ ↦ n - k + 1 + i) atTop atTop :=
            tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k, fun n hn ↦ by omega⟩
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp h1)
        simpa using hratio.mul hqpow
      have hfull := (hsum_lim.const_mul (1 / (k : ℝ))).const_mul (q ^ k)
      have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      convert hfull using 2
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; field_simp [hkne]
  · refine Filter.Eventually.of_forall fun n k ↦ ?_
    by_cases hmem : k ∈ Finset.Icc 1 n
    · simp only [F, hmem, ↓reduceIte]
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hmem
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hF_nonneg : 0 ≤ q ^ k * (((n : ℝ) / (k : ℝ)) *
          ∑ j ∈ Finset.Icc (n - k + 1) n, (1 - q ^ j) / (j : ℝ)) := by
        refine mul_nonneg (pow_nonneg hq0.le _) (mul_nonneg (by positivity) ?_)
        exact Finset.sum_nonneg fun j _ ↦
          div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) (Nat.cast_nonneg j)
      rw [Real.norm_of_nonneg hF_nonneg]
      have hcard : (Finset.Icc (n - k + 1) n).card = k := by rw [Nat.card_Icc]; omega
      have hsum_le : ∑ j ∈ Finset.Icc (n - k + 1) n, (1 - q ^ j) / (j : ℝ) ≤
          ∑ _j ∈ Finset.Icc (n - k + 1) n, (2 * (k : ℝ) / (n : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Finset.mem_Icc] at hj
        have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnjk : n ≤ 2 * (j * k) := by
          by_cases h2k : 2 * k ≤ n
          · have : j ≤ j * k := Nat.le_mul_of_pos_right j (by omega); omega
          · have : k ≤ j * k := Nat.le_mul_of_pos_left k (by omega); omega
        calc
          (1 - q ^ j) / (j : ℝ) ≤ 1 / (j : ℝ) :=
            div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq0.le _)) hjpos.le
          _ ≤ 2 * (k : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ hjpos (Nat.cast_pos.mpr (by omega))]
            have hcast : (n : ℝ) ≤ 2 * ((j : ℝ) * (k : ℝ)) := by exact_mod_cast hnjk
            linarith
      have hsum_val : ∑ _j ∈ Finset.Icc (n - k + 1) n, (2 * (k : ℝ) / (n : ℝ)) =
          (k : ℝ) * (2 * (k : ℝ) / (n : ℝ)) := by simp [hcard]
      have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
      calc
        q ^ k * (((n : ℝ) / (k : ℝ)) *
            ∑ j ∈ Finset.Icc (n - k + 1) n, (1 - q ^ j) / (j : ℝ))
          ≤ q ^ k * (((n : ℝ) / (k : ℝ)) * ((k : ℝ) * (2 * (k : ℝ) / (n : ℝ)))) := by
            rw [← hsum_val]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (pow_nonneg hq0.le _)
        _ = 2 * (k : ℝ) * q ^ k := by field_simp [hnne, hkne]
    · simp only [F, hmem, ↓reduceIte, norm_zero]; positivity

/-! ### 2. Stretched-Exponential / Weibull Tail (`ν = 1`) -/

/-- Integrability of `TauCeti.Probability.weibullPDFReal γ 1` on `(0, ∞)`. -/
theorem integrableOn_weibullPDFReal_Ioi (γ : ℝ) :
    IntegrableOn (TauCeti.Probability.weibullPDFReal γ 1) (Set.Ioi 0) :=
  (TauCeti.Probability.integrable_weibullPDFReal γ 1).integrableOn

/-- Total wet-day normalization `∫_{0}^{∞} f(x) dx = 1` for
`TauCeti.Probability.weibullPDFReal γ 1` (`γ > 0`). -/
theorem integral_weibullPDFReal_Ioi_eq_one {γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Set.Ioi 0, TauCeti.Probability.weibullPDFReal γ 1 x = 1 := by
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp hx) γ 1,
    TauCeti.Probability.integral_weibullPDFReal hγ zero_lt_one]

/-- Survival function `F̄(M) = exp(-M^γ)` for `TauCeti.Probability.weibullPDFReal γ 1`
(`γ > 0`, `M ≥ 0`). -/
theorem wetSurvival_weibullPDFReal {γ : ℝ} (hγ : 0 < γ) {M : ℝ} (hM : 0 ≤ M) :
    wetSurvival (TauCeti.Probability.weibullPDFReal γ 1) M = Real.exp (-M ^ γ) := by
  rw [wetSurvival_def]
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · rw [integral_weibullPDFReal_Ioi_eq_one hγ, Real.zero_rpow hγ.ne', neg_zero, Real.exp_zero]
  · simpa using TauCeti.Probability.integral_weibullPDFReal_Ioi hγ zero_lt_one hM_pos

/-- Cumulative distribution `F(M) = 1 - exp(-M^γ)` for
`TauCeti.Probability.weibullPDFReal γ 1` (`γ > 0`, `M ≥ 0`). -/
theorem wetCdf_weibullPDFReal {γ : ℝ} (hγ : 0 < γ) {M : ℝ} (hM : 0 ≤ M) :
    wetCdf (TauCeti.Probability.weibullPDFReal γ 1) M = 1 - Real.exp (-M ^ γ) := by
  have hsum := wetCdf_add_wetSurvival_eq_one (integrableOn_weibullPDFReal_Ioi γ)
    (integral_weibullPDFReal_Ioi_eq_one hγ) hM
  linarith [wetSurvival_weibullPDFReal hγ hM]

/-- Stretched-exponential tail asymptotic `-log f(x) / x^γ → 1` as `x → ∞` for
`TauCeti.Probability.weibullPDFReal γ 1` (`γ > 0`). -/
theorem tendsto_neg_log_weibullPDFReal_div_rpow {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦ -Real.log (TauCeti.Probability.weibullPDFReal γ 1 x) / x ^ γ)
      atTop (nhds 1) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ γ) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
  have hlim : Tendsto
      (fun x : ℝ ↦ -(Real.log γ) / x ^ γ - (γ - 1) * (Real.log x / x ^ γ) + 1)
      atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hγ)).sub
      (hlog_div.const_mul (γ - 1))).add_const (1 : ℝ)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [TauCeti.Probability.weibullPDFReal_of_pos hγ zero_lt_one hx, div_one, div_one,
    Real.log_mul (mul_pos hγ (Real.rpow_pos_of_pos hx _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hγ.ne' (Real.rpow_pos_of_pos hx _).ne',
    Real.log_rpow hx, Real.log_exp]
  have hpow : x ^ γ ≠ 0 := (Real.rpow_pos_of_pos hx γ).ne'
  field_simp [hpow]
  ring

/-- Integrability of `wetSurvival (TauCeti.Probability.weibullPDFReal γ 1)` on `(0, ∞)`
(`γ > 0`). -/
theorem integrableOn_wetSurvival_weibullPDFReal {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (wetSurvival (TauCeti.Probability.weibullPDFReal γ 1)) (Set.Ioi 0) :=
  integrableOn_wetSurvival_of_stretchedExpTail
    (Eventually.of_forall fun x ↦ TauCeti.Probability.weibullPDFReal_nonneg γ 1 x)
    (integrableOn_weibullPDFReal_Ioi γ) hγ zero_lt_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
      (TauCeti.Probability.weibullPDFReal_pos_iff hγ zero_lt_one).mpr hx)
    (tendsto_neg_log_weibullPDFReal_div_rpow hγ)

/-- Large-`n` power-law decay exponent `ν = 1` (up to logarithmic factors) for Weibull
distributions `TauCeti.Probability.weibullPDFReal γ 1` (`γ > 0`, `0 < q < 1`, line 122). -/
theorem tendsto_log_explicitRecordMaxCov_weibullPDFReal_div_log {γ : ℝ} (hγ : 0 < γ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦
        Real.log (explicitRecordMaxCov q (TauCeti.Probability.weibullPDFReal γ 1) n) /
          Real.log (n : ℝ))
      atTop (nhds (-1)) :=
  tendsto_log_explicitRecordMaxCov_stretchedExp_div_log
    (Eventually.of_forall fun x ↦ TauCeti.Probability.weibullPDFReal_nonneg γ 1 x)
    (integrableOn_weibullPDFReal_Ioi γ) (integral_weibullPDFReal_Ioi_eq_one hγ)
    hγ zero_lt_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
      (TauCeti.Probability.weibullPDFReal_pos_iff hγ zero_lt_one).mpr hx)
    (tendsto_neg_log_weibullPDFReal_div_rpow hγ) hq0 hq1

/-! ### 3. Generalized Pareto / Lomax Tail (`ν = 1 - 1 / μ`) -/

/-- Lomax / Pareto wet-day density formula
`generalizedParetoPDFReal (1 / μ) (1 / μ) x = μ * (1 + x) ^ (-μ - 1)` for `μ > 0`, `x > 0`. -/
theorem generalizedParetoPDFReal_eq_lomax {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ) x = μ * (1 + x) ^ (-μ - 1) := by
  have hs : 0 < 1 / μ := one_div_pos.mpr hμ
  have hb : 0 < 1 + (1 / μ) * x / (1 / μ) := by rw [mul_div_cancel_left₀ _ hs.ne']; linarith
  rw [TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hs hs.ne' hx hb,
    mul_div_cancel_left₀ _ hs.ne', one_div, inv_inv, div_inv_eq_mul, mul_comm]

/-- Integrability of `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)`
on `(0, ∞)`. -/
theorem integrableOn_generalizedParetoPDFReal_Ioi (μ : ℝ) :
    IntegrableOn (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) (Set.Ioi 0) :=
  (TauCeti.Probability.integrable_generalizedParetoPDFReal (1 / μ) (1 / μ)).integrableOn

/-- Total wet-day normalization `∫_{0}^{∞} f(x) dx = 1` for
`TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 0`). -/
theorem integral_generalizedParetoPDFReal_Ioi_eq_one {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Set.Ioi 0, TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ) x = 1 := by
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    TauCeti.Probability.generalizedParetoPDFReal_of_nonpos (not_lt.mp hx) (1 / μ) (1 / μ),
    TauCeti.Probability.integral_generalizedParetoPDFReal_eq_one (one_div_pos.mpr hμ) (1 / μ)]

/-- Survival function `F̄(M) = (1 + M)^{-μ}` for
`TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 0`, `M ≥ 0`). -/
theorem wetSurvival_generalizedParetoPDFReal {μ : ℝ} (hμ : 0 < μ) {M : ℝ} (hM : 0 ≤ M) :
    wetSurvival (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) M =
      (1 + M) ^ (-μ) := by
  rw [wetSurvival_def]
  have hcongr :
      ∫ x in Set.Ioi M, TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ) x =
        ∫ x in Set.Ioi M, μ * (1 + x) ^ (-μ - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      generalizedParetoPDFReal_eq_lomax hμ (lt_of_le_of_lt hM hx)
  have hint : IntegrableOn (fun x : ℝ ↦ μ * (1 + x) ^ (-μ - 1)) (Set.Ioi M) :=
    ((integrableOn_generalizedParetoPDFReal_Ioi μ).mono_set (Set.Ioi_subset_Ioi hM)).congr_fun
      (fun x hx ↦ generalizedParetoPDFReal_eq_lomax hμ (lt_of_le_of_lt hM hx)) measurableSet_Ioi
  have hderiv : ∀ x ∈ Set.Ici M,
      HasDerivAt (fun t : ℝ ↦ -(1 + t) ^ (-μ)) (μ * (1 + x) ^ (-μ - 1)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [hM.trans hx]
    have hc : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-μ)) (-μ * (1 + x) ^ (-μ - 1) * 1) x :=
      (Real.hasDerivAt_rpow_const (Or.inl h1x) (p := -μ)).comp x
        ((hasDerivAt_id' x).const_add 1)
    convert hc.neg using 1; ring
  have htendsto : Tendsto (fun t : ℝ ↦ -(1 + t) ^ (-μ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using ((tendsto_rpow_neg_atTop hμ).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).neg
  rw [hcongr, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htendsto]; ring

/-- Cumulative distribution `F(M) = 1 - (1 + M)^{-μ}` for
`TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 0`, `M ≥ 0`). -/
theorem wetCdf_generalizedParetoPDFReal {μ : ℝ} (hμ : 0 < μ) {M : ℝ} (hM : 0 ≤ M) :
    wetCdf (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) M =
      1 - (1 + M) ^ (-μ) := by
  have hsum := wetCdf_add_wetSurvival_eq_one (integrableOn_generalizedParetoPDFReal_Ioi μ)
    (integral_generalizedParetoPDFReal_Ioi_eq_one hμ) hM
  linarith [wetSurvival_generalizedParetoPDFReal hμ hM]

/-- Pareto tail asymptotic `f(x) * x^{μ + 1} → μ` as `x → ∞` for
`TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 0`). -/
theorem tendsto_generalizedParetoPDFReal_mul_rpow {μ : ℝ} (hμ : 0 < μ) :
    Tendsto
      (fun x : ℝ ↦ TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ) x * x ^ (μ + 1))
      atTop (nhds μ) := by
  have hlim : Tendsto (fun x : ℝ ↦ μ * (1 + x⁻¹) ^ (-μ - 1)) atTop (nhds μ) := by
    simpa [Real.one_rpow] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).rpow_const
        (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)) (p := -μ - 1)).const_mul μ
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h1x : 1 + x = x * (1 + x⁻¹) := by field_simp [hx.ne']; ring
  rw [generalizedParetoPDFReal_eq_lomax hμ hx, h1x, Real.mul_rpow hx.le (by positivity)]
  calc
    μ * (1 + x⁻¹) ^ (-μ - 1)
      = μ * ((1 + x⁻¹) ^ (-μ - 1) * (x ^ (-μ - 1) * x ^ (μ + 1))) := by
        rw [← Real.rpow_add hx, show (-μ - 1) + (μ + 1) = (0 : ℝ) by ring, Real.rpow_zero,
          mul_one]
    _ = μ * (x ^ (-μ - 1) * (1 + x⁻¹) ^ (-μ - 1)) * x ^ (μ + 1) := by ring

/-- Integrability of `wetSurvival (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ))`
on `(0, ∞)` (`μ > 1`). -/
theorem integrableOn_wetSurvival_generalizedParetoPDFReal {μ : ℝ} (hμ : 1 < μ) :
    IntegrableOn
      (wetSurvival (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ))) (Set.Ioi 0) :=
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ
  integrableOn_wetSurvival_of_paretoTail
    (Eventually.of_forall fun x ↦
      TauCeti.Probability.generalizedParetoPDFReal_nonneg (1 / μ) (1 / μ) x)
    (integrableOn_generalizedParetoPDFReal_Ioi μ) hμ hμ0
    (tendsto_generalizedParetoPDFReal_mul_rpow hμ0)

/-- Large-`n` asymptotic scaling
`n^{1 - 1 / μ} C_q(n) → (q / (1 - q)^{1 - 1 / μ}) (1 / μ) Γ(1 - 1 / μ)`
for generalized Pareto / Lomax distributions
`TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`, `0 < q < 1`,
line 122). -/
theorem tendsto_rpow_mul_explicitRecordMaxCov_generalizedParetoPDFReal {μ : ℝ} (hμ : 1 < μ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (1 - 1 / μ) *
          explicitRecordMaxCov q (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) n)
      atTop (nhds ((q / (1 - q) ^ (1 - 1 / μ)) * ((1 / μ) * Real.Gamma (1 - 1 / μ)))) := by
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ
  have hlim := tendsto_rpow_mul_explicitRecordMaxCov_paretoTail
    (Eventually.of_forall fun x ↦
      TauCeti.Probability.generalizedParetoPDFReal_nonneg (1 / μ) (1 / μ) x)
    (integrableOn_generalizedParetoPDFReal_Ioi μ)
    (integral_generalizedParetoPDFReal_Ioi_eq_one hμ0) hμ hμ0
    (tendsto_generalizedParetoPDFReal_mul_rpow hμ0) hq0 hq1
  rwa [div_self hμ0.ne', Real.one_rpow, mul_one] at hlim

/-- Large-`n` power-law decay exponent `ν = 1 - 1 / μ` for generalized Pareto / Lomax
distributions `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`,
`0 < q < 1`, line 122). -/
theorem tendsto_log_explicitRecordMaxCov_generalizedParetoPDFReal_div_log {μ : ℝ} (hμ : 1 < μ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦
        Real.log (explicitRecordMaxCov q
            (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) n) /
          Real.log (n : ℝ))
      atTop (nhds (-(1 - 1 / μ))) :=
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ
  tendsto_log_explicitRecordMaxCov_paretoTail_div_log
    (Eventually.of_forall fun x ↦
      TauCeti.Probability.generalizedParetoPDFReal_nonneg (1 / μ) (1 / μ) x)
    (integrableOn_generalizedParetoPDFReal_Ioi μ)
    (integral_generalizedParetoPDFReal_Ioi_eq_one hμ0) hμ hμ0
    (tendsto_generalizedParetoPDFReal_mul_rpow hμ0) hq0 hq1

end Papers.arxiv_2610_23217
