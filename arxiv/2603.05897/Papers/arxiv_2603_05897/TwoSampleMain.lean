module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05897.TwoSampleIntegrals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Two-Sample and Multi-Source Local $k$-NN Upper Bounds

Formalization under standard Lean axioms of the two-sample and multi-source local $k$-NN
excess-risk upper bounds from Section 3.1 (`\label{th.upper.bound.two.sample}` and the
multi-source remark at line 462) and Appendix A.6 (`\label{th.rates.local.k.two.sample.proof}`)
of Petr Zamolodtchikov's preprint *A Minimax Theory of Nonparametric Regression Under Covariate
Shift* (`arXiv:2603.05897v1`).

## Main declarations

* `Papers.«arxiv-2603.05897».twoSampleFallbackKNN`: coupling-free plug-in local $k$-NN
  estimator falling back to the one-sample local $k$-NN estimator on the larger sample when
  `K_coup * log (n * m) > min n m`.
* `Papers.«arxiv-2603.05897».th_rates_local_k_two_sample_at`: fixed-`(n, m)` non-asymptotic
  multi-source bound for `(P₁, P₂, Q)` in terms of `multiSourceRate P₁ P₂ Q β γ s n m`.
* `Papers.«arxiv-2603.05897».th_rates_local_k_two_sample_general`: existential `(N, M)`
  multi-source upper bound for `(P₁, P₂, Q)` generalizing Appendix A.6.
* `Papers.«arxiv-2603.05897».th_rates_local_k_two_sample`: Appendix A.6 specialization
  `\label{th.rates.local.k.two.sample.proof}` to `(P, Q, Q)` with `κ₁ = κ₂ = 1` and
  `minimaxRate P Q β γ s n m`.
* `Papers.«arxiv-2603.05897».th_upper_bound_multi_source_localKNN` and
  `Papers.«arxiv-2603.05897».th_upper_bound_two_sample_localKNN`: pure `twoSampleLocalKNN`
  upper bounds with repaired quantifier order and sample-size coupling
  `K_coup * log (n * m) ≤ min n m`.
* `Papers.«arxiv-2603.05897».th_upper_bound_multi_source`: coupling-free multi-source upper
  bound (Section 3.1 remark at `main.tex:462`) for `(P₁, P₂, Q)` using `twoSampleFallbackKNN`.
* `Papers.«arxiv-2603.05897».th_upper_bound_two_sample`: coupling-free main two-sample upper
  bound `\label{th.upper.bound.two.sample}` (`main.tex:446-459`) with repaired quantifier order
  `∀ τ > 1, ∃ N K_coup C_out` using `twoSampleFallbackKNN`.
* `Papers.«arxiv-2603.05897».th_upper_bound_two_sample_accel`: coupling-free version of the pure
  `twoSampleLocalKNN` bound in the acceleration regime for fixed `γ, s > 0`.

## Source correspondence

From `main.tex`:

* Section 3.1 (`\label{th.upper.bound.two.sample}`, lines 446–459; multi-source remark,
  line 462).
* Appendix A.6 (`\label{th.rates.local.k.two.sample.proof}`, lines 1537–1831).

## Source notes

* `\label{th.upper.bound.two.sample}` (`main.tex:448`) and
  `\label{th.rates.local.k.two.sample.proof}` (`main.tex:1552`):
  1. `th.upper.bound.two.sample` quantifies `∃ whf, N, C(τ)` with `N = N(θ, D)` before
     `∀ τ > 1` and lists `(γ*, s*)` in `C(τ)`. Formalized with the repaired order `∀ τ > 1,
     ∃ N K_coup C_out` where `C_out` depends only on `(d, D, θ, L, α, ν, β, τ)` (independent of
     `P, Q, γ, s, γ*, s*`).
  2. The pure two-sample estimator `twoSampleLocalKNN` requires a sample-size coupling
     `K_coup * log (n * m) ≤ min n m` (since `counterexample_two_sample_ceil_exceeds_n` shows
     `m ≫ exp n` forces `ℓ > n` even when `min n m ≥ N`); this coupled statement is recorded in
     `th_upper_bound_two_sample_localKNN` (and `th_upper_bound_two_sample_accel` removes the
     coupling on `twoSampleLocalKNN` in the acceleration regime). Pairing `twoSampleLocalKNN` with
     the one-sample fallback on the larger sample (`twoSampleFallbackKNN`) yields the
     coupling-free headline bounds `th_upper_bound_two_sample` and `th_upper_bound_multi_source`
     for all `n, m ≥ N`.
  3. Notice also that `th.rates.local.k.two.sample.proof` (`main.tex:1545`) writes
     `ℓ = ⌈V_τ log(nm)⌉` while `th.rates.local.k.two.sample.proof` at line 1539 omits `κ₁, κ₂`
     inside `k_P, k_Q` despite defining `C_p = C(κ_P), C_q = C(κ_Q)`; formalized with both
     `κ₁, κ₂` general in `th_rates_local_k_two_sample_general` and `κ₁ = κ₂ = 1` in
     `th_rates_local_k_two_sample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_05897

section TwoSampleMainTheorems

private lemma log_mul_ge_one_of_three_le {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    1 ≤ Real.log ((n : ℝ) * m) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  exact (one_le_real_log_of_three_le hn).trans
    (Real.log_le_log hn_pos (le_mul_of_one_le_right hn_pos.le hm_ge))

private lemma exists_coupling_threshold (d : ℕ) (K : ℝ) :
    ∃ (N : ℕ) (K_coup : ℝ), max 3 (2 * d) ≤ N ∧ 1 ≤ K_coup ∧
      ∀ {n m : ℕ}, N ≤ n → N ≤ m → K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ) →
        K * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ) := by
  refine ⟨max 3 (2 * d), max 1 K, le_rfl, le_max_left _ _, fun {n m} hn hm hcoup ↦ ?_⟩
  have hlog : 0 ≤ Real.log ((n : ℝ) * m) := by
    have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn
    have hm3 : 3 ≤ m := (le_max_left 3 (2 * d)).trans hm
    linarith [log_mul_ge_one_of_three_le hn3 hm3]
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 K) hlog).trans hcoup

/-- Fixed-`(n, m)` non-asymptotic multi-source excess-risk high-probability upper bound for
`twoSampleLocalKNN` trained on `n` observations from `(P₁, P_ε)` and `m` observations from
`(P₂, P_ε)` and evaluated in `L^2(Q)`. -/
theorem th_rates_local_k_two_sample_at {Ω : Type*} [MeasurableSpace Ω] {d n m ℓ₁ ℓ₂ : ℕ}
    (hd : 1 ≤ d) (hn_min : max 3 (2 * d) ≤ n) (hm_min : max 3 (2 * d) ≤ m)
    {D θ α ν β τ κ₁ κ₂ L γ s : ℝ}
    {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    (hP₁ : InLocalMassClass D θ P₁) (hP₂ : InLocalMassClass D θ P₂) (hQ : HasLebesgueDensity d Q)
    (hε : IsSubExpNoise α ν P_ε)
    (hτ : 0 < τ) (hβ : 0 < β) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hSupp₁ : Q P₁.supportᶜ = 0) (hSupp₂ : Q P₂.supportᶜ = 0)
    (hfin₁ : transferFn P₁ Q γ < ⊤) (hfin₂ : transferFn P₂ Q s < ⊤)
    (hℓ₁_lo : constV d τ * Real.log ((n : ℝ) * m) ≤ (ℓ₁ : ℝ))
    (hℓ₁_2V : (ℓ₁ : ℝ) ≤ 2 * constV d τ * Real.log ((n : ℝ) * m))
    (hℓ₁n : ℓ₁ ≤ n)
    (hℓ₂_lo : constV d τ * Real.log ((n : ℝ) * m) ≤ (ℓ₂ : ℝ))
    (hℓ₂_2V : (ℓ₂ : ℝ) ≤ 2 * constV d τ * Real.log ((n : ℝ) * m))
    (hℓ₂m : ℓ₂ ≤ m)
    (hn_ratio : κ₁ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
      (θ * D / constC1) ^ (2 * β / (d : ℝ)) * Real.log ((n : ℝ) * m) ≤ (n : ℝ))
    (hm_ratio : κ₂ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
      (θ * D / constC1) ^ (2 * β / (d : ℝ)) * Real.log ((n : ℝ) * m) ≤ (m : ℝ))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f_star ∈ holderBall d L β)
    {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε₁ Y₁ : Fin n → Ω → ℝ}
    {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω}
    (hreg₁ : IsRegressionSample d n P₁ P_ε f_star X₁ ε₁ Y₁ μ)
    (hreg₂ : IsRegressionSample d m P₂ P_ε f_star X₂ ε₂ Y₂ μ) :
    μ.real {ω |
      constTwoSampleOut d θ L α ν β τ κ₁ κ₂ * multiSourceRate P₁ P₂ Q β γ s n m <
        ∫ x, (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂
          (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
          f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) + 3 * (m : ℝ) ^ (1 - τ) := by
  classical
  have _hP₁_prob := hP₁.isProbabilityMeasure
  have _hP₂_prob := hP₂.isProbabilityMeasure
  have _hQ_prob := hQ.isProbabilityMeasure
  have _hμ_prob := hreg₁.1.1
  let logArg : ℝ := Real.log ((n : ℝ) * m)
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn_min
  have hm3 : 3 ≤ m := (le_max_left 3 (2 * d)).trans hm_min
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hnm2 : 2 ≤ n * m := by nlinarith
  have hlog_ge : 1 ≤ logArg := log_mul_ge_one_of_three_le hn3 hm3
  have hlog_pos : 0 < logArg := lt_of_lt_of_le zero_lt_one hlog_ge
  have hV_ge : 1 ≤ constV d τ := one_le_constV d hτ
  have hℓ₁_ceil : Nat.ceil (constV d τ * logArg) ≤ ℓ₁ := Nat.ceil_le.mpr hℓ₁_lo
  have hℓ₂_ceil : Nat.ceil (constV d τ * logArg) ≤ ℓ₂ := Nat.ceil_le.mpr hℓ₂_lo
  have hlog_n_le : Real.log (n : ℝ) ≤ logArg := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact Real.log_le_log hn_pos (le_mul_of_one_le_right hn_pos.le hm_ge)
  have hlog_m_le : Real.log (m : ℝ) ≤ logArg := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact Real.log_le_log hm_pos (le_mul_of_one_le_left hm_pos.le hn_ge)
  have hℓ₁_n_lo : Nat.ceil (constV d τ * Real.log (n : ℝ)) ≤ ℓ₁ :=
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left hlog_n_le (constV_pos d hτ).le)).trans hℓ₁_ceil
  have hℓ₂_m_lo : Nat.ceil (constV d τ * Real.log (m : ℝ)) ≤ ℓ₂ :=
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left hlog_m_le (constV_pos d hτ).le)).trans hℓ₂_ceil
  let kFn₁ : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ :=
    fun X' x ↦ localKNbr n logArg β κ₁ (knnDensityEst n ℓ₁ X') x
  let kFn₂ : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ :=
    fun X' x ↦ localKNbr m logArg β κ₂ (knnDensityEst m ℓ₂ X') x
  let E_L₁ : Set Ω := (fun ω i ↦ X₁ i ω) ⁻¹' lowerRadiusEvent d n ℓ₁ P₁
  let E_U₁ : Set Ω := (fun ω i ↦ X₁ i ω) ⁻¹' upperRadiusEventAll d n P₁ τ
  let E_V₁ : Set Ω := varNoiseEvent α ν τ kFn₁ X₁ f_star Y₁
  let E_L₂ : Set Ω := (fun ω j ↦ X₂ j ω) ⁻¹' lowerRadiusEvent d m ℓ₂ P₂
  let E_U₂ : Set Ω := (fun ω j ↦ X₂ j ω) ⁻¹' upperRadiusEventAll d m P₂ τ
  let E_V₂ : Set Ω := varNoiseEvent α ν τ kFn₂ X₂ f_star Y₂
  let good : Set Ω := (E_L₁ ∩ E_U₁ ∩ E_V₁) ∩ (E_L₂ ∩ E_U₂ ∩ E_V₂)
  have hX₁_law : HasLaw (fun ω i ↦ X₁ i ω) (Measure.pi fun _ : Fin n ↦ P₁) μ :=
    hreg₁.1.iIndepFun_covariate.hasLaw_pi hreg₁.1.hasLaw_covariate
  have hX₂_law : HasLaw (fun ω j ↦ X₂ j ω) (Measure.pi fun _ : Fin m ↦ P₂) μ :=
    hreg₂.1.iIndepFun_covariate.hasLaw_pi hreg₂.1.hasLaw_covariate
  have hn_neg_le : (n : ℝ) ^ (-τ) ≤ (n : ℝ) ^ (1 - τ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have hm_neg_le : (m : ℝ) ^ (-τ) ≤ (m : ℝ) ^ (1 - τ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
  have hprob_L₁ : μ.real E_L₁ᶜ ≤ (n : ℝ) ^ (1 - τ) :=
    (hasLaw_measureReal_preimage_le hX₁_law (lowerRadiusEvent d n ℓ₁ P₁)ᶜ).trans
      ((measureReal_compl_lowerRadiusEvent_le hd P₁ hP₁.absolutelyContinuous hn_min hτ
        hℓ₁_n_lo hℓ₁n).trans hn_neg_le)
  have hprob_U₁ : μ.real E_U₁ᶜ ≤ (n : ℝ) ^ (1 - τ) :=
    (hasLaw_measureReal_preimage_le hX₁_law (upperRadiusEventAll d n P₁ τ)ᶜ).trans
      (measureReal_compl_upperRadiusEventAll_le hd P₁ hP₁.absolutelyContinuous hn_min hτ)
  have hprob_V₁ : μ.real E_V₁ᶜ ≤ (n : ℝ) ^ (1 - τ) :=
    (cor_variance_bound_log hd hn_min hreg₁ hε hτ kFn₁).trans hn_neg_le
  have hprob_L₂ : μ.real E_L₂ᶜ ≤ (m : ℝ) ^ (1 - τ) :=
    (hasLaw_measureReal_preimage_le hX₂_law (lowerRadiusEvent d m ℓ₂ P₂)ᶜ).trans
      ((measureReal_compl_lowerRadiusEvent_le hd P₂ hP₂.absolutelyContinuous hm_min hτ
        hℓ₂_m_lo hℓ₂m).trans hm_neg_le)
  have hprob_U₂ : μ.real E_U₂ᶜ ≤ (m : ℝ) ^ (1 - τ) :=
    (hasLaw_measureReal_preimage_le hX₂_law (upperRadiusEventAll d m P₂ τ)ᶜ).trans
      (measureReal_compl_upperRadiusEventAll_le hd P₂ hP₂.absolutelyContinuous hm_min hτ)
  have hprob_V₂ : μ.real E_V₂ᶜ ≤ (m : ℝ) ^ (1 - τ) :=
    (cor_variance_bound_log hd hm_min hreg₂ hε hτ kFn₂).trans hm_neg_le
  have hceil_log_ℓ₁ : Nat.ceil (Real.log (n : ℝ)) ≤ ℓ₁ :=
    (Nat.ceil_mono (le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hn1)) hV_ge)).trans
      hℓ₁_n_lo
  have hceil_log_ℓ₂ : Nat.ceil (Real.log (m : ℝ)) ≤ ℓ₂ :=
    (Nat.ceil_mono (le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hm1)) hV_ge)).trans
      hℓ₂_m_lo
  let rBeta := smoothnessRate d β
  let r₁ := min γ rBeta
  let r₂ := min s rBeta
  have hr₁_nn : 0 ≤ r₁ := le_min hγ (smoothnessRate_pos hβ).le
  have hr₂_nn : 0 ≤ r₂ := le_min hs (smoothnessRate_pos hβ).le
  have hfin_r₁ : transferFn P₁ Q r₁ < ⊤ :=
    transferFn_lt_top_of_le hr₁_nn (min_le_left _ _) hfin₁
  have hfin_r₂ : transferFn P₂ Q r₂ < ⊤ :=
    transferFn_lt_top_of_le hr₂_nn (min_le_left _ _) hfin₂
  have hgood_bound : ∀ ω ∈ good,
      ∫ x, (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂
        (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
        f_star x) ^ 2 ∂Q ≤
      constTwoSampleOut d θ L α ν β τ κ₁ κ₂ * multiSourceRate P₁ P₂ Q β γ s n m := by
    rintro ω ⟨⟨⟨hL₁, hU₁⟩, hV₁⟩, ⟨⟨hL₂, hU₂⟩, hV₂⟩⟩
    let X₁ω := fun i ↦ X₁ i ω
    let Y₁ω := fun i ↦ Y₁ i ω
    let X₂ω := fun j ↦ X₂ j ω
    let Y₂ω := fun j ↦ Y₂ j ω
    have hU₁_ℓ : X₁ω ∈ upperRadiusEvent d n ℓ₁ P₁ τ :=
      (mem_upperRadiusEventAll_iff.mp hU₁) ℓ₁ (Finset.mem_Icc.mpr ⟨hceil_log_ℓ₁, hℓ₁n⟩)
    have hU₂_ℓ : X₂ω ∈ upperRadiusEvent d m ℓ₂ P₂ τ :=
      (mem_upperRadiusEventAll_iff.mp hU₂) ℓ₂ (Finset.mem_Icc.mpr ⟨hceil_log_ℓ₂, hℓ₂m⟩)
    obtain ⟨hinc₁, hΔ₁_sub⟩ := lem_inclusions hd hP₁ hβ hτ hκ₁ hlog_ge hℓ₁_lo hℓ₁n hn_ratio
      hL₁ hU₁_ℓ
    obtain ⟨hinc₂, hΔ₂_sub⟩ := lem_inclusions hd hP₂ hβ hτ hκ₂ hlog_ge hℓ₂_lo hℓ₂m hm_ratio
      hL₂ hU₂_ℓ
    obtain ⟨hptΔ, hptΓ₁, hptΓ₂, hptΘ⟩ := twoSample_pointwise_bounds hd hP₁ hP₂ hn3 hm3 hτ hβ hL
      hκ₁ hκ₂ rfl hlog_ge hℓ₁_lo hℓ₁_2V hℓ₁n hℓ₂_lo hℓ₂_2V hℓ₂m hf
      hL₁ hU₁_ℓ hU₁ hV₁ hL₂ hU₂_ℓ hU₂ hV₂ hΔ₁_sub hΔ₂_sub hinc₁ hinc₂
    have herr_int := integrable_sq_twoSampleLocalKNN_sub (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (Q := Q)
      β κ₁ κ₂ X₁ω Y₁ω X₂ω Y₂ω hβ hf
    by_cases hacc : isAccelRegime rBeta γ s n m
    · have hint_acc := twoSample_accel_integrals hP₁ hP₂ hQ hτ hβ hγ hs hκ₁ hκ₂ hn1 hm1
        rfl hlog_pos hℓ₁_lo hℓ₁_2V hℓ₂_lo hℓ₂_2V hSupp₁ hSupp₂ hacc hfin₁ hfin₂ herr_int
        hptΔ hptΓ₁ hptΓ₂ hptΘ
      rw [multiSourceRate_of_isAccelRegime hnm2 hacc]
      have hconst_le : constTwoSampleAccel d θ L α ν β τ κ₁ κ₂ ≤
          constTwoSampleOut d θ L α ν β τ κ₁ κ₂ := by
        rw [constTwoSampleOut_def]; exact le_max_right _ _
      have hrate_nn : 0 ≤ (transferFn P₁ Q γ).toReal ^ ((rBeta - s) / (γ - s)) *
          (transferFn P₂ Q s).toReal ^ ((γ - rBeta) / (γ - s)) *
          (logArg / (n : ℝ)) ^ (γ * ((rBeta - s) / (γ - s))) *
          (logArg / (m : ℝ)) ^ (s * ((γ - rBeta) / (γ - s))) := by
        have h1 : 0 ≤ (transferFn P₁ Q γ).toReal ^ ((rBeta - s) / (γ - s)) :=
          Real.rpow_nonneg ENNReal.toReal_nonneg _
        have h2 : 0 ≤ (transferFn P₂ Q s).toReal ^ ((γ - rBeta) / (γ - s)) :=
          Real.rpow_nonneg ENNReal.toReal_nonneg _
        have h3 : 0 ≤ (logArg / (n : ℝ)) ^ (γ * ((rBeta - s) / (γ - s))) :=
          Real.rpow_nonneg (div_nonneg hlog_pos.le (Nat.cast_nonneg n)) _
        have h4 : 0 ≤ (logArg / (m : ℝ)) ^ (s * ((γ - rBeta) / (γ - s))) :=
          Real.rpow_nonneg (div_nonneg hlog_pos.le (Nat.cast_nonneg m)) _
        positivity
      exact hint_acc.trans (mul_le_mul_of_nonneg_right hconst_le hrate_nn)
    · have hint_wedge := twoSample_wedge_integrals hP₁ hP₂ hQ hτ hβ hγ hs hκ₁ hκ₂ hn1 hm1
        rfl hlog_pos hℓ₁_lo hℓ₁_2V hℓ₂_lo hℓ₂_2V hSupp₁ hSupp₂ hfin_r₁ hfin_r₂ herr_int
        hptΔ hptΓ₁ hptΓ₂ hptΘ
      rw [multiSourceRate_of_not_isAccelRegime hnm2 hacc hfin_r₁ hfin_r₂]
      have hconst_le : constTwoSampleWedge d θ L α ν β τ κ₁ κ₂ ≤
          constTwoSampleOut d θ L α ν β τ κ₁ κ₂ := by
        rw [constTwoSampleOut_def]; exact le_max_left _ _
      have hrate_nn : 0 ≤ min ((transferFn P₁ Q r₁).toReal * (logArg / (n : ℝ)) ^ r₁)
          ((transferFn P₂ Q r₂).toReal * (logArg / (m : ℝ)) ^ r₂) :=
        le_min (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (div_nonneg hlog_pos.le
          (Nat.cast_nonneg n)) _)) (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg
          (div_nonneg hlog_pos.le (Nat.cast_nonneg m)) _))
      exact hint_wedge.trans (mul_le_mul_of_nonneg_right hconst_le hrate_nn)
  have hbad_sub : {ω |
      constTwoSampleOut d θ L α ν β τ κ₁ κ₂ * multiSourceRate P₁ P₂ Q β γ s n m <
        ∫ x, (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂
          (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
          f_star x) ^ 2 ∂Q} ⊆
      (E_L₁ᶜ ∪ E_U₁ᶜ ∪ E_V₁ᶜ) ∪ (E_L₂ᶜ ∪ E_U₂ᶜ ∪ E_V₂ᶜ) := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hω.not_ge (hgood_bound ω ⟨⟨⟨hnot.1.1.1, hnot.1.1.2⟩, hnot.1.2⟩,
      ⟨⟨hnot.2.1.1, hnot.2.1.2⟩, hnot.2.2⟩⟩)
  refine (measureReal_mono hbad_sub (measure_ne_top μ _)).trans ?_
  calc μ.real ((E_L₁ᶜ ∪ E_U₁ᶜ ∪ E_V₁ᶜ) ∪ (E_L₂ᶜ ∪ E_U₂ᶜ ∪ E_V₂ᶜ))
      ≤ μ.real (E_L₁ᶜ ∪ E_U₁ᶜ ∪ E_V₁ᶜ) + μ.real (E_L₂ᶜ ∪ E_U₂ᶜ ∪ E_V₂ᶜ) :=
        measureReal_union_le _ _
    _ ≤ (μ.real E_L₁ᶜ + μ.real E_U₁ᶜ + μ.real E_V₁ᶜ) +
          (μ.real E_L₂ᶜ + μ.real E_U₂ᶜ + μ.real E_V₂ᶜ) :=
        add_le_add
          ((measureReal_union_le (E_L₁ᶜ ∪ E_U₁ᶜ) E_V₁ᶜ).trans
            (add_le_add_left (measureReal_union_le E_L₁ᶜ E_U₁ᶜ) _))
          ((measureReal_union_le (E_L₂ᶜ ∪ E_U₂ᶜ) E_V₂ᶜ).trans
            (add_le_add_left (measureReal_union_le E_L₂ᶜ E_U₂ᶜ) _))
    _ ≤ ((n : ℝ) ^ (1 - τ) + (n : ℝ) ^ (1 - τ) + (n : ℝ) ^ (1 - τ)) +
          ((m : ℝ) ^ (1 - τ) + (m : ℝ) ^ (1 - τ) + (m : ℝ) ^ (1 - τ)) :=
        add_le_add (add_le_add (add_le_add hprob_L₁ hprob_U₁) hprob_V₁)
          (add_le_add (add_le_add hprob_L₂ hprob_U₂) hprob_V₂)
    _ = 3 * (n : ℝ) ^ (1 - τ) + 3 * (m : ℝ) ^ (1 - τ) := by ring

/-- General multi-source local `k`-NN excess-risk bound (Section 3.1 remark at `main.tex:462` and
Appendix A.6 `\label{th.rates.local.k.two.sample.proof}`) with `ℓ = ⌈constV d τ * log (n * m)⌉`,
arbitrary positive `κ₁, κ₂`, and explicit sample-size coupling
`K_coup * log (n * m) ≤ min n m`. -/
theorem th_rates_local_k_two_sample_general {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β τ κ₁ κ₂ L γ s : ℝ}
    {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    (hP₁ : InLocalMassClass D θ P₁) (hP₂ : InLocalMassClass D θ P₂) (hQ : HasLebesgueDensity d Q)
    (hε : IsSubExpNoise α ν P_ε)
    (hτ : 0 < τ) (hβ : 0 < β) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hSupp₁ : Q P₁.supportᶜ = 0) (hSupp₂ : Q P₂.supportᶜ = 0)
    (hfin₁ : transferFn P₁ Q γ < ⊤) (hfin₂ : transferFn P₂ Q s < ⊤) :
    ∃ (N : ℕ) (K_coup : ℝ), max 3 (2 * d) ≤ N ∧ 1 ≤ K_coup ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ},
        N ≤ n → N ≤ m → K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ) →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε₁ Y₁ : Fin n → Ω → ℝ}
          {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P₁ P_ε f_star X₁ ε₁ Y₁ μ →
          IsRegressionSample d m P₂ P_ε f_star X₂ ε₂ Y₂ μ →
          let ℓ := Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))
          μ.real {ω |
            constTwoSampleOut d θ L α ν β τ κ₁ κ₂ * multiSourceRate P₁ P₂ Q β γ s n m <
              ∫ x, (twoSampleLocalKNN n m ℓ ℓ β κ₁ κ₂
                (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) + 3 * (m : ℝ) ^ (1 - τ) := by
  let K_req : ℝ := max (2 * constV d τ)
    (max (κ₁ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) * (θ * D / constC1) ^ (2 * β / (d : ℝ)))
      (κ₂ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) * (θ * D / constC1) ^ (2 * β / (d : ℝ))))
  obtain ⟨N, K_coup, hN_min, hKc_ge1, hKc⟩ := exists_coupling_threshold d K_req
  refine ⟨N, K_coup, hN_min, hKc_ge1, fun {Ω} _ {n m} hn hm hcoup {f_star} hf
      {X₁ ε₁ Y₁ X₂ ε₂ Y₂ μ} hreg₁ hreg₂ ↦ ?_⟩
  have hn_min : max 3 (2 * d) ≤ n := hN_min.trans hn
  have hm_min : max 3 (2 * d) ≤ m := hN_min.trans hm
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn_min
  have hm3 : 3 ≤ m := (le_max_left 3 (2 * d)).trans hm_min
  have hlog_ge : 1 ≤ Real.log ((n : ℝ) * m) := log_mul_ge_one_of_three_le hn3 hm3
  have hlog_pos : 0 < Real.log ((n : ℝ) * m) := lt_of_lt_of_le zero_lt_one hlog_ge
  have hK_bd := hKc hn hm hcoup
  have hmin_n : (min n m : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_left n m
  have hmin_m : (min n m : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_right n m
  have h2V_bd : 2 * constV d τ * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le).trans hK_bd
  have hn_ratio : κ₁ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) * (θ * D / constC1) ^ (2 * β / (d : ℝ)) *
      Real.log ((n : ℝ) * m) ≤ (n : ℝ) :=
    ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hlog_pos.le).trans
      hK_bd).trans hmin_n
  have hm_ratio : κ₂ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) * (θ * D / constC1) ^ (2 * β / (d : ℝ)) *
      Real.log ((n : ℝ) * m) ≤ (m : ℝ) :=
    ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hlog_pos.le).trans
      hK_bd).trans hmin_m
  let ℓ := Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))
  have hℓ_lo : constV d τ * Real.log ((n : ℝ) * m) ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ_2V : (ℓ : ℝ) ≤ 2 * constV d τ * Real.log ((n : ℝ) * m) := by
    have := nat_ceil_le_two_mul (one_le_mul_of_one_le_of_one_le (one_le_constV d hτ) hlog_ge)
    linarith
  have hℓ_min : ℓ ≤ min n m := by
    have : (ℓ : ℝ) ≤ (min n m : ℝ) := hℓ_2V.trans h2V_bd
    exact_mod_cast this
  exact th_rates_local_k_two_sample_at hd hn_min hm_min hP₁ hP₂ hQ hε hτ hβ hL hγ hs hκ₁ hκ₂
    hSupp₁ hSupp₂ hfin₁ hfin₂ hℓ_lo hℓ_2V (hℓ_min.trans (min_le_left _ _)) hℓ_lo hℓ_2V
    (hℓ_min.trans (min_le_right _ _)) hn_ratio hm_ratio hf hreg₁ hreg₂

/-- Two-sample local `k`-NN excess-risk bound from Appendix A.6
(`\label{th.rates.local.k.two.sample.proof}`, `main.tex:1537-1568`, specializing `κ₁ = κ₂ = 1`
and `P₁ = P, P₂ = Q` with target distribution `Q`), under explicit sample-size coupling
`K_coup * log (n * m) ≤ min n m`. -/
theorem th_rates_local_k_two_sample {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β τ L γ s : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    (hP : InLocalMassClass D θ P) (hQ : InLocalMassClass D θ Q)
    (hε : IsSubExpNoise α ν P_ε)
    (hτ : 0 < τ) (hβ : 0 < β) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hSupp : Q P.supportᶜ = 0)
    (hfin₁ : transferFn P Q γ < ⊤) (hfin₂ : transferFn Q Q s < ⊤) :
    ∃ (N : ℕ) (K_coup : ℝ), max 3 (2 * d) ≤ N ∧ 1 ≤ K_coup ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ},
        N ≤ n → N ≤ m → K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ) →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε₁ Y₁ : Fin n → Ω → ℝ}
          {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X₁ ε₁ Y₁ μ →
          IsRegressionSample d m Q P_ε f_star X₂ ε₂ Y₂ μ →
          let ℓ := Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))
          μ.real {ω |
            constTwoSampleOut d θ L α ν β τ 1 1 * minimaxRate P Q β γ s n m <
              ∫ x, (twoSampleLocalKNN n m ℓ ℓ β 1 1
                (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) + 3 * (m : ℝ) ^ (1 - τ) := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hSuppQ : Q Q.supportᶜ = 0 := Measure.measure_compl_support
  obtain ⟨N, K_coup, hN_min, hKc_ge1, hmain⟩ :=
    th_rates_local_k_two_sample_general hd hP hQ hQ.hasLebesgueDensity hε hτ hβ hL hγ hs
      zero_lt_one zero_lt_one hSupp hSuppQ hfin₁ hfin₂
  refine ⟨N, K_coup, hN_min, hKc_ge1, ?_⟩
  intro Ω _mΩ n m hn hm hcoup f_star hf X₁ ε₁ Y₁ X₂ ε₂ Y₂ μ hreg₁ hreg₂ ℓ
  simpa only [multiSourceRate_self] using hmain hn hm hcoup hf hreg₁ hreg₂

/-- Positivity of `multiSourceRate P₁ P₂ Q β γ s n m` when `P₁, P₂, Q ∈ InLocalMassClass D θ`,
`2 ≤ n * m`, `transferFn P₁ Q γ < ⊤`, `transferFn P₂ Q s < ⊤`, `0 ≤ γ`, and `0 ≤ s`. -/
lemma multiSourceRate_pos_of_lt_top {d : ℕ} {D θ β γ s : ℝ} {n m : ℕ}
    {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₁ : InLocalMassClass D θ P₁) (hP₂ : InLocalMassClass D θ P₂)
    (hQ : InLocalMassClass D θ Q)
    (hnm : 2 ≤ n * m) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hβ : 0 < β)
    (hfin₁ : transferFn P₁ Q γ < ⊤) (hfin₂ : transferFn P₂ Q s < ⊤) :
    0 < multiSourceRate P₁ P₂ Q β γ s n m := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hlog := log_mul_div_pos hnm
  by_cases hacc : isAccelRegime (smoothnessRate d β) γ s n m
  · have hw := accelWeight_mem_Ioo hacc.2.2.1
    have hT₁_pos : 0 < (transferFn P₁ Q γ).toReal :=
      ENNReal.toReal_pos (transferFn_pos_of_inLocalMassClass hP₁ hQ.hasLebesgueDensity hγ).ne'
        hfin₁.ne
    have hT₂_pos : 0 < (transferFn P₂ Q s).toReal :=
      ENNReal.toReal_pos (transferFn_pos_of_inLocalMassClass hP₂ hQ.hasLebesgueDensity hs).ne'
        hfin₂.ne
    rw [multiSourceRate_of_isAccelRegime hnm hacc]
    exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hT₁_pos _)
      (Real.rpow_pos_of_pos hT₂_pos _)) (Real.rpow_pos_of_pos hlog.1 _))
      (Real.rpow_pos_of_pos hlog.2 _)
  · have hr₁_nn : 0 ≤ min γ (smoothnessRate d β) := le_min hγ (smoothnessRate_pos hβ).le
    have hr₂_nn : 0 ≤ min s (smoothnessRate d β) := le_min hs (smoothnessRate_pos hβ).le
    have hfin_r₁ : transferFn P₁ Q (min γ (smoothnessRate d β)) < ⊤ :=
      transferFn_lt_top_of_le hr₁_nn (min_le_left _ _) hfin₁
    have hfin_r₂ : transferFn P₂ Q (min s (smoothnessRate d β)) < ⊤ :=
      transferFn_lt_top_of_le hr₂_nn (min_le_left _ _) hfin₂
    have hT₁_pos : 0 < (transferFn P₁ Q (min γ (smoothnessRate d β))).toReal :=
      ENNReal.toReal_pos (transferFn_pos_of_inLocalMassClass hP₁ hQ.hasLebesgueDensity hr₁_nn).ne'
        hfin_r₁.ne
    have hT₂_pos : 0 < (transferFn P₂ Q (min s (smoothnessRate d β))).toReal :=
      ENNReal.toReal_pos (transferFn_pos_of_inLocalMassClass hP₂ hQ.hasLebesgueDensity hr₂_nn).ne'
        hfin_r₂.ne
    rw [multiSourceRate_of_not_isAccelRegime hnm hacc hfin_r₁ hfin_r₂]
    exact lt_min (mul_pos hT₁_pos (Real.rpow_pos_of_pos hlog.1 _))
      (mul_pos hT₂_pos (Real.rpow_pos_of_pos hlog.2 _))

/-- Positivity of `minimaxRate P Q β γ s n m` when `P, Q ∈ InLocalMassClass D θ`, `2 ≤ n * m`,
`transferFn P Q γ < ⊤`, `transferFn Q Q s < ⊤`, `0 ≤ γ`, and `0 ≤ s`. -/
lemma minimaxRate_pos_of_lt_top {d : ℕ} {D θ β γ s : ℝ} {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) (hQ : InLocalMassClass D θ Q)
    (hnm : 2 ≤ n * m) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hβ : 0 < β)
    (hfin₁ : transferFn P Q γ < ⊤) (hfin₂ : transferFn Q Q s < ⊤) :
    0 < minimaxRate P Q β γ s n m :=
  multiSourceRate_self P Q β γ s n m ▸
    multiSourceRate_pos_of_lt_top hP hQ hQ hnm hγ hs hβ hfin₁ hfin₂

/-- Uniform multi-source local `k`-NN upper bound (`main.tex:462` remark) for `twoSampleLocalKNN`
under explicit sample-size coupling `K_coup * log (n * m) ≤ min n m`, with `C_out` depending only
on `(d, θ, L, α, ν, β, τ)`. -/
theorem th_upper_bound_multi_source_localKNN {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β L τ : ℝ} {P_ε : Measure ℝ}
    (_hD : 0 < D) (_hθ : 0 < θ) (hε : IsSubExpNoise α ν P_ε)
    (hβ : 0 < β) (hL : 0 ≤ L) (hτ : 1 < τ) :
    ∃ (N : ℕ) (K_coup C_out : ℝ),
      max 3 (2 * d) ≤ N ∧ 1 ≤ K_coup ∧ 0 < C_out ∧
      ∀ {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))},
        InLocalMassClass D θ P₁ → InLocalMassClass D θ P₂ → InLocalMassClass D θ Q →
        ∀ {n m : ℕ}, N ≤ n → N ≤ m → K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ) →
        ∀ {γ s : ℝ}, 0 ≤ γ → ENNReal.ofReal γ < integrabilityIndex P₁ Q →
        0 ≤ s → ENNReal.ofReal s < integrabilityIndex P₂ Q →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε₁ Y₁ : Fin n → Ω → ℝ}
          {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P₁ P_ε f_star X₁ ε₁ Y₁ μ →
          IsRegressionSample d m P₂ P_ε f_star X₂ ε₂ Y₂ μ →
          let ℓ := Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))
          μ.real {ω |
            C_out * multiSourceRate P₁ P₂ Q β γ s n m ≤
              ∫ x, (twoSampleLocalKNN n m ℓ ℓ β 1 1
                (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) + 3 * (m : ℝ) ^ (1 - τ) := by
  by_cases hθ : 1 ≤ θ
  swap
  · refine ⟨max 3 (2 * d), 1, 1, le_rfl, le_rfl, zero_lt_one, fun {P₁ _ _} hP₁ ↦ ?_⟩
    exact absurd (one_le_theta_of_inLocalMassClass hP₁) hθ
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  let K_req : ℝ := max (2 * constV d τ) ((θ * D / constC1) ^ (2 * β / (d : ℝ)))
  obtain ⟨N, K_coup, hN_min, hKc_ge1, hKc⟩ := exists_coupling_threshold d K_req
  let C_out : ℝ := constTwoSampleOut d θ L α ν β τ 1 1 + 1
  have hCout_pos : 0 < C_out := by
    have h0 := constTwoSampleOut_pos d (L := L) (ν := ν) hθ hτ_pos hβ.le
      zero_lt_one zero_lt_one hε.alpha_pos
    dsimp [C_out]
    linarith
  refine ⟨N, K_coup, C_out, hN_min, hKc_ge1, hCout_pos, ?_⟩
  intro P₁ P₂ Q hP₁ hP₂ hQ n m hn hm hcoup γ s hγ hγ_lt hs hs_lt f_star hf Ω _mΩ
    X₁ ε₁ Y₁ X₂ ε₂ Y₂ μ hreg₁ hreg₂ ℓ
  have _hQ_prob := hQ.isProbabilityMeasure
  have _hμ_prob := hreg₁.1.1
  have hfin₁ : transferFn P₁ Q γ < ⊤ := transferFn_lt_top_of_lt_integrabilityIndex hγ hγ_lt
  have hfin₂ : transferFn P₂ Q s < ⊤ := transferFn_lt_top_of_lt_integrabilityIndex hs hs_lt
  have hγ_ind_pos : 0 < integrabilityIndex P₁ Q := (zero_le (a := ENNReal.ofReal γ)).trans_lt hγ_lt
  have hs_ind_pos : 0 < integrabilityIndex P₂ Q := (zero_le (a := ENNReal.ofReal s)).trans_lt hs_lt
  have hSupp₁ : Q P₁.supportᶜ = 0 :=
    measure_compl_support_eq_zero_of_zero_lt_integrabilityIndex
      hP₁ hQ.hasLebesgueDensity.2 hγ_ind_pos
  have hSupp₂ : Q P₂.supportᶜ = 0 :=
    measure_compl_support_eq_zero_of_zero_lt_integrabilityIndex
      hP₂ hQ.hasLebesgueDensity.2 hs_ind_pos
  have hn_min : max 3 (2 * d) ≤ n := hN_min.trans hn
  have hm_min : max 3 (2 * d) ≤ m := hN_min.trans hm
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn_min
  have hm3 : 3 ≤ m := (le_max_left 3 (2 * d)).trans hm_min
  have hnm2 : 2 ≤ n * m := by nlinarith
  have hlog_ge : 1 ≤ Real.log ((n : ℝ) * m) := log_mul_ge_one_of_three_le hn3 hm3
  have hlog_pos : 0 < Real.log ((n : ℝ) * m) := lt_of_lt_of_le zero_lt_one hlog_ge
  have hK_bd := hKc hn hm hcoup
  have hmin_n : (min n m : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_left n m
  have hmin_m : (min n m : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_right n m
  have h2V_bd : 2 * constV d τ * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le).trans hK_bd
  have hratio_bd : (θ * D / constC1) ^ (2 * β / (d : ℝ)) * Real.log ((n : ℝ) * m) ≤
      (min n m : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_pos.le).trans hK_bd
  have hn_ratio : (1 : ℝ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
      (θ * D / constC1) ^ (2 * β / (d : ℝ)) * Real.log ((n : ℝ) * m) ≤ (n : ℝ) := by
    rw [Real.one_rpow, one_mul]; exact hratio_bd.trans hmin_n
  have hm_ratio : (1 : ℝ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
      (θ * D / constC1) ^ (2 * β / (d : ℝ)) * Real.log ((n : ℝ) * m) ≤ (m : ℝ) := by
    rw [Real.one_rpow, one_mul]; exact hratio_bd.trans hmin_m
  have hℓ_lo : constV d τ * Real.log ((n : ℝ) * m) ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ_2V : (ℓ : ℝ) ≤ 2 * constV d τ * Real.log ((n : ℝ) * m) := by
    have := nat_ceil_le_two_mul (one_le_mul_of_one_le_of_one_le (one_le_constV d hτ_pos) hlog_ge)
    linarith
  have hℓ_min : ℓ ≤ min n m := by
    have : (ℓ : ℝ) ≤ (min n m : ℝ) := hℓ_2V.trans h2V_bd
    exact_mod_cast this
  have hbase := th_rates_local_k_two_sample_at hd hn_min hm_min hP₁ hP₂ hQ.hasLebesgueDensity hε
    hτ_pos hβ hL hγ hs zero_lt_one zero_lt_one hSupp₁ hSupp₂ hfin₁ hfin₂ hℓ_lo hℓ_2V
    (hℓ_min.trans (min_le_left _ _)) hℓ_lo hℓ_2V (hℓ_min.trans (min_le_right _ _))
    hn_ratio hm_ratio hf hreg₁ hreg₂
  have hrate_pos : 0 < multiSourceRate P₁ P₂ Q β γ s n m :=
    multiSourceRate_pos_of_lt_top hP₁ hP₂ hQ hnm2 hγ hs hβ hfin₁ hfin₂
  have hstrict : constTwoSampleOut d θ L α ν β τ 1 1 * multiSourceRate P₁ P₂ Q β γ s n m <
      C_out * multiSourceRate P₁ P₂ Q β γ s n m := by
    dsimp [C_out]
    nlinarith
  exact (measureReal_mono (fun ω hω ↦ hstrict.trans_le hω) (measure_ne_top μ _)).trans hbase

/-- Coupled two-sample local `k`-NN upper bound (`\label{th.upper.bound.two.sample}`,
`main.tex:446-459`, with repaired quantifier order `∀ τ > 1, ∃ N K_coup C_out` and sample-size
coupling `K_coup * log (n * m) ≤ min n m`): the pure two-sample local `k`-NN estimator
`twoSampleLocalKNN n m ⌈V_τ log(nm)⌉ ⌈V_τ log(nm)⌉ β 1 1` achieves the high-probability `L^2(Q)`
minimax rate `minimaxRate P Q β γ s n m`. -/
theorem th_upper_bound_two_sample_localKNN {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β L τ : ℝ} {P_ε : Measure ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hε : IsSubExpNoise α ν P_ε)
    (hβ : 0 < β) (hL : 0 ≤ L) (hτ : 1 < τ) :
    ∃ (N : ℕ) (K_coup C_out : ℝ),
      max 3 (2 * d) ≤ N ∧ 1 ≤ K_coup ∧ 0 < C_out ∧
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))},
        InLocalMassClass D θ P → InLocalMassClass D θ Q →
        ∀ {n m : ℕ}, N ≤ n → N ≤ m → K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ) →
        ∀ {γ s : ℝ}, 0 ≤ γ → ENNReal.ofReal γ < integrabilityIndex P Q →
        0 ≤ s → ENNReal.ofReal s < integrabilityIndex Q Q →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε₁ Y₁ : Fin n → Ω → ℝ}
          {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X₁ ε₁ Y₁ μ →
          IsRegressionSample d m Q P_ε f_star X₂ ε₂ Y₂ μ →
          let ℓ := Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))
          μ.real {ω |
            C_out * minimaxRate P Q β γ s n m ≤
              ∫ x, (twoSampleLocalKNN n m ℓ ℓ β 1 1
                (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) + 3 * (m : ℝ) ^ (1 - τ) := by
  obtain ⟨N, K_coup, C_out, hN, hK, hC, hmain⟩ :=
    th_upper_bound_multi_source_localKNN hd hD hθ hε hβ hL hτ
  refine ⟨N, K_coup, C_out, hN, hK, hC, ?_⟩
  intro P Q hP hQ n m hn hm hcoup γ s hγ hγ_lt hs hs_lt f_star hf Ω _mΩ
    X₁ ε₁ Y₁ X₂ ε₂ Y₂ μ hreg₁ hreg₂ ℓ
  simpa only [multiSourceRate_self] using
    hmain hP hQ hQ hn hm hcoup hγ hγ_lt hs hs_lt hf hreg₁ hreg₂

section FallbackEstimator

/-- Coupling-free plug-in two-sample local `k`-NN estimator: uses `twoSampleLocalKNN` when
`K_coup * Real.log (n * m) ≤ min n m`, and otherwise falls back to `oneSampleLocalKNN` on the
larger sample (`X₂, Y₂` when `n ≤ m`, and `X₁, Y₁` when `m < n`). Depends only on
`(d, n, m, β, τ, K_coup)`. -/
@[expose] noncomputable def twoSampleFallbackKNN {d : ℕ} (n m : ℕ) (β τ K_coup : ℝ)
    (X₁ : Fin n → EuclideanSpace ℝ (Fin d)) (Y₁ : Fin n → ℝ)
    (X₂ : Fin m → EuclideanSpace ℝ (Fin d)) (Y₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite _ (K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ)) (Classical.propDecidable _)
    (twoSampleLocalKNN n m
      (Nat.ceil (constV d τ * Real.log ((n : ℝ) * m)))
      (Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))) β 1 1 X₁ Y₁ X₂ Y₂ x)
    (if n ≤ m then
      oneSampleLocalKNN m (Nat.ceil (constV d τ * Real.log (m : ℝ))) β 1 X₂ Y₂ x
    else
      oneSampleLocalKNN n (Nat.ceil (constV d τ * Real.log (n : ℝ))) β 1 X₁ Y₁ x)

/-- Definitional unfolding of `twoSampleFallbackKNN`. -/
lemma twoSampleFallbackKNN_def {d : ℕ} (n m : ℕ) (β τ K_coup : ℝ)
    (X₁ : Fin n → EuclideanSpace ℝ (Fin d)) (Y₁ : Fin n → ℝ)
    (X₂ : Fin m → EuclideanSpace ℝ (Fin d)) (Y₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoSampleFallbackKNN n m β τ K_coup X₁ Y₁ X₂ Y₂ x =
      @ite _ (K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ)) (Classical.propDecidable _)
        (twoSampleLocalKNN n m
          (Nat.ceil (constV d τ * Real.log ((n : ℝ) * m)))
          (Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))) β 1 1 X₁ Y₁ X₂ Y₂ x)
        (if n ≤ m then
          oneSampleLocalKNN m (Nat.ceil (constV d τ * Real.log (m : ℝ))) β 1 X₂ Y₂ x
        else
          oneSampleLocalKNN n (Nat.ceil (constV d τ * Real.log (n : ℝ))) β 1 X₁ Y₁ x) := rfl

/-- Reduction of `twoSampleFallbackKNN` under sample-size coupling
`K_coup * Real.log (n * m) ≤ min n m`. -/
lemma twoSampleFallbackKNN_of_le {d : ℕ} {n m : ℕ} {β τ K_coup : ℝ}
    {X₁ : Fin n → EuclideanSpace ℝ (Fin d)} {Y₁ : Fin n → ℝ}
    {X₂ : Fin m → EuclideanSpace ℝ (Fin d)} {Y₂ : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hcoup : K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ)) :
    twoSampleFallbackKNN n m β τ K_coup X₁ Y₁ X₂ Y₂ x =
      twoSampleLocalKNN n m
        (Nat.ceil (constV d τ * Real.log ((n : ℝ) * m)))
        (Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))) β 1 1 X₁ Y₁ X₂ Y₂ x := by
  rw [twoSampleFallbackKNN_def, ite_eq_left_iff.mpr fun h ↦ absurd hcoup h]

/-- Reduction of `twoSampleFallbackKNN` outside coupling when `n ≤ m`. -/
lemma twoSampleFallbackKNN_of_not_le_of_le {d : ℕ} {n m : ℕ} {β τ K_coup : ℝ}
    {X₁ : Fin n → EuclideanSpace ℝ (Fin d)} {Y₁ : Fin n → ℝ}
    {X₂ : Fin m → EuclideanSpace ℝ (Fin d)} {Y₂ : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hnot : ¬ K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ)) (hnm : n ≤ m) :
    twoSampleFallbackKNN n m β τ K_coup X₁ Y₁ X₂ Y₂ x =
      oneSampleLocalKNN m (Nat.ceil (constV d τ * Real.log (m : ℝ))) β 1 X₂ Y₂ x := by
  rw [twoSampleFallbackKNN_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    ite_eq_left_iff.mpr fun h ↦ absurd hnm h]

/-- Reduction of `twoSampleFallbackKNN` outside coupling when `m < n`. -/
lemma twoSampleFallbackKNN_of_not_le_of_gt {d : ℕ} {n m : ℕ} {β τ K_coup : ℝ}
    {X₁ : Fin n → EuclideanSpace ℝ (Fin d)} {Y₁ : Fin n → ℝ}
    {X₂ : Fin m → EuclideanSpace ℝ (Fin d)} {Y₂ : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hnot : ¬ K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ)) (hmn : m < n) :
    twoSampleFallbackKNN n m β τ K_coup X₁ Y₁ X₂ Y₂ x =
      oneSampleLocalKNN n (Nat.ceil (constV d τ * Real.log (n : ℝ))) β 1 X₁ Y₁ x := by
  rw [twoSampleFallbackKNN_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hmn)]

/-- Joint measurability of `((X₁, Y₁), (X₂, Y₂), x) ↦ twoSampleFallbackKNN ... x`. -/
theorem measurable_uncurry_twoSampleFallbackKNN {d n m : ℕ} (β τ K_coup : ℝ) :
    Measurable (fun p :
        ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
        EuclideanSpace ℝ (Fin d) ↦
      twoSampleFallbackKNN n m β τ K_coup p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
  by_cases hcoup : K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ)
  · simp_rw [twoSampleFallbackKNN_of_le hcoup]
    exact measurable_uncurry_twoSampleLocalKNN β 1 1
  · by_cases hnm : n ≤ m
    · simp_rw [twoSampleFallbackKNN_of_not_le_of_le hcoup hnm]
      have hcomp :
          (fun p : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
              ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
              EuclideanSpace ℝ (Fin d) ↦
            oneSampleLocalKNN m (Nat.ceil (constV d τ * Real.log (m : ℝ))) β 1
              p.2.1.1 p.2.1.2 p.2.2) =
          (fun q : ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
              EuclideanSpace ℝ (Fin d) ↦
            oneSampleLocalKNN m (Nat.ceil (constV d τ * Real.log (m : ℝ))) β 1
              q.1.1 q.1.2 q.2) ∘ Prod.snd := rfl
      rw [hcomp]
      exact (measurable_uncurry_oneSampleLocalKNN β 1).comp measurable_snd
    · simp_rw [twoSampleFallbackKNN_of_not_le_of_gt hcoup (lt_of_not_ge hnm)]
      have hcomp :
          (fun p : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
              ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
              EuclideanSpace ℝ (Fin d) ↦
            oneSampleLocalKNN n (Nat.ceil (constV d τ * Real.log (n : ℝ))) β 1
              p.1.1 p.1.2 p.2.2) =
          (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
              EuclideanSpace ℝ (Fin d) ↦
            oneSampleLocalKNN n (Nat.ceil (constV d τ * Real.log (n : ℝ))) β 1
              q.1.1 q.1.2 q.2) ∘ fun p ↦ (p.1, p.2.2) := rfl
      rw [hcomp]
      exact (measurable_uncurry_oneSampleLocalKNN β 1).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

/-- Sample-wise `L^2(Q)` integrability of `(twoSampleFallbackKNN ... x - f_star x)^2`. -/
theorem integrable_sq_twoSampleFallbackKNN_sub {d n m : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (β τ K_coup : ℝ)
    (X₁ : Fin n → EuclideanSpace ℝ (Fin d)) (Y₁ : Fin n → ℝ)
    (X₂ : Fin m → EuclideanSpace ℝ (Fin d)) (Y₂ : Fin m → ℝ)
    {L : ℝ} (hβ : 0 < β) {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f_star ∈ holderBall d L β) :
    Integrable (fun x ↦
      (twoSampleFallbackKNN n m β τ K_coup X₁ Y₁ X₂ Y₂ x - f_star x) ^ 2) Q := by
  by_cases hcoup : K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ)
  · simp_rw [twoSampleFallbackKNN_of_le hcoup]
    exact integrable_sq_twoSampleLocalKNN_sub β 1 1 X₁ Y₁ X₂ Y₂ hβ hf
  · by_cases hnm : n ≤ m
    · simp_rw [twoSampleFallbackKNN_of_not_le_of_le hcoup hnm]
      exact integrable_sq_oneSampleLocalKNN_sub β 1 X₂ Y₂ hβ hf
    · simp_rw [twoSampleFallbackKNN_of_not_le_of_gt hcoup (lt_of_not_ge hnm)]
      exact integrable_sq_oneSampleLocalKNN_sub β 1 X₁ Y₁ hβ hf

end FallbackEstimator

private lemma isAccelRegime_swap {rBeta γ s : ℝ} {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) :
    isAccelRegime rBeta s γ m n ↔ isAccelRegime rBeta γ s n m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hpow_iff : ∀ {a b x y : ℝ}, 0 < a → 0 < b → 0 < x → 0 < y →
      (x ≤ y ^ (a / b) ↔ x ^ (b / a) ≤ y) := fun {a b x y} ha hb hx hy ↦ by
    have h1 : (a / b) * (b / a) = 1 := by field_simp [ha.ne', hb.ne']
    have h2 : (b / a) * (a / b) = 1 := by field_simp [ha.ne', hb.ne']
    constructor <;> intro h
    · have hp := Real.rpow_le_rpow hx.le h (div_pos hb ha).le
      rwa [← Real.rpow_mul hy.le, h1, Real.rpow_one] at hp
    · have hp := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) h (div_pos ha hb).le
      rwa [← Real.rpow_mul hx.le, h2, Real.rpow_one] at hp
  simp only [isAccelRegime_iff]
  constructor
  · rintro ⟨hs, hγ, hsup, h1 | h2⟩
    · refine ⟨hγ, hs, by linarith, Or.inr ⟨(hpow_iff hs hγ hn_pos hm_pos).mp h1.2, h1.1⟩⟩
    · refine ⟨hγ, hs, by linarith, Or.inl ⟨h2.2, (hpow_iff hγ hs hm_pos hn_pos).mpr h2.1⟩⟩
  · rintro ⟨hγ, hs, hsup, h1 | h2⟩
    · refine ⟨hs, hγ, by linarith, Or.inr ⟨(hpow_iff hγ hs hm_pos hn_pos).mp h1.2, h1.1⟩⟩
    · refine ⟨hs, hγ, by linarith, Or.inl ⟨h2.2, (hpow_iff hs hγ hn_pos hm_pos).mpr h2.1⟩⟩

private lemma multiSourceRate_swap {d : ℕ}
    (P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))) (β γ s : ℝ) {n m : ℕ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) :
    multiSourceRate P₂ P₁ Q β s γ m n = multiSourceRate P₁ P₂ Q β γ s n m := by
  rw [multiSourceRate_def, multiSourceRate_def, mul_comm m n]
  congr 1
  rw [multiSourceRateENNReal_def, multiSourceRateENNReal_def]
  dsimp only
  rw [mul_comm (m : ℝ) (n : ℝ)]
  by_cases hacc : isAccelRegime (smoothnessRate d β) γ s n m
  · have hacc' : isAccelRegime (smoothnessRate d β) s γ m n :=
      (isAccelRegime_swap hn1 hm1).mpr hacc
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hacc' h, ite_eq_left_iff.mpr fun h ↦ absurd hacc h]
    have hne : γ - s ≠ 0 := sub_ne_zero.mpr hacc.ne
    have hne' : s - γ ≠ 0 := sub_ne_zero.mpr hacc.ne.symm
    have ha : (smoothnessRate d β - γ) / (s - γ) = (γ - smoothnessRate d β) / (γ - s) := by
      field_simp [hne, hne']; ring
    have hb : (s - smoothnessRate d β) / (s - γ) = (smoothnessRate d β - s) / (γ - s) := by
      field_simp [hne, hne']; ring
    rw [ha, hb]
    ring
  · have hnot' : ¬ isAccelRegime (smoothnessRate d β) s γ m n :=
      (isAccelRegime_swap hn1 hm1).not.mpr hacc
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot', ite_eq_right_iff.mpr fun h ↦ absurd h hacc,
      min_comm]

private lemma one_le_mul_transferFn_rpow_of_inv_le {d : ℕ} {D θ r a K_coup x : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hr0 : 0 ≤ r) (ha0 : 0 ≤ a) (hra1 : r * a ≤ 1) (hfin : transferFn P Q r < ⊤)
    (hKc1 : 1 ≤ K_coup) (hx_ge : K_coup⁻¹ ≤ x) :
    1 ≤ (max 1 D) * K_coup * ((transferFn P Q r).toReal ^ a * x ^ (r * a)) := by
  have hD_pos : 0 < D := hP.D_pos
  have hKc_pos : 0 < K_coup := zero_lt_one.trans_le hKc1
  have hmaxD_pos : 0 < max 1 D := zero_lt_one.trans_le (le_max_left 1 D)
  have hmaxD_ge1 : 1 ≤ max 1 D := le_max_left 1 D
  have hra0 : 0 ≤ r * a := mul_nonneg hr0 ha0
  have hT_ge : (max 1 D)⁻¹ ≤ (transferFn P Q r).toReal ^ a := by
    have h1 : D ^ (-r) ≤ (transferFn P Q r).toReal :=
      transferFn_toReal_ge_rpow_neg_of_inLocalMassClass hP hQ hr0 hfin
    have h2 : (D ^ (-r)) ^ a ≤ (transferFn P Q r).toReal ^ a :=
      Real.rpow_le_rpow (Real.rpow_nonneg hD_pos.le _) h1 ha0
    have h3 : D ^ (-(r * a)) = (D ^ (-r)) ^ a := by
      rw [← Real.rpow_mul hD_pos.le, neg_mul]
    have h4 : (max 1 D) ^ (-(r * a)) ≤ D ^ (-(r * a)) :=
      Real.rpow_le_rpow_of_nonpos hD_pos (le_max_right 1 D) (neg_nonpos.mpr hra0)
    have h5 : (max 1 D) ^ (-1 : ℝ) ≤ (max 1 D) ^ (-(r * a)) :=
      Real.rpow_le_rpow_of_exponent_le hmaxD_ge1 (neg_le_neg hra1)
    rw [Real.rpow_neg_one] at h5
    exact h5.trans (h4.trans (h3.trans_le h2))
  have hx_pow : K_coup⁻¹ ≤ x ^ (r * a) := by
    have h1 : (K_coup⁻¹) ^ (r * a) ≤ x ^ (r * a) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hKc_pos.le) hx_ge hra0
    have h2 : K_coup ^ (-1 : ℝ) ≤ K_coup ^ (-(r * a)) :=
      Real.rpow_le_rpow_of_exponent_le hKc1 (neg_le_neg hra1)
    rw [Real.rpow_neg_one, Real.rpow_neg hKc_pos.le, ← Real.inv_rpow hKc_pos.le] at h2
    exact h2.trans h1
  have hprod : (max 1 D)⁻¹ * K_coup⁻¹ ≤ (transferFn P Q r).toReal ^ a * x ^ (r * a) :=
    mul_le_mul hT_ge hx_pow (inv_nonneg.mpr hKc_pos.le) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  calc (1 : ℝ) = ((max 1 D) * K_coup) * ((max 1 D)⁻¹ * K_coup⁻¹) := by
        field_simp [hmaxD_pos.ne', hKc_pos.ne']
    _ ≤ (max 1 D) * K_coup * ((transferFn P Q r).toReal ^ a * x ^ (r * a)) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hmaxD_pos.le hKc_pos.le)

private lemma min_one_le_rpow_of_pos_le_one {X b : ℝ} (hX : 0 ≤ X) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    min 1 X ≤ X ^ b := by
  rcases le_or_gt X 1 with hX1 | h1X
  · rcases eq_or_lt_of_le hX with rfl | hX_pos
    · rw [min_eq_right zero_le_one, Real.zero_rpow hb0.ne']
    · exact (min_le_right 1 X).trans
        ((Real.rpow_one X).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hX_pos hX1 hb1))
  · exact (min_le_left 1 X).trans (Real.one_le_rpow h1X.le hb0.le)

private lemma min_one_oneSample_le_multiSourceRate_of_lt {d n m : ℕ} {D θ β γ s K_coup : ℝ}
    {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hn3 : 3 ≤ n) (hnm : n < m) (hKc_ge1 : 1 ≤ K_coup)
    (hgt : (n : ℝ) < K_coup * Real.log ((n : ℝ) * m))
    (hP₁ : InLocalMassClass D θ P₁) (_hP₂ : InLocalMassClass D θ P₂)
    (hQ : InLocalMassClass D θ Q) (hβ : 0 < β) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hfin₁ : transferFn P₁ Q γ < ⊤) (hfin₂ : transferFn P₂ Q s < ⊤) :
    let r₂ := min s (smoothnessRate d β)
    min 1 ((transferFn P₂ Q r₂).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ r₂) ≤
      (max 1 D) * K_coup * multiSourceRate P₁ P₂ Q β γ s n m := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hm3 : 3 ≤ m := hn3.trans hnm.le
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hnm2 : 2 ≤ n * m := by nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hlog_ge : 1 ≤ Real.log ((n : ℝ) * m) := log_mul_ge_one_of_three_le hn3 hm3
  have hlog_pos : 0 < Real.log ((n : ℝ) * m) := lt_of_lt_of_le zero_lt_one hlog_ge
  have hlogm_ge : 1 ≤ Real.log (m : ℝ) := one_le_real_log_of_three_le hm3
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log ((n : ℝ) * m) :=
    Real.log_le_log hm_pos (le_mul_of_one_le_left hm_pos.le (by exact_mod_cast hn1))
  have hKc_pos : 0 < K_coup := zero_lt_one.trans_le hKc_ge1
  have hKc_inv_le : K_coup⁻¹ ≤ Real.log ((n : ℝ) * m) / (n : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hKc_pos hn_pos, one_mul, mul_comm]
    exact hgt.le
  have hmaxD_ge1 : 1 ≤ max 1 D := le_max_left 1 D
  have hrBeta_lt : smoothnessRate d β < 1 := smoothnessRate_lt_one hβ hd
  have hrBeta_pos : 0 < smoothnessRate d β := smoothnessRate_pos hβ
  set rBeta := smoothnessRate d β
  set r₁ := min γ rBeta
  set r₂ := min s rBeta
  set logArg := Real.log ((n : ℝ) * m)
  have hr₁_nn : 0 ≤ r₁ := le_min hγ hrBeta_pos.le
  have hr₂_nn : 0 ≤ r₂ := le_min hs hrBeta_pos.le
  have hfin_r₁ : transferFn P₁ Q r₁ < ⊤ :=
    transferFn_lt_top_of_le hr₁_nn (min_le_left _ _) hfin₁
  have hfin_r₂ : transferFn P₂ Q r₂ < ⊤ :=
    transferFn_lt_top_of_le hr₂_nn (min_le_left _ _) hfin₂
  have hlogm_div_le : (Real.log (m : ℝ) / (m : ℝ)) ^ r₂ ≤ (logArg / (m : ℝ)) ^ r₂ :=
    Real.rpow_le_rpow (div_nonneg (zero_le_one.trans hlogm_ge) hm_pos.le)
      (div_le_div_of_nonneg_right hlogm_le hm_pos.le) hr₂_nn
  have hX_le : (transferFn P₂ Q r₂).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ r₂ ≤
      (transferFn P₂ Q r₂).toReal * (logArg / (m : ℝ)) ^ r₂ :=
    mul_le_mul_of_nonneg_left hlogm_div_le ENNReal.toReal_nonneg
  by_cases hacc : isAccelRegime rBeta γ s n m
  · rw [multiSourceRate_of_isAccelRegime hnm2 hacc]
    have hnm_up : n ≤ m ∧ (m : ℝ) ≤ (n : ℝ) ^ (γ / s) := by
      rcases hacc.2.2.2 with h1 | h2
      · exact h1
      · exact absurd h2.2 (not_le_of_gt hnm)
    have hgs_gt : 1 < γ / s := by
      by_contra hle
      have hpow_le : (n : ℝ) ^ (γ / s) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (not_lt.mp hle)).trans_eq
          (Real.rpow_one _)
      have hnm_real : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
      linarith [hnm_up.2]
    have hs_lt_γ : s < γ := (one_lt_div hacc.2.1).mp hgs_gt
    have hsr : s < rBeta := by
      rcases mul_neg_iff.mp hacc.2.2.1 with ⟨_, h2⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    have hr₂_eq : r₂ = s := min_eq_left hsr.le
    rw [hr₂_eq] at hX_le ⊢
    have hw := accelWeight_mem_Ioo hacc.2.2.1
    set a := (rBeta - s) / (γ - s)
    set b := (γ - rBeta) / (γ - s)
    have ha0 : 0 < a := hw.1
    have hb0 : 0 < b := hw.2.2.1
    have hb1 : b < 1 := hw.2.2.2.1
    have hexp_sum : γ * a + s * b = rBeta := by
      have hne : γ - s ≠ 0 := sub_ne_zero.mpr hacc.ne
      dsimp [a, b]; field_simp [hne]; ring
    have hga_le1 : γ * a ≤ 1 := by
      have hsb : 0 ≤ s * b := mul_nonneg hacc.2.1.le hb0.le
      linarith
    have hleft := one_le_mul_transferFn_rpow_of_inv_le hP₁ hQ.hasLebesgueDensity hacc.1.le ha0.le
      hga_le1 hfin₁ hKc_ge1 hKc_inv_le
    have hX_nn : 0 ≤ (transferFn P₂ Q s).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ s :=
      mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hlogm_ge) hm_pos.le) _)
    have hmin_le : min 1 ((transferFn P₂ Q s).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ s) ≤
        ((transferFn P₂ Q s).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ s) ^ b :=
      min_one_le_rpow_of_pos_le_one hX_nn hb0 hb1.le
    have hXb_le : ((transferFn P₂ Q s).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ s) ^ b ≤
        (transferFn P₂ Q s).toReal ^ b * (logArg / (m : ℝ)) ^ (s * b) := by
      calc ((transferFn P₂ Q s).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ s) ^ b
          ≤ ((transferFn P₂ Q s).toReal * (logArg / (m : ℝ)) ^ s) ^ b :=
            Real.rpow_le_rpow hX_nn hX_le hb0.le
        _ = (transferFn P₂ Q s).toReal ^ b * ((logArg / (m : ℝ)) ^ s) ^ b :=
            Real.mul_rpow ENNReal.toReal_nonneg
              (Real.rpow_nonneg (div_nonneg hlog_pos.le hm_pos.le) _)
        _ = (transferFn P₂ Q s).toReal ^ b * (logArg / (m : ℝ)) ^ (s * b) := by
            rw [← Real.rpow_mul (div_nonneg hlog_pos.le hm_pos.le)]
    have hmin_nn : 0 ≤ min 1 ((transferFn P₂ Q s).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ s) :=
      le_min zero_le_one hX_nn
    calc min 1 ((transferFn P₂ Q s).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ s)
        = 1 * min 1 ((transferFn P₂ Q s).toReal * (Real.log (m : ℝ) / (m : ℝ)) ^ s) :=
          (one_mul _).symm
      _ ≤ ((max 1 D) * K_coup * ((transferFn P₁ Q γ).toReal ^ a * (logArg / (n : ℝ)) ^ (γ * a))) *
            ((transferFn P₂ Q s).toReal ^ b * (logArg / (m : ℝ)) ^ (s * b)) :=
          mul_le_mul hleft (hmin_le.trans hXb_le) hmin_nn (by positivity)
      _ = (max 1 D) * K_coup *
            ((transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b *
              (logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) := by ring
  · rw [multiSourceRate_of_not_isAccelRegime hnm2 hacc hfin_r₁ hfin_r₂,
      mul_min_of_nonneg _ _ (mul_nonneg (zero_le_one.trans hmaxD_ge1) (zero_le_one.trans hKc_ge1))]
    refine le_min ?_ ?_
    · have hr₁_le1 : r₁ * 1 ≤ 1 := by linarith [min_le_right γ rBeta]
      have h1 := one_le_mul_transferFn_rpow_of_inv_le hP₁ hQ.hasLebesgueDensity hr₁_nn zero_le_one
        hr₁_le1 hfin_r₁ hKc_ge1 hKc_inv_le
      simp only [Real.rpow_one, mul_one] at h1
      exact (min_le_left _ _).trans h1
    · refine (min_le_right _ _).trans (hX_le.trans ?_)
      exact le_mul_of_one_le_left
        (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (div_nonneg hlog_pos.le hm_pos.le) _))
        (one_le_mul_of_one_le_of_one_le hmaxD_ge1 hKc_ge1)

/-- Coupling-free multi-source upper bound (Section 3.1 remark at `main.tex:462`): for `1 ≤ d`,
`0 < D`, `0 < θ`, sub-exponential noise `IsSubExpNoise α ν P_ε`, `0 < β`, `0 ≤ L`, and `1 < τ`,
there exist `N ≥ max 3 (2 * d)`, `1 ≤ K_coup`, and `0 < C_out` (depending only on
`(d, D, θ, L, α, ν, β, τ)`) such that `twoSampleFallbackKNN n m β τ K_coup` achieves the
high-probability `L^2(Q)` rate `multiSourceRate P₁ P₂ Q β γ s n m` for all `n, m ≥ N` with no
sample-size coupling hypothesis. -/
theorem th_upper_bound_multi_source {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β L τ : ℝ} {P_ε : Measure ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hε : IsSubExpNoise α ν P_ε)
    (hβ : 0 < β) (hL : 0 ≤ L) (hτ : 1 < τ) :
    ∃ (N : ℕ) (K_coup C_out : ℝ),
      max 3 (2 * d) ≤ N ∧ 1 ≤ K_coup ∧ 0 < C_out ∧
      ∀ {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))},
        InLocalMassClass D θ P₁ → InLocalMassClass D θ P₂ → InLocalMassClass D θ Q →
        ∀ {n m : ℕ}, N ≤ n → N ≤ m →
        ∀ {γ s : ℝ}, 0 ≤ γ → ENNReal.ofReal γ < integrabilityIndex P₁ Q →
        0 ≤ s → ENNReal.ofReal s < integrabilityIndex P₂ Q →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε₁ Y₁ : Fin n → Ω → ℝ}
          {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P₁ P_ε f_star X₁ ε₁ Y₁ μ →
          IsRegressionSample d m P₂ P_ε f_star X₂ ε₂ Y₂ μ →
          μ.real {ω |
            C_out * multiSourceRate P₁ P₂ Q β γ s n m ≤
              ∫ x, (twoSampleFallbackKNN n m β τ K_coup
                (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) + 3 * (m : ℝ) ^ (1 - τ) := by
  obtain ⟨N_two, K_coup, C_two, hN_two_min, hKc_ge1, hCtwo_pos, hmain_two⟩ :=
    th_upper_bound_multi_source_localKNN hd hD hθ hε hβ hL hτ
  obtain ⟨N_one, C_one, hN_one_min, hCone_pos, hmain_one⟩ :=
    cor_upper_bound_one_sample_P_min_one hd hD hθ hε hβ hL hτ
  obtain ⟨N_2log, _, hN_2log⟩ := exists_nat_threshold_log_le d (2 * K_coup)
  let N : ℕ := max (max N_two N_one) N_2log
  let C_out : ℝ := max C_two (C_one * (max 1 D) * K_coup) + 1
  have hN_min : max 3 (2 * d) ≤ N := hN_two_min.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCout_pos : 0 < C_out := by
    have hmaxD : 0 ≤ max 1 D := le_trans zero_le_one (le_max_left 1 D)
    have hKc0 : 0 ≤ K_coup := zero_le_one.trans hKc_ge1
    have hC2_lt : 0 < max C_two (C_one * (max 1 D) * K_coup) :=
      lt_of_lt_of_le hCtwo_pos (le_max_left _ _)
    dsimp [C_out]
    linarith
  refine ⟨N, K_coup, C_out, hN_min, hKc_ge1, hCout_pos, ?_⟩
  intro P₁ P₂ Q hP₁ hP₂ hQ n m hn hm γ s hγ hγ_lt hs hs_lt f_star hf Ω _mΩ
    X₁ ε₁ Y₁ X₂ ε₂ Y₂ μ hreg₁ hreg₂
  have _hQ_prob := hQ.isProbabilityMeasure
  have _hμ_prob := hreg₁.1.1
  have hn_two : N_two ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hm_two : N_two ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hn_one : N_one ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hm_one : N_one ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hn_2log : N_2log ≤ n := (le_max_right _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans (hN_two_min.trans hn_two)
  have hm3 : 3 ≤ m := (le_max_left 3 (2 * d)).trans (hN_two_min.trans hm_two)
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  by_cases hcoup : K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ)
  · simp_rw [twoSampleFallbackKNN_of_le hcoup]
    have hC2_le : C_two ≤ C_out := (le_max_left _ _).trans (by dsimp [C_out]; linarith)
    have hle : C_two * multiSourceRate P₁ P₂ Q β γ s n m ≤
        C_out * multiSourceRate P₁ P₂ Q β γ s n m :=
      mul_le_mul_of_nonneg_right hC2_le (multiSourceRate_nonneg _ _ _ _ _ _ _ _)
    exact (measureReal_mono (fun ω hω ↦ hle.trans hω) (measure_ne_top μ _)).trans
      (hmain_two hP₁ hP₂ hQ hn_two hm_two hcoup hγ hγ_lt hs hs_lt hf hreg₁ hreg₂)
  · have hgt : (min n m : ℝ) < K_coup * Real.log ((n : ℝ) * m) := lt_of_not_ge hcoup
    have hne : n ≠ m := by
      rintro rfl
      have hlog_sq : K_coup * Real.log ((n : ℝ) * n) = 2 * K_coup * Real.log (n : ℝ) := by
        rw [Real.log_mul hn_pos.ne' hn_pos.ne']; ring
      have hbd : K_coup * Real.log ((n : ℝ) * n) ≤ (min n n : ℝ) := by
        rw [hlog_sq, min_self]
        exact hN_2log n hn_2log
      exact hcoup hbd
    have hfin₁ : transferFn P₁ Q γ < ⊤ := transferFn_lt_top_of_lt_integrabilityIndex hγ hγ_lt
    have hfin₂ : transferFn P₂ Q s < ⊤ := transferFn_lt_top_of_lt_integrabilityIndex hs hs_lt
    have hC1_le : C_one * (max 1 D) * K_coup ≤ C_out :=
      (le_max_right _ _).trans (by dsimp [C_out]; linarith)
    by_cases hnm_le : n ≤ m
    · simp_rw [twoSampleFallbackKNN_of_not_le_of_le hcoup hnm_le]
      have hnm_lt : n < m := lt_of_le_of_ne hnm_le hne
      have hgt_n : (n : ℝ) < K_coup * Real.log ((n : ℝ) * m) := by
        rwa [min_eq_left (Nat.cast_le.mpr hnm_le)] at hgt
      have hrate := min_one_oneSample_le_multiSourceRate_of_lt hd hn3 hnm_lt hKc_ge1 hgt_n
        hP₁ hP₂ hQ hβ hγ hs hfin₁ hfin₂
      have hle : C_one * min 1 ((transferFn P₂ Q (min s (smoothnessRate d β))).toReal *
            (Real.log (m : ℝ) / (m : ℝ)) ^ (min s (smoothnessRate d β))) ≤
          C_out * multiSourceRate P₁ P₂ Q β γ s n m :=
        calc _ ≤ C_one * ((max 1 D) * K_coup * multiSourceRate P₁ P₂ Q β γ s n m) :=
              mul_le_mul_of_nonneg_left hrate hCone_pos.le
          _ = (C_one * (max 1 D) * K_coup) * multiSourceRate P₁ P₂ Q β γ s n m := by ring
          _ ≤ C_out * multiSourceRate P₁ P₂ Q β γ s n m :=
              mul_le_mul_of_nonneg_right hC1_le (multiSourceRate_nonneg _ _ _ _ _ _ _ _)
      have hm1_one := hmain_one hP₂ hQ hm_one hs hs_lt hf hreg₂
      dsimp only at hm1_one
      have hsub :
          {ω | C_out * multiSourceRate P₁ P₂ Q β γ s n m ≤
            ∫ x, (oneSampleLocalKNN m (Nat.ceil (constV d τ * Real.log (m : ℝ))) β 1
              (fun i ↦ X₂ i ω) (fun i ↦ Y₂ i ω) x - f_star x) ^ 2 ∂Q} ⊆
          {ω | C_one * min 1 ((transferFn P₂ Q (min s (smoothnessRate d β))).toReal *
              (Real.log (m : ℝ) / (m : ℝ)) ^ (min s (smoothnessRate d β))) ≤
            ∫ x, (oneSampleLocalKNN m (Nat.ceil (constV d τ * Real.log (m : ℝ))) β 1
              (fun i ↦ X₂ i ω) (fun i ↦ Y₂ i ω) x - f_star x) ^ 2 ∂Q} :=
        fun _ hω ↦ hle.trans hω
      have h1 := (measureReal_mono hsub (measure_ne_top μ _)).trans hm1_one
      have hn_nonneg : 0 ≤ 3 * (n : ℝ) ^ (1 - τ) := by positivity
      linarith
    · have hmn_lt : m < n := lt_of_not_ge hnm_le
      simp_rw [twoSampleFallbackKNN_of_not_le_of_gt hcoup hmn_lt]
      have hgt_m : (m : ℝ) < K_coup * Real.log ((m : ℝ) * n) := by
        rw [mul_comm (m : ℝ) (n : ℝ)]
        rwa [min_eq_right (Nat.cast_le.mpr hmn_lt.le)] at hgt
      have hrate := min_one_oneSample_le_multiSourceRate_of_lt hd hm3 hmn_lt hKc_ge1 hgt_m
        hP₂ hP₁ hQ hβ hs hγ hfin₂ hfin₁
      rw [multiSourceRate_swap P₁ P₂ Q β γ s hn1 hm1] at hrate
      have hle : C_one * min 1 ((transferFn P₁ Q (min γ (smoothnessRate d β))).toReal *
            (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β))) ≤
          C_out * multiSourceRate P₁ P₂ Q β γ s n m :=
        calc _ ≤ C_one * ((max 1 D) * K_coup * multiSourceRate P₁ P₂ Q β γ s n m) :=
              mul_le_mul_of_nonneg_left hrate hCone_pos.le
          _ = (C_one * (max 1 D) * K_coup) * multiSourceRate P₁ P₂ Q β γ s n m := by ring
          _ ≤ C_out * multiSourceRate P₁ P₂ Q β γ s n m :=
              mul_le_mul_of_nonneg_right hC1_le (multiSourceRate_nonneg _ _ _ _ _ _ _ _)
      have hn1_one := hmain_one hP₁ hQ hn_one hγ hγ_lt hf hreg₁
      dsimp only at hn1_one
      have hsub :
          {ω | C_out * multiSourceRate P₁ P₂ Q β γ s n m ≤
            ∫ x, (oneSampleLocalKNN n (Nat.ceil (constV d τ * Real.log (n : ℝ))) β 1
              (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) x - f_star x) ^ 2 ∂Q} ⊆
          {ω | C_one * min 1 ((transferFn P₁ Q (min γ (smoothnessRate d β))).toReal *
              (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β))) ≤
            ∫ x, (oneSampleLocalKNN n (Nat.ceil (constV d τ * Real.log (n : ℝ))) β 1
              (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) x - f_star x) ^ 2 ∂Q} :=
        fun _ hω ↦ hle.trans hω
      have h1 := (measureReal_mono hsub (measure_ne_top μ _)).trans hn1_one
      have hm_nonneg : 0 ≤ 3 * (m : ℝ) ^ (1 - τ) := by positivity
      linarith

/-- Coupling-free main two-sample upper bound (`\label{th.upper.bound.two.sample}`,
`main.tex:446-459`, with repaired quantifier order `∀ τ > 1, ∃ N K_coup C_out` where `C_out`
depends only on `(d, D, θ, L, α, ν, β, τ)` and NO sample-size coupling hypothesis on `(n, m)`):
for all `n, m ≥ N`, the plug-in estimator `twoSampleFallbackKNN n m β τ K_coup` (depending only on
`d, n, m, β, τ, K_coup`) achieves the high-probability `L^2(Q)` minimax rate
`minimaxRate P Q β γ s n m` uniformly over all `P, Q ∈ InLocalMassClass D θ`, all
`0 ≤ γ < integrabilityIndex P Q`, all `0 ≤ s < integrabilityIndex Q Q`, and all
`f_star ∈ holderBall d L β`. -/
theorem th_upper_bound_two_sample {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β L τ : ℝ} {P_ε : Measure ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hε : IsSubExpNoise α ν P_ε)
    (hβ : 0 < β) (hL : 0 ≤ L) (hτ : 1 < τ) :
    ∃ (N : ℕ) (K_coup C_out : ℝ),
      max 3 (2 * d) ≤ N ∧ 1 ≤ K_coup ∧ 0 < C_out ∧
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))},
        InLocalMassClass D θ P → InLocalMassClass D θ Q →
        ∀ {n m : ℕ}, N ≤ n → N ≤ m →
        ∀ {γ s : ℝ}, 0 ≤ γ → ENNReal.ofReal γ < integrabilityIndex P Q →
        0 ≤ s → ENNReal.ofReal s < integrabilityIndex Q Q →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε₁ Y₁ : Fin n → Ω → ℝ}
          {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X₁ ε₁ Y₁ μ →
          IsRegressionSample d m Q P_ε f_star X₂ ε₂ Y₂ μ →
          μ.real {ω |
            C_out * minimaxRate P Q β γ s n m ≤
              ∫ x, (twoSampleFallbackKNN n m β τ K_coup
                (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) + 3 * (m : ℝ) ^ (1 - τ) := by
  obtain ⟨N, K_coup, C_out, hN, hK, hC, hmain⟩ :=
    th_upper_bound_multi_source hd hD hθ hε hβ hL hτ
  refine ⟨N, K_coup, C_out, hN, hK, hC, ?_⟩
  intro P Q hP hQ n m hn hm γ s hγ hγ_lt hs hs_lt f_star hf Ω _mΩ
    X₁ ε₁ Y₁ X₂ ε₂ Y₂ μ hreg₁ hreg₂
  simpa only [multiSourceRate_self] using
    hmain hP hQ hQ hn hm hγ hγ_lt hs hs_lt hf hreg₁ hreg₂

private lemma log_mul_le_of_isAccelRegime {rBeta γ s : ℝ} {n m : ℕ}
    (hγ : 0 < γ) (hs : 0 < s) (hn : 3 ≤ n) (hm : 3 ≤ m) (hacc : isAccelRegime rBeta γ s n m) :
    Real.log ((n : ℝ) * m) ≤ (1 + max (γ / s) (s / γ)) * Real.log ((min n m : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  rw [Real.log_mul hn_pos.ne' hm_pos.ne']
  rcases hacc.2.2.2 with ⟨hnm, hup⟩ | ⟨hlo, hmn⟩
  · have hmin_eq : min n m = n := min_eq_left hnm
    have hlogm_le : Real.log (m : ℝ) ≤ (γ / s) * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log hm_pos hup
      rwa [Real.log_rpow hn_pos] at h1
    rw [hmin_eq]
    calc Real.log (n : ℝ) + Real.log (m : ℝ)
        ≤ Real.log (n : ℝ) + (γ / s) * Real.log (n : ℝ) := by linarith
      _ = (1 + γ / s) * Real.log (n : ℝ) := by ring
      _ ≤ (1 + max (γ / s) (s / γ)) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left (γ / s) (s / γ)]) hlogn_nn
  · have hmin_eq : min n m = m := min_eq_right hmn
    have hlogn_le : Real.log (n : ℝ) ≤ (s / γ) * Real.log (m : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hlo
      rw [Real.log_rpow hn_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hs hγ).le
      have halg : (s / γ) * ((γ / s) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        field_simp [hγ.ne', hs.ne']
      rw [halg] at h2
      linarith
    rw [hmin_eq]
    calc Real.log (n : ℝ) + Real.log (m : ℝ)
        ≤ (s / γ) * Real.log (m : ℝ) + Real.log (m : ℝ) := by linarith
      _ = (1 + s / γ) * Real.log (m : ℝ) := by ring
      _ ≤ (1 + max (γ / s) (s / γ)) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right (γ / s) (s / γ)]) hlogm_nn

/-- Coupling-free two-sample upper bound in the acceleration regime for fixed `0 < γ, 0 < s`:
since `isAccelRegime` forces `log (n * m) ≤ (1 + max (γ / s) (s / γ)) * log (min n m)`,
choosing `N` depending on `(d, β, θ, D, τ, γ, s)` automatically guarantees `K_coup * log (n * m)
≤ min n m` without an external coupling assumption on `(n, m)`. -/
theorem th_upper_bound_two_sample_accel {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β L τ γ s : ℝ} {P_ε : Measure ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hε : IsSubExpNoise α ν P_ε)
    (hβ : 0 < β) (hL : 0 ≤ L) (hτ : 1 < τ) (hγ : 0 < γ) (hs : 0 < s) :
    ∃ (N : ℕ) (C_out : ℝ),
      max 3 (2 * d) ≤ N ∧ 0 < C_out ∧
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))},
        InLocalMassClass D θ P → InLocalMassClass D θ Q →
        ∀ {n m : ℕ}, N ≤ n → N ≤ m →
        isAccelRegime (smoothnessRate d β) γ s n m →
        ENNReal.ofReal γ < integrabilityIndex P Q →
        ENNReal.ofReal s < integrabilityIndex Q Q →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε₁ Y₁ : Fin n → Ω → ℝ}
          {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X₁ ε₁ Y₁ μ →
          IsRegressionSample d m Q P_ε f_star X₂ ε₂ Y₂ μ →
          let ℓ := Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))
          μ.real {ω |
            C_out * minimaxRate P Q β γ s n m ≤
              ∫ x, (twoSampleLocalKNN n m ℓ ℓ β 1 1
                (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) + 3 * (m : ℝ) ^ (1 - τ) := by
  obtain ⟨N₀, K_coup, C_out, hN₀_min, hKc_ge1, hCout_pos, hmain⟩ :=
    th_upper_bound_two_sample_localKNN hd hD hθ hε hβ hL hτ
  obtain ⟨N₁, _, hN₁_log⟩ := exists_nat_threshold_log_le d (K_coup * (1 + max (γ / s) (s / γ)))
  refine ⟨max N₀ N₁, C_out, hN₀_min.trans (le_max_left _ _), hCout_pos, ?_⟩
  intro P Q hP hQ n m hn hm hacc hγ_lt hs_lt f_star hf Ω _mΩ X₁ ε₁ Y₁ X₂ ε₂ Y₂ μ
    hreg₁ hreg₂ ℓ
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hm₀ : N₀ ≤ m := (le_max_left _ _).trans hm
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hm₁ : N₁ ≤ m := (le_max_right _ _).trans hm
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans (hN₀_min.trans hn₀)
  have hm3 : 3 ≤ m := (le_max_left 3 (2 * d)).trans (hN₀_min.trans hm₀)
  have hlog_le := log_mul_le_of_isAccelRegime hγ hs hn3 hm3 hacc
  have hcoup : K_coup * Real.log ((n : ℝ) * m) ≤ (min n m : ℝ) := by
    calc K_coup * Real.log ((n : ℝ) * m)
        ≤ K_coup * ((1 + max (γ / s) (s / γ)) * Real.log ((min n m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (zero_le_one.trans hKc_ge1)
      _ = K_coup * (1 + max (γ / s) (s / γ)) * Real.log ((min n m : ℕ) : ℝ) := by ring
      _ ≤ ((min n m : ℕ) : ℝ) := hN₁_log (min n m) (le_min hn₁ hm₁)
      _ = (min n m : ℝ) := by push_cast; rfl
  exact hmain hP hQ hn₀ hm₀ hcoup hγ.le hγ_lt hs.le hs_lt hf hreg₁ hreg₂

end TwoSampleMainTheorems

end Papers.arxiv_2603_05897
