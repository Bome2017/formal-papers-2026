module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Spencer Hill, "Singular
   Relative Entropy Coding with Bits-Back Rejection Sampling", arXiv:2604.06055 (v1),
   https://arxiv.org/abs/2604.06055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06055.BitsBackCoding
public import Papers.arxiv_2604_06055.RejectionSampling
public import Papers.arxiv_2604_06055.SingularChannel

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# One-Shot Rate Analysis and Case-2 Disproof of Theorem 1

Formalization of Section III-A (lines 351–415) and Algorithms 2–3 (lines 538–641) of Flamich
and Hill, *Singular Relative Entropy Coding with Bits-Back Rejection Sampling*
(`arXiv:2604.06055v1`), under standard Lean axioms.

## Main declarations

- **Part 1 (Stage-1 & Stage-3 Bounds)**: `bbrsRateK`, `bbrsRateK_eq_of_singular`,
  `bbrs_rateK_from_dyadicShell`, `bbrs_stage1_dyadicGolomb_bound`,
  `geomCrossEntropyBits_bbrs_expectation_eq`, `geomEntropyBits_bbrsUpperBoundGamma_le`,
  `geomEntropyBits_bbrsUpperBoundGamma_le_add_one`, `deltaQuantizer_add_le_add_two_Delta`,
  `bbrs_rateN_expectation_le`, `bbrs_one_shot_rate_upper_bound`.
- **Part 2 (Stage-2 Decoded Bits & Zero-Bits-Back)**: `pmfCondEntropyBits`,
  `pmfEntropyBase_sub_map_eq_fiber_condEntropy`, `pmfCondEntropyBits_chain_rule_deterministic`,
  `bbrsDecodedBitCost_eq_zero_of_indicator`, `bbrs_stage2_singular_zero_decoded_bits`,
  `bbrs_stage2_singular_zero_decoded_bits_rnDeriv`,
  `bbrs_stage2_singular_zero_decoded_bits_rnDeriv_pmf`,
  `bbrs_stage2_encodeK_expectedLength_ge_entropy_gamma`, `pmf_toMeasure_preimage_singleton`,
  `becGammaMap`, `becGammaPMF_eq_half`, `pmfEntropyBase_bernoulliHalf`,
  `bec_stage2_decodedBits_counterexample`.
- **Part 3 (Theorem 1 Refutation on $1024$-Block Identity Channel, $\Delta = 1$)**:
  `finToFixedBits`, `finToFixedBits_length`, `isPrefixFreeCode_finToFixedBits`, `streamPushBits`,
  `streamPrefixFreeCode`, `BlockIdentityAlphabet`, `blockIdentityInputPMF`,
  `blockIdentityChannelPMF`, `blockIdentityKernel`, `blockIdentityWitness`,
  `isSingularPMFChannel_blockIdentity`, `bbrsGammaFn_blockIdentity`,
  `blockIdentityInputPMF_map_fst`, `pmfEntropyBase_blockIdentity_gamma`,
  `blockIdentity_mutualInfoBits`, `binaryLog_le_geomCrossEntropyBits`,
  `blockIdentity_cond_ratio_eq`, `blockIdentity_stage3_upperBound_eq`,
  `blockIdentity_stage3_geomEntropy_ge`, `blockIdentity_stage3_geomCrossEntropy_ge`,
  `thm_singular_bbrs_one_shot_rate_counterexample`, `thm_singular_bbrs_one_shot_rate_nonvacuity`,
  `thm_singular_bbrs_one_shot_rate_bbrsEncode_counterexample`,
  `thm_singular_bbrs_one_shot_rate_bbrsEncode_nonvacuity`.

## Source correspondence

- Section III-A (lines 372–392): `bbrsRateK`, `bbrs_rateK_from_dyadicShell`,
  `bbrs_stage1_dyadicGolomb_bound`, `geomCrossEntropyBits_bbrs_expectation_eq`,
  `geomEntropyBits_bbrsUpperBoundGamma_le`, `bbrs_rateN_expectation_le`,
  `bbrs_one_shot_rate_upper_bound`.
- Section III-A (lines 394–406) & Algorithms 2–3 (lines 538–641):
  `pmfCondEntropyBits_chain_rule_deterministic`, `bbrs_stage2_singular_zero_decoded_bits`,
  `bbrs_stage2_singular_zero_decoded_bits_rnDeriv`,
  `bbrs_stage2_singular_zero_decoded_bits_rnDeriv_pmf`,
  `bbrs_stage2_encodeK_expectedLength_ge_entropy_gamma`, `bec_stage2_decodedBits_counterexample`.
- Theorem 1 (`\label{thm:singular_bbrs_one_shot_rate}`, lines 354–362): refuted by
  `thm_singular_bbrs_one_shot_rate_counterexample` and
  `thm_singular_bbrs_one_shot_rate_bbrsEncode_counterexample` (notes in `README.md`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Papers.arxiv_2604_06055
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2604_06055

/-! ### Part 1: Sound Stage-1 and Stage-3 Rate Bounds -/

/-- Upper bound $I(Y; \Gamma) + \log_2(I(Y; \Gamma) + 1) + 4$ on the expected bits for $K$. -/
def bbrsRateK (I_YGamma : ℝ) : ℝ := I_YGamma + binaryLog (I_YGamma + 1) + 4

/-- Definitional unfolding of `bbrsRateK`. -/
lemma bbrsRateK_def (I_YGamma : ℝ) :
    bbrsRateK I_YGamma = I_YGamma + binaryLog (I_YGamma + 1) + 4 := by rw [bbrsRateK]

/-- On singular channels ($I(Y; \Gamma) = H_2(\Gamma)$),
`bbrsRateK (I(Y; Γ))` equals $H_2(\Gamma) + \log_2(H_2(\Gamma) + 1) + 4$. -/
theorem bbrsRateK_eq_of_singular {I_YGamma H_Gamma : ℝ} (h_det : I_YGamma = H_Gamma) :
    bbrsRateK I_YGamma = H_Gamma + binaryLog (H_Gamma + 1) + 4 := by rw [bbrsRateK_def, h_det]

/-- Dyadic-shell Stage-1 rate bound for a $1$-indexed PMF $p$ on $\mathbb{N}$ ($p(0) = 0$). -/
theorem bbrs_rateK_from_dyadicShell {p : ℕ → ℝ} (hp0 : p 0 = 0) (hp_nonneg : ∀ k, 0 ≤ p k)
    (hp_sum : HasSum p 1) (hp_log_summable : Summable (fun k : ℕ ↦ (Nat.log 2 k : ℝ) * p k))
    {H_Gamma : ℝ} (hμ : (∑' k : ℕ, (Nat.log 2 k : ℝ) * p k) ≤ H_Gamma) :
    (∑' k : ℕ, Real.negMulLog (p k) / Real.log 2) + 1 ≤
        H_Gamma + binaryLog (H_Gamma + 1) + binaryLog (Real.exp 1) + 1 ∧
      (∑' k : ℕ, Real.negMulLog (p k) / Real.log 2) + 1 ≤ bbrsRateK H_Gamma := by
  set μ := ∑' k : ℕ, (Nat.log 2 k : ℝ) * p k
  have hμ_nn : 0 ≤ μ := tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hp_nonneg k)
  have hdyad := tsum_negMulLog_dyadicShell_le hp0 hp_nonneg hp_sum hp_log_summable
  dsimp only at hdyad; rw [← binaryLog_def, ← binaryLog_def] at hdyad
  have hlog_mono := binaryLog_le_binaryLog (by linarith) (by linarith : μ + 1 ≤ H_Gamma + 1)
  have hexp_lt : binaryLog (Real.exp 1) < 2 := by rw [binaryLog_def]; exact logb_two_exp_one_lt_two
  rw [bbrsRateK_def]; exact ⟨by linarith, by linarith⟩

/-- Constructive Stage-1 prefix-free coding bound via `dyadicGolombCode b` on $k - 1$, bounded
by $\mu_{\mathrm{ub}} + \log_2(\mu_{\mathrm{ub}} + 1) +
  3 \le \mathrm{bbrsRateK}(\mu_{\mathrm{ub}})$. -/
theorem bbrs_stage1_dyadicGolomb_bound {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hrlog_int : Integrable (fun y ↦ (Q.rnDeriv P y).toReal * Real.log (Q.rnDeriv P y).toReal) P) :
    let r := fun y ↦ (Q.rnDeriv P y).toReal
    let p_stop : ℕ → ℝ := fun k ↦ if k = 0 then 0 else grsSurvival P r (k - 1) - grsSurvival P r k
    let μ_ub := (InformationTheory.klDiv Q P).toReal / Real.log 2 +
      (Real.exp (-1) + 1) / Real.log 2 + 1
    ((∑' k : ℕ, Real.negMulLog (p_stop k) / Real.log 2) + 1 ≤
        μ_ub + binaryLog (μ_ub + 1) + binaryLog (Real.exp 1) + 1 ∧
      (∑' k : ℕ, Real.negMulLog (p_stop k) / Real.log 2) + 1 ≤ bbrsRateK μ_ub) ∧
    ∃ b : ℕ,
      InformationTheory.IsPrefixFreeCode (dyadicGolombCode b) ∧
      InformationTheory.IsPrefixFreeCode
        (fun k : {k : ℕ // 1 ≤ k} ↦ dyadicGolombCode b (k.1 - 1)) ∧
      Summable (fun k : ℕ ↦ p_stop k * ((dyadicGolombCode b (k - 1)).length : ℝ)) ∧
      (∑' k : ℕ, p_stop k * ((dyadicGolombCode b (k - 1)).length : ℝ)) ≤
        μ_ub + binaryLog (μ_ub + 1) + 3 ∧
      (∑' k : ℕ, p_stop k * ((dyadicGolombCode b (k - 1)).length : ℝ)) ≤ bbrsRateK μ_ub := by
  intro r p_stop μ_ub
  obtain ⟨hp0, hp_nn, hp_sum, hp_log_sum, hμ_le⟩ :=
    grs_stopping_dyadicShell_le_toReal_klDiv P Q hQP hrlog_int
  have hp0' : p_stop 0 = 0 := hp0; let p_zero : ℕ → ℝ := fun j ↦ p_stop (j + 1)
  have hp0_sum : HasSum p_zero 1 := (hasSum_nat_add_iff (f := p_stop) 1).mpr <| by
    rw [Finset.sum_range_one, hp0', add_zero]; exact hp_sum
  have hp0_log_sum : Summable (fun j : ℕ ↦ (Nat.log 2 (j + 1) : ℝ) * p_zero j) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ (Nat.log 2 k : ℝ) * p_stop k) 1).mpr hp_log_sum
  have hμ_ub_nn : 0 ≤ μ_ub := by
    have := ENNReal.toReal_nonneg (a := InformationTheory.klDiv Q P)
    have := Real.log_pos one_lt_two; have := (Real.exp_pos (-1)).le; dsimp [μ_ub]; positivity
  have hp0_log_mean : (∑' j : ℕ, (Nat.log 2 (j + 1) : ℝ) * p_zero j) ≤ μ_ub := by
    have h := hp_log_sum.tsum_eq_zero_add; rw [hp0, mul_zero, zero_add] at h
    exact h.symm.trans_le hμ_le
  obtain ⟨b, hb_summ, hb_le⟩ := exists_dyadicGolombCode_expectedLength_le
    p_zero (fun j ↦ hp_nn (j + 1)) hp0_sum hp0_log_sum hμ_ub_nn hp0_log_mean
  have hpf_b := isPrefixFreeCode_dyadicGolombCode b
  let g : ℕ → ℝ := fun k ↦ p_stop k * ((dyadicGolombCode b (k - 1)).length : ℝ)
  have hsumm_stop : Summable g :=
    (summable_nat_add_iff (f := g) 1).mp (by simpa [g, p_zero] using hb_summ)
  have htsum_eq :
      (∑' k : ℕ, g k) = ∑' j : ℕ, p_zero j * ((dyadicGolombCode b j).length : ℝ) := by
    have h := hsumm_stop.tsum_eq_zero_add; rw [show g 0 = 0 by simp [g, hp0'], zero_add] at h
    simpa [g, p_zero] using h
  rw [← binaryLog_def] at hb_le
  refine ⟨bbrs_rateK_from_dyadicShell hp0 hp_nn hp_sum hp_log_sum hμ_le, b, hpf_b,
    InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun k₁ k₂ h ↦ Subtype.ext <| by
      have := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hpf_b _ _ h
      have hk₁ := k₁.2; have hk₂ := k₂.2; omega,
    hsumm_stop, htsum_eq ▸ hb_le, by rw [bbrsRateK_def, htsum_eq]; linarith⟩

/-- Stage-3 geometric cross-entropy conditional expectation identity when
$\mathbb{E}[M(\gamma, X) \mid \Gamma = \gamma] = M(\gamma)$. -/
theorem geomCrossEntropyBits_bbrs_expectation_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M_X : Ω → ℝ) (Δ γ : ℝ)
    (hM_int : Integrable M_X P) (hM_mean : (∫ ω, M_X ω ∂P) = bbrsUpperBoundGamma Δ γ) :
    (∫ ω, geomCrossEntropyBits (M_X ω) (bbrsUpperBoundGamma Δ γ) ∂P) =
      geomEntropyBits (bbrsUpperBoundGamma Δ γ) :=
  integral_geomCrossEntropyBits_eq_geomEntropyBits P hM_int hM_mean

private lemma one_le_bbrsUpperBoundGamma {Δ γ : ℝ} (hγΔ : 0 ≤ γ + Δ) :
    1 ≤ bbrsUpperBoundGamma Δ γ := by
  rw [bbrsUpperBoundGamma_def]
  exact (by norm_num : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ)) ▸
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hγΔ

/-- Stage-3 geometric entropy upper bounds at $M(\gamma) = 2^{\gamma + \Delta}$ for
$\gamma + \Delta \ge 0$. -/
theorem geomEntropyBits_bbrsUpperBoundGamma_le {Δ γ : ℝ} (hγΔ : 0 ≤ γ + Δ) :
    geomEntropyBits (bbrsUpperBoundGamma Δ γ) ≤ γ + Δ + binaryLog (Real.exp 1) ∧
      geomEntropyBits (bbrsUpperBoundGamma Δ γ) ≤ γ + Δ + 2 := by
  have h1 := geomEntropyBits_le_logb_add_logb_exp (one_le_bbrsUpperBoundGamma hγΔ)
  rw [← binaryLog_def, binaryLog_bbrsUpperBoundGamma, ← binaryLog_def] at h1
  have hexp_lt : binaryLog (Real.exp 1) < 2 := by rw [binaryLog_def]; exact logb_two_exp_one_lt_two
  exact ⟨h1, by linarith⟩

/-- Small-envelope specialization: for $0 \le \gamma + \Delta \le 1$,
$\mathrm{geomEntropyBits}(2^{\gamma + \Delta}) \le \gamma + \Delta + 1$. -/
theorem geomEntropyBits_bbrsUpperBoundGamma_le_add_one {Δ γ : ℝ}
    (h0 : 0 ≤ γ + Δ) (h1 : γ + Δ ≤ 1) :
    geomEntropyBits (bbrsUpperBoundGamma Δ γ) ≤ γ + Δ + 1 := by
  have hM_le : bbrsUpperBoundGamma Δ γ ≤ 2 := by
    rw [bbrsUpperBoundGamma_def]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans (by norm_num)
  have h := geomEntropyBits_le_logb_add_one_of_le_two (one_le_bbrsUpperBoundGamma h0) hM_le
  rwa [← binaryLog_def, binaryLog_bbrsUpperBoundGamma] at h

/-- Pointwise quantization inequality: for $\Delta > 0$,
$Q_\Delta(c) + \Delta \le c + \Delta \le c + 2\Delta$. -/
theorem deltaQuantizer_add_le_add_two_Delta {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) :
    deltaQuantizer Δ c + Δ ≤ c + Δ ∧ c + Δ ≤ c + 2 * Δ := by
  have hq := deltaQuantizer_le hΔ c; exact ⟨by linarith, by linarith⟩

/-- Stage-3 expected rate bound for $N$ when $\mathbb{E}[c] = I(X; Y)$ and $\Delta > 0$. -/
theorem bbrs_rateN_expectation_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → ℝ) {Δ I_XY : ℝ} (hΔ : 0 < Δ)
    (hc_int : Integrable c P) (hγ_int : Integrable (fun ω ↦ deltaQuantizer Δ (c ω)) P)
    (hc_mean : (∫ ω, c ω ∂P) = I_XY) :
    (∫ ω, (deltaQuantizer Δ (c ω) + Δ) ∂P) ≤ I_XY + Δ ∧
      (∫ ω, (deltaQuantizer Δ (c ω) + Δ) ∂P) + binaryLog (Real.exp 1) ≤
        I_XY + Δ + binaryLog (Real.exp 1) ∧
      (∫ ω, (deltaQuantizer Δ (c ω) + Δ) ∂P) + binaryLog (Real.exp 1) ≤
        I_XY + 2 * Δ + binaryLog (Real.exp 1) := by
  have hint_le := integral_mono hγ_int hc_int (fun ω ↦ deltaQuantizer_le hΔ (c ω))
  have hadd : (∫ ω, (deltaQuantizer Δ (c ω) + Δ) ∂P) = (∫ ω, deltaQuantizer Δ (c ω) ∂P) + Δ := by
    rw [integral_add hγ_int (integrable_const Δ), integral_const, probReal_univ, one_smul]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Repaired one-shot BBRS net rate bound tracking $(H_\Gamma - E_H)$ ($E_H = 0$ if singular). -/
theorem bbrs_one_shot_rate_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ → ℝ} (hp0 : p 0 = 0) (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hp_log_summable : Summable (fun k : ℕ ↦ (Nat.log 2 k : ℝ) * p k))
    {H_Gamma : ℝ} (hμ : (∑' k : ℕ, (Nat.log 2 k : ℝ) * p k) ≤ H_Gamma)
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → ℝ) {Δ I_XY : ℝ} (hΔ : 0 < Δ)
    (hc_int : Integrable c P) (hγ_int : Integrable (fun ω ↦ deltaQuantizer Δ (c ω)) P)
    (hc_mean : (∫ ω, c ω ∂P) = I_XY) (E_H : ℝ) :
    let R_K := (∑' k : ℕ, Real.negMulLog (p k) / Real.log 2) + 1
    let R_N := (∫ ω, (deltaQuantizer Δ (c ω) + Δ) ∂P) + binaryLog (Real.exp 1)
    R_K + R_N - E_H ≤
        I_XY + (H_Gamma - E_H) + binaryLog (H_Gamma + 1) + Δ + 2 * binaryLog (Real.exp 1) + 1 ∧
      R_K + R_N - E_H ≤ I_XY + (H_Gamma - E_H) + binaryLog (H_Gamma + 1) + 2 * Δ + 5 ∧
      (E_H = 0 → R_K + R_N - E_H ≤ I_XY + H_Gamma + binaryLog (H_Gamma + 1) + 2 * Δ + 5) := by
  intro R_K R_N
  have hK := (bbrs_rateK_from_dyadicShell hp0 hp_nonneg hp_sum hp_log_summable hμ).1
  have hN := (bbrs_rateN_expectation_le P c hΔ hc_int hγ_int hc_mean).2.1
  have hexp : binaryLog (Real.exp 1) < 2 := by rw [binaryLog_def]; exact logb_two_exp_one_lt_two
  exact ⟨by linarith, by linarith, fun h0 ↦ by linarith⟩

/-! ### Part 2: Stage-2 Decoded Bits, Chain Rule, and Universal Zero-Bits-Back -/

private lemma pmf_map_toReal_eq_sum_filter {A B : Type*} [Fintype A] [DecidableEq B]
    (p : PMF A) (f : A → B) (b : B) :
    ((p.map f) b).toReal = ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), (p a).toReal := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦
    by split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top], Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : f a = b <;> [simp [h]; simp [h, Ne.symm h]]

/-- Discrete conditional Shannon entropy in bits built on `InformationTheory.pmfEntropyBase 2`. -/
def pmfCondEntropyBits {A B : Type*} [Fintype A] [Fintype B] (pA : PMF A)
    (pBGivenA : A → PMF B) : ℝ :=
  ∑ a : A, (pA a).toReal * InformationTheory.pmfEntropyBase 2 (pBGivenA a)

/-- Definitional unfolding of `pmfCondEntropyBits`. -/
lemma pmfCondEntropyBits_def {A B : Type*} [Fintype A] [Fintype B] (pA : PMF A)
    (pBGivenA : A → PMF B) : pmfCondEntropyBits pA pBGivenA =
      ∑ a : A, (pA a).toReal * InformationTheory.pmfEntropyBase 2 (pBGivenA a) := by
  rw [pmfCondEntropyBits]

/-- Conditional Shannon entropy in bits is always nonnegative. -/
theorem pmfCondEntropyBits_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (pA : PMF A) (pBGivenA : A → PMF B) : 0 ≤ pmfCondEntropyBits pA pBGivenA := by
  rw [pmfCondEntropyBits_def]; exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (InformationTheory.pmfEntropyBase_nonneg 2 (pBGivenA a))

/-- Fiberwise entropy decomposition for `InformationTheory.pmfEntropyBase 2`. -/
theorem pmfEntropyBase_sub_map_eq_fiber_condEntropy {K Γ : Type*} [Fintype K] [Fintype Γ]
    [DecidableEq Γ] (p : PMF K) (f : K → Γ) :
    InformationTheory.pmfEntropyBase 2 p - InformationTheory.pmfEntropyBase 2 (p.map f) =
      (∑ γ : Γ, ∑ k ∈ Finset.univ.filter (fun k ↦ f k = γ),
        ((p k).toReal * Real.log ((p.map f γ).toReal) -
          (p k).toReal * Real.log ((p k).toReal))) / Real.log 2 := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← sub_div]; congr 1
  have h1 : (∑ k : K, Real.negMulLog (p k).toReal) = ∑ γ : Γ,
      ∑ k ∈ Finset.univ.filter (fun k ↦ f k = γ), (-(p k).toReal * Real.log (p k).toReal) :=
    (Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _) _).symm.trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Real.negMulLog]
  have h2 : (∑ γ : Γ, Real.negMulLog ((p.map f) γ).toReal) = ∑ γ : Γ,
      ∑ k ∈ Finset.univ.filter (fun k ↦ f k = γ), (-(p k).toReal * Real.log ((p.map f γ).toReal)) :=
    Finset.sum_congr rfl fun γ _ ↦ by
      rw [Real.negMulLog, pmf_map_toReal_eq_sum_filter p f γ, neg_mul, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact conditional entropy chain rule when $\Gamma = f(Z, K)$ is deterministic in $(Z, K)$. -/
theorem pmfCondEntropyBits_chain_rule_deterministic {Z K Γ : Type*}
    [Fintype Z] [Fintype K] [Fintype Γ] [DecidableEq Γ]
    (pZ : PMF Z) (pKGivenZ : Z → PMF K) (f : Z → K → Γ) :
    pmfCondEntropyBits pZ pKGivenZ -
      pmfCondEntropyBits pZ (fun z ↦ (pKGivenZ z).map (f z)) =
      ∑ z : Z, (pZ z).toReal *
        ((∑ γ : Γ, ∑ k ∈ Finset.univ.filter (fun k ↦ f z k = γ),
          ((pKGivenZ z k).toReal * Real.log (((pKGivenZ z).map (f z) γ).toReal) -
            (pKGivenZ z k).toReal * Real.log ((pKGivenZ z k).toReal))) / Real.log 2) := by
  rw [pmfCondEntropyBits_def, pmfCondEntropyBits_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [← mul_sub,
    pmfEntropyBase_sub_map_eq_fiber_condEntropy]

/-- When $A_k = 1$ and $A_i = 0$ for $1 \le i < k$, stopping probability is $1$ and cost is $0$. -/
theorem bbrsDecodedBitCost_eq_zero_of_indicator (A : ℕ → ℝ) (k : ℕ)
    (hAk : A k = 1) (hAi : ∀ i ∈ Finset.Ico 1 k, A i = 0) :
    bbrsStoppingProb A k = 1 ∧ bbrsDecodedBitCost A k = 0 := by
  have hstop : bbrsStoppingProb A k = 1 := by
    rw [bbrsStoppingProb_def, hAk, one_mul]
    exact Finset.prod_eq_one fun i hi ↦ by rw [hAi i hi, sub_zero]
  exact ⟨hstop, by rw [bbrsDecodedBitCost_eq_neg_logb_stoppingProb A k (by linarith)
    (fun i hi ↦ by linarith [hAi i hi]), hstop, Real.logb_one, neg_zero]⟩

/-- **Universal Zero-Bits-Back on Singular Fibers**: GRS on $E$ ($p = P_Y(E) > 0$) using
`fiberDensityRatio E p` gives deterministic $\{0, 1\}$-acceptance, prob $1$, and cost $0$. -/
theorem bbrs_stage2_singular_zero_decoded_bits {Y : Type*} [MeasurableSpace Y]
    (P_Y : Measure Y) [IsProbabilityMeasure P_Y] {E : Set Y} (hE : MeasurableSet E)
    {p : ℝ} (hp_eq : p = P_Y.real E) (hp_pos : 0 < p) (Z : ℕ → Y) {k : ℕ}
    (hZk : Z k ∈ E) (hZi : ∀ i ∈ Finset.Ico 1 k, Z i ∉ E) (hpow : (1 - p) ^ (k - 1) ≠ 0) :
    let A : ℕ → ℝ := fun i ↦ grsAcceptProb P_Y (fiberDensityRatio E p) (i - 1) (Z i)
    A k = 1 ∧ (∀ i ∈ Finset.Ico 1 k, A i = 0) ∧
      bbrsStoppingProb A k = 1 ∧ bbrsDecodedBitCost A k = 0 := by
  intro A; have hAk := grsAcceptProb_indicator_of_mem P_Y hE hp_eq hp_pos hpow hZk
  have hAi : ∀ i ∈ Finset.Ico 1 k, A i = 0 :=
    fun i hi ↦ grsAcceptProb_indicator_of_notMem P_Y E p (i - 1) (hZi i hi)
  exact ⟨hAk, hAi, bbrsDecodedBitCost_eq_zero_of_indicator A k hAk hAi⟩

/-- **Universal Zero-Bits-Back (Radon–Nikodym Form)**: GRS on `((P_Y[|E]).rnDeriv P_Y y).toReal`
gives cost $0$ whenever $Z_i$ ($1 \le i \le k$) avoid the $P_Y$-null exception set. -/
theorem bbrs_stage2_singular_zero_decoded_bits_rnDeriv {Y : Type*} [MeasurableSpace Y]
    (P_Y : Measure Y) [IsProbabilityMeasure P_Y] {E : Set Y} (hE : MeasurableSet E)
    (hpos : 0 < P_Y.real E) (Z : ℕ → Y) {k : ℕ} (hk1 : 1 ≤ k)
    (hZk : Z k ∈ E) (hZi : ∀ i ∈ Finset.Ico 1 k, Z i ∉ E) (hpow : (1 - P_Y.real E) ^ (k - 1) ≠ 0)
    (h_nonnull : ∀ i ∈ Finset.Icc 1 k,
      Z i ∉ {y : Y | ((P_Y[|E]).rnDeriv P_Y y).toReal ≠
        fiberDensityRatio E (P_Y.real E) y}) :
    let r_rn : Y → ℝ := fun y ↦ ((P_Y[|E]).rnDeriv P_Y y).toReal
    let A_rn : ℕ → ℝ := fun i ↦ grsAcceptProb P_Y r_rn (i - 1) (Z i)
    P_Y {y : Y | r_rn y ≠ fiberDensityRatio E (P_Y.real E) y} = 0 ∧
      (∀ j : ℕ, grsAcceptProb P_Y r_rn j =ᵐ[P_Y]
        grsAcceptProb P_Y (fiberDensityRatio E (P_Y.real E)) j) ∧
      A_rn k = 1 ∧ (∀ i ∈ Finset.Ico 1 k, A_rn i = 0) ∧
      bbrsStoppingProb A_rn k = 1 ∧ bbrsDecodedBitCost A_rn k = 0 := by
  intro r_rn A_rn; have hae := cond_rnDeriv_eq_fiberDensityRatio_ae P_Y hE hpos
  have hA_eq : ∀ i ∈ Finset.Icc 1 k,
      A_rn i = grsAcceptProb P_Y (fiberDensityRatio E (P_Y.real E)) (i - 1) (Z i) := fun i hi ↦ by
    have hpt : r_rn (Z i) = fiberDensityRatio E (P_Y.real E) (Z i) := not_not.mp (h_nonnull i hi)
    rw [show A_rn i = grsAcceptProb P_Y r_rn (i - 1) (Z i) from rfl, grsAcceptProb_apply,
      grsAcceptProb_apply, hpt, grsLevel_congr_ae P_Y hae (i - 1),
      grsSurvival_congr_ae P_Y hae (i - 1)]
  obtain ⟨hAk_f, hAi_f, _, _⟩ :=
    bbrs_stage2_singular_zero_decoded_bits P_Y hE rfl hpos Z hZk hZi hpow
  have hAk := (hA_eq k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).trans hAk_f
  have hAi : ∀ i ∈ Finset.Ico 1 k, A_rn i = 0 := fun i hi ↦ (hA_eq i
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)).trans
    (hAi_f i hi)
  exact ⟨ae_iff.mp hae, fun j ↦ grsAcceptProb_congr_ae P_Y hae j, hAk, hAi,
    bbrsDecodedBitCost_eq_zero_of_indicator A_rn k hAk hAi⟩

private lemma pmf_apply_eq_zero_of_measure_eq_zero {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (pY : PMF Y) {S : Set Y} {y : Y} (hy : y ∈ S)
    (hS : pY.toMeasure S = 0) : pY y = 0 := by
  have h : pY.toMeasure {y} ≤ pY.toMeasure S := measure_mono (Set.singleton_subset_iff.mpr hy)
  rwa [pY.toMeasure_apply_singleton _ (.singleton _), hS, nonpos_iff_eq_zero] at h

/-- **PMF Support Specialization of `bbrs_stage2_singular_zero_decoded_bits_rnDeriv`**:
when `∀ i ∈ Finset.Icc 1 k, pY (Z i) ≠ 0`, GRS on `(pY.toMeasure[|E]).rnDeriv pY.toMeasure` has
bit cost $0$. -/
theorem bbrs_stage2_singular_zero_decoded_bits_rnDeriv_pmf {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (pY : PMF Y) {E : Set Y} (hE : MeasurableSet E)
    (Z : ℕ → Y) {k : ℕ} (hk1 : 1 ≤ k) (hZk : Z k ∈ E) (hZi : ∀ i ∈ Finset.Ico 1 k, Z i ∉ E)
    (hsupp : ∀ i ∈ Finset.Icc 1 k, pY (Z i) ≠ 0) :
    let r_rn : Y → ℝ := fun y ↦ ((pY.toMeasure[|E]).rnDeriv pY.toMeasure y).toReal
    let A_rn : ℕ → ℝ := fun i ↦ grsAcceptProb pY.toMeasure r_rn (i - 1) (Z i)
    A_rn k = 1 ∧ (∀ i ∈ Finset.Ico 1 k, A_rn i = 0) ∧
      bbrsStoppingProb A_rn k = 1 ∧ bbrsDecodedBitCost A_rn k = 0 := by
  intro r_rn A_rn
  have hE_ne : pY.toMeasure E ≠ 0 := fun h0 ↦
    hsupp k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩) (pmf_apply_eq_zero_of_measure_eq_zero pY hZk h0)
  have hpos := ENNReal.toReal_pos hE_ne (measure_ne_top _ _)
  have hpow : (1 - pY.toMeasure.real E) ^ (k - 1) ≠ 0 := by
    cases hk : k - 1 with
    | zero => simp
    | succ m =>
      have hEc_ne : pY.toMeasure Eᶜ ≠ 0 := fun h0 ↦ hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩)
        (pmf_apply_eq_zero_of_measure_eq_zero pY (hZi 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)) h0)
      have hEc_pos : 0 < pY.toMeasure.real Eᶜ := ENNReal.toReal_pos hEc_ne (measure_ne_top _ _)
      have hadd : pY.toMeasure.real E + pY.toMeasure.real Eᶜ = 1 := by
        rw [Measure.real, Measure.real,
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measure_add_measure_compl hE, measure_univ, ENNReal.toReal_one]
      exact pow_ne_zero (m + 1) (by linarith)
  have hnull := ae_iff.mp (cond_rnDeriv_eq_fiberDensityRatio_ae pY.toMeasure hE hpos)
  exact (bbrs_stage2_singular_zero_decoded_bits_rnDeriv pY.toMeasure hE hpos Z hk1 hZk hZi hpow
    fun i hi hmem ↦ hsupp i hi (pmf_apply_eq_zero_of_measure_eq_zero pY hmem hnull)).2.2

/-- **Stage-2 Index Encoding Lower Bound**: when $Z \perp \Gamma$ and $\mathrm{recover}(z, K(\gamma,
z)) = \gamma$, any per-$z$ prefix-free binary code `encK` has expected length $\ge H_2(\Gamma)$. -/
theorem bbrs_stage2_encodeK_expectedLength_ge_entropy_gamma {ΓType Z KType : Type*}
    [Fintype ΓType] [Fintype Z] [Finite KType]
    (pΓ : PMF ΓType) (pZ : PMF Z) (K : ΓType → Z → KType) (recover : Z → KType → ΓType)
    (hrec : ∀ γ z, recover z (K γ z) = γ) (encK : KType → Z → List Bool)
    (hpf : ∀ z : Z, InformationTheory.IsPrefixFreeCode (fun k ↦ encK k z)) :
    InformationTheory.pmfEntropyBase 2 pΓ ≤
      ∑ z : Z, (pZ z).toReal *
        ∑ γ : ΓType, (pΓ γ).toReal * ((encK (K γ z) z).length : ℝ) := by
  classical
  cases nonempty_fintype KType
  have hper_z : ∀ z : Z, InformationTheory.pmfEntropyBase 2 pΓ ≤
      ∑ γ : ΓType, (pΓ γ).toReal * ((encK (K γ z) z).length : ℝ) := fun z ↦ by
    let pK : PMF KType := pΓ.map (fun γ ↦ K γ z)
    have hmap_rec : pK.map (recover z) = pΓ := by
      rw [PMF.map_comp, show recover z ∘ (fun γ ↦ K γ z) = id from funext fun γ ↦ hrec γ z,
        PMF.map_id]
    have hent_le : InformationTheory.pmfEntropyBase 2 pΓ ≤
      InformationTheory.pmfEntropyBase 2 pK := by
      rw [← hmap_rec, pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat]
      exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le pK (recover z))
        (Real.log_pos one_lt_two).le
    have hcode : InformationTheory.pmfEntropyBase 2 pK ≤
        expectedCodeLength pK (fun k ↦ (encK k z).length) := by
      simpa [Fintype.card_bool] using (hpf z).pmfEntropyBase_le_expectedCodeLength (by simp) pK
    refine (hent_le.trans hcode).trans_eq ?_; rw [expectedCodeLength_def]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (Finset.sum_fiberwise_of_maps_to (g := fun γ ↦ K γ z) (fun _ _ ↦ Finset.mem_univ _) _)
    rw [pmf_map_toReal_eq_sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]
  rw [show InformationTheory.pmfEntropyBase 2 pΓ =
    ∑ z : Z, (pZ z).toReal * InformationTheory.pmfEntropyBase 2 pΓ by
      rw [← Finset.sum_mul, pZ.sum_toReal_eq_one, one_mul]]
  exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hper_z z) ENNReal.toReal_nonneg

/-- For any finite `PMF`, the `toMeasure` measure of `f ⁻¹' {y}` equals `(p.map f) y`. -/
lemma pmf_toMeasure_preimage_singleton {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (f : X → Y) (y : Y) :
    p.toMeasure (f ⁻¹' {y}) = (p.map f) y := by
  classical
  cases nonempty_fintype X; rw [PMF.toMeasure_apply_fintype, PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : f x = y <;> [simp [h]; simp [h, Ne.symm h]]

/-- Fiber indicator map $\Gamma : \mathrm{Option}\ \mathrm{Bool} \to \mathrm{Bool}$ for
$\mathrm{BEC}(1/2, 1/2)$. -/
def becGammaMap : Option Bool → Bool | some _ => true | none => false

/-- Evaluation of `becGammaMap` on `some b`. -/
@[simp] lemma becGammaMap_some (b : Bool) : becGammaMap (some b) = true := by rw [becGammaMap]

/-- Evaluation of `becGammaMap` on `none`. -/
@[simp] lemma becGammaMap_none : becGammaMap none = false := by rw [becGammaMap]

private lemma bernoulliHalf_toPMF_true :
    (ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF true =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [Measure.toPMF_apply, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem
    (⟨(1 / 2 : ℝ), by norm_num⟩ : unitInterval) (measurableSet_singleton true) rfl (by decide)]
  congr 1

private lemma bernoulliHalf_toPMF_false :
    (ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF false =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [Measure.toPMF_apply, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem
    (⟨(1 / 2 : ℝ), by norm_num⟩ : unitInterval) (measurableSet_singleton false) (by decide) rfl]
  congr 1; ext; push_cast; norm_num

/-- Pushforward law of `becGammaMap` under the $\mathrm{BEC}(1/2, 1/2)$ marginal output equals the
uniform Bernoulli distribution on `Bool`. -/
theorem becGammaPMF_eq_half :
    (((ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF.bind
      (becChannelPMF (1 / 2))).map becGammaMap) =
      (ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF := by
  have hhalf_sub : (1 - (1 / 2 : ℝ≥0) : ℝ≥0) = 1 / 2 := by ext; push_cast; norm_num
  ext b; cases b
  · simp only [bernoulliHalf_toPMF_false, PMF.map_apply, tsum_fintype, Fintype.sum_option,
      Fintype.sum_bool, becGammaMap_some, becGammaMap_none, ↓reduceIte, Bool.false_eq_true,
      add_zero, PMF.bind_apply, bernoulliHalf_toPMF_true,
      becChannelPMF_apply_none (1 / 2) (by norm_num), ← ENNReal.coe_mul, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) * (1 / 2) + (1 / 2) * (1 / 2) = 1 / 2)
  · have hft : becChannelPMF (1 / 2) false (some true) = 0 :=
      becChannelPMF_apply_some_not (1 / 2) false
    have htf : becChannelPMF (1 / 2) true (some false) = 0 :=
      becChannelPMF_apply_some_not (1 / 2) true
    simp only [bernoulliHalf_toPMF_true, PMF.map_apply, tsum_fintype, Fintype.sum_option,
      Fintype.sum_bool, becGammaMap_some, becGammaMap_none, Bool.true_eq_false, ↓reduceIte,
      zero_add, PMF.bind_apply, bernoulliHalf_toPMF_false, becChannelPMF_apply_some_self,
      hft, htf, hhalf_sub, mul_zero, add_zero, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) * (1 / 2) + (1 / 2) * (1 / 2) = 1 / 2)

/-- The binary Shannon entropy of the uniform Bernoulli distribution on `Bool` is $1$ bit. -/
theorem pmfEntropyBase_bernoulliHalf :
    InformationTheory.pmfEntropyBase 2
      (ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF = 1 := by
  have htoReal : (((1 / 2 : ℝ≥0) : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by rw [ENNReal.coe_toReal]; rfl
  rw [pmfEntropyBase_def, Nat.cast_ofNat, Fintype.sum_bool, bernoulliHalf_toPMF_true,
    bernoulliHalf_toPMF_false, htoReal, Real.negMulLog, one_div, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp [hlog2]; ring

/-- **BEC Stage-2 Counterexample**: $\mathrm{BEC}(1/2, 1/2)$ is singular with $H_2(\Gamma) = 1$
and zero GRS decoded bit cost ($0 < 1$). -/
theorem bec_stage2_decodedBits_counterexample (b : Bool) (Z : ℕ → Option Bool) (k : ℕ)
    (hZk : becGammaMap (Z k) = b) (hZi : ∀ i ∈ Finset.Ico 1 k, becGammaMap (Z i) ≠ b) :
    let pX := (ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF
    let pY := pX.bind (becChannelPMF (1 / 2))
    let E : Set (Option Bool) := becGammaMap ⁻¹' {b}
    let A : ℕ → ℝ := fun i ↦ grsAcceptProb pY.toMeasure (fiberDensityRatio E (1 / 2)) (i - 1) (Z i)
    IsSingularPMFChannel pX (becChannelPMF (1 / 2)) ∧
      InformationTheory.pmfEntropyBase 2 (pY.map becGammaMap) = 1 ∧
      bbrsDecodedBitCost A k = 0 ∧
      bbrsDecodedBitCost A k < InformationTheory.pmfEntropyBase 2 (pY.map becGammaMap) := by
  intro pX pY E A
  have hp_eq : (1 / 2 : ℝ) = pY.toMeasure.real E := by
    rw [Measure.real, pmf_toMeasure_preimage_singleton, becGammaPMF_eq_half]
    cases b <;> [rw [bernoulliHalf_toPMF_false]; rw [bernoulliHalf_toPMF_true]] <;>
      · rw [ENNReal.coe_toReal]; norm_num
  have hent : InformationTheory.pmfEntropyBase 2 (pY.map becGammaMap) = 1 := by
    rw [becGammaPMF_eq_half, pmfEntropyBase_bernoulliHalf]
  have hcost := (bbrs_stage2_singular_zero_decoded_bits pY.toMeasure (Set.toFinite E).measurableSet
    hp_eq (by norm_num) Z hZk hZi (pow_ne_zero _ (by norm_num))).2.2.2
  exact ⟨(isSingularChannel_bec (1 / 2) (1 / 2) (by norm_num) (by norm_num)).2, hent, hcost,
    by linarith⟩

/-! ### Part 3: Case-2 Disproof of Theorem 1 on the $m$-Block Identity Channel -/

/-- Fixed-width `w`-bit little-endian binary encoding of `x : Fin N`. -/
def finToFixedBits {N : ℕ} (w : ℕ) (x : Fin N) : List Bool :=
  List.ofFn (fun i : Fin w ↦ x.val.testBit i.val)

/-- Length of `finToFixedBits w x` is `w`. -/
@[simp] lemma finToFixedBits_length {N : ℕ} (w : ℕ) (x : Fin N) :
    (finToFixedBits w x).length = w := by simp [finToFixedBits]

/-- `finToFixedBits w` is prefix-free on `Fin N` whenever `N ≤ 2 ^ w`. -/
lemma isPrefixFreeCode_finToFixedBits {N : ℕ} (w : ℕ) (hNw : N ≤ 2 ^ w) :
    InformationTheory.IsPrefixFreeCode (finToFixedBits (N := N) w) := by
  rw [isPrefixFreeCode_iff]; refine ⟨fun a b hab ↦ Fin.ext (Nat.eq_of_testBit_eq fun i ↦ ?_),
      fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ ⟨t, ht⟩ ↦ ?_⟩
  · by_cases hi : i < w
    · exact congrFun (List.ofFn_injective hab) ⟨i, hi⟩
    · have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (a.isLt.trans_le (hNw.trans hpow)),
        Nat.testBit_lt_two_pow (b.isLt.trans_le (hNw.trans hpow))]
  · subst ha hb; have hlen := congrArg List.length ht
    rw [List.length_append, finToFixedBits_length, finToFixedBits_length] at hlen
    rw [List.eq_nil_of_length_eq_zero (by omega : t.length = 0), List.append_nil] at ht; exact ht

/-- Push a finite list of bits onto a stream state `s : S` via `C_bit : StreamCode S Bool`. -/
def streamPushBits {S : Type*} (C_bit : StreamCode S Bool) : List Bool → S → S
  | [], s => s
  | b :: bs, s => C_bit.encode (streamPushBits C_bit bs s) b

/-- Base case of `streamPushBits` on the empty list. -/
@[simp] lemma streamPushBits_nil {S : Type*} (C_bit : StreamCode S Bool) (s : S) :
    streamPushBits C_bit [] s = s := by rw [streamPushBits]

/-- Cons step of `streamPushBits`. -/
@[simp] lemma streamPushBits_cons {S : Type*} (C_bit : StreamCode S Bool)
    (b : Bool) (bs : List Bool) (s : S) :
    streamPushBits C_bit (b :: bs) s = C_bit.encode (streamPushBits C_bit bs s) b := by
  rw [streamPushBits]

private def streamPopBits {S : Type*} (C_bit : StreamCode S Bool) : ℕ → S → List Bool × S
  | 0, s => ([], s)
  | n + 1, s =>
    let d := C_bit.decode s; let rest := streamPopBits C_bit n d.1; (d.2 :: rest.1, rest.2)

private lemma streamPopBits_streamPushBits {S : Type*} (C_bit : StreamCode S Bool)
    (bs : List Bool) (s : S) :
    streamPopBits C_bit bs.length (streamPushBits C_bit bs s) = (bs, s) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, streamPushBits_cons, streamPopBits, C_bit.decode_encode, ih]

private lemma streamPopBits_prefix {S : Type*} (C_bit : StreamCode S Bool) : ∀ (m n : ℕ) (s : S),
    m ≤ n → (streamPopBits C_bit m s).1 <+: (streamPopBits C_bit n s).1
  | 0, _, _, _ => List.nil_prefix
  | _ + 1, 0, _, hmn => by omega
  | m + 1, n + 1, s, hmn => by
    simp only [streamPopBits]; exact List.cons_prefix_cons.mpr
      ⟨rfl, streamPopBits_prefix C_bit m n (C_bit.decode s).1 (Nat.le_of_succ_le_succ hmn)⟩

private lemma streamPushBits_prefixFree_inj {S α : Type*} (C_bit : StreamCode S Bool)
    (c : α → List Bool) (hc : InformationTheory.IsPrefixFreeCode c) :
    Function.Injective (fun p : S × α ↦ streamPushBits C_bit (c p.2) p.1) := by
  rintro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ h; dsimp only at h
  have hpf := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc
  have h1 := streamPopBits_streamPushBits C_bit (c x₁) s₁
  have h2 := streamPopBits_streamPushBits C_bit (c x₂) s₂; rw [h] at h1
  have hx : x₁ = x₂ := by
    rcases le_total (c x₁).length (c x₂).length with hl | hl <;>
      have hp := streamPopBits_prefix C_bit _ _ (streamPushBits C_bit (c x₂) s₂) hl <;>
      rw [h1, h2] at hp
    · exact hpf x₁ x₂ hp
    · exact (hpf x₂ x₁ hp).symm
  subst hx; rw [h1] at h2; exact Prod.ext (congrArg Prod.snd h2) rfl

/-- `StreamCode S α` pushing codewords of a prefix-free binary code onto `C_bit`. -/
def streamPrefixFreeCode {S α : Type*} [Nonempty S] [Nonempty α]
    (C_bit : StreamCode S Bool) (c : α → List Bool)
    (hc : InformationTheory.IsPrefixFreeCode c) : StreamCode S α where
  encode s x := streamPushBits C_bit (c x) s
  decode := Function.invFun fun p : S × α ↦ streamPushBits C_bit (c p.2) p.1
  decode_encode s x := Function.leftInverse_invFun (streamPushBits_prefixFree_inj C_bit c hc) (s, x)

/-- Definitional unfolding of `(streamPrefixFreeCode C_bit c hc).encode`. -/
@[simp] lemma streamPrefixFreeCode_encode {S α : Type*} [Nonempty S] [Nonempty α]
    (C_bit : StreamCode S Bool) (c : α → List Bool)
    (hc : InformationTheory.IsPrefixFreeCode c) (s : S) (x : α) :
    (streamPrefixFreeCode C_bit c hc).encode s x = streamPushBits C_bit (c x) s := by
  rw [streamPrefixFreeCode]

/-- Finite alphabet $\Sigma_{b < m} \mathrm{Fin}(2^b)$ of the $m$-block identity channel. -/
abbrev BlockIdentityAlphabet (m : ℕ) : Type := Σ b : Fin m, Fin (2 ^ b.val)

local instance instMeasurableSingletonClassBlockIdentityAlphabet (m : ℕ) :
    MeasurableSingletonClass (BlockIdentityAlphabet m) where
  measurableSet_singleton _ := MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ trivial

private lemma blockIdentity_fiber_sum (m : ℕ) [NeZero m] (b : Fin m) :
    (∑ _ : Fin (2 ^ b.val), ((m : ℝ≥0∞) * (2 : ℝ≥0∞) ^ b.val)⁻¹) = (m : ℝ≥0∞)⁻¹ := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne m)))
      (Or.inl (ENNReal.natCast_ne_top m)), mul_left_comm, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_inv_cancel (pow_ne_zero b.val (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_one]

/-- Input PMF on `BlockIdentityAlphabet m` with mass $(m \cdot 2^b)^{-1}$ at $\langle b, j
\rangle$. -/
def blockIdentityInputPMF (m : ℕ) [NeZero m] : PMF (BlockIdentityAlphabet m) :=
  PMF.ofFintype (fun y : BlockIdentityAlphabet m ↦ ((m : ℝ≥0∞) * (2 : ℝ≥0∞) ^ y.1.val)⁻¹) <| by
    rw [Fintype.sum_sigma]; simp_rw [blockIdentity_fiber_sum m, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)

/-- Evaluation of `blockIdentityInputPMF` at any symbol. -/
@[simp] lemma blockIdentityInputPMF_apply (m : ℕ) [NeZero m] (y : BlockIdentityAlphabet m) :
    blockIdentityInputPMF m y = ((m : ℝ≥0∞) * (2 : ℝ≥0∞) ^ y.1.val)⁻¹ := by
  simp [blockIdentityInputPMF]

/-- Noiseless identity channel PMF $x \mapsto \delta_x$ on `BlockIdentityAlphabet m`. -/
def blockIdentityChannelPMF (m : ℕ) (x : BlockIdentityAlphabet m) :
    PMF (BlockIdentityAlphabet m) := PMF.pure x

/-- Evaluation of `blockIdentityChannelPMF`. -/
@[simp] lemma blockIdentityChannelPMF_apply (m : ℕ) (x y : BlockIdentityAlphabet m) :
    blockIdentityChannelPMF m x y = PMF.pure x y := by rw [blockIdentityChannelPMF]

/-- Measure-theoretic Markov kernel of the $m$-block identity channel. -/
def blockIdentityKernel (m : ℕ) : Kernel (BlockIdentityAlphabet m) (BlockIdentityAlphabet m) :=
  Kernel.ofFunOfCountable fun x ↦ (blockIdentityChannelPMF m x).toMeasure

/-- Explicit singularity witness $g(\langle b, j \rangle) = m \cdot 2^b$. -/
def blockIdentityWitness (m : ℕ) (y : BlockIdentityAlphabet m) : ℝ :=
  (m : ℝ) * (2 : ℝ) ^ y.1.val

/-- Definitional unfolding of `blockIdentityWitness`. -/
@[simp] lemma blockIdentityWitness_apply (m : ℕ) (y : BlockIdentityAlphabet m) :
    blockIdentityWitness m y = (m : ℝ) * (2 : ℝ) ^ y.1.val := by rw [blockIdentityWitness]

/-- The $m$-block identity channel is singular in both `PMF` and measure-theoretic senses. -/
theorem isSingularPMFChannel_blockIdentity (m : ℕ) [NeZero m] :
    IsSingularPMFChannelWith (blockIdentityInputPMF m) (blockIdentityChannelPMF m)
        (blockIdentityWitness m) ∧
      IsSingularPMFChannel (blockIdentityInputPMF m) (blockIdentityChannelPMF m) ∧
      IsSingularChannel (blockIdentityInputPMF m).toMeasure (blockIdentityKernel m) := by
  have hw : IsSingularPMFChannelWith (blockIdentityInputPMF m) (blockIdentityChannelPMF m)
      (blockIdentityWitness m) := fun x y _ hxy ↦ by
    obtain rfl : y = x := by_contra fun hne ↦
      hxy (by simp [blockIdentityChannelPMF, PMF.pure_apply, hne])
    rw [show (blockIdentityInputPMF m).bind (blockIdentityChannelPMF m) =
      blockIdentityInputPMF m from PMF.bind_pure _, blockIdentityChannelPMF_apply,
      PMF.pure_apply_self, ENNReal.toReal_one, blockIdentityInputPMF_apply, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      div_inv_eq_mul, one_mul, blockIdentityWitness_apply]
  exact ⟨hw, ⟨_, hw⟩, by
    rw [blockIdentityKernel]; exact ⟨_, isSingularChannelWith_of_isSingularPMFChannelWith hw⟩⟩

/-- For $m = 2^k$ and $\Delta = 1$, $\Gamma(\langle b, j \rangle) = k + b$. -/
theorem bbrsGammaFn_blockIdentity (k : ℕ) (y : BlockIdentityAlphabet (2 ^ k)) :
    bbrsGammaFn 1 (blockIdentityWitness (2 ^ k)) y = (k + y.1.val : ℝ) := by
  change deltaQuantizer 1 (binaryLog (blockIdentityWitness (2 ^ k) y)) = (k + y.1.val : ℝ)
  rw [blockIdentityWitness_apply, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, binaryLog_pow_two,
    deltaQuantizer_def, div_one, one_mul, Int.floor_natCast, Int.cast_natCast, Nat.cast_add]

/-- The block-index marginal of `blockIdentityInputPMF m` is uniform on `Fin m`. -/
theorem blockIdentityInputPMF_map_fst (m : ℕ) [NeZero m] :
    (blockIdentityInputPMF m).map Sigma.fst = PMF.uniformFintype (Fin m) := by
  ext b; rw [PMF.map_apply, tsum_fintype, Fintype.sum_sigma, PMF.uniformFintype_apply,
    Fintype.card_fin, Finset.sum_eq_single b]
  · simp only [↓reduceIte, blockIdentityInputPMF_apply, blockIdentity_fiber_sum m b]
  · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hb']
  · simp

/-- The binary Shannon entropy of the uniform block index on `Fin (2 ^ k)` equals $k$ bits. -/
theorem pmfEntropyBase_blockIdentity_gamma (k : ℕ) :
    InformationTheory.pmfEntropyBase 2
      ((blockIdentityInputPMF (2 ^ k)).map Sigma.fst) = (k : ℝ) := by
  rw [blockIdentityInputPMF_map_fst, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp [hlog2]

private lemma channelMutualInfoBits_identity_pmf {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (pX : PMF X) (hpX : ∀ x : X, pX x ≠ 0) :
    channelMutualInfoBits pX.toMeasure
      (Kernel.ofFunOfCountable fun x ↦ (PMF.pure x).toMeasure) =
      InformationTheory.pmfEntropyBase 2 pX := by
  classical
  let κ : Kernel X X := Kernel.ofFunOfCountable fun x ↦ (PMF.pure x).toMeasure
  have _ : IsMarkovKernel κ :=
    ⟨fun x ↦ by change IsProbabilityMeasure (PMF.pure x).toMeasure; infer_instance⟩
  set ρ := pX.toMeasure ⊗ₘ κ; have hfst := Measure.fst_compProd pX.toMeasure κ
  have hsnd : ρ.snd = pX.toMeasure := by
    ext s hs; rw [Measure.snd_apply hs, Measure.compProd_apply (measurable_snd hs),
      lintegral_fintype, PMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [pX.toMeasure_apply_singleton x (.singleton x),
      show κ x (Prod.mk x ⁻¹' (Prod.snd ⁻¹' s)) = (PMF.pure x).toMeasure s from rfl,
      PMF.toMeasure_pure_apply x s hs]; by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  have hρ_sing : ∀ p : X × X, ρ {p} = if p.1 = p.2 then pX p.1 else 0 := fun ⟨x, y⟩ ↦ by
    rw [Measure.compProd_apply (.singleton _), lintegral_fintype, Finset.sum_eq_single x]
    · rw [pX.toMeasure_apply_singleton x (.singleton x), show Prod.mk x ⁻¹' {(x, y)} = ({y} : Set X)
        by ext z; simp, show κ x {y} = (PMF.pure x).toMeasure {y} from rfl,
        (PMF.pure x).toMeasure_apply_singleton y (.singleton y), PMF.pure_apply]
      by_cases h : x = y <;> simp [h, eq_comm]
    · intro x' _ hx'
      rw [show Prod.mk x' ⁻¹' {(x, y)} = (∅ : Set X) by ext z; simp [hx'], measure_empty, zero_mul]
    · simp
  have hprod_sing : ∀ p : X × X, (ρ.fst.prod ρ.snd) {p} = pX p.1 * pX p.2 := fun ⟨x, y⟩ ↦ by
    rw [hfst, hsnd, ← Set.singleton_prod_singleton, Measure.prod_prod,
      pX.toMeasure_apply_singleton x (.singleton x), pX.toMeasure_apply_singleton y (.singleton y)]
  have hmi : InformationTheory.mutualInfo ρ =
      ENNReal.ofReal (∑ x : X, Real.negMulLog (pX x).toReal) := by
    rw [InformationTheory.mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton
      (fun ⟨x, y⟩ ↦ by rw [hprod_sing]; exact mul_ne_zero (hpX x) (hpX y)),
      probReal_univ, probReal_univ, add_sub_cancel_right, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_eq_single x]
    · simp only [Measure.real, hρ_sing, hprod_sing, ↓reduceIte, ENNReal.toReal_mul]
      rw [div_mul_eq_div_div, div_self (ENNReal.toReal_pos (hpX x) (pX.apply_ne_top x)).ne',
        one_div, Real.log_inv, Real.negMulLog]; ring
    · intro y _ hy; simp [Measure.real, hρ_sing, Ne.symm hy]
    · simp
  rw [channelMutualInfoBits_def, mutualInfoBits_def, hmi, ENNReal.toReal_ofReal
    (by rw [← pmfShannonEntropyReal_def]; exact pmfShannonEntropyReal_nonneg pX),
    pmfEntropyBase_def, Nat.cast_ofNat]

private lemma sum_fin_val_two_pow (k : ℕ) :
    (∑ b : Fin (2 ^ k), (b.val : ℝ)) = (2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1) / 2 := by
  have hnat : 2 * ∑ b : Fin (2 ^ k), b.val = 2 ^ k * (2 ^ k - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) (2 ^ k)]
    simpa [mul_comm] using Finset.sum_range_id_mul_two (2 ^ k)
  have := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := k))] at this; linarith

/-- Exact base-2 mutual information $I(X; Y) = H_2(X) = k + (2^k - 1) / 2$ of the $2^k$-block
identity channel. -/
theorem blockIdentity_mutualInfoBits (k : ℕ) :
    channelMutualInfoBits (blockIdentityInputPMF (2 ^ k)).toMeasure
      (blockIdentityKernel (2 ^ k)) = (k : ℝ) + ((2 ^ k : ℝ) - 1) / 2 := by
  have hpos : ∀ y : BlockIdentityAlphabet (2 ^ k), blockIdentityInputPMF (2 ^ k) y ≠ 0 := by
    intro y; rw [blockIdentityInputPMF_apply]; exact ENNReal.inv_ne_zero.mpr
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  rw [blockIdentityKernel, show Kernel.ofFunOfCountable (fun x ↦ (blockIdentityChannelPMF
    (2 ^ k) x).toMeasure) = Kernel.ofFunOfCountable (fun x ↦ (PMF.pure x).toMeasure) from rfl,
    channelMutualInfoBits_identity_pmf _ hpos, pmfEntropyBase_def, Nat.cast_ofNat,
    Fintype.sum_sigma]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hblock : ∀ b : Fin (2 ^ k), (∑ j : Fin (2 ^ b.val),
      Real.negMulLog (blockIdentityInputPMF (2 ^ k) ⟨b, j⟩).toReal) =
      ((k : ℝ) + (b.val : ℝ)) * Real.log 2 / (2 : ℝ) ^ k := fun b ↦ by
    have h2b : (2 : ℝ) ^ b.val ≠ 0 := by positivity
    refine (Finset.sum_congr rfl fun _ _ ↦ by
      rw [blockIdentityInputPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Nat.cast_pow,
        Nat.cast_ofNat, ← pow_add, Real.negMulLog, Real.log_inv, Real.log_pow, Nat.cast_add,
        pow_add]).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]; field_simp [h2b]
  simp_rw [hblock, ← Finset.sum_div, ← Finset.sum_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, sum_fin_val_two_pow]; field_simp [hlog2, h2k]

/-- Cross-entropy lower bound $\log_2 M_2 \le \mathrm{Ent}_2[\mathrm{Geom}(M_1) \Vert
\mathrm{Geom}(M_2)]$ whenever $M_1 \ge 1$ and $M_2 > 1$. -/
theorem binaryLog_le_geomCrossEntropyBits {M₁ M₂ : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 < M₂) :
    binaryLog M₂ ≤ geomCrossEntropyBits M₁ M₂ := by
  rw [binaryLog_def, geomCrossEntropyBits_def]; have hM₂_pos := zero_lt_one.trans hM₂
  have hlog_neg := Real.logb_neg one_lt_two
    (sub_pos.mpr ((div_lt_one hM₂_pos).mpr hM₂)) (by linarith [one_div_pos.mpr hM₂_pos])
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hM₁) hlog_neg.le]

/-- Every block index has nonzero marginal probability under `blockIdentityInputPMF m`. -/
lemma blockIdentityInputPMF_map_fst_ne_zero (m : ℕ) [NeZero m] (b : Fin m) :
    ((blockIdentityInputPMF m).map Sigma.fst) b ≠ 0 := by
  rw [blockIdentityInputPMF_map_fst, PMF.uniformFintype_apply, Fintype.card_fin]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m)

/-- Conditional density ratio $P_{X \mid \Gamma}(x \mid b) / P_X(x) = m$ on block $b$. -/
theorem blockIdentity_cond_ratio_eq (m : ℕ) [NeZero m] (x : BlockIdentityAlphabet m) :
    (((blockIdentityInputPMF m).fiberCond Sigma.fst x.1
      (blockIdentityInputPMF_map_fst_ne_zero m x.1)) x).toReal /
      (blockIdentityInputPMF m x).toReal = (m : ℝ) := by
  rw [PMF.fiberCond_apply, Set.indicator_of_mem (Set.mem_preimage.mpr rfl),
    blockIdentityInputPMF_map_fst, PMF.uniformFintype_apply, Fintype.card_fin, inv_inv,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_div_cancel_left₀]
  rw [blockIdentityInputPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  exact inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)) (by positivity))

/-- Stage-3 conditional envelope on block $b$: $M(k + b, X) = 2^{k + b + 1} / 2^k = 2^{b + 1}$. -/
theorem blockIdentity_stage3_upperBound_eq (k : ℕ) (b : Fin (2 ^ k)) :
    bbrsUpperBound 1 ((k : ℝ) + (b.val : ℝ)) ((2 : ℝ) ^ k) = (2 : ℝ) ^ (b.val + 1) := by
  rw [bbrsUpperBound_def, bbrsUpperBoundGamma_def,
    show (k : ℝ) + (b.val : ℝ) + 1 = ((k + (b.val + 1) : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_add, mul_div_cancel_left₀ _ (by positivity)]

private lemma sum_blockIdentity_stage3_lb (k : ℕ) :
    (∑ b : Fin (2 ^ k), (1 / (2 ^ k : ℝ)) * ((k : ℝ) + (b.val : ℝ) + 1)) =
      channelMutualInfoBits (blockIdentityInputPMF (2 ^ k)).toMeasure
        (blockIdentityKernel (2 ^ k)) + 1 := by
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, sum_fin_val_two_pow, blockIdentity_mutualInfoBits]
  field_simp [h2k]

/-- Stage-3 expected geometric entropy lower bound $\mathbb{E}[\mathrm{geomEntropyBits}(M(\Gamma))]
\ge I(X; Y) + 1$. -/
theorem blockIdentity_stage3_geomEntropy_ge (k : ℕ) :
    channelMutualInfoBits (blockIdentityInputPMF (2 ^ k)).toMeasure
        (blockIdentityKernel (2 ^ k)) + 1 ≤
      ∑ b : Fin (2 ^ k), (1 / (2 ^ k : ℝ)) *
        geomEntropyBits (bbrsUpperBoundGamma 1 ((k : ℝ) + (b.val : ℝ))) := by
  rw [← sum_blockIdentity_stage3_lb k]
  refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [binaryLog_bbrsUpperBoundGamma] using
    binaryLog_le_geomEntropyBits (one_le_bbrsUpperBoundGamma (by positivity))

/-- Stage-3 expected geometric cross-entropy lower bound
$\mathbb{E}[\mathrm{Ent}_2[\mathrm{Geom}(M(\Gamma,
  X)) \Vert \mathrm{Geom}(M(\Gamma))]] \ge I(X; Y) + 1$. -/
theorem blockIdentity_stage3_geomCrossEntropy_ge (k : ℕ) :
    channelMutualInfoBits (blockIdentityInputPMF (2 ^ k)).toMeasure
        (blockIdentityKernel (2 ^ k)) + 1 ≤
      ∑ b : Fin (2 ^ k), (1 / (2 ^ k : ℝ)) *
        geomCrossEntropyBits (bbrsUpperBound 1 ((k : ℝ) + (b.val : ℝ)) ((2 : ℝ) ^ k))
          (bbrsUpperBoundGamma 1 ((k : ℝ) + (b.val : ℝ))) := by
  rw [← sum_blockIdentity_stage3_lb k]
  refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hM₁ : 1 ≤ bbrsUpperBound 1 ((k : ℝ) + (b.val : ℝ)) ((2 : ℝ) ^ k) := by
    rw [blockIdentity_stage3_upperBound_eq k b]; exact one_le_pow₀ (by norm_num)
  have hM₂ : 1 < bbrsUpperBoundGamma 1 ((k : ℝ) + (b.val : ℝ)) := by
    rw [bbrsUpperBoundGamma_def]; exact Real.one_lt_rpow (by norm_num) (by positivity)
  simpa [binaryLog_bbrsUpperBoundGamma] using binaryLog_le_geomCrossEntropyBits hM₁ hM₂

/-- Lower bound `1 ≤ bbrsUpperBound 1 (10 + b.val) 1024` for the $1024$-block identity channel. -/
lemma blockIdentity_stage3_upperBound_ge_one (b : Fin 1024) :
    1 ≤ bbrsUpperBound 1 ((10 : ℝ) + (b.val : ℝ)) 1024 := by
  have h := blockIdentity_stage3_upperBound_eq 10 b
  norm_num at h; rw [h]; exact one_le_pow₀ (by norm_num)

/-- Strict lower bound `1 < bbrsUpperBoundGamma 1 (10 + b.val)` for $1024$-block identity. -/
lemma blockIdentity_stage3_upperBoundGamma_gt_one (b : Fin 1024) :
    1 < bbrsUpperBoundGamma 1 ((10 : ℝ) + (b.val : ℝ)) := by
  rw [bbrsUpperBoundGamma_def]; exact Real.one_lt_rpow (by norm_num) (by positivity)

private lemma binaryLog_eleven_lt_four : binaryLog (10 + 1) < 4 :=
  (binaryLog_lt_binaryLog (by norm_num) (by norm_num : (10 + 1 : ℝ) < (2 : ℝ) ^ (4 : ℕ))).trans_eq
    (by rw [binaryLog_pow_two]; norm_num)

private lemma blockIdentity_map_fst_toReal (b : Fin 1024) :
    (((blockIdentityInputPMF 1024).map Sigma.fst) b).toReal = 1 / (1024 : ℝ) := by
  rw [blockIdentityInputPMF_map_fst 1024, PMF.uniformFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num

/-- **Case-2 Disproof of Theorem 1 on $1024$-Block Identity ($\Delta = 1$)**: with
$H_2(\Gamma) = 10$ and Stage-2 cost $0$, $R_K + R_N > I(X; Y) + \log_2(H_2(\Gamma) + 1) + 7$. -/
theorem thm_singular_bbrs_one_shot_rate_counterexample
    {Z KType : Type*} [Fintype Z] [Finite KType] (pZ : PMF Z)
    (K : Fin 1024 → Z → KType) (recover : Z → KType → Fin 1024)
    (hrec : ∀ b z, recover z (K b z) = b) (encK : KType → Z → List Bool)
    (hpf : ∀ z : Z, InformationTheory.IsPrefixFreeCode (fun m ↦ encK m z)) :
    let pX := blockIdentityInputPMF 1024; let pΓ := pX.map Sigma.fst
    let I := channelMutualInfoBits pX.toMeasure (blockIdentityKernel 1024)
    let R_K := ∑ z : Z, (pZ z).toReal *
      ∑ b : Fin 1024, (pΓ b).toReal * ((encK (K b z) z).length : ℝ)
    let R_N := ∑ b : Fin 1024, (1 / (1024 : ℝ)) *
      geomCrossEntropyBits (bbrsUpperBound 1 ((10 : ℝ) + (b.val : ℝ)) 1024)
        (bbrsUpperBoundGamma 1 ((10 : ℝ) + (b.val : ℝ)))
    IsSingularPMFChannel pX (blockIdentityChannelPMF 1024) ∧
      IsSingularChannel pX.toMeasure (blockIdentityKernel 1024) ∧
      InformationTheory.pmfEntropyBase 2 pΓ = 10 ∧
      (∀ (b : Fin 1024) (prop : ℕ → BlockIdentityAlphabet 1024) (n : ℕ),
        (prop n).1 = b → (∀ i ∈ Finset.Ico 1 n, (prop i).1 ≠ b) →
          bbrsDecodedBitCost (fun i ↦ grsAcceptProb pX.toMeasure
            (fiberDensityRatio (Sigma.fst ⁻¹' {b}) (1 / 1024)) (i - 1) (prop i)) n = 0) ∧
      I + binaryLog (InformationTheory.pmfEntropyBase 2 pΓ + 1) + 2 * 1 + 5 <
        R_K + R_N - 0 := by
  intro pX pΓ I R_K R_N
  obtain ⟨_, hsing_pmf, hsing_meas⟩ := isSingularPMFChannel_blockIdentity 1024
  have hent : InformationTheory.pmfEntropyBase 2 pΓ = 10 := by
    simpa [pΓ, pX] using pmfEntropyBase_blockIdentity_gamma 10
  have hRK : 10 ≤ R_K := hent ▸
    bbrs_stage2_encodeK_expectedLength_ge_entropy_gamma pΓ pZ K recover hrec encK hpf
  have hRN : I + 1 ≤ R_N := by
    have h := blockIdentity_stage3_geomCrossEntropy_ge 10; norm_num at h; exact h
  have := binaryLog_eleven_lt_four
  refine ⟨hsing_pmf, hsing_meas, hent, fun b prop n hn hi ↦ ?_, by rw [hent]; linarith⟩
  have hp_eq : (1 / 1024 : ℝ) = pX.toMeasure.real (Sigma.fst ⁻¹' {b}) := by
    rw [Measure.real, pmf_toMeasure_preimage_singleton, ← blockIdentity_map_fst_toReal b]
  exact (bbrs_stage2_singular_zero_decoded_bits pX.toMeasure (Set.toFinite _).measurableSet
    hp_eq (by norm_num) prop hn hi (pow_ne_zero _ (by norm_num))).2.2.2

/-- Explicit non-vacuity witness inhabiting every hypothesis of
`thm_singular_bbrs_one_shot_rate_counterexample` with `Z = Bool` and 10-bit fixed codes. -/
theorem thm_singular_bbrs_one_shot_rate_nonvacuity :
    ∃ (pZ : PMF Bool) (K : Fin 1024 → Bool → Fin 1024)
      (recover : Bool → Fin 1024 → Fin 1024) (encK : Fin 1024 → Bool → List Bool),
      (pZ true ≠ 0 ∧ pZ false ≠ 0) ∧ (∀ b z, recover z (K b z) = b) ∧
      (∀ z : Bool, InformationTheory.IsPrefixFreeCode (fun m ↦ encK m z)) ∧
      (∑ z : Bool, (pZ z).toReal *
        ∑ b : Fin 1024, (((blockIdentityInputPMF 1024).map Sigma.fst) b).toReal *
          ((encK (K b z) z).length : ℝ)) = 10 := by
  refine ⟨(ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF,
    fun b _ ↦ b, fun _ b ↦ b, fun b _ ↦ finToFixedBits 10 b,
    ⟨bernoulliHalf_toPMF_true ▸ ENNReal.coe_ne_zero.mpr (by norm_num),
      bernoulliHalf_toPMF_false ▸ ENNReal.coe_ne_zero.mpr (by norm_num)⟩,
    fun _ _ ↦ rfl, fun _ ↦ isPrefixFreeCode_finToFixedBits 10 (by norm_num), ?_⟩
  simp_rw [finToFixedBits_length, Nat.cast_ofNat, ← Finset.sum_mul,
    ((blockIdentityInputPMF 1024).map Sigma.fst).sum_toReal_eq_one, PMF.sum_toReal_eq_one, one_mul]

/-- **Algorithms 2–3 Case-2 Disproof of Theorem 1 on $1024$-Block Identity ($\Delta = 1$)**:
wires `bbrsEncode`/`bbrsDecode`, Stage-2 cost $0$, $10 \le R_K$, and $I + 1 \le R_N$. -/
theorem thm_singular_bbrs_one_shot_rate_bbrsEncode_counterexample
    {S ZType : Type*} [Nonempty S] [Fintype ZType] (pZ : PMF ZType)
    (prop : ZType → ℕ → BlockIdentityAlphabet 1024)
    (K : Fin 1024 → ZType → ℕ) (hK1 : ∀ b z, 1 ≤ K b z)
    (hK_hit : ∀ b z, (prop z (K b z)).1 = b)
    (hK_miss : ∀ b z, ∀ i ∈ Finset.Ico 1 (K b z), (prop z i).1 ≠ b)
    (C_bern : ℝ → InvertibleStreamCode S Bool) (C_geom : ℝ → StreamCode S ℕ)
    (C_bit : StreamCode S Bool) (encK : ℕ → ZType → List Bool)
    (hpf : ∀ z : ZType, InformationTheory.IsPrefixFreeCode (fun m ↦ encK m z)) :
    let pX := blockIdentityInputPMF 1024; let pΓ := pX.map Sigma.fst
    let g := blockIdentityWitness 1024
    let I := channelMutualInfoBits pX.toMeasure (blockIdentityKernel 1024)
    let C_zeta : ZType → StreamCode S ℕ := fun z ↦
      streamPrefixFreeCode C_bit (fun m ↦ encK m z) (hpf z)
    let E_γ : ℝ → Set (BlockIdentityAlphabet 1024) := fun γ ↦ {y | bbrsGammaFn 1 g y = γ}
    let A_grs : ZType → ℝ → ℕ → ℝ := fun z γ i ↦ grsAcceptProb pX.toMeasure
      (fun y ↦ ((pX.toMeasure[|E_γ γ]).rnDeriv pX.toMeasure y).toReal) (i - 1) (prop z i)
    let M₁ : Fin 1024 → ℝ := fun b ↦ bbrsUpperBound 1 ((10 : ℝ) + (b.val : ℝ)) 1024
    let M₂ : Fin 1024 → ℝ := fun b ↦ bbrsUpperBoundGamma 1 ((10 : ℝ) + (b.val : ℝ))
    let R_K := ∑ z : ZType, (pZ z).toReal *
      ∑ b : Fin 1024, (pΓ b).toReal * ((encK (K b z) z).length : ℝ)
    let R_N := ∑ b : Fin 1024, (pΓ b).toReal *
      ∫ n : ℕ, -Real.logb 2 ((1 - 1 / M₂ b) ^ n * (1 / M₂ b))
        ∂geometricMeasure (geomSuccessProb (M₁ b) (blockIdentity_stage3_upperBound_ge_one b))
    IsSingularPMFChannel pX (blockIdentityChannelPMF 1024) ∧
      IsSingularChannel pX.toMeasure (blockIdentityKernel 1024) ∧
      InformationTheory.pmfEntropyBase 2 pΓ = 10 ∧
      (∀ (b : Fin 1024) (z : ZType) (Υ : ℝ → ℕ → BlockIdentityAlphabet 1024) (N : ℕ) (s₀ : S),
        IsBBRSDecisionTrace C_bern (A_grs z ((10 : ℝ) + (b.val : ℝ))) (K b z) (K b z) s₀ →
          bbrsDecode C_bern C_geom (C_zeta z) (prop z) Υ g (A_grs z) 1
            (bbrsEncode C_bern C_geom (C_zeta z) (A_grs z) 1
              ((10 : ℝ) + (b.val : ℝ)) (K b z) N s₀) =
            (Υ ((10 : ℝ) + (b.val : ℝ)) N, s₀)) ∧
      (∀ (b : Fin 1024) (z : ZType),
        let A_b : ℕ → ℝ := fun i ↦ grsAcceptProb pX.toMeasure
          (fun y ↦ ((pX.toMeasure[|Sigma.fst ⁻¹' {b}]).rnDeriv pX.toMeasure y).toReal)
          (i - 1) (prop z i)
        A_grs z ((10 : ℝ) + (b.val : ℝ)) = A_b ∧
        A_b (K b z) = 1 ∧ (∀ i ∈ Finset.Ico 1 (K b z), A_b i = 0) ∧
        bbrsDecodedBitCost A_b (K b z) = 0) ∧
      10 ≤ R_K ∧
      R_N = ∑ b : Fin 1024, (pΓ b).toReal *
        (∑' n : ℕ, ((1 - 1 / M₁ b) ^ n * (1 / M₁ b)) *
          (-Real.logb 2 ((1 - 1 / M₂ b) ^ n * (1 / M₂ b)))) ∧
      I + 1 ≤ R_N ∧
      I + binaryLog (InformationTheory.pmfEntropyBase 2 pΓ + 1) + 2 * 1 + 5 <
        R_K + R_N - 0 := by
  intro pX pΓ g I C_zeta E_γ A_grs M₁ M₂ R_K R_N
  obtain ⟨_, hsing_pmf, hsing_meas⟩ := isSingularPMFChannel_blockIdentity 1024
  have hent : InformationTheory.pmfEntropyBase 2 pΓ = 10 := by
    simpa [pΓ, pX] using pmfEntropyBase_blockIdentity_gamma 10
  have hgamma_eq : ∀ y, bbrsGammaFn 1 g y = (10 : ℝ) + (y.1.val : ℝ) := fun y ↦ by
    simpa [g, Nat.cast_add, Nat.cast_ofNat] using bbrsGammaFn_blockIdentity 10 y
  have hE_eq : ∀ b : Fin 1024, E_γ ((10 : ℝ) + (b.val : ℝ)) = Sigma.fst ⁻¹' {b} := fun b ↦ by
    ext y; change bbrsGammaFn 1 g y = (10 : ℝ) + (b.val : ℝ) ↔ y.1 = b; rw [hgamma_eq y]
    exact ⟨fun h ↦ Fin.ext <| Nat.cast_inj.mp (by linarith : (y.1.val : ℝ) = b.val), (· ▸ rfl)⟩
  have hRK : 10 ≤ R_K := hent ▸ bbrs_stage2_encodeK_expectedLength_ge_entropy_gamma
    (KType := Set.range fun p : Fin 1024 × ZType ↦ K p.1 p.2) pΓ pZ
    (fun b z ↦ ⟨K b z, ⟨(b, z), rfl⟩⟩) (fun z m ↦ (prop z m.1).1) hK_hit (fun m z ↦ encK m.1 z)
    fun z ↦ InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun _ _ hm ↦ Subtype.ext
      (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp (hpf z) _ _ hm)
  have hRN_ge : I + 1 ≤ R_N := by
    have hcross : R_N = ∑ b : Fin 1024, (1 / (1024 : ℝ)) * geomCrossEntropyBits (M₁ b) (M₂ b) :=
      Finset.sum_congr rfl fun b _ ↦ by rw [blockIdentity_map_fst_toReal b,
        integral_geometricMeasure_neg_logb_eq_geomCrossEntropyBits
          (blockIdentity_stage3_upperBound_ge_one b)
          (blockIdentity_stage3_upperBoundGamma_gt_one b)]
    have h := blockIdentity_stage3_geomCrossEntropy_ge 10; norm_num at h; rwa [hcross]
  have := binaryLog_eleven_lt_four
  refine ⟨hsing_pmf, hsing_meas, hent, ?_, ?_, hRK, ?_, hRN_ge, by rw [hent]; linarith⟩
  · intro b z Υ N s₀ h_trace
    exact bbrsDecode_bbrsEncode C_bern C_geom (C_zeta z) (prop z) Υ g (A_grs z) 1
      ((10 : ℝ) + (b.val : ℝ)) (K b z) N s₀
      (by change bbrsGammaFn 1 g (prop z (K b z)) = _; rw [hgamma_eq, hK_hit b z]) h_trace
  · intro b z A_b
    obtain ⟨h1, h0, _, hcost⟩ := bbrs_stage2_singular_zero_decoded_bits_rnDeriv_pmf pX
      (Set.toFinite (Sigma.fst ⁻¹' {b})).measurableSet (prop z) (hK1 b z) (hK_hit b z)
      (hK_miss b z) (fun i _ ↦ by
        dsimp only [pX]; rw [blockIdentityInputPMF_apply]; exact ENNReal.inv_ne_zero.mpr
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)))
    exact ⟨funext fun i ↦ by dsimp only [A_grs, A_b]; rw [hE_eq b], h1, h0, hcost⟩
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_geometricMeasure_neg_logb_eq_geomCrossEntropyBits
        (blockIdentity_stage3_upperBound_ge_one b) (blockIdentity_stage3_upperBoundGamma_gt_one b),
      tsum_geom_mul_neg_logb_eq_geomCrossEntropyBits
        (blockIdentity_stage3_upperBound_ge_one b) (blockIdentity_stage3_upperBoundGamma_gt_one b)]

/-- Non-vacuity witness for `thm_singular_bbrs_one_shot_rate_bbrsEncode_counterexample` with
`S = ℕ → Bool`, `ZType = Bool`, `dyadicGolombCode 0`, and `ansReencodeDecisions`. -/
theorem thm_singular_bbrs_one_shot_rate_bbrsEncode_nonvacuity :
    ∃ (pZ : PMF Bool) (prop : Bool → ℕ → BlockIdentityAlphabet 1024)
      (K : Fin 1024 → Bool → ℕ)
      (C_bern : ℝ → InvertibleStreamCode (ℕ → Bool) Bool)
      (C_geom : ℝ → StreamCode (ℕ → Bool) ℕ)
      (C_bit : StreamCode (ℕ → Bool) Bool) (encK : ℕ → Bool → List Bool),
      (pZ true ≠ 0 ∧ pZ false ≠ 0) ∧ (∀ b z, 1 ≤ K b z) ∧
      (∀ b z, (prop z (K b z)).1 = b) ∧
      (∀ b z, ∀ i ∈ Finset.Ico 1 (K b z), (prop z i).1 ≠ b) ∧
      (∀ z : Bool, InformationTheory.IsPrefixFreeCode (fun m ↦ encK m z)) ∧
      (∀ (r : ℝ) (s : ℕ → Bool) (n : ℕ), (C_geom r).decode ((C_geom r).encode s n) = (s, n)) ∧
      (∀ (s : ℕ → Bool) (x : Bool), C_bit.decode (C_bit.encode s x) = (s, x)) ∧
      ∀ (b : Fin 1024) (z : Bool) (A : ℕ → ℝ) (s_base : ℕ → Bool),
        IsBBRSDecisionTrace C_bern A (K b z) (K b z)
          (ansReencodeDecisions C_bern A (K b z) (K b z) s_base) := by
  let prop : Bool → ℕ → BlockIdentityAlphabet 1024 :=
    fun _ i ↦ ⟨⟨i % 1024, Nat.mod_lt i (by norm_num)⟩, ⟨0, by positivity⟩⟩
  let K : Fin 1024 → Bool → ℕ := fun b _ ↦ if b.val = 0 then 1024 else b.val
  let C_bit := InvertibleStreamCode.infiniteBitStreamCode.toStreamCode
  refine ⟨(ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF,
    prop, K, fun _ ↦ InvertibleStreamCode.infiniteBitStreamCode,
    fun _ ↦ streamPrefixFreeCode C_bit (dyadicGolombCode 0) (isPrefixFreeCode_dyadicGolombCode 0),
    C_bit, fun m _ ↦ dyadicGolombCode 0 m,
    ⟨bernoulliHalf_toPMF_true ▸ ENNReal.coe_ne_zero.mpr (by norm_num),
      bernoulliHalf_toPMF_false ▸ ENNReal.coe_ne_zero.mpr (by norm_num)⟩,
    fun b _ ↦ by dsimp only [K]; split_ifs <;> omega,
    fun b _ ↦ by dsimp [prop, K]; ext; split_ifs with h <;> simp [h, Nat.mod_eq_of_lt b.isLt],
    fun b _ i hi h ↦ by
      rw [Finset.mem_Ico] at hi; have hv := congrArg Fin.val h; dsimp only [prop, K] at hi hv
      have hi_lt : i < 1024 := by have := b.isLt; split_ifs at hi <;> omega
      rw [Nat.mod_eq_of_lt hi_lt] at hv; split_ifs at hi hv <;> omega,
    fun _ ↦ isPrefixFreeCode_dyadicGolombCode 0, fun _ s n ↦ (streamPrefixFreeCode C_bit
      (dyadicGolombCode 0) (isPrefixFreeCode_dyadicGolombCode 0)).decode_encode s n,
    C_bit.decode_encode, fun b _ A s_base ↦
      isBBRSDecisionTrace_ansReencodeDecisions _ A (K b true) (K b true) s_base⟩

end Papers.arxiv_2604_06055
