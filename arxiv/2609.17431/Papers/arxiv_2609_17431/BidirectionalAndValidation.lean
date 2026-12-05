module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Ziheng Wang, Stijn Mast,
   Harald Haas, Iman Tavakkolnia, "Analytical Channel Modeling and Stability Aware Optimization
   of Optical Inter Satellite Links", arXiv:2609.17431 (v1), https://arxiv.org/abs/2609.17431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2609_17431.ChannelModel
public import Papers.arxiv_2609_17431.ErgodicCapacity
public import Papers.arxiv_2609_17431.GainDistribution
public import Papers.arxiv_2609_17431.LossDistributions
public import Papers.arxiv_2609_17431.OutageAndAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-!
# Bi-Directional Outage Bounds, Stability Balancing, and Operational Validation

Formalizes Sections V-D, V-E, V-F, and VI-B.1 (with Table I validation) of Safi, Wang, Mast,
Haas, and Tavakkolnia (`arXiv:2609.17431v1`) under standard Lean axioms, covering the
Fréchet--Hoeffding bi-directional outage envelope and its exact sharpness under nonnegative
outage correlation, ratio and margin-penalty bounds, invariance of the global weakest-link decay
exponent, high-SNR symmetric data rate and asymmetric stability-balancing/power-scaling rules,
operational validity exceedance thresholds, Table I reference bounds, and an end-to-end joint
non-vacuity realization on `(ℝ × ℝ, rayleighMeasure σ_tx × rayleighMeasure σ_rx)`.

## Main declarations

- `bidirOutageProb`, `bidirIndepOutage`, `bidirWeakestStability`, `fhMarginPenalty`:
  bi-directional outage probability, strict-independence upper bound, global weakest-link
  stability parameter, and worst-case Fréchet--Hoeffding link-margin penalty.
- `bidirOutageProb_eq_incl_excl`, `frechet_hoeffding_full`, `frechet_hoeffding_nonneg_corr`,
  `frechet_hoeffding_nonneg_corr_sharp`:
  inclusion-exclusion, full and nonnegatively-correlated Fréchet--Hoeffding envelopes, and
  sharpness across the entire admissible interval via an explicit 4-atom law on `Fin 4`.
- `bidirIndepOutage_div_self`, `tendsto_bidirIndepOutage_div_self`,
  `bidirIndepOutage_div_max_le_two`, `fhMarginPenalty_char`, `tendsto_bidirOutage_decayExponent`:
  factor-of-two envelope ratio bounds, dB margin penalty characterization, and invariance of the
  asymptotic decay exponent across the Fréchet--Hoeffding envelope and union approximation.
- `effHighSnr`, `symmetricDataRate`, `logb_effHighSnr_eq`, `balanced_tx_stability_iff`,
  `balanced_rx_stability_iff`, `aligned_power_scaling_rule`:
  high-SNR equivalent SNR, symmetric data rate, and asymmetric terminal stability-balancing and
  transmit-power scaling rules.
- `validityStabilityBound`, `validityExceedanceProb_le_iff`, `table1_reference_validity`,
  `exists_endToEnd_OISL_realization`:
  Rayleigh validity exceedance threshold equivalence, Table I high-stability verification, and
  joint end-to-end probability-space realization.

## Source correspondence

Corresponds to Section V-D (`subsec:bidirectional_outage`, Eqs. (36)--(44), `eq:frechet_full`,
`eq:frechet_hoeffding`, `eq:fh_ratio`, `eq:fh_margin_penalty`), Section V-E (Eqs. (45)--(46),
`eq:gamma_eff`), Section V-F (Eqs. (47)--(48), `eq:theta_ratio`, `eq:Ptx_ratio`), and Section VI
(`tab:linkbudget`, `subsubsec:approx_accuracy`, Eq. (49)) of `OISL_Model_revised.tex`.
-/

namespace Papers.arxiv_2609_17431

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

public section

noncomputable section

/-! ### Bi-Directional Outage and Fréchet--Hoeffding Envelope (Section V-D) -/

/-- Bi-directional outage probability `P_out,bi = P(F ∪ R)` for forward link outage event `F`
and return link outage event `R`. -/
def bidirOutageProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F R : Set Ω) : ℝ :=
  P.real (F ∪ R)

theorem bidirOutageProb_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (F R : Set Ω) : bidirOutageProb P F R = P.real (F ∪ R) := by rfl

theorem bidirOutageProb_comm {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (F R : Set Ω) : bidirOutageProb P R F = bidirOutageProb P F R := by
  rw [bidirOutageProb_def, bidirOutageProb_def, union_comm]

/-- Independent-link bi-directional outage formula `1 - (1 - P_F) * (1 - P_R)` (Eq. (42)). -/
def bidirIndepOutage (P_F P_R : ℝ) : ℝ :=
  1 - (1 - P_F) * (1 - P_R)

theorem bidirIndepOutage_def (P_F P_R : ℝ) :
    bidirIndepOutage P_F P_R = 1 - (1 - P_F) * (1 - P_R) := by rfl

theorem bidirIndepOutage_eq_add_sub_mul (P_F P_R : ℝ) :
    bidirIndepOutage P_F P_R = P_F + P_R - P_F * P_R := by
  rw [bidirIndepOutage_def]
  ring

theorem bidirIndepOutage_comm (P_F P_R : ℝ) :
    bidirIndepOutage P_R P_F = bidirIndepOutage P_F P_R := by
  rw [bidirIndepOutage_def, bidirIndepOutage_def, mul_comm (1 - P_R)]

theorem bidirIndepOutage_le_add {P_F P_R : ℝ} (hF : 0 ≤ P_F) (hR : 0 ≤ P_R) :
    bidirIndepOutage P_F P_R ≤ P_F + P_R := by
  rw [bidirIndepOutage_eq_add_sub_mul]
  linarith [mul_nonneg hF hR]

/-- Global bi-directional weakest-link stability parameter
`φ_min,bi = min(φ_txA, φ_rxB, φ_txB, φ_rxA)` (Eq. (41)/(44)). -/
def bidirWeakestStability (φ_txA φ_rxB φ_txB φ_rxA : ℝ) : ℝ :=
  min (min φ_txA φ_rxB) (min φ_txB φ_rxA)

theorem bidirWeakestStability_def (φ_txA φ_rxB φ_txB φ_rxA : ℝ) :
    bidirWeakestStability φ_txA φ_rxB φ_txB φ_rxA =
      min (min φ_txA φ_rxB) (min φ_txB φ_rxA) := by rfl

/-- Worst-case Fréchet--Hoeffding link-margin penalty `ΔM_worst = 10 * log₁₀ 2 / φ_min` [dB]
(Eq. (41) `eq:fh_margin_penalty`). -/
def fhMarginPenalty (φ_min : ℝ) : ℝ :=
  10 * Real.logb 10 2 / φ_min

theorem fhMarginPenalty_def (φ_min : ℝ) :
    fhMarginPenalty φ_min = 10 * Real.logb 10 2 / φ_min := by rfl

/-- Inclusion-exclusion identity `P(F ∪ R) = P(F) + P(R) - P(F ∩ R)` for measurable outage
events `F` and `R` under a finite measure (Eq. (36)). -/
theorem bidirOutageProb_eq_incl_excl {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] {F R : Set Ω} (hR : MeasurableSet R) :
    bidirOutageProb P F R = P.real F + P.real R - P.real (F ∩ R) := by
  rw [bidirOutageProb_def, ← measureReal_union_add_inter hR]
  ring

/-- Exact equality `P(F ∪ R) = 1 - (1 - P(F))(1 - P(R))` when `P(F ∩ R) = P(F) * P(R)`
(independent forward and return outages, Eq. (42)). -/
theorem bidirOutageProb_eq_bidirIndepOutage_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] {F R : Set Ω}
    (hR : MeasurableSet R) (hind : P.real (F ∩ R) = P.real F * P.real R) :
    bidirOutageProb P F R = bidirIndepOutage (P.real F) (P.real R) := by
  rw [bidirOutageProb_eq_incl_excl P hR, hind, bidirIndepOutage_eq_add_sub_mul]

/-- Unconditional Fréchet--Hoeffding bounds for arbitrary events `F` and `R` in a probability
space: `max(P_F, P_R) ≤ P(F ∪ R) ≤ min(1, P_F + P_R)` (Eq. (37) `eq:frechet_full`). -/
theorem frechet_hoeffding_full {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (F R : Set Ω) :
    max (P.real F) (P.real R) ≤ bidirOutageProb P F R ∧
      bidirOutageProb P F R ≤ min 1 (P.real F + P.real R) := by
  rw [bidirOutageProb_def]
  exact ⟨max_le measureReal_le_measureReal_union_left measureReal_le_measureReal_union_right,
    le_min measureReal_le_one (measureReal_union_le F R)⟩

/-- Physically admissible Fréchet--Hoeffding envelope under nonnegative outage correlation
`P(F ∩ R) ≥ P(F) * P(R)` (Eqs. (38)--(39) `eq:frechet_hoeffding`):
`max(P_F, P_R) ≤ P(F ∪ R) ≤ 1 - (1 - P_F)(1 - P_R)`. -/
theorem frechet_hoeffding_nonneg_corr {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {F R : Set Ω} (hR : MeasurableSet R)
    (hcorr : P.real F * P.real R ≤ P.real (F ∩ R)) :
    max (P.real F) (P.real R) ≤ bidirOutageProb P F R ∧
      bidirOutageProb P F R ≤ bidirIndepOutage (P.real F) (P.real R) := by
  refine ⟨(frechet_hoeffding_full P F R).1, ?_⟩
  rw [bidirOutageProb_eq_incl_excl P hR, bidirIndepOutage_eq_add_sub_mul]
  linarith

/-- Sharpness of the nonnegatively correlated Fréchet--Hoeffding envelope: for any marginal
probabilities `p_F, p_R ∈ [0, 1]` and any target `t ∈ [max p_F p_R, bidirIndepOutage p_F p_R]`,
there exists a probability measure on `Fin 4` and measurable events `F, R` attaining marginals
`p_F, p_R`, nonnegative correlation `p_F * p_R ≤ P(F ∩ R)`, and `P(F ∪ R) = t`. -/
theorem frechet_hoeffding_nonneg_corr_sharp {p_F p_R t : ℝ} (hpF : p_F ∈ Icc 0 1)
    (hpR : p_R ∈ Icc 0 1) (ht : t ∈ Icc (max p_F p_R) (bidirIndepOutage p_F p_R)) :
    ∃ (P : Measure (Fin 4)) (F R : Set (Fin 4)),
      IsProbabilityMeasure P ∧ MeasurableSet F ∧ MeasurableSet R ∧
      P.real F = p_F ∧ P.real R = p_R ∧ p_F * p_R ≤ P.real (F ∩ R) ∧
      bidirOutageProb P F R = t := by
  classical
  have hpF_le_t : p_F ≤ t := (le_max_left p_F p_R).trans ht.1
  have hpR_le_t : p_R ≤ t := (le_max_right p_F p_R).trans ht.1
  have ht_le_ind : t ≤ p_F + p_R - p_F * p_R := by
    simpa [bidirIndepOutage_eq_add_sub_mul] using ht.2
  have ht_le_one : t ≤ 1 := by
    have hnn : 0 ≤ (1 - p_F) * (1 - p_R) :=
      mul_nonneg (sub_nonneg.mpr hpF.2) (sub_nonneg.mpr hpR.2)
    exact ht.2.trans (by rw [bidirIndepOutage_def]; linarith)
  let c : ℝ := p_F + p_R - t
  let w : Fin 4 → ℝ := ![c, p_F - c, p_R - c, 1 - t]
  have hw_nn : ∀ i : Fin 4, 0 ≤ w i := fun i ↦ by
    fin_cases i
    · exact (mul_nonneg hpF.1 hpR.1).trans (by dsimp [w, c]; linarith)
    · dsimp [w, c]; linarith
    · dsimp [w, c]; linarith
    · dsimp [w]; linarith
  let P : Measure (Fin 4) :=
    Measure.sum (fun i : Fin 4 ↦ ENNReal.ofReal (w i) • Measure.dirac i)
  have hP_eval : ∀ s : Set (Fin 4), P.real s = ∑ i : Fin 4, if i ∈ s then w i else 0 := by
    intro s
    have hs : MeasurableSet s := MeasurableSet.of_discrete
    have hsum : P s = ∑ i : Fin 4, if i ∈ s then ENNReal.ofReal (w i) else 0 := by
      dsimp [P]; rw [Measure.sum_apply _ hs, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' i hs, Set.indicator_apply]
      split_ifs <;> simp
    rw [measureReal_def, hsum, ENNReal.toReal_sum (fun i _ ↦ by split_ifs <;> simp)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_ofReal (hw_nn i); rfl]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hsum : P univ = ∑ i : Fin 4, ENNReal.ofReal (w i) := by
      dsimp [P]; rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Measure.dirac_apply' i MeasurableSet.univ]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i)]
    rw [show (∑ i : Fin 4, w i) = 1 by rw [Fin.sum_univ_four]; dsimp [w, c]; ring,
      ENNReal.ofReal_one]
  let F : Set (Fin 4) := {0, 1}
  let R : Set (Fin 4) := {0, 2}
  refine ⟨P, F, R, hP_prob, MeasurableSet.of_discrete, MeasurableSet.of_discrete, ?_, ?_, ?_, ?_⟩
  · rw [hP_eval, Fin.sum_univ_four]; simp [F, w, c]
  · rw [hP_eval, Fin.sum_univ_four]; simp [R, w, c]
  · rw [hP_eval, Fin.sum_univ_four]
    have hmem : ∀ i : Fin 4, i ∈ F ∩ R ↔ i = 0 := fun i ↦ by fin_cases i <;> simp [F, R]
    simp [hmem, w, c]; linarith
  · rw [bidirOutageProb_def, hP_eval, Fin.sum_univ_four]
    have hmem : ∀ i : Fin 4, i ∈ F ∪ R ↔ i ≠ 3 := fun i ↦ by fin_cases i <;> simp [F, R]
    simp [hmem, w, c]; ring

/-! ### Ratio Bounds and Margin Penalty (Eq. (40) & Eq. (41)) -/

/-- Symmetric Fréchet--Hoeffding envelope ratio `bidirIndepOutage p p / p = 2 - p` for `0 < p`
(Eq. (40) `eq:fh_ratio`). -/
theorem bidirIndepOutage_div_self {p : ℝ} (hp : 0 < p) :
    bidirIndepOutage p p / p = 2 - p := by
  rw [bidirIndepOutage_eq_add_sub_mul]; field_simp [hp.ne']; ring

/-- Small-outage limit of the symmetric Fréchet--Hoeffding ratio: `bidirIndepOutage p p / p → 2`
as `p → 0⁺` (Eq. (40)). -/
theorem tendsto_bidirIndepOutage_div_self :
    Tendsto (fun p : ℝ ↦ bidirIndepOutage p p / p) (𝓝[>] 0) (𝓝 2) := by
  have hlim : Tendsto (fun p : ℝ ↦ 2 - p) (𝓝[>] 0) (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [sub_zero] at hlim
  exact hlim.congr'
    (eventually_nhdsWithin_of_forall fun _ hp ↦ (bidirIndepOutage_div_self hp).symm)

/-- Asymmetric Fréchet--Hoeffding envelope ratio identity:
`bidirIndepOutage p_F p_R / p_F = 1 + (p_R / p_F) * (1 - p_F)` for `p_F ≠ 0`. -/
theorem bidirIndepOutage_div_eq {p_F p_R : ℝ} (hpF : p_F ≠ 0) :
    bidirIndepOutage p_F p_R / p_F = 1 + (p_R / p_F) * (1 - p_F) := by
  rw [bidirIndepOutage_eq_add_sub_mul]; field_simp [hpF]; ring

/-- Factor-of-two bounds on the asymmetric Fréchet--Hoeffding envelope ratio whenever
`0 < p_F ≤ 1` and `0 ≤ p_R ≤ p_F`: the ratio equals `1 + (p_R / p_F) * (1 - p_F)` and lies
in `[1, 2]`. -/
theorem bidirIndepOutage_div_max_le_two {p_F p_R : ℝ} (hpF0 : 0 < p_F) (hpF1 : p_F ≤ 1)
    (hpR0 : 0 ≤ p_R) (hpR_le : p_R ≤ p_F) :
    bidirIndepOutage p_F p_R / p_F = 1 + (p_R / p_F) * (1 - p_F) ∧
      1 ≤ bidirIndepOutage p_F p_R / p_F ∧ bidirIndepOutage p_F p_R / p_F ≤ 2 := by
  have heq := bidirIndepOutage_div_eq hpF0.ne' (p_R := p_R)
  have hratio_le : p_R / p_F ≤ 1 := (div_le_one hpF0).mpr hpR_le
  have hratio_nn : 0 ≤ p_R / p_F := div_nonneg hpR0 hpF0.le
  have h1m_nn : 0 ≤ 1 - p_F := sub_nonneg.mpr hpF1
  have h1m_le : 1 - p_F ≤ 1 := by linarith
  have hprod_nn : 0 ≤ (p_R / p_F) * (1 - p_F) := mul_nonneg hratio_nn h1m_nn
  have hprod_le : (p_R / p_F) * (1 - p_F) ≤ 1 := by nlinarith
  exact ⟨heq, by linarith, by linarith⟩

/-- Small-outage limit of the asymmetric ratio along any filter where `p_F → 0` and
`p_R / p_F → r`. -/
theorem tendsto_bidirIndepOutage_div_of_tendsto_ratio {ι : Type*} {l : Filter ι}
    {p_F p_R : ι → ℝ} {r : ℝ} (hpF_pos : ∀ᶠ i in l, 0 < p_F i)
    (hpF_zero : Tendsto p_F l (𝓝 0)) (hratio : Tendsto (fun i ↦ p_R i / p_F i) l (𝓝 r)) :
    Tendsto (fun i ↦ bidirIndepOutage (p_F i) (p_R i) / p_F i) l (𝓝 (1 + r)) := by
  have h1m : Tendsto (fun i ↦ 1 - p_F i) l (𝓝 (1 - 0)) := tendsto_const_nhds.sub hpF_zero
  rw [sub_zero] at h1m
  have hlim : Tendsto (fun i ↦ 1 + (p_R i / p_F i) * (1 - p_F i)) l (𝓝 (1 + r * 1)) :=
    tendsto_const_nhds.add (hratio.mul h1m)
  rw [mul_one] at hlim
  exact hlim.congr' (hpF_pos.mono fun _ hi ↦ (bidirIndepOutage_div_eq hi.ne').symm)

/-- Small-outage limit of the asymmetric ratio at fixed asymmetry ratio `r = p_R / p_F`:
`bidirIndepOutage p_F (r * p_F) / p_F → 1 + r` as `p_F → 0⁺`. -/
theorem tendsto_bidirIndepOutage_div_const_ratio (r : ℝ) :
    Tendsto (fun p_F : ℝ ↦ bidirIndepOutage p_F (r * p_F) / p_F) (𝓝[>] 0) (𝓝 (1 + r)) := by
  refine tendsto_bidirIndepOutage_div_of_tendsto_ratio self_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
  exact tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun p hp ↦ (mul_div_cancel_right₀ r hp.ne').symm)

/-- Asymptotic margin-penalty characterization of `fhMarginPenalty φ_min` (Eq. (41)):
a factor-of-`2` outage multiplier corresponds to a multiplicative link-margin shift of
`2 ^ (1 / φ_min)`, which in decibels equals `fhMarginPenalty φ_min`. -/
theorem fhMarginPenalty_char {φ_min M : ℝ} (hφ : 0 < φ_min) (hM : 0 < M) :
    2 * ((2 : ℝ) ^ (1 / φ_min) * M) ^ (-φ_min) = M ^ (-φ_min) ∧
      10 * Real.logb 10 ((2 : ℝ) ^ (1 / φ_min)) = fhMarginPenalty φ_min := by
  constructor
  · rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hM.le, ← Real.rpow_mul zero_le_two,
      show (1 / φ_min) * (-φ_min) = -1 by field_simp [hφ.ne'], Real.rpow_neg_one]
    ring
  · rw [Real.logb_rpow_eq_mul_logb_of_pos zero_lt_two, fhMarginPenalty_def]; ring

private lemma logb_ten_two_bounds :
    (3 / 10 : ℝ) < Real.logb 10 2 ∧ Real.logb 10 2 < 16 / 53 := by
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h1 : 3 * Real.log 10 < 10 * Real.log 2 := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by norm_num) (by norm_num : ((10 : ℝ) ^ 3) < 2 ^ 10)
  have h2 : 53 * Real.log 2 < 16 * Real.log 10 := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 53 < 10 ^ 16)
  rw [Real.logb]
  exact ⟨(lt_div_iff₀ hlog10_pos).mpr (by linarith), (div_lt_iff₀ hlog10_pos).mpr (by linarith)⟩

/-- Numerical bounds at the marginal-stability boundary `φ_min = 1`:
`3 < fhMarginPenalty 1 ≤ 3.02` dB (approx. `3.01` dB). -/
theorem fhMarginPenalty_le_at_margin_one :
    3 < fhMarginPenalty 1 ∧ fhMarginPenalty 1 ≤ 3.02 := by
  have hb := logb_ten_two_bounds
  rw [fhMarginPenalty_def, div_one]
  exact ⟨by linarith, by linarith⟩

/-- At `φ_min = 3`, `fhMarginPenalty 3 = 10 * log₁₀ 2 / 3 > 1` (since `2 ^ 10 = 1024 > 10 ^ 3`),
whereas `< 1` dB holds for `φ_min = 4` (and `φ_min = 13.3` gives `< 0.3` dB). -/
theorem fhMarginPenalty_three_gt_one : 1 < fhMarginPenalty 3 := by
  have hb := fhMarginPenalty_le_at_margin_one.1
  rw [fhMarginPenalty_def, div_one] at hb
  rw [fhMarginPenalty_def]; linarith

theorem fhMarginPenalty_four_lt_one : fhMarginPenalty 4 < 1 := by
  have hb := fhMarginPenalty_le_at_margin_one.2
  rw [fhMarginPenalty_def, div_one] at hb
  rw [fhMarginPenalty_def]; linarith

theorem fhMarginPenalty_ref_lt : fhMarginPenalty 13.3 < 0.3 := by
  have hb := fhMarginPenalty_le_at_margin_one.2
  rw [fhMarginPenalty_def, div_one] at hb
  rw [fhMarginPenalty_def, div_lt_iff₀ (by norm_num)]; linarith

/-- Invariance of the weakest-link decay exponent across any bi-directional outage family
bounded between `max(P_F, P_R)` and the union sum `P_F + P_R` (covering Eqs. (41), (43),
and (44)). -/
theorem tendsto_bidirOutage_decayExponent_of_le_add {φ_txA φ_rxB φ_txB φ_rxA : ℝ}
    (htxA : 0 < φ_txA) (hrxB : 0 < φ_rxB) (htxB : 0 < φ_txB) (hrxA : 0 < φ_rxA)
    {P_bi : ℝ → ℝ}
    (h_env : ∀ᶠ M in atTop,
      max (outageMarginProb M φ_txA φ_rxB) (outageMarginProb M φ_txB φ_rxA) ≤ P_bi M ∧
      P_bi M ≤ outageMarginProb M φ_txA φ_rxB + outageMarginProb M φ_txB φ_rxA) :
    Tendsto (fun M : ℝ ↦ -(Real.log (P_bi M) / Real.log M))
      atTop (𝓝 (bidirWeakestStability φ_txA φ_rxB φ_txB φ_rxA)) := by
  let P_F : ℝ → ℝ := fun M ↦ outageMarginProb M φ_txA φ_rxB
  let P_R : ℝ → ℝ := fun M ↦ outageMarginProb M φ_txB φ_rxA
  have hmax_tend : Tendsto
      (fun M : ℝ ↦ -(Real.log (max (P_F M) (P_R M)) / Real.log M))
      atTop (𝓝 (bidirWeakestStability φ_txA φ_rxB φ_txB φ_rxA)) := by
    rw [bidirWeakestStability_def]
    refine ((tendsto_outageDecayExponent htxA hrxB).min
      (tendsto_outageDecayExponent htxB hrxA)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
    have hlogM : 0 < Real.log M := Real.log_pos hM
    have hF_pos := outageMarginProb_pos_of_one_le hM.le htxA hrxB
    have hR_pos := outageMarginProb_pos_of_one_le hM.le htxB hrxA
    rcases le_total (P_F M) (P_R M) with hle | hle
    · rw [min_eq_right (neg_le_neg (div_le_div_of_nonneg_right
        (Real.log_le_log hF_pos hle) hlogM.le)), max_eq_right hle]
    · rw [min_eq_left (neg_le_neg (div_le_div_of_nonneg_right
        (Real.log_le_log hR_pos hle) hlogM.le)), max_eq_left hle]
  have hlow_tend : Tendsto
      (fun M : ℝ ↦ -(Real.log (max (P_F M) (P_R M)) / Real.log M) -
        Real.log 2 / Real.log M)
      atTop (𝓝 (bidirWeakestStability φ_txA φ_rxB φ_txB φ_rxA)) := by
    simpa using hmax_tend.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hmax_tend ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ), h_env] with M hM hM_env
    have hlogM : 0 < Real.log M := Real.log_pos hM
    have hmax_pos : 0 < max (P_F M) (P_R M) :=
      lt_max_of_lt_left (outageMarginProb_pos_of_one_le hM.le htxA hrxB)
    have hPbi_le : P_bi M ≤ 2 * max (P_F M) (P_R M) :=
      hM_env.2.trans (by linarith [le_max_left (P_F M) (P_R M), le_max_right (P_F M) (P_R M)])
    have hlog_le : Real.log (P_bi M) ≤ Real.log 2 + Real.log (max (P_F M) (P_R M)) := by
      rw [← Real.log_mul two_ne_zero hmax_pos.ne']
      exact Real.log_le_log (lt_of_lt_of_le hmax_pos hM_env.1) hPbi_le
    have hdiv_le := div_le_div_of_nonneg_right hlog_le hlogM.le
    rw [add_div] at hdiv_le; linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ), h_env] with M hM hM_env
    have hmax_pos : 0 < max (P_F M) (P_R M) :=
      lt_max_of_lt_left (outageMarginProb_pos_of_one_le hM.le htxA hrxB)
    exact neg_le_neg (div_le_div_of_nonneg_right (Real.log_le_log hmax_pos hM_env.1)
      (Real.log_pos hM).le)

/-- Weakest-link decay-exponent invariance across the entire nonnegatively correlated
Fréchet--Hoeffding envelope `[max(P_F, P_R), bidirIndepOutage P_F P_R]` (Eqs. (41), (44)). -/
theorem tendsto_bidirOutage_decayExponent {φ_txA φ_rxB φ_txB φ_rxA : ℝ}
    (htxA : 0 < φ_txA) (hrxB : 0 < φ_rxB) (htxB : 0 < φ_txB) (hrxA : 0 < φ_rxA)
    {P_bi : ℝ → ℝ}
    (h_env : ∀ᶠ M in atTop,
      max (outageMarginProb M φ_txA φ_rxB) (outageMarginProb M φ_txB φ_rxA) ≤ P_bi M ∧
      P_bi M ≤ bidirIndepOutage (outageMarginProb M φ_txA φ_rxB)
        (outageMarginProb M φ_txB φ_rxA)) :
    Tendsto (fun M : ℝ ↦ -(Real.log (P_bi M) / Real.log M))
      atTop (𝓝 (bidirWeakestStability φ_txA φ_rxB φ_txB φ_rxA)) := by
  refine tendsto_bidirOutage_decayExponent_of_le_add htxA hrxB htxB hrxA ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), h_env] with M hM hM_env
  exact ⟨hM_env.1, hM_env.2.trans (bidirIndepOutage_le_add
    (outageMarginProb_pos_of_one_le hM htxA hrxB).le
    (outageMarginProb_pos_of_one_le hM htxB hrxA).le)⟩

/-- Decay exponent of the strict-independence upper bound `bidirIndepOutage (P_F M) (P_R M)`. -/
theorem tendsto_bidirIndepOutage_decayExponent {φ_txA φ_rxB φ_txB φ_rxA : ℝ}
    (htxA : 0 < φ_txA) (hrxB : 0 < φ_rxB) (htxB : 0 < φ_txB) (hrxA : 0 < φ_rxA) :
    Tendsto (fun M : ℝ ↦ -(Real.log (bidirIndepOutage (outageMarginProb M φ_txA φ_rxB)
      (outageMarginProb M φ_txB φ_rxA)) / Real.log M))
      atTop (𝓝 (bidirWeakestStability φ_txA φ_rxB φ_txB φ_rxA)) := by
  refine tendsto_bidirOutage_decayExponent htxA hrxB htxB hrxA ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
  have hF_nn := (outageMarginProb_pos_of_one_le hM.le htxA hrxB).le
  have hR_nn := (outageMarginProb_pos_of_one_le hM.le htxB hrxA).le
  have hF_le := (outageMarginProb_lt_one_of_one_lt hM htxA hrxB).le
  have hR_le := (outageMarginProb_lt_one_of_one_lt hM htxB hrxA).le
  rw [bidirIndepOutage_eq_add_sub_mul]
  exact ⟨max_le (by nlinarith) (by nlinarith), le_rfl⟩

/-- Decay exponent of the fully correlated lower bound `max (P_F M) (P_R M)` and the high-margin
union sum `P_F(M) + P_R(M)` (Eqs. (41), (43)). -/
theorem tendsto_bidirMaxOutage_decayExponent {φ_txA φ_rxB φ_txB φ_rxA : ℝ}
    (htxA : 0 < φ_txA) (hrxB : 0 < φ_rxB) (htxB : 0 < φ_txB) (hrxA : 0 < φ_rxA) :
    Tendsto (fun M : ℝ ↦ -(Real.log (max (outageMarginProb M φ_txA φ_rxB)
      (outageMarginProb M φ_txB φ_rxA)) / Real.log M))
      atTop (𝓝 (bidirWeakestStability φ_txA φ_rxB φ_txB φ_rxA)) := by
  refine tendsto_bidirOutage_decayExponent_of_le_add htxA hrxB htxB hrxA ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
  have hF_nn := (outageMarginProb_pos_of_one_le hM htxA hrxB).le
  have hR_nn := (outageMarginProb_pos_of_one_le hM htxB hrxA).le
  exact ⟨le_rfl, max_le (le_add_of_nonneg_right hR_nn) (le_add_of_nonneg_left hF_nn)⟩

theorem tendsto_bidirAddOutage_decayExponent {φ_txA φ_rxB φ_txB φ_rxA : ℝ}
    (htxA : 0 < φ_txA) (hrxB : 0 < φ_rxB) (htxB : 0 < φ_txB) (hrxA : 0 < φ_rxA) :
    Tendsto (fun M : ℝ ↦ -(Real.log (outageMarginProb M φ_txA φ_rxB +
      outageMarginProb M φ_txB φ_rxA) / Real.log M))
      atTop (𝓝 (bidirWeakestStability φ_txA φ_rxB φ_txB φ_rxA)) := by
  refine tendsto_bidirOutage_decayExponent_of_le_add htxA hrxB htxB hrxA ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
  have hF_nn := (outageMarginProb_pos_of_one_le hM htxA hrxB).le
  have hR_nn := (outageMarginProb_pos_of_one_le hM htxB hrxA).le
  exact ⟨max_le (le_add_of_nonneg_right hR_nn) (le_add_of_nonneg_left hF_nn), le_rfl⟩

/-! ### Symmetric Data Rate and Asymmetric Stability-Balancing Rules (Sections V-E & V-F) -/

/-- High-SNR equivalent SNR `γ_eff = γ * exp (-ξ * (1 / φ_tx + 1 / φ_rx))` matching the
asymptotic ergodic capacity penalty (Eq. (45) `eq:gamma_eff`). -/
def effHighSnr (γ ξ φ_tx φ_rx : ℝ) : ℝ :=
  γ * Real.exp (-ξ * (1 / φ_tx + 1 / φ_rx))

theorem effHighSnr_def (γ ξ φ_tx φ_rx : ℝ) :
    effHighSnr γ ξ φ_tx φ_rx = γ * Real.exp (-ξ * (1 / φ_tx + 1 / φ_rx)) := by rfl

theorem effHighSnr_pos {γ : ℝ} (hγ : 0 < γ) (ξ φ_tx φ_rx : ℝ) :
    0 < effHighSnr γ ξ φ_tx φ_rx := by
  rw [effHighSnr_def]
  exact mul_pos hγ (Real.exp_pos _)

/-- Achievable symmetric data rate `R_sym = min(log₂(1 + γ_eff,AB), log₂(1 + γ_eff,BA))`
(Eq. (46)). -/
def symmetricDataRate (γ ξ φ_txA φ_rxB φ_txB φ_rxA : ℝ) : ℝ :=
  min (Real.logb 2 (1 + effHighSnr γ ξ φ_txA φ_rxB))
    (Real.logb 2 (1 + effHighSnr γ ξ φ_txB φ_rxA))

theorem symmetricDataRate_def (γ ξ φ_txA φ_rxB φ_txB φ_rxA : ℝ) :
    symmetricDataRate γ ξ φ_txA φ_rxB φ_txB φ_rxA =
      min (Real.logb 2 (1 + effHighSnr γ ξ φ_txA φ_rxB))
        (Real.logb 2 (1 + effHighSnr γ ξ φ_txB φ_rxA)) := by rfl

theorem symmetricDataRate_comm (γ ξ φ_txA φ_rxB φ_txB φ_rxA : ℝ) :
    symmetricDataRate γ ξ φ_txB φ_rxA φ_txA φ_rxB =
      symmetricDataRate γ ξ φ_txA φ_rxB φ_txB φ_rxA := by
  rw [symmetricDataRate_def, symmetricDataRate_def, min_comm]

theorem symmetricDataRate_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (ξ φ_txA φ_rxB φ_txB φ_rxA : ℝ) :
    0 ≤ symmetricDataRate γ ξ φ_txA φ_rxB φ_txB φ_rxA := by
  have hnn : ∀ x : ℝ, 0 ≤ γ * Real.exp x := fun x ↦ mul_nonneg hγ (Real.exp_pos x).le
  rw [symmetricDataRate_def]
  refine le_min ?_ ?_ <;>
    · refine Real.logb_nonneg one_lt_two ?_
      rw [effHighSnr_def]
      exact le_add_of_nonneg_right (hnn _)

/-- Slope-matching identity in natural logarithms: `ln(γ_eff) = ln(γ) - ξ * (1 / φ_tx + 1 / φ_rx)`
for `0 < γ` (Section V-E). -/
theorem log_effHighSnr_eq {γ : ℝ} (hγ : 0 < γ) (ξ φ_tx φ_rx : ℝ) :
    Real.log (effHighSnr γ ξ φ_tx φ_rx) = Real.log γ - ξ * (1 / φ_tx + 1 / φ_rx) := by
  rw [effHighSnr_def, Real.log_mul hγ.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Slope-matching identity in base-2 logarithms (Eq. (45)):
`log₂(γ_eff) = log₂(γ) + capacityPenalty ξ φ_tx φ_rx` for `0 < γ`. -/
theorem logb_effHighSnr_eq {γ : ℝ} (hγ : 0 < γ) (ξ φ_tx φ_rx : ℝ) :
    Real.logb 2 (effHighSnr γ ξ φ_tx φ_rx) =
      Real.logb 2 γ + capacityPenalty ξ φ_tx φ_rx := by
  rw [effHighSnr_def, Real.logb_mul hγ.ne' (Real.exp_pos _).ne', Real.logb, Real.logb,
    Real.log_exp, capacityPenalty_def]
  ring

/-- High-SNR offset of `symmetricDataRate` relative to `log₂(γ)`:
`R_sym(γ) - log₂(γ) → min(capacityPenalty ξ φ_txA φ_rxB, capacityPenalty ξ φ_txB φ_rxA)`. -/
theorem tendsto_symmetricDataRate_sub_logb_gamma (ξ φ_txA φ_rxB φ_txB φ_rxA : ℝ) :
    Tendsto
      (fun γ : ℝ ↦ symmetricDataRate γ ξ φ_txA φ_rxB φ_txB φ_rxA - Real.logb 2 γ)
      atTop (𝓝 (min (capacityPenalty ξ φ_txA φ_rxB) (capacityPenalty ξ φ_txB φ_rxA))) := by
  have hdir : ∀ a b : ℝ,
      Tendsto (fun γ : ℝ ↦ Real.logb 2 (1 + effHighSnr γ ξ a b) - Real.logb 2 γ)
        atTop (𝓝 (capacityPenalty ξ a b)) := by
    intro a b
    let c : ℝ := Real.exp (-ξ * (1 / a + 1 / b))
    have hc : 0 < c := Real.exp_pos _
    have hlog := (tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := c))).logb (b := 2)
      (by simpa using hc.ne')
    have hval : Real.logb 2 (0 + c) = capacityPenalty ξ a b := by
      dsimp [c]; rw [zero_add, Real.logb, Real.log_exp, capacityPenalty_def]; ring
    rw [hval] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hpos : 0 < 1 + effHighSnr γ ξ a b := by
      rw [effHighSnr_def]; linarith [mul_pos hγ hc]
    rw [← Real.logb_div hpos.ne' hγ.ne', effHighSnr_def]
    congr 1; dsimp [c]; field_simp [hγ.ne']
  refine ((hdir φ_txA φ_rxB).min (hdir φ_txB φ_rxA)).congr' (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [symmetricDataRate_def, min_sub_sub_right]

/-- Transmitter stability-balancing condition (Eq. (47) `eq:theta_ratio`):
`φ_txA = φ_txB ↔ θ_divA / θ_divB = σ_A / σ_B` for positive divergence angles and jitters. -/
theorem balanced_tx_stability_iff {θ_divA θ_divB σ_A σ_B : ℝ} (hA : 0 < θ_divA) (hB : 0 < θ_divB)
    (hsA : 0 < σ_A) (hsB : 0 < σ_B) :
    txStabilityParam θ_divA σ_A = txStabilityParam θ_divB σ_B ↔
      θ_divA / θ_divB = σ_A / σ_B := by
  rw [txStabilityParam_def, txStabilityParam_def]
  have h1 : (θ_divA ^ 2 / (4 * σ_A ^ 2) = θ_divB ^ 2 / (4 * σ_B ^ 2)) ↔
      (θ_divA / (2 * σ_A)) ^ 2 = (θ_divB / (2 * σ_B)) ^ 2 := by ring_nf
  rw [h1, sq_eq_sq₀ (div_pos hA (by positivity)).le (div_pos hB (by positivity)).le]
  rw [div_eq_div_iff (by positivity) (by positivity), div_eq_div_iff hB.ne' hsB.ne']
  constructor <;> intro h <;> linarith

/-- Receiver stability-balancing condition (Section V-F):
`φ_rxA = φ_rxB ↔ θ_fovA / θ_fovB = σ_A / σ_B` for positive FOVs and jitters. -/
theorem balanced_rx_stability_iff {θ_fovA θ_fovB σ_A σ_B : ℝ} (hA : 0 < θ_fovA) (hB : 0 < θ_fovB)
    (hsA : 0 < σ_A) (hsB : 0 < σ_B) :
    rxStabilityParam θ_fovA σ_A = rxStabilityParam θ_fovB σ_B ↔
      θ_fovA / θ_fovB = σ_A / σ_B := by
  rw [rxStabilityParam_def, rxStabilityParam_def, ← txStabilityParam_def θ_fovA σ_A,
    ← txStabilityParam_def θ_fovB σ_B]
  exact balanced_tx_stability_iff hA hB hsA hsB

/-- Asymmetric transmit-power scaling rule under equal aligned received power and balanced
transmitter stability (Eq. (48) `eq:Ptx_ratio`):
`P_txA / P_txB = (θ_divA / θ_divB) ^ 2 = (σ_A / σ_B) ^ 2`. -/
theorem aligned_power_scaling_rule {P_txA P_txB f θ_divA θ_divB σ_A σ_B : ℝ}
    (hP_B : P_txB ≠ 0) (hf : f ≠ 0) (hdivA : θ_divA ≠ 0) (hdivB : θ_divB ≠ 0)
    (halign : P_txA * (2 * f / θ_divA) ^ 2 = P_txB * (2 * f / θ_divB) ^ 2)
    (hbal : θ_divA / θ_divB = σ_A / σ_B) :
    P_txA / P_txB = (θ_divA / θ_divB) ^ 2 ∧ P_txA / P_txB = (σ_A / σ_B) ^ 2 := by
  have h1 : P_txA / P_txB = (θ_divA / θ_divB) ^ 2 := by
    field_simp [hP_B, hf, hdivA, hdivB] at halign ⊢
    linear_combination halign
  exact ⟨h1, hbal ▸ h1⟩

/-- Transmit-power scaling corollary expressed directly in terms of `uniformPeakGain`,
`apertureOfDivergence`, and `txStabilityParam`. -/
theorem aligned_power_scaling_of_balanced_stability
    {P_txA P_txB lam f θ_divA θ_divB σ_A σ_B : ℝ}
    (hP_B : P_txB ≠ 0) (hlam : lam ≠ 0) (hf : f ≠ 0)
    (hdivA : 0 < θ_divA) (hdivB : 0 < θ_divB) (hsA : 0 < σ_A) (hsB : 0 < σ_B)
    (halign : P_txA * uniformPeakGain (apertureOfDivergence lam θ_divA f) lam =
      P_txB * uniformPeakGain (apertureOfDivergence lam θ_divB f) lam)
    (hstab : txStabilityParam θ_divA σ_A = txStabilityParam θ_divB σ_B) :
    P_txA / P_txB = (θ_divA / θ_divB) ^ 2 ∧ P_txA / P_txB = (σ_A / σ_B) ^ 2 := by
  rw [uniformPeakGain_ofDivergence_eq hlam hdivA.ne',
    uniformPeakGain_ofDivergence_eq hlam hdivB.ne'] at halign
  exact aligned_power_scaling_rule hP_B hf hdivA.ne' hdivB.ne' halign
    ((balanced_tx_stability_iff hdivA hdivB hsA hsB).mp hstab)

/-! ### Operational Validity Thresholds and End-to-End Joint Non-Vacuity (Section VI) -/

/-- Minimum stability parameter `ln(1 / ε) / (2 * β^2)` required to guarantee Rayleigh exceedance
probability `P(Θ > β * θ_ref) ≤ ε` (Section VI-B.1, line 1002). -/
def validityStabilityBound (β ε : ℝ) : ℝ :=
  Real.log (1 / ε) / (2 * β ^ 2)

theorem validityStabilityBound_def (β ε : ℝ) :
    validityStabilityBound β ε = Real.log (1 / ε) / (2 * β ^ 2) := by rfl

/-- Exact equivalence for the operational Gaussian-validity exceedance constraint
`P(Θ > β * θ_ref) ≤ ε ↔ validityStabilityBound β ε ≤ θ_ref ^ 2 / (4 * σ ^ 2)` (Eq. (49)). -/
theorem validityExceedanceProb_le_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ : Ω → ℝ} {σ β θ_ref ε : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (href : 0 ≤ θ_ref)
    (hε : 0 < ε) (hΘ : HasLaw Θ (rayleighMeasure σ) P) :
    P.real {ω | β * θ_ref < Θ ω} ≤ ε ↔
      validityStabilityBound β ε ≤ θ_ref ^ 2 / (4 * σ ^ 2) := by
  rw [validityExceedanceProb hσ hβ.le href hΘ, validityStabilityBound_def]
  have h2b : 0 < 2 * β ^ 2 := by positivity
  conv_lhs => rw [← Real.exp_log hε]
  rw [Real.exp_le_exp, one_div, Real.log_inv, div_le_iff₀' h2b]
  constructor <;> intro h <;> linarith

/-- Transmitter validity tail bound in terms of `txStabilityParam`. -/
theorem validityExceedanceProb_tx_le_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ : Ω → ℝ} {σ_tx β θ_div ε : ℝ} (hσ : 0 < σ_tx) (hβ : 0 < β) (hdiv : 0 ≤ θ_div)
    (hε : 0 < ε) (hΘ : HasLaw Θ (rayleighMeasure σ_tx) P) :
    P.real {ω | β * θ_div < Θ ω} ≤ ε ↔
      validityStabilityBound β ε ≤ txStabilityParam θ_div σ_tx := by
  rw [txStabilityParam_def]
  exact validityExceedanceProb_le_iff hσ hβ hdiv hε hΘ

/-- Receiver validity tail bound in terms of `rxStabilityParam`. -/
theorem validityExceedanceProb_rx_le_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ : Ω → ℝ} {σ_rx β θ_fov ε : ℝ} (hσ : 0 < σ_rx) (hβ : 0 < β) (hfov : 0 ≤ θ_fov)
    (hε : 0 < ε) (hΘ : HasLaw Θ (rayleighMeasure σ_rx) P) :
    P.real {ω | β * θ_fov < Θ ω} ≤ ε ↔
      validityStabilityBound β ε ≤ rxStabilityParam θ_fov σ_rx := by
  rw [rxStabilityParam_def]
  exact validityExceedanceProb_le_iff hσ hβ hfov hε hΘ

private lemma exp_neg_seven_lt_inv_mul {x : ℝ} (hx1 : x < 1) (n : ℕ) :
    Real.exp (-7 + (n : ℝ) * x) < (2.7182818283 ^ 7 * (1 - x) ^ n)⁻¹ := by
  have he1 : (2.7182818283 : ℝ) ^ 7 < Real.exp 7 := by
    calc (2.7182818283 : ℝ) ^ 7
        < Real.exp 1 ^ 7 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
      _ = Real.exp ((7 : ℕ) : ℝ) := Real.exp_one_pow 7
      _ = Real.exp 7 := by norm_num
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hadd : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexpx : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ h1mx_pos hadd
  have hexpnx : Real.exp ((n : ℝ) * x) ≤ ((1 - x) ^ n)⁻¹ := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos x).le hexpx n
    rwa [← Real.exp_nat_mul, inv_pow] at hpow
  rw [Real.exp_add, Real.exp_neg 7]
  have hinv_lt : (Real.exp 7)⁻¹ < ((2.7182818283 : ℝ) ^ 7)⁻¹ :=
    inv_strictAnti₀ (by norm_num) he1
  calc (Real.exp 7)⁻¹ * Real.exp ((n : ℝ) * x)
      < ((2.7182818283 : ℝ) ^ 7)⁻¹ * ((1 - x) ^ n)⁻¹ :=
        mul_lt_mul hinv_lt hexpnx (Real.exp_pos _) (by positivity)
    _ = ((2.7182818283 : ℝ) ^ 7 * (1 - x) ^ n)⁻¹ := by rw [mul_inv]

/-- Verification of the Table I reference stability numbers (`φ_tx = 13.3225`, `φ_rx = 39.0625`),
strict `< 10⁻³` Gaussian-validity exceedance probabilities at `β_tx = 0.7`, `β_rx = 0.3`, and the
Section VI-B.1 bounds `exp(-6.86) < 1.06 × 10⁻³` and `exp(-6.84) < 1.08 × 10⁻³`. -/
theorem table1_reference_validity :
    txStabilityParam 14.6 2 = 13.3225 ∧
    rxStabilityParam 25 2 = 39.0625 ∧
    Real.exp (-2 * (0.7 : ℝ) ^ 2 * txStabilityParam 14.6 2) < 1e-3 ∧
    Real.exp (-2 * (0.3 : ℝ) ^ 2 * rxStabilityParam 25 2) < 1e-3 ∧
    Real.exp (-6.86) < 1.06e-3 ∧
    Real.exp (-6.84) < 1.08e-3 := by
  have htx : txStabilityParam 14.6 2 = 13.3225 := by rw [txStabilityParam_def]; norm_num
  have hrx : rxStabilityParam 25 2 = 39.0625 := by rw [rxStabilityParam_def]; norm_num
  have hexp7 : Real.exp (-7 : ℝ) < 1e-3 := by
    have h0 := exp_neg_seven_lt_inv_mul (x := 0) zero_lt_one 0
    simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one] at h0
    exact h0.trans (by norm_num)
  refine ⟨htx, hrx, ?_, ?_, ?_, ?_⟩
  · rw [htx]; exact (Real.exp_lt_exp.mpr (by norm_num)).trans hexp7
  · rw [hrx]; exact (Real.exp_lt_exp.mpr (by norm_num)).trans hexp7
  · have h := exp_neg_seven_lt_inv_mul (x := 0.02) (by norm_num) 7
    rw [show (-7 : ℝ) + ((7 : ℕ) : ℝ) * 0.02 = -6.86 by norm_num] at h
    exact h.trans (by norm_num)
  · have h := exp_neg_seven_lt_inv_mul (x := 0.02) (by norm_num) 8
    rw [show (-7 : ℝ) + ((8 : ℕ) : ℝ) * 0.02 = -6.84 by norm_num] at h
    exact h.trans (by norm_num)

/-- End-to-end joint non-vacuity realization on the canonical product probability space
`(ℝ × ℝ, (rayleighMeasure 2).prod (rayleighMeasure 2))` instantiated with the Table I reference
operating parameters (`θ_div = 14.6`, `θ_fov = 25`, `σ_tx = σ_rx = 2`, `G_peak = 10 ^ (-5.365)`,
`G_th = 10 ^ (-6.16)`), simultaneously realizing independence, marginal Rayleigh laws, exact
outage probability in `(0, 1)`, exact 1D ergodic capacity expectation (`ξ = 1`), and sub-`10⁻³`
validity exceedance probabilities on both terminals. -/
theorem exists_endToEnd_OISL_realization (γ : ℝ) :
    ∃ (P : Measure (ℝ × ℝ)) (Θ_tx Θ_rx : ℝ × ℝ → ℝ),
      let θ_div : ℝ := 14.6
      let θ_fov : ℝ := 25
      let σ_tx : ℝ := 2
      let σ_rx : ℝ := 2
      let G_peak : ℝ := (10 : ℝ) ^ (-5.365 : ℝ)
      let G_th : ℝ := (10 : ℝ) ^ (-6.16 : ℝ)
      let φ_tx := txStabilityParam θ_div σ_tx
      let φ_rx := rxStabilityParam θ_fov σ_rx
      let G_ch := fun ω ↦ instChannelGain G_peak
        (gaussPointingLoss (txPointingGainParam θ_div) (Θ_tx ω))
        (gaussPointingLoss (rxPointingGainParam θ_fov) (Θ_rx ω))
      IsProbabilityMeasure P ∧ IndepFun Θ_tx Θ_rx P ∧
        HasLaw Θ_tx (rayleighMeasure σ_tx) P ∧ HasLaw Θ_rx (rayleighMeasure σ_rx) P ∧
        P.real {ω | G_ch ω < G_th} = outageProb G_peak G_th φ_tx φ_rx ∧
        outageProb G_peak G_th φ_tx φ_rx ∈ Ioo 0 1 ∧
        ∫ ω, instSpectralEfficiency γ (G_ch ω) 1 ∂P =
          exactErgodicCapacity G_peak φ_tx φ_rx γ 1 ∧
        P.real {ω | 0.7 * θ_div < Θ_tx ω} < 1e-3 ∧
        P.real {ω | 0.3 * θ_fov < Θ_rx ω} < 1e-3 := by
  let σ_tx : ℝ := 2
  let σ_rx : ℝ := 2
  have hσ_tx : (0 : ℝ) < σ_tx := by norm_num
  have hσ_rx : (0 : ℝ) < σ_rx := by norm_num
  have _ : IsProbabilityMeasure (rayleighMeasure σ_tx) :=
    isProbabilityMeasure_rayleighMeasure hσ_tx
  have _ : IsProbabilityMeasure (rayleighMeasure σ_rx) :=
    isProbabilityMeasure_rayleighMeasure hσ_rx
  let P : Measure (ℝ × ℝ) := (rayleighMeasure σ_tx).prod (rayleighMeasure σ_rx)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hind : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have hlaw_tx : HasLaw Prod.fst (rayleighMeasure σ_tx) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hlaw_rx : HasLaw Prod.snd (rayleighMeasure σ_rx) P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  refine ⟨P, Prod.fst, Prod.snd, hP_prob, hind, hlaw_tx, hlaw_rx, ?_, ?_, ?_, ?_, ?_⟩
  · have hG_peak : (0 : ℝ) < (10 : ℝ) ^ (-5.365 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    exact prob_endToEndOutage_eq hG_peak (by norm_num) (by norm_num) hσ_tx hσ_rx
      hind hlaw_tx hlaw_rx _
  · have hG_th : (0 : ℝ) < (10 : ℝ) ^ (-6.16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hlt : (10 : ℝ) ^ (-6.16 : ℝ) < (10 : ℝ) ^ (-5.365 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have hM : 1 < (10 : ℝ) ^ (-5.365 : ℝ) / (10 : ℝ) ^ (-6.16 : ℝ) :=
      (one_lt_div hG_th).mpr hlt
    rw [outageProb_eq_outageMarginProb hG_th]
    exact ⟨outageMarginProb_pos_of_one_le hM.le
        (txStabilityParam_pos (by norm_num) hσ_tx) (rxStabilityParam_pos (by norm_num) hσ_rx),
      outageMarginProb_lt_one_of_one_lt hM
        (txStabilityParam_pos (by norm_num) hσ_tx) (rxStabilityParam_pos (by norm_num) hσ_rx)⟩
  · have hG_peak : (0 : ℝ) < (10 : ℝ) ^ (-5.365 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    exact endToEndErgodicCapacity_eq hG_peak (by norm_num) (by norm_num) hσ_tx hσ_rx
      γ 1 hind hlaw_tx hlaw_rx
  · rw [validityExceedanceProb_tx hσ_tx (by norm_num) (by norm_num) hlaw_tx]
    exact table1_reference_validity.2.2.1
  · rw [validityExceedanceProb_rx hσ_rx (by norm_num) (by norm_num) hlaw_rx]
    exact table1_reference_validity.2.2.2.1

end

end

end Papers.arxiv_2609_17431
