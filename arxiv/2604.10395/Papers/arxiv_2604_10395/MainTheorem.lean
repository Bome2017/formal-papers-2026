module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "A remark on the comparison
   of the sum and the maximum of positive random variables", arXiv:2604.10395,
   https://arxiv.org/abs/2604.10395. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2604_10395.GammaSlope
public import Papers.arxiv_2604_10395.ZeroAsymptotic
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.FoldedNormal.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2604_10395.UpperTailDFK
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.GeneralizedGamma.Relations

/-!
# Main Impossibility Theorem, Generalized Gamma Specialization, and Disproof of `[AV2026]`

This module completes the formalization of Kazuki Okamura, *A remark on the comparison of the sum
and the maximum of positive random variables* (`arXiv:2604.10395v3`), under standard Lean axioms.

## Main results

* `Papers.arxiv_2604_10395.tendsto_prob_partialMax_div_partialSum_atTop` and
  `Papers.arxiv_2604_10395.no_identDistrib_of_one_le_beta`: the `1 ≤ β` contradiction branch,
  establishing `P(M_n > x / C_{α,n}) / P(S_n > x) → ∞` as `x → ∞`.
* `Papers.arxiv_2604_10395.frequently_prob_single_tail_div_scaled_ge`,
  `Papers.arxiv_2604_10395.tendsto_prob_single_tail_div_scaled_zero`, and
  `Papers.arxiv_2604_10395.no_identDistrib_of_beta_lt_one`: the `0 < β < 1` heavy-tail
  contradiction branch via Denisov–Foss–Korshunov (2008, Theorem 2) and upper-tail ratio decay.
* `Papers.arxiv_2604_10395.no_identDistrib_partialSum_mul_partialMax`: main theorem
  (`thm:dis-AV`), showing no scaling constant `C` satisfies `S_n = C M_n` in distribution.
* `Papers.arxiv_2604_10395.generalizedGammaPDFReal_tendsto_zero`,
  `Papers.arxiv_2604_10395.generalizedGammaPDFReal_tendsto_tail`, and
  `Papers.arxiv_2604_10395.no_identDistrib_partialSum_mul_partialMax_of_generalizedGamma`:
  asymptotic verification and specialization to Stacy's generalized gamma family
  `TauCeti.Probability.generalizedGammaMeasure a c s` (`a, c, s > 0`).
* `Papers.arxiv_2604_10395.chiPDFReal_one_one_tendsto_zero`,
  `Papers.arxiv_2604_10395.chiPDFReal_one_one_tendsto_tail`,
  `Papers.arxiv_2604_10395.no_identDistrib_partialSum_mul_partialMax_of_halfNormal`,
  `Papers.arxiv_2604_10395.no_identDistrib_partialSum_mul_partialMax_of_foldedNormal`,
  `Papers.arxiv_2604_10395.no_identDistrib_partialSum_mul_partialMax_of_abs_gaussianReal`, and
  `Papers.arxiv_2604_10395.disprove_AV_conjecture`: half-normal specialization verifying
  `(c₁, c₂, α, β) = (√(2 / π), 1 / 2, 1, 2)` at unit scale and disproving the Arnold–Villaseñor
  conjecture `C = (n!)^{1/n}` for all `n ≥ 3`.
* `Papers.arxiv_2604_10395.nonvacuity_halfNormal_three`,
  `Papers.arxiv_2604_10395.nonvacuity_generalizedGamma`, and
  `Papers.arxiv_2604_10395.nonvacuity_subexponential_weibull_two`: explicit intended-domain
  non-vacuity witnesses on canonical infinite product spaces `Measure.infinitePi`.

## Source correspondence

* `disprove-AV-arXiv-v3.tex`:
  * Section 1 (`\eqref{eq:AV-cinj}`, Theorem `thm:dis-AV`, generalized gamma and half-normal
    remarks, lines 74–111).
  * Section 2 (Case `β ≥ 1`, lines 200–217; Case `0 < β < 1`, lines 222–243).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_10395

/-! ### 1. Measurable-Representative Bridge and Auxiliary Lemmas -/

section BridgeHelpers

private lemma partialMax_eq_iSup {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) [NeZero n] (ω : Ω) :
    partialMax X n ω = ⨆ i : Fin n, X i ω := by
  have : Nonempty (Fin n) := ⟨0⟩
  rw [partialMax_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact le_ciSup (f := fun j : Fin n ↦ X j ω) (Set.Finite.bddAbove (Set.finite_range _)) i
  · exact ciSup_le fun i ↦ Finset.le_sup' (fun j : Fin n ↦ X j ω) (Finset.mem_univ i)

private lemma partialSum_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (hXY : ∀ i, X i =ᵐ[P] Y i) (n : ℕ) :
    partialSum X n =ᵐ[P] partialSum Y n := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = Y i ω := ae_all_iff.mpr fun i ↦ hXY i
  filter_upwards [hall] with ω hω
  simp only [partialSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ hω i

private lemma partialMax_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (hXY : ∀ i, X i =ᵐ[P] Y i) (n : ℕ) [NeZero n] :
    partialMax X n =ᵐ[P] partialMax Y n := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = Y i ω := ae_all_iff.mpr fun i ↦ hXY i
  filter_upwards [hall] with ω hω
  simp only [partialMax_def]
  exact Finset.sup'_congr _ rfl fun i _ ↦ hω i

private lemma measureReal_gt_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : Ω → ℝ} (hYZ : Y =ᵐ[P] Z) (x : ℝ) :
    P.real {ω | x < Y ω} = P.real {ω | x < Z ω} := by
  rw [measureReal_def, measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [hYZ] with ω hω
  simp [hω]

private lemma measureReal_gt_eq_of_identDistrib_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y Z : Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hident : IdentDistrib Y (fun ω ↦ C * Z ω) P P) (x : ℝ) :
    P.real {ω | x < Y ω} = P.real {ω | x / C < Z ω} := by
  have hset : (fun ω ↦ C * Z ω) ⁻¹' Ioi x = {ω | x / C < Z ω} := by
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
    exact (div_lt_iff₀' hC).symm
  rw [measureReal_def, measureReal_def]
  change (P (Y ⁻¹' Ioi x)).toReal = (P {ω | x / C < Z ω}).toReal
  rw [hident.measure_mem_eq measurableSet_Ioi, hset]

private lemma measureReal_partialMax_gt_eq_iSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (hXY : ∀ i, X i =ᵐ[P] Y i) (n : ℕ) [NeZero n] (x : ℝ) :
    P.real {ω | x < partialMax X n ω} = P.real {ω | x < ⨆ i : Fin n, Y i ω} := by
  rw [measureReal_gt_congr_ae (partialMax_ae_eq hXY n) x]
  congr 1; ext ω; simp [partialMax_eq_iSup]

private lemma exists_measurable_copy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ : Measure ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    ∃ X' : ℕ → Ω → ℝ,
      (∀ i, Measurable (X' i)) ∧ (∀ i, X i =ᵐ[P] X' i) ∧ iIndepFun X' P ∧
      (∀ i, Measure.map (X' i) P = μ) ∧ (∀ i, IdentDistrib (X' i) (X' 0) P P) := by
  let X' : ℕ → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (X i)
  have hmeas : ∀ i, Measurable (X' i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hmap : ∀ i, Measure.map (X' i) P = μ := fun i ↦ ((hlaw i).congr (hae i).symm).map_eq
  exact ⟨X', hmeas, hae, hindep.congr hae, hmap,
    fun i ↦ ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩⟩

private lemma prob_partialSum_gt_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} [NeZero n]
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (x : ℝ) :
    0 < P.real {ω | x < partialSum X n ω} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨X', hX'_meas, hX'_ae, _, hX'_map, _⟩ := exists_measurable_copy hindep hlaw
  have hpos_all : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 < X' i ω := ae_all_iff.mpr fun i ↦
    (prob_tail_pos_of_density (hX'_meas i) hf_meas hf_pos hf_nonpos (hX'_map i)).1
  have htail0 : 0 < P.real {ω | x < X' 0 ω} :=
    (prob_tail_pos_of_density (hX'_meas 0) hf_meas hf_pos hf_nonpos (hX'_map 0)).2 x
  have hsub : {ω | x < X' 0 ω} ≤ᵐ[P] {ω | x < partialSum X' n ω} := by
    filter_upwards [hpos_all] with ω hω hx0
    have h0 : X' 0 ω ≤ ∑ i : Fin n, X' i ω := by
      simpa using Finset.single_le_sum (fun i _ ↦ (hω i).le) (Finset.mem_univ (0 : Fin n))
    exact hx0.trans_le (by simpa only [partialSum_def] using h0)
  rw [measureReal_gt_congr_ae (partialSum_ae_eq hX'_ae n) x]
  exact htail0.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub))

private lemma exists_eps_rpow_ratio_lt {β a b : ℝ} (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ (1 + ε) ^ β * a < (1 - ε) ^ β * b := by
  let φ : ℝ → ℝ := fun t ↦ (1 + t) ^ β * a - (1 - t) ^ β * b
  have hφ0 : φ 0 < 0 := by simpa only [φ, add_zero, sub_zero, Real.one_rpow, one_mul, sub_neg]
  have hcont : ContinuousAt φ 0 :=
    (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).mul_const a).sub
      (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))).mul_const b)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < 0 :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hφ0)
  obtain ⟨ε, hε_lt, hε_mem⟩ := (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨ε, hε_mem.1, hε_mem.2, sub_neg.mp hε_lt⟩

end BridgeHelpers

/-! ### 2. Contradiction Branches and Main Impossibility Theorem -/

section MainTheorem

/-- In the light-tail regime `1 ≤ β` under the threshold inequality, the tail probability ratio
`P(M_n > x / C_{α,n}) / P(S_n > x)` diverges to `+∞` as `x → ∞`. -/
theorem tendsto_prob_partialMax_div_partialSum_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {c₂ α β : ℝ} {n : ℕ} [NeZero n]
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hc₂ : 0 < c₂) (hα : 0 < α) (hβ : 1 ≤ β)
    (hf_tail_lim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂))
    (hn : 2 ≤ n)
    (hbeta : β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α))) :
    Tendsto
      (fun x ↦ P.real {ω | x / constScale α n < partialMax X n ω} /
        P.real {ω | x < partialSum X n ω})
      atTop atTop := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hn_pos_nat : 0 < n := by omega
  let C : ℝ := constScale α n
  have hC_pos : 0 < C := constScale_pos hα (by omega)
  obtain ⟨ε, hε0, hε1, hε_lt⟩ :=
    exists_eps_rpow_ratio_lt (β := β) ((constScale_rpow_neg_lt_iff hα β hn).mpr hbeta)
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1p_pos : 0 < 1 + ε := by linarith
  obtain ⟨X', hX'_meas, hX'_ae, hX'_indep, hX'_map, hX'_ident⟩ :=
    exists_measurable_copy hindep hlaw
  have hX'_pos : ∀ᵐ ω ∂P, 0 < X' 0 ω :=
    (prob_tail_pos_of_density (hX'_meas 0) hf_meas hf_pos hf_nonpos (hX'_map 0)).1
  have hX'_nn : ∀ᵐ ω ∂P, 0 ≤ X' 0 ω := hX'_pos.mono fun _ h ↦ h.le
  have hint := integrable_exp_rpow_of_density_bound' hc₂ hβ_pos hε0 (by linarith : ε < 1)
    (hX'_meas 0) hf_meas hf_pos hf_nonpos (hX'_map 0) hf_tail_lim
  let I : ℝ := ∫ ω, Real.exp (c₂ * (1 - ε) ^ β * (X' 0 ω) ^ β) ∂P
  have hI_pos : 0 < I := lt_of_lt_of_le zero_lt_one <| by
    have h1 : (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp
    rw [h1]
    refine integral_mono_ae (integrable_const 1) hint ?_
    filter_upwards [hX'_pos] with ω hω
    exact Real.one_le_exp (by positivity)
  have hmax_lo : ∀ᶠ x in atTop,
      (n : ℝ) * Real.exp (-(c₂ * (1 + ε) ^ β * (x / C) ^ β)) /
          (4 * β * c₂ * (1 + ε) ^ β * (x / C) ^ (β - 1)) ≤
        P.real {ω | x / C < ⨆ i : Fin n, X' i ω} :=
    (tendsto_id.atTop_div_const hC_pos).eventually <|
      eventually_prob_iSup_lower_of_tendsto hn_pos_nat hc₂ hβ_pos hε0 hε1
        hX'_meas hX'_indep hX'_ident hf_meas hf_pos hf_nonpos (hX'_map 0) hf_tail_lim
  let δ : ℝ := c₂ * ((1 - ε) ^ β * (n : ℝ) ^ (1 - β) - (1 + ε) ^ β * C ^ (-β))
  have hδ_pos : 0 < δ := mul_pos hc₂ (sub_pos.mpr hε_lt)
  let A : ℝ := (n : ℝ) * C ^ (β - 1) / (4 * β * c₂ * (1 + ε) ^ β * I ^ n)
  have hA_pos : 0 < A := by positivity
  have h_low_tendsto :
      Tendsto (fun x : ℝ ↦ (A * δ) * (Real.exp (δ * x ^ β) / (δ * x ^ β) ^ 1)) atTop atTop :=
    ((Real.tendsto_exp_div_pow_atTop 1).comp
      ((tendsto_rpow_atTop hβ_pos).const_mul_atTop hδ_pos)).const_mul_atTop (mul_pos hA_pos hδ_pos)
  refine tendsto_atTop_mono' atTop ?_ h_low_tendsto
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmax_lo] with x hx1 hmax_x
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsum_pos : 0 < P.real {ω | x < partialSum X n ω} :=
    prob_partialSum_gt_pos hindep hlaw hf_meas hf_pos hf_nonpos x
  have hsum_ub : P.real {ω | x < partialSum X n ω} ≤
      Real.exp (-(c₂ * (1 - ε) ^ β * (n : ℝ) ^ (1 - β) * x ^ β)) * I ^ n := by
    rw [measureReal_gt_congr_ae (partialSum_ae_eq hX'_ae n) x]
    simpa only [partialSum_def, I] using prob_sum_gt_le_exp_mul' hn_pos_nat hc₂ hβ hε0
      (by linarith : ε < 1) hx0 hX'_meas hX'_indep hX'_ident hX'_nn hint
  have hden_pos : 0 < Real.exp (-(c₂ * (1 - ε) ^ β * (n : ℝ) ^ (1 - β) * x ^ β)) * I ^ n := by
    positivity
  have hlb_eq :
      (n : ℝ) * Real.exp (-(c₂ * (1 + ε) ^ β * (x / C) ^ β)) /
          (4 * β * c₂ * (1 + ε) ^ β * (x / C) ^ (β - 1)) /
        (Real.exp (-(c₂ * (1 - ε) ^ β * (n : ℝ) ^ (1 - β) * x ^ β)) * I ^ n) =
      A * (Real.exp (δ * x ^ β) / x ^ (β - 1)) := by
    have hpow1 : (x / C) ^ β = C ^ (-β) * x ^ β := by
      rw [Real.div_rpow hx0.le hC_pos.le, Real.rpow_neg hC_pos.le, div_eq_inv_mul]
    rw [hpow1, Real.div_rpow hx0.le hC_pos.le _]
    have hexp :
        Real.exp (-(c₂ * (1 + ε) ^ β * (C ^ (-β) * x ^ β))) /
            Real.exp (-(c₂ * (1 - ε) ^ β * (n : ℝ) ^ (1 - β) * x ^ β)) =
          Real.exp (δ * x ^ β) := by
      rw [← Real.exp_sub]; congr 1; dsimp [δ]; ring
    have hc1 : (4 * β * c₂ * (1 + ε) ^ β) ≠ 0 := by positivity
    have hIn : I ^ n ≠ 0 := (pow_pos hI_pos n).ne'
    have hC1 : C ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hC_pos _).ne'
    have hx1' : x ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have he1 : Real.exp (-(c₂ * (1 - ε) ^ β * (n : ℝ) ^ (1 - β) * x ^ β)) ≠ 0 :=
      (Real.exp_pos _).ne'
    dsimp [A]; rw [← hexp]; field_simp [hc1, hIn, hC1, hx1', he1]
  have hstep1 :
      (A * δ) * (Real.exp (δ * x ^ β) / (δ * x ^ β) ^ 1) ≤
        A * (Real.exp (δ * x ^ β) / x ^ (β - 1)) := by
    have hrew : (A * δ) * (Real.exp (δ * x ^ β) / (δ * x ^ β) ^ 1) =
        A * (Real.exp (δ * x ^ β) / x ^ β) := by
      rw [pow_one]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hx0 β).ne']
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hA_pos.le
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.rpow_pos_of_pos hx0 _)
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hstep2 :
      A * (Real.exp (δ * x ^ β) / x ^ (β - 1)) ≤
        P.real {ω | x / C < partialMax X n ω} / P.real {ω | x < partialSum X n ω} := by
    rw [← hlb_eq, measureReal_partialMax_gt_eq_iSup hX'_ae n (x / C)]
    have hnum_nn : 0 ≤ (n : ℝ) * Real.exp (-(c₂ * (1 + ε) ^ β * (x / C) ^ β)) /
        (4 * β * c₂ * (1 + ε) ^ β * (x / C) ^ (β - 1)) := by
      have : 0 < (x / C) ^ (β - 1) := Real.rpow_pos_of_pos (div_pos hx0 hC_pos) _
      positivity
    exact (div_le_div_of_nonneg_right hmax_x hden_pos.le).trans
      (div_le_div_of_nonneg_left (hnum_nn.trans hmax_x) hsum_pos hsum_ub)
  exact hstep1.trans hstep2

/-- Contradiction branch for `1 ≤ β`: `S_n` and `C_{α,n} * M_n` cannot be identically
distributed. -/
theorem no_identDistrib_of_one_le_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {c₂ α β : ℝ} {n : ℕ} [NeZero n]
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hc₂ : 0 < c₂) (hα : 0 < α) (hβ : 1 ≤ β)
    (hf_tail_lim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂))
    (hn : 2 ≤ n)
    (hbeta : β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α))) :
    ¬ IdentDistrib (partialSum X n) (fun ω ↦ constScale α n * partialMax X n ω) P P := by
  intro hident
  have hC_pos : 0 < constScale α n := constScale_pos hα (by omega)
  have hdiv := tendsto_prob_partialMax_div_partialSum_atTop hindep hlaw hf_meas hf_pos hf_nonpos
    hc₂ hα hβ hf_tail_lim hn hbeta
  obtain ⟨x, hx⟩ := (hdiv.eventually (eventually_gt_atTop (1 : ℝ))).exists
  have hsum_pos : 0 < P.real {ω | x < partialSum X n ω} :=
    prob_partialSum_gt_pos hindep hlaw hf_meas hf_pos hf_nonpos x
  have heq : P.real {ω | x / constScale α n < partialMax X n ω} =
      P.real {ω | x < partialSum X n ω} :=
    (measureReal_gt_eq_of_identDistrib_mul hC_pos hident x).symm
  rw [heq, div_self hsum_pos.ne'] at hx
  exact lt_irrefl (1 : ℝ) hx

/-- For any density satisfying `-log f(x) / x ^ β → c₂ > 0` (`β > 0`) and any scaling factor
`C > 1`, the tail ratio `P(X > x) / P(X > x / C)` converges to `0` as `x → ∞`. -/
theorem tendsto_prob_single_tail_div_scaled_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {c₂ β C : ℝ}
    (hlaw : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hc₂ : 0 < c₂) (hβ : 0 < β) (hC : 1 < C)
    (hf_tail_lim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂)) :
    Tendsto (fun x ↦ P.real {ω | x < X ω} / P.real {ω | x / C < X ω}) atTop (𝓝 0) := by
  have hC_pos : 0 < C := lt_trans zero_lt_one hC
  obtain ⟨ε, hε0, hε1, hε_lt⟩ := exists_eps_rpow_ratio_lt (β := β)
    (Real.rpow_lt_one_of_one_lt_of_neg hC (neg_lt_zero.mpr hβ))
  rw [mul_one] at hε_lt
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1p_pos : 0 < 1 + ε := by linarith
  let X' : Ω → ℝ := hlaw.aemeasurable.mk X
  have hX'_ae : X =ᵐ[P] X' := hlaw.aemeasurable.ae_eq_mk
  have hbounds := eventually_tail_X_bounds_of_tendsto hc₂ hβ hε0 hε1
    hlaw.aemeasurable.measurable_mk hf_meas hf_pos hf_nonpos
    (hlaw.congr hX'_ae.symm).map_eq hf_tail_lim
  have hlo_scaled : ∀ᶠ x in atTop,
      (1 / 2) * Real.exp (-(c₂ * (1 + ε) ^ β * (x / C) ^ β)) /
          (β * c₂ * (1 + ε) ^ β * (x / C) ^ (β - 1)) ≤
        P.real {ω | x / C < X' ω} :=
    ((tendsto_id.atTop_div_const hC_pos).eventually hbounds).mono fun _ h ↦ h.1
  let δ : ℝ := c₂ * ((1 - ε) ^ β - (1 + ε) ^ β * C ^ (-β))
  have hδ_pos : 0 < δ := mul_pos hc₂ (sub_pos.mpr hε_lt)
  let K : ℝ := 4 * (1 + ε) ^ β / ((1 - ε) ^ β * C ^ (β - 1))
  have hupper_lim : Tendsto (fun x : ℝ ↦ K * Real.exp (-(δ * x ^ β))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -(δ * x ^ β)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hβ).const_mul_atTop hδ_pos)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    div_nonneg measureReal_nonneg measureReal_nonneg) ?_ hupper_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbounds, hlo_scaled] with x hx0 hbx hlo
  rw [measureReal_gt_congr_ae hX'_ae x, measureReal_gt_congr_ae hX'_ae (x / C)]
  have hlo_pos :
      0 < (1 / 2) * Real.exp (-(c₂ * (1 + ε) ^ β * (x / C) ^ β)) /
        (β * c₂ * (1 + ε) ^ β * (x / C) ^ (β - 1)) := by
    have : 0 < (x / C) ^ (β - 1) := Real.rpow_pos_of_pos (div_pos hx0 hC_pos) _
    positivity
  have hratio_le :
      P.real {ω | x < X' ω} / P.real {ω | x / C < X' ω} ≤
        (2 * Real.exp (-(c₂ * (1 - ε) ^ β * x ^ β)) /
            (β * c₂ * (1 - ε) ^ β * x ^ (β - 1))) /
          ((1 / 2) * Real.exp (-(c₂ * (1 + ε) ^ β * (x / C) ^ β)) /
            (β * c₂ * (1 + ε) ^ β * (x / C) ^ (β - 1))) :=
    (div_le_div_of_nonneg_right hbx.2 (hlo_pos.trans_le hlo).le).trans <|
      div_le_div_of_nonneg_left
        (by have : 0 < x ^ (β - 1) := Real.rpow_pos_of_pos hx0 _; positivity) hlo_pos hlo
  refine hratio_le.trans_eq ?_
  have hpow1 : (x / C) ^ β = C ^ (-β) * x ^ β := by
    rw [Real.div_rpow hx0.le hC_pos.le, Real.rpow_neg hC_pos.le, div_eq_inv_mul]
  rw [hpow1, Real.div_rpow hx0.le hC_pos.le _]
  have hexp :
      Real.exp (-(c₂ * (1 - ε) ^ β * x ^ β)) /
          Real.exp (-(c₂ * (1 + ε) ^ β * (C ^ (-β) * x ^ β))) =
        Real.exp (-(δ * x ^ β)) := by
    rw [← Real.exp_sub]; congr 1; dsimp [δ]; ring
  have hβc : β * c₂ ≠ 0 := by positivity
  have h1m : (1 - ε) ^ β ≠ 0 := (Real.rpow_pos_of_pos h1m_pos _).ne'
  have h1p : (1 + ε) ^ β ≠ 0 := (Real.rpow_pos_of_pos h1p_pos _).ne'
  have hxb : x ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have hCb : C ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hC_pos _).ne'
  have he2 : Real.exp (-(c₂ * (1 + ε) ^ β * (C ^ (-β) * x ^ β))) ≠ 0 := (Real.exp_pos _).ne'
  dsimp [K]; rw [← hexp]; field_simp [hβc, h1m, h1p, hxb, hCb, he2]; ring

/-- In the heavy-tail regime `0 < β < 1`, if `S_n` and `C * M_n` are identically distributed with
`C > 0`, then the Denisov–Foss–Korshunov comparison and the maximum-to-single tail ratio force
`P(X_0 > x) / P(X_0 > x / C) ≥ 1 / (2 * (n + 1))` for arbitrarily large `x`. -/
theorem frequently_prob_single_tail_div_scaled_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {c₂ β C : ℝ} {n : ℕ} [NeZero n]
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hc₂ : 0 < c₂) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 < C)
    (hf_tail_lim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂))
    (hn : 2 ≤ n)
    (hident : IdentDistrib (partialSum X n) (fun ω ↦ C * partialMax X n ω) P P) :
    ∃ᶠ x in atTop,
      1 / (2 * ((n : ℝ) + 1)) ≤ P.real {ω | x < X 0 ω} / P.real {ω | x / C < X 0 ω} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  obtain ⟨X', hX'_meas, hX'_ae, hX'_indep, hX'_map, hX'_ident⟩ :=
    exists_measurable_copy hindep hlaw
  have htail_pos : ∀ x : ℝ, 0 < P.real {ω | x < X' 0 ω} :=
    (prob_tail_pos_of_density (hX'_meas 0) hf_meas hf_pos hf_nonpos (hX'_map 0)).2
  have hX'_nn : ∀ᵐ ω ∂P, 0 ≤ X' 0 ω :=
    (prob_tail_pos_of_density (hX'_meas 0) hf_meas hf_pos hf_nonpos (hX'_map 0)).1.mono
      fun _ h ↦ h.le
  have hinf_exp : ∀ t > 0, ¬ Integrable (fun ω ↦ Real.exp (t * X' 0 ω)) P := fun t ht ↦
    not_integrable_exp_mul_of_sublinear_rpow hc₂ hβ0 hβ1 ht (hX'_meas 0) hf_meas hf_pos
      hf_nonpos (hX'_map 0) hf_tail_lim
  have hdfk := frequently_prob_sum_le_mul_iSup hn_pos_nat hX'_meas hX'_indep hX'_ident hX'_nn
    hinf_exp
  have hratio : Tendsto
      (fun x ↦ P.real {ω | x < ⨆ i : Fin n, X' i ω} / P.real {ω | x < X' 0 ω})
      atTop (𝓝 (n : ℝ)) :=
    tendsto_prob_iSup_tail_div_single hn_pos_nat hX'_meas hX'_indep hX'_ident
      fun x _ ↦ htail_pos x
  have hratio_quot : Tendsto
      (fun x ↦
        (P.real {ω | x < ⨆ i : Fin n, X' i ω} / P.real {ω | x < X' 0 ω}) /
          (P.real {ω | x / C < ⨆ i : Fin n, X' i ω} / P.real {ω | x / C < X' 0 ω}))
      atTop (𝓝 1) := by
    simpa only [Pi.div_def, Function.comp_def, id_eq, div_self hn_pos.ne'] using
      hratio.div (hratio.comp (tendsto_id.atTop_div_const hC)) hn_pos.ne'
  have hquot_le_two : ∀ᶠ x in atTop,
      (P.real {ω | x < ⨆ i : Fin n, X' i ω} / P.real {ω | x < X' 0 ω}) /
        (P.real {ω | x / C < ⨆ i : Fin n, X' i ω} / P.real {ω | x / C < X' 0 ω}) ≤ 2 :=
    hratio_quot.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hmax_pos : ∀ x : ℝ, 0 < P.real {ω | x < ⨆ i : Fin n, X' i ω} := fun x ↦ by
    have hsub : {ω | x < X' 0 ω} ⊆ {ω | x < ⨆ i : Fin n, X' i ω} := fun ω hω ↦
      hω.trans_le (show X' 0 ω ≤ ⨆ i : Fin n, X' i ω by
        rw [← partialMax_eq_iSup, partialMax_def]
        exact Finset.le_sup' (fun j : Fin n ↦ X' j ω) (Finset.mem_univ (0 : Fin n)))
    exact (htail_pos x).trans_le (measureReal_mono hsub (measure_ne_top P _))
  refine (hdfk.and_eventually hquot_le_two).mono fun x ⟨hx_dfk, hx_quot⟩ ↦ ?_
  have hsum_eq : P.real {ω | x < ∑ i : Fin n, X' i ω} =
      P.real {ω | x / C < ⨆ i : Fin n, X' i ω} := by
    have h1 : P.real {ω | x < ∑ i : Fin n, X' i ω} = P.real {ω | x < partialSum X n ω} := by
      rw [measureReal_gt_congr_ae (partialSum_ae_eq hX'_ae n) x]; simp only [partialSum_def]
    rw [h1, measureReal_gt_eq_of_identDistrib_mul hC hident x,
      measureReal_partialMax_gt_eq_iSup hX'_ae n (x / C)]
  rw [hsum_eq] at hx_dfk
  rw [measureReal_gt_congr_ae (hX'_ae 0) x, measureReal_gt_congr_ae (hX'_ae 0) (x / C)]
  set p1 : ℝ := P.real {ω | x < X' 0 ω}
  set p2 : ℝ := P.real {ω | x / C < X' 0 ω}
  set m1 : ℝ := P.real {ω | x < ⨆ i : Fin n, X' i ω}
  set m2 : ℝ := P.real {ω | x / C < ⨆ i : Fin n, X' i ω}
  have hp1 : 0 < p1 := htail_pos x
  have hp2 : 0 < p2 := htail_pos (x / C)
  have hm1 : 0 < m1 := hmax_pos x
  have hm2 : 0 < m2 := hmax_pos (x / C)
  have hq_pos : 0 < (m1 / p1) / (m2 / p2) := by positivity
  have hmax_ratio_ge : 1 / ((n : ℝ) + 1) ≤ m1 / m2 := by
    rw [div_le_div_iff₀ (by positivity) hm2, one_mul, mul_comm]; exact hx_dfk
  have hid : p1 / p2 = (m1 / m2) / ((m1 / p1) / (m2 / p2)) := by
    field_simp [hp1.ne', hp2.ne', hm1.ne', hm2.ne']
  rw [hid]
  calc
    1 / (2 * ((n : ℝ) + 1)) = (1 / ((n : ℝ) + 1)) / 2 := by rw [div_div, mul_comm]
    _ ≤ (m1 / m2) / 2 := div_le_div_of_nonneg_right hmax_ratio_ge zero_le_two
    _ ≤ (m1 / m2) / ((m1 / p1) / (m2 / p2)) :=
        div_le_div_of_nonneg_left (div_nonneg hm1.le hm2.le) hq_pos hx_quot

/-- Contradiction branch for `0 < β < 1`: `S_n` and `C_{α,n} * M_n` cannot be identically
distributed. -/
theorem no_identDistrib_of_beta_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {c₂ α β : ℝ} {n : ℕ} [NeZero n]
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hc₂ : 0 < c₂) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf_tail_lim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂))
    (hn : 2 ≤ n) :
    ¬ IdentDistrib (partialSum X n) (fun ω ↦ constScale α n * partialMax X n ω) P P := by
  intro hident
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hC_gt : 1 < constScale α n := one_lt_constScale hα hn
  have hC_pos : 0 < constScale α n := lt_trans zero_lt_one hC_gt
  have hfreq := frequently_prob_single_tail_div_scaled_ge hindep hlaw hf_meas hf_pos hf_nonpos
    hc₂ hβ0 hβ1 hC_pos hf_tail_lim hn hident
  have hlim := tendsto_prob_single_tail_div_scaled_zero (hlaw 0) hf_meas hf_pos hf_nonpos
    hc₂ hβ0 hC_gt hf_tail_lim
  have hev : ∀ᶠ x in atTop,
      P.real {ω | x < X 0 ω} / P.real {ω | x / constScale α n < X 0 ω} <
        1 / (2 * ((n : ℝ) + 1)) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨x, hge, hlt⟩ := (hfreq.and_eventually hev).exists
  exact not_lt_of_ge hge hlt

/-- **Main impossibility theorem**: for i.i.d. positive random variables with strictly positive
density `f` on `(0, ∞)` satisfying power-law asymptotics near `0⁺` and stretched-exponential
log-asymptotics at `+∞`, if `n ≥ 2` and `β < log n / (log n + h(α) - h(nα))`, then no constant
`C` satisfies `S_n = C * M_n` in distribution. -/
theorem no_identDistrib_partialSum_mul_partialMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {c₁ c₂ α β : ℝ} {n : ℕ} [NeZero n]
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α) (hβ : 0 < β)
    (hf_zero_lim : Tendsto (fun x ↦ f x / x ^ (α - 1)) (𝓝[>] 0) (𝓝 c₁))
    (hf_tail_lim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂))
    (hn : 2 ≤ n)
    (hbeta : β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α)))
    (C : ℝ) :
    ¬ IdentDistrib (partialSum X n) (fun ω ↦ C * partialMax X n ω) P P := by
  intro hident
  have hC : C = constScale α n := by
    have h := const_eq_of_identDistrib_partialSum_mul_partialMax hindep hlaw hf_meas hf_pos
      hf_nonpos hc₁ hα hf_zero_lim hident
    simpa only [constScale_def, one_div] using h
  subst hC
  rcases le_or_gt 1 β with hβ1 | hβ1
  · exact no_identDistrib_of_one_le_beta hindep hlaw hf_meas hf_pos hf_nonpos hc₂ hα hβ1
      hf_tail_lim hn hbeta hident
  · exact no_identDistrib_of_beta_lt_one hindep hlaw hf_meas hf_pos hf_nonpos hc₂ hα hβ hβ1
      hf_tail_lim hn hident

/-- When `0 < β ≤ 1`, the threshold inequality holds automatically for every `n ≥ 2`, so no
constant `C` satisfies `S_n = C * M_n` in distribution for any `n ≥ 2`. -/
theorem no_identDistrib_partialSum_mul_partialMax_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {c₁ c₂ α β : ℝ} {n : ℕ} [NeZero n]
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hf_zero_lim : Tendsto (fun x ↦ f x / x ^ (α - 1)) (𝓝[>] 0) (𝓝 c₁))
    (hf_tail_lim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂))
    (hn : 2 ≤ n) (C : ℝ) :
    ¬ IdentDistrib (partialSum X n) (fun ω ↦ C * partialMax X n ω) P P :=
  no_identDistrib_partialSum_mul_partialMax hindep hlaw hf_meas hf_pos hf_nonpos hc₁ hc₂ hα hβ0
    hf_zero_lim hf_tail_lim hn (beta_lt_of_le_one hα hβ1 hn) C

end MainTheorem

/-! ### 3. Generalized Gamma Specialization -/

section GeneralizedGamma

/-- For positive shape `a`, power `c`, and scale `s`, the generalized gamma density is strictly
positive on `(0, ∞)`. -/
theorem generalizedGammaPDFReal_pos {a c s x : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    (hx : 0 < x) :
    0 < TauCeti.Probability.generalizedGammaPDFReal a c s x := by
  rw [TauCeti.Probability.generalizedGammaPDFReal_of_pos ha hc.ne' hs hx, abs_of_pos hc]
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hxs : 0 < x / s := div_pos hx hs
  positivity

private lemma generalizedGammaPDFReal_eq_factor {a c s x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hs : 0 < s) (hx : 0 < x) :
    TauCeti.Probability.generalizedGammaPDFReal a c s x =
      (c / (s ^ (a * c) * Real.Gamma a)) * x ^ (a * c - 1) * Real.exp (-(x / s) ^ c) := by
  rw [TauCeti.Probability.generalizedGammaPDFReal_of_pos ha hc.ne' hs hx, abs_of_pos hc,
    Real.div_rpow hx.le hs.le]
  have hs_pow : s * s ^ (a * c - 1) = s ^ (a * c) := by
    calc
      s * s ^ (a * c - 1) = s ^ (1 : ℝ) * s ^ (a * c - 1) := by rw [Real.rpow_one]
      _ = s ^ (1 + (a * c - 1)) := (Real.rpow_add hs 1 (a * c - 1)).symm
      _ = s ^ (a * c) := by ring_nf
  have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hspow : s ^ (a * c - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  rw [← hs_pow]
  field_simp [hs.ne', hΓ, hspow]

/-- Small-argument power-law asymptotic for the generalized gamma density:
`generalizedGammaPDFReal a c s x / x ^ (a * c - 1) → c / (s ^ (a * c) * Gamma a)` as `x → 0⁺`. -/
theorem generalizedGammaPDFReal_tendsto_zero {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) :
    Tendsto (fun x ↦ TauCeti.Probability.generalizedGammaPDFReal a c s x / x ^ (a * c - 1))
      (𝓝[>] 0) (𝓝 (c / (s ^ (a * c) * Real.Gamma a))) := by
  have h1 : Tendsto (fun x : ℝ ↦ x / s) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (continuousAt_id (x := (0 : ℝ)).div_const s).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [id_eq, zero_div] using h0
  have h2 : Tendsto (fun x : ℝ ↦ (x / s) ^ c) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ y ^ c) 0 :=
      Real.continuousAt_rpow_const 0 c (Or.inr hc.le)
    simpa only [Function.comp_def, Real.zero_rpow hc.ne'] using hcont.tendsto.comp h1
  have h3 : Tendsto (fun x : ℝ ↦ (c / (s ^ (a * c) * Real.Gamma a)) * Real.exp (-(x / s) ^ c))
      (𝓝[>] 0) (𝓝 (c / (s ^ (a * c) * Real.Gamma a))) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x / s) ^ c)) (𝓝[>] 0) (𝓝 1) := by
      have hneg : Tendsto (fun x : ℝ ↦ -(x / s) ^ c) (𝓝[>] 0) (𝓝 0) := by
        simpa only [neg_zero] using h2.neg
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
    simpa only [mul_one] using hexp.const_mul (c / (s ^ (a * c) * Real.Gamma a))
  refine h3.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [generalizedGammaPDFReal_eq_factor ha hc hs hx]
  have hxpow : x ^ (a * c - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp [hxpow]

/-- Tail log-asymptotic for the generalized gamma density:
`-log (generalizedGammaPDFReal a c s x) / x ^ c → s ^ (-c)` as `x → ∞`. -/
theorem generalizedGammaPDFReal_tendsto_tail {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) :
    Tendsto (fun x ↦ -Real.log (TauCeti.Probability.generalizedGammaPDFReal a c s x) / x ^ c)
      atTop (𝓝 (s ^ (-c))) := by
  let K : ℝ := c / (s ^ (a * c) * Real.Gamma a)
  have hK_pos : 0 < K := by
    have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    positivity
  have hterm1 : Tendsto (fun x : ℝ ↦ Real.log K / x ^ c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hc)
  have hterm2 : Tendsto (fun x : ℝ ↦ (a * c - 1) * (Real.log x / x ^ c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero.const_mul
      (a * c - 1)
  have hlim :
      Tendsto (fun x : ℝ ↦ s ^ (-c) - Real.log K / x ^ c - (a * c - 1) * (Real.log x / x ^ c))
        atTop (𝓝 (s ^ (-c))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hterm1).sub hterm2
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpdf_eq :
      TauCeti.Probability.generalizedGammaPDFReal a c s x =
        K * x ^ (a * c - 1) * Real.exp (-(x / s) ^ c) :=
    generalizedGammaPDFReal_eq_factor ha hc hs hx
  have hlog :
      Real.log (TauCeti.Probability.generalizedGammaPDFReal a c s x) =
        Real.log K + (a * c - 1) * Real.log x - (x / s) ^ c := by
    rw [hpdf_eq, Real.log_mul (mul_pos hK_pos (Real.rpow_pos_of_pos hx _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx, Real.log_exp]
    ring
  have hxs_pow : (x / s) ^ c = s ^ (-c) * x ^ c := by
    rw [Real.div_rpow hx.le hs.le, Real.rpow_neg hs.le, div_eq_inv_mul]
  have hxc_ne : x ^ c ≠ 0 := (Real.rpow_pos_of_pos hx c).ne'
  rw [hlog, hxs_pow]
  field_simp [hxc_ne]
  ring

/-- Impossibility of `S_n = C * M_n` in distribution for i.i.d. generalized gamma random variables
with positive parameters `(a, c, s)` under the threshold condition on `(a * c, c, n)`. -/
theorem no_identDistrib_partialSum_mul_partialMax_of_generalizedGamma {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {a c s : ℝ} {n : ℕ} [NeZero n]
    (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.generalizedGammaMeasure a c s) P)
    (hn : 2 ≤ n)
    (hcond : c < Real.log n / (Real.log n + gammaLogSlope (a * c) - gammaLogSlope (n * (a * c))))
    (C : ℝ) :
    ¬ IdentDistrib (partialSum X n) (fun ω ↦ C * partialMax X n ω) P P := by
  have hfun : TauCeti.Probability.generalizedGammaPDF a c s =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.generalizedGammaPDFReal a c s x) :=
    funext fun x ↦ TauCeti.Probability.generalizedGammaPDF_eq_ofReal a c s x
  have hlaw' : ∀ i, HasLaw (X i)
      (volume.withDensity fun x ↦
        ENNReal.ofReal (TauCeti.Probability.generalizedGammaPDFReal a c s x)) P := fun i ↦ by
    have hi := hlaw i
    rwa [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity a c s, hfun] at hi
  have hc₁ : 0 < c / (s ^ (a * c) * Real.Gamma a) := by
    have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    positivity
  exact no_identDistrib_partialSum_mul_partialMax hindep hlaw'
    (TauCeti.Probability.measurable_generalizedGammaPDFReal a c s)
    (fun x hx ↦ generalizedGammaPDFReal_pos ha hc hs hx)
    (fun _ hx ↦ TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hx)
    hc₁ (Real.rpow_pos_of_pos hs (-c)) (mul_pos ha hc) hc
    (generalizedGammaPDFReal_tendsto_zero ha hc hs)
    (generalizedGammaPDFReal_tendsto_tail ha hc hs) hn hcond C

/-- For generalized gamma random variables with `0 < c ≤ 1` (including exponential, gamma, and
heavy-tailed Weibull distributions), `S_n` and `C * M_n` are never identically distributed for any
`n ≥ 2` and any constant `C`. -/
theorem no_identDistrib_partialSum_mul_partialMax_of_generalizedGamma_le_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {a c s : ℝ} {n : ℕ} [NeZero n]
    (ha : 0 < a) (hc0 : 0 < c) (hc1 : c ≤ 1) (hs : 0 < s)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.generalizedGammaMeasure a c s) P)
    (hn : 2 ≤ n) (C : ℝ) :
    ¬ IdentDistrib (partialSum X n) (fun ω ↦ C * partialMax X n ω) P P :=
  no_identDistrib_partialSum_mul_partialMax_of_generalizedGamma ha hc0 hs hindep hlaw hn
    (beta_lt_of_le_one (mul_pos ha hc0) hc1 hn) C

end GeneralizedGamma

/-! ### 4. Half-Normal Specialization and Disproof of the Arnold–Villaseñor Conjecture -/

section HalfNormal

/-- Explicit closed form for the scale-`s` half-normal density `chiPDFReal 1 s` on `(0, ∞)`. -/
theorem chiPDFReal_one_eq_of_pos {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    TauCeti.Probability.chiPDFReal 1 s x =
      √(2 / Real.pi) / s * Real.exp (-(x ^ 2 / (2 * s ^ 2))) := by
  rw [TauCeti.Probability.chiPDFReal_of_pos one_pos hs hx]
  have hrpow : (2 : ℝ) ^ (1 - (1 : ℝ) / 2) = √2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.sqrt_eq_rpow]
  have hexp : -(x / s) ^ 2 / 2 = -(x ^ 2 / (2 * s ^ 2)) := by
    field_simp [hs.ne']
  rw [hrpow, Real.Gamma_one_half_eq, sub_self, Real.rpow_zero, mul_one,
    ← Real.sqrt_div zero_le_two, hexp]
  ring

/-- Small-argument limit of the scale-`s` half-normal density with `α = 1`:
`chiPDFReal 1 s x / x ^ (1 - 1) → √(2 / π) / s` as `x → 0⁺`. -/
theorem chiPDFReal_one_tendsto_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x ↦ TauCeti.Probability.chiPDFReal 1 s x / x ^ ((1 : ℝ) - 1))
      (𝓝[>] 0) (𝓝 (√(2 / Real.pi) / s)) := by
  have hcont : Continuous (fun x : ℝ ↦ √(2 / Real.pi) / s * Real.exp (-(x ^ 2 / (2 * s ^ 2)))) :=
    by fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ √(2 / Real.pi) / s * Real.exp (-(x ^ 2 / (2 * s ^ 2))))
      (𝓝[>] 0) (𝓝 (√(2 / Real.pi) / s)) := by
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [sq, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] using h0
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [chiPDFReal_one_eq_of_pos hs hx, sub_self, Real.rpow_zero, div_one]

/-- Small-argument limit for the standard half-normal density: `c₁ = √(2 / π)` with `α = 1`. -/
theorem chiPDFReal_one_one_tendsto_zero :
    Tendsto (fun x ↦ TauCeti.Probability.chiPDFReal 1 1 x / x ^ ((1 : ℝ) - 1))
      (𝓝[>] 0) (𝓝 √(2 / Real.pi)) := by
  simpa only [div_one] using chiPDFReal_one_tendsto_zero one_pos

/-- Tail log-asymptotic of the scale-`s` half-normal density with `β = 2`:
`-log (chiPDFReal 1 s x) / x ^ 2 → 1 / (2 * s ^ 2)` as `x → ∞`. -/
theorem chiPDFReal_one_tendsto_tail {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x ↦ -Real.log (TauCeti.Probability.chiPDFReal 1 s x) / x ^ (2 : ℝ))
      atTop (𝓝 (1 / (2 * s ^ 2))) := by
  have hconst_pos : 0 < √(2 / Real.pi) / s := by positivity
  have hterm : Tendsto (fun x : ℝ ↦ Real.log (√(2 / Real.pi) / s) / x ^ (2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop two_pos)
  have hlim : Tendsto (fun x : ℝ ↦ 1 / (2 * s ^ 2) - Real.log (√(2 / Real.pi) / s) / x ^ (2 : ℝ))
      atTop (𝓝 (1 / (2 * s ^ 2))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hterm
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [chiPDFReal_one_eq_of_pos hs hx, Real.log_mul hconst_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by exact_mod_cast Real.rpow_two x]
  field_simp [hs.ne', hx.ne']
  ring

/-- Tail log-asymptotic for the standard half-normal density: `c₂ = 1 / 2` with `β = 2`. -/
theorem chiPDFReal_one_one_tendsto_tail :
    Tendsto (fun x ↦ -Real.log (TauCeti.Probability.chiPDFReal 1 1 x) / x ^ (2 : ℝ))
      atTop (𝓝 (1 / 2)) := by
  simpa only [one_pow, mul_one] using chiPDFReal_one_tendsto_tail one_pos

/-- For i.i.d. half-normal random variables (`chiMeasure 1 s`, `s > 0`) and any `n ≥ 3`, no constant
`C` satisfies `S_n = C * M_n` in distribution. -/
theorem no_identDistrib_partialSum_mul_partialMax_of_halfNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {s : ℝ} (hs : 0 < s) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 s) P)
    (C : ℝ) :
    ¬ IdentDistrib (partialSum X n) (fun ω ↦ C * partialMax X n ω) P P := by
  have hlaw_gg : ∀ i, HasLaw (X i)
      (TauCeti.Probability.generalizedGammaMeasure (1 / 2) 2 (√2 * s)) P := fun i ↦ by
    simpa only [TauCeti.Probability.chiMeasure_eq_generalizedGammaMeasure one_pos] using hlaw i
  have hcond :
      (2 : ℝ) < Real.log n / (Real.log n + gammaLogSlope ((1 / 2 : ℝ) * 2) -
        gammaLogSlope (n * ((1 / 2 : ℝ) * 2))) := by
    have h := (beta_lt_iff_three_le_of_one_two n).mpr hn
    simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using h
  exact no_identDistrib_partialSum_mul_partialMax_of_generalizedGamma
    (by norm_num : (0 : ℝ) < 1 / 2) two_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hs)
    hindep hlaw_gg (by omega) hcond C

/-- Equivalent formulation for `foldedNormalMeasure 0 s` (`s > 0`): for `n ≥ 3`, no constant `C`
satisfies `S_n = C * M_n` in distribution. -/
theorem no_identDistrib_partialSum_mul_partialMax_of_foldedNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {s : ℝ} (hs : 0 < s) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.foldedNormalMeasure 0 s) P)
    (C : ℝ) :
    ¬ IdentDistrib (partialSum X n) (fun ω ↦ C * partialMax X n ω) P P :=
  no_identDistrib_partialSum_mul_partialMax_of_halfNormal hs hn hindep
    (fun i ↦ by simpa only [TauCeti.Probability.foldedNormalMeasure_zero_loc] using hlaw i) C

/-- Gaussian absolute-value formulation: if `Z_i` are i.i.d. centered real Gaussians with common
nonzero variance `v`, then for `n ≥ 3` no constant `C` satisfies
`∑ |Z_i| = C * max |Z_i|` in distribution. -/
theorem no_identDistrib_partialSum_mul_partialMax_of_abs_gaussianReal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 v) P)
    (C : ℝ) :
    ¬ IdentDistrib (partialSum (fun i ω ↦ |Z i ω|) n)
        (fun ω ↦ C * partialMax (fun i ω ↦ |Z i ω|) n ω) P P := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hindep_abs : iIndepFun (fun i ω ↦ |Z i ω|) P :=
    hindep.comp (fun _ x ↦ |x|) (fun _ ↦ continuous_abs.measurable)
  have hlaw_abs : ∀ i, HasLaw (fun ω ↦ |Z i ω|) (TauCeti.Probability.chiMeasure 1 √(v : ℝ)) P :=
    fun i ↦ (hlaw i).abs_gaussianReal hv
  exact no_identDistrib_partialSum_mul_partialMax_of_halfNormal hs hn hindep_abs hlaw_abs C

/-- **Disproof of the Arnold–Villaseñor conjecture** (`chiMeasure 1 s`): for i.i.d. half-normal
random variables (`s > 0`) and every `n ≥ 3`, `S_n` and `(n!)^{1/n} * M_n` are not identically
distributed. -/
theorem disprove_AV_conjecture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {s : ℝ} (hs : 0 < s) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 s) P) :
    ¬ IdentDistrib (partialSum X n)
        (fun ω ↦ (n.factorial : ℝ) ^ ((n : ℝ)⁻¹) * partialMax X n ω) P P :=
  no_identDistrib_partialSum_mul_partialMax_of_halfNormal hs hn hindep hlaw _

/-- **Disproof of the Arnold–Villaseñor conjecture** (`foldedNormalMeasure 0 s`). -/
theorem disprove_AV_conjecture_foldedNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {s : ℝ} (hs : 0 < s) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.foldedNormalMeasure 0 s) P) :
    ¬ IdentDistrib (partialSum X n)
        (fun ω ↦ (n.factorial : ℝ) ^ ((n : ℝ)⁻¹) * partialMax X n ω) P P :=
  no_identDistrib_partialSum_mul_partialMax_of_foldedNormal hs hn hindep hlaw _

/-- **Disproof of the Arnold–Villaseñor conjecture** for `X_i = |Z_i|` where `Z_i` are i.i.d.
centered Gaussians of nonzero variance `v`. -/
theorem disprove_AV_conjecture_abs_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 v) P) :
    ¬ IdentDistrib (partialSum (fun i ω ↦ |Z i ω|) n)
        (fun ω ↦ (n.factorial : ℝ) ^ ((n : ℝ)⁻¹) *
          partialMax (fun i ω ↦ |Z i ω|) n ω) P P :=
  no_identDistrib_partialSum_mul_partialMax_of_abs_gaussianReal hv hn hindep hlaw _

end HalfNormal

/-! ### 5. Explicit Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- The coordinate projections on `Measure.infinitePi (fun _ : ℕ ↦ chiMeasure 1 1)` are mutually
independent. -/
theorem iIndepFun_eval_infinitePi_chiMeasure_one_one :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.chiMeasure 1 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_one one_pos
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

/-- Each coordinate projection on `Measure.infinitePi (fun _ : ℕ ↦ chiMeasure 1 1)` has the
standard half-normal density law `chiPDFReal 1 1`. -/
theorem hasLaw_eval_infinitePi_chiMeasure_one_one (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i)
      (volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.chiPDFReal 1 1 x))
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.chiMeasure 1 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_one one_pos
  refine HasLaw.mk (measurable_pi_apply i).aemeasurable ?_
  rw [Measure.infinitePi_map_eval, TauCeti.Probability.chiMeasure_eq_withDensity one_pos]
  congr 1; ext x; exact TauCeti.Probability.chiPDF_eq_ofReal 1 1 x

/-- Intended-domain non-vacuity witness for the standard half-normal distribution at `n = 3`:
all hypotheses of the main impossibility theorem hold simultaneously on
`Measure.infinitePi (fun _ : ℕ ↦ chiMeasure 1 1)` with `(c₁, c₂, α, β) = (√(2 / π), 1 / 2, 1, 2)`,
yielding the impossibility conclusion directly. -/
theorem nonvacuity_halfNormal_three :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.chiMeasure 1 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let f : ℝ → ℝ := TauCeti.Probability.chiPDFReal 1 1
    iIndepFun X P ∧
    (∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P) ∧
    (Measurable f ∧ (∀ x > 0, 0 < f x) ∧ (∀ x ≤ 0, f x = 0)) ∧
    Tendsto (fun x ↦ f x / x ^ ((1 : ℝ) - 1)) (𝓝[>] 0) (𝓝 √(2 / Real.pi)) ∧
    Tendsto (fun x ↦ -Real.log (f x) / x ^ (2 : ℝ)) atTop (𝓝 (1 / 2)) ∧
    ((2 : ℝ) < Real.log (3 : ℕ) /
      (Real.log (3 : ℕ) + gammaLogSlope 1 - gammaLogSlope ((3 : ℕ) * 1))) ∧
    (∀ C : ℝ, ¬ IdentDistrib (partialSum X 3) (fun ω ↦ C * partialMax X 3 ω) P P) := by
  have hindep := iIndepFun_eval_infinitePi_chiMeasure_one_one
  have hlaw := hasLaw_eval_infinitePi_chiMeasure_one_one
  have hmeas := TauCeti.Probability.measurable_chiPDFReal 1 1
  have hpos : ∀ x > 0, 0 < TauCeti.Probability.chiPDFReal 1 1 x := fun x hx ↦
    (TauCeti.Probability.chiPDFReal_pos_iff one_pos one_pos).mpr hx
  have hnonpos : ∀ x ≤ 0, TauCeti.Probability.chiPDFReal 1 1 x = 0 := fun _ hx ↦
    TauCeti.Probability.chiPDFReal_of_nonpos hx
  have hzero := chiPDFReal_one_one_tendsto_zero
  have htail := chiPDFReal_one_one_tendsto_tail
  have hbeta := (beta_lt_iff_three_le_of_one_two 3).mpr le_rfl
  exact ⟨hindep, hlaw, ⟨hmeas, hpos, hnonpos⟩, hzero, htail, hbeta, fun C ↦
    no_identDistrib_partialSum_mul_partialMax hindep hlaw hmeas hpos hnonpos
      (by positivity) (by norm_num) one_pos two_pos hzero htail (by omega) hbeta C⟩

/-- The coordinate projections on `Measure.infinitePi (fun _ : ℕ ↦ generalizedGammaMeasure a c s)`
are mutually independent for positive parameters `(a, c, s)`. -/
theorem iIndepFun_eval_infinitePi_generalizedGammaMeasure {a c s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.generalizedGammaMeasure a c s) := by
  have : IsProbabilityMeasure (TauCeti.Probability.generalizedGammaMeasure a c s) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure ha hc.ne' hs
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

/-- Each coordinate projection on `Measure.infinitePi (fun _ : ℕ ↦ generalizedGammaMeasure a c s)`
has the generalized gamma density law `generalizedGammaPDFReal a c s`. -/
theorem hasLaw_eval_infinitePi_generalizedGammaMeasure {a c s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i)
      (volume.withDensity fun x ↦
        ENNReal.ofReal (TauCeti.Probability.generalizedGammaPDFReal a c s x))
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.generalizedGammaMeasure a c s) := by
  have : IsProbabilityMeasure (TauCeti.Probability.generalizedGammaMeasure a c s) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure ha hc.ne' hs
  refine HasLaw.mk (measurable_pi_apply i).aemeasurable ?_
  rw [Measure.infinitePi_map_eval, TauCeti.Probability.generalizedGammaMeasure_eq_withDensity a c s]
  congr 1; ext x; exact TauCeti.Probability.generalizedGammaPDF_eq_ofReal a c s x

/-- Intended-domain non-vacuity witness for the generalized gamma family on
`Measure.infinitePi (fun _ : ℕ ↦ generalizedGammaMeasure a c s)`: all hypotheses of the main
impossibility theorem hold simultaneously, yielding the impossibility conclusion directly. -/
theorem nonvacuity_generalizedGamma {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hcond : c < Real.log n / (Real.log n + gammaLogSlope (a * c) - gammaLogSlope (n * (a * c)))) :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.generalizedGammaMeasure a c s
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let f : ℝ → ℝ := TauCeti.Probability.generalizedGammaPDFReal a c s
    iIndepFun X P ∧
    (∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P) ∧
    (Measurable f ∧ (∀ x > 0, 0 < f x) ∧ (∀ x ≤ 0, f x = 0)) ∧
    Tendsto (fun x ↦ f x / x ^ (a * c - 1)) (𝓝[>] 0) (𝓝 (c / (s ^ (a * c) * Real.Gamma a))) ∧
    Tendsto (fun x ↦ -Real.log (f x) / x ^ c) atTop (𝓝 (s ^ (-c))) ∧
    (∀ C : ℝ, ¬ IdentDistrib (partialSum X n) (fun ω ↦ C * partialMax X n ω) P P) := by
  have hindep := iIndepFun_eval_infinitePi_generalizedGammaMeasure ha hc hs
  have hlaw := hasLaw_eval_infinitePi_generalizedGammaMeasure ha hc hs
  have hmeas := TauCeti.Probability.measurable_generalizedGammaPDFReal a c s
  have hpos : ∀ x > 0, 0 < TauCeti.Probability.generalizedGammaPDFReal a c s x :=
    fun x hx ↦ generalizedGammaPDFReal_pos ha hc hs hx
  have hnonpos : ∀ x ≤ 0, TauCeti.Probability.generalizedGammaPDFReal a c s x = 0 :=
    fun _ hx ↦ TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hx
  have hzero := generalizedGammaPDFReal_tendsto_zero ha hc hs
  have htail := generalizedGammaPDFReal_tendsto_tail ha hc hs
  have hc₁ : 0 < c / (s ^ (a * c) * Real.Gamma a) := by
    have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    positivity
  exact ⟨hindep, hlaw, ⟨hmeas, hpos, hnonpos⟩, hzero, htail, fun C ↦
    no_identDistrib_partialSum_mul_partialMax hindep hlaw hmeas hpos hnonpos hc₁
      (Real.rpow_pos_of_pos hs (-c)) (mul_pos ha hc) hc hzero htail hn hcond C⟩

/-- Intended-domain non-vacuity witness in the heavy-tail (`0 < β < 1`) regime: a stretched
Weibull / generalized gamma law with `(a, c, s) = (1, 1 / 2, 1)` at `n = 2`, giving
`(c₁, c₂, α, β) = (1 / 2, 1, 1 / 2, 1 / 2)`. -/
theorem nonvacuity_subexponential_weibull_two :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.generalizedGammaMeasure 1 (1 / 2) 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let f : ℝ → ℝ := TauCeti.Probability.generalizedGammaPDFReal 1 (1 / 2) 1
    iIndepFun X P ∧
    (∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P) ∧
    Tendsto (fun x ↦ f x / x ^ ((1 / 2 : ℝ) - 1)) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun x ↦ -Real.log (f x) / x ^ (1 / 2 : ℝ)) atTop (𝓝 1) ∧
    (∀ C : ℝ, ¬ IdentDistrib (partialSum X 2) (fun ω ↦ C * partialMax X 2 ω) P P) := by
  obtain ⟨hindep, hlaw, _, hzero, htail, hno⟩ :=
    nonvacuity_generalizedGamma one_pos (by norm_num : (0 : ℝ) < 1 / 2) one_pos (n := 2) le_rfl
      (beta_lt_of_le_one (by norm_num) (by norm_num) le_rfl)
  simp only [one_mul, Real.one_rpow, Real.Gamma_one, mul_one, div_one] at hzero htail
  exact ⟨hindep, hlaw, hzero, htail, hno⟩

end NonVacuity

end Papers.arxiv_2604_10395
