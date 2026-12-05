module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2603_28853.ClassicalMeasures
public import Papers.arxiv_2603_28853.ClassicalMoments
public import Papers.arxiv_2603_28853.CoherentStates
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.GFF
public import Papers.arxiv_2603_28853.IsotropyTypes
public import Papers.arxiv_2603_28853.RateFunctions
public import Papers.arxiv_2603_28853.SelfDualMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Generalized Free Field (GFF) Heavy Limits: Fixed-$L$ and Fixed-$\Delta_\phi$

Formalizes the fixed-$L$ ($\Delta_\phi \to \infty$) and fixed-$\Delta_\phi$ ($L \to \infty$)
heavy limits of the GFF correlator $\widehat{\mathcal{G}}_L$ in Section 4.1 (`\label{GFF example}`)
of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms, together with the
counterexample for the truncated fixed-$\Delta_\phi$ rate function (`main.tex:1411-1425`).

## Source correspondence
- `\label{GFF example}`, `\label{classicalmeasuresGFF}` (Sec. 4.1, `main.tex:1356-1425`):
  `nuGFFFixedL`, `isClassicalMeasure_nuGFFFixedL`, `isPurelyClassicalMeasureOfType_nuGFFFixedL`,
  `gffFixedLHeavying`, `gffFixedL_charFun_tendsto`, `gffFixedL_rescaledMeasure_tendsto`,
  `gffFixedL_coherentStateRateFn`, `gffFixedL_dynFreeEnergyRegX_tendsto`,
  `gffExactSigma`, `gffExactRateFn`, `gffCohStateApprox`, `gffCohRateFn`,
  `gffCohStateApprox_rate_tendsto`, `gffFixedDeltaPhiHeavying`, `gffExactSelfDual_rate_tendsto`,
  `gffExact_dynFreeEnergyRegX_tendsto`, `gffCrossingCorrelator_rescaledMeasure_tail_le`,
  `tendsto_nuZero_of_tail_tendsto`, `gffFixedDeltaPhi_rescaledMeasure_tendsto`.

## Formalization notes
- Section 4.1 (`main.tex:1354, 1409-1425`): the paper drops the $j \ge 1$ terms in
  `cohstateGFF` when evaluating the fixed-$\Delta_\phi$, $L \to \infty$ rate function
  (`gffCohRateFn`) and self-dual free energy density $\log(4)/\Delta_\phi$, whereas the exact
  GFF correlator converges to `gffExactRateFn Δφ` and `gffExactSigma Δφ` with strictly smaller
  rate at `(1, 1)` and strictly larger self-dual density
  (`gffExactRateFn_paper_truncation_counterexample`).
-/

public section

namespace Papers.arxiv_2603_28853

open BoundedContinuousFunction Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal NNReal

/-! ### 1. Fixed-$L$ ($\Delta_\phi \to \infty$) limit: Purely Type 1 measure and rate function -/

private lemma sum_range_choose_sq_real (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 = (Nat.centralBinom L : ℝ) := by
  exact_mod_cast (Nat.sum_range_choose_sq L).trans (Nat.centralBinom_eq_two_mul_choose L).symm

/-- Unbundled diagonal discrete measure $\nu^{(L)}$ (`\label{classicalmeasuresGFF}`). -/
noncomputable def nuGFFFixedLMeasure (L : ℕ) : Measure R2 := Measure.sum fun k : Fin (L + 1) ↦
  ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ * (L.choose k : ℝ) ^ 2) •
    Measure.dirac (vec2 (√2 * (k : ℝ) / L) (√2 * (k : ℝ) / L))

private lemma nuGFFFixedLMeasure_apply (L : ℕ) {s : Set R2} (hs : MeasurableSet s) :
    nuGFFFixedLMeasure L s = ∑ k ∈ Finset.range (L + 1), ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹
      * (L.choose k : ℝ) ^ 2) * s.indicator 1 (vec2 (√2 * (k : ℝ) / L) (√2 * (k : ℝ) / L)) := by
  rw [nuGFFFixedLMeasure, Measure.sum_apply _ hs, tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦
    (ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ * (L.choose k : ℝ) ^ 2) • Measure.dirac (vec2
      (√2 * (k : ℝ) / L) (√2 * (k : ℝ) / L))) s) (L + 1)]; simp [Measure.dirac_apply' _ hs]

private lemma isProbabilityMeasure_nuGFFFixedLMeasure (L : ℕ) :
    IsProbabilityMeasure (nuGFFFixedLMeasure L) := ⟨by
  rw [nuGFFFixedLMeasure_apply L MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum,
    sum_range_choose_sq_real, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero L)),
    ENNReal.ofReal_one]⟩

/-- Fixed-$L$ classical limit probability measure $\nu^{(L)}$ on $\mathbb{R}^2$. -/
noncomputable def nuGFFFixedL (L : ℕ) : ProbabilityMeasure R2 :=
  ⟨nuGFFFixedLMeasure L, isProbabilityMeasure_nuGFFFixedLMeasure L⟩

theorem nuGFFFixedL_toMeasure (L : ℕ) :
    (nuGFFFixedL L : Measure R2) = nuGFFFixedLMeasure L := by rfl

private lemma gffFixedL_pt_mem_classicalSquare {L : ℕ} (hL : 1 ≤ L) {k : ℕ} (hk : k ≤ L) :
    vec2 (√2 * (k : ℝ) / L) (√2 * (k : ℝ) / L) ∈ ClassicalSquare := by
  have hle : √2 * (k : ℝ) / L ≤ √2 := (div_le_iff₀ (Nat.cast_pos.mpr hL)).mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (Real.sqrt_nonneg 2))
  rw [mem_classicalSquare_iff, vec2_zero, vec2_one]
  exact ⟨⟨by positivity, hle⟩, ⟨by positivity, hle⟩⟩

theorem isClassicalMeasure_nuGFFFixedL (L : ℕ) (hL : 1 ≤ L) :
    IsClassicalMeasure (nuGFFFixedL L) := by
  classical
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [isClassicalMeasure_iff, nuGFFFixedL_toMeasure]; refine ⟨?_, ?_, ?_⟩
  · rw [nuGFFFixedLMeasure_apply L measurableSet_classicalSquare.compl]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [indicator_of_notMem (notMem_compl_iff.mpr
      (gffFixedL_pt_mem_classicalSquare hL (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))),
      mul_zero]
  · ext s hs; rw [Measure.map_apply measurable_reflR hs, nuGFFFixedLMeasure_apply L
      (hs.preimage measurable_reflR), nuGFFFixedLMeasure_apply L hs,
      ← Finset.sum_range_reflect _ (L + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : √2 - √2 * ((L - k : ℕ) : ℝ) / L = √2 * (k : ℝ) / L := by
      rw [Nat.cast_sub hkL, mul_sub, sub_div, mul_div_cancel_right₀ _ hLpos.ne']; ring
    rw [show L + 1 - 1 - k = L - k by omega, Nat.choose_symm hkL]; congr 1
    simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply, reflR_vec2, hsub]
  · ext s hs; rw [Measure.map_apply measurable_chiralSwap hs, nuGFFFixedLMeasure_apply L
      (hs.preimage measurable_chiralSwap), nuGFFFixedLMeasure_apply L hs]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (by simp [Set.indicator_apply])

/-- For every $L \ge 1$, $\nu^{(L)}$ is Purely Type 1 (`main.tex:1393`). -/
theorem isPurelyClassicalMeasureOfType_nuGFFFixedL (L : ℕ) (hL : 1 ≤ L) :
    IsPurelyClassicalMeasureOfType (nuGFFFixedL L) .type1 := by
  rw [isPurelyClassicalMeasureOfType_iff, isClassicalMeasureOfType_iff]
  refine ⟨⟨isClassicalMeasure_nuGFFFixedL L hL, ?_⟩, fun s hs hst ↦ ?_⟩
  · rw [nuGFFFixedL_toMeasure,
      nuGFFFixedLMeasure_apply L (isClosed_fixedSetKleinFour _).measurableSet.compl]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [indicator_of_notMem (notMem_compl_iff.mpr <| by
      rw [ClassicalMeasureType.subgroup_type1, fixedSetKleinFour_zpowers_chiral]
      exact ⟨gffFixedL_pt_mem_classicalSquare hL (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        by simp⟩), mul_zero]
  · rw [isClassicalMeasureOfType_iff] at hst; cases s
    · have hmem : vec2 0 0 ∈ (fixedSetKleinFour ⊤)ᶜ := fun h ↦ by
        rw [fixedSetKleinFour_top, mem_singleton_iff] at h
        have h0 := congrArg (fun p : R2 ↦ p 0) h; simp at h0; linarith [Real.sqrt_pos.mpr two_pos]
      have hpos : 0 < (nuGFFFixedL L : Measure R2) (fixedSetKleinFour ⊤)ᶜ := by
        rw [nuGFFFixedL_toMeasure,
          nuGFFFixedLMeasure_apply L (isClosed_fixedSetKleinFour ⊤).measurableSet.compl]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le)
          (Finset.mem_range.mpr (Nat.succ_pos L)))
        simp only [Nat.cast_zero, mul_zero, zero_div, Nat.choose_zero_right, Nat.cast_one, one_pow,
          mul_one, indicator_of_mem hmem, Pi.one_apply]
        exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.centralBinom_pos L)))
      exact hpos.ne' (by simpa [ClassicalMeasureType.subgroup_type0] using hst.2)
    · exact absurd hs (lt_irrefl _)
    · rw [ClassicalMeasureType.subgroup_type1, ClassicalMeasureType.subgroup_type2] at hs
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hs.le (Subgroup.mem_zpowers _))
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, zpow_mul, zpow_ofNat, kleinFour_sq, one_zpow] at hn; cases hn
      · rw [zpow_add, zpow_mul, zpow_ofNat, kleinFour_sq, one_zpow, one_mul, zpow_one] at hn
        cases hn
    · rw [ClassicalMeasureType.subgroup_type3] at hs; exact absurd hs (not_lt_of_ge bot_le)

theorem integral_nuGFFFixedL (L : ℕ) {f : R2 → ℝ} (hf : Continuous f) :
    (∫ η : R2, f η ∂(nuGFFFixedL L : Measure R2)) =
      (Nat.centralBinom L : ℝ)⁻¹ * ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 *
        f (vec2 (√2 * (k : ℝ) / L) (√2 * (k : ℝ) / L)) := by
  rw [nuGFFFixedL_toMeasure, nuGFFFixedLMeasure, integral_sum_measure
    (MeasureTheory.integrable_sum_measure (fun _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
        (hasSum_fintype _).summable),
    tsum_fintype, Finset.mul_sum]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity :
    0 ≤ (Nat.centralBinom L : ℝ)⁻¹ * (L.choose _ : ℝ) ^ 2),
    integral_dirac' _ _ hf.stronglyMeasurable, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact congrArg ((Nat.centralBinom L : ℝ)⁻¹ * ·) (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (L.choose k : ℝ) ^ 2 * f (vec2 (√2 * (k : ℝ) / L) (√2 * (k : ℝ) / L))) (L + 1))

theorem charFunClassical_nuGFFFixedL (L : ℕ) (t : R2) : charFunClassical (nuGFFFixedL L) t =
    (Nat.centralBinom L : ℂ)⁻¹ * ∑ k ∈ Finset.range (L + 1), (L.choose k : ℂ) ^ 2 *
      exp (I * ((2 * π * (√2 * (k : ℝ) / L) * (t 0 + t 1) : ℝ) : ℂ)) := by
  have hcont : Continuous (fun η : R2 ↦ exp (I * (2 * π * ⟪t, η⟫_ℝ))) := by fun_prop
  rw [charFunClassical_def, nuGFFFixedL_toMeasure, nuGFFFixedLMeasure, integral_sum_measure
    (MeasureTheory.integrable_sum_measure (fun _ ↦ (integrable_dirac eNorm_lt_top).smul_measure
      ENNReal.ofReal_ne_top) (hasSum_fintype _).summable), tsum_fintype, Finset.mul_sum]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity :
    0 ≤ (Nat.centralBinom L : ℝ)⁻¹ * (L.choose _ : ℝ) ^ 2),
    integral_dirac' _ _ hcont.stronglyMeasurable, Algebra.smul_def, coe_algebraMap]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (((Nat.centralBinom L : ℝ)⁻¹ * (L.choose k : ℝ) ^ 2 :
    ℝ) : ℂ) * exp (I * (2 * π * ⟪t, vec2 (√2 * (k : ℝ) / L) (√2 * (k : ℝ) / L)⟫_ℝ))) (L + 1)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [r2_inner_eq, vec2_zero, vec2_one]; push_cast; ring_nf

/-- Heavying sequence at fixed $L \ge 1$ with $\Delta_\phi = n + 1 \to \infty$. -/
@[expose] noncomputable def gffFixedLHeavying (L : ℕ) (hL : 1 ≤ L) : HeavyingSequence where
  dim n := (L : ℝ) * ((n + 1 : ℕ) : ℝ)
  dim_mono _ _ h :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_succ h)) (Nat.cast_nonneg L)
  dim_tendsto := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
    (Nat.cast_pos.mpr hL)
  corr n := gffCrossingCorrelator L hL ((n + 1 : ℕ) : ℝ) (by positivity)

@[simp] theorem gffFixedLHeavying_dim (L : ℕ) (hL : 1 ≤ L) (n : ℕ) :
    (gffFixedLHeavying L hL).dim n = (L : ℝ) * ((n + 1 : ℕ) : ℝ) := by rfl

@[simp] theorem gffFixedLHeavying_corr (L : ℕ) (hL : 1 ≤ L) (n : ℕ) :
    (gffFixedLHeavying L hL).corr n =
      gffCrossingCorrelator L hL ((n + 1 : ℕ) : ℝ) (by positivity) := by rfl

private lemma tendsto_gffCorrelator_selfDual_fixedL (L : ℕ) :
    Tendsto (fun n : ℕ ↦ gffCorrelator L ((n + 1 : ℕ) : ℝ) (1 / 4) (1 / 4))
      atTop (𝓝 (Nat.centralBinom L : ℝ)) := by
  simp_rw [gffCorrelator_def]
  rw [← sum_range_choose_sq_real L]; refine tendsto_finsetSum _ fun k _ ↦ ?_
  have hinner : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 *
      (1 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (j : ℝ))) atTop (𝓝 1) := by
    simp_rw [fun n ↦ Finset.sum_range_succ' (fun j ↦ (k.choose j : ℝ) ^ 2 *
      (1 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (j : ℝ))) k, Nat.cast_zero, mul_zero,
      Real.rpow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul]
    have hrest : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) ^ 2 *
        (1 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hterm (j : ℕ) (_ : j ∈ Finset.range k) : Tendsto (fun n : ℕ ↦
          (k.choose (j + 1) : ℝ) ^ 2 *
            (1 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by positivity : (0 : ℝ) ≤ (1 / 4) ^ (j + 1))
          (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero j))).comp
          (tendsto_add_atTop_nat 1)
        simpa only [mul_zero] using (hpow.const_mul ((k.choose (j + 1) : ℝ) ^ 2)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; congr 1
          rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, mul_comm]
      exact (tendsto_finsetSum (Finset.range k) hterm).trans_eq (by simp)
    simpa only [zero_add] using hrest.add tendsto_const_nhds
  simpa only [div_self (by norm_num : (1 / 4 : ℝ) ≠ 0), Real.one_rpow, mul_one] using
    hinner.const_mul ((L.choose k : ℝ) ^ 2)

/-- Pointwise characteristic-function convergence at fixed $L \ge 1$ as $\Delta_\phi \to \infty$. -/
theorem gffFixedL_charFun_tendsto (L : ℕ) (hL : 1 ≤ L) (t : R2) :
    Tendsto (fun n ↦ ((gffFixedLHeavying L hL).corr n).charFunRescaled t)
      atTop (𝓝 (charFunClassical (nuGFFFixedL L) t)) := by
  rw [charFunClassical_nuGFFFixedL]; let s : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  have hs : Tendsto s atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let φ (a : ℝ) (n : ℕ) : ℝ := (2 * π * a / L) / s n
  let T (k j n : ℕ) : ℂ := ((k.choose j : ℂ) ^ 2) * ((gffChiPhase (((k - j : ℕ) : ℝ) * s n)
    (φ (t 0) n) * gffChiPhase (((k - j : ℕ) : ℝ) * s n) (φ (t 1) n)) *
    (gffZPhase ((j : ℝ) * s n) (φ (t 0) n) * gffZPhase ((j : ℝ) * s n) (φ (t 1) n)))
  have hden := (continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_gffCorrelator_selfDual_fixedL L)).inv₀
    (Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero L))
  have hφ0 : ∀ᶠ n : ℕ in atTop, |φ (t 0) n| ≤ 1 := ((((tendsto_inv_atTop_zero.comp hs).const_mul
    (2 * π * t 0 / L)).abs).congr fun n ↦ by simp [φ, div_eq_mul_inv]).eventually
    (ge_mem_nhds (by simp))
  have hnum : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℂ) ^ 2) *
      ∑ j ∈ Finset.range (k + 1), T k j n) atTop (𝓝 (∑ k ∈ Finset.range (L + 1),
        (L.choose k : ℂ) ^ 2 *
          exp (I * ((2 * π * (√2 * (k : ℝ) / L) * (t 0 + t 1) : ℝ) : ℂ)))) := by
    refine tendsto_finsetSum _ fun k _ ↦ Tendsto.const_mul _ ?_
    simp_rw [fun n ↦ Finset.sum_range_succ' (fun j ↦ T k j n) k]
    have hj0 : Tendsto (fun n ↦ T k 0 n) atTop (𝓝 (exp (I * ((2 * π * (√2 * (k : ℝ) / L) *
        (t 0 + t 1) : ℝ) : ℂ)))) := by
      have hm := (tendsto_gffChiPhase_mul_div (k : ℝ) (2 * π * t 0 / L) hs).mul
        (tendsto_gffChiPhase_mul_div (k : ℝ) (2 * π * t 1 / L) hs); rw [← exp_add] at hm
      exact (hm.congr fun n ↦ by simp [T, φ]).trans_eq (by congr 2; push_cast; ring)
    have hrest : Tendsto (fun n ↦ ∑ j ∈ Finset.range k, T k (j + 1) n) atTop (𝓝 0) := by
      have hterm (j : ℕ) (_ : j ∈ Finset.range k) :
          Tendsto (fun n ↦ T k (j + 1) n) atTop (𝓝 0) := by
        dsimp only [T]
        have hprod : Tendsto (fun n ↦
            gffChiPhase (((k - (j + 1) : ℕ) : ℝ) * s n) (φ (t 0) n) *
              gffChiPhase (((k - (j + 1) : ℕ) : ℝ) * s n) (φ (t 1) n) *
            (gffZPhase (((j + 1 : ℕ) : ℝ) * s n) (φ (t 0) n) *
              gffZPhase (((j + 1 : ℕ) : ℝ) * s n) (φ (t 1) n))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (tendsto_add_atTop_nat 1) : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ (n + 1)) atTop
                (𝓝 0))
          filter_upwards [hφ0] with n h0
          have hpow : (2 / 3 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * s n) ≤ (2 / 3 : ℝ) ^ (n + 1) := by
            rw [← Real.rpow_natCast (2 / 3 : ℝ) (n + 1)]
            exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos j))
          rw [norm_mul, norm_mul, norm_mul]
          exact (mul_le_mul (mul_le_mul (norm_gffChiPhase_le_one (by positivity) _)
            (norm_gffChiPhase_le_one (by positivity) _) (norm_nonneg _) zero_le_one)
            (mul_le_mul (norm_gffZPhase_le_two_thirds (by positivity) h0)
              (norm_gffZPhase_le_one (by positivity) _) (norm_nonneg _) (by positivity))
            (by positivity) (by norm_num)).trans (by simpa using hpow)
        simpa only [mul_zero] using hprod.const_mul ((k.choose (j + 1) : ℂ) ^ 2)
      exact (tendsto_finsetSum (Finset.range k) hterm).trans_eq (by simp)
    simpa only [zero_add] using hrest.add hj0
  refine (hden.mul hnum).congr fun n ↦ ?_
  change _ = (gffCrossingCorrelator L hL ((n + 1 : ℕ) : ℝ) (by positivity)).charFunRescaled t
  rw [gffCrossingCorrelator_charFunRescaled L hL (by positivity) t]
  simp only [T, φ, s, div_div, Function.comp_apply]

/-- Weak convergence of the fixed-$L$ rescaled GFF OPE measures to $\nu^{(L)}$ as
$\Delta_\phi \to \infty$ via Lévy's continuity theorem. -/
theorem gffFixedL_rescaledMeasure_tendsto (L : ℕ) (hL : 1 ≤ L) : Tendsto (fun n ↦
    ((gffFixedLHeavying L hL).corr n).rescaledMeasure) atTop (𝓝 (nuGFFFixedL L)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]; intro u
  have hpi : 2 * π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have ht := gffFixedL_charFun_tendsto L hL ((2 * π)⁻¹ • u)
  rw [charFunClassical_eq_charFun, smul_smul, mul_inv_cancel₀ hpi, one_smul] at ht
  exact ht.congr' (Eventually.of_forall fun n ↦ by
    rw [CrossingCorrelator.charFunRescaled_eq_charFun, smul_smul, mul_inv_cancel₀ hpi, one_smul])

/-- Exact coherent-state rate function $\tilde{\lambda}_{\nu^{(L)}}(\boldsymbol{x}) =
\max(0, x_0 + x_1)$ for every $L \ge 1$ (`main.tex:1397`). -/
theorem gffFixedL_coherentStateRateFn (L : ℕ) (hL : 1 ≤ L) (x : R2) :
    coherentStateRateFn (nuGFFFixedL L) x = max 0 (x 0 + x 1) := by
  rw [(isClassicalMeasure_nuGFFFixedL L hL).coherentStateRateFn_eq_supportFunction,
    ProbabilityTheory.supportFunction_apply]
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hmem_supp (k : Fin (L + 1)) :
      vec2 (√2 * (k : ℝ) / L) (√2 * (k : ℝ) / L) ∈ (nuGFFFixedL L : Measure R2).support := by
    rw [Measure.support_eq_forall_isOpen]; intro U hmem hU
    rw [nuGFFFixedL_toMeasure, nuGFFFixedLMeasure, Measure.sum_apply _ hU.measurableSet]
    refine lt_of_lt_of_le ?_ (le_tsum _ k)
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hU.measurableSet,
      indicator_of_mem hmem, Pi.one_apply, mul_one]
    exact ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.centralBinom_pos L)))
      (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2)))))
  have h0_supp : vec2 0 0 ∈ (nuGFFFixedL L : Measure R2).support := by simpa using hmem_supp 0
  have hL_supp : vec2 (√2) (√2) ∈ (nuGFFFixedL L : Measure R2).support := by
    simpa [mul_div_cancel_right₀ _ hLpos.ne'] using hmem_supp ⟨L, Nat.lt_succ_self L⟩
  have hsub : (nuGFFFixedL L : Measure R2).support ⊆ fixedSetKleinFour
      ClassicalMeasureType.type1.subgroup := Measure.support_subset_of_isClosed
    (isClosed_fixedSetKleinFour _) (mem_ae_iff.mpr (isClassicalMeasureOfType_iff.mp
      (isPurelyClassicalMeasureOfType_iff.mp
        (isPurelyClassicalMeasureOfType_nuGFFFixedL L hL)).1).2)
  have hle : ∀ b ∈ (fun η : R2 ↦ ⟪(√2)⁻¹ • x, η⟫_ℝ) '' (nuGFFFixedL L : Measure R2).support,
      b ≤ max 0 (x 0 + x 1) := by
    rintro _ ⟨η, hη, rfl⟩; have h1 := hsub hη
    rw [ClassicalMeasureType.subgroup_type1, fixedSetKleinFour_zpowers_chiral] at h1
    have hsq := mem_classicalSquare_iff.mp h1.1
    dsimp only
    rw [inner_smul_left, r2_inner_eq, ← h1.2, RCLike.conj_to_real]
    have hu : η 0 / √2 ∈ Icc 0 1 := ⟨div_nonneg hsq.1.1 (Real.sqrt_nonneg 2),
      (div_le_one (Real.sqrt_pos.mpr two_pos)).mpr hsq.1.2⟩
    rw [show (√2)⁻¹ * (x 0 * η 0 + x 1 * η 0) = (η 0 / √2) * (x 0 + x 1) by ring]
    rcases le_total 0 (x 0 + x 1) with hx | hx
    · exact (mul_le_of_le_one_left hx hu.2).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos hu.1 hx).trans (le_max_left _ _)
  have hbdd : BddAbove ((fun η : R2 ↦ ⟪(√2)⁻¹ • x, η⟫_ℝ) '' (nuGFFFixedL L : Measure R2).support) :=
    ⟨max 0 (x 0 + x 1), hle⟩
  refine le_antisymm (csSup_le ⟨_, vec2 0 0, h0_supp, rfl⟩ hle) (max_le (le_csSup hbdd
    ⟨vec2 0 0, h0_supp, by simp⟩) (le_csSup hbdd ⟨vec2 (√2) (√2), hL_supp, by
      simp [inner_smul_left, r2_inner_eq]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']⟩))

private lemma abs_inv_log_sub_le {Δ a y B C : ℝ} (hΔ : 0 < Δ) (hy : 0 < y) (hB : 0 < B)
    (hC : 1 ≤ C) (hlo : B ^ a / C ≤ y) (hhi : y ≤ C * B ^ a) :
    |Δ⁻¹ * Real.log y - (a / Δ) * Real.log B| ≤ Real.log C / Δ := by
  have hl1 := (Real.log_le_log (by positivity) hlo).trans_eq'
    (by rw [Real.log_div (by positivity) (by linarith), Real.log_rpow hB])
  have hl2 := (Real.log_le_log hy hhi).trans_eq
    (by rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hB])
  have h1 := mul_le_mul_of_nonneg_left hl1 (inv_nonneg.mpr hΔ.le)
  have h2 := mul_le_mul_of_nonneg_left hl2 (inv_nonneg.mpr hΔ.le)
  rw [abs_le, div_eq_mul_inv a Δ, div_eq_mul_inv (Real.log C) Δ]; constructor <;> linarith

private lemma tendsto_dynFreeEnergyRegX_of_bound (H : HeavyingSequence) (g : C(R2, ℝ))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hle : ∀ n x, |(H.corr n).dynFreeEnergy x - g x| ≤ b n) :
    Tendsto ((dynFreeEnergyRegX H.dim).regulatedSeq H.corr) atTop (𝓝 g) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K _ ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn x _
  rw [Real.dist_eq, Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk,
    abs_sub_comm]; exact (hle n x).trans_lt hn

/-! ### 2. Exact fixed-$\Delta_\phi$ rate function, fixed-$L$ rate limit, Erratum #4, and Type 0 -/

/-- Exact fixed-$\Delta_\phi$ self-dual free energy density
$\sigma_{\mathrm{GFF}}(\Delta_\phi) = \frac{2}{\Delta_\phi} \log(2 + 2^{-\Delta_\phi})$
(Erratum #4). -/
noncomputable def gffExactSigma (Δφ : ℝ) : ℝ := (2 / Δφ) * Real.log (2 + (2 : ℝ) ^ (-Δφ))

theorem gffExactSigma_def (Δφ : ℝ) :
    gffExactSigma Δφ = (2 / Δφ) * Real.log (2 + (2 : ℝ) ^ (-Δφ)) := by rfl

/-- Exact fixed-$\Delta_\phi$ dynamical free energy rate function
$\lambda_{\mathrm{GFF}}^{\Delta}(\boldsymbol{x})$ (Erratum #4). -/
noncomputable def gffExactRateFn (Δφ : ℝ) (x : R2) : ℝ := (2 / Δφ) * Real.log
  ((1 + (zOfX (x 0) * zOfX (x 1)) ^ (Δφ / 2) + Real.exp (Δφ * (x 0 + x 1) / 2)) /
    (2 + (2 : ℝ) ^ (-Δφ)))

theorem gffExactRateFn_def (Δφ : ℝ) (x : R2) : gffExactRateFn Δφ x = (2 / Δφ) * Real.log
    ((1 + (zOfX (x 0) * zOfX (x 1)) ^ (Δφ / 2) + Real.exp (Δφ * (x 0 + x 1) / 2)) /
      (2 + (2 : ℝ) ^ (-Δφ))) := by rfl

private lemma gffExactQ_pos (Δφ a b : ℝ) : 0 < (1 + (zOfX a * zOfX b) ^ (Δφ / 2) +
    Real.exp (Δφ * (a + b) / 2)) / (2 + (2 : ℝ) ^ (-Δφ)) := by
  have := zOfX_pos a; have := zOfX_pos b; positivity

@[simp] theorem gffExactRateFn_zero (Δφ : ℝ) : gffExactRateFn Δφ 0 = 0 := by
  have h14 : (1 / 2 * (1 / 2 : ℝ)) ^ (Δφ / 2) = (2 : ℝ) ^ (-Δφ) := by
    rw [show (1 / 2 * (1 / 2 : ℝ)) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hne : 2 + (2 : ℝ) ^ (-Δφ) ≠ 0 := by positivity
  rw [gffExactRateFn_def]
  simp only [PiLp.zero_apply, add_zero, mul_zero, zero_div, Real.exp_zero, zOfX_zero, one_div]
  rw [show (2⁻¹ : ℝ) * 2⁻¹ = 1 / 2 * (1 / 2 : ℝ) by norm_num, h14,
    show 1 + (2 : ℝ) ^ (-Δφ) + 1 = 2 + (2 : ℝ) ^ (-Δφ) by ring, div_self hne, Real.log_one,
    mul_zero]

theorem continuous_gffExactRateFn (Δφ : ℝ) : Continuous (gffExactRateFn Δφ) := by
  have hz : Continuous zOfX := (funext zOfX_apply).symm ▸ Real.continuous_exp.div
    (continuous_const.add Real.continuous_exp) fun t ↦ (add_pos one_pos (Real.exp_pos t)).ne'
  have hc (i : Fin 2) : Continuous (fun x : R2 ↦ x i) := PiLp.continuous_apply 2 _ i
  exact ((((continuous_const.add (((hz.comp (hc 0)).mul (hz.comp (hc 1))).rpow_const fun _ ↦
    Or.inl (mul_pos (zOfX_pos _) (zOfX_pos _)).ne')).add (Real.continuous_exp.comp
    ((((hc 0).add (hc 1)).const_mul Δφ).div_const 2))).div_const _).log
    fun x ↦ (gffExactQ_pos Δφ (x 0) (x 1)).ne').const_mul (2 / Δφ)

/-- Explicit non-asymptotic uniform rate error bound for fixed $\Delta_\phi > 0$ and $L \ge 1$. -/
theorem abs_gffCrossingCorrelator_dynFreeEnergy_sub_exact_le (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ}
    (hΔφ : 0 < Δφ) (x : R2) : |(gffCrossingCorrelator L hL Δφ hΔφ).dynFreeEnergy x -
      gffExactRateFn Δφ x| ≤ 2 * Real.log (L + 1 : ℝ) / ((L : ℝ) * Δφ) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨hlo, hhi⟩ := gffCrossingCorrelator_evalX_bounds L hL hΔφ x
  have hlo' : ((1 + (zOfX (x 0) * zOfX (x 1)) ^ (Δφ / 2) + Real.exp (Δφ * (x 0 + x 1) / 2)) /
      (2 + (2 : ℝ) ^ (-Δφ))) ^ ((2 * L : ℕ) : ℝ) / ((L + 1 : ℝ) ^ 2) ≤
      (gffCrossingCorrelator L hL Δφ hΔφ).evalX x := by
    simpa only [Real.rpow_natCast] using hlo
  have hhi' : (gffCrossingCorrelator L hL Δφ hΔφ).evalX x ≤ (L + 1 : ℝ) ^ 2 *
      ((1 + (zOfX (x 0) * zOfX (x 1)) ^ (Δφ / 2) + Real.exp (Δφ * (x 0 + x 1) / 2)) /
        (2 + (2 : ℝ) ^ (-Δφ))) ^ ((2 * L : ℕ) : ℝ) := by
    simpa only [Real.rpow_natCast] using hhi
  have habs := abs_inv_log_sub_le (a := ((2 * L : ℕ) : ℝ)) (mul_pos hLpos hΔφ)
    ((gffCrossingCorrelator L hL Δφ hΔφ).evalX_pos x) (gffExactQ_pos Δφ (x 0) (x 1))
    (by nlinarith) hlo' hhi'
  rw [show (((2 * L : ℕ) : ℝ) / ((L : ℝ) * Δφ)) = 2 / Δφ by push_cast; field_simp [hLpos.ne',
    hΔφ.ne'], Real.log_pow, Nat.cast_ofNat] at habs
  rwa [CrossingCorrelator.dynFreeEnergy_def, gffExactRateFn_def]

/-- Global convergence in $C(\mathbb{R}^2, \mathbb{R})$ of the fixed-$L$ GFF dynamical free
energy density to $\max(0, x_0 + x_1)$ as $\Delta_\phi \to \infty$ (`main.tex:1395-1398`). -/
theorem gffFixedL_dynFreeEnergyRegX_tendsto (L : ℕ) (hL : 1 ≤ L) :
    Tendsto ((dynFreeEnergyRegX (gffFixedLHeavying L hL).dim).regulatedSeq
      (gffFixedLHeavying L hL).corr) atTop (𝓝 ⟨fun x : R2 ↦ max 0 (x 0 + x 1), by fun_prop⟩) := by
  set C : ℝ := 2 * Real.log (L + 1 : ℝ) / L + 2 * Real.log 3
  have hC : Tendsto (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv] using hinv.const_mul C
  refine tendsto_dynFreeEnergyRegX_of_bound (gffFixedLHeavying L hL) _ hC fun n x ↦ ?_
  set Δφ : ℝ := ((n + 1 : ℕ) : ℝ); set M : ℝ := max 0 (x 0 + x 1)
  have hΔφ : 0 < Δφ := by positivity
  have h2 : |gffExactRateFn Δφ x - M| ≤ 2 * Real.log 3 / Δφ := by
    obtain ⟨hBg, hBl⟩ := gffExpMaxBounds (by positivity : 0 ≤ Δφ / 2) x
    rw [show Δφ / 2 * (x 0 + x 1) = Δφ * (x 0 + x 1) / 2 by ring,
      show Δφ / 2 * M = Δφ * M / 2 by ring] at hBg hBl
    have hD2 : 2 ≤ 2 + (2 : ℝ) ^ (-Δφ) := by linarith [Real.rpow_pos_of_pos two_pos (-Δφ)]
    have hD3 : 2 + (2 : ℝ) ^ (-Δφ) ≤ 3 := by
      linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith : -Δφ ≤ 0)]
    have hz0 := zOfX_pos (x 0); have hz1 := zOfX_pos (x 1)
    have hlo : Real.exp (Δφ * M / 2) ^ (1 : ℝ) / 3 ≤
        (1 + (zOfX (x 0) * zOfX (x 1)) ^ (Δφ / 2) + Real.exp (Δφ * (x 0 + x 1) / 2)) /
          (2 + (2 : ℝ) ^ (-Δφ)) := by
      rw [Real.rpow_one]; exact div_le_div₀ (by positivity) hBg (by linarith) hD3
    have hhi : (1 + (zOfX (x 0) * zOfX (x 1)) ^ (Δφ / 2) + Real.exp (Δφ * (x 0 + x 1) / 2)) /
          (2 + (2 : ℝ) ^ (-Δφ)) ≤
        3 * Real.exp (Δφ * M / 2) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact (div_le_div₀ (by positivity) hBl two_pos hD2).trans
        (by linarith [Real.exp_pos (Δφ * M / 2)])
    have habs := abs_inv_log_sub_le (div_pos hΔφ two_pos) (gffExactQ_pos Δφ (x 0) (x 1))
      (Real.exp_pos _) (by norm_num : (1 : ℝ) ≤ 3) hlo hhi
    rw [Real.log_exp, inv_div, one_div, inv_div, show 2 / Δφ * (Δφ * M / 2) = M by
      field_simp [hΔφ.ne'], div_div_eq_mul_div, mul_comm (Real.log 3) 2] at habs
    simpa only [gffExactRateFn_def] using habs
  have h1 := abs_gffCrossingCorrelator_dynFreeEnergy_sub_exact_le L hL hΔφ x
  have hsum : 2 * Real.log (L + 1 : ℝ) / ((L : ℝ) * Δφ) + 2 * Real.log 3 / Δφ = C / Δφ := by
    dsimp [C]; rw [← div_div, add_div]
  change |(gffCrossingCorrelator L hL Δφ hΔφ).dynFreeEnergy x - M| ≤ C / Δφ
  linarith [abs_sub_le ((gffCrossingCorrelator L hL Δφ hΔφ).dynFreeEnergy x)
    (gffExactRateFn Δφ x) M]

/-- Pointwise convergence of the fixed-$L$ GFF dynamical free energy density to
$\max(0, x_0 + x_1)$. -/
theorem gffFixedL_dynFreeEnergy_tendsto (L : ℕ) (hL : 1 ≤ L) (x : R2) : Tendsto
    (fun n ↦ ((gffFixedLHeavying L hL).corr n).dynFreeEnergy x) atTop (𝓝 (max 0 (x 0 + x 1))) :=
  ((gffFixedL_dynFreeEnergyRegX_tendsto L hL).eval_const x).congr fun _ ↦ by
    rw [Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk]

private lemma tendsto_log_linear_div_nat (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun L : ℕ ↦ Real.log (a * (L : ℝ) + b) / (L : ℝ)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun L : ℕ ↦ a * (L : ℝ) + b) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun L : ℕ ↦ Real.log (a * (L : ℝ) + b) / (a * (L : ℝ) + b)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp hlin).congr fun L ↦ by
      simp [Real.rpow_one]
  have h2 : Tendsto (fun L : ℕ ↦ (a * (L : ℝ) + b) / (L : ℝ)) atTop (𝓝 a) :=
    (by simpa using (tendsto_const_nhds (x := a)).add ((tendsto_inv_atTop_zero.comp
      tendsto_natCast_atTop_atTop).const_mul b) : Tendsto (fun L : ℕ ↦ a + b * (L : ℝ)⁻¹) atTop
      (𝓝 a)).congr' <| (eventually_ge_atTop 1).mono fun L hL ↦ by
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
      dsimp; field_simp [hL0]
  simpa only [zero_mul] using (h1.mul h2).congr' <|
    (hlin.eventually_gt_atTop 0).mono fun L hL ↦ by field_simp [hL.ne']

/-- Truncated coherent-state approximation $\tilde{\mathcal{G}}_{L, \Delta_\phi}(\boldsymbol{x})$
(`main.tex:1413`). -/
noncomputable def gffCohStateApprox (L : ℕ) (Δφ : ℝ) (x : R2) : ℝ := (Nat.centralBinom L : ℝ)⁻¹ *
  ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 * Real.exp (Δφ * (k : ℝ) * (x 0 + x 1))

theorem gffCohStateApprox_def (L : ℕ) (Δφ : ℝ) (x : R2) : gffCohStateApprox L Δφ x =
    (Nat.centralBinom L : ℝ)⁻¹ * ∑ k ∈ Finset.range (L + 1),
      (L.choose k : ℝ) ^ 2 * Real.exp (Δφ * (k : ℝ) * (x 0 + x 1)) := by rfl

theorem gffCohStateApprox_pos (L : ℕ) (Δφ : ℝ) (x : R2) : 0 < gffCohStateApprox L Δφ x :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.centralBinom_pos L))) (lt_of_lt_of_le one_pos
    ((Finset.single_le_sum (f := fun k : ℕ ↦ (L.choose k : ℝ) ^ 2 * Real.exp (Δφ * (k : ℝ) *
      (x 0 + x 1))) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos L))).trans_eq'
      (by simp)))

/-- Coherent-state truncated rate function $\frac{2}{\Delta_\phi} \log \frac{1 + e^{\Delta_\phi
(x_0 + x_1)/2}}{2}$ (`main.tex:1415`). -/
noncomputable def gffCohRateFn (Δφ : ℝ) (x : R2) : ℝ :=
  (2 / Δφ) * Real.log ((1 + Real.exp (Δφ * (x 0 + x 1) / 2)) / 2)

theorem gffCohRateFn_def (Δφ : ℝ) (x : R2) :
    gffCohRateFn Δφ x = (2 / Δφ) * Real.log ((1 + Real.exp (Δφ * (x 0 + x 1) / 2)) / 2) := by rfl

/-- Exact $L \to \infty$ limit of the coherent-state approximation (`main.tex:1415`). -/
theorem gffCohStateApprox_rate_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) (x : R2) :
    Tendsto (fun L : ℕ ↦ ((L : ℝ) * Δφ)⁻¹ * Real.log (gffCohStateApprox L Δφ x))
      atTop (𝓝 (gffCohRateFn Δφ x)) := by
  set a : ℝ := Real.exp (Δφ * (x 0 + x 1) / 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [zero_div] using (tendsto_log_linear_div_nat 2 1 two_pos).div_const Δφ)
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hcb_pos : (0 : ℝ) < Nat.centralBinom L := Nat.cast_pos.mpr (Nat.centralBinom_pos L)
  have hsum_eq : ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) * a ^ k = (1 + a) ^ L := by
    simpa [add_comm, one_pow, mul_one, mul_comm] using (add_pow a 1 L).symm
  have hterm (k : ℕ) : (L.choose k : ℝ) ^ 2 * Real.exp (Δφ * (k : ℝ) * (x 0 + x 1)) =
      ((L.choose k : ℝ) * a ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2; ring
  have hpow : ((1 + a) / 2) ^ ((2 * L : ℕ) : ℝ) = (4 ^ L : ℝ)⁻¹ * ((1 + a) ^ L) ^ 2 := by
    rw [Real.rpow_natCast, div_pow, pow_mul (2 : ℝ) 2 L, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_comm 2 L, pow_mul]
    ring
  have hcs0 : ((1 + a) ^ L) ^ 2 ≤ (2 * (L : ℝ) + 1) *
      ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℝ) * a ^ k) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (L + 1)) (fun _ ↦ (1 : ℝ))
      (fun k ↦ (L.choose k : ℝ) * a ^ k)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at h1
    rw [hsum_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
  have hcb_le : (Nat.centralBinom L : ℝ) ≤ 4 ^ L := by
    exact_mod_cast Nat.centralBinom_le_four_pow L
  have h4_le : (4 ^ L : ℝ) ≤ (2 * (L : ℝ) + 1) * (Nat.centralBinom L : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom L
  have hlo : ((1 + a) / 2) ^ ((2 * L : ℕ) : ℝ) / (2 * (L : ℝ) + 1) ≤ gffCohStateApprox L Δφ x := by
    rw [gffCohStateApprox_def]; simp_rw [hterm]
    have hsum_ge : ((1 + a) ^ L) ^ 2 / (2 * (L : ℝ) + 1) ≤
        ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℝ) * a ^ k) ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr (hcs0.trans_eq (mul_comm _ _))
    calc ((1 + a) / 2) ^ ((2 * L : ℕ) : ℝ) / (2 * (L : ℝ) + 1)
        = (4 ^ L : ℝ)⁻¹ * (((1 + a) ^ L) ^ 2 / (2 * (L : ℝ) + 1)) := by rw [hpow]; ring
      _ ≤ (Nat.centralBinom L : ℝ)⁻¹ *
            ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℝ) * a ^ k) ^ 2 :=
          mul_le_mul (inv_anti₀ hcb_pos hcb_le) hsum_ge (by positivity) (by positivity)
  have hsq_le : ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℝ) * a ^ k) ^ 2 ≤ ((1 + a) ^ L) ^ 2 :=
    hsum_eq ▸ Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ by positivity)
  have hhi : gffCohStateApprox L Δφ x ≤ (2 * (L : ℝ) + 1) * ((1 + a) / 2) ^ ((2 * L : ℕ) : ℝ) := by
    rw [gffCohStateApprox_def]; simp_rw [hterm]
    have hinv_le : (Nat.centralBinom L : ℝ)⁻¹ * 4 ^ L ≤ 2 * (L : ℝ) + 1 :=
      (inv_mul_le_iff₀ hcb_pos).mpr (h4_le.trans_eq (mul_comm _ _))
    calc (Nat.centralBinom L : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℝ) * a ^ k) ^ 2
        ≤ (Nat.centralBinom L : ℝ)⁻¹ * ((1 + a) ^ L) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = ((Nat.centralBinom L : ℝ)⁻¹ * 4 ^ L) * ((4 ^ L : ℝ)⁻¹ * ((1 + a) ^ L) ^ 2) := by
          field_simp [(by positivity : (4 ^ L : ℝ) ≠ 0)]
      _ ≤ (2 * (L : ℝ) + 1) * ((1 + a) / 2) ^ ((2 * L : ℕ) : ℝ) := by
          rw [← hpow]; exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
  have habs := abs_inv_log_sub_le (mul_pos hLpos hΔφ) (gffCohStateApprox_pos L Δφ x)
    (by positivity : 0 < (1 + a) / 2) (by linarith) hlo hhi
  rw [show (((2 * L : ℕ) : ℝ) / ((L : ℝ) * Δφ)) = 2 / Δφ by
    push_cast; field_simp [hLpos.ne', hΔφ.ne'], ← div_div] at habs
  simpa only [Real.norm_eq_abs, gffCohRateFn_def] using habs

/-- Heavying sequence at fixed $\Delta_\phi > 0$ with $L = n + 1 \to \infty$. -/
@[expose] noncomputable def gffFixedDeltaPhiHeavying (Δφ : ℝ) (hΔφ : 0 < Δφ) :
    HeavyingSequence where
  dim n := ((n + 1 : ℕ) : ℝ) * Δφ
  dim_mono _ _ h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ h)) hΔφ.le
  dim_tendsto := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hΔφ
  corr n := gffCrossingCorrelator (n + 1) (Nat.succ_pos n) Δφ hΔφ

@[simp] theorem gffFixedDeltaPhiHeavying_dim (Δφ : ℝ) (hΔφ : 0 < Δφ) (n : ℕ) :
    (gffFixedDeltaPhiHeavying Δφ hΔφ).dim n = ((n + 1 : ℕ) : ℝ) * Δφ := by rfl

@[simp] theorem gffFixedDeltaPhiHeavying_corr (Δφ : ℝ) (hΔφ : 0 < Δφ) (n : ℕ) :
    (gffFixedDeltaPhiHeavying Δφ hΔφ).corr n =
      gffCrossingCorrelator (n + 1) (Nat.succ_pos n) Δφ hΔφ := by rfl

private lemma tendsto_two_log_succ_div (Δφ : ℝ) : Tendsto
    (fun n : ℕ ↦ 2 * Real.log (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) * Δφ)) atTop (𝓝 0) := by
  simpa [Function.comp_apply, div_eq_mul_inv, mul_div_assoc', mul_assoc, mul_comm,
    mul_left_comm] using ((tendsto_log_linear_div_nat 1 1 one_pos).comp
      (tendsto_add_atTop_nat 1)).const_mul (2 / Δφ)

/-- Exact $L \to \infty$ self-dual free energy density limit $\sigma_{\mathrm{GFF}}(\Delta_\phi) =
\frac{2}{\Delta_\phi} \log(2 + 2^{-\Delta_\phi})$ (Erratum #4). -/
theorem gffExactSelfDual_rate_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) : Tendsto (fun n : ℕ ↦
    (((n + 1 : ℕ) : ℝ) * Δφ)⁻¹ * Real.log ((gffFixedDeltaPhiHeavying Δφ hΔφ).corr n).unnormSelfDual)
      atTop (𝓝 (gffExactSigma Δφ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (tendsto_two_log_succ_div Δφ)
  rw [Real.norm_eq_abs, gffFixedDeltaPhiHeavying_corr, gffCrossingCorrelator_unnormSelfDual]
  set L : ℕ := n + 1; have hL : (0 : ℝ) < L := by positivity
  obtain ⟨hlo, hhi⟩ := gffCorrelator_selfDual_bounds L Δφ
  have hC : (1 : ℝ) ≤ (L + 1 : ℝ) ^ 2 := by nlinarith
  have hlo' : (2 + (2 : ℝ) ^ (-Δφ)) ^ ((2 * L : ℕ) : ℝ) / (L + 1 : ℝ) ^ 2 ≤
      gffCorrelator L Δφ (1 / 4) (1 / 4) := by simpa only [Real.rpow_natCast] using hlo
  have hhi' : gffCorrelator L Δφ (1 / 4) (1 / 4) ≤
      (L + 1 : ℝ) ^ 2 * (2 + (2 : ℝ) ^ (-Δφ)) ^ ((2 * L : ℕ) : ℝ) := by
    simpa only [Real.rpow_natCast] using hhi.trans (le_mul_of_one_le_left (by positivity) hC)
  have habs := abs_inv_log_sub_le (a := ((2 * L : ℕ) : ℝ)) (B := 2 + (2 : ℝ) ^ (-Δφ))
    (mul_pos hL hΔφ) (gffCorrelator_selfDual_pos L Δφ) (by positivity) hC hlo' hhi'
  rwa [show (((2 * L : ℕ) : ℝ) / ((L : ℝ) * Δφ)) = 2 / Δφ by
    push_cast; field_simp [hL.ne', hΔφ.ne'], Real.log_pow, Nat.cast_ofNat, ← gffExactSigma_def]
    at habs

/-- Global convergence in $C(\mathbb{R}^2, \mathbb{R})$ of the fixed-$\Delta_\phi$ GFF dynamical
free energy density to `gffExactRateFn Δφ` as $L \to \infty$ (Erratum #4). -/
theorem gffExact_dynFreeEnergyRegX_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    Tendsto ((dynFreeEnergyRegX (gffFixedDeltaPhiHeavying Δφ hΔφ).dim).regulatedSeq
      (gffFixedDeltaPhiHeavying Δφ hΔφ).corr) atTop
      (𝓝 ⟨gffExactRateFn Δφ, continuous_gffExactRateFn Δφ⟩) :=
  tendsto_dynFreeEnergyRegX_of_bound (gffFixedDeltaPhiHeavying Δφ hΔφ) _
    (tendsto_two_log_succ_div Δφ) fun n x ↦
      abs_gffCrossingCorrelator_dynFreeEnergy_sub_exact_le (n + 1) (Nat.succ_pos n) hΔφ x

/-- Pointwise convergence of the fixed-$\Delta_\phi$ GFF dynamical free energy density to
`gffExactRateFn Δφ x`. -/
theorem gffExact_dynFreeEnergy_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) (x : R2) :
    Tendsto (fun n ↦ ((gffFixedDeltaPhiHeavying Δφ hΔφ).corr n).dynFreeEnergy x)
      atTop (𝓝 (gffExactRateFn Δφ x)) :=
  ((gffExact_dynFreeEnergyRegX_tendsto hΔφ).eval_const x).congr fun _ ↦ by
    rw [Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk]

/-- Counterexample witnessing Erratum #4 (`main.tex:1354, 1409-1425`). -/
theorem gffExactRateFn_paper_truncation_counterexample :
    gffExactRateFn 1 (vec2 1 1) < gffCohRateFn 1 (vec2 1 1) ∧
      ∀ {Δφ : ℝ}, 0 < Δφ → Real.log 4 / Δφ < gffExactSigma Δφ := by
  refine ⟨?_, fun {Δφ} hΔφ ↦ ?_⟩
  · rw [gffExactRateFn_def, gffCohRateFn_def, vec2_zero, vec2_one]
    refine mul_lt_mul_of_pos_left (Real.log_lt_log (gffExactQ_pos 1 1 1) ?_) (by norm_num)
    set e : ℝ := Real.exp 1; have h1e : 0 < 1 + e := by positivity
    have hsq : (zOfX 1 * zOfX 1) ^ ((1 : ℝ) / 2) = e / (1 + e) := by
      rw [← sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (zOfX_pos 1).le, zOfX_apply]
    have hpos : 0 < (e - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos))
    rw [hsq, show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num,
      show (1 : ℝ) * (1 + 1) / 2 = 1 by norm_num, div_lt_div_iff₀ (by norm_num) two_pos]
    change (1 + e / (1 + e) + e) * 2 < (1 + e) * (2 + 1 / 2); field_simp [h1e.ne']; nlinarith
  · rw [gffExactSigma_def, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
      show 2 * Real.log 2 / Δφ = 2 / Δφ * Real.log 2 by ring]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log two_pos
      (by linarith [Real.rpow_pos_of_pos two_pos (-Δφ)])) (div_pos two_pos hΔφ)

private lemma gff_base_ratio_le_exp_quad {Δφ : ℝ} (hΔφ : 0 < Δφ) (ξ : ℝ) :
    (1 + (zOfX ξ * zOfX 0) ^ (Δφ / 2) + Real.exp (Δφ * ξ / 2)) / (2 + (2 : ℝ) ^ (-Δφ)) ≤
      Real.exp (Δφ * ξ / 4 + (Δφ * ξ / 4) ^ 2 / 2) := by
  set a : ℝ := Δφ * ξ / 4
  have hz_half : zOfX ξ ≤ (1 / 2) * Real.exp (ξ / 2) := by
    have hsq : 0 ≤ (Real.exp (ξ / 2) - 1) ^ 2 := sq_nonneg _
    have h2 : Real.exp ξ = Real.exp (ξ / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hex : 0 ≤ Real.exp (ξ / 2) := (Real.exp_pos _).le
    rw [zOfX_apply, div_le_iff₀ (by positivity), h2]; nlinarith
  have hz : (zOfX ξ * zOfX 0) ^ (Δφ / 2) ≤ (2 : ℝ) ^ (-Δφ) * Real.exp a := by
    have h1 := Real.rpow_le_rpow (mul_pos (zOfX_pos ξ) (zOfX_pos 0)).le
      (by rw [zOfX_zero]; linarith : zOfX ξ * zOfX 0 ≤ (1 / 4 : ℝ) * Real.exp (ξ / 2))
      (by positivity : 0 ≤ Δφ / 2)
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by
      norm_num, ← Real.rpow_mul zero_le_two, ← Real.exp_mul] at h1
    exact h1.trans_eq (by congr 2 <;> [ring; (dsimp [a]; ring)])
  have he1 : Real.exp a * Real.exp a = Real.exp (Δφ * ξ / 2) := by
    rw [← Real.exp_add]; dsimp [a]; ring_nf
  have he2 : Real.exp a * Real.exp (-a) = 1 := by simp [← Real.exp_add]
  have hsum : 1 + Real.exp (Δφ * ξ / 2) = 2 * Real.exp a * Real.cosh a := by
    rw [Real.cosh_eq]; linarith
  have h3 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.exp_pos a).le
    (Real.one_le_cosh a)) (Real.rpow_nonneg zero_le_two (-Δφ))
  exact ((div_le_iff₀ (by positivity)).mpr (by linarith)).trans
    ((mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq a) (Real.exp_pos a).le).trans_eq
      (Real.exp_add _ _).symm)

private lemma gff_one_sided_tail_le (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ((gffCrossingCorrelator L hL Δφ hΔφ).rescaledMeasure : Measure R2).real
        {η : R2 | d / 2 ≤ s * (η 0 - 1 / √2)} ≤
      (L + 1 : ℝ) ^ 2 * Real.exp (-((L : ℝ) * (Δφ / (Δφ + 1)) * d ^ 2 / 32)) := by
  let G := gffCrossingCorrelator L hL Δφ hΔφ; let Δ : ℝ := (L : ℝ) * Δφ
  set v : ℝ := d / (8 * (Δφ + 1)); set u : ℝ := s * v; set c : R2 := vec2 (Δ * u) 0
  have hΔ : 0 < Δ := mul_pos (Nat.cast_pos.mpr hL) hΔφ
  have hv_pos : 0 < v := div_pos hd0 (by linarith)
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hu_abs : |u| = v := by rw [show u = s * v from rfl, abs_mul, hs1, one_mul, abs_of_pos hv_pos]
  have hsMax1 : (1 : ℝ) < sMax := by
    rw [sMax_eq_sStar, sStar_def, rhoStar_inv, ← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, Real.sqrt_nonneg 2])
  have hv_le : v ≤ 1 / 8 := by
    dsimp [v]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hu_half : |u| ≤ sMax / 2 := hu_abs.le.trans (hv_le.trans (by linarith))
  have hu_mem : u ∈ Ioo (-sMax) sMax :=
    ⟨by linarith [(abs_le.mp hu_half).1, sMax_pos], by linarith [(abs_le.mp hu_half).2, sMax_pos]⟩
  have hc0 : c 0 / Δ = u := by simp [c, mul_div_cancel_left₀ _ hΔ.ne']
  have hc1 : c 1 / Δ = 0 := by simp [c]
  have hint := G.integrable_exp_inner_rescaledMeasure (c := c) (by simp [c]; nlinarith [hu_mem.2])
    (by simpa [c] using mul_pos hΔ sMax_pos)
  set S : Set R2 := {η : R2 | d / 2 ≤ s * (η 0 - 1 / √2)}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).const_mul s).measurable
  have hmarkov : Real.exp (Δ * (u / √2 + v * d / 2)) * (G.rescaledMeasure : Measure R2).real S ≤
      G.mgfRescaled c := by
    have h1 := setIntegral_mono_on (integrableOn_const
      (C := Real.exp (Δ * (u / √2 + v * d / 2))) (hs := measure_ne_top _ S)) hint.integrableOn hS
      fun η hη ↦ Real.exp_le_exp.mpr <| by
        rw [r2_inner_eq, vec2_zero, vec2_one, zero_mul, add_zero]
        have hη' : v * (d / 2) ≤ v * (s * (η 0 - 1 / √2)) :=
          mul_le_mul_of_nonneg_left hη hv_pos.le
        have hrew : v * (s * (η 0 - 1 / √2)) = u * η 0 - u / √2 := by dsimp [u]; ring
        have hle : u / √2 + v * d / 2 ≤ u * η 0 := by linarith
        exact (mul_le_mul_of_nonneg_left hle hΔ.le).trans_eq (mul_assoc Δ u (η 0)).symm
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1; rw [G.mgfRescaled_def]
    exact h1.trans (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
  have hmgf : G.mgfRescaled c ≤ (L + 1 : ℝ) ^ 2 *
      Real.exp (Δ * (sInv u / 2 + Δφ * (sInv u) ^ 2 / 16)) := by
    rw [G.mgfRescaled_eq_evalX_sInv (hc0 ▸ hu_mem) (hc1 ▸ ⟨neg_lt_zero.mpr sMax_pos, sMax_pos⟩),
      hc0, hc1, sInv_zero]
    refine (gffCrossingCorrelator_evalX_bounds L hL hΔφ (vec2 (sInv u) 0)).2.trans ?_
    simp only [vec2_zero, vec2_one, add_zero]
    have hz1 := zOfX_pos (sInv u); have hz0 := zOfX_pos 0
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
      (gff_base_ratio_le_exp_quad hΔφ (sInv u)) (2 * L)).trans_eq (by
        rw [← Real.exp_nat_mul]; congr 1; dsimp [Δ]; push_cast; ring)) (by positivity)
  have hexp_bound : sInv u / 2 + Δφ * (sInv u) ^ 2 / 16 - (u / √2 + v * d / 2) ≤
      -(d ^ 2 / (32 * (Δφ + 1))) := by
    have huv2 : u ^ 2 = v ^ 2 := by dsimp [u]; rw [mul_pow]; rcases hs with rfl | rfl <;> ring
    have hxi := huv2 ▸ abs_sInv_sub_sqrt_two_mul_le hu_half
    have htri := abs_add_le (sInv u - √2 * u) (√2 * u)
    simp only [sub_add_cancel, abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos), hu_abs] at htri
    have hrt : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hv4 : 4 * v ^ 2 ≤ v / 2 := by nlinarith
    have habs_s : |sInv u| ≤ 2 * v := by nlinarith
    have hsq : (sInv u) ^ 2 ≤ 4 * v ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (sInv u)]
    have h2u : √2 * u / 2 = u / √2 := by
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']; rw [Real.sq_sqrt zero_le_two]; ring
    have h1 : (2 + Δφ / 4) * v ≤ d / 4 := by
      dsimp [v]; rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hv2 : (2 + Δφ / 4) * v ^ 2 ≤ v * d / 4 := by nlinarith
    have h3 : v * d / 4 = d ^ 2 / (32 * (Δφ + 1)) := by
      dsimp [v]; field_simp [(by linarith : Δφ + 1 ≠ 0)]; norm_num
    nlinarith [(abs_le.mp hxi).2]
  refine ((le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hmgf)).trans ?_
  rw [mul_div_assoc, ← Real.exp_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hexp_bound
    hΔ.le).trans_eq (by dsimp [Δ]; field_simp [(by linarith : Δφ + 1 ≠ 0)]))) (by positivity)

/-- Non-asymptotic Chernoff concentration tail bound for the rescaled GFF OPE measure around
$(1/\sqrt{2}, 1/\sqrt{2})$. -/
theorem gffCrossingCorrelator_rescaledMeasure_tail_le (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ)
    {δ : ℝ} (hδ : 0 < δ) : ((gffCrossingCorrelator L hL Δφ hΔφ).rescaledMeasure : Measure R2).real
      {η : R2 | δ ≤ dist η (vec2 (1 / √2) (1 / √2))} ≤
        4 * (L + 1 : ℝ) ^ 2 * Real.exp (-((L : ℝ) * (Δφ / (Δφ + 1)) * (min 1 δ) ^ 2 / 32)) := by
  set G := gffCrossingCorrelator L hL Δφ hΔφ; set μ : Measure R2 := (G.rescaledMeasure : Measure R2)
  set d : ℝ := min 1 δ; have hd0 : 0 < d := lt_min one_pos hδ; have hd1 : d ≤ 1 := min_le_left 1 δ
  set A0 : Set R2 := {η : R2 | d / 2 ≤ |η 0 - 1 / √2|}
  set A1 : Set R2 := {η : R2 | d / 2 ≤ |η 1 - 1 / √2|}
  have hsub : {η : R2 | δ ≤ dist η (vec2 (1 / √2) (1 / √2))} ⊆ A0 ∪ A1 := fun η hη ↦ by
    have hdist : dist η (vec2 (1 / √2) (1 / √2)) ≤ |η 0 - 1 / √2| + |η 1 - 1 / √2| := by
      rw [dist_eq_norm, r2_norm_eq, Real.sqrt_le_left (by positivity)]
      simp only [PiLp.sub_apply, vec2_zero, vec2_one]
      nlinarith [sq_abs (η 0 - 1 / √2), sq_abs (η 1 - 1 / √2), abs_nonneg (η 0 - 1 / √2),
        abs_nonneg (η 1 - 1 / √2)]
    by_contra hnot; simp only [mem_union, not_or, mem_ofPred_eq, not_le, A0, A1] at hnot
    linarith [hη.out, min_le_right 1 δ]
  have hμA1 : μ.real A1 = μ.real A0 := by
    have hmA0 : MeasurableSet A0 := measurableSet_le measurable_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).abs.measurable
    have hpre : A1 = chiralSwap ⁻¹' A0 := by ext η; simp [A0, A1]
    rw [hpre, Measure.real_def, Measure.real_def]
    congr 1
    rw [← Measure.map_apply measurable_chiralSwap hmA0, G.rescaledMeasure_chiral]
  have hA0_sub : A0 ⊆ {η : R2 | d / 2 ≤ (1 : ℝ) * (η 0 - 1 / √2)} ∪
      {η : R2 | d / 2 ≤ (-1 : ℝ) * (η 0 - 1 / √2)} := fun η hη ↦ by
    rw [mem_ofPred_eq] at hη; rcases le_or_gt 0 (η 0 - 1 / √2) with h | h <;> [left; right] <;>
      rw [mem_ofPred_eq] <;> [rw [abs_of_nonneg h] at hη; rw [abs_of_neg h] at hη] <;> linarith
  linarith [(measureReal_mono (μ := μ) hsub).trans (measureReal_union_le (μ := μ) A0 A1),
    (measureReal_mono (μ := μ) hA0_sub).trans (measureReal_union_le (μ := μ) _ _),
    gff_one_sided_tail_le L hL hΔφ hd0 hd1 (Or.inl rfl),
    gff_one_sided_tail_le L hL hΔφ hd0 hd1 (Or.inr rfl)]

/-- Generic weak convergence to the Type 0 Dirac measure `nuZero` from vanishing tail mass outside
every ball around $(1/\sqrt{2}, 1/\sqrt{2})$. -/
theorem tendsto_nuZero_of_tail_tendsto {μ : ℕ → ProbabilityMeasure R2}
    (htail : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun n ↦ (μ n : Measure R2).real
      {η : R2 | δ ≤ dist η (vec2 (1 / √2) (1 / √2))}) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 nuZero) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  set p0 : R2 := vec2 (1 / √2) (1 / √2); set M : ℝ := max ‖f‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdirac : (nuZero : Measure R2) = Measure.dirac p0 := by
    ext s hs; rw [nuZero_def, diracProba_toMeasure_apply' p0 hs, Measure.dirac_apply' _ hs]
  rw [hdirac, integral_dirac' _ _ f.continuous.stronglyMeasurable, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := p0)) (ε / 2)
    (half_pos hε)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (htail hδ)) (ε / (4 * M)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
  have hf_int : Integrable f (μ n : Measure R2) := f.integrable (μ := (μ n : Measure R2))
  have hsub : (∫ η, f η ∂(μ n : Measure R2)) - f p0 = ∫ η, (f η - f p0) ∂(μ n : Measure R2) := by
    rw [integral_sub hf_int (integrable_const (f p0)), integral_const]; simp [Measure.real_def]
  set S : Set R2 := {η : R2 | δ ≤ dist η p0}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable
  have hint_ind : Integrable (fun η : R2 ↦ (2 * M) * S.indicator (1 : R2 → ℝ) η)
      (μ n : Measure R2) := ((integrable_const (1 : ℝ)).indicator hS).const_mul (2 * M)
  have hpt (η : R2) : |f η - f p0| ≤ ε / 2 + (2 * M) * S.indicator 1 η := by
    by_cases hη : η ∈ S
    · rw [indicator_of_mem hη, Pi.one_apply, mul_one]
      have h12 (y : R2) : |f y| ≤ M :=
        (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm y).trans (le_max_left _ 1)
      linarith [abs_sub (f η) (f p0), h12 η, h12 p0]
    · rw [indicator_of_notMem hη, mul_zero, add_zero]
      exact (Real.dist_eq (f η) (f p0) ▸ hcont (not_le.mp hη)).le
  have habs : |∫ η : R2, (f η - f p0) ∂(μ n : Measure R2)| ≤
      ∫ η : R2, (ε / 2 + (2 * M) * S.indicator 1 η) ∂(μ n : Measure R2) :=
    abs_integral_le_integral_abs.trans (integral_mono
      (hf_int.sub (integrable_const (f p0))).abs ((integrable_const _).add hint_ind) hpt)
  have hsplit : (∫ η : R2, (ε / 2 + (2 * M) * S.indicator 1 η) ∂(μ n : Measure R2)) =
      ε / 2 + 2 * M * ((μ n : Measure R2) S).toReal := by
    rw [integral_add (integrable_const _) hint_ind, integral_const, integral_const_mul,
      integral_indicator_one hS]
    simp [Measure.real_def]
  have htail_lt : ((μ n : Measure R2) S).toReal < ε / (4 * M) := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, Measure.real_def] at this
  have hmul : 2 * M * ((μ n : Measure R2) S).toReal < ε / 2 :=
    (mul_lt_mul_of_pos_left htail_lt (by positivity : 0 < 2 * M)).trans_eq
      (by field_simp [hM.ne']; ring)
  rw [hsub]; linarith

/-- Weak convergence of the fixed-$\Delta_\phi$ rescaled GFF OPE measures to the Type 0 Dirac
measure `nuZero` as $L \to \infty$ (`main.tex:1399-1404`). -/
theorem gffFixedDeltaPhi_rescaledMeasure_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    Tendsto (fun n ↦ ((gffFixedDeltaPhiHeavying Δφ hΔφ).corr n).rescaledMeasure)
      atTop (𝓝 nuZero) := by
  refine tendsto_nuZero_of_tail_tendsto fun {δ} hδ ↦ ?_
  set c : ℝ := (Δφ / (Δφ + 1)) * (min 1 δ) ^ 2 / 32; have hc : 0 < c := by positivity
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hc)).const_mul
    (16 / c ^ 2)
  rw [mul_zero] at h1; refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h1
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact (gffCrossingCorrelator_rescaledMeasure_tail_le (n + 1) (Nat.succ_pos n) hΔφ hδ).trans <|
    (mul_le_mul_of_nonneg_right (show 4 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
      16 * ((n + 1 : ℕ) : ℝ) ^ 2 by nlinarith) (Real.exp_pos _).le).trans_eq
      (by simp only [Function.comp_apply, c]; field_simp [hc.ne'])

end Papers.arxiv_2603_28853
