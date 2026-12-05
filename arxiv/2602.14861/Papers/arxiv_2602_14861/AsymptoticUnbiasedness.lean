module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "Bias analysis
   of a linear order-statistic inequality index estimator: Unbiasedness under gamma
   populations", arXiv:2602.14861, https://arxiv.org/abs/2602.14861. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Papers.arxiv_2602_14861.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Asymptotic Unbiasedness of Rank-Level Normalization Discrepancy Factors

This module formalizes the asymptotic analysis of the rank-level normalization discrepancy
factors `\Delta_{n,r} = \mathbb{E}[X_{r:r}/\overline{X}] - \mathbb{E}[X_{r:r}]/\mu` from
Section 5 of Vila and Saulo (`arXiv:2602.14861`).

## Main results

- `Papers.«arxiv-2602.14861».exists_laplace_lt_exp_neg_half_mean`: existence of a positive
  exponential tilt `t₀ > 0` with `e^{t₀ μ / 2} \mathbb{E}[e^{-t₀ X}] < 1` whenever `X ≥ 0` a.s.
  and `0 < \mathbb{E}[X] < \infty`.
- `Papers.«arxiv-2602.14861».chernoff_sampleMean_lt_half_mean`: exponential Chernoff left-tail
  decay `\mathbb{P}(\overline{X}_n < \mu / 2) ≤ c^n` with `c ∈ [0, 1)` for i.i.d. nonnegative
  integrable samples.
- `Papers.«arxiv-2602.14861».uniformIntegrable_prefixMax_div_sampleMean`: `L^1`-uniform
  integrability of `{X_{r:r} / \overline{X}_n}_{n ≥ r}` when `\mathbb{E}[X_{r:r}^p] < \infty` for
  some `p > 1`.
- `Papers.«arxiv-2602.14861».tendsto_biasRankFactor_atTop`: convergence `\Delta_{n,r} → 0` as
  `n → ∞` via the Strong Law of Large Numbers and Vitali's `L^1` convergence theorem.

## Source correspondence

From `A_Linear_Order-Statistic_Inequality_Index.tex`
(`arXiv:2602.14861`), Section 5 (`\label{Asymptotic unbiasedness}`):

- Left-tail decay (`\eqref{limit-small}`): `exists_laplace_lt_exp_neg_half_mean` and
  `chernoff_sampleMean_lt_half_mean`.
- Uniform integrability (`\eqref{as-convergence-1}`): `uniformIntegrable_prefixMax_div_sampleMean`.
- Convergence of `\mathbb{E}[X_{r:r}/\overline{X}]` to `\mathbb{E}[X_{r:r}]/\mu`:
  `tendsto_biasRankFactor_atTop`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2602_14861

/-! ### Helper lemmas for probability laws, moments, and exponential tails -/

/-- A measure carrying a random variable with a probability law is a probability measure. -/
private lemma isProbabilityMeasure_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hlaw : HasLaw X ν P) :
    IsProbabilityMeasure P where
  measure_univ := by
    rw [← Set.preimage_univ (f := X),
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.univ,
      hlaw.map_eq, measure_univ]

/-- Nonnegativity a.s. transfers from the law `ν` to `X` under `P`. -/
private lemma ae_nonneg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ν : Measure ℝ} (hlaw : HasLaw X ν P) (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) :
    ∀ᵐ ω ∂P, 0 ≤ X ω := by
  have h1 : ∀ᵐ x ∂(P.map X), 0 ≤ x := hlaw.map_eq ▸ hnonneg
  exact ae_of_ae_map hlaw.aemeasurable h1

/-- Integrability of `X` under `P` follows from `HasLaw X ν P` and `Integrable id ν`. -/
private lemma integrable_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ν : Measure ℝ} (hlaw : HasLaw X ν P) (hint : Integrable id ν) :
    Integrable X P := by
  have h1 : Integrable id (P.map X) := hlaw.map_eq ▸ hint
  exact (integrable_map_measure h1.aestronglyMeasurable hlaw.aemeasurable).mp h1

/-- Expectation of `X` under `P` equals `∫ x, x ∂ν` when `HasLaw X ν P`. -/
private lemma integral_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ν : Measure ℝ} (hlaw : HasLaw X ν P) :
    ∫ ω, X ω ∂P = ∫ x, x ∂ν := by
  rw [← hlaw.map_eq]
  exact (integral_map hlaw.aemeasurable measurable_id.aestronglyMeasurable).symm

/-- For `x ≥ 0` and `p > 1`, `x ≤ 1 + x ^ p`. -/
private lemma le_one_add_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 1 < p) :
    x ≤ 1 + x ^ p := by
  rcases le_total x 1 with hx1 | hx1
  · linarith [Real.rpow_nonneg hx p]
  · have hxp : x ≤ x ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 hp.le
    linarith

/-- For `0 ≤ c < 1`, `(n : ℝ) * c ^ n → 0` as `n → ∞`. -/
private lemma tendsto_natCast_mul_pow_atTop {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * c ^ n) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [zero_pow (by omega : n ≠ 0)]
  · set α : ℝ := -Real.log c
    have hα : 0 < α := neg_pos.mpr (Real.log_neg hcpos hc1)
    have hmul : Tendsto (fun n : ℕ ↦ α * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
    have hbase : Tendsto (fun n : ℕ ↦ (α * (n : ℝ)) ^ 1 * Real.exp (-(α * (n : ℝ))))
        atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
    have hscaled : Tendsto
        (fun n : ℕ ↦ α⁻¹ * ((α * (n : ℝ)) ^ 1 * Real.exp (-(α * (n : ℝ))))) atTop (𝓝 0) := by
      simpa using hbase.const_mul α⁻¹
    refine hscaled.congr fun n ↦ ?_
    have hexp : Real.exp (-(α * (n : ℝ))) = c ^ n := by
      have h1 : -(α * (n : ℝ)) = (n : ℝ) * Real.log c := by
        dsimp [α]
        ring
      rw [h1, ← Real.rpow_natCast, Real.rpow_def_of_pos hcpos]
      ring_nf
    rw [pow_one, hexp]
    field_simp [hα.ne']

/-! ### Chernoff exponential tilt and left-tail bound -/

/-- Existence of a positive tilt `t₀ > 0` with `e^{t₀ μ / 2} \mathbb{E}[e^{-t₀ X}] < 1` for any
nonnegative integrable probability law `ν` with positive mean `μ = ∫ x, x ∂ν`. -/
theorem exists_laplace_lt_exp_neg_half_mean {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (hint : Integrable id ν) (hpos : 0 < ∫ x, x ∂ν) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ 0 ≤ ∫ x, Real.exp (-t₀ * x) ∂ν ∧
      Real.exp (t₀ * ((∫ x, x ∂ν) / 2)) * (∫ x, Real.exp (-t₀ * x) ∂ν) < 1 := by
  set μ : ℝ := ∫ x, x ∂ν
  let L : ℝ → ℝ := fun t ↦ ∫ x, Real.exp (-t * x) ∂ν
  let φ : ℝ → ℝ := fun t ↦ Real.exp (t * (μ / 2)) * L t
  let tSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have htSeq_pos : ∀ n : ℕ, 0 < tSeq n := fun n ↦ inv_pos.mpr (by positivity)
  have htSeq_tendsto : Tendsto tSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hL_int : ∀ n : ℕ, Integrable (fun x ↦ Real.exp (-tSeq n * x)) ν := by
    intro n
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hnonneg] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith [htSeq_pos n]
  have hL_slope : Tendsto (fun n : ℕ ↦ (L (tSeq n) - 1) / tSeq n) atTop (𝓝 (-μ)) := by
    have hrewrite : (fun n : ℕ ↦ (L (tSeq n) - 1) / tSeq n) =
        fun n ↦ ∫ x, (Real.exp (-tSeq n * x) - 1) / tSeq n ∂ν := by
      ext n
      dsimp [L]
      rw [integral_div, integral_sub (hL_int n) (integrable_const (1 : ℝ)), integral_const]
      simp
    have hneg_mu : -μ = ∫ x, -x ∂ν := by
      dsimp [μ]
      rw [integral_neg]
    rw [hrewrite, hneg_mu]
    refine tendsto_integral_of_dominated_convergence id (fun n ↦ by fun_prop) hint ?_ ?_
    · intro n
      filter_upwards [hnonneg] with x hx
      have ht := htSeq_pos n
      have hupper : (Real.exp (-tSeq n * x) - 1) / tSeq n ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ ht.le
        have : Real.exp (-tSeq n * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      have hlower : -x ≤ (Real.exp (-tSeq n * x) - 1) / tSeq n := by
        rw [le_div_iff₀ ht]
        have hlin := Real.add_one_le_exp (-tSeq n * x)
        nlinarith
      rw [Real.norm_of_nonpos hupper, id_eq]
      linarith
    · filter_upwards with x
      have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * x)) (-x) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -t * x) (-x) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const x
        have hcomp := (Real.hasDerivAt_exp (-(0 : ℝ) * x)).comp (0 : ℝ) hlin
        simpa [Function.comp_def] using hcomp
      have hlim := hderiv.tendsto_slope_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_tendsto
          (.of_forall fun n ↦ (htSeq_pos n).ne'))
      refine hlim.congr fun n ↦ ?_
      simp [div_eq_inv_mul]
  have hE_slope :
      Tendsto (fun n : ℕ ↦ (Real.exp (tSeq n * (μ / 2)) - 1) / tSeq n) atTop (𝓝 (μ / 2)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * (μ / 2))) (μ / 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (μ / 2)) (μ / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (μ / 2)
      have hcomp := (Real.hasDerivAt_exp ((0 : ℝ) * (μ / 2))).comp (0 : ℝ) hlin
      simpa [Function.comp_def] using hcomp
    have hlim := hderiv.tendsto_slope_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_tendsto
        (.of_forall fun n ↦ (htSeq_pos n).ne'))
    refine hlim.congr fun n ↦ ?_
    simp [div_eq_inv_mul]
  have hE_lim : Tendsto (fun n : ℕ ↦ Real.exp (tSeq n * (μ / 2))) atTop (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (t * (μ / 2))) := by fun_prop
    have hcomp := (hcont.tendsto 0).comp htSeq_tendsto
    simpa [Function.comp_def] using hcomp
  have hφ_slope : Tendsto (fun n : ℕ ↦ (φ (tSeq n) - 1) / tSeq n) atTop (𝓝 (-(μ / 2))) := by
    have hcomb : Tendsto (fun n : ℕ ↦
        Real.exp (tSeq n * (μ / 2)) * ((L (tSeq n) - 1) / tSeq n) +
          (Real.exp (tSeq n * (μ / 2)) - 1) / tSeq n) atTop (𝓝 (1 * (-μ) + μ / 2)) :=
      (hE_lim.mul hL_slope).add hE_slope
    have hval : (1 : ℝ) * (-μ) + μ / 2 = -(μ / 2) := by ring
    rw [hval] at hcomb
    refine hcomb.congr fun n ↦ ?_
    have ht := (htSeq_pos n).ne'
    dsimp [φ]
    field_simp [ht]
    ring
  have hev : ∀ᶠ n : ℕ in atTop, (φ (tSeq n) - 1) / tSeq n < 0 :=
    hφ_slope.eventually (Iio_mem_nhds (neg_lt_zero.mpr (half_pos hpos)))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨tSeq n, htSeq_pos n, integral_nonneg fun x ↦ Real.exp_nonneg _, ?_⟩
  have hsub : φ (tSeq n) - 1 < 0 := ((div_neg_iff.mp hn).resolve_left
    (fun h ↦ lt_asymm (htSeq_pos n) h.2)).1
  linarith

/-- Exponential Chernoff bound on the left-tail event `{\overline{X}_n < \mu / 2}` for an
i.i.d. sequence of nonnegative integrable random variables with positive mean `\mu`. -/
theorem chernoff_sampleMean_lt_half_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P)
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (hint : Integrable id ν) (hpos : 0 < ∫ x, x ∂ν) :
    ∃ c ∈ Set.Ico (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
      P.real {ω | sampleMean (fun i : Fin n ↦ X i.1 ω) < (∫ x, x ∂ν) / 2} ≤ c ^ n := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (hlaw 0)
  obtain ⟨t₀, ht₀, hL_nonneg, hc_lt⟩ := exists_laplace_lt_exp_neg_half_mean hnonneg hint hpos
  set μ : ℝ := ∫ x, x ∂ν
  set c : ℝ := Real.exp (t₀ * (μ / 2)) * ∫ x, Real.exp (-t₀ * x) ∂ν
  refine ⟨c, ⟨mul_nonneg (Real.exp_nonneg _) hL_nonneg, hc_lt⟩, fun n hn ↦ ?_⟩
  let g : Ω → ℝ := fun ω ↦ Real.exp (-t₀ * ∑ i : Fin n, X i.1 ω)
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun _ ↦ Real.exp_nonneg _
  have hg_aemeas : AEMeasurable g P := by
    have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i.1 ω) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun (i : Fin n) _ ↦ (hlaw i.1).aemeasurable
    exact Real.measurable_exp.comp_aemeasurable (hsum.const_mul (-t₀))
  have hg_int : Integrable g P := by
    refine (integrable_const (1 : ℝ)).mono' hg_aemeas.aestronglyMeasurable ?_
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 ≤ X i.1 ω :=
      ae_all_iff.mpr fun i ↦ ae_nonneg_of_hasLaw (hlaw i.1) hnonneg
    filter_upwards [hall] with ω hω
    rw [Real.norm_of_nonneg (hg_nonneg ω), Real.exp_le_one_iff]
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, X i.1 ω := Finset.sum_nonneg fun i _ ↦ hω i
    nlinarith
  have hg_integral : ∫ ω, g ω ∂P = (∫ x, Real.exp (-t₀ * x) ∂ν) ^ n := by
    have hindep_fin : iIndepFun (fun i : Fin n ↦ X i.1) P := hindep.precomp Fin.val_injective
    have hg_prod : g = fun ω ↦ ∏ i : Fin n, Real.exp (-t₀ * X i.1 ω) := by
      ext ω
      dsimp [g]
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hg_prod, hindep_fin.integral_fun_prod_comp (fun i ↦ (hlaw i.1).aemeasurable)
      (fun _ ↦ (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-t₀ * x)).aestronglyMeasurable)]
    have hterm : ∀ i : Fin n, ∫ ω, Real.exp (-t₀ * X i.1 ω) ∂P = ∫ x, Real.exp (-t₀ * x) ∂ν := by
      intro i
      rw [← (hlaw i.1).map_eq,
        integral_map (hlaw i.1).aemeasurable
          (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-t₀ * x)).aestronglyMeasurable]
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set ε : ℝ := Real.exp (-t₀ * ((n : ℝ) * (μ / 2)))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hsub : {ω | sampleMean (fun i : Fin n ↦ X i.1 ω) < μ / 2} ⊆ {ω | ε ≤ g ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sampleMean_apply] at hω ⊢
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsum_lt : ∑ i : Fin n, X i.1 ω < (n : ℝ) * (μ / 2) := by
      have hmul := mul_lt_mul_of_pos_left hω hn_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    dsimp [ε, g]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall hg_nonneg) hg_int ε
  have hmeas_le : P.real {ω | ε ≤ g ω} ≤ ε⁻¹ * (∫ x, Real.exp (-t₀ * x) ∂ν) ^ n := by
    rw [← hg_integral, inv_mul_eq_div, le_div_iff₀' hε_pos]
    exact hmarkov
  have hε_inv : ε⁻¹ = (Real.exp (t₀ * (μ / 2))) ^ n := by
    dsimp [ε]
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  calc
    P.real {ω | sampleMean (fun i : Fin n ↦ X i.1 ω) < μ / 2}
      ≤ P.real {ω | ε ≤ g ω} := measureReal_mono hsub
    _ ≤ ε⁻¹ * (∫ x, Real.exp (-t₀ * x) ∂ν) ^ n := hmeas_le
    _ = c ^ n := by rw [hε_inv, ← mul_pow]

/-! ### Uniform integrability and asymptotic unbiasedness of `\Delta_{n,r}` -/

/-- `L^1`-uniform integrability of the sequence `{X_{r:r} / \overline{X}_n}_{n ≥ r}` when
`X_{r:r}` has a finite `p`-th moment for some `p > 1`. -/
theorem uniformIntegrable_prefixMax_div_sampleMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r : ℕ} {p : ℝ} (hr : 1 ≤ r) (hp : 1 < p)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P)
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (hint : Integrable id ν) (hpos : 0 < ∫ x, x ∂ν)
    (hmom : Integrable (fun ω ↦ (prefixMax r (fun i : Fin r ↦ X i.1 ω)) ^ p) P) :
    UniformIntegrable
      (fun n ω ↦ if r ≤ n then
        prefixMax r (fun i : Fin n ↦ X i.1 ω) / sampleMean (fun i : Fin n ↦ X i.1 ω)
      else 0) 1 P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (hlaw 0)
  set μ : ℝ := ∫ x, x ∂ν
  let M : Ω → ℝ := fun ω ↦ prefixMax r (fun i : Fin r ↦ X i.1 ω)
  let Y : ℕ → Ω → ℝ := fun n ω ↦ if r ≤ n then
    prefixMax r (fun i : Fin n ↦ X i.1 ω) / sampleMean (fun i : Fin n ↦ X i.1 ω) else 0
  have hall_nonneg : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 ≤ X i ω :=
    ae_all_iff.mpr fun i ↦ ae_nonneg_of_hasLaw (hlaw i) hnonneg
  have hM_nonneg : ∀ᵐ ω ∂P, 0 ≤ M ω := by
    filter_upwards [hall_nonneg] with ω hω
    exact prefixMax_nonneg (by omega) le_rfl fun i ↦ hω i.1
  have hM_aemeas : AEMeasurable M P :=
    (measurable_prefixMax r).comp_aemeasurable
      (AEMeasurable.of_eval fun i : Fin r ↦ (hlaw i.1).aemeasurable)
  have hM_int : Integrable M P := by
    refine ((integrable_const (1 : ℝ)).add hmom).mono' hM_aemeas.aestronglyMeasurable ?_
    filter_upwards [hM_nonneg] with ω hω
    rw [Real.norm_of_nonneg hω]
    exact le_one_add_rpow hω hp
  have hY_aemeas : ∀ n, AEMeasurable (Y n) P := by
    intro n
    dsimp [Y]
    split_ifs with hrn
    · have hvec : AEMeasurable (fun ω (i : Fin n) ↦ X i.1 ω) P :=
        AEMeasurable.of_eval fun i ↦ (hlaw i.1).aemeasurable
      exact ((measurable_prefixMax r).comp_aemeasurable hvec).div
        (measurable_sampleMean.comp_aemeasurable hvec)
    · exact aemeasurable_const
  have hY_nonneg : ∀ n, ∀ᵐ ω ∂P, 0 ≤ Y n ω := by
    intro n
    filter_upwards [hall_nonneg] with ω hω
    dsimp [Y]
    split_ifs with hrn
    · refine div_nonneg (prefixMax_nonneg (by omega) hrn fun i ↦ hω i.1) ?_
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ ↦ hω i.1)
    · exact le_rfl
  obtain ⟨c, ⟨hc0, hc1⟩, hchernoff⟩ :=
    chernoff_sampleMean_lt_half_mean hindep hlaw hnonneg hint hpos
  let M' : Ω → ℝ := fun ω ↦ max 0 (hM_aemeas.mk M ω)
  have hM'_meas : Measurable M' := measurable_const.max hM_aemeas.measurable_mk
  have hM'_nonneg : ∀ ω, 0 ≤ M' ω := fun _ ↦ le_max_left 0 _
  have hM_ae_M' : M =ᵐ[P] M' := by
    filter_upwards [hM_nonneg, hM_aemeas.ae_eq_mk] with ω h0 heq
    dsimp [M']
    rw [← heq, max_eq_right h0]
  have hM'_int : Integrable M' P := hM_int.congr hM_ae_M'
  have htail_M' : Tendsto
      (fun k : ℕ ↦ ∫ ω in {ω | (k : ℝ) * (μ / 2) ≤ M' ω}, (2 / μ) * M' ω ∂P)
      atTop (𝓝 0) := by
    have hrewrite :
        (fun k : ℕ ↦ ∫ ω in {ω | (k : ℝ) * (μ / 2) ≤ M' ω}, (2 / μ) * M' ω ∂P) =
        fun k : ℕ ↦ ∫ ω, {ω | (k : ℝ) * (μ / 2) ≤ M' ω}.indicator
          (fun ω ↦ (2 / μ) * M' ω) ω ∂P := by
      ext k
      have hset : {ω | (k : ℝ) * (μ / 2) ≤ M' ω} = M' ⁻¹' Set.Ici ((k : ℝ) * (μ / 2)) := rfl
      rw [hset, integral_indicator (hM'_meas measurableSet_Ici)]
    rw [hrewrite, show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ (2 / μ) * M' ω)
      (fun k ↦ ((hM'_int.const_mul (2 / μ)).indicator
        (hM'_meas measurableSet_Ici)).aestronglyMeasurable)
      (hM'_int.const_mul (2 / μ)) ?_ ?_
    · intro k
      refine .of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦
        mul_nonneg (div_nonneg zero_le_two hpos.le) (hM'_nonneg _)) _)]
      exact Set.indicator_le_self' (fun _ _ ↦
        mul_nonneg (div_nonneg zero_le_two hpos.le) (hM'_nonneg _)) ω
    · filter_upwards with ω
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (M' ω / (μ / 2))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have hnot : ω ∉ {ω | (k : ℝ) * (μ / 2) ≤ M' ω} := by
        simp only [Set.mem_ofPred_eq, not_le]
        have hlt : M' ω / (μ / 2) < (k : ℝ) := lt_of_lt_of_le hk₀ (Nat.cast_le.mpr hk)
        exact (div_lt_iff₀ (half_pos hpos)).mp hlt
      simp [Set.indicator_of_notMem hnot]
  refine MeasureTheory.uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n ↦ (hY_aemeas n).aestronglyMeasurable) fun ε hε ↦ ?_
  obtain ⟨δ, hδ0, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε / 2 := by
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨1, zero_lt_one, by simp [ENNReal.top_div]⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' hε_top.ne), ?_⟩
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal hε_top.ne,
        ENNReal.ofReal_ofNat]
  obtain ⟨k₁, hk₁⟩ := (htail_M'.eventually (Iio_mem_nhds hδ0)).exists
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_mul_pow_atTop hc0 hc1).eventually (Iio_mem_nhds hδ0))
  refine ⟨(max k₁ k₂ : ℕ), fun n ↦ ?_⟩
  by_cases hrn : r ≤ n
  · set C : ℝ := ((max k₁ k₂ : ℕ) : ℝ)
    let B : Set Ω := {ω | C ≤ ‖Y n ω‖}
    let A : Set Ω := {ω | sampleMean (fun i : Fin n ↦ X i.1 ω) < μ / 2}
    let E : Set Ω := {ω | C * (μ / 2) ≤ M' ω}
    have hE_meas : MeasurableSet E := hM'_meas measurableSet_Ici
    have hY_eq_M : ∀ ω, Y n ω = M ω / sampleMean (fun i : Fin n ↦ X i.1 ω) := by
      intro ω
      dsimp [Y, M]
      rw [ite_eq_left hrn, prefixMax_eq_sup' (by omega) hrn, prefixMax_eq_sup' (by omega) le_rfl]
    have hpw : ∀ᵐ ω ∂P, ‖{ω | (max k₁ k₂ : ℕ) ≤ ‖Y n ω‖₊}.indicator (Y n) ω‖ₑ ≤
        E.indicator (fun ω ↦ ENNReal.ofReal ((2 / μ) * M' ω)) ω +
          (if C ≤ (n : ℝ) then A.indicator (fun _ ↦ ENNReal.ofReal (n : ℝ)) ω else 0) := by
      filter_upwards [hall_nonneg, hY_nonneg n, hM_ae_M'] with ω hω hYn hMM'
      have hset : {ω | (max k₁ k₂ : ℕ) ≤ ‖Y n ω‖₊} = B := by
        ext z
        simp [B, C, ← NNReal.coe_le_coe]
      rw [hset]
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hYn]
        have hCY : C ≤ Y n ω := by
          have : C ≤ ‖Y n ω‖ := hωB
          rwa [Real.norm_of_nonneg hYn] at this
        by_cases hωA : ω ∈ A
        · have hYn_le_n : Y n ω ≤ (n : ℝ) := by
            dsimp [Y]
            rw [ite_eq_left hrn]
            exact prefixMax_div_sampleMean_le (by omega) hrn fun i ↦ hω i.1
          have hCn : C ≤ (n : ℝ) := hCY.trans hYn_le_n
          rw [ite_eq_left hCn, Set.indicator_of_mem hωA]
          exact le_add_of_nonneg_of_le bot_le (ENNReal.ofReal_le_ofReal hYn_le_n)
        · have hmean_ge : μ / 2 ≤ sampleMean (fun i : Fin n ↦ X i.1 ω) :=
            not_lt.mp hωA
          have hYn_le_M : Y n ω ≤ (2 / μ) * M' ω := by
            rw [hY_eq_M ω, ← hMM']
            have h1 : M ω / sampleMean (fun i : Fin n ↦ X i.1 ω) ≤ M ω / (μ / 2) :=
              div_le_div_of_nonneg_left (hMM' ▸ hM'_nonneg ω) (half_pos hpos) hmean_ge
            have h2 : M ω / (μ / 2) = (2 / μ) * M ω := by field_simp [hpos.ne']
            linarith
          have hωE : ω ∈ E := by
            have h1 : C ≤ (2 / μ) * M' ω := hCY.trans hYn_le_M
            have h2 : C * (μ / 2) ≤ (2 / μ) * M' ω * (μ / 2) :=
              mul_le_mul_of_nonneg_right h1 (half_pos hpos).le
            have h3 : (2 / μ) * M' ω * (μ / 2) = M' ω := by field_simp [hpos.ne']
            simpa [E] using h2.trans_eq h3
          rw [Set.indicator_of_mem hωE]
          exact le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal hYn_le_M) bot_le
      · rw [Set.indicator_of_notMem hωB]
        simp
    have hterm1 :
        ∫⁻ ω, E.indicator (fun ω ↦ ENNReal.ofReal ((2 / μ) * M' ω)) ω ∂P ≤ ε / 2 := by
      have hE_sub : E ⊆ {ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω} := by
        intro ω hω
        have hk1C : (k₁ : ℝ) ≤ C := Nat.cast_le.mpr (le_max_left k₁ k₂)
        have : (k₁ : ℝ) * (μ / 2) ≤ C * (μ / 2) :=
          mul_le_mul_of_nonneg_right hk1C (half_pos hpos).le
        exact this.trans hω
      have hset1 : {ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω} = M' ⁻¹' Set.Ici ((k₁ : ℝ) * (μ / 2)) := rfl
      have hmeas1 : MeasurableSet {ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω} := by
        rw [hset1]
        exact hM'_meas measurableSet_Ici
      have hint_E : Integrable
          ({ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω}.indicator (fun ω ↦ (2 / μ) * M' ω)) P :=
        (hM'_int.const_mul (2 / μ)).indicator hmeas1
      have hnonneg_E : 0 ≤ᵐ[P]
          {ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω}.indicator (fun ω ↦ (2 / μ) * M' ω) :=
        .of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦
          mul_nonneg (div_nonneg zero_le_two hpos.le) (hM'_nonneg _)) _
      calc
        ∫⁻ ω, E.indicator (fun ω ↦ ENNReal.ofReal ((2 / μ) * M' ω)) ω ∂P
          ≤ ∫⁻ ω, {ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω}.indicator
              (fun ω ↦ ENNReal.ofReal ((2 / μ) * M' ω)) ω ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            exact Set.indicator_le_indicator_of_subset hE_sub (fun _ ↦ bot_le) ω
        _ = ∫⁻ ω, ENNReal.ofReal ({ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω}.indicator
              (fun ω ↦ (2 / μ) * M' ω) ω) ∂P := by
            refine lintegral_congr fun ω ↦ ?_
            by_cases hω : ω ∈ {ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω} <;> simp [hω]
        _ = ENNReal.ofReal (∫ ω, {ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω}.indicator
              (fun ω ↦ (2 / μ) * M' ω) ω ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal hint_E hnonneg_E).symm
        _ = ENNReal.ofReal
              (∫ ω in {ω | (k₁ : ℝ) * (μ / 2) ≤ M' ω}, (2 / μ) * M' ω ∂P) := by
            rw [integral_indicator hmeas1]
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hk₁.le
        _ ≤ ε / 2 := hδ_le
    have hterm2 :
        ∫⁻ ω, (if C ≤ (n : ℝ) then A.indicator (fun _ ↦ ENNReal.ofReal (n : ℝ)) ω else 0) ∂P ≤
          ε / 2 := by
      split_ifs with hCn
      · have hk2n : k₂ ≤ n :=
          le_trans (le_max_right k₁ k₂) (Nat.cast_le.mp hCn)
        have hch : (n : ℝ) * P.real A ≤ δ := by
          calc
            (n : ℝ) * P.real A
              ≤ (n : ℝ) * c ^ n :=
                mul_le_mul_of_nonneg_left (hchernoff n (by omega)) (Nat.cast_nonneg n)
            _ ≤ δ := (hk₂ n hk2n).le
        have hlint_A : ∫⁻ ω, A.indicator (fun _ ↦ ENNReal.ofReal (n : ℝ)) ω ∂P ≤
            ENNReal.ofReal (n : ℝ) * P A :=
          lintegral_indicator_const_le A (ENNReal.ofReal (n : ℝ))
        calc
          ∫⁻ ω, A.indicator (fun _ ↦ ENNReal.ofReal (n : ℝ)) ω ∂P
            ≤ ENNReal.ofReal (n : ℝ) * P A := hlint_A
          _ = ENNReal.ofReal ((n : ℝ) * P.real A) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top P A),
                ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
              rfl
          _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hch
          _ ≤ ε / 2 := hδ_le
      · simp
    have hind_meas : AEStronglyMeasurable
        ({ω | (max k₁ k₂ : ℕ) ≤ ‖Y n ω‖₊}.indicator (Y n)) P :=
      ((hY_aemeas n).indicator₀
        (nullMeasurableSet_le aemeasurable_const (hY_aemeas n).nnNorm)).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hind_meas]
    calc
      ∫⁻ ω, ‖{ω | (max k₁ k₂ : ℕ) ≤ ‖Y n ω‖₊}.indicator (Y n) ω‖ₑ ∂P
        ≤ ∫⁻ ω, (E.indicator (fun ω ↦ ENNReal.ofReal ((2 / μ) * M' ω)) ω +
            (if C ≤ (n : ℝ) then A.indicator (fun _ ↦ ENNReal.ofReal (n : ℝ)) ω else 0)) ∂P :=
          lintegral_mono_ae hpw
      _ = (∫⁻ ω, E.indicator (fun ω ↦ ENNReal.ofReal ((2 / μ) * M' ω)) ω ∂P) +
            (∫⁻ ω, (if C ≤ (n : ℝ) then A.indicator (fun _ ↦ ENNReal.ofReal (n : ℝ)) ω else 0)
              ∂P) := by
          refine lintegral_add_left ?_ _
          exact (Measurable.ennreal_ofReal
            (hM'_meas.const_mul (2 / μ))).indicator hE_meas
      _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
      _ = ε := ENNReal.add_halves ε
  · simp [hrn]

/-- Asymptotic vanishing of the rank-level normalization discrepancy factors
`\Delta_{n,r} = \mathbb{E}[X_{r:r}/\overline{X}_n] - \mathbb{E}[X_{r:r}]/\mu` as `n → ∞`
(Section 5 of `arXiv:2602.14861`). -/
theorem tendsto_biasRankFactor_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r : ℕ} {p : ℝ} (hr : 1 ≤ r) (hp : 1 < p)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P)
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (hint : Integrable id ν) (hpos : 0 < ∫ x, x ∂ν)
    (hmom : Integrable (fun ω ↦ (prefixMax r (fun i : Fin r ↦ X i.1 ω)) ^ p) P) :
    Filter.Tendsto (fun n ↦ biasRankFactor n r P (fun i : Fin n ↦ X i.1) ν)
      Filter.atTop (nhds 0) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (hlaw 0)
  set μ : ℝ := ∫ x, x ∂ν
  let M : Ω → ℝ := fun ω ↦ prefixMax r (fun i : Fin r ↦ X i.1 ω)
  let Z : Ω → ℝ := fun ω ↦ M ω / μ
  let Y : ℕ → Ω → ℝ := fun n ω ↦ if r ≤ n then
    prefixMax r (fun i : Fin n ↦ X i.1 ω) / sampleMean (fun i : Fin n ↦ X i.1 ω) else 0
  have hall_nonneg : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 ≤ X i ω :=
    ae_all_iff.mpr fun i ↦ ae_nonneg_of_hasLaw (hlaw i) hnonneg
  have hM_nonneg : ∀ᵐ ω ∂P, 0 ≤ M ω := by
    filter_upwards [hall_nonneg] with ω hω
    exact prefixMax_nonneg (by omega) le_rfl fun i ↦ hω i.1
  have hM_aemeas : AEMeasurable M P :=
    (measurable_prefixMax r).comp_aemeasurable
      (AEMeasurable.of_eval fun i : Fin r ↦ (hlaw i.1).aemeasurable)
  have hM_int : Integrable M P := by
    refine ((integrable_const (1 : ℝ)).add hmom).mono' hM_aemeas.aestronglyMeasurable ?_
    filter_upwards [hM_nonneg] with ω hω
    rw [Real.norm_of_nonneg hω]
    exact le_one_add_rpow hω hp
  have hZ_int : Integrable Z P := hM_int.div_const μ
  have hY_aemeas : ∀ n, AEMeasurable (Y n) P := by
    intro n
    dsimp [Y]
    split_ifs with hrn
    · have hvec : AEMeasurable (fun ω (i : Fin n) ↦ X i.1 ω) P :=
        AEMeasurable.of_eval fun i ↦ (hlaw i.1).aemeasurable
      exact ((measurable_prefixMax r).comp_aemeasurable hvec).div
        (measurable_sampleMean.comp_aemeasurable hvec)
    · exact aemeasurable_const
  have hY_int : ∀ n, Integrable (Y n) P := by
    intro n
    refine (integrable_const (n : ℝ)).mono' (hY_aemeas n).aestronglyMeasurable ?_
    filter_upwards [hall_nonneg] with ω hω
    dsimp [Y]
    split_ifs with hrn
    · have hnonneg_Y : 0 ≤ prefixMax r (fun i : Fin n ↦ X i.1 ω) /
          sampleMean (fun i : Fin n ↦ X i.1 ω) := by
        refine div_nonneg (prefixMax_nonneg (by omega) hrn fun i ↦ hω i.1) ?_
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun i _ ↦ hω i.1)
      simp only [sampleMean_apply] at hnonneg_Y
      rw [abs_of_nonneg hnonneg_Y]
      exact prefixMax_div_sampleMean_le (by omega) hrn fun i ↦ hω i.1
    · simp
  have hslln : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ sampleMean (fun i : Fin n ↦ X i.1 ω))
      atTop (𝓝 μ) := by
    have hint0 : Integrable (X 0) P := integrable_of_hasLaw (hlaw 0) hint
    have hmean0 : P[X 0] = μ := integral_eq_of_hasLaw (hlaw 0)
    have hraw := ProbabilityTheory.strong_law_ae X hint0
      (fun i j hij ↦ hindep.indepFun hij)
      (fun i ↦ (hlaw i).identDistrib (hlaw 0))
    rw [hmean0] at hraw
    filter_upwards [hraw] with ω hω
    refine hω.congr fun n ↦ ?_
    rw [sampleMean_apply, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [hslln] with ω hω
    have hdiv : Tendsto (fun n ↦ M ω / sampleMean (fun i : Fin n ↦ X i.1 ω))
        atTop (𝓝 (Z ω)) :=
      Tendsto.div tendsto_const_nhds hω hpos.ne'
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop r] with n hrn
    dsimp [Y, M]
    rw [ite_eq_left hrn, prefixMax_eq_sup' (by omega) hrn, prefixMax_eq_sup' (by omega) le_rfl]
  have hY_in_meas : TendstoInMeasure P Y atTop Z :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hY_aemeas n).aestronglyMeasurable) hY_ae
  have hUI := uniformIntegrable_prefixMax_div_sampleMean hr hp hindep hlaw hnonneg hint hpos hmom
  have hLp : Tendsto (fun n ↦ eLpNorm (Y n - Z) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun n ↦ (hY_aemeas n).aestronglyMeasurable)
      (memLp_one_iff_integrable.mpr hZ_int) hUI.1 hY_in_meas
  have hL1 : Tendsto (fun n ↦ ∫ ω, Y n ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) :=
    tendsto_integral_of_L1' Z (.of_forall hY_int) hLp
  have hsub_tendsto : Tendsto (fun n ↦ (∫ ω, Y n ω ∂P) - (∫ ω, Z ω ∂P)) atTop (𝓝 0) := by
    simpa using hL1.sub (tendsto_const_nhds (x := ∫ ω, Z ω ∂P))
  refine hsub_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hrn
  rw [biasRankFactor_apply]
  have hY_eq : (fun ω ↦ Y n ω) =
      fun ω ↦ prefixMax r (fun i : Fin n ↦ X i.1 ω) / sampleMean (fun i : Fin n ↦ X i.1 ω) := by
    ext ω
    simp [Y, hrn]
  rw [hY_eq]
  congr 1
  rw [integral_prefixMax_pi (by omega : 0 < r) hrn,
    ← integral_orderStat_iid (hindep.precomp Fin.val_injective) (fun i : Fin r ↦ hlaw i.1)
      ⟨r - 1, Nat.sub_lt (by omega) (le_refl 1)⟩]
  have hM_eq : (fun ω ↦ TauCeti.orderStatistic ⟨r - 1, Nat.sub_lt (by omega) (le_refl 1)⟩
      (fun i : Fin r ↦ X i.1 ω)) = M := by
    ext ω
    dsimp [M]
    rw [prefixMax_eq_sup' (by omega) le_rfl]
    rcases r with _ | r'
    · omega
    · exact TauCeti.orderStatistic_last _
  rw [hM_eq, ← integral_div]

end Papers.arxiv_2602_14861
