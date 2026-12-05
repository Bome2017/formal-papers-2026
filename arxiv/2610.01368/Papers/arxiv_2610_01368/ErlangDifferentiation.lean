module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harris K. Armeniakos, Petros S. Bithas,
   Konstantinos Maliatsos, Christos Masouros, Athanasios G. Kanatas, "Communication and Sensing
   Coverage of UAV Corridor under Beam Misalignment Error", arXiv:2610.01368 (v1),
   https://arxiv.org/abs/2610.01368. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Moments.MGFAnalytic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Erlang / Gamma Survival Probability and Laplace Transform Differentiation

This module establishes the Erlang survival probability identity and the higher-derivative
Laplace transform identity used in the derivations of the sensing and communication coverage
probabilities in Armeniakos et al. (`arXiv:2610.01368v1`, Section III, Propositions 1 and 2):

$$\mathbb{P}(H > c X) = \sum_{k=0}^{m-1} \frac{(-s_0)^k}{k!}
  \left.\frac{\mathrm{d}^k}{\mathrm{d}s^k} \mathcal{L}_X(s)\right|_{s = s_0},
  \qquad H \sim \mathrm{Gamma}(m, m),\; s_0 = m c > 0.$$

## Main declarations

* `laplaceTransformRV`: One-sided Laplace transform `s ↦ ∫ ω, Real.exp (-(s * X ω)) ∂μ`.
* `laplaceTransformRV_eq_mgf`: Identification `laplaceTransformRV μ X s = mgf X μ (-s)`.
* `iteratedDeriv_laplaceTransformRV`: Higher derivatives of `laplaceTransformRV` on `(0, ∞)`.
* `iteratedDeriv_congr_Ioi`: Congruence of `iteratedDeriv` at `s > 0` for functions agreeing on
  `Set.Ioi 0`.
* `erlang_survival_prob_eq_sum`: Survival probability of `Gamma(m, m)` for integer `m ≥ 1`.
* `erlang_survival_prob_eq_laplace_deriv_sum`, `erlang_survival_prob_div_eq_laplace_deriv_sum`,
  `erlang_survival_prob_zero_threshold`: Product-measure identities expressing
  `ℙ(s₀ * X < m * H)` and `ℙ(c * X < H)` in terms of derivatives of `laplaceTransformRV`.
-/

namespace Papers.arxiv_2610_01368

open MeasureTheory ProbabilityTheory
open scoped Topology

public section

noncomputable section

/-- One-sided Laplace transform `ℒ_X(s) = 𝔼[exp(-s X)]` of a real-valued random variable `X`
under a measure `μ`. -/
@[expose] def laplaceTransformRV {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(s * X ω)) ∂μ

theorem laplaceTransformRV_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    laplaceTransformRV μ X = fun s ↦ ∫ ω, Real.exp (-(s * X ω)) ∂μ :=
  rfl

@[simp, grind =]
theorem laplaceTransformRV_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (s : ℝ) :
    laplaceTransformRV μ X s = ∫ ω, Real.exp (-(s * X ω)) ∂μ :=
  rfl

/-- At `s = 0`, the one-sided Laplace transform of any random variable under a probability measure
equals `1`. -/
theorem laplaceTransformRV_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    laplaceTransformRV μ X 0 = 1 := by
  simp [laplaceTransformRV]

theorem laplaceTransformRV_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hXY : X =ᵐ[μ] Y) (s : ℝ) :
    laplaceTransformRV μ X s = laplaceTransformRV μ Y s := by
  refine integral_congr_ae ?_
  filter_upwards [hXY] with ω hω
  rw [hω]

/-- For a nonnegative random variable `X` and `s ≥ 0`, `ω ↦ exp(-(s * X ω))` is integrable. -/
theorem integrable_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : AEMeasurable X μ)
    (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-(s * X ω))) μ := by
  have haes : AEStronglyMeasurable (fun ω ↦ Real.exp (-(s * X ω))) μ := by
    simpa [neg_mul] using aemeasurable_exp_mul (-s) hX_meas
  refine Integrable.of_bound haes 1 ?_
  filter_upwards [hX_nonneg] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith

/-- The one-sided Laplace transform agrees identically with the moment generating function
evaluated at `-s`. -/
theorem laplaceTransformRV_eq_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (s : ℝ) :
    laplaceTransformRV μ X s = mgf X μ (-s) := by
  simp only [laplaceTransformRV, mgf, neg_mul]

/-- The open negative half-line `(-∞, 0)` lies in the interior of `integrableExpSet X μ`
for every a.e.-nonnegative random variable `X` on a probability space. -/
theorem Iio_zero_subset_interior_integrableExpSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : AEMeasurable X μ)
    (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω) :
    Set.Iio (0 : ℝ) ⊆ interior (integrableExpSet X μ) := by
  refine interior_maximal (Set.Iio_subset_Iic_self.trans ?_) isOpen_Iio
  intro t ht
  have hs : 0 ≤ -t := neg_nonneg.mpr ht
  change Integrable (fun ω ↦ Real.exp (t * X ω)) μ
  simpa [neg_mul] using integrable_exp_neg_mul hX_meas hX_nonneg hs

/-- If two functions `ℝ → ℝ` agree on `Set.Ioi 0`, their `k`-th iterated derivatives agree
at every `s > 0`. -/
theorem iteratedDeriv_congr_Ioi {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ioi 0))
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k f s = iteratedDeriv k g s :=
  (hfg.eventuallyEq_of_mem (Ioi_mem_nhds hs)).iteratedDeriv_eq k

/-- The `k`-th derivative of the one-sided Laplace transform of a nonnegative random variable at
`s > 0` equals `𝔼[(-X)^k exp(-s X)]`. -/
theorem iteratedDeriv_laplaceTransformRV {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : AEMeasurable X μ)
    (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k (laplaceTransformRV μ X) s =
      ∫ ω, (-(X ω)) ^ k * Real.exp (-(s * X ω)) ∂μ := by
  have hev : laplaceTransformRV μ X =ᶠ[𝓝 s] fun t ↦ mgf X μ (-t) :=
    Filter.Eventually.of_forall fun t ↦ laplaceTransformRV_eq_mgf μ X t
  have hmem : -s ∈ interior (integrableExpSet X μ) :=
    Iio_zero_subset_interior_integrableExpSet hX_meas hX_nonneg (neg_lt_zero.mpr hs)
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_comp_neg k (mgf X μ) s,
    ProbabilityTheory.iteratedDeriv_mgf hmem k, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hpow : (-1 : ℝ) ^ k * X ω ^ k = (-(X ω)) ^ k := by
    rw [← mul_pow, neg_one_mul]
  calc
    (-1 : ℝ) ^ k * (X ω ^ k * Real.exp (-s * X ω))
      = ((-1 : ℝ) ^ k * X ω ^ k) * Real.exp (-(s * X ω)) := by rw [neg_mul]; ring
    _ = (-(X ω)) ^ k * Real.exp (-(s * X ω)) := by rw [hpow]

/-- Multiplying the `k`-th derivative of `laplaceTransformRV μ X` at `s > 0` by `(-s)^k` yields
`𝔼[(s X)^k exp(-s X)]`. -/
theorem neg_pow_mul_iteratedDeriv_laplaceTransformRV {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : AEMeasurable X μ)
    (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (-s) ^ k * iteratedDeriv k (laplaceTransformRV μ X) s =
      ∫ ω, (s * X ω) ^ k * Real.exp (-(s * X ω)) ∂μ := by
  rw [iteratedDeriv_laplaceTransformRV hX_meas hX_nonneg k hs, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hpow : (-s) ^ k * (-(X ω)) ^ k = (s * X ω) ^ k := by
    rw [← mul_pow, neg_mul_neg]
  calc
    (-s) ^ k * ((-(X ω)) ^ k * Real.exp (-(s * X ω)))
      = ((-s) ^ k * (-(X ω)) ^ k) * Real.exp (-(s * X ω)) := by ring
    _ = (s * X ω) ^ k * Real.exp (-(s * X ω)) := by rw [hpow]

/-- Integrability of `ω ↦ (s * X ω)^k * exp(-(s * X ω))` for `s > 0` and `X ≥ 0` a.e. -/
theorem integrable_scaled_pow_mul_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : AEMeasurable X μ)
    (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun ω ↦ (s * X ω) ^ k * Real.exp (-(s * X ω))) μ := by
  have hmem : -s ∈ interior (integrableExpSet X μ) :=
    Iio_zero_subset_interior_integrableExpSet hX_meas hX_nonneg (neg_lt_zero.mpr hs)
  have hint := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem k
  simpa [mul_pow, mul_assoc, neg_mul] using hint.const_mul (s ^ k)

/-- Erlang survival probability identity: for an integer shape `m ≥ 1` and `x ≥ 0`,
`ℙ(H > x) = exp(-m x) ∑_{k=0}^{m-1} (m x)^k / k!` when `H ~ Gamma(m, m)`. -/
theorem erlang_survival_prob_eq_sum {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (gammaMeasure (m : ℝ) (m : ℝ)).real (Set.Ioi x) =
      Real.exp (-((m : ℝ) * x)) *
        ∑ k ∈ Finset.range m, ((m : ℝ) * x) ^ k / (k.factorial : ℝ) := by
  have hm_ne : m ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hmx : 0 ≤ (m : ℝ) * x := mul_nonneg hm_pos.le hx
  rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure hm_pos hm_pos x,
    TauCeti.regularizedGamma_natCast hm_ne hmx]
  ring

private lemma erlang_sum_le_one {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    Real.exp (-y) * ∑ k ∈ Finset.range m, y ^ k / (k.factorial : ℝ) ≤ 1 := by
  have hsum : ∑ k ∈ Finset.range m, y ^ k / (k.factorial : ℝ) ≤ Real.exp y :=
    Real.sum_le_exp_of_nonneg hy m
  calc
    Real.exp (-y) * ∑ k ∈ Finset.range m, y ^ k / (k.factorial : ℝ)
      ≤ Real.exp (-y) * Real.exp y := by gcongr
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma integrable_finset_sum_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun k hk ↦ hf k (by simp [hk]))

private lemma integral_finset_sum_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ ω, ∑ k ∈ s, f k ω ∂μ = ∑ k ∈ s, ∫ ω, f k ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (by simp)) (integrable_finset_sum_real s fun k hk ↦ hf k (by simp [hk])),
      ih fun k hk ↦ hf k (by simp [hk])]

/-- Product-measure Erlang survival identity: for `H ~ Gamma(m, m)` (`m ≥ 1`), an independent
nonnegative random variable `X` under `μ`, and `s₀ > 0`,
`ℙ(s₀ X < m H) = ∑_{k=0}^{m-1} ((-s₀)^k / k!) (d^k/ds^k ℒ_X)(s₀)`. -/
theorem erlang_survival_prob_eq_laplace_deriv_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : AEMeasurable X μ) (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {m : ℕ} (hm : 1 ≤ m) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ((gammaMeasure (m : ℝ) (m : ℝ)).prod μ).real
        {p : ℝ × Ω | s₀ * X p.2 < (m : ℝ) * p.1} =
      ∑ k ∈ Finset.range m, ((-s₀) ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k (laplaceTransformRV μ X) s₀ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have : IsProbabilityMeasure (gammaMeasure (m : ℝ) (m : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hm_pos hm_pos
  let X' : Ω → ℝ := hX_meas.mk X
  have hX'_meas : Measurable X' := hX_meas.measurable_mk
  have hXX' : X =ᵐ[μ] X' := hX_meas.ae_eq_mk
  have hX'_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X' ω := by
    filter_upwards [hX_nonneg, hXX'] with ω h0 heq
    rwa [← heq]
  let S : Set (ℝ × Ω) := {p : ℝ × Ω | s₀ * X p.2 < (m : ℝ) * p.1}
  let S' : Set (ℝ × Ω) := {p : ℝ × Ω | s₀ * X' p.2 < (m : ℝ) * p.1}
  have hS'_meas : MeasurableSet S' :=
    measurableSet_lt (measurable_const.mul (hX'_meas.comp measurable_snd))
      (measurable_const.mul measurable_fst)
  have hSS' : S =ᵐ[(gammaMeasure (m : ℝ) (m : ℝ)).prod μ] S' := by
    have hae_snd : (fun p : ℝ × Ω ↦ X p.2) =ᵐ[(gammaMeasure (m : ℝ) (m : ℝ)).prod μ]
        (fun p : ℝ × Ω ↦ X' p.2) :=
      measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp hXX'
    filter_upwards [hae_snd] with p hp
    simp only [S, S', Set.mem_ofPred_eq, hp]
  let g : Ω → ℝ := fun ω ↦
    Real.exp (-(s₀ * max (X' ω) 0)) *
      ∑ k ∈ Finset.range m, (s₀ * max (X' ω) 0) ^ k / (k.factorial : ℝ)
  have hg_meas : Measurable g := by
    unfold g
    fun_prop
  have hg_bound : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
    have hy : 0 ≤ s₀ * max (X' ω) 0 := mul_nonneg hs₀.le (le_max_right _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun k _ ↦ by positivity))]
    exact erlang_sum_le_one hy m
  have hg_int : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hg_bound)
  let f_inner : Ω → ℝ := fun ω ↦
    (gammaMeasure (m : ℝ) (m : ℝ)).real (Set.Ioi ((s₀ / (m : ℝ)) * X' ω))
  have h_fg : f_inner =ᵐ[μ] g := by
    filter_upwards [hX'_nonneg] with ω hω
    have hx : 0 ≤ (s₀ / (m : ℝ)) * X' ω := mul_nonneg (div_nonneg hs₀.le hm_pos.le) hω
    have hmul : (m : ℝ) * ((s₀ / (m : ℝ)) * X' ω) = s₀ * X' ω := by
      field_simp [hm_pos.ne']
    simp only [f_inner, g, erlang_survival_prob_eq_sum hm hx, hmul, max_eq_left hω]
  have h_real_eq : ((gammaMeasure (m : ℝ) (m : ℝ)).prod μ).real S = ∫ ω, g ω ∂μ := by
    rw [measureReal_congr hSS', Measure.real_def, Measure.prod_apply_symm hS'_meas]
    have h_inner : ∀ ω,
        (gammaMeasure (m : ℝ) (m : ℝ)) ((fun h : ℝ ↦ (h, ω)) ⁻¹' S') =
          ENNReal.ofReal (f_inner ω) := fun ω ↦ by
      have hpre : (fun h : ℝ ↦ (h, ω)) ⁻¹' S' = Set.Ioi ((s₀ / (m : ℝ)) * X' ω) := by
        ext h
        simp only [S', Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos, mul_comm h (m : ℝ)]
      simp only [f_inner, hpre, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [h_inner]
    rw [← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ measureReal_nonneg)
      (hg_int.aestronglyMeasurable.congr h_fg.symm), integral_congr_ae h_fg]
  have h_g_ae : g =ᵐ[μ] fun ω ↦
      ∑ k ∈ Finset.range m, (1 / (k.factorial : ℝ)) *
        ((s₀ * X ω) ^ k * Real.exp (-(s₀ * X ω))) := by
    filter_upwards [hX'_nonneg, hXX'] with ω hω heq
    simp only [g, max_eq_left hω]
    rw [← heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h_real_eq, integral_congr_ae h_g_ae, integral_finset_sum_real]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← neg_pow_mul_iteratedDeriv_laplaceTransformRV hX_meas hX_nonneg k hs₀]
    ring
  · intro k _
    exact (integrable_scaled_pow_mul_exp_neg_mul hX_meas hX_nonneg k hs₀).const_mul _

/-- Rescaled Erlang survival identity: for `H ~ Gamma(m, m)` (`m ≥ 1`), an independent
nonnegative random variable `X` under `μ`, and `c > 0`,
`ℙ(c X < H) = ∑_{k=0}^{m-1} ((-m c)^k / k!) (d^k/ds^k ℒ_X)(m c)`. -/
theorem erlang_survival_prob_div_eq_laplace_deriv_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : AEMeasurable X μ) (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    ((gammaMeasure (m : ℝ) (m : ℝ)).prod μ).real
        {p : ℝ × Ω | c * X p.2 < p.1} =
      ∑ k ∈ Finset.range m, ((-((m : ℝ) * c)) ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k (laplaceTransformRV μ X) ((m : ℝ) * c) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hs₀ : 0 < (m : ℝ) * c := mul_pos hm_pos hc
  have hset : {p : ℝ × Ω | c * X p.2 < p.1} =
      {p : ℝ × Ω | ((m : ℝ) * c) * X p.2 < (m : ℝ) * p.1} := by
    ext p
    simp only [Set.mem_ofPred_eq, mul_assoc]
    exact (mul_lt_mul_iff_of_pos_left hm_pos).symm
  rw [hset]
  exact erlang_survival_prob_eq_laplace_deriv_sum hX_meas hX_nonneg hm hs₀

/-- Zero-threshold boundary case (`s₀ = 0`): for `H ~ Gamma(m, m)` (`m ≥ 1`) and any probability
measure `μ`, `ℙ(0 * X < m * H) = 1`. -/
theorem erlang_survival_prob_zero_threshold {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    ((gammaMeasure (m : ℝ) (m : ℝ)).prod μ).real
        {p : ℝ × Ω | (0 : ℝ) * X p.2 < (m : ℝ) * p.1} = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have : IsProbabilityMeasure (gammaMeasure (m : ℝ) (m : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hm_pos hm_pos
  have hset : {p : ℝ × Ω | (0 : ℝ) * X p.2 < (m : ℝ) * p.1} =
      Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Ω) := by
    ext p
    simp only [zero_mul, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
    exact mul_pos_iff_of_pos_left hm_pos
  have h0 : (gammaMeasure (m : ℝ) (m : ℝ)).real (Set.Ioi 0) = 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.succ_le_iff.mp hm))
    rw [erlang_survival_prob_eq_sum hm le_rfl]
    simp [Finset.sum_range_succ']
  rw [hset, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
  change (gammaMeasure (m : ℝ) (m : ℝ)).real (Set.Ioi 0) * μ.real Set.univ = 1
  rw [h0, probReal_univ, mul_one]

end

end

end Papers.arxiv_2610_01368
