module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, Saleh Kemal, John S.
   Baras, Calin Belta, "Belief-Informed Hybrid Control with Almost-Sure Target-Set Convergence",
   arXiv:2610.07674 (v1), https://arxiv.org/abs/2610.07674v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2610_07674.Basic
public import Papers.arxiv_2610_07674.ExactConvergence
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-!
# Finite-Sample Action Selection and Summable Error Bound

This module formalizes Section 4.1 (`sec:sampling`, Proposition 1 `prop:sample`) of Enwerem,
Kemal, Baras, and Belta (`arXiv:2610.07674v1`), extending almost-sure target-set convergence and
expected entry-time bounds from exact posterior means to upper confidence bound (UCB) estimates
computed from bounded Monte Carlo model samples under an approximate belief.

## Main declarations

- `abs_postMean_sub_le_of_probTvDist`: total variation sensitivity bound
  $|\mu(s, b, a) - \mu(s, \widehat{b}, a)| \le V_{\max} d_{\mathrm{TV}}(b, \widehat{b})$ with
  respect to canonical `ProbabilityTheory.probTvDist` when $0 \le V \le V_{\max}$.
- `sampleMean` & `ucbValue`: empirical sample mean $\overline{Y}_{a,n}$ and UCB estimate
  $U_{k,a,n}$ (`eq:ucb`).
- `hoeffding_ucb_single_le`, `ucb_uniform_coverage`, & `ucb_uniform_coverage_of_probTvDist`:
  single-pair Hoeffding tail bound and anytime uniform coverage probability bound
  $\mathbb{P}(\mu_k(a) \le U_{k,a,n}\ \forall a, n) \ge 1 - \delta_k$ (`eq:coverage`).
- `IsSampledClosedLoopAdmissible`, `IsSampledClosedLoopAdmissible.condExp_W_le`,
  `IsSampledClosedLoopAdmissible.isAlmostSupermartingale`,
  `IsSampledClosedLoopAdmissible.tsum_expectation_V_le`,
  `IsSampledClosedLoopAdmissible.ae_tendsto_infDist_zero`, &
  `IsSampledClosedLoopAdmissible.expectation_entryTime_le`: Proposition 1 (`prop:sample`),
  establishing the sampled conditional drift inequality (`eq:sample-drift`), the summable
  sampling error bound (`eq:samplebound`), almost-sure target-set convergence
  $d_{\mathcal{A}}(s_k) \to 0$, and the expected neighborhood-entry time bound with numerator
  $\mathbb{E}[V(s_0)] + B_0 + V_{\max}\Delta$.
- `canonicalDeltaSchedule` & `tsum_canonicalDeltaSchedule`: the canonical schedule
  $\delta_k = \Delta / [(k+1)(k+2)]$ for $0 < \Delta < 1$ satisfying $\sum_{k=0}^\infty \delta_k =
  \Delta$.

## Source correspondence

- `main_arxiv.tex`: `abs_postMean_sub_le_of_probTvDist`, `sampleMean`,
  `ucbValue`.
- `main_arxiv.tex`: `hoeffding_ucb_single_le`, `ucb_uniform_coverage`,
  `ucb_uniform_coverage_of_probTvDist`.
- `main_arxiv.tex`:
  `IsSampledClosedLoopAdmissible`, `condExp_W_le_on_cov_of_ucb`,
  `IsSampledClosedLoopAdmissible.condExp_W_le`,
  `IsSampledClosedLoopAdmissible.isAlmostSupermartingale`,
  `IsSampledClosedLoopAdmissible.tsum_expectation_V_le`,
  `IsSampledClosedLoopAdmissible.ae_tendsto_infDist_zero`,
  `IsSampledClosedLoopAdmissible.expectation_entryTime_le`.
- `main_arxiv.tex` (Section 4.1 closing remark): `canonicalDeltaSchedule`,
  `canonicalDeltaSchedule_mem_Ioo`, `tsum_canonicalDeltaSchedule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_07674

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

section TotalVariationShift

variable {Θ : Type*} [MeasurableSpace Θ]

private lemma postMean_sub_le_of_probTvDist {S O A : Type*} [MeasurableSpace S]
    [MeasurableSpace O] [MeasurableSpace A]
    (P : ProbabilityTheory.Kernel (Θ × S × A) (S × O))
    [ProbabilityTheory.IsMarkovKernel P]
    (V : S → ℝ) {V_max : ℝ} (hV_meas : Measurable V) (hV_nonneg : ∀ s', 0 ≤ V s')
    (hV_max : ∀ s', V s' ≤ V_max) (s : S) (b b' : Measure Θ)
    [IsProbabilityMeasure b] [IsProbabilityMeasure b'] (a : A) :
    postMean P V s b a - postMean P V s b' a ≤ V_max * ProbabilityTheory.probTvDist b b' := by
  have hVmax0 : 0 ≤ V_max := (hV_nonneg s).trans (hV_max s)
  let K : ProbabilityTheory.Kernel Θ (S × O) :=
    P.comap (fun θ ↦ (θ, s, a)) (measurable_id.prodMk measurable_const)
  let g : Θ → ℝ := fun θ ↦ ∫ y, V y.1 ∂P (θ, s, a)
  have hg_meas : StronglyMeasurable g :=
    ((hV_meas.comp measurable_fst).comp
      measurable_snd).stronglyMeasurable.integral_kernel_prod_right
      (f := fun (_ : Θ) (y : S × O) ↦ V y.1) (κ := K)
  have hg_nonneg : ∀ θ, 0 ≤ g θ := fun θ ↦ integral_nonneg fun y ↦ hV_nonneg y.1
  have hg_le : ∀ θ, g θ ≤ V_max := fun θ ↦ by
    have hint : Integrable (fun y : S × O ↦ V y.1) (P (θ, s, a)) :=
      Integrable.of_bound (hV_meas.comp measurable_fst).aestronglyMeasurable V_max
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hV_nonneg y.1)]; exact hV_max y.1)
    calc g θ ≤ ∫ _, V_max ∂P (θ, s, a) :=
          integral_mono hint (integrable_const V_max) fun y ↦ hV_max y.1
      _ = V_max := by simp
  have hg_int : ∀ (μ : Measure Θ) [IsProbabilityMeasure μ], Integrable g μ := fun μ _ ↦
    Integrable.of_bound hg_meas.aestronglyMeasurable V_max (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg θ)]; exact hg_le θ)
  have hpm : ∀ (μ : Measure Θ) [IsProbabilityMeasure μ], postMean P V s μ a = ∫ θ, g θ ∂μ :=
    fun μ _ ↦ integral_predictiveMeasure P μ s a (hV_meas.comp measurable_fst).stronglyMeasurable
      ⟨V_max, fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hV_nonneg y.1)]; exact hV_max y.1⟩
  obtain ⟨E, hHahn⟩ := exists_isHahnDecomposition b b'
  have hE : MeasurableSet E := hHahn.measurableSet
  have h_on_E : ∫ θ in E, g θ ∂b ≤ ∫ θ in E, g θ ∂b' :=
    integral_mono_measure hHahn.le_on (Eventually.of_forall hg_nonneg) (hg_int b').integrableOn
  have h_compl_sub : ∫ θ in Eᶜ, (V_max - g θ) ∂b' ≤ ∫ θ in Eᶜ, (V_max - g θ) ∂b :=
    integral_mono_measure hHahn.ge_on_compl
      (Eventually.of_forall fun θ ↦ sub_nonneg.mpr (hg_le θ))
      ((integrable_const V_max).sub (hg_int b).integrableOn)
  rw [integral_sub (integrable_const V_max) (hg_int b').integrableOn,
    integral_sub (integrable_const V_max) (hg_int b).integrableOn,
    integral_const, integral_const] at h_compl_sub
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at h_compl_sub
  have h_on_compl : ∫ θ in Eᶜ, g θ ∂b - ∫ θ in Eᶜ, g θ ∂b' ≤ V_max * (b.real Eᶜ - b'.real Eᶜ) := by
    simp only [Measure.real]; linarith
  rw [hpm b, hpm b', ← integral_add_compl hE (hg_int b), ← integral_add_compl hE (hg_int b')]
  calc (∫ θ in E, g θ ∂b + ∫ θ in Eᶜ, g θ ∂b) - (∫ θ in E, g θ ∂b' + ∫ θ in Eᶜ, g θ ∂b')
      = (∫ θ in E, g θ ∂b - ∫ θ in E, g θ ∂b') +
          (∫ θ in Eᶜ, g θ ∂b - ∫ θ in Eᶜ, g θ ∂b') := by ring
    _ ≤ V_max * (b.real Eᶜ - b'.real Eᶜ) := by linarith
    _ ≤ V_max * |b.real Eᶜ - b'.real Eᶜ| := mul_le_mul_of_nonneg_left (le_abs_self _) hVmax0
    _ ≤ V_max * ProbabilityTheory.probTvDist b b' :=
      mul_le_mul_of_nonneg_left
        (ProbabilityTheory.abs_measureReal_sub_le_probTvDist b b' hE.compl) hVmax0

/-- Total variation sensitivity bound on posterior expected endpoint progress (`eq:ucb` prose):
if $0 \le V(s') \le V_{\max}$ for all $s' \in S$, then
$|\mu(s, b, a) - \mu(s, \widehat{b}, a)| \le V_{\max} d_{\mathrm{TV}}(b, \widehat{b})$. -/
theorem abs_postMean_sub_le_of_probTvDist {S O A : Type*} [MeasurableSpace S]
    [MeasurableSpace O] [MeasurableSpace A]
    (P : ProbabilityTheory.Kernel (Θ × S × A) (S × O))
    [ProbabilityTheory.IsMarkovKernel P]
    (V : S → ℝ) {V_max : ℝ} (hV_meas : Measurable V) (hV_nonneg : ∀ s', 0 ≤ V s')
    (hV_max : ∀ s', V s' ≤ V_max) (s : S) (b b' : Measure Θ)
    [IsProbabilityMeasure b] [IsProbabilityMeasure b'] (a : A) :
    |postMean P V s b a - postMean P V s b' a| ≤ V_max * ProbabilityTheory.probTvDist b b' := by
  refine abs_le.mpr ⟨?_, postMean_sub_le_of_probTvDist P V hV_meas hV_nonneg hV_max s b b' a⟩
  have hsym := postMean_sub_le_of_probTvDist P V hV_meas hV_nonneg hV_max s b' b a
  rw [ProbabilityTheory.probTvDist_comm] at hsym
  linarith

end TotalVariationShift

section UCBAndConcentration

/-- Empirical sample mean $\overline{Y}_{a,n} = n^{-1} \sum_{i=0}^{n-1} Y_{a,i}$. -/
@[expose]
noncomputable def sampleMean {A Ω : Type*} (Y : A → ℕ → Ω → ℝ)
    (a : A) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y a i ω

lemma sampleMean_def {A Ω : Type*} (Y : A → ℕ → Ω → ℝ)
    (a : A) (n : ℕ) (ω : Ω) :
    sampleMean Y a n ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y a i ω :=
  rfl

/-- Upper confidence bound $U_{k,a,n}$ (`eq:ucb`) on the posterior expected endpoint progress
computed from $n$ model samples with error budget $\delta$ and total variation tolerance $\eta$. -/
@[expose]
noncomputable def ucbValue {A Ω : Type*} (V_max : ℝ) (M : ℕ) (δ η : ℝ)
    (Y : A → ℕ → Ω → ℝ) (a : A) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean Y a n ω +
    V_max * (Real.sqrt (Real.log ((M : ℝ) * n * (n + 1) / δ) / (2 * n)) + η)

lemma ucbValue_def {A Ω : Type*} (V_max : ℝ) (M : ℕ) (δ η : ℝ)
    (Y : A → ℕ → Ω → ℝ) (a : A) (n : ℕ) (ω : Ω) :
    ucbValue V_max M δ η Y a n ω =
      sampleMean Y a n ω +
        V_max * (Real.sqrt (Real.log ((M : ℝ) * n * (n + 1) / δ) / (2 * n)) + η) :=
  rfl

/-- Single-action, single-sample-count Hoeffding concentration bound for `ucbValue`: when
$Y_{a,i} \in [0, V_{\max}]$ are independent with common mean $\widehat{\mu}$ satisfying
$|\mu_{\mathrm{true}} - \widehat{\mu}| \le V_{\max} \eta$, the failure event
$U_{k,a,n} < \mu_{\mathrm{true}}$ has probability at most $\delta / [M n (n + 1)]$. -/
theorem hoeffding_ucb_single_le {A Ω : Type*} {m₀ : MeasurableSpace Ω} {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {V_max δ η μ_hat μ_true : ℝ} {M n : ℕ}
    (hV_max : 0 ≤ V_max) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Y : A → ℕ → Ω → ℝ} {a : A}
    (hY_meas : ∀ i, AEMeasurable (Y a i) ℙ)
    (hY_bdd : ∀ i, ∀ᵐ ω ∂ℙ, Y a i ω ∈ Set.Icc 0 V_max)
    (hY_mean : ∀ i, ∫ ω, Y a i ω ∂ℙ = μ_hat)
    (hY_indep : ProbabilityTheory.iIndepFun (Y a) ℙ)
    (hμ_shift : |μ_true - μ_hat| ≤ V_max * η) :
    ℙ.real {ω | ucbValue V_max M δ η Y a n ω < μ_true} ≤ δ / ((M : ℝ) * n * (n + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : 0 < (M : ℝ) * n * (n + 1) := by positivity
  have harg_gt_one : 1 < (M : ℝ) * n * (n + 1) / δ := by
    rw [one_lt_div hδ0]
    have hMn : (1 : ℝ) ≤ (M : ℝ) * n := by nlinarith
    have h2 : (2 : ℝ) ≤ (M : ℝ) * n * (n + 1) := by nlinarith
    linarith
  have hlog_pos : 0 < Real.log ((M : ℝ) * n * (n + 1) / δ) := Real.log_pos harg_gt_one
  have hquot_nonneg : 0 ≤ Real.log ((M : ℝ) * n * (n + 1) / δ) / (2 * n) := by positivity
  let rad : ℝ := V_max * Real.sqrt (Real.log ((M : ℝ) * n * (n + 1) / δ) / (2 * n))
  have hrad_nonneg : 0 ≤ rad := mul_nonneg hV_max (Real.sqrt_nonneg _)
  let X : ℕ → Ω → ℝ := fun i ω ↦ μ_hat - Y a i ω
  have hX_subG : ∀ i < n,
      ProbabilityTheory.HasSubgaussianMGF (X i) ((⟨V_max, hV_max⟩ / 2) ^ 2) ℙ := by
    intro i _
    have hXi_meas : AEMeasurable (X i) ℙ := measurable_const.aemeasurable.sub (hY_meas i)
    have hXi_bdd : ∀ᵐ ω ∂ℙ, X i ω ∈ Set.Icc (μ_hat - V_max) μ_hat := by
      filter_upwards [hY_bdd i] with ω ⟨h0, h1⟩
      exact ⟨sub_le_sub_left h1 μ_hat, sub_le_self μ_hat h0⟩
    have hXi_zero : ∫ ω, X i ω ∂ℙ = 0 := by
      have hint : Integrable (Y a i) ℙ := Integrable.of_mem_Icc 0 V_max (hY_meas i) (hY_bdd i)
      simp only [X, integral_sub (integrable_const μ_hat) hint, integral_const, probReal_univ,
        one_smul, hY_mean i, sub_self]
    have hsub :=
      ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hXi_meas hXi_bdd hXi_zero
    have hnn : ‖μ_hat - (μ_hat - V_max)‖₊ = ⟨V_max, hV_max⟩ :=
      Subtype.ext (by simp [sub_sub_cancel, Real.norm_of_nonneg hV_max])
    rwa [hnn] at hsub
  have hX_indep : ProbabilityTheory.iIndepFun X ℙ :=
    hY_indep.comp (fun _ y ↦ μ_hat - y) (fun _ ↦ measurable_const.sub measurable_id)
  rcases eq_or_lt_of_le hV_max with rfl | hV_pos
  · have hY0 : ∀ i, ∀ᵐ ω ∂ℙ, Y a i ω = 0 := fun i ↦ by
      filter_upwards [hY_bdd i] with ω ⟨h0, h1⟩; exact le_antisymm h1 h0
    have hμhat0 : μ_hat = 0 := by rw [← hY_mean 0]; exact integral_eq_zero_of_ae (hY0 0)
    have hμtrue0 : μ_true = 0 := by
      have h1 := hμ_shift; rw [hμhat0, sub_zero, zero_mul, abs_nonpos_iff] at h1; exact h1
    have hae_not : ∀ᵐ ω ∂ℙ, ¬ (ucbValue 0 M δ η Y a n ω < μ_true) := by
      filter_upwards [ae_all_iff.mpr hY0] with ω hω
      simp [ucbValue, sampleMean, hω, hμtrue0]
    have hzero : ℙ {ω | ucbValue 0 M δ η Y a n ω < μ_true} = 0 := by
      simpa only [ae_iff, not_not] using hae_not
    simp [measureReal_def, hzero, div_nonneg hδ0.le hden_pos.le]
  · have hsub_event :
        {ω | ucbValue V_max M δ η Y a n ω < μ_true} ⊆
          {ω | (n : ℝ) * rad ≤ ∑ i ∈ Finset.range n, X i ω} := by
      intro ω hω
      dsimp only [Set.mem_ofPred_eq, ucbValue, sampleMean] at hω
      rw [mul_add] at hω
      have hμ_le : μ_true - V_max * η ≤ μ_hat := by have h1 := (abs_le.mp hμ_shift).2; linarith
      have hmean_lt : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y a i ω + rad < μ_hat := by linarith
      have hmul : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y a i ω + rad) < (n : ℝ) * μ_hat :=
        mul_lt_mul_of_pos_left hmean_lt hn_pos
      rw [mul_add, mul_inv_cancel_left₀ hn_pos.ne'] at hmul
      simp only [Set.mem_ofPred_eq, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      linarith
    have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      hX_indep hX_subG (mul_nonneg hn_pos.le hrad_nonneg)
    refine (measureReal_mono hsub_event).trans (hhoeff.trans ?_)
    have hcoe : (((⟨V_max, hV_max⟩ / 2) ^ 2 : ℝ≥0) : ℝ) = (V_max / 2) ^ 2 := by push_cast; rfl
    have hexp_eq :
        -((n : ℝ) * rad) ^ 2 / (2 * (n : ℝ) * (((⟨V_max, hV_max⟩ / 2) ^ 2 : ℝ≥0) : ℝ)) =
          -Real.log ((M : ℝ) * n * (n + 1) / δ) := by
      have hrad_sq :
          rad ^ 2 = V_max ^ 2 * (Real.log ((M : ℝ) * n * (n + 1) / δ) / (2 * n)) := by
        dsimp [rad]; rw [mul_pow, Real.sq_sqrt hquot_nonneg]
      rw [hcoe, mul_pow, hrad_sq]
      field_simp [hn_pos.ne', hV_pos.ne']
    rw [hexp_eq, Real.exp_neg, Real.exp_log (div_pos hden_pos hδ0)]
    exact (inv_div ((M : ℝ) * n * (n + 1)) δ).le

private lemma hasSum_inv_succ_mul_add_two :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) * (n + 2))⁻¹) 1 := by
  have hterm : ∀ n : ℕ, ((n + 1 : ℝ) * (n + 2))⁻¹ = (n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ := fun n ↦ by
    have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  simp_rw [hterm]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by rw [← hterm]; positivity)]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹) =
      1 - (N + 1 : ℝ)⁻¹ := fun N ↦ by
    have hshift : ∀ n : ℕ, (n + 1 + 1 : ℝ)⁻¹ = (n + 2 : ℝ)⁻¹ := fun n ↦ by ring
    simpa [hshift] using Finset.sum_range_sub' (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) N
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub htend

/-- Anytime uniform UCB coverage probability bound (`eq:coverage`): over a finite action catalog
`acts` with `acts.card ≤ M` and all sample sizes `n ≥ 1`,
$\mathbb{P}(\mu_{\mathrm{true}}(a) \le U_{k,a,n}\ \forall a \in \mathcal{U}, \forall n \ge 1) \ge
1 - \delta$. -/
theorem ucb_uniform_coverage {A Ω : Type*} {m₀ : MeasurableSpace Ω} {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {V_max δ η : ℝ} {M : ℕ} {acts : Finset A}
    (hV_max : 0 ≤ V_max) (hM : 1 ≤ M) (hacts : acts.card ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Y : A → ℕ → Ω → ℝ} {μ_hat μ_true : A → ℝ}
    (hY_meas : ∀ a ∈ acts, ∀ i, AEMeasurable (Y a i) ℙ)
    (hY_bdd : ∀ a ∈ acts, ∀ i, ∀ᵐ ω ∂ℙ, Y a i ω ∈ Set.Icc 0 V_max)
    (hY_mean : ∀ a ∈ acts, ∀ i, ∫ ω, Y a i ω ∂ℙ = μ_hat a)
    (hY_indep : ∀ a ∈ acts, ProbabilityTheory.iIndepFun (Y a) ℙ)
    (hμ_shift : ∀ a ∈ acts, |μ_true a - μ_hat a| ≤ V_max * η) :
    1 - δ ≤ ℙ.real {ω | ∀ a ∈ acts, ∀ n ≥ 1, μ_true a ≤ ucbValue V_max M δ η Y a n ω} := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let E_good : Set Ω := {ω | ∀ a ∈ acts, ∀ n ≥ 1, μ_true a ≤ ucbValue V_max M δ η Y a n ω}
  let E_bad : A → ℕ → Set Ω := fun a n ↦ {ω | ucbValue V_max M δ η Y a (n + 1) ω < μ_true a}
  have hcompl : E_goodᶜ ⊆ ⋃ a ∈ acts, ⋃ n : ℕ, E_bad a n := by
    intro ω hω
    simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨a, ha, n, hn1, hlt⟩ := hω
    refine Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion.mpr ⟨n - 1, ?_⟩⟩
    have hneq : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    simp only [E_bad, Set.mem_ofPred_eq, hneq]; exact hlt
  have hbad_pair : ∀ a ∈ acts, ∀ n : ℕ,
      ℙ (E_bad a n) ≤ ENNReal.ofReal (δ / ((M : ℝ) * (n + 1) * (n + 2))) := by
    intro a ha n
    have hsingle := hoeffding_ucb_single_le hV_max hM (Nat.succ_pos n) hδ0 hδ1
      (hY_meas a ha) (hY_bdd a ha) (hY_mean a ha) (hY_indep a ha) (hμ_shift a ha)
    have hcast' : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hcast : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [hcast', hcast] at hsingle
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hsingle
  have hbad_act : ∀ a ∈ acts, ℙ (⋃ n : ℕ, E_bad a n) ≤ ENNReal.ofReal (δ / (M : ℝ)) := by
    intro a ha
    have hterm_eq : ∀ n : ℕ,
        δ / ((M : ℝ) * (n + 1) * (n + 2)) = (δ / (M : ℝ)) * ((n + 1 : ℝ) * (n + 2))⁻¹ := fun n ↦ by
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hhs : HasSum (fun n : ℕ ↦ δ / ((M : ℝ) * (n + 1) * (n + 2))) (δ / (M : ℝ)) := by
      simpa [mul_one] using (hasSum_inv_succ_mul_add_two.mul_left (δ / (M : ℝ))).congr_fun hterm_eq
    calc ℙ (⋃ n : ℕ, E_bad a n) ≤ ∑' n : ℕ, ℙ (E_bad a n) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (δ / ((M : ℝ) * (n + 1) * (n + 2))) :=
        tsum_le_tsum (hbad_pair a ha)
      _ = ENNReal.ofReal (∑' n : ℕ, δ / ((M : ℝ) * (n + 1) * (n + 2))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hhs.summable).symm
      _ = ENNReal.ofReal (δ / (M : ℝ)) := by rw [hhs.tsum_eq]
  have hcompl_le : ℙ E_goodᶜ ≤ ENNReal.ofReal δ := by
    calc ℙ E_goodᶜ ≤ ℙ (⋃ a ∈ acts, ⋃ n : ℕ, E_bad a n) := measure_mono hcompl
      _ ≤ ∑ a ∈ acts, ℙ (⋃ n : ℕ, E_bad a n) := measure_biUnion_finset_le acts _
      _ ≤ ∑ _ ∈ acts, ENNReal.ofReal (δ / (M : ℝ)) := Finset.sum_le_sum hbad_act
      _ = ENNReal.ofReal ((acts.card : ℝ) * (δ / (M : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((M : ℝ) * (δ / (M : ℝ))) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hacts) (by positivity))
      _ = ENNReal.ofReal δ := by rw [mul_div_cancel₀ _ hM_pos.ne']
  have huniv : (1 : ℝ≥0∞) ≤ ℙ E_good + ENNReal.ofReal δ := by
    calc (1 : ℝ≥0∞) = ℙ Set.univ := measure_univ.symm
      _ = ℙ (E_good ∪ E_goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ ℙ E_good + ℙ E_goodᶜ := measure_union_le _ _
      _ ≤ ℙ E_good + ENNReal.ofReal δ := add_le_add_right hcompl_le _
  have huniv_real : 1 ≤ ℙ.real E_good + δ := by
    have hfin : ℙ E_good + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top ℙ E_good, ENNReal.ofReal_ne_top⟩
    have htoReal := ENNReal.toReal_mono hfin huniv
    simpa [measureReal_def, ENNReal.toReal_add (measure_ne_top ℙ E_good) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ0.le] using htoReal
  linarith

/-- Uniform UCB coverage (`eq:coverage`) for posterior means under approximate belief $\widehat{b}$
satisfying $d_{\mathrm{TV}}(b, \widehat{b}) \le \eta$. -/
theorem ucb_uniform_coverage_of_probTvDist {Θ S O A Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
    {m₀ : MeasurableSpace Ω} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (P : ProbabilityTheory.Kernel (Θ × S × A) (S × O)) [ProbabilityTheory.IsMarkovKernel P]
    {V : S → ℝ} {V_max δ η : ℝ} {M : ℕ} {acts : Finset A}
    (hV_meas : Measurable V) (hV_nonneg : ∀ s', 0 ≤ V s') (hV_max : ∀ s', V s' ≤ V_max)
    (hM : 1 ≤ M) (hacts : acts.card ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (s : S) (b b' : Measure Θ) [IsProbabilityMeasure b] [IsProbabilityMeasure b']
    (htv : ProbabilityTheory.probTvDist b b' ≤ η) {Y : A → ℕ → Ω → ℝ}
    (hY_meas : ∀ a ∈ acts, ∀ i, AEMeasurable (Y a i) ℙ)
    (hY_bdd : ∀ a ∈ acts, ∀ i, ∀ᵐ ω ∂ℙ, Y a i ω ∈ Set.Icc 0 V_max)
    (hY_mean : ∀ a ∈ acts, ∀ i, ∫ ω, Y a i ω ∂ℙ = postMean P V s b' a)
    (hY_indep : ∀ a ∈ acts, ProbabilityTheory.iIndepFun (Y a) ℙ) :
    1 - δ ≤ ℙ.real {ω | ∀ a ∈ acts, ∀ n ≥ 1,
      postMean P V s b a ≤ ucbValue V_max M δ η Y a n ω} := by
  have hVmax0 : 0 ≤ V_max := (hV_nonneg s).trans (hV_max s)
  refine ucb_uniform_coverage hVmax0 hM hacts hδ0 hδ1 hY_meas hY_bdd hY_mean hY_indep fun a _ ↦ ?_
  exact (abs_postMean_sub_le_of_probTvDist P V hV_meas hV_nonneg hV_max s b b' a).trans
    (mul_le_mul_of_nonneg_left htv hVmax0)

end UCBAndConcentration

section SampledConvergence

variable {Ω S : Type*} {m₀ : MeasurableSpace Ω}

/-- Closed-loop sampled admissibility for UCB-based action selection (`prop:sample`):
captures bounded progress $0 \le V(s') \le V_{\max}$, decrease fraction $c \in (0, 1]$, slack
budget update $B_{k+1} = B_k - \varepsilon_k$ with $0 \le \varepsilon_k \le B_k$, extended
computational-stream $\sigma$-algebras $\mathcal{G}_k \supseteq \mathcal{F}_k$, conditional
expected decrease on the UCB coverage event $E_{\mathrm{cov},k}$, and conditional failure-event
probability bound $\mathbb{P}(E_{\mathrm{cov},k}^c \mid \mathcal{F}_k) \le \delta_k$. -/
structure IsSampledClosedLoopAdmissible (ℱ : Filtration ℕ m₀) (𝒢 : ℕ → MeasurableSpace Ω)
    (ℙ : Measure Ω) (V : S → ℝ) (V_max c B₀ : ℝ)
    (s : ℕ → Ω → S) (B ε δ : ℕ → Ω → ℝ) (E_cov : ℕ → Set Ω) : Prop where
  sub_filtration : ∀ k, ℱ k ≤ 𝒢 k
  le_ambient : ∀ k, 𝒢 k ≤ m₀
  c_pos : 0 < c
  c_le_one : c ≤ 1
  B₀_nonneg : 0 ≤ B₀
  V_max_nonneg : 0 ≤ V_max
  V_nonneg : ∀ x, 0 ≤ V x
  V_le_max : ∀ x, V x ≤ V_max
  adapted_V : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ V (s k ω))
  adapted_B : ∀ k, StronglyMeasurable[ℱ k] (B k)
  adapted_δ : ∀ k, StronglyMeasurable[ℱ k] (δ k)
  meas_G_B_succ : ∀ k, StronglyMeasurable[𝒢 k] (B (k + 1))
  meas_G_E_cov : ∀ k, MeasurableSet[𝒢 k] (E_cov k)
  integrable_V : ∀ k, Integrable (fun ω ↦ V (s k ω)) ℙ
  integrable_B : ∀ k, Integrable (B k) ℙ
  integrable_ε : ∀ k, Integrable (ε k) ℙ
  integrable_δ : ∀ k, Integrable (δ k) ℙ
  B_zero : ∀ ω, B 0 ω = B₀
  B_succ : ∀ k ω, B (k + 1) ω = B k ω - ε k ω
  ε_nonneg : ∀ k ω, 0 ≤ ε k ω
  ε_le_B : ∀ k ω, ε k ω ≤ B k ω
  δ_nonneg : ∀ k ω, 0 ≤ δ k ω
  drift_on_cov : ∀ k, ∀ᵐ ω ∂ℙ, ω ∈ E_cov k →
    ℙ[fun ω' ↦ V (s (k + 1) ω') + B (k + 1) ω' | 𝒢 k] ω ≤ V (s k ω) + B k ω - c * V (s k ω)
  condProb_compl_le : ∀ k, ℙ[(E_cov k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ≤ᵐ[ℙ] δ k

/-- On the UCB coverage event $\mu_k(a_k) \le U_{k,a_k,n_k}$, setting
$\varepsilon_k = [U_{k,a_k,n_k} - (1 - c) V(s_k)]_+$ and $B_{k+1} = B_k - \varepsilon_k$ under
$\mathbb{E}[V(s_{k+1}) \mid \mathcal{G}_k] = \mu_k(a_k)$ yields
$\mathbb{E}[W_{k+1} \mid \mathcal{G}_k] \le W_k - c V(s_k)$. -/
theorem condExp_W_le_on_cov_of_ucb {𝒢 : MeasurableSpace Ω} {ℙ : Measure[m₀] Ω} [IsFiniteMeasure ℙ]
    (hGm : 𝒢 ≤ m₀) {V : S → ℝ} {c : ℝ} {s_k s_next : Ω → S}
    {B_k B_next ε_k μ_k U_k : Ω → ℝ} {E : Set Ω}
    (hint_V : Integrable (fun ω ↦ V (s_next ω)) ℙ)
    (hmeas_B : StronglyMeasurable[𝒢] B_next)
    (hint_B : Integrable B_next ℙ)
    (hcond_V : ℙ[fun ω ↦ V (s_next ω) | 𝒢] =ᵐ[ℙ] μ_k)
    (hB_eq : ∀ ω, B_next ω = B_k ω - ε_k ω)
    (hε_eq : ∀ ω, ε_k ω = max (U_k ω - (1 - c) * V (s_k ω)) 0)
    (hcov : ∀ ω ∈ E, μ_k ω ≤ U_k ω) :
    ∀ᵐ ω ∂ℙ, ω ∈ E →
      ℙ[fun ω' ↦ V (s_next ω') + B_next ω' | 𝒢] ω ≤ V (s_k ω) + B_k ω - c * V (s_k ω) := by
  have hce_add := condExp_add hint_V hint_B 𝒢
  have hce_B : ℙ[B_next | 𝒢] = B_next := condExp_of_stronglyMeasurable hGm hmeas_B hint_B
  have hfn_eq : (fun ω' ↦ V (s_next ω') + B_next ω') = (fun ω ↦ V (s_next ω)) + B_next := rfl
  filter_upwards [hce_add, hcond_V] with ω hadd hVω hωE
  rw [hfn_eq, hadd, Pi.add_apply, hVω, hce_B, hB_eq, hε_eq]
  have hμU : μ_k ω ≤ U_k ω := hcov ω hωE
  have hmax : U_k ω - (1 - c) * V (s_k ω) ≤ max (U_k ω - (1 - c) * V (s_k ω)) 0 := le_max_left _ _
  linarith

section SampledProperties

variable {ℱ : Filtration ℕ m₀} {𝒢 : ℕ → MeasurableSpace Ω} {ℙ : Measure Ω}
  {V : S → ℝ} {V_max c B₀ : ℝ} {s : ℕ → Ω → S} {B ε δ : ℕ → Ω → ℝ} {E_cov : ℕ → Set Ω}

lemma IsSampledClosedLoopAdmissible.B_nonneg
    (h : IsSampledClosedLoopAdmissible ℱ 𝒢 ℙ V V_max c B₀ s B ε δ E_cov) (k : ℕ) (ω : Ω) :
    0 ≤ B k ω := by
  induction k with
  | zero => rw [h.B_zero]; exact h.B₀_nonneg
  | succ k _ => rw [h.B_succ]; exact sub_nonneg.mpr (h.ε_le_B k ω)

lemma IsSampledClosedLoopAdmissible.W_nonneg
    (h : IsSampledClosedLoopAdmissible ℱ 𝒢 ℙ V V_max c B₀ s B ε δ E_cov) (k : ℕ) (ω : Ω) :
    0 ≤ V (s k ω) + B k ω :=
  add_nonneg (h.V_nonneg (s k ω)) (h.B_nonneg k ω)

/-- Sampled conditional drift inequality (`eq:sample-drift`): for $W_k = V(s_k) + B_k$,
$\mathbb{E}[W_{k+1} \mid \mathcal{F}_k] \le W_k - c V(s_k) + V_{\max} \delta_k$ almost surely. -/
theorem IsSampledClosedLoopAdmissible.condExp_W_le [IsFiniteMeasure ℙ]
    (h : IsSampledClosedLoopAdmissible ℱ 𝒢 ℙ V V_max c B₀ s B ε δ E_cov) (k : ℕ) :
    ℙ[fun ω ↦ V (s (k + 1) ω) + B (k + 1) ω | ℱ k] ≤ᵐ[ℙ]
      fun ω ↦ V (s k ω) + B k ω - c * V (s k ω) + V_max * δ k ω := by
  let W : ℕ → Ω → ℝ := fun j ω ↦ V (s j ω) + B j ω
  let indCompl : Ω → ℝ := (E_cov k)ᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hW_int : ∀ j, Integrable (W j) ℙ := fun j ↦ (h.integrable_V j).add (h.integrable_B j)
  have hG_upper : ℙ[W (k + 1) | 𝒢 k] ≤ᵐ[ℙ] fun ω ↦ V_max + B k ω := by
    have hpt : W (k + 1) ≤ fun ω ↦ V_max + B k ω := fun ω ↦ by
      dsimp [W]; rw [h.B_succ]; linarith [h.V_le_max (s (k + 1) ω), h.ε_nonneg k ω]
    have hRHS_meas : StronglyMeasurable[𝒢 k] (fun ω ↦ V_max + B k ω) :=
      stronglyMeasurable_const.add ((h.adapted_B k).mono (h.sub_filtration k))
    have hRHS_int : Integrable (fun ω ↦ V_max + B k ω) ℙ :=
      (integrable_const V_max).add (h.integrable_B k)
    calc ℙ[W (k + 1) | 𝒢 k] ≤ᵐ[ℙ] ℙ[fun ω ↦ V_max + B k ω | 𝒢 k] :=
          condExp_mono (hW_int (k + 1)) hRHS_int (Eventually.of_forall hpt)
      _ = fun ω ↦ V_max + B k ω :=
          condExp_of_stronglyMeasurable (h.le_ambient k) hRHS_meas hRHS_int
  have hG_bound : ℙ[W (k + 1) | 𝒢 k] ≤ᵐ[ℙ]
      fun ω ↦ (W k ω - c * V (s k ω)) + V_max * indCompl ω := by
    filter_upwards [h.drift_on_cov k, hG_upper] with ω hcov hup
    dsimp only [indCompl]
    by_cases hωE : ω ∈ E_cov k
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hωE), mul_zero, add_zero]
      exact hcov hωE
    · rw [Set.indicator_of_mem hωE, mul_one]
      have h1c : 0 ≤ (1 - c) * V (s k ω) :=
        mul_nonneg (sub_nonneg.mpr h.c_le_one) (h.V_nonneg (s k ω))
      have hup' := hup
      dsimp [W] at hup' ⊢; linarith
  have hind_int : Integrable indCompl ℙ :=
    (integrable_const (1 : ℝ)).indicator ((h.le_ambient k) _ (h.meas_G_E_cov k).compl)
  have hbase_meas : StronglyMeasurable[ℱ k] (fun ω ↦ W k ω - c * V (s k ω)) :=
    ((h.adapted_V k).add (h.adapted_B k)).sub ((h.adapted_V k).const_mul c)
  have hbase_int : Integrable (fun ω ↦ W k ω - c * V (s k ω)) ℙ :=
    (hW_int k).sub ((h.integrable_V k).const_mul c)
  have htower : ℙ[W (k + 1) | ℱ k] =ᵐ[ℙ] ℙ[ℙ[W (k + 1) | 𝒢 k] | ℱ k] :=
    (condExp_condExp_of_le (h.sub_filtration k) (h.le_ambient k)).symm
  have hmono_F := condExp_mono (m := ℱ k) integrable_condExp
    (hbase_int.add (hind_int.const_mul V_max)) hG_bound
  have hadd_F := condExp_add hbase_int (hind_int.const_mul V_max) (ℱ k)
  have hbase_F : ℙ[fun ω ↦ W k ω - c * V (s k ω) | ℱ k] = fun ω ↦ W k ω - c * V (s k ω) :=
    condExp_of_stronglyMeasurable (ℱ.le k) hbase_meas hbase_int
  have hsmul_F := condExp_smul (μ := ℙ) V_max indCompl (ℱ k)
  filter_upwards [htower, hmono_F, hadd_F, hsmul_F, h.condProb_compl_le k] with ω ht hm ha hs hcovF
  have h1 : ℙ[W (k + 1) | ℱ k] ω ≤ (W k ω - c * V (s k ω)) + V_max * ℙ[indCompl | ℱ k] ω := by
    calc ℙ[W (k + 1) | ℱ k] ω = ℙ[ℙ[W (k + 1) | 𝒢 k] | ℱ k] ω := ht
      _ ≤ ℙ[fun ω' ↦ (W k ω' - c * V (s k ω')) + V_max * indCompl ω' | ℱ k] ω := hm
      _ = ℙ[fun ω' ↦ W k ω' - c * V (s k ω') | ℱ k] ω +
            ℙ[fun ω' ↦ V_max * indCompl ω' | ℱ k] ω := ha
      _ = (W k ω - c * V (s k ω)) + V_max * ℙ[indCompl | ℱ k] ω := by
        rw [hbase_F]
        change (W k ω - c * V (s k ω)) + ℙ[V_max • indCompl | ℱ k] ω = _
        rw [hs, Pi.smul_apply, smul_eq_mul]
  have h2 : V_max * ℙ[indCompl | ℱ k] ω ≤ V_max * δ k ω :=
    mul_le_mul_of_nonneg_left hcovF h.V_max_nonneg
  dsimp [W] at h1; linarith

/-- Under sampled closed-loop admissibility, $(W_k, 0, c V(s_k), V_{\max} \delta_k)$ is a
Robbins–Siegmund almost-supermartingale (`MeasureTheory.IsAlmostSupermartingale`). -/
theorem IsSampledClosedLoopAdmissible.isAlmostSupermartingale [IsFiniteMeasure ℙ]
    (h : IsSampledClosedLoopAdmissible ℱ 𝒢 ℙ V V_max c B₀ s B ε δ E_cov) :
    MeasureTheory.IsAlmostSupermartingale
      (fun k ω ↦ V (s k ω) + B k ω) 0 (fun k ω ↦ c * V (s k ω))
      (fun k ω ↦ V_max * δ k ω) ℱ ℙ := by
  rw [MeasureTheory.isAlmostSupermartingale_iff]
  refine ⟨fun k ↦ (h.adapted_V k).add (h.adapted_B k), stronglyAdapted_zero ℝ ℱ,
    fun k ↦ (h.adapted_V k).const_mul c, fun k ↦ (h.adapted_δ k).const_mul V_max,
    fun k ↦ (h.integrable_V k).add (h.integrable_B k),
    fun k ↦ Eventually.of_forall (h.W_nonneg k), fun _ ↦ EventuallyLE.rfl,
    fun k ↦ Eventually.of_forall fun ω ↦ mul_nonneg h.c_pos.le (h.V_nonneg (s k ω)),
    fun k ↦ Eventually.of_forall fun ω ↦ mul_nonneg h.V_max_nonneg (h.δ_nonneg k ω),
    fun k ↦ ?_⟩
  filter_upwards [h.condExp_W_le k] with ω hω
  simpa only [Pi.zero_apply, add_zero, one_mul] using hω

/-- Finite-horizon expectation bound for sampled UCB selection:
$c \sum_{k=0}^{N-1} \mathbb{E}[V(s_k)] \le \mathbb{E}[V(s_0)] + B_0 + V_{\max} \Delta$. -/
theorem IsSampledClosedLoopAdmissible.sum_expectation_le [IsProbabilityMeasure ℙ]
    (h : IsSampledClosedLoopAdmissible ℱ 𝒢 ℙ V V_max c B₀ s B ε δ E_cov)
    {Δ : ℝ} (hδ_sum : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ δ k ω) ∧ ∑' k, δ k ω ≤ Δ) (N : ℕ) :
    c * ∑ k ∈ Finset.range N, ∫ ω, V (s k ω) ∂ℙ ≤ ∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ := by
  have hstep : ∀ k,
      ∫ ω, (V (s (k + 1) ω) + B (k + 1) ω) ∂ℙ + c * ∫ ω, V (s k ω) ∂ℙ ≤
        ∫ ω, (V (s k ω) + B k ω) ∂ℙ + V_max * ∫ ω, δ k ω ∂ℙ := fun k ↦ by
    have hW_int := (h.integrable_V k).add (h.integrable_B k)
    have hV_int := (h.integrable_V k).const_mul c
    have hδ_int := (h.integrable_δ k).const_mul V_max
    have hmono := integral_mono_ae integrable_condExp ((hW_int.sub hV_int).add hδ_int)
      (h.condExp_W_le k)
    rw [integral_condExp (ℱ.le k)] at hmono
    have h1 := integral_add (hW_int.sub hV_int) hδ_int (μ := ℙ)
    have h2 := integral_sub hW_int hV_int (μ := ℙ)
    have h3 := integral_const_mul c (fun ω ↦ V (s k ω)) (μ := ℙ)
    have h4 := integral_const_mul V_max (δ k) (μ := ℙ)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hmono h1 h2; linarith
  have hδ_int_range : ∀ M_idx, Integrable (fun ω ↦ ∑ k ∈ Finset.range M_idx, δ k ω) ℙ := by
    intro M_idx
    induction M_idx with
    | zero => simp
    | succ M_idx ih =>
      have heq : (fun ω ↦ ∑ k ∈ Finset.range (M_idx + 1), δ k ω) =
          (fun ω ↦ ∑ k ∈ Finset.range M_idx, δ k ω) + δ M_idx := by
        ext ω; simp [Finset.sum_range_succ]
      rw [heq]; exact ih.add (h.integrable_δ M_idx)
  have hδ_eq_sum : ∀ M_idx,
      ∫ ω, (∑ k ∈ Finset.range M_idx, δ k ω) ∂ℙ = ∑ k ∈ Finset.range M_idx, ∫ ω, δ k ω ∂ℙ := by
    intro M_idx
    induction M_idx with
    | zero => simp
    | succ M_idx ih =>
      have heq : (fun ω ↦ ∑ k ∈ Finset.range (M_idx + 1), δ k ω) =
          (fun ω ↦ ∑ k ∈ Finset.range M_idx, δ k ω) + δ M_idx := by
        ext ω; simp [Finset.sum_range_succ]
      have hint_add := integral_add (hδ_int_range M_idx) (h.integrable_δ M_idx)
      rw [heq]; exact hint_add.trans (by rw [ih, Finset.sum_range_succ])
  have htel :
      ∫ ω, (V (s N ω) + B N ω) ∂ℙ + c * ∑ k ∈ Finset.range N, ∫ ω, V (s k ω) ∂ℙ ≤
        ∫ ω, (V (s 0 ω) + B 0 ω) ∂ℙ + V_max * ∑ k ∈ Finset.range N, ∫ ω, δ k ω ∂ℙ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      have hk := hstep N; linarith
  have hWN : 0 ≤ ∫ ω, (V (s N ω) + B N ω) ∂ℙ := integral_nonneg (h.W_nonneg N)
  have hW0 : ∫ ω, (V (s 0 ω) + B 0 ω) ∂ℙ = ∫ ω, V (s 0 ω) ∂ℙ + B₀ := by
    have heq : (fun ω ↦ V (s 0 ω) + B 0 ω) = fun ω ↦ V (s 0 ω) + B₀ :=
      funext fun ω ↦ by rw [h.B_zero]
    rw [heq, integral_add (h.integrable_V 0) (integrable_const B₀), integral_const]; simp
  have hδ_N : ∑ k ∈ Finset.range N, ∫ ω, δ k ω ∂ℙ ≤ Δ := by
    rw [← hδ_eq_sum N]
    have hae : (fun ω ↦ ∑ k ∈ Finset.range N, δ k ω) ≤ᵐ[ℙ] fun _ ↦ Δ := by
      filter_upwards [hδ_sum] with ω ⟨hsum, hle⟩
      exact (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ h.δ_nonneg k ω).trans hle
    exact (integral_mono_ae (hδ_int_range N) (integrable_const Δ) hae).trans_eq (by simp)
  have hmul_δ := mul_le_mul_of_nonneg_left hδ_N h.V_max_nonneg
  linarith

/-- Summable sampling error bound (`eq:samplebound`, Proposition 1):
$c \sum_{k=0}^\infty \mathbb{E}[V(s_k)] \le \mathbb{E}[V(s_0)] + B_0 + V_{\max} \Delta$. -/
theorem IsSampledClosedLoopAdmissible.tsum_expectation_V_le [IsProbabilityMeasure ℙ]
    (h : IsSampledClosedLoopAdmissible ℱ 𝒢 ℙ V V_max c B₀ s B ε δ E_cov)
    {Δ : ℝ} (hδ_sum : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ δ k ω) ∧ ∑' k, δ k ω ≤ Δ) :
    Summable (fun k ↦ ∫ ω, V (s k ω) ∂ℙ) ∧
      c * ∑' k, ∫ ω, V (s k ω) ∂ℙ ≤ ∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ := by
  have hsum : Summable (fun k ↦ ∫ ω, V (s k ω) ∂ℙ) :=
    summable_of_sum_range_le (fun k ↦ integral_nonneg fun ω ↦ h.V_nonneg (s k ω))
      (c := (∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ) / c) fun N ↦
        (le_div_iff₀' h.c_pos).mpr (h.sum_expectation_le hδ_sum N)
  refine ⟨hsum, (le_div_iff₀' h.c_pos).mp (hsum.tsum_le_of_sum_range_le fun N ↦ ?_)⟩
  exact (le_div_iff₀' h.c_pos).mpr (h.sum_expectation_le hδ_sum N)

/-- Almost-sure target-set convergence under sampled UCB selection (`prop:sample`):
$d_{\mathcal{A}}(s_k) \to 0$ almost surely. -/
theorem IsSampledClosedLoopAdmissible.ae_tendsto_infDist_zero
    [PseudoMetricSpace S] [MeasurableSpace S] [IsProbabilityMeasure ℙ]
    (h : IsSampledClosedLoopAdmissible ℱ 𝒢 ℙ V V_max c B₀ s B ε δ E_cov)
    {A : Set S} {α₁ α₂ : ℝ → ℝ} (hA : IsTargetProgress A V α₁ α₂)
    {Δ : ℝ} (hδ_sum : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ δ k ω) ∧ ∑' k, δ k ω ≤ Δ) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ Metric.infDist (s k ω) A) atTop (nhds 0) := by
  have hae_sum : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ V (s k ω)) :=
    MeasureTheory.ae_summable_of_nonneg_of_summable_integral h.integrable_V
      (fun k ↦ Eventually.of_forall fun ω ↦ h.V_nonneg (s k ω))
      (h.tsum_expectation_V_le hδ_sum).1
  filter_upwards [hae_sum] with ω hω
  exact tendsto_zero_of_isClassKInf_tendsto_zero hA.classKInf_left (fun _ ↦ Metric.infDist_nonneg)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω.tendsto_atTop_zero
      (fun _ ↦ hA.classKInf_left.isClassK.nonneg Metric.infDist_nonneg)
      (fun k ↦ hA.lower_comparison (s k ω)))

/-- Expected neighborhood-entry time bound under sampled UCB selection (`prop:sample`):
$\mathbb{E}[T_r] \le (\mathbb{E}[V(s_0)] + B_0 + V_{\max} \Delta) / (c \alpha_1(r))$. -/
theorem IsSampledClosedLoopAdmissible.expectation_entryTime_le
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [IsProbabilityMeasure ℙ]
    (h : IsSampledClosedLoopAdmissible ℱ 𝒢 ℙ V V_max c B₀ s B ε δ E_cov)
    {A : Set S} {α₁ α₂ : ℝ → ℝ} (hA : IsTargetProgress A V α₁ α₂)
    (hs : ∀ k, Measurable (s k))
    {Δ : ℝ} (hδ_sum : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ δ k ω) ∧ ∑' k, δ k ω ≤ Δ)
    {r : ℝ} (hr : 0 < r) :
    ∫ ω, (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) ∂ℙ ≤
      (∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ) / (c * α₁ r) := by
  obtain ⟨hsum_E, htsum_E⟩ := h.tsum_expectation_V_le hδ_sum
  have hα₁_pos : 0 < α₁ r := hA.classKInf_left.isClassK.pos hr
  have hΔ_nonneg : 0 ≤ Δ := by
    obtain ⟨ω, _, hle⟩ := hδ_sum.exists; exact (tsum_nonneg fun k ↦ h.δ_nonneg k ω).trans hle
  have hlint_V :
      ∫⁻ ω, ∑' k, ENNReal.ofReal (V (s k ω)) ∂ℙ ≤
        ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ) / c) := by
    rw [lintegral_tsum fun k ↦ (h.integrable_V k).aemeasurable.ennreal_ofReal]
    have heq : (fun k ↦ ∫⁻ ω, ENNReal.ofReal (V (s k ω)) ∂ℙ) =
        fun k ↦ ENNReal.ofReal (∫ ω, V (s k ω) ∂ℙ) :=
      funext fun k ↦ (ofReal_integral_eq_lintegral_ofReal (h.integrable_V k)
        (Eventually.of_forall fun ω ↦ h.V_nonneg (s k ω))).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ integral_nonneg fun ω ↦ h.V_nonneg (s k ω)) hsum_E]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' h.c_pos).mpr htsum_E)
  have hlint_T :
      ∫⁻ ω, ENNReal.ofReal (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) ∂ℙ ≤
        ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ) / (c * α₁ r)) := by
    have hpt : ∀ ω,
        ENNReal.ofReal (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) * ENNReal.ofReal (α₁ r) ≤
          ∑' k, ENNReal.ofReal (V (s k ω)) := fun ω ↦ by
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      calc ENNReal.ofReal ((((entryTime A r s ω).untopD 0 : ℕ) : ℝ) * α₁ r)
          ≤ ENNReal.ofReal (∑ k ∈ Finset.range ((entryTime A r s ω).untopD 0), V (s k ω)) :=
            ENNReal.ofReal_le_ofReal (hA.le_sum_V_of_lt_entryTime hr.le s ω)
        _ = ∑ k ∈ Finset.range ((entryTime A r s ω).untopD 0), ENNReal.ofReal (V (s k ω)) :=
            ENNReal.ofReal_sum_of_nonneg fun k _ ↦ h.V_nonneg (s k ω)
        _ ≤ ∑' k, ENNReal.ofReal (V (s k ω)) := sum_le_tsum _
    have hmul :
        (∫⁻ ω, ENNReal.ofReal (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) ∂ℙ) * ENNReal.ofReal (α₁ r) ≤
          ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ) / c) := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact (lintegral_mono hpt).trans hlint_V
    have hdiv :
        ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ) / c) / ENNReal.ofReal (α₁ r) =
          ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ) / (c * α₁ r)) := by
      rw [← ENNReal.ofReal_div_of_pos hα₁_pos, div_div]
    rw [← hdiv, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hα₁_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    exact hmul
  have hint_T : Integrable (fun ω ↦ (((entryTime A r s ω).untopD 0 : ℕ) : ℝ)) ℙ := by
    have hlt : ∫⁻ ω, ‖(((entryTime A r s ω).untopD 0 : ℕ) : ℝ)‖ₑ ∂ℙ < ⊤ := by
      have heq : (fun ω ↦ ‖(((entryTime A r s ω).untopD 0 : ℕ) : ℝ)‖ₑ) =
          fun ω ↦ ENNReal.ofReal (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) :=
        funext fun _ ↦ Real.eNorm_eq_ofReal (Nat.cast_nonneg _)
      rw [heq]; exact lt_of_le_of_lt hlint_T ENNReal.ofReal_lt_top
    exact ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_entryTime_untopD A r hs)).aestronglyMeasurable, hlt⟩
  have hnum_nonneg : 0 ≤ (∫ ω, V (s 0 ω) ∂ℙ + B₀ + V_max * Δ) / (c * α₁ r) :=
    div_nonneg (add_nonneg (add_nonneg (integral_nonneg fun ω ↦ h.V_nonneg (s 0 ω)) h.B₀_nonneg)
      (mul_nonneg h.V_max_nonneg hΔ_nonneg)) (mul_nonneg h.c_pos.le hα₁_pos.le)
  rw [← ENNReal.ofReal_le_ofReal_iff hnum_nonneg,
    ofReal_integral_eq_lintegral_ofReal hint_T (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  exact hlint_T

end SampledProperties

end SampledConvergence

section CanonicalDeltaSchedule

/-- Canonical confidence schedule $\delta_k = \Delta / [(k + 1)(k + 2)]$ (Section 4.1 closing
remark). -/
@[expose]
noncomputable def canonicalDeltaSchedule (Δ : ℝ) (k : ℕ) : ℝ :=
  Δ / (((k + 1 : ℝ)) * (k + 2))

lemma canonicalDeltaSchedule_def (Δ : ℝ) (k : ℕ) :
    canonicalDeltaSchedule Δ k = Δ / (((k + 1 : ℝ)) * (k + 2)) :=
  rfl

/-- For $0 < \Delta < 1$, each schedule entry satisfies $\delta_k \in (0, 1)$. -/
theorem canonicalDeltaSchedule_mem_Ioo {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (k : ℕ) :
    canonicalDeltaSchedule Δ k ∈ Set.Ioo 0 1 := by
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by
    have : 2 ≤ k + 2 := by omega
    exact_mod_cast this
  have hden_ge : (2 : ℝ) ≤ ((k + 1 : ℝ)) * (k + 2) := by nlinarith
  dsimp [canonicalDeltaSchedule]
  refine ⟨div_pos hΔ0 (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]; linarith

/-- For any $\Delta \in \mathbb{R}$, the schedule $\delta_k = \Delta / [(k + 1)(k + 2)]$ is
summable with $\sum_{k=0}^\infty \delta_k = \Delta$. -/
theorem summable_canonicalDeltaSchedule (Δ : ℝ) : Summable (canonicalDeltaSchedule Δ) := by
  have h := hasSum_inv_succ_mul_add_two.mul_left Δ
  exact (h.congr_fun fun k ↦ by simp [canonicalDeltaSchedule, div_eq_mul_inv]).summable

theorem tsum_canonicalDeltaSchedule (Δ : ℝ) : ∑' k, canonicalDeltaSchedule Δ k = Δ := by
  have h := hasSum_inv_succ_mul_add_two.mul_left Δ
  have h' : HasSum (canonicalDeltaSchedule Δ) Δ := by
    simpa [mul_one] using h.congr_fun fun k ↦ by simp [canonicalDeltaSchedule, div_eq_mul_inv]
  exact h'.tsum_eq

end CanonicalDeltaSchedule

end Papers.arxiv_2610_07674
