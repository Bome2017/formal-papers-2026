module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Siddik Cadirci, Martin Singull,
   "Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix
   Changes", arXiv:2609.14506 (v1), https://arxiv.org/abs/2609.14506. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14506.MatrixProbabilityTools
public import Papers.arxiv_2609_14506.MonitoringControl

import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.StrongLaw

/-!
# Consistency of Spectral Divergence Monitoring Tests (`arXiv:2609.14506v1`)

This module formalizes Section 3.4 (`\label{ass:consistency}` and `\label{thm:consistency}`) of
Mehmet Sıddık Çadırcı and Martin Singull, *Bootstrap-Calibrated Spectral Divergence Tests for
Online Detection of Covariance Matrix Changes* (`arXiv:2609.14506v1`,
`main.tex` lines 473–505), under standard Lean axioms:

1. **Relative covariance and spectral divergence consistency (`\label{ass:consistency}`,
   `\label{thm:consistency}`)**: `tendstoInMeasure_relativeCov`,
   `tendstoInMeasure_spectralDivergence_relativeCov`, `fixed_alternative_consistency`,
   `fixed_alternative_consistency_coupled`, and `fixed_alternative_consistency_shrinkage`.
2. **Strong-Law covariance consistency on Gaussian streams and `GaussianChangeProcess`**:
   almost-sure and in-probability consistency for both uncentered (`windowSampleCov`) and
   mean-centered (`centeredWindowSampleCov`) sliding-window estimators
   (`tendsto_windowSampleCov_ae_and_inMeasure`,
   `tendsto_centeredWindowSampleCov_ae_and_inMeasure`,
   `GaussianChangeProcess.tendsto_postChange_centeredWindowSampleCov`,
   `GaussianChangeProcess.fixed_alternative_consistency`).
3. **Joint intended-domain non-vacuity witness (`exists_consistency_witness`)**: two-dimensional
   `GaussianChangeProcess` on `Measure.infinitePi` with nonzero mean $\mu = (3, -1)^\top$,
   $\Sigma_0 = I_2$, $\Sigma_1 = \mathrm{diag}(2, 1)$, and change time $\tau = 5$.

## Main declarations

* `Papers.«arxiv-2609.14506».tendstoInMeasure_relativeCov`,
  `Papers.«arxiv-2609.14506».tendstoInMeasure_spectralDivergence_relativeCov`,
  `Papers.«arxiv-2609.14506».fixed_alternative_consistency`,
  `Papers.«arxiv-2609.14506».fixed_alternative_consistency_coupled`,
  `Papers.«arxiv-2609.14506».fixed_alternative_consistency_shrinkage`.
* `Papers.«arxiv-2609.14506».tendsto_windowSampleCov_ae_and_inMeasure`,
  `Papers.«arxiv-2609.14506».tendsto_centeredWindowSampleCov_ae_and_inMeasure`,
  `Papers.«arxiv-2609.14506».GaussianChangeProcess.tendsto_postChange_centeredWindowSampleCov`,
  `Papers.«arxiv-2609.14506».GaussianChangeProcess.fixed_alternative_consistency`.
* `Papers.«arxiv-2609.14506».exists_consistency_witness`.

## Source correspondence

* Section 3.4 (`\label{ass:consistency}`, lines 475–481): `tendstoInMeasure_relativeCov`,
  `tendstoInMeasure_spectralDivergence_relativeCov`,
  `tendsto_windowSampleCov_ae_and_inMeasure`,
  `tendsto_centeredWindowSampleCov_ae_and_inMeasure`,
  `GaussianChangeProcess.tendsto_postChange_centeredWindowSampleCov`.
* Section 3.4 (`\label{thm:consistency}`, lines 483–504): `fixed_alternative_consistency`,
  `fixed_alternative_consistency_coupled`, `fixed_alternative_consistency_shrinkage`,
  `GaussianChangeProcess.fixed_alternative_consistency`, `exists_consistency_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal

namespace Papers.arxiv_2609_14506

/-! ### 1. Assumption 1 and Fixed-Alternative Consistency -/

section FixedAlternativeConsistency

private lemma tendstoInMeasure_const {Ω α E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (P : Measure Ω) {l : Filter α} {c : α → E} {c₀ : E} (hc : Tendsto c l (𝓝 c₀)) :
    TendstoInMeasure P (fun i _ ↦ c i) l (fun _ ↦ c₀) := by
  intro ε hε
  let r : ℝ := (min ε 1).toReal
  have hmin_ne_top : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  have hr_pos : 0 < r := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hmin_ne_top
  have hev : ∀ᶠ i in l, edist (c i) c₀ < ε :=
    (Metric.tendsto_nhds.mp hc r hr_pos).mono fun i hi ↦ by
      rw [edist_dist]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hi).trans_le
        ((ENNReal.ofReal_toReal hmin_ne_top).le.trans (min_le_left ε 1))
  refine tendsto_const_nhds.congr' (hev.mono fun i hi ↦ ?_)
  have hemp : {ω : Ω | ε ≤ edist (c i) c₀} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hi
  dsimp only
  rw [hemp, measure_empty]

private lemma tendstoInProbAtTop_natCast_mul_of_aemeasurable {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : α → ℕ} {l : Filter α}
    (hk : Tendsto k l atTop) {D : α → Ω → ℝ} (hD_meas : ∀ i, AEMeasurable (D i) P)
    {μ : ℝ} (hD_prob : TendstoInMeasure P D l (fun _ ↦ μ)) (hμ : 0 < μ) :
    TendstoInProbAtTop P (fun i ω ↦ (k i : ℝ) * D i ω) l := by
  let D' : α → Ω → ℝ := fun i ↦ (hD_meas i).mk (D i)
  have hD'_meas : ∀ i, Measurable (D' i) := fun i ↦ (hD_meas i).measurable_mk
  have hD'_prob : TendstoInMeasure P D' l (fun _ ↦ μ) := fun ε hε ↦ by
    refine (hD_prob ε hε).congr fun i ↦ measure_congr ?_
    filter_upwards [(hD_meas i).ae_eq_mk] with ω hω
    simp only [D', hω]
  have htop' := tendstoInProbAtTop_natCast_mul_of_tendstoInMeasure hk hD'_meas hD'_prob hμ
  intro M
  refine (htop' M).congr fun i ↦ measureReal_congr ?_
  filter_upwards [(hD_meas i).ae_eq_mk] with ω hω
  simp only [D', hω]

private lemma tendsto_measureReal_gt_one_of_aemeasurable
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T c : α → Ω → ℝ} (hT_meas : ∀ i, AEMeasurable (T i) P)
    (hc_meas : ∀ i, AEMeasurable (c i) P)
    {l : Filter α} (hT : TendstoInProbAtTop P T l) (hc : IsBoundedInProb P c l) :
    Tendsto (fun i ↦ P.real {ω | c i ω < T i ω}) l (𝓝 1) := by
  let T' : α → Ω → ℝ := fun i ↦ (hT_meas i).mk (T i)
  let c' : α → Ω → ℝ := fun i ↦ (hc_meas i).mk (c i)
  have hT' : TendstoInProbAtTop P T' l := fun M ↦ by
    refine (hT M).congr fun i ↦ measureReal_congr ?_
    filter_upwards [(hT_meas i).ae_eq_mk] with ω hω
    simp only [T', hω]
  have hc' : IsBoundedInProb P c' l := fun ε hε ↦ by
    obtain ⟨K, hK, hev⟩ := hc ε hε
    refine ⟨K, hK, hev.mono fun i hi ↦ ?_⟩
    have heq : P.real {ω | K < |c' i ω|} = P.real {ω | K < |c i ω|} := by
      refine measureReal_congr ?_
      filter_upwards [(hc_meas i).ae_eq_mk] with ω hω
      simp only [c', hω]
    exact heq.le.trans hi
  have hlim' := tendsto_measureReal_gt_one_of_tendstoInProbAtTop_of_isBoundedInProb
    (fun i ↦ (hT_meas i).measurable_mk) (fun i ↦ (hc_meas i).measurable_mk) hT' hc'
  refine hlim'.congr fun i ↦ measureReal_congr ?_
  filter_upwards [(hT_meas i).ae_eq_mk, (hc_meas i).ae_eq_mk] with ω hTω hcω
  rw [← hcω, ← hTω]

/-- **Relative covariance consistency**: if symmetric reference covariance estimators
`S₀_hat n₀ → S₀` in probability (`S₀.PosDef`) as `n₀ → ∞` and tracking covariance estimators
`S₁_hat k → S₁` in probability as `k → ∞`, then `relativeCov (S₀_hat n₀) (S₁_hat k)` converges in
probability along `atTop ×ˢ atTop` to `relativeCov S₀ S₁`. -/
theorem tendstoInMeasure_relativeCov {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {S₀_hat S₁_hat : ℕ → Ω → Matrix ι ι ℝ} {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef)
    (hS₀_symm : ∀ᶠ n₀ in atTop, ∀ᵐ ω ∂P, (S₀_hat n₀ ω).IsSymm)
    (hS₀_prob : TendstoInMeasure P
      (fun n₀ ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₀_hat n₀ ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₀))
    (hS₁_prob : TendstoInMeasure P
      (fun k ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₁_hat k ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₁)) :
    TendstoInMeasure P
      (fun q : ℕ × ℕ ↦ fun ω ↦
        TauCeti.matrixVecMeasurableEquiv 2 (relativeCov (S₀_hat q.1 ω) (S₁_hat q.2 ω)))
      (atTop ×ˢ atTop) (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 (relativeCov S₀ S₁)) := by
  let e := TauCeti.matrixVecMeasurableEquiv (m := ι) (n := ι) (α := ℝ) 2
  have h0' : TendstoInMeasure P (fun q : ℕ × ℕ ↦ fun ω ↦ e (S₀_hat q.1 ω))
      (atTop ×ˢ atTop) (fun _ ↦ e S₀) :=
    fun ε hε ↦ (hS₀_prob ε hε).comp tendsto_fst
  have h1' : TendstoInMeasure P (fun q : ℕ × ℕ ↦ fun ω ↦ e (S₁_hat q.2 ω))
      (atTop ×ˢ atTop) (fun _ ↦ e S₁) :=
    fun ε hε ↦ (hS₁_prob ε hε).comp tendsto_snd
  have hpair := tendstoInMeasure_prodMk h0' h1'
  let s : Set (EuclideanSpace ℝ (ι × ι) × EuclideanSpace ℝ (ι × ι)) :=
    {v | (e.symm v.1).IsSymm}
  have hmem : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop,
      ∀ᵐ ω ∂P, (e (S₀_hat q.1 ω), e (S₁_hat q.2 ω)) ∈ s := by
    filter_upwards [tendsto_fst.eventually hS₀_symm] with q hq
    exact hq.mono fun ω hω ↦ by simpa only [s, Set.mem_ofPred_eq,
      MeasurableEquiv.symm_apply_apply] using hω
  let f : EuclideanSpace ℝ (ι × ι) × EuclideanSpace ℝ (ι × ι) → EuclideanSpace ℝ (ι × ι) :=
    fun v ↦ e (relativeCov (e.symm v.1) (e.symm v.2))
  have hf_cont : ContinuousWithinAt f s (e S₀, e S₁) := by
    rw [ContinuousWithinAt]
    simp only [f, MeasurableEquiv.symm_apply_apply]
    have hlim₀ : Tendsto (fun v : EuclideanSpace ℝ (ι × ι) × EuclideanSpace ℝ (ι × ι) ↦
        e.symm v.1) (𝓝[s] (e S₀, e S₁)) (𝓝 S₀) := by
      have hc := (continuous_matrixVecMeasurableEquiv_symm (ι := ι)).continuousAt (x := e S₀)
      have hf := (continuous_fst (X := EuclideanSpace ℝ (ι × ι))
        (Y := EuclideanSpace ℝ (ι × ι))).continuousWithinAt (s := s) (x := (e S₀, e S₁))
      simpa only [Function.comp_def, e, MeasurableEquiv.symm_apply_apply] using hc.tendsto.comp hf
    have hlim₁ : Tendsto (fun v : EuclideanSpace ℝ (ι × ι) × EuclideanSpace ℝ (ι × ι) ↦
        e.symm v.2) (𝓝[s] (e S₀, e S₁)) (𝓝 S₁) := by
      have hc := (continuous_matrixVecMeasurableEquiv_symm (ι := ι)).continuousAt (x := e S₁)
      have hf := (continuous_snd (X := EuclideanSpace ℝ (ι × ι))
        (Y := EuclideanSpace ℝ (ι × ι))).continuousWithinAt (s := s) (x := (e S₀, e S₁))
      simpa only [Function.comp_def, e, MeasurableEquiv.symm_apply_apply] using hc.tendsto.comp hf
    have hsymm_within : ∀ᶠ v : EuclideanSpace ℝ (ι × ι) × EuclideanSpace ℝ (ι × ι) in
        𝓝[s] (e S₀, e S₁), (e.symm v.1).IsSymm :=
      eventually_nhdsWithin_of_forall fun _ hv ↦ hv
    exact (continuous_matrixVecMeasurableEquiv (ι := ι)).continuousAt.tendsto.comp
      (tendsto_relativeCov hS₀ hlim₀ hsymm_within hlim₁)
  have hres := tendstoInMeasure_continuousWithinAt_of_eventually_mem hmem hpair hf_cont
  simpa only [f, e, MeasurableEquiv.symm_apply_apply] using hres

/-- **Spectral divergence consistency**: if symmetric reference estimators `S₀_hat n₀ → S₀`
(`S₀.PosDef`) and tracking estimators `S₁_hat k → S₁` (`S₁.PosDef`) converge in probability, then
for every `d : DivergenceKind`, `spectralDivergence d (relativeCov (S₀_hat n₀) (S₁_hat k))`
converges in probability along `atTop ×ˢ atTop` to `spectralDivergence d (relativeCov S₀ S₁)`. -/
theorem tendstoInMeasure_spectralDivergence_relativeCov
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (d : DivergenceKind) {P : Measure Ω} {S₀_hat S₁_hat : ℕ → Ω → Matrix ι ι ℝ}
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (hS₀_symm : ∀ᶠ n₀ in atTop, ∀ᵐ ω ∂P, (S₀_hat n₀ ω).IsSymm)
    (hS₀_prob : TendstoInMeasure P
      (fun n₀ ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₀_hat n₀ ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₀))
    (hS₁_prob : TendstoInMeasure P
      (fun k ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₁_hat k ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₁)) :
    TendstoInMeasure P
      (fun q : ℕ × ℕ ↦ fun ω ↦
        spectralDivergence d (relativeCov (S₀_hat q.1 ω) (S₁_hat q.2 ω)))
      (atTop ×ˢ atTop) (fun _ ↦ spectralDivergence d (relativeCov S₀ S₁)) := by
  let e := TauCeti.matrixVecMeasurableEquiv (m := ι) (n := ι) (α := ℝ) 2
  have hrel := tendstoInMeasure_relativeCov hS₀ hS₀_symm hS₀_prob hS₁_prob
  let g : EuclideanSpace ℝ (ι × ι) → ℝ := fun v ↦ spectralDivergence d (e.symm v)
  have hg_cont : ContinuousAt g (e (relativeCov S₀ S₁)) := by
    rw [ContinuousAt]
    simp only [g, MeasurableEquiv.symm_apply_apply]
    have hsymm_tendsto :
        Tendsto e.symm (𝓝 (e (relativeCov S₀ S₁))) (𝓝 (relativeCov S₀ S₁)) := by
      simpa only [e, MeasurableEquiv.symm_apply_apply] using
        (continuous_matrixVecMeasurableEquiv_symm (ι := ι)).continuousAt
          (x := e (relativeCov S₀ S₁)).tendsto
    exact tendsto_spectralDivergence d (posDef_relativeCov hS₀ hS₁) hsymm_tendsto
  have hres := tendstoInMeasure_continuousAt hrel hg_cont
  simpa only [g, e, MeasurableEquiv.symm_apply_apply] using hres

/-- **Fixed-alternative consistency**: for positive-definite `S₀, S₁` with `S₁ ≠ S₀`, `P`-a.e.
measurable estimators `S₀_hat n₀ → S₀` (eventually `P`-a.e. symmetric) and `S₁_hat k → S₁` in
probability, and every `d : DivergenceKind`:
1. `0 < spectralDivergence d (relativeCov S₀ S₁)`;
2. `(1 / k) * monitoringStat d k (relativeCov (S₀_hat n₀) (S₁_hat k))` converges in probability
   along `atTop ×ˢ atTop` to `spectralDivergence d (relativeCov S₀ S₁)`;
3. `monitoringStat d k (relativeCov (S₀_hat n₀) (S₁_hat k)) → ∞` in probability along
   `atTop ×ˢ atTop`;
4. for any `P`-a.e. measurable critical-value family `c` that is $O_P(1)$ along `atTop ×ˢ atTop`,
   $\mathbb{P}(T_t(D; k) > c_{n_0, k}) \to 1$. -/
theorem fixed_alternative_consistency
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (d : DivergenceKind) {P : Measure Ω} [IsProbabilityMeasure P]
    {S₀_hat S₁_hat : ℕ → Ω → Matrix ι ι ℝ} {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hne : S₁ ≠ S₀)
    (hS₀_meas : ∀ n₀, AEMeasurable (S₀_hat n₀) P)
    (hS₁_meas : ∀ k, AEMeasurable (S₁_hat k) P)
    (hS₀_symm : ∀ᶠ n₀ in atTop, ∀ᵐ ω ∂P, (S₀_hat n₀ ω).IsSymm)
    (hS₀_prob : TendstoInMeasure P
      (fun n₀ ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₀_hat n₀ ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₀))
    (hS₁_prob : TendstoInMeasure P
      (fun k ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₁_hat k ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₁)) :
    0 < spectralDivergence d (relativeCov S₀ S₁) ∧
    TendstoInMeasure P
      (fun q : ℕ × ℕ ↦ fun ω ↦
        (q.2 : ℝ)⁻¹ * monitoringStat d q.2 (relativeCov (S₀_hat q.1 ω) (S₁_hat q.2 ω)))
      (atTop ×ˢ atTop) (fun _ ↦ spectralDivergence d (relativeCov S₀ S₁)) ∧
    TendstoInProbAtTop P
      (fun q : ℕ × ℕ ↦ fun ω ↦ monitoringStat d q.2 (relativeCov (S₀_hat q.1 ω) (S₁_hat q.2 ω)))
      (atTop ×ˢ atTop) ∧
    (∀ c : ℕ × ℕ → Ω → ℝ, (∀ q, AEMeasurable (c q) P) →
      IsBoundedInProb P c (atTop ×ˢ atTop) →
      Tendsto (fun q : ℕ × ℕ ↦ P.real {ω |
        c q ω < monitoringStat d q.2 (relativeCov (S₀_hat q.1 ω) (S₁_hat q.2 ω))})
        (atTop ×ˢ atTop) (𝓝 1)) := by
  have hD_pos : 0 < spectralDivergence d (relativeCov S₀ S₁) :=
    spectralDivergence_relativeCov_pos_of_ne d hS₀ hS₁ hne
  have hD_prob :=
    tendstoInMeasure_spectralDivergence_relativeCov d hS₀ hS₁ hS₀_symm hS₀_prob hS₁_prob
  have hD_scaled : TendstoInMeasure P
      (fun q : ℕ × ℕ ↦ fun ω ↦
        (q.2 : ℝ)⁻¹ * monitoringStat d q.2 (relativeCov (S₀_hat q.1 ω) (S₁_hat q.2 ω)))
      (atTop ×ˢ atTop) (fun _ ↦ spectralDivergence d (relativeCov S₀ S₁)) := fun ε hε ↦ by
    refine (hD_prob ε hε).congr' ?_
    filter_upwards [tendsto_snd.eventually_ge_atTop 1] with q hq
    have hq_ne : (q.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    ext ω
    simp only [monitoringStat_def, ← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
  have hD_meas : ∀ q : ℕ × ℕ,
      AEMeasurable (fun ω ↦ spectralDivergence d (relativeCov (S₀_hat q.1 ω) (S₁_hat q.2 ω))) P :=
    fun q ↦ by
      have hpair := (hS₀_meas q.1).prodMk (hS₁_meas q.2)
      have hrel := measurable_relativeCov.comp_aemeasurable hpair
      exact (measurable_spectralDivergence d).comp_aemeasurable hrel
  have hT_top : TendstoInProbAtTop P
      (fun q : ℕ × ℕ ↦ fun ω ↦ monitoringStat d q.2 (relativeCov (S₀_hat q.1 ω) (S₁_hat q.2 ω)))
      (atTop ×ˢ atTop) := by
    simp only [monitoringStat_def]
    exact tendstoInProbAtTop_natCast_mul_of_aemeasurable tendsto_snd hD_meas hD_prob hD_pos
  have hT_meas : ∀ q : ℕ × ℕ, AEMeasurable
      (fun ω ↦ monitoringStat d q.2 (relativeCov (S₀_hat q.1 ω) (S₁_hat q.2 ω))) P := fun q ↦ by
    simp only [monitoringStat_def]
    exact (hD_meas q).const_mul (q.2 : ℝ)
  exact ⟨hD_pos, hD_scaled, hT_top, fun _ hc_meas hc_op1 ↦
    tendsto_measureReal_gt_one_of_aemeasurable hT_meas hc_meas hT_top hc_op1⟩

/-- **Fixed-alternative consistency along a coupled reference-window schedule `k ↦ (n₀ k, k)`**:
if `n₀ k → ∞` as `k → ∞`, then under the hypotheses of `fixed_alternative_consistency`, all four
consistency conclusions hold along `k → ∞`. -/
theorem fixed_alternative_consistency_coupled
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (d : DivergenceKind) {P : Measure Ω} [IsProbabilityMeasure P]
    {n₀ : ℕ → ℕ} (hn₀ : Tendsto n₀ atTop atTop)
    {S₀_hat S₁_hat : ℕ → Ω → Matrix ι ι ℝ} {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hne : S₁ ≠ S₀)
    (hS₀_meas : ∀ m, AEMeasurable (S₀_hat m) P)
    (hS₁_meas : ∀ k, AEMeasurable (S₁_hat k) P)
    (hS₀_symm : ∀ᶠ m in atTop, ∀ᵐ ω ∂P, (S₀_hat m ω).IsSymm)
    (hS₀_prob : TendstoInMeasure P
      (fun m ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₀_hat m ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₀))
    (hS₁_prob : TendstoInMeasure P
      (fun k ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₁_hat k ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₁)) :
    0 < spectralDivergence d (relativeCov S₀ S₁) ∧
    TendstoInMeasure P
      (fun k ω ↦ ((k : ℕ) : ℝ)⁻¹ * monitoringStat d k (relativeCov (S₀_hat (n₀ k) ω) (S₁_hat k ω)))
      atTop (fun _ ↦ spectralDivergence d (relativeCov S₀ S₁)) ∧
    TendstoInProbAtTop P
      (fun k ω ↦ monitoringStat d k (relativeCov (S₀_hat (n₀ k) ω) (S₁_hat k ω))) atTop ∧
    (∀ c : ℕ → Ω → ℝ, (∀ k, AEMeasurable (c k) P) → IsBoundedInProb P c atTop →
      Tendsto (fun k ↦ P.real {ω |
        c k ω < monitoringStat d k (relativeCov (S₀_hat (n₀ k) ω) (S₁_hat k ω))})
        atTop (𝓝 1)) := by
  have hmain := fixed_alternative_consistency d hS₀ hS₁ hne hS₀_meas hS₁_meas hS₀_symm hS₀_prob
    hS₁_prob
  have hsched : Tendsto (fun k : ℕ ↦ (n₀ k, k)) atTop (atTop ×ˢ atTop) :=
    hn₀.prodMk tendsto_id
  refine ⟨hmain.1, ?_, ?_, ?_⟩
  · intro ε hε
    simpa only [Function.comp_def] using (hmain.2.1 ε hε).comp hsched
  · intro M
    simpa only [Function.comp_def] using (hmain.2.2.1 M).comp hsched
  · intro c hc_meas hc_op1
    have hc' : IsBoundedInProb P (fun q : ℕ × ℕ ↦ c q.2) (atTop ×ˢ atTop) := fun ε hε ↦ by
      obtain ⟨K, hK, hev⟩ := hc_op1 ε hε
      exact ⟨K, hK, tendsto_snd.eventually hev⟩
    simpa only [Function.comp_def] using
      (hmain.2.2.2 (fun q ↦ c q.2) (fun q ↦ hc_meas q.2) hc').comp hsched

/-- **Fixed-alternative consistency for linear shrinkage covariance estimators**:
if `ρ₀ n₀ → 0` and `ρ₁ k → 0` along `atTop`, then under the hypotheses of
`fixed_alternative_consistency`, all four consistency conclusions hold for
`shrinkageCov (ρ₀ n₀) (S₀_hat n₀)` and `shrinkageCov (ρ₁ k) (S₁_hat k)`. -/
theorem fixed_alternative_consistency_shrinkage
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (d : DivergenceKind) {P : Measure Ω} [IsProbabilityMeasure P]
    {S₀_hat S₁_hat : ℕ → Ω → Matrix ι ι ℝ} {S₀ S₁ : Matrix ι ι ℝ}
    {ρ₀ ρ₁ : ℕ → ℝ} (hρ₀ : Tendsto ρ₀ atTop (𝓝 0)) (hρ₁ : Tendsto ρ₁ atTop (𝓝 0))
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hne : S₁ ≠ S₀)
    (hS₀_meas : ∀ n₀, AEMeasurable (S₀_hat n₀) P)
    (hS₁_meas : ∀ k, AEMeasurable (S₁_hat k) P)
    (hS₀_symm : ∀ᶠ n₀ in atTop, ∀ᵐ ω ∂P, (S₀_hat n₀ ω).IsSymm)
    (hS₀_prob : TendstoInMeasure P
      (fun n₀ ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₀_hat n₀ ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₀))
    (hS₁_prob : TendstoInMeasure P
      (fun k ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₁_hat k ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S₁)) :
    0 < spectralDivergence d (relativeCov S₀ S₁) ∧
    TendstoInMeasure P (fun q : ℕ × ℕ ↦ fun ω ↦ (q.2 : ℝ)⁻¹ * monitoringStat d q.2
      (relativeCov (shrinkageCov (ρ₀ q.1) (S₀_hat q.1 ω))
        (shrinkageCov (ρ₁ q.2) (S₁_hat q.2 ω))))
      (atTop ×ˢ atTop) (fun _ ↦ spectralDivergence d (relativeCov S₀ S₁)) ∧
    TendstoInProbAtTop P (fun q : ℕ × ℕ ↦ fun ω ↦ monitoringStat d q.2
      (relativeCov (shrinkageCov (ρ₀ q.1) (S₀_hat q.1 ω))
        (shrinkageCov (ρ₁ q.2) (S₁_hat q.2 ω)))) (atTop ×ˢ atTop) ∧
    (∀ c : ℕ × ℕ → Ω → ℝ, (∀ q, AEMeasurable (c q) P) →
      IsBoundedInProb P c (atTop ×ˢ atTop) →
      Tendsto (fun q : ℕ × ℕ ↦ P.real {ω | c q ω < monitoringStat d q.2
        (relativeCov (shrinkageCov (ρ₀ q.1) (S₀_hat q.1 ω))
          (shrinkageCov (ρ₁ q.2) (S₁_hat q.2 ω)))}) (atTop ×ˢ atTop) (𝓝 1)) := by
  have hshrink_lim : ∀ (ρ : ℕ → ℝ) (S_hat : ℕ → Ω → Matrix ι ι ℝ)
      (S : Matrix ι ι ℝ), Tendsto ρ atTop (𝓝 0) →
      TendstoInMeasure P
        (fun m ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S_hat m ω))
        atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S) →
      TendstoInMeasure P
        (fun m ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (shrinkageCov (ρ m) (S_hat m ω)))
        atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S) := by
    intro ρ S_hat S hρ hS_prob
    let e := TauCeti.matrixVecMeasurableEquiv (m := ι) (n := ι) (α := ℝ) 2
    have hpair : TendstoInMeasure P (fun m ω ↦ (ρ m, e (S_hat m ω))) atTop (fun _ ↦ (0, e S)) :=
      tendstoInMeasure_prodMk (tendstoInMeasure_const P hρ) hS_prob
    let g : ℝ × EuclideanSpace ℝ (ι × ι) → EuclideanSpace ℝ (ι × ι) :=
      fun u ↦ e (shrinkageCov u.1 (e.symm u.2))
    have hg_cont : Continuous g :=
      (continuous_matrixVecMeasurableEquiv (ι := ι)).comp
        (continuous_shrinkageCov.comp
          (continuous_fst.prodMk
            ((continuous_matrixVecMeasurableEquiv_symm (ι := ι)).comp continuous_snd)))
    have hg_at : g (0, e S) = e S := by
      simp only [g, MeasurableEquiv.symm_apply_apply, shrinkageCov_zero]
    have hres := tendstoInMeasure_continuousAt hpair hg_cont.continuousAt
    simpa only [g, hg_at, MeasurableEquiv.symm_apply_apply] using hres
  have hmeas_shrink : ∀ (ρ : ℕ → ℝ) (S_hat : ℕ → Ω → Matrix ι ι ℝ),
      (∀ m, AEMeasurable (S_hat m) P) →
      ∀ m, AEMeasurable (fun ω ↦ shrinkageCov (ρ m) (S_hat m ω)) P :=
    fun ρ S_hat hS m ↦ (measurable_shrinkageCov_const (ρ m)).comp_aemeasurable (hS m)
  have hsymm_shrink : ∀ᶠ n₀ in atTop, ∀ᵐ ω ∂P, (shrinkageCov (ρ₀ n₀) (S₀_hat n₀ ω)).IsSymm :=
    hS₀_symm.mono fun n₀ h ↦ h.mono fun _ hω ↦ isSymm_shrinkageCov (ρ₀ n₀) hω
  have hres := fixed_alternative_consistency d hS₀ hS₁ hne
    (hmeas_shrink ρ₀ S₀_hat hS₀_meas) (hmeas_shrink ρ₁ S₁_hat hS₁_meas)
    hsymm_shrink (hshrink_lim ρ₀ S₀_hat S₀ hρ₀ hS₀_prob) (hshrink_lim ρ₁ S₁_hat S₁ hρ₁ hS₁_prob)
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

end FixedAlternativeConsistency

/-! ### 2. Strong-Law Covariance Consistency on Gaussian Streams and `GaussianChangeProcess` -/

section SampleCovarianceConsistency

private lemma exists_measurable_window_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (t k : ℕ)
    (hX : ∀ m, t ≤ m → m < t + k → AEMeasurable (X m) P) :
    ∃ X' : ℕ → Ω → EuclideanSpace ℝ ι, (∀ m, Measurable (X' m)) ∧
      (∀ᵐ ω ∂P, ∀ j : Fin k, X (t + j.1) ω = X' (t + j.1) ω) := by
  let X' : ℕ → Ω → EuclideanSpace ℝ ι := fun m ↦
    if hm : t ≤ m ∧ m < t + k then (hX m hm.1 hm.2).mk (X m) else 0
  refine ⟨X', fun m ↦ ?_, ?_⟩
  · dsimp only [X']
    split_ifs with hm
    · exact (hX m hm.1 hm.2).measurable_mk
    · exact measurable_const
  · rw [ae_all_iff]
    intro j
    have hj : t ≤ t + j.1 ∧ t + j.1 < t + k := ⟨Nat.le_add_right t j.1, by omega⟩
    filter_upwards [(hX (t + j.1) hj.1 hj.2).ae_eq_mk] with ω hω
    simpa only [X', hj, and_self, ↓reduceDIte] using hω

private lemma aemeasurable_windowSampleCov {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (t k : ℕ)
    (hX : ∀ m, t ≤ m → m < t + k → AEMeasurable (X m) P) :
    AEMeasurable (windowSampleCov X t k) P := by
  obtain ⟨X', hX'_meas, hae⟩ := exists_measurable_window_eq t k hX
  refine (measurable_windowSampleCov hX'_meas t k).aemeasurable.congr ?_
  filter_upwards [hae] with ω hω
  ext r c
  simp only [windowSampleCov_def, windowMatrix_def, Matrix.sampleCovariance_apply,
    Matrix.of_apply, star_trivial, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← hω j]

private lemma aemeasurable_centeredWindowSampleCov {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ ι} (t k : ℕ)
    (hX : ∀ m, t ≤ m → m < t + k → AEMeasurable (X m) P) :
    AEMeasurable (centeredWindowSampleCov X t k) P := by
  obtain ⟨X', hX'_meas, hae⟩ := exists_measurable_window_eq t k hX
  refine (measurable_centeredWindowSampleCov hX'_meas t k).aemeasurable.congr ?_
  filter_upwards [hae] with ω hω
  have hmean : ∀ r, windowSampleMean X' t k ω r = windowSampleMean X t k ω r := fun r ↦ by
    rw [windowSampleMean_apply, windowSampleMean_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hω j]
  ext r c
  simp only [centeredWindowSampleCov_def, centeredWindowMatrix_def, Matrix.sampleCovariance_apply,
    Matrix.of_apply, star_trivial, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← hω j, hmean r, hmean c]

private lemma tendsto_avg_comp_ae {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → EuclideanSpace ℝ ι}
    (hZ_indep : iIndepFun Z P) (tau : ℕ) {ν : Measure (EuclideanSpace ℝ ι)}
    (hZ_law : ∀ m, tau ≤ m → HasLaw (Z m) ν P)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_meas : Measurable φ) (hint_φ : Integrable φ ν) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, φ (Z (tau + j.1) ω))
      atTop (𝓝 (∫ z, φ z ∂ν)) := by
  let Y : ℕ → Ω → ℝ := fun m ω ↦ φ (Z (tau + m) ω)
  have hZ0 : HasLaw (Z (tau + 0)) ν P := hZ_law (tau + 0) (by omega)
  have hint_Y0 : Integrable (Y 0) P := hZ0.integrable_comp hint_φ
  have hindep_Y : Pairwise fun m₁ m₂ ↦ Y m₁ ⟂ᵢ[P] Y m₂ := fun m₁ m₂ hm ↦
    (hZ_indep.indepFun (by omega : tau + m₁ ≠ tau + m₂)).comp hφ_meas hφ_meas
  have hident_Y : ∀ m, IdentDistrib (Y m) (Y 0) P P := fun m ↦ by
    have hZm : HasLaw (Z (tau + m)) ν P := hZ_law (tau + m) (by omega)
    have hZ_id : IdentDistrib (Z (tau + m)) (Z (tau + 0)) P P :=
      ⟨hZm.aemeasurable, hZ0.aemeasurable, hZm.map_eq.trans hZ0.map_eq.symm⟩
    exact hZ_id.comp hφ_meas
  have hint_eq : ∫ ω, Y 0 ω ∂P = ∫ z, φ z ∂ν :=
    hZ0.integral_comp (f := φ) hφ_meas.aestronglyMeasurable
  have hslln := ProbabilityTheory.strong_law_ae Y hint_Y0 hindep_Y hident_Y
  rw [hint_eq] at hslln
  filter_upwards [hslln] with ω hω
  refine hω.congr fun k ↦ ?_
  rw [smul_eq_mul, ← Fin.sum_univ_eq_sum_range]

/-- **Almost-sure and in-probability consistency of `windowSampleCov` for zero-mean Gaussian
streams**: if `Z : ℕ → Ω → EuclideanSpace ℝ ι` is mutually independent under probability measure
`P` and `Z m ~ N(0, S)` for all `m ≥ tau` (`S.PosSemidef`), then `windowSampleCov Z tau k → S`
almost surely and in probability (`TendstoInMeasure`) as `k → ∞`. -/
theorem tendsto_windowSampleCov_ae_and_inMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι]
    (Z : ℕ → Ω → EuclideanSpace ℝ ι) (hZ_indep : iIndepFun Z P)
    (tau : ℕ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hZ_law : ∀ m, tau ≤ m → HasLaw (Z m) (multivariateGaussian 0 S) P) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ windowSampleCov Z tau k ω) atTop (𝓝 S)) ∧
    TendstoInMeasure P (fun k ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (windowSampleCov Z tau k ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S) := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hcoord_memLp : ∀ i : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ z i) 2 ν :=
    fun i ↦ IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by simp)
  have hentry_ae : ∀ i j : ι,
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ windowSampleCov Z tau k ω i j) atTop (𝓝 (S i j)) := by
    intro i j
    let φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ z i * z j
    have hφ_meas : Measurable φ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurable
    have hint_φ : Integrable φ ν := (hcoord_memLp i).integrable_mul (hcoord_memLp j)
    have hcov : ∫ z, φ z ∂ν = S i j := by
      have h := ProbabilityTheory.covariance_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ ι)) hS i j
      rw [ProbabilityTheory.covariance_eq_sub (hcoord_memLp i) (hcoord_memLp j),
        TauCeti.Probability.integral_eval_multivariateGaussian 0 S i,
        TauCeti.Probability.integral_eval_multivariateGaussian 0 S j] at h
      simpa only [φ, Pi.mul_apply, PiLp.zero_apply, mul_zero, sub_zero] using h
    have havg := tendsto_avg_comp_ae hZ_indep tau hZ_law hφ_meas hint_φ
    rw [hcov] at havg
    filter_upwards [havg] with ω hω
    refine hω.congr fun k ↦ ?_
    rw [windowSampleCov_def, windowMatrix_def, Matrix.sampleCovariance_apply, Fintype.card_fin,
      one_div, smul_eq_mul]
    simp [φ]
  have hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ windowSampleCov Z tau k ω) atTop (𝓝 S) := by
    have hae_ij : ∀ᵐ ω ∂P, ∀ i j : ι,
        Tendsto (fun k ↦ windowSampleCov Z tau k ω i j) atTop (𝓝 (S i j)) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hentry_ae i)
    filter_upwards [hae_ij] with ω hω
    exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hω i j
  have hmeas_vec : ∀ k,
      AEMeasurable (fun ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (windowSampleCov Z tau k ω)) P :=
    fun k ↦ (TauCeti.matrixVecMeasurableEquiv 2).measurable.comp_aemeasurable
      (aemeasurable_windowSampleCov tau k fun m hm _ ↦ (hZ_law m hm).aemeasurable)
  have hae_vec : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ TauCeti.matrixVecMeasurableEquiv 2 (windowSampleCov Z tau k ω))
        atTop (𝓝 (TauCeti.matrixVecMeasurableEquiv 2 S)) :=
    hae.mono fun _ hω ↦ continuous_matrixVecMeasurableEquiv.continuousAt.tendsto.comp hω
  exact ⟨hae, tendstoInMeasure_of_tendsto_ae (fun k ↦ (hmeas_vec k).aestronglyMeasurable) hae_vec⟩

/-- **Almost-sure and in-probability consistency of `centeredWindowSampleCov` for Gaussian streams
with arbitrary mean `μ`**: if `Z : ℕ → Ω → EuclideanSpace ℝ ι` is mutually independent under `P`
and `Z m ~ N(μ, S)` for all `m ≥ tau` (`S.PosSemidef`), then `centeredWindowSampleCov Z tau k → S`
almost surely and in probability (`TendstoInMeasure`) as `k → ∞`. -/
theorem tendsto_centeredWindowSampleCov_ae_and_inMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι]
    (Z : ℕ → Ω → EuclideanSpace ℝ ι) (hZ_indep : iIndepFun Z P)
    (tau : ℕ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hZ_law : ∀ m, tau ≤ m → HasLaw (Z m) (multivariateGaussian μ S) P) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ centeredWindowSampleCov Z tau k ω) atTop (𝓝 S)) ∧
    TendstoInMeasure P
      (fun k ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (centeredWindowSampleCov Z tau k ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 S) := by
  let ν := multivariateGaussian μ S
  have hcoord_memLp : ∀ i : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ z i) 2 ν :=
    fun i ↦ IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by simp)
  have hdev_memLp : ∀ i : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ z i - μ i) 2 ν :=
    fun i ↦ (hcoord_memLp i).sub (memLp_const (μ i))
  have hmean_ae : ∀ i : ι,
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ windowSampleMean Z tau k ω i) atTop (𝓝 (μ i)) := fun i ↦ by
    let φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ z i
    have hφ_meas : Measurable φ := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    have hint_φ : Integrable φ ν := (hcoord_memLp i).integrable (by simp)
    have havg := tendsto_avg_comp_ae hZ_indep tau hZ_law hφ_meas hint_φ
    rw [show (∫ z, φ z ∂ν) = μ i from
      TauCeti.Probability.integral_eval_multivariateGaussian μ S i] at havg
    filter_upwards [havg] with ω hω
    exact hω.congr fun k ↦ (windowSampleMean_apply Z tau k ω i).symm
  have hquad_ae : ∀ i j : ι, ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ windowSampleCov (fun s u ↦ Z s u - μ) tau k ω i j) atTop (𝓝 (S i j)) := by
    intro i j
    let φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ (z i - μ i) * (z j - μ j)
    have hφ_meas : Measurable φ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const)).measurable
    have hint_φ : Integrable φ ν := (hdev_memLp i).integrable_mul (hdev_memLp j)
    have hint_dev : ∀ r : ι, ∫ z, (z r - μ r) ∂ν = 0 := fun r ↦ by
      rw [integral_sub ((hcoord_memLp r).integrable (by simp)) (integrable_const (μ r)),
        TauCeti.Probability.integral_eval_multivariateGaussian μ S r, integral_const,
        probReal_univ, one_smul, sub_self]
    have hcov : ∫ z, φ z ∂ν = S i j := by
      have h1 : cov[fun z : EuclideanSpace ℝ ι ↦ z i - μ i, fun z ↦ z j - μ j; ν] = S i j := by
        rw [ProbabilityTheory.covariance_sub_const_left ((hcoord_memLp i).integrable (by simp))
          (μ i), ProbabilityTheory.covariance_sub_const_right
          ((hcoord_memLp j).integrable (by simp)) (μ j)]
        exact ProbabilityTheory.covariance_eval_multivariateGaussian hS i j
      rw [ProbabilityTheory.covariance_eq_sub (hdev_memLp i) (hdev_memLp j),
        hint_dev i, hint_dev j, mul_zero, sub_zero] at h1
      simpa only [φ, Pi.mul_apply] using h1
    have havg := tendsto_avg_comp_ae hZ_indep tau hZ_law hφ_meas hint_φ
    rw [hcov] at havg
    filter_upwards [havg] with ω hω
    refine hω.congr fun k ↦ ?_
    rw [windowSampleCov_def, windowMatrix_def, Matrix.sampleCovariance_apply, Fintype.card_fin,
      one_div, smul_eq_mul]
    simp [φ, PiLp.sub_apply]
  have hentry_ae : ∀ i j : ι,
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ centeredWindowSampleCov Z tau k ω i j) atTop (𝓝 (S i j)) := by
    intro i j
    filter_upwards [hquad_ae i j, hmean_ae i, hmean_ae j] with ω hq hmi hmj
    have hdiff := hq.sub
      ((hmi.sub (tendsto_const_nhds (x := μ i))).mul (hmj.sub (tendsto_const_nhds (x := μ j))))
    simp only [sub_self, mul_zero, sub_zero] at hdiff
    exact hdiff.congr' ((eventually_ne_atTop 0).mono fun k hk ↦
      (centeredWindowSampleCov_eq_sub Z μ tau hk ω i j).symm)
  have hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ centeredWindowSampleCov Z tau k ω) atTop (𝓝 S) := by
    have hae_ij : ∀ᵐ ω ∂P, ∀ i j : ι,
        Tendsto (fun k ↦ centeredWindowSampleCov Z tau k ω i j) atTop (𝓝 (S i j)) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hentry_ae i)
    filter_upwards [hae_ij] with ω hω
    exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hω i j
  have hmeas_vec : ∀ k, AEMeasurable
      (fun ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (centeredWindowSampleCov Z tau k ω)) P :=
    fun k ↦ (TauCeti.matrixVecMeasurableEquiv 2).measurable.comp_aemeasurable
      (aemeasurable_centeredWindowSampleCov tau k fun m hm _ ↦ (hZ_law m hm).aemeasurable)
  have hae_vec : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ TauCeti.matrixVecMeasurableEquiv 2 (centeredWindowSampleCov Z tau k ω))
        atTop (𝓝 (TauCeti.matrixVecMeasurableEquiv 2 S)) :=
    hae.mono fun _ hω ↦ continuous_matrixVecMeasurableEquiv.continuousAt.tendsto.comp hω
  exact ⟨hae, tendstoInMeasure_of_tendsto_ae (fun k ↦ (hmeas_vec k).aestronglyMeasurable) hae_vec⟩

/-- **Post-change covariance consistency on `GaussianChangeProcess`**: for any monitoring process
`G : GaussianChangeProcess Ω p` (with arbitrary constant mean `G.mean`) and any post-change window
start `t` (`1 ≤ t`, `G.changeTime ≤ t`), the mean-centered sample covariance
`centeredWindowSampleCov G.X t k` converges almost surely and in probability under `G.P` to
`G.cov1` as `k → ∞`. -/
theorem GaussianChangeProcess.tendsto_postChange_centeredWindowSampleCov
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (G : GaussianChangeProcess Ω p)
    {t : ℕ} (ht1 : 1 ≤ t) (ht_post : G.changeTime ≤ t) :
    (∀ᵐ ω ∂G.P, Tendsto (fun k ↦ centeredWindowSampleCov G.X t k ω) atTop (𝓝 G.cov1)) ∧
    TendstoInMeasure G.P
      (fun k ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (centeredWindowSampleCov G.X t k ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 G.cov1) :=
  tendsto_centeredWindowSampleCov_ae_and_inMeasure G.X G.indep t G.mean G.posDefCov1.posSemidef
    fun m hm ↦ G.lawPost m (by omega) (by omega)

/-- **Fixed-alternative consistency on `GaussianChangeProcess`**: for any online Gaussian
monitoring process `G : GaussianChangeProcess Ω p` with `G.cov1 ≠ G.cov0`, any post-change
monitoring start `t` (`1 ≤ t`, `G.changeTime ≤ t`), and any `G.P`-a.e. measurable, eventually
symmetric reference covariance estimator `S₀_hat n₀ → G.cov0` in probability, the tracking
statistic built from `centeredWindowSampleCov G.X t k` satisfies all four consistency properties
under `G.P` for every `d : DivergenceKind`. -/
theorem GaussianChangeProcess.fixed_alternative_consistency
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (G : GaussianChangeProcess Ω p)
    (d : DivergenceKind) (hne : G.cov1 ≠ G.cov0)
    {t : ℕ} (ht1 : 1 ≤ t) (ht_post : G.changeTime ≤ t)
    {S₀_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hS₀_meas : ∀ n₀, AEMeasurable (S₀_hat n₀) G.P)
    (hS₀_symm : ∀ᶠ n₀ in atTop, ∀ᵐ ω ∂G.P, (S₀_hat n₀ ω).IsSymm)
    (hS₀_prob : TendstoInMeasure G.P
      (fun n₀ ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₀_hat n₀ ω))
      atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 G.cov0)) :
    0 < spectralDivergence d (relativeCov G.cov0 G.cov1) ∧
    TendstoInMeasure G.P (fun q : ℕ × ℕ ↦ fun ω ↦ (q.2 : ℝ)⁻¹ *
      monitoringStat d q.2 (relativeCov (S₀_hat q.1 ω) (centeredWindowSampleCov G.X t q.2 ω)))
      (atTop ×ˢ atTop) (fun _ ↦ spectralDivergence d (relativeCov G.cov0 G.cov1)) ∧
    TendstoInProbAtTop G.P (fun q : ℕ × ℕ ↦ fun ω ↦
      monitoringStat d q.2 (relativeCov (S₀_hat q.1 ω) (centeredWindowSampleCov G.X t q.2 ω)))
      (atTop ×ˢ atTop) ∧
    (∀ c : ℕ × ℕ → Ω → ℝ, (∀ q, AEMeasurable (c q) G.P) →
      IsBoundedInProb G.P c (atTop ×ˢ atTop) →
      Tendsto (fun q : ℕ × ℕ ↦ G.P.real {ω | c q ω <
        monitoringStat d q.2 (relativeCov (S₀_hat q.1 ω) (centeredWindowSampleCov G.X t q.2 ω))})
        (atTop ×ˢ atTop) (𝓝 1)) := by
  have hS₁_meas : ∀ k, AEMeasurable (centeredWindowSampleCov G.X t k) G.P :=
    fun k ↦ aemeasurable_centeredWindowSampleCov t k fun m hm _ ↦
      (G.lawPost m (by omega) (by omega)).aemeasurable
  have hS₁_prob := (G.tendsto_postChange_centeredWindowSampleCov ht1 ht_post).2
  exact Papers.arxiv_2609_14506.fixed_alternative_consistency d G.posDefCov0 G.posDefCov1 hne
    hS₀_meas hS₁_meas hS₀_symm hS₀_prob hS₁_prob

end SampleCovarianceConsistency

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section ConsistencyWitness

/-- **Joint intended-domain witness for Assumption 1 and fixed-alternative consistency**:
constructs a concrete 2-dimensional `GaussianChangeProcess` on `Measure.infinitePi` with nonzero
mean $\mu = (3, -1)^\top$, $\Sigma_0 = I_2$, $\Sigma_1 = \mathrm{diag}(2, 1) \neq \Sigma_0$, and
change time $\tau = 5$, paired with an independent historical reference stream and mean-centered
window covariance estimators `centeredWindowSampleCov`, satisfying Assumption 1 and all four
consistency conclusions for every `d : DivergenceKind`. -/
theorem exists_consistency_witness (d : DivergenceKind) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (G : GaussianChangeProcess Ω 2)
      (S₀_hat : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ),
      G.mean ≠ 0 ∧ G.cov1 ≠ G.cov0 ∧ 1 ≤ G.changeTime ∧
      (∀ n₀, Measurable (S₀_hat n₀)) ∧
      (∀ n₀ ω, (S₀_hat n₀ ω).IsSymm) ∧
      TendstoInMeasure G.P (fun n₀ ω ↦ TauCeti.matrixVecMeasurableEquiv 2 (S₀_hat n₀ ω))
        atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 G.cov0) ∧
      TendstoInMeasure G.P
        (fun k ω ↦ TauCeti.matrixVecMeasurableEquiv 2
          (centeredWindowSampleCov G.X G.changeTime k ω))
        atTop (fun _ ↦ TauCeti.matrixVecMeasurableEquiv 2 G.cov1) ∧
      0 < spectralDivergence d (relativeCov G.cov0 G.cov1) ∧
      TendstoInMeasure G.P (fun q : ℕ × ℕ ↦ fun ω ↦ (q.2 : ℝ)⁻¹ * monitoringStat d q.2
        (relativeCov (S₀_hat q.1 ω) (centeredWindowSampleCov G.X G.changeTime q.2 ω)))
        (atTop ×ˢ atTop) (fun _ ↦ spectralDivergence d (relativeCov G.cov0 G.cov1)) ∧
      TendstoInProbAtTop G.P (fun q : ℕ × ℕ ↦ fun ω ↦ monitoringStat d q.2
        (relativeCov (S₀_hat q.1 ω) (centeredWindowSampleCov G.X G.changeTime q.2 ω)))
        (atTop ×ˢ atTop) ∧
      (∀ c : ℕ × ℕ → Ω → ℝ, (∀ q, AEMeasurable (c q) G.P) →
        IsBoundedInProb G.P c (atTop ×ˢ atTop) →
        Tendsto (fun q : ℕ × ℕ ↦ G.P.real {ω | c q ω < monitoringStat d q.2
          (relativeCov (S₀_hat q.1 ω) (centeredWindowSampleCov G.X G.changeTime q.2 ω))})
          (atTop ×ˢ atTop) (𝓝 1)) := by
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -1]
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let tau : ℕ := 5
  have hμ_ne : μ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [μ] at h0
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  have hS₁ : S₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hne : S₁ ≠ S₀ := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [S₀, S₁] at h00
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  let laws : ℕ → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := fun t ↦
    if t < tau then (multivariateGaussian μ S₀).prod (multivariateGaussian μ S₀)
    else (multivariateGaussian μ S₀).prod (multivariateGaussian μ S₁)
  let instLawsProb : ∀ t, IsProbabilityMeasure (laws t) := fun t ↦ by
    dsimp only [laws]
    split_ifs <;> infer_instance
  let P : Measure Ω := Measure.infinitePi laws
  let instPProb : IsProbabilityMeasure P := inferInstance
  let X_ref : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦ (ω n).1
  let X_mon : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ (ω t).2
  have hstep_indep : iIndepFun (fun t (ω : Ω) ↦ ω t) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi laws
  have hX_ref_indep : iIndepFun X_ref P :=
    hstep_indep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hX_mon_indep : iIndepFun X_mon P :=
    hstep_indep.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  have hX_ref_law : ∀ m, 1 ≤ m → HasLaw (X_ref m) (multivariateGaussian μ S₀) P := fun m _ ↦ by
    refine HasLaw.mk (measurable_fst.comp (measurable_pi_apply m)).aemeasurable ?_
    have hev := Measure.infinitePi_map_eval laws m
    have hmap : P.map (X_ref m) = (P.map fun ω : Ω ↦ ω m).map Prod.fst :=
      (Measure.map_map measurable_fst (measurable_pi_apply m)).symm
    rw [hmap, hev]
    dsimp only [laws]
    split_ifs <;> simp [Measure.map_fst_prod]
  have hlaw_pre : ∀ t, 1 ≤ t → t < tau → HasLaw (X_mon t) (multivariateGaussian μ S₀) P :=
    fun t _ ht ↦ by
      refine HasLaw.mk (measurable_snd.comp (measurable_pi_apply t)).aemeasurable ?_
      have hev := Measure.infinitePi_map_eval laws t
      have hmap : P.map (X_mon t) = (P.map fun ω : Ω ↦ ω t).map Prod.snd :=
        (Measure.map_map measurable_snd (measurable_pi_apply t)).symm
      rw [hmap, hev]
      simp [laws, ht, Measure.map_snd_prod]
  have hlaw_post : ∀ t, 1 ≤ t → tau ≤ t → HasLaw (X_mon t) (multivariateGaussian μ S₁) P :=
    fun t _ ht ↦ by
      have hnot : ¬ t < tau := not_lt.mpr ht
      refine HasLaw.mk (measurable_snd.comp (measurable_pi_apply t)).aemeasurable ?_
      have hev := Measure.infinitePi_map_eval laws t
      have hmap : P.map (X_mon t) = (P.map fun ω : Ω ↦ ω t).map Prod.snd :=
        (Measure.map_map measurable_snd (measurable_pi_apply t)).symm
      rw [hmap, hev]
      simp [laws, hnot, Measure.map_snd_prod]
  let G : GaussianChangeProcess Ω 2 :=
    { P := P, isProbabilityMeasure := instPProb, X := X_mon, mean := μ, cov0 := S₀, cov1 := S₁,
      changeTime := tau, posDefCov0 := hS₀, posDefCov1 := hS₁, indep := hX_mon_indep,
      lawPre := hlaw_pre, lawPost := hlaw_post }
  let S₀_hat : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ := fun n₀ ω ↦ centeredWindowSampleCov X_ref 1 n₀ ω
  have hS₀_meas : ∀ n₀, Measurable (S₀_hat n₀) := fun n₀ ↦
    measurable_centeredWindowSampleCov (fun m ↦ measurable_fst.comp (measurable_pi_apply m)) 1 n₀
  have hS₀_symm : ∀ n₀ ω, (S₀_hat n₀ ω).IsSymm := fun n₀ ω ↦
    isSymm_centeredWindowSampleCov X_ref 1 n₀ ω
  have hS₀_prob :=
    (tendsto_centeredWindowSampleCov_ae_and_inMeasure X_ref hX_ref_indep 1 μ hS₀.posSemidef
      hX_ref_law).2
  have htau1 : 1 ≤ G.changeTime := show 1 ≤ 5 by decide
  have hS₁_prob := (G.tendsto_postChange_centeredWindowSampleCov htau1 le_rfl).2
  have hcons := G.fixed_alternative_consistency d hne htau1 le_rfl
    (fun n₀ ↦ (hS₀_meas n₀).aemeasurable)
    (Eventually.of_forall fun n₀ ↦ ae_of_all G.P (hS₀_symm n₀)) hS₀_prob
  exact ⟨Ω, inferInstance, G, S₀_hat, hμ_ne, hne, htau1, hS₀_meas, hS₀_symm, hS₀_prob, hS₁_prob,
    hcons⟩

end ConsistencyWitness

end Papers.arxiv_2609_14506

end
