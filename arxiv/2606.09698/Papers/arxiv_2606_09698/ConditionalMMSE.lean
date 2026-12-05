module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Optimal Feedback Communication
   with Information Maximization and Distortion Minimization", arXiv:2606.09698 (v1),
   https://arxiv.org/abs/2606.09698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09698.InformationMaximization
public import Papers.arxiv_2606_09698.MajorizationQuantile

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalProbability
import PaperLib.Statistics.Bayesian.MeanSquareError

/-!
# Conditional Expectation Decomposition and Quadratic Form of MMSE

This module formalizes the $Y^{t-1}$-dependent step encoder (`\eqref{eq:Y-depend_phi}`), the
minimum mean squared error (`\eqref{eq:mmse_W|Yt_def}`), the information maximization-distortion
minimization criterion (`\eqref{eq:opt_mmse}`), the Pythagorean reduction to maximizing
$\mathbb{E}[\mathbb{E}[W \mid Y^t]^2]$ (`\eqref{eq:opt_EW|Y]^2}`), Lemma 3 (`\label{lm:E[W|Y]}`),
Lemma 4 (`\label{lm:E[W|Y]^2}`), and the quantile-partition integral representation
(`\eqref{eq:def_S*_unif_PX}`–`\eqref{eq:b_def}`) from Sections 2 and 4 of Aolin Xu,
*Optimal Feedback Communication with Information Maximization and Distortion Minimization*,
`arXiv:2606.09698v1`.

## Main declarations

* `Papers.«arxiv-2606.09698».stepEncoder`: the $Y^{t-1}$-dependent encoder
  $\phi_{t, y^{t-1}}(w) = \varphi_t(w, y^{t-1})$ (`\eqref{eq:Y-depend_phi}`).
* `Papers.«arxiv-2606.09698».mmse`, `Papers.«arxiv-2606.09698».mmsePrefix`,
  `Papers.«arxiv-2606.09698».IsInfoMaxMMSEOptimal`: minimum mean squared error
  $\mathrm{mmse}(W \mid Y^t)$ (`\eqref{eq:mmse_W|Yt_def}`) and the greedy joint optimality
  criterion (`\eqref{eq:opt_mmse}`).
* `Papers.«arxiv-2606.09698».mmse_eq_integral_sub_condExp_sq`,
  `Papers.«arxiv-2606.09698».mmse_eq_integral_sq_sub_integral_condExp_sq`: MMSE attainment by
  $\mathbb{E}[W \mid Z]$ and Pythagorean decomposition (`\eqref{eq:opt_EW|Y]^2}`).
* `Papers.«arxiv-2606.09698».fiberMean`,
  `Papers.«arxiv-2606.09698».integral_condExp_sq_prefix_eq_sum_fiberMean`,
  `Papers.«arxiv-2606.09698».fiberMean_prefix_and_output_eq_sum`:
  Lemma 3 (`\label{lm:E[W|Y]}`, `\eqref{eq:lm_E[W|Yt]_1}` and `\eqref{eq:lm_E[W|Yt]_2}`).
* `Papers.«arxiv-2606.09698».condPosteriorMeanVec`,
  `Papers.«arxiv-2606.09698».condStepExpectedSq_eq_quadForm`:
  Lemma 4 (`\label{lm:E[W|Y]^2}`, `\eqref{eq:bKb_form}` and `\eqref{eq:b_def}`).
* `Papers.«arxiv-2606.09698».inducedQuantilePartition`,
  `Papers.«arxiv-2606.09698».condPosteriorMeanVec_eq_partitionIntegralVec`:
  representation of $\boldsymbol{b}_{y^{t-1}}(i)$ as the quantile integral over the
  $y^{t-1}$-dependent partition $\mathcal{S}_{y^{t-1}}(i)$.

## Source correspondence

* `\eqref{eq:Y-depend_phi}`–`\eqref{eq:mmse_W|Yt_def}` (`arXiv:2606.09698v1`, lines 178–189):
  `stepEncoder`, `mmse`, `mmsePrefix`, `IsInfoMaxMMSEOptimal`.
* `\eqref{eq:opt_EW|Y]^2}` (`arXiv:2606.09698v1`, lines 255–263):
  `mmse_eq_integral_sub_condExp_sq`, `mmse_eq_integral_sq_sub_integral_condExp_sq`.
* Lemma 3 (`\label{lm:E[W|Y]}`, `arXiv:2606.09698v1`, lines 266–328):
  `integral_condExp_sq_prefix_eq_sum_fiberMean`, `fiberMean_prefix_and_output_eq_sum`.
* Lemma 4 (`\label{lm:E[W|Y]^2}`, `arXiv:2606.09698v1`, lines 331–363):
  `condPosteriorMeanVec`, `condStepExpectedSq_eq_quadForm`.
* Quantile-partition representation (`arXiv:2606.09698v1`, lines 375–395):
  `inducedQuantilePartition`, `isUnitIntervalPartition_inducedQuantilePartition`,
  `volume_real_inducedQuantilePartition_eq`, `condPosteriorMeanVec_eq_partitionIntegralVec`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_09698

section StepEncoderAndMMSE

variable {Ω W' X' Y' α : Type*}

/-- The $Y^{t-1}$-dependent encoding function $\phi_{t, y^{t-1}} : \mathcal{W} \to \mathcal{X}$
induced by a causal feedback encoder $\varphi_t : \mathcal{W} \times \mathcal{Y}^{t-1} \to
\mathcal{X}$ via $\phi_{t, y^{t-1}}(w) = \varphi_t(w, y^{t-1})$ (`\eqref{eq:Y-depend_phi}`). -/
@[expose] def stepEncoder {n : ℕ} (φ : EncoderSeq W' X' Y' n) (t : Fin n)
    (y_prev : Fin t.1 → Y') (w : W') : X' :=
  φ t (w, y_prev)

theorem measurable_stepEncoder [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    {n : ℕ} {φ : EncoderSeq W' X' Y' n} {t : Fin n} (hφ : Measurable (φ t))
    (y_prev : Fin t.1 → Y') :
    Measurable (stepEncoder φ t y_prev) :=
  hφ.comp (measurable_id.prodMk measurable_const)

/-- Minimum mean squared error $\mathrm{mmse}(W \mid Z) = \inf_{\psi} \mathbb{E}[(W - \psi(Z))^2]$
taken over measurable square-integrable estimators $\psi : \alpha \to \mathbb{R}$
(`\eqref{eq:mmse_W|Yt_def}`). -/
noncomputable def mmse [MeasurableSpace Ω] [MeasurableSpace α] (P : Measure Ω)
    (W : Ω → ℝ) (Z : Ω → α) : ℝ :=
  sInf { e : ℝ | ∃ ψ : α → ℝ, Measurable ψ ∧ MemLp (ψ ∘ Z) 2 P ∧
    e = ∫ ω, (W ω - ψ (Z ω)) ^ 2 ∂P }

/-- Step-$t$ minimum mean squared error $\mathrm{mmse}(W \mid Y^t)$ given the outputs
$(Y_0, \ldots, Y_t)$ up to and including step $t : \mathrm{Fin}\,n$. -/
@[expose] noncomputable def mmsePrefix [MeasurableSpace Ω] [MeasurableSpace Y'] (P : Measure Ω)
    (W : Ω → ℝ) {n : ℕ} (Y : Fin n → Ω → Y') (t : Fin n) : ℝ :=
  mmse P W (prefixTake (t.1 + 1) (Nat.succ_le_of_lt t.2) ∘ outputTuple Y)

theorem mmsePrefix_def [MeasurableSpace Ω] [MeasurableSpace Y'] (P : Measure Ω)
    (W : Ω → ℝ) {n : ℕ} (Y : Fin n → Ω → Y') (t : Fin n) :
    mmsePrefix P W Y t =
      mmse P W (prefixTake (t.1 + 1) (Nat.succ_le_of_lt t.2) ∘ outputTuple Y) :=
  rfl

/-- **Information maximization–distortion minimization optimality (`\eqref{eq:opt_mmse}`)**:
given an information-maximizing causal prefix `φ` up to step `t` (generating $Y^{t-1}$),
$\varphi \in \mathsf{\Phi}$ (`infoMaxEncoders μW κ n`) greedily achieves the minimum
$\mathrm{mmse}(W \mid Y^t)$ at step $t$ among all information-maximizing extensions $\varphi' \in
\mathsf{\Phi}$ sharing the prefix $(\varphi_0, \ldots, \varphi_{t-1})$ (`\eqref{eq:opt_mmse}`). -/
def IsInfoMaxMMSEOptimal [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    (μW : Measure W') (κ : Kernel X' Y') {n : ℕ} (wVal : W' → ℝ)
    (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ) (t : Fin n) : Prop :=
  φ ∈ infoMaxEncoders μW κ n ∧
    ∀ (φ' : EncoderSeq W' X' Y' n) (hφ' : IsMeasurableEncoderSeq φ'),
      φ' ∈ infoMaxEncoders μW κ n →
      (∀ s : Fin n, s < t → φ' s = φ s) →
        mmsePrefix (feedbackMeasure μW κ φ hφ) (wVal ∘ Prod.fst) (fun i ω ↦ ω.2.2 i) t ≤
          mmsePrefix (feedbackMeasure μW κ φ' hφ') (wVal ∘ Prod.fst) (fun i ω ↦ ω.2.2 i) t

theorem isInfoMaxMMSEOptimal_iff [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    (μW : Measure W') (κ : Kernel X' Y') {n : ℕ} (wVal : W' → ℝ)
    (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ) (t : Fin n) :
    IsInfoMaxMMSEOptimal μW κ wVal φ hφ t ↔
      φ ∈ infoMaxEncoders μW κ n ∧
        ∀ (φ' : EncoderSeq W' X' Y' n) (hφ' : IsMeasurableEncoderSeq φ'),
          φ' ∈ infoMaxEncoders μW κ n →
          (∀ s : Fin n, s < t → φ' s = φ s) →
            mmsePrefix (feedbackMeasure μW κ φ hφ) (wVal ∘ Prod.fst) (fun i ω ↦ ω.2.2 i) t ≤
              mmsePrefix (feedbackMeasure μW κ φ' hφ') (wVal ∘ Prod.fst) (fun i ω ↦ ω.2.2 i) t :=
  Iff.rfl

/-- **MMSE attainment by conditional expectation**: for any square-integrable $W$ and measurable
observation $Z$, $\mathrm{mmse}(W \mid Z) = \mathbb{E}[(W - \mathbb{E}[W \mid Z])^2]$. -/
theorem mmse_eq_integral_sub_condExp_sq [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P)
    {Z : Ω → α} (hZ : Measurable Z) :
    mmse P W Z = ∫ ω, (W ω - P[W | MeasurableSpace.comap Z inferInstance] ω) ^ 2 ∂P := by
  have hcond_meas : Measurable[MeasurableSpace.comap Z inferInstance]
      (P[W | MeasurableSpace.comap Z inferInstance]) :=
    (stronglyMeasurable_condExp (μ := P) (m := MeasurableSpace.comap Z inferInstance)
      (f := W)).measurable
  obtain ⟨ψ_opt, hψ_opt_meas, hψ_opt_eq⟩ := hcond_meas.exists_eq_measurable_comp
  have hψ_opt_lp : MemLp (ψ_opt ∘ Z) 2 P := by
    rw [← hψ_opt_eq]; exact hW.condExp (by norm_num)
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨ψ_opt, hψ_opt_meas, hψ_opt_lp, ?_⟩
    · rintro _ ⟨ψ, _, _, rfl⟩
      exact integral_nonneg fun ω ↦ sq_nonneg _
    · have hfn : (fun ω ↦ (W ω - ψ_opt (Z ω)) ^ 2) =
          fun ω ↦ (W ω - P[W | MeasurableSpace.comap Z inferInstance] ω) ^ 2 := by
        ext ω; exact congrArg (fun r ↦ (W ω - r) ^ 2) (congrFun hψ_opt_eq ω).symm
      rw [hfn]
  · refine le_csInf ⟨∫ ω, (W ω - ψ_opt (Z ω)) ^ 2 ∂P, ψ_opt, hψ_opt_meas, hψ_opt_lp, rfl⟩ ?_
    rintro _ ⟨ψ, hψ_meas, hψ_lp, rfl⟩
    have hψZ_meas : Measurable[MeasurableSpace.comap Z inferInstance] (ψ ∘ Z) :=
      hψ_meas.comp (comap_measurable Z)
    exact ProbabilityTheory.integral_sub_condExp_sq_le hZ.comap_le hW
      hψZ_meas.aestronglyMeasurable hψ_lp

/-- **Pythagorean MMSE identity (`\eqref{eq:opt_EW|Y]^2}`)**:
$\mathrm{mmse}(W \mid Z) = \mathbb{E}[W^2] - \mathbb{E}[\mathbb{E}[W \mid Z]^2]$. -/
theorem mmse_eq_integral_sq_sub_integral_condExp_sq [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P)
    {Z : Ω → α} (hZ : Measurable Z) :
    mmse P W Z = ∫ ω, W ω ^ 2 ∂P - ∫ ω, P[W | MeasurableSpace.comap Z inferInstance] ω ^ 2 ∂P := by
  rw [mmse_eq_integral_sub_condExp_sq hW hZ]
  exact ProbabilityTheory.integral_sub_condExp_sq hZ.comap_le hW

/-- Equivalent maximization criterion (`\eqref{eq:opt_EW|Y]^2}`): when two models induce the same
source second moment $\mathbb{E}[W^2]$, minimizing $\mathrm{mmse}(W \mid Z)$ is equivalent to
maximizing $\mathbb{E}[\mathbb{E}[W \mid Z]^2]$. -/
theorem mmse_le_iff_integral_condExp_sq_ge {Ω₁ Ω₂ α₁ α₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α₁] [MeasurableSpace α₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {W₁ : Ω₁ → ℝ} (hW₁ : MemLp W₁ 2 P₁) {W₂ : Ω₂ → ℝ} (hW₂ : MemLp W₂ 2 P₂)
    (hW_eq : ∫ ω, W₁ ω ^ 2 ∂P₁ = ∫ ω, W₂ ω ^ 2 ∂P₂)
    {Z₁ : Ω₁ → α₁} (hZ₁ : Measurable Z₁) {Z₂ : Ω₂ → α₂} (hZ₂ : Measurable Z₂) :
    mmse P₁ W₁ Z₁ ≤ mmse P₂ W₂ Z₂ ↔
      ∫ ω, P₂[W₂ | MeasurableSpace.comap Z₂ inferInstance] ω ^ 2 ∂P₂ ≤
        ∫ ω, P₁[W₁ | MeasurableSpace.comap Z₁ inferInstance] ω ^ 2 ∂P₁ := by
  rw [mmse_eq_integral_sq_sub_integral_condExp_sq hW₁ hZ₁,
    mmse_eq_integral_sq_sub_integral_condExp_sq hW₂ hZ₂, hW_eq]
  exact sub_le_sub_iff_left _

end StepEncoderAndMMSE

section DiscreteConditioningLemmas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional expectation $\mathbb{E}[W \mid A] = \mathbb{P}(A)^{-1} \int_A W \, d\mathbb{P}$
given an event $A \subseteq \Omega$ (equal to $0$ when $\mathbb{P}(A) = 0$). -/
noncomputable def fiberMean (P : Measure Ω) (W : Ω → ℝ) (A : Set Ω) : ℝ :=
  (P.real A)⁻¹ * ∫ ω in A, W ω ∂P

theorem fiberMean_eq_zero_of_measure_zero {P : Measure Ω} (W : Ω → ℝ) {A : Set Ω}
    (hA : P A = 0) : fiberMean P W A = 0 := by
  simp [fiberMean, measureReal_def, hA]

theorem measureReal_mul_fiberMean {P : Measure Ω} [IsFiniteMeasure P] (W : Ω → ℝ)
    {A : Set Ω} (hA : P A ≠ 0) :
    P.real A * fiberMean P W A = ∫ ω in A, W ω ∂P := by
  have hAr : P.real A ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hA, measure_ne_top P A⟩
  simp [fiberMean, mul_inv_cancel_left₀ hAr]

theorem fiberMean_eq_integral_cond {P : Measure Ω} (W : Ω → ℝ)
    (A : Set Ω) :
    fiberMean P W A = ∫ ω, W ω ∂(P[|A]) := by
  simp only [fiberMean, ProbabilityTheory.cond, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_inv, measureReal_def, smul_eq_mul]

/-- Explicit discrete formula for $\mathbb{E}[W \mid Z]$ when $Z$ takes values in a finite
discrete space $\alpha$: $\mathbb{E}[W \mid Z](\omega) = \mathbb{E}[W \mid Z = Z(\omega)]$ a.s. -/
theorem condExp_ae_eq_fiberMean_of_fintype {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P]
    {W : Ω → ℝ} (hW : MemLp W 2 P) {Z : Ω → α} (hZ : Measurable Z) :
    P[W | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      fun ω ↦ fiberMean P W (Z ⁻¹' {Z ω}) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let g : α → ℝ := fun z ↦ fiberMean P W (Z ⁻¹' {z})
  have hgZ_meas : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] (g ∘ Z) :=
    (Measurable.of_discrete.comp (comap_measurable Z)).stronglyMeasurable
  have hgZ_int : Integrable (g ∘ Z) P := by
    have hb : ∀ ω, ‖(g ∘ Z) ω‖ ≤ ∑ z : α, |g z| := fun ω ↦
      (Real.norm_eq_abs _).le.trans
        (Finset.single_le_sum (fun z _ ↦ abs_nonneg (g z)) (Finset.mem_univ (Z ω)))
    exact Integrable.of_bound (hgZ_meas.aestronglyMeasurable.mono hZ.comap_le)
      (∑ z : α, |g z|) (Eventually.of_forall hb)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le (hW.integrable (by norm_num))
    (fun s _ _ ↦ hgZ_int.integrableOn) (fun s hs _ ↦ ?_)
    hgZ_meas.aestronglyMeasurable).symm
  rcases hs with ⟨T, _, rfl⟩
  let S_T : Finset α := Finset.univ.filter (fun z ↦ z ∈ T)
  have hdisj : ∀ a b : α, a ≠ b → Disjoint (Z ⁻¹' {a}) (Z ⁻¹' {b}) := fun a b hab ↦
    Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)
  have hmeas_fib : ∀ z : α, MeasurableSet (Z ⁻¹' {z}) := fun z ↦ hZ (MeasurableSet.singleton z)
  have hunion : Z ⁻¹' T = ⋃ z ∈ S_T, Z ⁻¹' {z} := by ext ω; simp [S_T]
  rw [hunion, integral_biUnion_finset S_T (fun z _ ↦ hmeas_fib z)
    (fun a _ b _ hab ↦ hdisj a b hab) (fun z _ ↦ hgZ_int.integrableOn),
    integral_biUnion_finset S_T (fun z _ ↦ hmeas_fib z)
      (fun a _ b _ hab ↦ hdisj a b hab)
      (fun z _ ↦ (hW.integrable (by norm_num)).integrableOn)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hconst : ∫ ω in Z ⁻¹' {z}, (g ∘ Z) ω ∂P = P.real (Z ⁻¹' {z}) * g z := by
    have hcongr : Set.EqOn (g ∘ Z) (fun _ ↦ g z) (Z ⁻¹' {z}) := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [g, hω]
    rw [setIntegral_congr_fun (hmeas_fib z) hcongr, setIntegral_const, smul_eq_mul]
  rw [hconst]
  by_cases hz : P (Z ⁻¹' {z}) = 0
  · simp [g, fiberMean_eq_zero_of_measure_zero W hz, setIntegral_measure_zero W hz]
  · exact measureReal_mul_fiberMean W hz

/-- Second moment of discrete conditional expectation:
$\mathbb{E}[\mathbb{E}[W \mid Z]^2] =
\sum_{z : \alpha} \mathbb{P}(Z = z) \, \mathbb{E}[W \mid Z = z]^2$. -/
theorem integral_condExp_sq_eq_sum_fiberMean {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P]
    {W : Ω → ℝ} (hW : MemLp W 2 P) {Z : Ω → α} (hZ : Measurable Z) :
    ∫ ω, P[W | MeasurableSpace.comap Z inferInstance] ω ^ 2 ∂P =
      ∑ z : α, P.real (Z ⁻¹' {z}) * fiberMean P W (Z ⁻¹' {z}) ^ 2 := by
  let g : α → ℝ := fun z ↦ fiberMean P W (Z ⁻¹' {z})
  have hae : (fun ω ↦ P[W | MeasurableSpace.comap Z inferInstance] ω ^ 2) =ᵐ[P]
      fun ω ↦ g (Z ω) ^ 2 :=
    (condExp_ae_eq_fiberMean_of_fintype hW hZ).mono fun ω hω ↦ by simp [g, hω]
  rw [integral_congr_ae hae]
  have hdisj : ∀ a b : α, a ≠ b → Disjoint (Z ⁻¹' {a}) (Z ⁻¹' {b}) := fun a b hab ↦
    Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)
  have hmeas_fib : ∀ z : α, MeasurableSet (Z ⁻¹' {z}) := fun z ↦ hZ (MeasurableSet.singleton z)
  have hg_int : Integrable (fun ω ↦ g (Z ω) ^ 2) P := by
    have hb : ∀ ω, ‖g (Z ω) ^ 2‖ ≤ ∑ z : α, g z ^ 2 := fun ω ↦
      (Real.norm_of_nonneg (sq_nonneg _)).le.trans
        (Finset.single_le_sum (fun z _ ↦ sq_nonneg (g z)) (Finset.mem_univ (Z ω)))
    have hmeas_g2 : Measurable (fun ω ↦ g (Z ω) ^ 2) :=
      ((Measurable.of_discrete (f := g)).comp hZ).pow_const 2
    exact Integrable.of_bound hmeas_g2.aestronglyMeasurable
      (∑ z : α, g z ^ 2) (Eventually.of_forall hb)
  have huniv : (Set.univ : Set Ω) = ⋃ z ∈ (Finset.univ : Finset α), Z ⁻¹' {z} := by ext ω; simp
  rw [← setIntegral_univ, huniv,
    integral_biUnion_finset Finset.univ (fun z _ ↦ hmeas_fib z)
      (fun a _ b _ hab ↦ hdisj a b hab) (fun z _ ↦ hg_int.integrableOn)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcongr : Set.EqOn (fun ω ↦ g (Z ω) ^ 2) (fun _ ↦ g z ^ 2) (Z ⁻¹' {z}) := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp [hω]
  rw [setIntegral_congr_fun (hmeas_fib z) hcongr, setIntegral_const, smul_eq_mul]

private lemma map_right_eq_bind_of_isChannelMarkovChain
    {Z' : Type*} [MeasurableSpace Z'] {k l : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel (Fin k) (Fin l)} [IsMarkovKernel κ]
    {Z : Ω → Z'} (hZ : Measurable Z) {X : Ω → Fin k} (hX : Measurable X)
    {Y : Ω → Fin l} (hY : Measurable Y)
    (hM : IsChannelMarkovChain P κ Z X Y) :
    P.map Y = (P.map X).bind κ := by
  obtain ⟨_, _, _, htriple⟩ := isChannelMarkovChain_iff.1 hM
  have hmapY : P.map Y = (P.map (fun ω ↦ ((Z ω, X ω), Y ω))).map Prod.snd := by
    rw [Measure.map_map measurable_snd ((hZ.prodMk hX).prodMk hY)]; rfl
  rw [hmapY, htriple]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply measurable_snd hB, Measure.bind_apply hB κ.aemeasurable,
    Measure.compProd_apply (measurable_snd hB)]
  change ∫⁻ a : Z' × Fin k, κ a.2 B ∂Measure.map (fun ω ↦ (Z ω, X ω)) P =
    ∫⁻ a : Fin k, κ a B ∂Measure.map X P
  rw [← lintegral_map (Kernel.measurable_coe κ hB) measurable_snd]
  have hfst_snd : (P.map (fun ω ↦ (Z ω, X ω))).map Prod.snd = P.map X := by
    rw [Measure.map_map measurable_snd (hZ.prodMk hX)]; rfl
  rw [hfst_snd]

/-- Disintegration of a set integral against a channel Markov chain $(W, Z) - X - Y$ on finite
alphabets where $W$ is measurable: for any measurable set $B$ in $\sigma(Z)$ and
$y \in \mathcal{Y}$, $\int_{Z^{-1}(B) \cap \{Y = y\}} W \, d\mathbb{P} =$
$\sum_{x \in \mathcal{X}} \kappa(x)(\{y\})
\int_{Z^{-1}(B) \cap \{X = x\}} W \, d\mathbb{P}$. -/
theorem setIntegral_inter_preimage_eq_sum_of_isChannelMarkovChain
    {Z' : Type*} [MeasurableSpace Z'] {k l : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel (Fin k) (Fin l)} [IsMarkovKernel κ]
    {W : Ω → ℝ} (hW_meas : Measurable W) (hW : Integrable W P)
    {Z : Ω → Z'} (hZ : Measurable Z) {X : Ω → Fin k} (hX : Measurable X)
    {Y : Ω → Fin l} (hY : Measurable Y)
    (hM : IsChannelMarkovChain P κ (fun ω ↦ (W ω, Z ω)) X Y)
    {B : Set Z'} (hB : MeasurableSet B) (y : Fin l) :
    ∫ ω in Z ⁻¹' B ∩ Y ⁻¹' {y}, W ω ∂P =
      ∑ x : Fin k, (κ x).real {y} * ∫ ω in Z ⁻¹' B ∩ X ⁻¹' {x}, W ω ∂P := by
  obtain ⟨_, _, _, htriple⟩ := isChannelMarkovChain_iff.1 hM
  let E : Set Ω := (Y ⁻¹' {y})
  have hE : MeasurableSet E := hY (MeasurableSet.singleton y)
  let fZX : Ω → (ℝ × Z') × Fin k := fun ω ↦ ((W ω, Z ω), X ω)
  have hfZX : Measurable fZX := (hW_meas.prodMk hZ).prodMk hX
  have hm_le : MeasurableSpace.comap fZX inferInstance ≤ ‹MeasurableSpace Ω› := hfZX.comap_le
  have hcond_ind : P[E.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap fZX inferInstance] =ᵐ[P] fun ω ↦ (κ (X ω)).real {y} := by
    have hdisj_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hE
    have hfin_meas : Measurable (fun x : Fin k ↦ (κ x).real {y}) := Measurable.of_discrete
    have hmeas_rhs : StronglyMeasurable[MeasurableSpace.comap fZX inferInstance]
        (fun ω ↦ (κ (X ω)).real {y}) :=
      ((hfin_meas.comp measurable_snd).comp (comap_measurable fZX)).stronglyMeasurable
    have hle_one : ∀ x : Fin k, (κ x).real {y} ≤ 1 := fun x ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (measure_mono (Set.subset_univ ({y} : Set (Fin l)))).trans measure_univ.le)
    have hrhs_int : Integrable (fun ω ↦ (κ (X ω)).real {y}) P :=
      Integrable.of_bound (hmeas_rhs.aestronglyMeasurable.mono hm_le) 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact hle_one (X ω))
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hdisj_int
      (fun s _ _ ↦ hrhs_int.integrableOn) (fun s hs _ ↦ ?_)
      hmeas_rhs.aestronglyMeasurable).symm
    rcases hs with ⟨S, hS, rfl⟩
    have hlhs : ∫ ω in fZX ⁻¹' S, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        P.real (fZX ⁻¹' S ∩ Y ⁻¹' {y}) := by
      rw [integral_indicator hE, Measure.restrict_restrict hE, Set.inter_comm,
        setIntegral_const, smul_eq_mul, mul_one]
    have hrhs : ∫ ω in fZX ⁻¹' S, (κ (X ω)).real {y} ∂P =
        (P.map (fun ω ↦ (fZX ω, Y ω))).real (S ×ˢ {y}) := by
      rw [htriple, measureReal_def,
        Measure.compProd_apply_prod hS (MeasurableSet.singleton y),
        ← lintegral_indicator hS]
      have hmap_int : ∫ ω in fZX ⁻¹' S, (κ (X ω)).real {y} ∂P =
          ∫ p in S, (κ p.2).real {y} ∂P.map fZX :=
        (setIntegral_map hS (hfin_meas.comp measurable_snd).aestronglyMeasurable
          hfZX.aemeasurable).symm
      rw [hmap_int, ← integral_indicator hS,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun p ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) p)
          ((hfin_meas.comp measurable_snd).indicator hS).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun p ↦ ?_
      by_cases hp : p ∈ S
      · simp [hp, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (κ p.2) {y})]
      · simp [hp]
    rw [hlhs, hrhs]
    have hpre : ((fun ω ↦ (fZX ω, Y ω)) ⁻¹' (S ×ˢ {y})) = fZX ⁻¹' S ∩ Y ⁻¹' {y} := by
      ext ω; simp
    rw [measureReal_def, Measure.map_apply (hfZX.prodMk hY)
      (hS.prod (MeasurableSet.singleton y)), hpre]
    rfl
  let A_x : Fin k → Set Ω := fun x ↦ Z ⁻¹' B ∩ X ⁻¹' {x}
  have hA_x_meas : ∀ x : Fin k, MeasurableSet[MeasurableSpace.comap fZX inferInstance] (A_x x) :=
    fun x ↦ ⟨(Set.univ ×ˢ B) ×ˢ {x}, (MeasurableSet.univ.prod hB).prod (MeasurableSet.singleton x),
      by ext ω; simp [fZX, A_x]⟩
  have hA_x_meas₀ : ∀ x : Fin k, MeasurableSet (A_x x) := fun x ↦ hm_le _ (hA_x_meas x)
  have hdisj : ∀ a b : Fin k, a ≠ b → Disjoint (A_x a) (A_x b) := fun a b hab ↦
    Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.2.symm.trans hb.2)
  have hunion : Z ⁻¹' B ∩ Y ⁻¹' {y} = ⋃ x ∈ (Finset.univ : Finset (Fin k)), A_x x ∩ Y ⁻¹' {y} := by
    ext ω; simp [A_x]
  rw [hunion, integral_biUnion_finset Finset.univ
    (fun x _ ↦ (hA_x_meas₀ x).inter hE)
    (fun a _ b _ hab ↦ (hdisj a b hab).mono Set.inter_subset_left Set.inter_subset_left)
    (fun x _ ↦ hW.integrableOn)]
  have hW_smeas : StronglyMeasurable[MeasurableSpace.comap fZX inferInstance] W :=
    ((measurable_fst.comp measurable_fst).comp (comap_measurable fZX)).stronglyMeasurable
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hstep1 : ∫ ω in A_x x ∩ Y ⁻¹' {y}, W ω ∂P =
      ∫ ω in A_x x, E.indicator (fun _ ↦ (1 : ℝ)) ω * W ω ∂P := by
    rw [← setIntegral_indicator hE]
    refine setIntegral_congr_fun (hA_x_meas₀ x) fun ω _ ↦ ?_
    by_cases hωE : ω ∈ E <;> simp [E, hωE]
  have hbd : ∀ ω, |E.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [hω]
  have hprod_int : Integrable (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * W ω) P :=
    hW.bdd_mul ((integrable_const (1 : ℝ)).indicator hE).aestronglyMeasurable
      (Eventually.of_forall hbd)
  have h_eq_cond := condExp_mul_of_stronglyMeasurable_right hW_smeas hprod_int
    ((integrable_const (1 : ℝ)).indicator hE)
  rw [hstep1, ← setIntegral_condExp hm_le hprod_int (hA_x_meas x)]
  have hae_x : ∀ᵐ ω ∂P.restrict (A_x x),
      P[fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * W ω |
        MeasurableSpace.comap fZX inferInstance] ω = (κ x).real {y} * W ω := by
    rw [ae_restrict_iff' (hA_x_meas₀ x)]
    filter_upwards [h_eq_cond, hcond_ind] with ω h1 h2 hωA
    have hXx : X ω = x := hωA.2
    simp only [Pi.mul_apply] at h1
    change P[(E.indicator (fun _ ↦ (1 : ℝ))) * W |
      MeasurableSpace.comap fZX inferInstance] ω = (κ x).real {y} * W ω
    rw [h1, h2, hXx]
  rw [setIntegral_congr_ae (hA_x_meas₀ x) ((ae_restrict_iff' (hA_x_meas₀ x)).1 hae_x),
    integral_const_mul]

/-- **Lemma 3 (`\label{lm:E[W|Y]}`, part 1, `\eqref{eq:lm_E[W|Yt]_1}`)**:
Under channel input-identifiability (`IsInputIdentifiableChannel κ`), for any causal feedback
process $(W, X^n, Y^n)$ achieving $I(W; Y^n) = n \cdot C(\kappa)$ with capacity-achieving input
distribution $\mu_X^*$ and output distribution $\mu_Y^* = \mu_X^*.\mathrm{bind}\,\kappa$,
$$\mathbb{E}[\mathbb{E}[W \mid Y^t]^2] = \sum_{y^{t-1}} \mathbb{P}(Y^{t-1} = y^{t-1})
\sum_{y_t} \mu_Y^*(y_t) \, \mathbb{E}[W \mid Y^{t-1} = y^{t-1}, Y_t = y_t]^2.$$ -/
theorem integral_condExp_sq_prefix_eq_sum_fiberMean
    {k l n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel (Fin k) (Fin l)} [IsMarkovKernel κ]
    {W : Ω → ℝ} (hW : MemLp W 2 P)
    {X : Fin n → Ω → Fin k} {Y : Fin n → Ω → Fin l}
    (hX_meas : ∀ t : Fin n, Measurable (X t)) (hY_meas : ∀ t : Fin n, Measurable (Y t))
    (hFB : IsFeedbackProcess P κ W X Y)
    (hId : IsInputIdentifiableChannel κ)
    (hmax : mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * channelCapacity κ)
    {μX_star : Measure (Fin k)}
    (hcap_star : IsCapacityAchieving κ μX_star) (t : Fin n) :
    ∫ ω, P[W | MeasurableSpace.comap
        (prefixTake (t.1 + 1) (Nat.succ_le_of_lt t.2) ∘ outputTuple Y) inferInstance] ω ^ 2 ∂P =
      ∑ y_prev : Fin t.1 → Fin l,
        P.real (outputPrefix Y t ⁻¹' {y_prev}) *
          ∑ y_t : Fin l, (μX_star.bind κ).real {y_t} *
            fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ Y t ⁻¹' {y_t}) ^ 2 := by
  have hnece := hFB.necessary_of_mutualInfoRV_eq_mul_channelCapacity_fintype hId hmax t
  obtain ⟨_, _, hX_law_all, hX_ind⟩ := hnece
  have hX_law : P.map (X t) = μX_star := hX_law_all μX_star hcap_star
  obtain ⟨_, _, _, hM_step⟩ := isFeedbackProcess_iff.1 hFB
  have hM_pre : IsChannelMarkovChain P κ (outputPrefix Y t) (X t) (Y t) :=
    (hM_step t).comp_left measurable_snd
  have hY_ind : Y t ⟂ᵢ[P] outputPrefix Y t :=
    hM_pre.indepFun_right_of_indepFun_left hX_ind
  have hY_law : P.map (Y t) = μX_star.bind κ := by
    rw [map_right_eq_bind_of_isChannelMarkovChain (measurable_outputPrefix hY_meas t)
      (hX_meas t) (hY_meas t) hM_pre, hX_law]
  let Z_le := prefixTake (t.1 + 1) (Nat.succ_le_of_lt t.2) ∘ outputTuple Y
  have hZ_le : Measurable Z_le :=
    (measurable_prefixTake (t.1 + 1) (Nat.succ_le_of_lt t.2)).comp
      (measurable_outputTuple hY_meas)
  rw [integral_condExp_sq_eq_sum_fiberMean hW hZ_le]
  let e := prefixSnocEquiv (Fin l) t.1
  rw [← Equiv.sum_comp e.symm.toEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y_prev _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y_t _ ↦ ?_
  have hfib_eq : Z_le ⁻¹' {e.symm (y_prev, y_t)} =
      outputPrefix Y t ⁻¹' {y_prev} ∩ Y t ⁻¹' {y_t} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
    rw [e.eq_symm_apply]
    change prefixSnocEquiv (Fin l) t.1
        (prefixTake (t.1 + 1) (Nat.succ_le_of_lt t.2) (outputTuple Y ω)) = (y_prev, y_t) ↔
      outputPrefix Y t ω = y_prev ∧ Y t ω = y_t
    rw [prefixSnocEquiv_prefixTake Y t.1 (Nat.succ_le_of_lt t.2) ω, Prod.mk.injEq]
  change P.real (Z_le ⁻¹' {e.symm (y_prev, y_t)}) *
      fiberMean P W (Z_le ⁻¹' {e.symm (y_prev, y_t)}) ^ 2 =
    P.real (outputPrefix Y t ⁻¹' {y_prev}) *
      ((μX_star.bind κ).real {y_t} *
        fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ Y t ⁻¹' {y_t}) ^ 2)
  rw [hfib_eq]
  have hprod_meas : P.real (outputPrefix Y t ⁻¹' {y_prev} ∩ Y t ⁻¹' {y_t}) =
      P.real (outputPrefix Y t ⁻¹' {y_prev}) * (μX_star.bind κ).real {y_t} := by
    have hind_sets := indepFun_iff_measure_inter_preimage_eq_mul.1 hY_ind
      {y_t} {y_prev} (MeasurableSet.singleton y_t) (MeasurableSet.singleton y_prev)
    rw [Set.inter_comm] at hind_sets
    have hY_yt : (P (Y t ⁻¹' {y_t})).toReal = ((μX_star.bind κ) {y_t}).toReal := by
      rw [← hY_law, Measure.map_apply (hY_meas t) (MeasurableSet.singleton y_t)]
    simp only [measureReal_def, hind_sets, ENNReal.toReal_mul]
    rw [mul_comm, hY_yt]
  rw [hprod_meas, mul_assoc]

/-- **Lemma 3 (`\label{lm:E[W|Y]}`, part 2, `\eqref{eq:lm_E[W|Yt]_2}`)**:
For any positive-probability history $y^{t-1}$ and output $y_t$ with $\mu_Y^*(y_t) > 0$,
$$\mathbb{E}[W \mid Y^{t-1} = y^{t-1}, Y_t = y_t] =
\sum_{x_t} \frac{\mu_X^*(x_t) \kappa(x_t)(y_t)}{\mu_Y^*(y_t)}
\mathbb{E}[W \mid Y^{t-1} = y^{t-1}, X_t = x_t].$$ -/
theorem fiberMean_prefix_and_output_eq_sum
    {k l n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel (Fin k) (Fin l)} [IsMarkovKernel κ]
    {W : Ω → ℝ} (hW_meas : Measurable W) (hW : Integrable W P)
    {X : Fin n → Ω → Fin k} {Y : Fin n → Ω → Fin l}
    (hX_meas : ∀ t : Fin n, Measurable (X t)) (hY_meas : ∀ t : Fin n, Measurable (Y t))
    (hFB : IsFeedbackProcess P κ W X Y)
    {μX_star : Measure (Fin k)}
    {t : Fin n} (hX_law : P.map (X t) = μX_star) (hX_ind : X t ⟂ᵢ[P] outputPrefix Y t)
    {y_prev : Fin t.1 → Fin l} (hy_prev : P (outputPrefix Y t ⁻¹' {y_prev}) ≠ 0)
    {y_t : Fin l} (hy_t : (μX_star.bind κ).real {y_t} ≠ 0) :
    fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ Y t ⁻¹' {y_t}) =
      ∑ x_t : Fin k,
        (μX_star.real {x_t} * (κ x_t).real {y_t} / (μX_star.bind κ).real {y_t}) *
          fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {x_t}) := by
  obtain ⟨_, _, _, hM_step⟩ := isFeedbackProcess_iff.1 hFB
  have hM_pre : IsChannelMarkovChain P κ (outputPrefix Y t) (X t) (Y t) :=
    (hM_step t).comp_left measurable_snd
  have hY_ind : Y t ⟂ᵢ[P] outputPrefix Y t :=
    hM_pre.indepFun_right_of_indepFun_left hX_ind
  have hY_law : P.map (Y t) = μX_star.bind κ := by
    rw [map_right_eq_bind_of_isChannelMarkovChain (measurable_outputPrefix hY_meas t)
      (hX_meas t) (hY_meas t) hM_pre, hX_law]
  have hy_prev_r : P.real (outputPrefix Y t ⁻¹' {y_prev}) ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hy_prev, measure_ne_top P _⟩
  have hAY : P.real (outputPrefix Y t ⁻¹' {y_prev} ∩ Y t ⁻¹' {y_t}) =
      P.real (outputPrefix Y t ⁻¹' {y_prev}) * (μX_star.bind κ).real {y_t} := by
    have hind_sets := indepFun_iff_measure_inter_preimage_eq_mul.1 hY_ind
      {y_t} {y_prev} (MeasurableSet.singleton y_t) (MeasurableSet.singleton y_prev)
    rw [Set.inter_comm] at hind_sets
    have hY_yt : (P (Y t ⁻¹' {y_t})).toReal = ((μX_star.bind κ) {y_t}).toReal := by
      rw [← hY_law, Measure.map_apply (hY_meas t) (MeasurableSet.singleton y_t)]
    simp only [measureReal_def, hind_sets, ENNReal.toReal_mul]
    rw [mul_comm, hY_yt]
  have hAX : ∀ x_t : Fin k, P.real (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {x_t}) =
      P.real (outputPrefix Y t ⁻¹' {y_prev}) * μX_star.real {x_t} := fun x_t ↦ by
    have hind_sets := indepFun_iff_measure_inter_preimage_eq_mul.1 hX_ind
      {x_t} {y_prev} (MeasurableSet.singleton x_t) (MeasurableSet.singleton y_prev)
    rw [Set.inter_comm] at hind_sets
    have hX_xt : (P (X t ⁻¹' {x_t})).toReal = (μX_star {x_t}).toReal := by
      rw [← hX_law, Measure.map_apply (hX_meas t) (MeasurableSet.singleton x_t)]
    simp only [measureReal_def, hind_sets, ENNReal.toReal_mul]
    rw [mul_comm, hX_xt]
  have hdisint := setIntegral_inter_preimage_eq_sum_of_isChannelMarkovChain
    hW_meas hW (measurable_outputPrefix hY_meas t) (hX_meas t) (hY_meas t) (hM_step t)
    (MeasurableSet.singleton y_prev) y_t
  simp only [fiberMean, hAY, mul_inv_rev]
  rw [hdisint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x_t _ ↦ ?_
  by_cases hx : P (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {x_t}) = 0
  · have hprod0 : P.real (outputPrefix Y t ⁻¹' {y_prev}) * μX_star.real {x_t} = 0 := by
      rw [← hAX x_t, measureReal_def, hx, ENNReal.toReal_zero]
    have hx0 : μX_star.real {x_t} = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left hy_prev_r
    simp [hx0, setIntegral_measure_zero W hx]
  · rw [← measureReal_mul_fiberMean W hx, hAX x_t]
    simp only [fiberMean]
    field_simp [hy_prev_r, hy_t]

end DiscreteConditioningLemmas

section QuadraticFormAndQuantileBridge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional posterior mean vector $\boldsymbol{b}_{y^{t-1}} \in \mathbb{R}^k$ defined in
`\eqref{eq:b_def}`:
$\boldsymbol{b}_{y^{t-1}}(i) = \mu_X^*(i) \, \mathbb{E}[W \mid Y^{t-1} = y^{t-1}, X_t = i]$. -/
noncomputable def condPosteriorMeanVec {k l n : ℕ} (P : Measure Ω) (W : Ω → ℝ)
    (Y : Fin n → Ω → Fin l) (X : Fin n → Ω → Fin k) (μX_star : Measure (Fin k))
    (t : Fin n) (y_prev : Fin t.1 → Fin l) (i : Fin k) : ℝ :=
  μX_star.real {i} * fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {i})

@[simp]
theorem condPosteriorMeanVec_apply {k l n : ℕ} (P : Measure Ω) (W : Ω → ℝ)
    (Y : Fin n → Ω → Fin l) (X : Fin n → Ω → Fin k) (μX_star : Measure (Fin k))
    (t : Fin n) (y_prev : Fin t.1 → Fin l) (i : Fin k) :
    condPosteriorMeanVec P W Y X μX_star t y_prev i =
      μX_star.real {i} * fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {i}) := by
  simp [condPosteriorMeanVec]

/-- **Lemma 4 (`\label{lm:E[W|Y]^2}`, `\eqref{eq:bKb_form}`)**:
For every positive-probability output history $y^{t-1}$,
$$\mathbb{E}[\mathbb{E}[W \mid Y^{t-1} = y^{t-1}, Y_t]^2] =
\boldsymbol{b}_{y^{t-1}}^\top \boldsymbol{K} \boldsymbol{b}_{y^{t-1}}.$$ -/
theorem condStepExpectedSq_eq_quadForm
    {k l n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel (Fin k) (Fin l)} [IsMarkovKernel κ]
    {W : Ω → ℝ} (hW_meas : Measurable W) (hW : Integrable W P)
    {X : Fin n → Ω → Fin k} {Y : Fin n → Ω → Fin l}
    (hX_meas : ∀ t : Fin n, Measurable (X t)) (hY_meas : ∀ t : Fin n, Measurable (Y t))
    (hFB : IsFeedbackProcess P κ W X Y)
    {μX_star : Measure (Fin k)}
    {t : Fin n} (hX_law : P.map (X t) = μX_star) (hX_ind : X t ⟂ᵢ[P] outputPrefix Y t)
    {y_prev : Fin t.1 → Fin l} (hy_prev : P (outputPrefix Y t ⁻¹' {y_prev}) ≠ 0) :
    (∑ y_t : Fin l, (μX_star.bind κ).real {y_t} *
        fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ Y t ⁻¹' {y_t}) ^ 2) =
      dotProduct (condPosteriorMeanVec P W Y X μX_star t y_prev)
        ((channelInfoMatrix κ μX_star).mulVec (condPosteriorMeanVec P W Y X μX_star t y_prev)) := by
  let b := condPosteriorMeanVec P W Y X μX_star t y_prev
  let μY_star := μX_star.bind κ
  let term : Fin l → Fin k → Fin k → ℝ := fun y_t i j ↦
    b i * (if μY_star.real {y_t} = 0 then 0
      else (κ i).real {y_t} * (κ j).real {y_t} / μY_star.real {y_t}) * b j
  have hterm : ∀ y_t : Fin l,
      μY_star.real {y_t} * fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ Y t ⁻¹' {y_t}) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, term y_t i j := by
    intro y_t
    by_cases hy : μY_star.real {y_t} = 0
    · simp [term, hy]
    · rw [fiberMean_prefix_and_output_eq_sum hW_meas hW hX_meas hY_meas
        hFB hX_law hX_ind hy_prev hy]
      have hlin : (∑ x_t : Fin k,
          (μX_star.real {x_t} * (κ x_t).real {y_t} / μY_star.real {y_t}) *
            fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {x_t})) =
          (μY_star.real {y_t})⁻¹ * ∑ i : Fin k, b i * (κ i).real {y_t} := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [b, condPosteriorMeanVec]
        ring
      rw [hlin, sq]
      calc
        μY_star.real {y_t} *
            (((μY_star.real {y_t})⁻¹ * ∑ i : Fin k, b i * (κ i).real {y_t}) *
              ((μY_star.real {y_t})⁻¹ * ∑ j : Fin k, b j * (κ j).real {y_t}))
            = (∑ i : Fin k, b i * (κ i).real {y_t}) *
                ((μY_star.real {y_t})⁻¹ * ∑ j : Fin k, b j * (κ j).real {y_t}) := by
              field_simp [hy]
        _ = ∑ i : Fin k, (b i * (κ i).real {y_t}) *
              ((μY_star.real {y_t})⁻¹ * ∑ j : Fin k, b j * (κ j).real {y_t}) := by
              rw [Finset.sum_mul]
        _ = ∑ i : Fin k, ∑ j : Fin k, term y_t i j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [term, hy, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
  calc
    (∑ y_t : Fin l, (μX_star.bind κ).real {y_t} *
        fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ Y t ⁻¹' {y_t}) ^ 2)
        = ∑ y_t : Fin l, ∑ i : Fin k, ∑ j : Fin k, term y_t i j := by
          refine Finset.sum_congr rfl fun y_t _ ↦ ?_
          rw [hterm y_t]
    _ = ∑ i : Fin k, ∑ y_t : Fin l, ∑ j : Fin k, term y_t i j :=
          Finset.sum_comm
    _ = ∑ i : Fin k, ∑ j : Fin k, ∑ y_t : Fin l, term y_t i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = dotProduct (condPosteriorMeanVec P W Y X μX_star t y_prev)
          ((channelInfoMatrix κ μX_star).mulVec
            (condPosteriorMeanVec P W Y X μX_star t y_prev)) := by
          simp only [dotProduct, Matrix.mulVec, channelInfoMatrix_apply, term, μY_star]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y_t _ ↦ ?_
          by_cases hy : (μX_star.bind κ).real {y_t} = 0 <;> simp [b, hy, mul_assoc]

/-- The $y^{t-1}$-dependent labeled partition $(\mathcal{S}_{y^{t-1}}(1), \ldots,
\mathcal{S}_{y^{t-1}}(k))$ of $[0, 1]$ induced by the step encoder $\phi_{t, y^{t-1}}$ and the
quantile function $Q_{W \mid y^{t-1}}$ (`\eqref{eq:Y-depend_phi}` / line 382):
$\mathcal{S}_{y^{t-1}}(i) = \{u \in [0, 1] : \phi_{t, y^{t-1}}(Q_{W \mid y^{t-1}}(u)) = i\}$. -/
noncomputable def inducedQuantilePartition {k l n : ℕ} (φ : EncoderSeq ℝ (Fin k) (Fin l) n)
    (t : Fin n) (ν : Measure ℝ) (y_prev : Fin t.1 → Fin l) (i : Fin k) : Set ℝ :=
  {u ∈ Set.Icc (0 : ℝ) 1 | stepEncoder φ t y_prev (ν.quantile u) = i}

@[simp]
theorem mem_inducedQuantilePartition_iff {k l n : ℕ} (φ : EncoderSeq ℝ (Fin k) (Fin l) n)
    (t : Fin n) (ν : Measure ℝ) (y_prev : Fin t.1 → Fin l) (i : Fin k) (u : ℝ) :
    u ∈ inducedQuantilePartition φ t ν y_prev i ↔
      u ∈ Set.Icc (0 : ℝ) 1 ∧ stepEncoder φ t y_prev (ν.quantile u) = i :=
  Iff.rfl

theorem isUnitIntervalPartition_inducedQuantilePartition {k l n : ℕ}
    {φ : EncoderSeq ℝ (Fin k) (Fin l) n} {t : Fin n} (hφ : Measurable (φ t))
    (ν : Measure ℝ) (y_prev : Fin t.1 → Fin l) :
    IsUnitIntervalPartition (inducedQuantilePartition φ t ν y_prev) := by
  rw [isUnitIntervalPartition_iff]
  have hcomp : Measurable (fun u ↦ stepEncoder φ t y_prev (ν.quantile u)) :=
    (measurable_stepEncoder hφ y_prev).comp (Measure.measurable_quantile ν)
  refine ⟨fun i ↦ measurableSet_Icc.inter (hcomp (MeasurableSet.singleton i)),
    fun _ _ hu ↦ hu.1,
    fun a b hab ↦ Set.disjoint_left.mpr fun u ha hb ↦ hab (ha.2.symm.trans hb.2), ?_⟩
  have hunion : (⋃ i : Fin k, inducedQuantilePartition φ t ν y_prev i) = Set.Icc (0 : ℝ) 1 := by
    ext u; simp [inducedQuantilePartition]
  simp [hunion]

/-- Measure-matching identity: when $X_t = \varphi_t(W, Y^{t-1})$ a.s. on $\{Y^{t-1} = y^{t-1}\}$,
$X_t \perp Y^{t-1}$ with $P_{X_t} = \mu_X^*$, and $\nu = P_{W \mid Y^{t-1} = y^{t-1}}$, each cell
$\mathcal{S}_{y^{t-1}}(i)$ has Lebesgue measure $\mu_X^*(i)$. -/
theorem volume_real_inducedQuantilePartition_eq
    {k l n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : Measurable W)
    {X : Fin n → Ω → Fin k} {t : Fin n} (hX : Measurable (X t))
    {Y : Fin n → Ω → Fin l} (hY_meas : ∀ s : Fin n, Measurable (Y s))
    {φ : EncoderSeq ℝ (Fin k) (Fin l) n} (hφ : Measurable (φ t))
    (hX_eq : ∀ᵐ ω ∂P, X t ω = φ t (W ω, outputPrefix Y t ω))
    {μX_star : Measure (Fin k)}
    (hX_law : P.map (X t) = μX_star) (hX_ind : X t ⟂ᵢ[P] outputPrefix Y t)
    {y_prev : Fin t.1 → Fin l} (hy_prev : P (outputPrefix Y t ⁻¹' {y_prev}) ≠ 0) (i : Fin k) :
    volume.real (inducedQuantilePartition φ t
        ((P[|outputPrefix Y t ⁻¹' {y_prev}]).map W) y_prev i) =
      μX_star.real {i} := by
  let A := outputPrefix Y t ⁻¹' {y_prev}
  let ν := (P[|A]).map W
  have hA_meas : MeasurableSet A :=
    measurable_outputPrefix hY_meas t (MeasurableSet.singleton y_prev)
  have hprob_cond : IsProbabilityMeasure (P[|A]) :=
    cond_isProbabilityMeasure hy_prev
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hcomp : Measurable (fun u ↦ stepEncoder φ t y_prev (ν.quantile u)) :=
    (measurable_stepEncoder hφ y_prev).comp (Measure.measurable_quantile ν)
  have hae_Ioo : inducedQuantilePartition φ t ν y_prev i =ᵐ[volume]
      {u ∈ Set.Ioo (0 : ℝ) 1 | stepEncoder φ t y_prev (ν.quantile u) = i} := by
    have h1 : inducedQuantilePartition φ t ν y_prev i =
        Set.Icc (0 : ℝ) 1 ∩ {u | stepEncoder φ t y_prev (ν.quantile u) = i} := rfl
    have h2 : {u ∈ Set.Ioo (0 : ℝ) 1 | stepEncoder φ t y_prev (ν.quantile u) = i} =
        Set.Ioo (0 : ℝ) 1 ∩ {u | stepEncoder φ t y_prev (ν.quantile u) = i} := rfl
    rw [h1, h2]
    exact Ioo_ae_eq_Icc.symm.inter (ae_eq_set.mpr ⟨by simp, by simp⟩)
  rw [measureReal_congr hae_Ioo, measureReal_def]
  have hset_inter : {u ∈ Set.Ioo (0 : ℝ) 1 | stepEncoder φ t y_prev (ν.quantile u) = i} =
      (fun u ↦ stepEncoder φ t y_prev (ν.quantile u)) ⁻¹' {i} ∩ Set.Ioo (0 : ℝ) 1 := by
    ext u; simp [and_comm]
  rw [hset_inter, ← Measure.restrict_apply (hcomp (MeasurableSet.singleton i)),
    ← Measure.map_apply hcomp (MeasurableSet.singleton i)]
  change ((Measure.map (stepEncoder φ t y_prev ∘ ν.quantile)
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) {i}).toReal = μX_star.real {i}
  rw [← Measure.map_map (measurable_stepEncoder hφ y_prev) (Measure.measurable_quantile ν),
    Measure.map_quantile_volume_Ioo ν,
    Measure.map_map (measurable_stepEncoder hφ y_prev) hW]
  have hae_A : ∀ᵐ ω ∂(P[|A]), stepEncoder φ t y_prev (W ω) = X t ω := by
    have hae_res : ∀ᵐ ω ∂P.restrict A, stepEncoder φ t y_prev (W ω) = X t ω := by
      rw [ae_restrict_iff' hA_meas]
      filter_upwards [hX_eq] with ω hω hωA
      have hy : outputPrefix Y t ω = y_prev := hωA
      simp [stepEncoder, hy, hω]
    exact Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) hae_res
  change ((Measure.map (fun ω ↦ stepEncoder φ t y_prev (W ω)) (P[|A])) {i}).toReal =
    μX_star.real {i}
  rw [Measure.map_congr hae_A,
    Measure.map_apply hX (MeasurableSet.singleton i),
    cond_apply hA_meas P (X t ⁻¹' {i})]
  have hind_sets := indepFun_iff_measure_inter_preimage_eq_mul.1 hX_ind
    {i} {y_prev} (MeasurableSet.singleton i) (MeasurableSet.singleton y_prev)
  rw [Set.inter_comm] at hind_sets
  change ((P (outputPrefix Y t ⁻¹' {y_prev}))⁻¹ *
      P (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {i})).toReal = μX_star.real {i}
  rw [hind_sets, mul_comm (P (X t ⁻¹' {i})),
    ENNReal.inv_mul_cancel_left hy_prev (measure_ne_top P _),
    ← Measure.map_apply hX (MeasurableSet.singleton i), hX_law, measureReal_def]

/-- **Quantile-integral representation of $\boldsymbol{b}_{y^{t-1}}$ (line 392)**:
$$\boldsymbol{b}_{y^{t-1}}(i) = \int_{\mathcal{S}_{y^{t-1}}(i)} Q_{W \mid y^{t-1}}(u) \, du.$$ -/
theorem condPosteriorMeanVec_eq_partitionIntegralVec
    {k l n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : Measurable W) (hW_int : Integrable W P)
    {X : Fin n → Ω → Fin k} {t : Fin n} (hX : Measurable (X t))
    {Y : Fin n → Ω → Fin l} (hY_meas : ∀ s : Fin n, Measurable (Y s))
    {φ : EncoderSeq ℝ (Fin k) (Fin l) n} (hφ : Measurable (φ t))
    (hX_eq : ∀ᵐ ω ∂P, X t ω = φ t (W ω, outputPrefix Y t ω))
    {μX_star : Measure (Fin k)}
    (hX_law : P.map (X t) = μX_star) (hX_ind : X t ⟂ᵢ[P] outputPrefix Y t)
    {y_prev : Fin t.1 → Fin l} (hy_prev : P (outputPrefix Y t ⁻¹' {y_prev}) ≠ 0) :
    condPosteriorMeanVec P W Y X μX_star t y_prev =
      partitionIntegralVec ((P[|outputPrefix Y t ⁻¹' {y_prev}]).map W)
        (inducedQuantilePartition φ t ((P[|outputPrefix Y t ⁻¹' {y_prev}]).map W) y_prev) := by
  ext i
  let A := outputPrefix Y t ⁻¹' {y_prev}
  let ν := (P[|A]).map W
  have hA_meas : MeasurableSet A :=
    measurable_outputPrefix hY_meas t (MeasurableSet.singleton y_prev)
  have hprob_cond : IsProbabilityMeasure (P[|A]) :=
    cond_isProbabilityMeasure hy_prev
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hae_Ioo : inducedQuantilePartition φ t ν y_prev i =ᵐ[volume]
      {u ∈ Set.Ioo (0 : ℝ) 1 | stepEncoder φ t y_prev (ν.quantile u) = i} := by
    have h1 : inducedQuantilePartition φ t ν y_prev i =
        Set.Icc (0 : ℝ) 1 ∩ {u | stepEncoder φ t y_prev (ν.quantile u) = i} := rfl
    have h2 : {u ∈ Set.Ioo (0 : ℝ) 1 | stepEncoder φ t y_prev (ν.quantile u) = i} =
        Set.Ioo (0 : ℝ) 1 ∩ {u | stepEncoder φ t y_prev (ν.quantile u) = i} := rfl
    rw [h1, h2]
    exact Ioo_ae_eq_Icc.symm.inter (ae_eq_set.mpr ⟨by simp, by simp⟩)
  let E_w : Set ℝ := stepEncoder φ t y_prev ⁻¹' {i}
  have hE_w : MeasurableSet E_w :=
    (measurable_stepEncoder hφ y_prev) (MeasurableSet.singleton i)
  have hW_int_cond : Integrable W (P[|A]) := by
    simp only [ProbabilityTheory.cond]
    exact hW_int.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hy_prev)
  have hν_int : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id hW.aemeasurable).2 hW_int_cond
  simp only [partitionIntegralVec_apply, condPosteriorMeanVec]
  rw [setIntegral_congr_set hae_Ioo]
  have hset_eq : {u ∈ Set.Ioo (0 : ℝ) 1 | stepEncoder φ t y_prev (ν.quantile u) = i} =
      ν.quantile ⁻¹' E_w ∩ Set.Ioo (0 : ℝ) 1 := by
    ext u; simp [E_w, and_comm]
  rw [hset_eq, ← Measure.restrict_restrict (Measure.measurable_quantile ν hE_w)]
  change μX_star.real {i} * fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {i}) =
    ∫ u in ν.quantile ⁻¹' E_w, id (ν.quantile u) ∂(volume.restrict (Set.Ioo (0 : ℝ) 1))
  rw [← setIntegral_map hE_w aestronglyMeasurable_id (Measure.measurable_quantile ν).aemeasurable,
    Measure.map_quantile_volume_Ioo ν,
    setIntegral_map hE_w aestronglyMeasurable_id hW.aemeasurable]
  have hae_set : (W ⁻¹' E_w : Set Ω) =ᵐ[P[|A]] X t ⁻¹' {i} := by
    have hnull_diff : ∀ S : Set Ω,
        (∀ ω ∈ A, X t ω = φ t (W ω, outputPrefix Y t ω) → ω ∉ S) → P[|A] S = 0 := by
      intro S hS
      rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply' hA_meas]
      have hsub : S ∩ A ⊆ {ω | ¬ X t ω = φ t (W ω, outputPrefix Y t ω)} :=
        fun ω ⟨hωS, hωA⟩ hωeq ↦ hS ω hωA hωeq hωS
      rw [measure_mono_null hsub (ae_iff.1 hX_eq), mul_zero]
    rw [ae_eq_set]
    refine ⟨hnull_diff _ fun ω hωA hωeq ⟨h1, h2⟩ ↦ ?_, hnull_diff _ fun ω hωA hωeq ⟨h1, h2⟩ ↦ ?_⟩
    · have hy : outputPrefix Y t ω = y_prev := hωA
      simp only [Set.mem_preimage, Set.mem_singleton_iff, E_w, stepEncoder] at h1 h2
      rw [hy] at hωeq
      exact h2 (hωeq.trans h1)
    · have hy : outputPrefix Y t ω = y_prev := hωA
      simp only [Set.mem_preimage, Set.mem_singleton_iff, E_w, stepEncoder] at h1 h2
      rw [hy] at hωeq
      exact h2 (hωeq.symm.trans h1)
  rw [setIntegral_congr_set hae_set]
  have hcond_restrict : (P[|A]).restrict (X t ⁻¹' {i}) =
      (P (outputPrefix Y t ⁻¹' {y_prev}))⁻¹ •
        P.restrict (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {i}) := by
    ext S hS
    simp only [ProbabilityTheory.cond, Measure.restrict_apply hS, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hS.inter (hX (MeasurableSet.singleton i)))]
    congr 2; ext ω; simp only [A, Set.mem_inter_iff]; tauto
  change μX_star.real {i} * fiberMean P W (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {i}) =
    ∫ x in X t ⁻¹' {i}, W x ∂(P[|A])
  rw [hcond_restrict, MeasureTheory.integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have hAX : P.real (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {i}) =
      P.real (outputPrefix Y t ⁻¹' {y_prev}) * μX_star.real {i} := by
    have hind_sets := indepFun_iff_measure_inter_preimage_eq_mul.1 hX_ind
      {i} {y_prev} (MeasurableSet.singleton i) (MeasurableSet.singleton y_prev)
    rw [Set.inter_comm] at hind_sets
    have hX_i : (P (X t ⁻¹' {i})).toReal = (μX_star {i}).toReal := by
      rw [← hX_law, Measure.map_apply hX (MeasurableSet.singleton i)]
    simp only [measureReal_def, hind_sets, ENNReal.toReal_mul]
    rw [mul_comm, hX_i]
  have hy_prev_r : P.real (outputPrefix Y t ⁻¹' {y_prev}) ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hy_prev, measure_ne_top P _⟩
  by_cases hAi : P (outputPrefix Y t ⁻¹' {y_prev} ∩ X t ⁻¹' {i}) = 0
  · have hprod0 : P.real (outputPrefix Y t ⁻¹' {y_prev}) * μX_star.real {i} = 0 := by
      rw [← hAX, measureReal_def, hAi, ENNReal.toReal_zero]
    have hxi0 : μX_star.real {i} = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left hy_prev_r
    simp [hxi0, setIntegral_measure_zero W hAi]
  · rw [← measureReal_mul_fiberMean W hAi, hAX]
    simp only [fiberMean, measureReal_def]
    rw [mul_assoc (P (outputPrefix Y t ⁻¹' {y_prev})).toReal]
    exact (inv_mul_cancel_left₀ hy_prev_r _).symm

end QuadraticFormAndQuantileBridge

end Papers.arxiv_2606_09698
