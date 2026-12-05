module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Batch-Level Gradient Alignment, RMSE, SNR, and Leave-One-Out Cross-Alignment (Appendix D.3)

Formalizes the batch-level gradient estimators and split-sample / leave-one-out evaluation metrics
from Appendix D.3 (`\label{appendix:gradient-alignment}`, lines 1753--1837) of Alvo, Russo, and
Kanoria (`arXiv:2605.14297v1`), including unbiasedness and $1/B$ variance scaling of batch
estimators, unbiasedness of split-sample `Signal` and `RMSE` (including equality with
$\mathrm{Tr}(\Sigma)$ via `TauCeti.covMatrix`), alignment and SNR definitions, unbiasedness of
leave-one-out `CrossAlign` under within-batch coupling, and the exact self-inclusion bias of the
naive iteration-level mean.

## Main declarations

- `Papers.«arxiv-2605.14297».batchEstimator`,
  `Papers.«arxiv-2605.14297».integral_batchEstimator`,
  `Papers.«arxiv-2605.14297».integral_norm_batchEstimator_sub_sq`: batch gradient estimator,
  unbiasedness, and exact variance scaling.
- `Papers.«arxiv-2605.14297».monteCarloSignalSq`,
  `Papers.«arxiv-2605.14297».monteCarloSignal`,
  `Papers.«arxiv-2605.14297».integral_inner_indep_eq_norm_sq`,
  `Papers.«arxiv-2605.14297».integral_monteCarloSignalSq_eq_norm_sq`: split-sample Signal metric.
- `Papers.«arxiv-2605.14297».monteCarloRMSESq`,
  `Papers.«arxiv-2605.14297».monteCarloRMSE`,
  `Papers.«arxiv-2605.14297».integral_half_norm_sub_sq_eq_trace_covMatrix`: split-sample RMSE
  and exact covariance trace identity $\mathbb{E}[\frac{1}{2}\|g - h\|^2] = \mathrm{Tr}(\Sigma)$.
- `Papers.«arxiv-2605.14297».cosineSimilarity`,
  `Papers.«arxiv-2605.14297».monteCarloAlign`,
  `Papers.«arxiv-2605.14297».monteCarloSNR`: directional alignment and signal-to-noise ratio.
- `Papers.«arxiv-2605.14297».fullMeanEstimator`,
  `Papers.«arxiv-2605.14297».looEstimator`,
  `Papers.«arxiv-2605.14297».monteCarloCrossAlign`,
  `Papers.«arxiv-2605.14297».integral_inner_looEstimator_eq`,
  `Papers.«arxiv-2605.14297».integral_inner_fullMean_self_eq_norm_sq_add_var_div`: leave-one-out
  unbiasedness vs. naive self-inclusion bias.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
Appendix D.3 (`\label{appendix:gradient-alignment}`, lines 1753--1837) and Section 4.2
(lines 543--545).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped Topology Papers.arxiv_2605_14297

section InnerHelpers

private lemma integrable_finset_sum_fun {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_two_finset_sum_fun {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_inner_of_memLp {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X Y : Ω → H}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P := by
  have hmul : Integrable (fun ω ↦ ‖X ω‖ * ‖Y ω‖) P :=
    (hX.norm.integrable_mul hY.norm).congr (Eventually.of_forall fun _ ↦ rfl)
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P :=
    hX.aestronglyMeasurable.inner hY.aestronglyMeasurable
  exact hmul.mono' hmeas (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (X ω) (Y ω))

private lemma integral_inner_indep {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {X Y : Ω → H}
    (hIndep : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂P = ⟪∫ ω, X ω ∂P, ∫ ω, Y ω ∂P⟫_ℝ := by
  let μX := P.map X
  let μY := P.map Y
  have hXaem : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hYaem : AEMeasurable Y P := hY.aestronglyMeasurable.aemeasurable
  have _ : IsProbabilityMeasure μX := (Measure.isProbabilityMeasure_map_iff hXaem).2 inferInstance
  have _ : IsProbabilityMeasure μY := (Measure.isProbabilityMeasure_map_iff hYaem).2 inferInstance
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = μX.prod μY :=
    (indepFun_iff_map_prod_eq_prod_map_map hXaem hYaem).1 hIndep
  have hintP : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P := integrable_inner_of_memLp hX hY
  have hintProd : Integrable (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) (μX.prod μY) := by
    rw [← hmap]
    exact (integrable_map_measure
      (continuous_inner (𝕜 := ℝ) (E := H)).aestronglyMeasurable
      (hXaem.prodMk hYaem)).2 hintP
  have hXint : Integrable (id : H → H) μX :=
    (integrable_map_measure aestronglyMeasurable_id hXaem).2 (hX.integrable one_le_two)
  have hYint : Integrable (id : H → H) μY :=
    (integrable_map_measure aestronglyMeasurable_id hYaem).2 (hY.integrable one_le_two)
  have hmx : ∫ x : H, x ∂μX = ∫ ω, X ω ∂P :=
    integral_map (f := id) hXaem aestronglyMeasurable_id
  have hmy : ∫ y : H, y ∂μY = ∫ ω, Y ω ∂P :=
    integral_map (f := id) hYaem aestronglyMeasurable_id
  calc
    ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂P
      = ∫ p : H × H, ⟪p.1, p.2⟫_ℝ ∂(P.map (fun ω ↦ (X ω, Y ω))) :=
        (integral_map (f := fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ)
          (hXaem.prodMk hYaem) continuous_inner.aestronglyMeasurable).symm
    _ = ∫ p : H × H, ⟪p.1, p.2⟫_ℝ ∂(μX.prod μY) := by rw [hmap]
    _ = ∫ x : H, (∫ y : H, ⟪x, y⟫_ℝ ∂μY) ∂μX := MeasureTheory.integral_prod _ hintProd
    _ = ∫ x : H, ⟪x, ∫ y : H, y ∂μY⟫_ℝ ∂μX := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simpa [innerSL_apply_apply] using (innerSL ℝ x).integral_comp_comm hYint
    _ = ∫ x : H, ⟪∫ y : H, y ∂μY, x⟫_ℝ ∂μX := by
        refine integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    _ = ⟪∫ y : H, y ∂μY, ∫ x : H, x ∂μX⟫_ℝ := by
        simpa [innerSL_apply_apply] using
          (innerSL ℝ (∫ y : H, y ∂μY)).integral_comp_comm hXint
    _ = ⟪∫ ω, X ω ∂P, ∫ ω, Y ω ∂P⟫_ℝ := by rw [real_inner_comm, hmx, hmy]

private lemma integral_inner_indep_sub_mean_eq_zero {Ω H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {X Y : Ω → H} (μ : H) (hIndep : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hEX : ∫ ω, X ω ∂P = μ) :
    ∫ ω, ⟪X ω - μ, Y ω - μ⟫_ℝ ∂P = 0 := by
  have hmX : Measurable (fun x : H ↦ x - μ) := measurable_id.sub measurable_const
  have hsubIndep : IndepFun (fun ω ↦ X ω - μ) (fun ω ↦ Y ω - μ) P :=
    hIndep.comp hmX hmX
  have hXsub : MemLp (fun ω ↦ X ω - μ) 2 P := hX.sub (memLp_const μ)
  have hYsub : MemLp (fun ω ↦ Y ω - μ) 2 P := hY.sub (memLp_const μ)
  rw [integral_inner_indep hsubIndep hXsub hYsub,
    integral_sub (hX.integrable one_le_two) (integrable_const μ),
    integral_const, probReal_univ, one_smul, hEX, sub_self, inner_zero_left]

end InnerHelpers

/-! ### 1. Batch-Level Gradient Estimators (Appendix D.3, lines 1753--1764) -/

section BatchEstimator

variable {Ω H : Type*}

/-- Batch-level gradient estimator $g = \frac{1}{B} \sum_{i=1}^B \hat{g}^{(i)}$ averaged over $B$
per-trajectory gradient estimates (`appendix:gradient-alignment`, lines 1755--1759). -/
def batchEstimator [NormedAddCommGroup H] [Module ℝ H] {B : ℕ}
    (g : Fin B → Ω → H) (ω : Ω) : H :=
  (B : ℝ)⁻¹ • ∑ i : Fin B, g i ω

lemma batchEstimator_def [NormedAddCommGroup H] [Module ℝ H] {B : ℕ}
    (g : Fin B → Ω → H) (ω : Ω) :
    batchEstimator g ω = (B : ℝ)⁻¹ • ∑ i : Fin B, g i ω := by rfl

@[simp] lemma batchEstimator_apply [NormedAddCommGroup H] [Module ℝ H] {B : ℕ}
    (g : Fin B → Ω → H) (ω : Ω) :
    batchEstimator g ω = (B : ℝ)⁻¹ • ∑ i : Fin B, g i ω := by rfl

lemma integrable_batchEstimator [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {B : ℕ} {g : Fin B → Ω → H}
    (hg : ∀ i, Integrable (g i) P) : Integrable (batchEstimator g) P :=
  (integrable_finset_sum_fun Finset.univ fun i _ ↦ hg i).smul (B : ℝ)⁻¹

lemma memLp_batchEstimator [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {B : ℕ} {g : Fin B → Ω → H}
    (hg : ∀ i, MemLp (g i) 2 P) : MemLp (batchEstimator g) 2 P :=
  (memLp_two_finset_sum_fun Finset.univ fun i _ ↦ hg i).const_smul (B : ℝ)⁻¹

/-- Unbiasedness of `batchEstimator`: if each per-trajectory estimator has mean $\mu$, then
$\mathbb{E}[g] = \mu$ (`appendix:gradient-alignment`). -/
theorem integral_batchEstimator [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {B : ℕ} [NeZero B]
    {g : Fin B → Ω → H} {μ : H} (hg : ∀ i, Integrable (g i) P)
    (hMean : ∀ i, ∫ ω, g i ω ∂P = μ) :
    ∫ ω, batchEstimator g ω ∂P = μ := by
  simp_rw [batchEstimator_apply]
  rw [integral_smul, integral_finset_sum_fun Finset.univ fun i _ ↦ hg i]
  simp_rw [hMean]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ B μ]
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne B)
  rw [smul_smul, inv_mul_cancel₀ hB, one_smul]

/-- Exact variance of a batch estimator over $B$ independent per-trajectory estimators with
common mean $\mu$: $\mathbb{E}[\|g - \mu\|^2] = \frac{1}{B^2}\sum_{i=1}^B
\mathbb{E}[\|\hat{g}^{(i)} - \mu\|^2]$. -/
theorem integral_norm_batchEstimator_sub_sq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {B : ℕ} [NeZero B]
    {g : Fin B → Ω → H} {μ : H} (hIndep : iIndepFun g P) (hg : ∀ i, MemLp (g i) 2 P)
    (hMean : ∀ i, ∫ ω, g i ω ∂P = μ) :
    ∫ ω, ‖batchEstimator g ω - μ‖ ^ 2 ∂P =
      (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∫ ω, ‖g i ω - μ‖ ^ 2 ∂P := by
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne B)
  let e : Fin B → Ω → H := fun i ω ↦ g i ω - μ
  have he_mem : ∀ i, MemLp (e i) 2 P := fun i ↦ (hg i).sub (memLp_const μ)
  have hsub_eq : ∀ ω, batchEstimator g ω - μ = (B : ℝ)⁻¹ • ∑ i : Fin B, e i ω := fun ω ↦ by
    have hsum : ∑ i : Fin B, e i ω = (∑ i : Fin B, g i ω) - (B : ℝ) • μ := by
      simp only [e]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ B μ]
    rw [batchEstimator_apply, hsum, smul_sub, smul_smul, inv_mul_cancel₀ hB, one_smul]
  have hint_sq : ∀ i j : Fin B, Integrable (fun ω ↦ ⟪e i ω, e j ω⟫_ℝ) P := fun i j ↦
    integrable_inner_of_memLp (he_mem i) (he_mem j)
  have hcross : ∀ i j : Fin B, i ≠ j → ∫ ω, ⟪e i ω, e j ω⟫_ℝ ∂P = 0 := fun i j hij ↦
    integral_inner_indep_sub_mean_eq_zero μ (hIndep.indepFun hij) (hg i) (hg j) (hMean i)
  have hexp : (fun ω ↦ ‖batchEstimator g ω - μ‖ ^ 2) =
      fun ω ↦ (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∑ j : Fin B, ⟪e i ω, e j ω⟫_ℝ := funext fun ω ↦ by
    rw [hsub_eq ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp_rw [inner_sum]
  rw [hexp, integral_const_mul, integral_finset_sum_fun Finset.univ fun i _ ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦ hint_sq i j]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum_fun Finset.univ fun j _ ↦ hint_sq i j,
    Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp_rw [e, real_inner_self_eq_norm_sq]

/-- Under common per-trajectory variance $\sigma^2$, the batch estimator achieves
$\mathbb{E}[\|g - \mu\|^2] = \sigma^2 / B$. -/
theorem integral_norm_batchEstimator_sub_sq_eq_div [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {B : ℕ} [NeZero B]
    {g : Fin B → Ω → H} {μ : H} {σSq : ℝ} (hIndep : iIndepFun g P) (hg : ∀ i, MemLp (g i) 2 P)
    (hMean : ∀ i, ∫ ω, g i ω ∂P = μ) (hVar : ∀ i, ∫ ω, ‖g i ω - μ‖ ^ 2 ∂P = σSq) :
    ∫ ω, ‖batchEstimator g ω - μ‖ ^ 2 ∂P = σSq / B := by
  rw [integral_norm_batchEstimator_sub_sq hIndep hg hMean]
  simp_rw [hVar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne B)
  field_simp [hB]

end BatchEstimator

/-! ### 2. Split-Sample Signal, RMSE, Alignment, and SNR (lines 1765--1812) -/

section SplitMetrics

variable {Ω H : Type*}

/-- Split-sample squared signal estimator $\hat{q}^{\mathrm{sig},2} =
\frac{1}{R}\sum_{r=1}^R \langle g^{(r)}, h^{(r)} \rangle$
(`appendix:gradient-alignment`, lines 1775--1778). -/
def monteCarloSignalSq [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    (g h : Fin R → H) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, ⟪g r, h r⟫_ℝ

lemma monteCarloSignalSq_def [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    (g h : Fin R → H) :
    monteCarloSignalSq g h = (R : ℝ)⁻¹ * ∑ r : Fin R, ⟪g r, h r⟫_ℝ := by rfl

/-- Split-sample signal estimator $\mathrm{Signal} = \sqrt{\hat{q}^{\mathrm{sig},2}}$. -/
def monteCarloSignal [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    (g h : Fin R → H) : ℝ :=
  Real.sqrt (monteCarloSignalSq g h)

lemma monteCarloSignal_def [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    (g h : Fin R → H) : monteCarloSignal g h = Real.sqrt (monteCarloSignalSq g h) := by rfl

/-- Split-sample squared RMSE estimator $\hat{q}^{\mathrm{rmse},2} =
\frac{1}{R}\sum_{r=1}^R \frac{1}{2}\|g^{(r)} - h^{(r)}\|^2$
(`appendix:gradient-alignment`, lines 1789--1792). -/
def monteCarloRMSESq [NormedAddCommGroup H] {R : ℕ} (g h : Fin R → H) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, (1 / 2 : ℝ) * ‖g r - h r‖ ^ 2

lemma monteCarloRMSESq_def [NormedAddCommGroup H] {R : ℕ} (g h : Fin R → H) :
    monteCarloRMSESq g h = (R : ℝ)⁻¹ * ∑ r : Fin R, (1 / 2 : ℝ) * ‖g r - h r‖ ^ 2 := by rfl

lemma monteCarloRMSESq_nonneg [NormedAddCommGroup H] {R : ℕ} (g h : Fin R → H) :
    0 ≤ monteCarloRMSESq g h :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg R))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))

/-- Split-sample RMSE estimator $\mathrm{RMSE} = \sqrt{\hat{q}^{\mathrm{rmse},2}}$. -/
def monteCarloRMSE [NormedAddCommGroup H] {R : ℕ} (g h : Fin R → H) : ℝ :=
  Real.sqrt (monteCarloRMSESq g h)

lemma monteCarloRMSE_def [NormedAddCommGroup H] {R : ℕ} (g h : Fin R → H) :
    monteCarloRMSE g h = Real.sqrt (monteCarloRMSESq g h) := by rfl

/-- Cosine similarity $\cos(u, v) = \frac{\langle u, v \rangle}{\|u\|\,\|v\|}$. -/
def cosineSimilarity [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) : ℝ :=
  ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)

lemma cosineSimilarity_def [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) :
    cosineSimilarity u v = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by rfl

lemma cosineSimilarity_abs_le_one [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) :
    |cosineSimilarity u v| ≤ 1 := by
  by_cases h0 : ‖u‖ * ‖v‖ = 0
  · simp [cosineSimilarity, h0]
  · rw [cosineSimilarity, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v)),
      div_le_one (lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Ne.symm h0))]
    exact abs_real_inner_le_norm u v

/-- Split-sample directional alignment $\mathrm{Align} =
\frac{1}{R}\sum_{r=1}^R \frac{\langle g^{(r)}, h^{(r)} \rangle}{\|g^{(r)}\|\,\|h^{(r)}\|}$
(`appendix:gradient-alignment`, lines 1799--1802). -/
def monteCarloAlign [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    (g h : Fin R → H) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, cosineSimilarity (g r) (h r)

lemma monteCarloAlign_def [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    (g h : Fin R → H) :
    monteCarloAlign g h = (R : ℝ)⁻¹ * ∑ r : Fin R, cosineSimilarity (g r) (h r) := by rfl

/-- Signal-to-noise ratio $\mathrm{SNR} = \mathrm{Signal} / \mathrm{RMSE}$
(`appendix:gradient-alignment`, lines 1806--1809). -/
def monteCarloSNR [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    (g h : Fin R → H) : ℝ :=
  monteCarloSignal g h / monteCarloRMSE g h

lemma monteCarloSNR_def [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    (g h : Fin R → H) : monteCarloSNR g h = monteCarloSignal g h / monteCarloRMSE g h := by rfl

/-- Equivalent formula $\mathrm{SNR} = \sqrt{\hat{q}^{\mathrm{sig},2} /
\hat{q}^{\mathrm{rmse},2}}$ when $0 \le \hat{q}^{\mathrm{sig},2}$. -/
lemma monteCarloSNR_eq_sqrt_div [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    {g h : Fin R → H} (hsig : 0 ≤ monteCarloSignalSq g h) :
    monteCarloSNR g h = Real.sqrt (monteCarloSignalSq g h / monteCarloRMSESq g h) := by
  rw [monteCarloSNR, monteCarloSignal, monteCarloRMSE, Real.sqrt_div hsig]

/-- Single-pair Signal unbiasedness (`appendix:gradient-alignment`, line 1773):
for independent square-integrable estimators $g, h$ with common mean $\mu$,
$\mathbb{E}[\langle g, h \rangle] = \|\mu\|^2$. -/
theorem integral_inner_indep_eq_norm_sq [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] {g h : Ω → H} {μ : H}
    (hIndep : IndepFun g h P) (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (hEg : ∫ ω, g ω ∂P = μ) (hEh : ∫ ω, h ω ∂P = μ) :
    ∫ ω, ⟪g ω, h ω⟫_ℝ ∂P = ‖μ‖ ^ 2 := by
  rw [integral_inner_indep hIndep hg hh, hEg, hEh, real_inner_self_eq_norm_sq]

/-- Split-sample Monte Carlo Signal unbiasedness:
$\mathbb{E}[\hat{q}^{\mathrm{sig},2}] = \|\mu\|^2$. -/
theorem integral_monteCarloSignalSq_eq_norm_sq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {R : ℕ} [NeZero R]
    {g h : Fin R → Ω → H} {μ : H}
    (hIndep : ∀ r, IndepFun (g r) (h r) P)
    (hg : ∀ r, MemLp (g r) 2 P) (hh : ∀ r, MemLp (h r) 2 P)
    (hEg : ∀ r, ∫ ω, g r ω ∂P = μ) (hEh : ∀ r, ∫ ω, h r ω ∂P = μ) :
    ∫ ω, monteCarloSignalSq (fun r ↦ g r ω) (fun r ↦ h r ω) ∂P = ‖μ‖ ^ 2 := by
  simp_rw [monteCarloSignalSq_def]
  have hint : ∀ r : Fin R, Integrable (fun ω ↦ ⟪g r ω, h r ω⟫_ℝ) P := fun r ↦
    integrable_inner_of_memLp (hg r) (hh r)
  rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun r _ ↦ hint r]
  simp_rw [fun r ↦ integral_inner_indep_eq_norm_sq (hIndep r) (hg r) (hh r) (hEg r) (hEh r),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne R)
  field_simp [hR]

/-- General split-sample RMSE variance identity: for independent square-integrable estimators
$g, h$ with common mean $\mu$, $\mathbb{E}[\frac{1}{2}\|g - h\|^2] =
\frac{1}{2}(\mathbb{E}[\|g - \mu\|^2] + \mathbb{E}[\|h - \mu\|^2])$. -/
theorem integral_half_norm_sub_sq_eq_avg_variance [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {g h : Ω → H} {μ : H}
    (hIndep : IndepFun g h P) (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (hEg : ∫ ω, g ω ∂P = μ) (_hEh : ∫ ω, h ω ∂P = μ) :
    ∫ ω, (1 / 2 : ℝ) * ‖g ω - h ω‖ ^ 2 ∂P =
      (1 / 2 : ℝ) * (∫ ω, ‖g ω - μ‖ ^ 2 ∂P + ∫ ω, ‖h ω - μ‖ ^ 2 ∂P) := by
  have hgs : MemLp (fun ω ↦ g ω - μ) 2 P := hg.sub (memLp_const μ)
  have hhs : MemLp (fun ω ↦ h ω - μ) 2 P := hh.sub (memLp_const μ)
  have hg2 : Integrable (fun ω ↦ ‖g ω - μ‖ ^ 2) P := hgs.integrable_norm_pow (by norm_num)
  have hh2 : Integrable (fun ω ↦ ‖h ω - μ‖ ^ 2) P := hhs.integrable_norm_pow (by norm_num)
  have hg2h2 : Integrable (fun ω ↦ ‖g ω - μ‖ ^ 2 + ‖h ω - μ‖ ^ 2) P := hg2.add hh2
  have hgh : Integrable (fun ω ↦ 2 * ⟪g ω - μ, h ω - μ⟫_ℝ) P :=
    (integrable_inner_of_memLp hgs hhs).const_mul 2
  have hid : ∀ ω, ‖g ω - h ω‖ ^ 2 =
      (‖g ω - μ‖ ^ 2 + ‖h ω - μ‖ ^ 2) - 2 * ⟪g ω - μ, h ω - μ⟫_ℝ := fun ω ↦ by
    have hs : g ω - h ω = (g ω - μ) - (h ω - μ) := by abel
    rw [hs, norm_sub_sq_real]
    ring
  rw [integral_const_mul, integral_congr_ae (Eventually.of_forall hid),
    integral_sub hg2h2 hgh, integral_add hg2 hh2, integral_const_mul,
    integral_inner_indep_sub_mean_eq_zero μ hIndep hg hh hEg, mul_zero, sub_zero]

/-- Single-pair RMSE variance unbiasedness (`appendix:gradient-alignment`, lines 1782--1786):
$\mathbb{E}[\frac{1}{2}\|g - h\|^2] = \mathbb{E}[\|g - \mu\|^2]$ whenever $g, h$ are independent
with equal mean $\mu$ and equal variance. -/
theorem integral_half_norm_sub_sq_eq_variance [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {g h : Ω → H} {μ : H}
    (hIndep : IndepFun g h P) (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (hEg : ∫ ω, g ω ∂P = μ) (hEh : ∫ ω, h ω ∂P = μ)
    (hVar : ∫ ω, ‖h ω - μ‖ ^ 2 ∂P = ∫ ω, ‖g ω - μ‖ ^ 2 ∂P) :
    ∫ ω, (1 / 2 : ℝ) * ‖g ω - h ω‖ ^ 2 ∂P = ∫ ω, ‖g ω - μ‖ ^ 2 ∂P := by
  rw [integral_half_norm_sub_sq_eq_avg_variance hIndep hg hh hEg hEh, hVar]
  ring

/-- Split-sample Monte Carlo RMSE unbiasedness:
$\mathbb{E}[\hat{q}^{\mathrm{rmse},2}] = \sigma^2$. -/
theorem integral_monteCarloRMSESq_eq_variance [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {R : ℕ} [NeZero R]
    {g h : Fin R → Ω → H} {μ : H} {σSq : ℝ}
    (hIndep : ∀ r, IndepFun (g r) (h r) P)
    (hg : ∀ r, MemLp (g r) 2 P) (hh : ∀ r, MemLp (h r) 2 P)
    (hEg : ∀ r, ∫ ω, g r ω ∂P = μ) (hEh : ∀ r, ∫ ω, h r ω ∂P = μ)
    (hVg : ∀ r, ∫ ω, ‖g r ω - μ‖ ^ 2 ∂P = σSq)
    (hVh : ∀ r, ∫ ω, ‖h r ω - μ‖ ^ 2 ∂P = σSq) :
    ∫ ω, monteCarloRMSESq (fun r ↦ g r ω) (fun r ↦ h r ω) ∂P = σSq := by
  simp_rw [monteCarloRMSESq_def]
  have hint : ∀ r : Fin R, Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖g r ω - h r ω‖ ^ 2) P := fun r ↦
    ((hg r).sub (hh r)).integrable_norm_pow (by norm_num) |>.const_mul (1 / 2)
  rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun r _ ↦ hint r]
  have hR : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne R)
  simp_rw [fun r ↦ integral_half_norm_sub_sq_eq_variance (hIndep r) (hg r) (hh r) (hEg r)
    (hEh r) ((hVh r).trans (hVg r).symm), hVg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hR]

/-- Pushforward $L^2$ identity on `EuclideanSpace ℝ (Fin d)` for `TauCeti.covMatrix`. -/
lemma memLp_id_map_of_memLp [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 P) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (P.map g) :=
  (memLp_map_measure_iff aestronglyMeasurable_id hg.aestronglyMeasurable.aemeasurable).2 hg

/-- Total variance equals the trace of the covariance matrix `TauCeti.covMatrix (P.map g)`:
$\mathbb{E}[\|g - \mathbb{E}[g]\|^2] = \mathrm{Tr}(\Sigma)$
(`appendix:gradient-alignment`, line 1785). -/
theorem integral_norm_sub_mean_sq_eq_trace_covMatrix [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {g : Ω → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 P) :
    ∫ ω, ‖g ω - ∫ ω', g ω' ∂P‖ ^ 2 ∂P = Matrix.trace (TauCeti.covMatrix (P.map g)) := by
  have hg_aem : AEMeasurable g P := hg.aestronglyMeasurable.aemeasurable
  have _ : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg_aem).2 inferInstance
  let μ := ∫ ω', g ω' ∂P
  have h1 : ∫ ω, ‖g ω - μ‖ ^ 2 ∂P = ∫ x, ‖x - μ‖ ^ 2 ∂(P.map g) := by
    refine (integral_map (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - μ‖ ^ 2) hg_aem ?_).symm
    exact (continuous_id.sub continuous_const).norm.pow 2 |>.aestronglyMeasurable
  have h2 : ∫ x : EuclideanSpace ℝ (Fin d), x ∂(P.map g) = μ :=
    integral_map (f := id) hg_aem aestronglyMeasurable_id
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (P.map g) (memLp_id_map_of_memLp hg) μ
  rw [h2, sub_self, norm_zero, sq, zero_mul, zero_add] at hcov
  exact h1.trans hcov

/-- Split-sample RMSE covariance trace identity (`appendix:gradient-alignment`, lines 1782--1786):
$\mathbb{E}[\frac{1}{2}\|g - h\|^2] = \mathrm{Tr}(\Sigma)$ when $g, h$ are independent with
common mean $\mu$ and equal total variance. -/
theorem integral_half_norm_sub_sq_eq_trace_covMatrix [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {g h : Ω → EuclideanSpace ℝ (Fin d)}
    {μ : EuclideanSpace ℝ (Fin d)} (hIndep : IndepFun g h P)
    (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (hEg : ∫ ω, g ω ∂P = μ) (hEh : ∫ ω, h ω ∂P = μ)
    (hVar : ∫ ω, ‖h ω - μ‖ ^ 2 ∂P = ∫ ω, ‖g ω - μ‖ ^ 2 ∂P) :
    ∫ ω, (1 / 2 : ℝ) * ‖g ω - h ω‖ ^ 2 ∂P =
      Matrix.trace (TauCeti.covMatrix (P.map g)) := by
  rw [integral_half_norm_sub_sq_eq_variance hIndep hg hh hEg hEh hVar, ← hEg]
  exact integral_norm_sub_mean_sq_eq_trace_covMatrix hg

/-- Total variance as the sum of coordinate variances:
$\mathrm{Tr}(\Sigma) = \sum_{i=1}^d \mathrm{Var}(g_i)$. -/
theorem trace_covMatrix_eq_sum_coord_variance [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 P) :
    Matrix.trace (TauCeti.covMatrix (P.map g)) = ∑ i : Fin d, Var[fun ω ↦ g ω i; P] := by
  have hg_aem : AEMeasurable g P := hg.aestronglyMeasurable.aemeasurable
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, TauCeti.covMatrix_apply]
  have hc : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) (P.map g) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).aestronglyMeasurable
  rw [covariance_map_fun hc hc hg_aem]
  have hie : AEMeasurable (fun ω ↦ g ω i) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp_aemeasurable hg_aem
  exact covariance_self hie

end SplitMetrics

/-! ### 3. Leave-One-Out Cross-Alignment & Self-Inclusion Bias (lines 1813--1837) -/

section LeaveOneOut

variable {Ω H : Type*}

/-- Iteration-level mean gradient $G = \frac{1}{M} \sum_{i=1}^M g^{(i)}$
(`appendix:gradient-alignment`, lines 1819--1822). -/
def fullMeanEstimator [NormedAddCommGroup H] [Module ℝ H] {M : ℕ} (g : Fin M → H) : H :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, g i

lemma fullMeanEstimator_def [NormedAddCommGroup H] [Module ℝ H] {M : ℕ} (g : Fin M → H) :
    fullMeanEstimator g = (M : ℝ)⁻¹ • ∑ i : Fin M, g i := by rfl

/-- Leave-one-out estimator $G_{-j} = \frac{1}{M - 1} \sum_{i \neq j} g^{(i)}$
(`appendix:gradient-alignment`, lines 1823--1827). -/
def looEstimator [NormedAddCommGroup H] [Module ℝ H] {M : ℕ} (g : Fin M → H) (j : Fin M) : H :=
  ((M : ℝ) - 1)⁻¹ • ∑ i ∈ Finset.univ.erase j, g i

lemma looEstimator_def [NormedAddCommGroup H] [Module ℝ H] {M : ℕ} (g : Fin M → H) (j : Fin M) :
    looEstimator g j = ((M : ℝ) - 1)⁻¹ • ∑ i ∈ Finset.univ.erase j, g i := by rfl

/-- Leave-one-out Cross-Alignment metric $\mathrm{CrossAlign}(h) =
\frac{1}{R} \sum_{r=1}^R \frac{\langle G_{-j^{(r)}}, h^{(j^{(r)})} \rangle}
{\|G_{-j^{(r)}}\|\,\|h^{(j^{(r)})}\|}$ (`appendix:gradient-alignment`, lines 1830--1834). -/
def monteCarloCrossAlign [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R M : ℕ}
    (g h : Fin R → Fin M → H) (j : Fin R → Fin M) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, cosineSimilarity (looEstimator (g r) (j r)) (h r (j r))

lemma monteCarloCrossAlign_def [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R M : ℕ}
    (g h : Fin R → Fin M → H) (j : Fin R → Fin M) :
    monteCarloCrossAlign g h j =
      (R : ℝ)⁻¹ * ∑ r : Fin R, cosineSimilarity (looEstimator (g r) (j r)) (h r (j r)) := by rfl

lemma integrable_looEstimator [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {M : ℕ} {g : Fin M → Ω → H} (j : Fin M)
    (hg : ∀ i, Integrable (g i) P) :
    Integrable (fun ω ↦ looEstimator (fun i ↦ g i ω) j) P :=
  (integrable_finset_sum_fun (Finset.univ.erase j) fun i _ ↦ hg i).smul ((M : ℝ) - 1)⁻¹

lemma memLp_looEstimator [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {M : ℕ} {g : Fin M → Ω → H} (j : Fin M)
    (hg : ∀ i, MemLp (g i) 2 P) :
    MemLp (fun ω ↦ looEstimator (fun i ↦ g i ω) j) 2 P :=
  (memLp_two_finset_sum_fun (Finset.univ.erase j) fun i _ ↦ hg i).const_smul ((M : ℝ) - 1)⁻¹

/-- Unbiasedness of the leave-one-out estimator $G_{-j}$ for $M \ge 2$. -/
theorem integral_looEstimator [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {M : ℕ} (hM : 2 ≤ M) {g : Fin M → Ω → H}
    (j : Fin M) {μ : H} (hg : ∀ i, Integrable (g i) P) (hMean : ∀ i, ∫ ω, g i ω ∂P = μ) :
    ∫ ω, looEstimator (fun i ↦ g i ω) j ∂P = μ := by
  simp_rw [looEstimator_def]
  rw [integral_smul, integral_finset_sum_fun (Finset.univ.erase j) fun i _ ↦ hg i]
  simp_rw [hMean]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ (M - 1) μ, Nat.cast_sub (by omega : 1 ≤ M),
    Nat.cast_one]
  have hm1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.2 hM
    linarith
  rw [smul_smul, inv_mul_cancel₀ hm1, one_smul]

/-- Independence between $G_{-j}$ and $h^{(j)}$ even when $g^{(j)}$ and $h^{(j)}$ share the same
batch trajectories ($i$-indexed pairs $(g^{(i)}, h^{(i)})$ independent across $i$). -/
theorem indepFun_looEstimator [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {M : ℕ} {g h : Fin M → Ω → H} (j : Fin M)
    (hIndep : iIndepFun (fun i ω ↦ (g i ω, h i ω)) P)
    (hg_m : ∀ i, Measurable (g i)) (hh_m : ∀ i, Measurable (h i)) :
    IndepFun (fun ω ↦ looEstimator (fun i ↦ g i ω) j) (h j) P := by
  let S : Finset (Fin M) := Finset.univ.erase j
  let T : Finset (Fin M) := {j}
  have hST : Disjoint S T := Finset.disjoint_singleton_right.2 (Finset.notMem_erase j Finset.univ)
  have hfin := iIndepFun.indepFun_finset S T hST hIndep fun i ↦ (hg_m i).prodMk (hh_m i)
  let φS : (S → H × H) → H := fun f ↦ ((M : ℝ) - 1)⁻¹ • ∑ i : S, (f i).1
  let φT : (T → H × H) → H := fun f ↦ (f ⟨j, Finset.mem_singleton_self j⟩).2
  have hφS_m : Measurable φS :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_fst.comp (measurable_pi_apply i)).const_smul ((M : ℝ) - 1)⁻¹
  have hφT_m : Measurable φT := measurable_snd.comp
    (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : T))
  have hcomp := hfin.comp hφS_m hφT_m
  have heqS : (φS ∘ fun ω (i : S) ↦ (g i ω, h i ω)) =
      fun ω ↦ looEstimator (fun i ↦ g i ω) j := by
    ext1 ω
    simp only [comp_apply, φS, looEstimator_def]
    congr 1
    exact (Finset.sum_subtype S (fun _ ↦ by rfl) (fun i ↦ g i ω)).symm
  have heqT : (φT ∘ fun ω (i : T) ↦ (g i ω, h i ω)) = h j := by
    ext1 ω; rfl
  rwa [heqS, heqT] at hcomp

/-- Unbiased inner product under leave-one-out decoupling: for $M \ge 2$ and independent
within-batch pairs $(g^{(i)}, h^{(i)})$,
$\mathbb{E}[\langle G_{-j}, h^{(j)} \rangle] = \langle \mu_g, \mu_h \rangle$. -/
theorem integral_inner_looEstimator_eq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {M : ℕ} (hM : 2 ≤ M)
    {g h : Fin M → Ω → H} (j : Fin M) {μg μh : H}
    (hIndep : iIndepFun (fun i ω ↦ (g i ω, h i ω)) P)
    (hg_m : ∀ i, Measurable (g i)) (hh_m : ∀ i, Measurable (h i))
    (hg : ∀ i, MemLp (g i) 2 P) (hh : ∀ i, MemLp (h i) 2 P)
    (hEg : ∀ i, ∫ ω, g i ω ∂P = μg) (hEh : ∫ ω, h j ω ∂P = μh) :
    ∫ ω, ⟪looEstimator (fun i ↦ g i ω) j, h j ω⟫_ℝ ∂P = ⟪μg, μh⟫_ℝ := by
  rw [integral_inner_indep (indepFun_looEstimator j hIndep hg_m hh_m)
    (memLp_looEstimator j hg) (hh j),
    integral_looEstimator hM j (fun i ↦ (hg i).integrable one_le_two) hEg, hEh]

/-- Leave-one-out inner product unbiasedness for common mean $\mu$ and uniform index average. -/
theorem integral_avg_inner_looEstimator_eq_norm_sq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {M : ℕ} (hM : 2 ≤ M)
    {g h : Fin M → Ω → H} {μ : H}
    (hIndep : iIndepFun (fun i ω ↦ (g i ω, h i ω)) P)
    (hg_m : ∀ i, Measurable (g i)) (hh_m : ∀ i, Measurable (h i))
    (hg : ∀ i, MemLp (g i) 2 P) (hh : ∀ i, MemLp (h i) 2 P)
    (hEg : ∀ i, ∫ ω, g i ω ∂P = μ) (hEh : ∀ i, ∫ ω, h i ω ∂P = μ) :
    ∫ ω, (M : ℝ)⁻¹ * ∑ j : Fin M, ⟪looEstimator (fun i ↦ g i ω) j, h j ω⟫_ℝ ∂P = ‖μ‖ ^ 2 := by
  have hint : ∀ j : Fin M, Integrable (fun ω ↦ ⟪looEstimator (fun i ↦ g i ω) j, h j ω⟫_ℝ) P :=
    fun j ↦ integrable_inner_of_memLp (memLp_looEstimator j hg) (hh j)
  rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun j _ ↦ hint j]
  simp_rw [fun j ↦ integral_inner_looEstimator_eq hM j hIndep hg_m hh_m hg hh hEg (hEh j),
    real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.2 hM
    linarith
  field_simp [hM0]

/-- Exact self-inclusion bias of the naive full iteration mean $G$ when paired with a member batch
$g^{(j)}$ (`appendix:gradient-alignment`, line 1823):
$\mathbb{E}[\langle G, g^{(j)} \rangle] =
\|\mu\|^2 + \frac{1}{M}\mathbb{E}[\|g^{(j)} - \mu\|^2]$. -/
theorem integral_inner_fullMean_self_eq_norm_sq_add_var_div [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {M : ℕ} [NeZero M]
    {g : Fin M → Ω → H} (j : Fin M) {μ : H}
    (hIndep : iIndepFun g P) (hg : ∀ i, MemLp (g i) 2 P)
    (hMean : ∀ i, ∫ ω, g i ω ∂P = μ) :
    ∫ ω, ⟪fullMeanEstimator (fun i ↦ g i ω), g j ω⟫_ℝ ∂P =
      ‖μ‖ ^ 2 + (M : ℝ)⁻¹ * ∫ ω, ‖g j ω - μ‖ ^ 2 ∂P := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hint : ∀ i : Fin M, Integrable (fun ω ↦ ⟪g i ω, g j ω⟫_ℝ) P := fun i ↦
    integrable_inner_of_memLp (hg i) (hg j)
  have hexp : (fun ω ↦ ⟪fullMeanEstimator (fun i ↦ g i ω), g j ω⟫_ℝ) =
      fun ω ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪g i ω, g j ω⟫_ℝ := funext fun ω ↦ by
    simp [fullMeanEstimator_def, inner_smul_left, sum_inner]
  have hdiag : ∫ ω, ⟪g j ω, g j ω⟫_ℝ ∂P = ‖μ‖ ^ 2 + ∫ ω, ‖g j ω - μ‖ ^ 2 ∂P := by
    have hgj_sq : ∀ ω, ‖g j ω - μ‖ ^ 2 = (‖g j ω‖ ^ 2 - 2 * ⟪g j ω, μ⟫_ℝ) + ‖μ‖ ^ 2 :=
      fun ω ↦ norm_sub_sq_real (g j ω) μ
    have hg_sq : Integrable (fun ω ↦ ‖g j ω‖ ^ 2) P :=
      (hg j).integrable_norm_pow (by norm_num)
    have hg_mu : Integrable (fun ω ↦ 2 * ⟪g j ω, μ⟫_ℝ) P :=
      (integrable_inner_of_memLp (hg j) (memLp_const μ)).const_mul 2
    have hg_sub_mu : Integrable (fun ω ↦ ‖g j ω‖ ^ 2 - 2 * ⟪g j ω, μ⟫_ℝ) P := hg_sq.sub hg_mu
    have hE_mu : ∫ ω, ⟪g j ω, μ⟫_ℝ ∂P = ‖μ‖ ^ 2 := by
      have hconst : ∫ ω, ⟪g j ω, μ⟫_ℝ ∂P = ⟪∫ ω, g j ω ∂P, μ⟫_ℝ := by
        simpa [real_inner_comm, innerSL_apply_apply] using
          (innerSL ℝ μ).integral_comp_comm ((hg j).integrable one_le_two)
      rw [hconst, hMean j, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae (Eventually.of_forall hgj_sq),
      integral_add hg_sub_mu (integrable_const _),
      integral_sub hg_sq hg_mu, integral_const_mul, hE_mu, integral_const, probReal_univ, one_smul]
    simp_rw [real_inner_self_eq_norm_sq]
    ring
  rw [hexp, integral_const_mul, integral_finset_sum_fun Finset.univ fun i _ ↦ hint i]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ∫ ω, ⟪g i ω, g j ω⟫_ℝ ∂P) (Finset.mem_univ j)]
  have hoff : ∑ i ∈ Finset.univ.erase j, ∫ ω, ⟪g i ω, g j ω⟫_ℝ ∂P =
      ((M : ℝ) - 1) * ‖μ‖ ^ 2 := by
    have hterm : ∀ i ∈ Finset.univ.erase j, ∫ ω, ⟪g i ω, g j ω⟫_ℝ ∂P = ‖μ‖ ^ 2 := fun i hi ↦
      integral_inner_indep_eq_norm_sq (hIndep.indepFun (Finset.ne_of_mem_erase hi)) (hg i) (hg j)
        (hMean i) (hMean j)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne M)), Nat.cast_one]
  rw [hdiag, hoff]
  field_simp [hM0]
  ring

end LeaveOneOut

end Papers.arxiv_2605_14297
