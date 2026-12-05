module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishikesh Dutta, Roberto Minerva, Reza
   Farahbakhsh, Noel Crespi, "Information Density as a Quantitative Measure for AI-enabled
   Virtual Sensing: Feasibility and Limits", arXiv:2605.08180 (v1),
   https://arxiv.org/abs/2605.08180, DOI: https://doi.org/10.1109/TSUSC.2026.3688833. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import Papers.arxiv_2605_08180.EigenSpacePhase
public import Papers.arxiv_2605_08180.MutualInfoDensity
public import Papers.arxiv_2605_08180.ProblemFormulation

/-!
# AI-Enabled Virtual Sensing Architectures, Optimization, and Limits (`arXiv:2605.08180v1`, §§5–6)

Formalization of the operational guarantees, deep-learning virtual sensing architectures, batch
Mean Squared Error training objective, Adam optimization updates, regression evaluation metrics,
and information-theoretic predictability limits from Sections 5 and 6 of Dutta, Minerva,
Farahbakhsh, and Crespi, *Information Density as a Quantitative Measure for AI-enabled Virtual
Sensing: Feasibility and Limits* (`arXiv:2605.08180v1`):

- **ReLU multilayer perceptron virtual sensing architectures**: `reluMLPSpec`, `imvsWidths`,
  `imvsMLPSpec` (7-hidden-layer Intra-modality Virtual Sensing MLP
  $|\mathcal{S}_{\mathrm{opt}}| \times 32 \times 64 \times 128 \times 256 \times 512 \times 256
  \times 64 \times (|\tilde{\mathcal{S}}| - |\mathcal{S}_{\mathrm{opt}}|)$), `cmiWidths`,
  `cmiMLPSpec` (8-hidden-layer Cross-modality Inference MLP $|\mathcal{M}_{\mathrm{poll}}| \times
  20 \times 50 \times 100 \times 300 \times 300 \times 100 \times 50 \times 20 \times 1$), and
  `virtualSensingPredict`.
- **Batch MSE loss and Adam training rollout**: `batchSSE`, `batchMSE`, `mlpChannelSSE`,
  `mlpTotalSSE`, `paperAdamParams` ($\alpha = 0.001$, $\beta_1 = 0.9$, $\beta_2 = 0.999$,
  $\epsilon = 10^{-8}$), `adamTrainRollout`, and exact step-by-step moment and parameter update
  identities.
- **Virtual sensing evaluation metrics**: `sensorMAE`, `sensorNMAE`, `sensorR2`,
  `meanNetworkNMAE`, the quadratic Cauchy–Schwarz bound `sensorMAE_sq_le_batchMSE` linking MSE
  training loss to MAE/NMAE evaluation error, and `sensorR2_eq_one_sub_batchMSE_div_tss`.
- **Operational guarantees and fundamental limits**:
  - `imvs_dominant_variance_capture` and `imvs_rankOneProj_error_eq_two_mul_one_sub_sq`:
    dominant-eigenvector alignment bounds the captured variance $v^T C v \ge \lambda_0 \tau^2$
    and rank-one projector Frobenius error $\|u u^T - v v^T\|_F^2 = 2(1 - \tau^2)$ in ImVS.
  - `cmi_data_processing_bound`, `cmi_fano_error_lower_bound`, and `cmi_zero_mi_error_pos`:
    Data Processing and Fano's inequality prove that mutual information $I_P(U; V)$ upper-bounds
    model-agnostic predictability for *any* measurable estimator $\hat{g}$, forcing strictly
    positive error whenever $I_P(U; V) = 0$ and $H_P(U) > \log 2$.
- **End-to-end virtual sensing and unified pipeline witnesses**:
  `exists_end_to_end_virtual_sensing_witness` and
  `exists_unified_virtual_sensing_pipeline_witness`.

## Main declarations

- `Papers.arxiv_2605_08180.reluMLPSpec`
- `Papers.arxiv_2605_08180.imvsMLPSpec`
- `Papers.arxiv_2605_08180.cmiMLPSpec`
- `Papers.arxiv_2605_08180.batchSSE`
- `Papers.arxiv_2605_08180.batchMSE`
- `Papers.arxiv_2605_08180.paperAdamParams`
- `Papers.arxiv_2605_08180.adamTrainRollout`
- `Papers.arxiv_2605_08180.sensorMAE`
- `Papers.arxiv_2605_08180.sensorNMAE`
- `Papers.arxiv_2605_08180.sensorR2`
- `Papers.arxiv_2605_08180.sensorMAE_sq_le_batchMSE`
- `Papers.arxiv_2605_08180.imvs_dominant_variance_capture`
- `Papers.arxiv_2605_08180.cmi_data_processing_bound`
- `Papers.arxiv_2605_08180.cmi_fano_error_lower_bound`
- `Papers.arxiv_2605_08180.exists_end_to_end_virtual_sensing_witness`
- `Papers.arxiv_2605_08180.exists_unified_virtual_sensing_pipeline_witness`

## Source correspondence

Source file: `main_final_submission.tex` (`arXiv:2605.08180v1`):

- Section 5 (, lines 931–962): `imvs_dominant_variance_capture`,
  `imvs_rankOneProj_error_eq_two_mul_one_sub_sq`, `cmi_data_processing_bound`,
  `cmi_sensorMutualInfo_comp_le`, `cmi_fano_error_lower_bound`,
  `cmi_fano_div_log_card_sub_one_le_error`, `cmi_zero_mi_error_pos`.
- Table II (, lines 966–980): `reluMLPSpec`, `paperAdamParams`.
- Section 6.2 (, lines 1175–1257), Tables III–IV
  ( lines 1007–1062,
  lines 1104–1160), Figures 2–4 & 6–7: `imvsWidths`, `imvsMLPSpec`, `sensorMAE`, `sensorNMAE`,
  `sensorR2`,
  `meanNetworkNMAE`, `sensorMAE_sq_le_batchMSE`, `sensorNMAE_sq_le_batchMSE_div`,
  `sensorR2_eq_one_sub_batchMSE_div_tss`.
- Equation (21) (, lines 1213–1217): `batchSSE`, `batchMSE`, `mlpChannelSSE`,
  `mlpTotalSSE`.
- Equation (22) (, lines 1221–1229): `adamTrainRollout`,
  `adamTrainRollout_succ_firstMoment`, `adamTrainRollout_succ_secondMoment`,
  `adamTrainRollout_succ_params`, `adamTrainRollout_secondMomentHat_nonneg`,
  `adamTrainRollout_denom_pos`.
- Section 6.3 (lines 1346–1361), Table V (, lines 1260–1276), Figures 5 & 8: `cmiWidths`,
  `cmiMLPSpec` (and
  `EigenSpacePhase.lean` for Equation (23) , line 1351).
- Section 6.4 & Table VI (, lines 1281–1342):
  `exists_end_to_end_virtual_sensing_witness`, `exists_unified_virtual_sensing_pipeline_witness`.

## Formalization notes

- Equation (23) (, line 1351) in Section 6.3 omits the absolute value on
  $\cos(\omega_{m,n})$; see `EigenSpacePhase.errata_eq23_cos_angle_neg_of_anti_aligned` and
  `projectiveCosSim`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory PaperLib

namespace Papers.arxiv_2605_08180

/-! ### ReLU Multilayer Perceptron Virtual Sensing Architectures -/

section VirtualSensingArchitectures

/-- Feed-forward multilayer perceptron specification of depth `L` (`L - 1` hidden layers) over `ℝ`
with hidden activation `Real.relu` at every hidden layer and affine output layer. -/
def reluMLPSpec {L : ℕ} (widths : Fin (L + 1) → ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ L where
  width := widths
  activation := fun _ ↦ Real.relu

/-- Definitional unfolding of `reluMLPSpec`. -/
theorem reluMLPSpec_def {L : ℕ} (widths : Fin (L + 1) → ℕ) :
    reluMLPSpec widths = { width := widths, activation := fun _ ↦ Real.relu } :=
  rfl

/-- Layer widths of `reluMLPSpec`. -/
@[simp, grind =]
theorem reluMLPSpec_width {L : ℕ} (widths : Fin (L + 1) → ℕ) (i : Fin (L + 1)) :
    (reluMLPSpec widths).width i = widths i :=
  rfl

/-- Every hidden layer of `reluMLPSpec` uses `Real.relu`. -/
@[simp, grind =]
theorem reluMLPSpec_activation {L : ℕ} (widths : Fin (L + 1) → ℕ) (j : Fin (L - 1)) :
    (reluMLPSpec widths).activation j = Real.relu :=
  rfl

/-- Every layer strictly below the output layer in `reluMLPSpec` applies `Real.relu`. -/
theorem reluMLPSpec_layerActivation_of_lt {L : ℕ} (widths : Fin (L + 1) → ℕ)
    (i : Fin L) (hi : i.val + 1 < L) :
    (reluMLPSpec widths).layerActivation i = Real.relu :=
  (reluMLPSpec widths).layerActivation_of_lt i hi

/-- In depth `L + 1` (`L` hidden layers), the output layer of `reluMLPSpec` is affine (identity
activation). -/
theorem reluMLPSpec_layerActivation_last {L : ℕ} (widths : Fin (L + 1 + 1) → ℕ) :
    (reluMLPSpec widths).layerActivation (Fin.last L) = id :=
  (reluMLPSpec widths).layerActivation_last

/-- Layer width schedule $|\mathcal{S}_{\mathrm{opt}}| \times 32 \times 64 \times 128 \times 256
\times 512 \times 256 \times 64 \times (|\tilde{\mathcal{S}}| - |\mathcal{S}_{\mathrm{opt}}|)$
for the 7-hidden-layer Intra-modality Virtual Sensing (ImVS) network. -/
def imvsWidths (sOpt totalSensors : ℕ) : Fin 9 → ℕ :=
  ![sOpt, 32, 64, 128, 256, 512, 256, 64, totalSensors - sOpt]

/-- Definitional unfolding of `imvsWidths`. -/
theorem imvsWidths_def (sOpt totalSensors : ℕ) :
    imvsWidths sOpt totalSensors =
      ![sOpt, 32, 64, 128, 256, 512, 256, 64, totalSensors - sOpt] :=
  rfl

/-- 7-hidden-layer ReLU MLP specification for Intra-modality Virtual Sensing (ImVS). -/
def imvsMLPSpec (sOpt totalSensors : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 8 :=
  reluMLPSpec (imvsWidths sOpt totalSensors)

/-- Definitional unfolding of `imvsMLPSpec`. -/
theorem imvsMLPSpec_def (sOpt totalSensors : ℕ) :
    imvsMLPSpec sOpt totalSensors = reluMLPSpec (imvsWidths sOpt totalSensors) :=
  rfl

/-- Input dimension of `imvsMLPSpec` equals `sOpt` ($|\mathcal{S}_{\mathrm{opt}}|$). -/
@[simp]
theorem imvsMLPSpec_input_width (sOpt totalSensors : ℕ) :
    (imvsMLPSpec sOpt totalSensors).width 0 = sOpt :=
  rfl

/-- Output dimension of `imvsMLPSpec` equals `totalSensors - sOpt`
($|\tilde{\mathcal{S}}| - |\mathcal{S}_{\mathrm{opt}}|$). -/
@[simp]
theorem imvsMLPSpec_output_width (sOpt totalSensors : ℕ) :
    (imvsMLPSpec sOpt totalSensors).width (Fin.last 8) = totalSensors - sOpt :=
  rfl

/-- Layer width schedule $|\mathcal{M}_{\mathrm{poll}}| \times 20 \times 50 \times 100 \times 300
\times 300 \times 100 \times 50 \times 20 \times 1$ for the 8-hidden-layer Cross-modality Inference
(CmI) network. -/
def cmiWidths (mPoll : ℕ) : Fin 10 → ℕ :=
  ![mPoll, 20, 50, 100, 300, 300, 100, 50, 20, 1]

/-- Definitional unfolding of `cmiWidths`. -/
theorem cmiWidths_def (mPoll : ℕ) :
    cmiWidths mPoll = ![mPoll, 20, 50, 100, 300, 300, 100, 50, 20, 1] :=
  rfl

/-- 8-hidden-layer ReLU MLP specification for Cross-modality Inference (CmI). -/
def cmiMLPSpec (mPoll : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 9 :=
  reluMLPSpec (cmiWidths mPoll)

/-- Definitional unfolding of `cmiMLPSpec`. -/
theorem cmiMLPSpec_def (mPoll : ℕ) :
    cmiMLPSpec mPoll = reluMLPSpec (cmiWidths mPoll) :=
  rfl

/-- Input dimension of `cmiMLPSpec` equals `mPoll` ($|\mathcal{M}_{\mathrm{poll}}|$). -/
@[simp]
theorem cmiMLPSpec_input_width (mPoll : ℕ) :
    (cmiMLPSpec mPoll).width 0 = mPoll :=
  rfl

/-- Output dimension of `cmiMLPSpec` equals `1` (scalar target modality prediction). -/
@[simp]
theorem cmiMLPSpec_output_width (mPoll : ℕ) :
    (cmiMLPSpec mPoll).width (Fin.last 9) = 1 :=
  rfl

/-- Virtual sensor inference map $f(\mathbf{x}; \theta)$ realized by MLP specification `A` and
parameters `θ : A.Parameters`. -/
def virtualSensingPredict {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) : Fin (A.width (Fin.last L)) → ℝ :=
  A.realize θ x

/-- Definitional unfolding of `virtualSensingPredict`. -/
theorem virtualSensingPredict_def {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) :
    virtualSensingPredict A θ x = A.realize θ x :=
  rfl

end VirtualSensingArchitectures

/-! ### Batch MSE Loss and Adam Optimization Rollout -/

section TrainingLossAndAdam

/-- Batch sum of squared errors $\sum_{i=1}^N (\hat{y}_i - y_i)^2$ over a training batch of
size `N`. -/
def batchSSE {N : ℕ} (yPred yTrue : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (yPred i - yTrue i) ^ 2

/-- Definitional unfolding of `batchSSE`. -/
theorem batchSSE_def {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    batchSSE yPred yTrue = ∑ i : Fin N, (yPred i - yTrue i) ^ 2 :=
  rfl

/-- Batch Mean Squared Error $\frac{1}{N} \sum_{i=1}^N (\hat{y}_i - y_i)^2$. -/
noncomputable def batchMSE {N : ℕ} (yPred yTrue : Fin N → ℝ) : ℝ :=
  Statistics.sampleMSE Finset.univ yPred yTrue

/-- Definitional unfolding of `batchMSE`. -/
theorem batchMSE_def {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    batchMSE yPred yTrue = Statistics.sampleMSE Finset.univ yPred yTrue :=
  rfl

/-- Exact bridge between `batchSSE` and `Statistics.residualSumSquares`. -/
theorem batchSSE_eq_residualSumSquares {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    batchSSE yPred yTrue = Statistics.residualSumSquares yPred yTrue :=
  rfl

/-- `batchMSE` equals `batchSSE / N`. -/
theorem batchMSE_eq_batchSSE_div {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    batchMSE yPred yTrue = batchSSE yPred yTrue / (N : ℝ) := by
  rw [batchMSE_def, Statistics.sampleMSE_univ_eq_residualSumSquares_div,
    batchSSE_eq_residualSumSquares, Fintype.card_fin]

/-- Nonnegativity of `batchSSE`. -/
theorem batchSSE_nonneg {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    0 ≤ batchSSE yPred yTrue :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `batchMSE`. -/
theorem batchMSE_nonneg {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    0 ≤ batchMSE yPred yTrue :=
  Statistics.sampleMSE_nonneg Finset.univ yPred yTrue

/-- Vanishing characterization of `batchSSE`. -/
theorem batchSSE_eq_zero_iff {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    batchSSE yPred yTrue = 0 ↔ yPred = yTrue :=
  Statistics.residualSumSquares_eq_zero_iff yPred yTrue

/-- For `0 < N`, `batchMSE yPred yTrue = 0` holds if and only if `yPred = yTrue`. -/
theorem batchMSE_eq_zero_iff {N : ℕ} (hN : 0 < N) (yPred yTrue : Fin N → ℝ) :
    batchMSE yPred yTrue = 0 ↔ yPred = yTrue := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  rw [batchMSE_def, Statistics.sampleMSE_eq_zero_iff hne]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ congrFun h i⟩

/-- Single-channel batch squared error $\mathcal{L}(s_m; \theta) = \sum_{i=1}^N
(f_m(\mathbf{x}_i; \theta) - y_{s_m, i})^2$ for an MLP `A` at output channel `m`. -/
def mlpChannelSSE {L N : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → Fin (A.width 0) → ℝ) (m : Fin (A.width (Fin.last L)))
    (yTrue : Fin N → ℝ) : ℝ :=
  batchSSE (fun i ↦ virtualSensingPredict A θ (xs i) m) yTrue

/-- Definitional unfolding of `mlpChannelSSE`. -/
theorem mlpChannelSSE_def {L N : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → Fin (A.width 0) → ℝ) (m : Fin (A.width (Fin.last L)))
    (yTrue : Fin N → ℝ) :
    mlpChannelSSE A θ xs m yTrue =
      batchSSE (fun i ↦ virtualSensingPredict A θ (xs i) m) yTrue :=
  rfl

/-- Total multi-sensor batch squared error summed across all virtual output channels. -/
def mlpTotalSSE {L N : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → Fin (A.width 0) → ℝ)
    (ysTrue : Fin (A.width (Fin.last L)) → Fin N → ℝ) : ℝ :=
  ∑ m : Fin (A.width (Fin.last L)), mlpChannelSSE A θ xs m (ysTrue m)

/-- Definitional unfolding of `mlpTotalSSE`. -/
theorem mlpTotalSSE_def {L N : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → Fin (A.width 0) → ℝ)
    (ysTrue : Fin (A.width (Fin.last L)) → Fin N → ℝ) :
    mlpTotalSSE A θ xs ysTrue =
      ∑ m : Fin (A.width (Fin.last L)), mlpChannelSSE A θ xs m (ysTrue m) :=
  rfl

/-- Nonnegativity of `mlpChannelSSE`. -/
theorem mlpChannelSSE_nonneg {L N : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → Fin (A.width 0) → ℝ) (m : Fin (A.width (Fin.last L))) (yTrue : Fin N → ℝ) :
    0 ≤ mlpChannelSSE A θ xs m yTrue :=
  batchSSE_nonneg _ _

/-- Nonnegativity of `mlpTotalSSE`. -/
theorem mlpTotalSSE_nonneg {L N : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → Fin (A.width 0) → ℝ)
    (ysTrue : Fin (A.width (Fin.last L)) → Fin N → ℝ) :
    0 ≤ mlpTotalSSE A θ xs ysTrue :=
  Finset.sum_nonneg fun m _ ↦ mlpChannelSSE_nonneg A θ xs m (ysTrue m)

/-- `mlpTotalSSE` vanishes if and only if the MLP reproduces every target sensor stream on all
`N` batch inputs. -/
theorem mlpTotalSSE_eq_zero_iff {L N : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (xs : Fin N → Fin (A.width 0) → ℝ)
    (ysTrue : Fin (A.width (Fin.last L)) → Fin N → ℝ) :
    mlpTotalSSE A θ xs ysTrue = 0 ↔
      ∀ (m : Fin (A.width (Fin.last L))) (i : Fin N),
        virtualSensingPredict A θ (xs i) m = ysTrue m i := by
  rw [mlpTotalSSE_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ mlpChannelSSE_nonneg A θ xs m _)]
  constructor
  · intro h m i
    have hm := h m (Finset.mem_univ m)
    rw [mlpChannelSSE_def, batchSSE_eq_zero_iff] at hm
    exact congrFun hm i
  · intro h m _
    rw [mlpChannelSSE_def, batchSSE_eq_zero_iff]
    exact funext fun i ↦ h m i

/-- Baseline Adam hyperparameters for virtual sensing training: learning rate
$\alpha = 0.001 = 10^{-3}$, $\beta_1 = 0.9$, $\beta_2 = 0.999$, $\epsilon = 10^{-8}$. -/
noncomputable def paperAdamParams : Optimization.AdamParams :=
  Optimization.adamDefaultParams

/-- Definitional unfolding of `paperAdamParams`. -/
theorem paperAdamParams_def :
    paperAdamParams = Optimization.adamDefaultParams :=
  rfl

/-- The baseline learning rate is `0.001` (`1 / 1000`). -/
@[simp]
theorem paperAdamParams_lr : paperAdamParams.lr = 1 / 1000 :=
  rfl

/-- The baseline Adam hyperparameters are admissible (`0 < α`, `β₁, β₂ ∈ [0, 1)`, `0 < ε`). -/
theorem paperAdamParams_isAdmissible : paperAdamParams.IsAdmissible :=
  Optimization.adamDefaultParams_isAdmissible

/-- `k`-step Adam training trajectory starting from initial parameter vector `θ₀ : ι → ℝ` and
zero moment accumulators $m_0 = 0, v_0 = 0$ under gradient sequence `grad`. -/
noncomputable def adamTrainRollout {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (θ₀ : ι → ℝ) : Optimization.AdamState ι :=
  Optimization.adamRollout cfg grad k (Optimization.AdamState.init θ₀)

/-- Definitional unfolding of `adamTrainRollout`. -/
theorem adamTrainRollout_def {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (θ₀ : ι → ℝ) :
    adamTrainRollout cfg grad k θ₀ =
      Optimization.adamRollout cfg grad k (Optimization.AdamState.init θ₀) :=
  rfl

/-- Step counter invariant: `(adamTrainRollout cfg grad k θ₀).step = k`. -/
@[simp]
theorem adamTrainRollout_step {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (θ₀ : ι → ℝ) :
    (adamTrainRollout cfg grad k θ₀).step = k := by
  simp [adamTrainRollout_def]

/-- First-moment update $m_{k+1} = \beta_1 m_k + (1 - \beta_1) g_{k+1}$ along
`adamTrainRollout`. -/
theorem adamTrainRollout_succ_firstMoment {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    (adamTrainRollout cfg grad (k + 1) θ₀).firstMoment i =
      cfg.beta1 * (adamTrainRollout cfg grad k θ₀).firstMoment i +
        (1 - cfg.beta1) * grad k (adamTrainRollout cfg grad k θ₀).params i := by
  simp [adamTrainRollout_def]

/-- Second-moment update $v_{k+1} = \beta_2 v_k + (1 - \beta_2) g_{k+1}^2$
along `adamTrainRollout`. -/
theorem adamTrainRollout_succ_secondMoment {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    (adamTrainRollout cfg grad (k + 1) θ₀).secondMoment i =
      cfg.beta2 * (adamTrainRollout cfg grad k θ₀).secondMoment i +
        (1 - cfg.beta2) * (grad k (adamTrainRollout cfg grad k θ₀).params i) ^ 2 := by
  simp [adamTrainRollout_def]

/-- Bias-corrected parameter update
$\theta_{k+1} = \theta_k - \alpha \frac{\hat{m}_{k+1}}{\sqrt{\hat{v}_{k+1}} + \epsilon}$ along
`adamTrainRollout`. -/
theorem adamTrainRollout_succ_params {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    (adamTrainRollout cfg grad (k + 1) θ₀).params i =
      (adamTrainRollout cfg grad k θ₀).params i - cfg.lr *
        (Optimization.adamFirstMomentHat cfg (adamTrainRollout cfg grad (k + 1) θ₀) i /
          (Real.sqrt
            (Optimization.adamSecondMomentHat cfg (adamTrainRollout cfg grad (k + 1) θ₀) i) +
            cfg.eps)) := by
  rw [adamTrainRollout_def, Optimization.adamRollout_succ, Optimization.adamStep_params_eq_hat]
  rfl

/-- Nonnegativity of the bias-corrected second moment $\hat{v}_k$ at every positive iteration
`1 ≤ k` under admissible Adam hyperparameters. -/
theorem adamTrainRollout_secondMomentHat_nonneg {ι : Type*} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {k : ℕ} (hk : k ≠ 0)
    (θ₀ : ι → ℝ) (i : ι) :
    0 ≤ Optimization.adamSecondMomentHat cfg (adamTrainRollout cfg grad k θ₀) i :=
  Optimization.adamSecondMomentHat_rollout_init_nonneg cfg grad k θ₀ i
    hcfg.beta2_nonneg hcfg.beta2_lt_one hk

/-- Strict positivity of the Adam step denominator $\sqrt{\hat{v}_k} + \epsilon$ at every
iteration `k` under admissible hyperparameters. -/
theorem adamTrainRollout_denom_pos {ι : Type*} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ)
    (θ₀ : ι → ℝ) (i : ι) :
    0 < Real.sqrt (Optimization.adamSecondMomentHat cfg (adamTrainRollout cfg grad k θ₀) i) +
      cfg.eps :=
  add_pos_of_nonneg_of_pos
    (Real.sqrt_nonneg _) hcfg.eps_pos

end TrainingLossAndAdam

/-! ### Virtual Sensing Evaluation Metrics: MAE, NMAE, and R² -/

section EvaluationMetrics

/-- Mean Absolute Error $\mathrm{MAE} = \frac{1}{N} \sum_{i=1}^N |\hat{y}_i - y_i|$ for a virtual
sensor prediction vector `yPred` against true readings `yTrue`. -/
noncomputable def sensorMAE {N : ℕ} (yPred yTrue : Fin N → ℝ) : ℝ :=
  Statistics.sampleMAEOn Finset.univ yPred yTrue

/-- Definitional unfolding of `sensorMAE`. -/
theorem sensorMAE_def {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    sensorMAE yPred yTrue = Statistics.sampleMAEOn Finset.univ yPred yTrue :=
  rfl

/-- Normalized Mean Absolute Error $\mathrm{NMAE} = \mathrm{MAE} / s$ with respect to a
normalization scale `s`. -/
noncomputable def sensorNMAE {N : ℕ} (yPred yTrue : Fin N → ℝ) (scale : ℝ) : ℝ :=
  sensorMAE yPred yTrue / scale

/-- Definitional unfolding of `sensorNMAE`. -/
theorem sensorNMAE_def {N : ℕ} (yPred yTrue : Fin N → ℝ) (scale : ℝ) :
    sensorNMAE yPred yTrue scale = sensorMAE yPred yTrue / scale :=
  rfl

/-- Coefficient of determination $R^2 = 1 - \frac{\sum_{i=1}^N (\hat{y}_i - y_i)^2}{\sum_{i=1}^N
(y_i - \bar{y})^2}$. -/
noncomputable def sensorR2 {N : ℕ} (yPred yTrue : Fin N → ℝ) : ℝ :=
  Statistics.varianceAccountedFor yPred yTrue

/-- Definitional unfolding of `sensorR2`. -/
theorem sensorR2_def {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    sensorR2 yPred yTrue = Statistics.varianceAccountedFor yPred yTrue :=
  rfl

/-- Nonnegativity of `sensorMAE`. -/
theorem sensorMAE_nonneg {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    0 ≤ sensorMAE yPred yTrue :=
  Statistics.sampleMAEOn_nonneg Finset.univ yPred yTrue

/-- For `0 < N`, `sensorMAE yPred yTrue = 0` holds if and only if `yPred = yTrue`. -/
theorem sensorMAE_eq_zero_iff {N : ℕ} (hN : 0 < N) (yPred yTrue : Fin N → ℝ) :
    sensorMAE yPred yTrue = 0 ↔ yPred = yTrue := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  rw [sensorMAE_def, Statistics.sampleMAEOn_eq_zero_iff hne]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ congrFun h i⟩

/-- Nonnegativity of `sensorNMAE` when `0 ≤ scale`. -/
theorem sensorNMAE_nonneg {N : ℕ} (yPred yTrue : Fin N → ℝ) {scale : ℝ} (hscale : 0 ≤ scale) :
    0 ≤ sensorNMAE yPred yTrue scale :=
  div_nonneg (sensorMAE_nonneg yPred yTrue) hscale

/-- **Quadratic MSE-to-MAE upper bound**: for every sample size `N`,
$\mathrm{MAE}(\hat{y}, y)^2 \le \mathrm{MSE}(\hat{y}, y)$, so minimizing batch MSE directly
controls evaluation MAE. -/
theorem sensorMAE_sq_le_batchMSE {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    (sensorMAE yPred yTrue) ^ 2 ≤ batchMSE yPred yTrue :=
  Statistics.sampleMAEOn_sq_le_sampleMSE Finset.univ yPred yTrue

/-- **Quadratic MSE-to-NMAE upper bound**: for any normalization scale `scale : ℝ`,
$\mathrm{NMAE}(\hat{y}, y; s)^2 \le \mathrm{MSE}(\hat{y}, y) / s^2$. -/
theorem sensorNMAE_sq_le_batchMSE_div {N : ℕ} (yPred yTrue : Fin N → ℝ) (scale : ℝ) :
    (sensorNMAE yPred yTrue scale) ^ 2 ≤ batchMSE yPred yTrue / scale ^ 2 := by
  rw [sensorNMAE_def, div_pow]
  exact div_le_div_of_nonneg_right (sensorMAE_sq_le_batchMSE yPred yTrue) (sq_nonneg scale)

/-- Upper bound $R^2 \le 1$. -/
theorem sensorR2_le_one {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    sensorR2 yPred yTrue ≤ 1 :=
  Statistics.varianceAccountedFor_le_one yPred yTrue

/-- For any nonconstant target stream (`0 < Statistics.totalSumSquares yTrue`),
`sensorR2 yPred yTrue = 1` holds if and only if `yPred = yTrue`. -/
theorem sensorR2_eq_one_iff {N : ℕ} {yPred yTrue : Fin N → ℝ}
    (htss : 0 < Statistics.totalSumSquares yTrue) :
    sensorR2 yPred yTrue = 1 ↔ yPred = yTrue :=
  Statistics.varianceAccountedFor_eq_one_iff htss

/-- Exact expression of $R^2$ in terms of `batchMSE` and `Statistics.totalSumSquares`:
$R^2 = 1 - \frac{N \cdot \mathrm{MSE}(\hat{y}, y)}{\mathrm{TSS}(y)}$. -/
theorem sensorR2_eq_one_sub_batchMSE_div_tss {N : ℕ} (yPred yTrue : Fin N → ℝ) :
    sensorR2 yPred yTrue =
      1 - (N : ℝ) * batchMSE yPred yTrue / Statistics.totalSumSquares yTrue := by
  rw [sensorR2_def, Statistics.varianceAccountedFor_def, ← batchSSE_eq_residualSumSquares,
    batchMSE_eq_batchSSE_div]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [batchSSE_def]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [mul_div_cancel₀ _ hN_ne]

/-- Network-wide average NMAE across `M` virtual sensors. -/
noncomputable def meanNetworkNMAE {M : ℕ} (nmae : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, nmae m) / (M : ℝ)

/-- Definitional unfolding of `meanNetworkNMAE`. -/
theorem meanNetworkNMAE_def {M : ℕ} (nmae : Fin M → ℝ) :
    meanNetworkNMAE nmae = (∑ m : Fin M, nmae m) / (M : ℝ) :=
  rfl

/-- Nonnegativity of `meanNetworkNMAE` when every virtual sensor NMAE is nonnegative. -/
theorem meanNetworkNMAE_nonneg {M : ℕ} {nmae : Fin M → ℝ} (hnn : ∀ m : Fin M, 0 ≤ nmae m) :
    0 ≤ meanNetworkNMAE nmae :=
  div_nonneg (Finset.sum_nonneg fun m _ ↦ hnn m) (Nat.cast_nonneg M)

/-- Uniform upper bound preservation: if every virtual sensor's NMAE is at most `B` (`0 ≤ B`),
then the network average NMAE is also at most `B`. -/
theorem meanNetworkNMAE_le_of_forall_le {M : ℕ} {nmae : Fin M → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hle : ∀ m : Fin M, nmae m ≤ B) :
    meanNetworkNMAE nmae ≤ B := by
  rw [meanNetworkNMAE_def]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using hB
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [div_le_iff₀ hM_pos]
    calc
      ∑ m : Fin M, nmae m ≤ ∑ _m : Fin M, B := Finset.sum_le_sum fun m _ ↦ hle m
      _ = B * (M : ℝ) := by simp [mul_comm]

end EvaluationMetrics

/-! ### Operational Guarantees & Information-Theoretic Limits -/

section OperationalGuarantees

/-- **Intra-modality Virtual Sensing (ImVS) variance capture guarantee**: for a
positive-semidefinite covariance matrix $C$ with sorted eigendecomposition
$C = U \mathrm{diag}(\lambda) U^T$ ($2 \le d$, $\lambda_0 \ge \cdots \ge \lambda_{d-1} \ge 0$)
and principal eigenvector $u = U e_0$, any unit vector $v$ ($\|v\| = 1$) with projective cosine
similarity $\tau = |\cos(\mathrm{principalAngle}(u, v))|$ captures Rayleigh variance
$\lambda_0 \tau^2 \le v^T C v$, with unexplained dominant variance
$\lambda_0 - v^T C v \le \lambda_0 (1 - \tau^2)$. When $\tau = 1$ (collinear principal
eigenvectors), $v^T C v = \lambda_0$; when $\tau = 0$ (orthogonal), $v^T C v \le \lambda_1$. -/
theorem imvs_dominant_variance_capture {d : ℕ}
    {C U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp C lam U) (hpsd : C.PosSemidef) (hd : 2 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let u := principalEigVec U (by omega)
    let τ := projectiveCosSim u v
    lam ⟨0, by omega⟩ * τ ^ 2 ≤ rayleighQuotient C v ∧
      lam ⟨0, by omega⟩ - rayleighQuotient C v ≤ lam ⟨0, by omega⟩ * (1 - τ ^ 2) ∧
      (τ = 1 → rayleighQuotient C v = lam ⟨0, by omega⟩) ∧
      (τ = 0 → rayleighQuotient C v ≤ lam ⟨1, hd⟩) := by
  intro u τ
  have hd0 : 0 < d := by omega
  have hnonneg : ∀ j : Fin d, 0 ≤ lam j := heig.eigenvalues_nonneg_of_posSemidef hpsd
  have hsand := rayleighQuotient_between_cos_sq heig hd hv
  dsimp only at hsand
  set ω := principalAngle u v
  have hτ_sq : τ ^ 2 = (Real.cos ω) ^ 2 := by
    dsimp [τ, ω]
    rw [projectiveCosSim_def]
    exact sq_abs (Real.cos (principalAngle u v))
  have htrig : (Real.sin ω) ^ 2 = 1 - τ ^ 2 := by
    rw [hτ_sq]
    linarith [Real.cos_sq_add_sin_sq ω]
  have hlow_term : 0 ≤ lam ⟨d - 1, by omega⟩ * (Real.sin ω) ^ 2 :=
    mul_nonneg (hnonneg _) (sq_nonneg _)
  have hlow : lam ⟨0, hd0⟩ * τ ^ 2 ≤ rayleighQuotient C v := by
    rw [hτ_sq]
    linarith [hsand.1]
  have hgap_bound : lam ⟨0, hd0⟩ - rayleighQuotient C v ≤ lam ⟨0, hd0⟩ * (1 - τ ^ 2) := by
    calc
      lam ⟨0, hd0⟩ - rayleighQuotient C v
        ≤ lam ⟨0, hd0⟩ -
            (lam ⟨0, hd0⟩ * (Real.cos ω) ^ 2 + lam ⟨d - 1, by omega⟩ * (Real.sin ω) ^ 2) := by
          linarith [hsand.1]
      _ ≤ lam ⟨0, hd0⟩ - lam ⟨0, hd0⟩ * (Real.cos ω) ^ 2 := by linarith
      _ = lam ⟨0, hd0⟩ * (1 - (Real.cos ω) ^ 2) := by ring
      _ = lam ⟨0, hd0⟩ * (1 - τ ^ 2) := by rw [hτ_sq]
  refine ⟨hlow, hgap_bound, ?_, ?_⟩
  · intro hτ1
    have htop := rayleighQuotient_le_top_eigenvalue heig hd0 hv
    rw [hτ1, one_pow, mul_one] at hlow
    exact le_antisymm htop hlow
  · intro hτ0
    have hcos0 : Real.cos ω = 0 := by
      dsimp [τ, ω] at hτ0
      rw [projectiveCosSim_def] at hτ0
      exact abs_eq_zero.mp hτ0
    have hcs := Real.cos_sq_add_sin_sq ω
    rw [hcos0] at hcs
    have hsin1 : (Real.sin ω) ^ 2 = 1 := by linarith
    have hupper := hsand.2
    rw [hcos0, hsin1] at hupper
    linarith

/-- **Rank-one principal subspace error identity**: for unit vectors $u, v$, the squared
Frobenius norm of $u u^T - v v^T$ equals $2(1 - \tau^2)$, where
$\tau = \mathrm{projectiveCosSim}\; u\; v$. -/
theorem imvs_rankOneProj_error_eq_two_mul_one_sub_sq {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Matrix.frobInner (rankOneProj u - rankOneProj v) (rankOneProj u - rankOneProj v) =
      2 * (1 - (projectiveCosSim u v) ^ 2) := by
  rw [frobInner_rankOneProj_sub hu hv, projectiveCosSim_def, sq_abs]
  have htrig := Real.cos_sq_add_sin_sq (principalAngle u v)
  linarith

/-- **Cross-modality Inference (CmI) Data Processing Upper Bound**: for any
probability measure $P$ and any measurable virtual-sensing estimator $\hat{g} : \beta \to \alpha$,
the mutual information between the target modality $U$ and the virtual sensor estimate
$\hat{U} = \hat{g} \circ V$ cannot exceed $I_P(U; V)$. -/
theorem cmi_data_processing_bound {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {gHat : β → α} (hg : Measurable gHat) :
    InformationTheory.mutualInfoRV U (gHat ∘ V) P ≤ InformationTheory.mutualInfoRV U V P := by
  simpa only [Function.id_comp] using
    InformationTheory.mutualInfoRV_comp_le hU hV measurable_id hg

/-- Real-valued corollary of `cmi_data_processing_bound` when $I_P(U; V) < \infty$. -/
theorem cmi_sensorMutualInfo_comp_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hfin : InformationTheory.mutualInfoRV U V P ≠ ∞)
    {gHat : β → α} (hg : Measurable gHat) :
    sensorMutualInfo U (gHat ∘ V) P ≤ sensorMutualInfo U V P := by
  rw [sensorMutualInfo_def, sensorMutualInfo_def]
  exact ENNReal.toReal_mono hfin (cmi_data_processing_bound hU hV hg)

/-- **Cross-modality Inference (CmI) Fano Error Lower Bound**: on a finite target
alphabet `α` (`2 ≤ Fintype.card α`), for *any* measurable virtual-sensing estimator
$\hat{g} : \beta \to \alpha$, the misclassification probability
$p_e = P.\mathrm{real}\,\{\omega \mid \hat{g}(V(\omega)) \neq U(\omega)\}$ satisfies
$H_P(U) - I_P(U; V) \le h_{\mathrm{bin}}(p_e) + p_e \log(|\alpha| - 1)$, and for $3 \le |\alpha|$,
$\frac{H_P(U) - I_P(U; V) - \log 2}{\log(|\alpha| - 1)} \le p_e$. -/
theorem cmi_fano_error_lower_bound {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : 2 ≤ Fintype.card α) {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {gHat : β → α} (hg : Measurable gHat) :
    let pe := P.real {ω | gHat (V ω) ≠ U ω}
    InformationTheory.shannonEntropyRVReal U P - sensorMutualInfo U V P ≤
      Real.binEntropy pe + pe * Real.log ((Fintype.card α : ℝ) - 1) := by
  intro pe
  let _ : Fintype β := Fintype.ofFinite β
  have hchain := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV
  have hfano := InformationTheory.condEntropyRVReal_le_binEntropy_add_mul_log hcard hU hV hg
  rw [sensorMutualInfo_def, hchain]
  linarith

/-- Explicit linear Fano lower bound on virtual-sensing error probability for $3 \le |\alpha|$. -/
theorem cmi_fano_div_log_card_sub_one_le_error {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : 3 ≤ Fintype.card α) {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {gHat : β → α} (hg : Measurable gHat) :
    (InformationTheory.shannonEntropyRVReal U P - sensorMutualInfo U V P - Real.log 2) /
        Real.log ((Fintype.card α : ℝ) - 1) ≤
      P.real {ω | gHat (V ω) ≠ U ω} := by
  let _ : Fintype β := Fintype.ofFinite β
  have hchain := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV
  have hsub : InformationTheory.shannonEntropyRVReal U P - sensorMutualInfo U V P =
      InformationTheory.condEntropyRVReal U V P := by
    rw [sensorMutualInfo_def, hchain]
    ring
  rw [hsub]
  exact InformationTheory.div_log_card_sub_one_le_error hcard hU hV hg

/-- **Zero-information impossibility corollary**: when physical sensor $V$ has zero mutual
information with target modality $U$ ($I_P(U; V) = 0$) and $H_P(U) > \log 2$ on an alphabet with
$3 \le |\alpha|$, *no* measurable virtual sensing model $\hat{g} : \beta \to \alpha$ can achieve
zero error probability. -/
theorem cmi_zero_mi_error_pos {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : 3 ≤ Fintype.card α) {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hmi0 : sensorMutualInfo U V P = 0)
    (hent : Real.log 2 < InformationTheory.shannonEntropyRVReal U P)
    {gHat : β → α} (hg : Measurable gHat) :
    0 < P.real {ω | gHat (V ω) ≠ U ω} := by
  have hbound := cmi_fano_div_log_card_sub_one_le_error hcard hU hV hg
  rw [hmi0, sub_zero] at hbound
  have hc : (3 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
  have hpos : 0 < (InformationTheory.shannonEntropyRVReal U P - Real.log 2) /
      Real.log ((Fintype.card α : ℝ) - 1) :=
    div_pos (sub_pos.mpr hent) (Real.log_pos (by linarith))
  exact lt_of_lt_of_le hpos hbound

end OperationalGuarantees

/-! ### End-to-End Concrete Virtual Sensing & Adam Optimization Witness -/

/-- **End-to-end virtual sensing witness**: on a 4-sample nonconstant sensor stream
$x = (1, 2, 3, 4)$ and affine target stream $y = 2x + 1 = (3, 5, 7, 9)$, there exist explicit
ReLU MLP parameters `θ*` for `reluMLPSpec (fun _ : Fin 3 ↦ 1)` achieving exact reconstruction
(`batchMSE = 0`, `sensorMAE = 0`, `sensorNMAE = 0`, `sensorR2 = 1`), strictly positive mutual
information under the uniform sample measure, and nontrivial parameter descent under
`adamTrainRollout paperAdamParams`. -/
theorem exists_end_to_end_virtual_sensing_witness :
    let A := reluMLPSpec (fun _ : Fin 3 ↦ 1)
    let outIdx : Fin (A.width (Fin.last 2)) := ⟨0, by simp [A, reluMLPSpec]⟩
    ∃ (x y : Fin 4 → ℝ) (θStar : A.Parameters) (P : Measure (Fin 4)),
      IsProbabilityMeasure P ∧
      0 < sensorMutualInfo x y P ∧
      (∀ t : Fin 4, virtualSensingPredict A θStar (fun _ ↦ x t) outIdx = y t) ∧
      batchMSE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ x t) outIdx) y = 0 ∧
      sensorMAE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ x t) outIdx) y = 0 ∧
      sensorNMAE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ x t) outIdx) y 10 = 0 ∧
      sensorR2 (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ x t) outIdx) y = 1 ∧
      (adamTrainRollout paperAdamParams (fun _ _ _ ↦ (1 : ℝ)) 1
        (fun _ : Fin 1 ↦ (2 : ℝ))).params 0 < (2 : ℝ) := by
  dsimp only
  let A := reluMLPSpec (fun _ : Fin 3 ↦ 1)
  let outIdx : Fin (A.width (Fin.last 2)) := ⟨0, by simp [A, reluMLPSpec]⟩
  let midIdx : Fin (A.width 1) := ⟨0, by simp [A, reluMLPSpec]⟩
  let inIdx : Fin (A.width 0) := ⟨0, by simp [A, reluMLPSpec]⟩
  let x : Fin 4 → ℝ := fun t ↦ (t.1 : ℝ) + 1
  let y : Fin 4 → ℝ := fun t ↦ 2 * x t + 1
  let θStar : A.Parameters := fun i ↦
    if i = 0 then (Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ ↦ (0 : ℝ))
    else (Matrix.of (fun _ _ ↦ (2 : ℝ)), fun _ ↦ (1 : ℝ))
  have hθ0 : θStar 0 = (fun _ _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ)) := rfl
  have hθ1 : θStar 1 = (fun _ _ ↦ (2 : ℝ), fun _ ↦ (1 : ℝ)) := rfl
  have hpred : ∀ t : Fin 4, virtualSensingPredict A θStar (fun _ ↦ x t) outIdx = y t := by
    intro t
    have hx_nn : 0 ≤ x t := by
      dsimp [x]
      positivity
    have hlayer0 : A.evalPrefix θStar (fun _ ↦ x t) 1 = fun _ ↦ x t := by
      have hact0 : A.layerActivation (0 : Fin 2) = Real.relu :=
        reluMLPSpec_layerActivation_of_lt _ 0 (by decide)
      rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl,
        TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, hact0, hθ0,
        show (0 : Fin 2).castSucc = (0 : Fin 3) by rfl,
        TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
      funext j
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single inIdx
        (fun b _ hb ↦ absurd (Fin.ext (by
          have := b.isLt; simp [A, reluMLPSpec] at this; dsimp [inIdx]; omega)) hb)
        (fun h ↦ absurd (Finset.mem_univ inIdx) h)]
      simp [Real.relu_of_nonneg hx_nn]
    have hlast_act : A.layerActivation (1 : Fin 2) = id :=
      TauCeti.Neuromanifold.MLPSpec.layerActivation_of_val_add_one_eq A 1 rfl
    rw [virtualSensingPredict_def, TauCeti.Neuromanifold.MLPSpec.realize_def,
      show Fin.last 2 = (1 : Fin 2).succ by rfl,
      TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, hlast_act, hθ1,
      show (1 : Fin 2).castSucc = (1 : Fin 3) by rfl, hlayer0]
    simp only [id_eq, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single midIdx
      (fun b _ hb ↦ absurd (Fin.ext (by
        have := b.isLt; simp [A, reluMLPSpec] at this; dsimp [midIdx]; omega)) hb)
      (fun h ↦ absurd (Finset.mem_univ midIdx) h)]
  have hfun_eq : (fun t : Fin 4 ↦ virtualSensingPredict A θStar (fun _ ↦ x t) outIdx) = y :=
    funext hpred
  have hmse : batchMSE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ x t) outIdx) y = 0 :=
    (batchMSE_eq_zero_iff (by decide : 0 < 4) _ _).mpr hfun_eq
  have hmae : sensorMAE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ x t) outIdx) y = 0 :=
    (sensorMAE_eq_zero_iff (by decide : 0 < 4) _ _).mpr hfun_eq
  have hnmae :
      sensorNMAE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ x t) outIdx) y 10 = 0 := by
    rw [sensorNMAE_def, hmae, zero_div]
  have htss : 0 < Statistics.totalSumSquares y := by
    rw [Statistics.totalSumSquares_pos_iff]
    refine ⟨0, 1, ?_⟩
    simp [y, x]
  have hr2 : sensorR2 (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ x t) outIdx) y = 1 :=
    (sensorR2_eq_one_iff htss).mpr hfun_eq
  let P : Measure (Fin 4) := (PMF.uniformFintype (Fin 4)).toMeasure
  have hX_meas : Measurable x := Measurable.of_discrete
  have hY_meas : Measurable y := Measurable.of_discrete
  have hmi_pos : 0 < sensorMutualInfo x y P := by
    refine lt_of_le_of_ne (sensorMutualInfo_nonneg x y P) (Ne.symm fun h0 ↦ ?_)
    have hfin : InformationTheory.mutualInfoRV x y P ≠ ∞ := by
      rw [InformationTheory.mutualInfoRV_def]
      have hle : InformationTheory.mutualInfo (P.map fun ω ↦ (x ω, y ω)) ≤
          InformationTheory.mutualInfo (P.map fun ω : Fin 4 ↦ (ω, ω)) := by
        have hdiag_meas : Measurable (fun ω : Fin 4 ↦ (ω, ω)) := Measurable.of_discrete
        have hmap : (P.map fun ω ↦ (x ω, y ω)) =
            (P.map fun ω : Fin 4 ↦ (ω, ω)).map (fun z : Fin 4 × Fin 4 ↦ (x z.1, y z.2)) := by
          rw [Measure.map_map Measurable.of_discrete hdiag_meas]
          rfl
        rw [hmap]
        exact InformationTheory.mutualInfo_map_prodMap_le _ hX_meas hY_meas
      have hfin_id : InformationTheory.mutualInfo (P.map fun ω : Fin 4 ↦ (ω, ω)) ≠ ∞ := by
        simpa only [InformationTheory.mutualInfoRV_def] using
          InformationTheory.mutualInfoRV_ne_top_of_fintype
            (fun ω : Fin 4 ↦ ω) (fun ω : Fin 4 ↦ ω) P
      exact ne_top_of_le_ne_top hfin_id hle
    rw [sensorMutualInfo_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
      InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX_meas.aemeasurable hY_meas.aemeasurable]
      at h0
    have heq := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp h0)
      {1} {5} (measurableSet_singleton 1) (measurableSet_singleton 5)
    have hinter : x ⁻¹' ({1} : Set ℝ) ∩ y ⁻¹' ({5} : Set ℝ) = ∅ := by
      ext t
      fin_cases t <;> simp [x, y]; norm_num
    have hsubX : ({0} : Set (Fin 4)) ⊆ x ⁻¹' ({1} : Set ℝ) := by
      intro t ht; simp only [Set.mem_singleton_iff] at ht; subst ht; simp [x]
    have hsubY : ({1} : Set (Fin 4)) ⊆ y ⁻¹' ({5} : Set ℝ) := by
      intro t ht; simp only [Set.mem_singleton_iff] at ht; subst ht; simp [y, x]; norm_num
    rw [hinter, measure_empty] at heq
    have hpx : P (x ⁻¹' ({1} : Set ℝ)) ≠ 0 := by
      intro h0'
      have h0'' : P {0} = 0 := measure_mono_null hsubX h0'
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
        PMF.uniformFintype_apply, Fintype.card_fin] at h0''
      simp at h0''
    have hpy : P (y ⁻¹' ({5} : Set ℝ)) ≠ 0 := by
      intro h0'
      have h0'' : P {1} = 0 := measure_mono_null hsubY h0'
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1),
        PMF.uniformFintype_apply, Fintype.card_fin] at h0''
      simp at h0''
    exact mul_ne_zero hpx hpy heq.symm
  have hadam :
      (adamTrainRollout paperAdamParams (fun _ _ _ ↦ (1 : ℝ)) 1
        (fun _ : Fin 1 ↦ (2 : ℝ))).params 0 < (2 : ℝ) := by
    have hadm := paperAdamParams_isAdmissible
    change (Optimization.adamStep paperAdamParams
      (Optimization.AdamState.init (fun _ : Fin 1 ↦ (2 : ℝ)))
      (fun _ ↦ (1 : ℝ))).params 0 < (2 : ℝ)
    rw [Optimization.adamStep_init_params paperAdamParams _ _ 0
      hadm.beta1_lt_one.ne hadm.beta2_lt_one.ne]
    simp only [abs_one]
    have hpos : 0 < paperAdamParams.lr / (1 + paperAdamParams.eps) :=
      div_pos hadm.lr_pos (by linarith [hadm.eps_pos])
    rw [← div_eq_mul_one_div]
    linarith
  exact ⟨x, y, θStar, P, inferInstance, hmi_pos, hpred, hmse, hmae, hnmae, hr2, hadam⟩

/-- **Unified 4-stage virtual sensing pipeline witness**: on a shared 3-sensor, 2-modality planar
network (`Fin 3`) observed over 4 time steps (`Fin 4`), physical sensor `0` ($x_0 = (4, 0, 3, 1)$)
and virtual sensor `1` ($x_1 = 2 x_0 = (8, 0, 6, 2)$) share modality `0` and principal covariance
eigenvector $e_0$, while complementary sensor `2` has modality `1`, orthogonal principal
eigenvector $e_1$, and constant stream `0`:
1. `IsOptimalSensorSubset inf locs ∅ (1 / 10) {0}` reduces 3 physical sensors to `{0}`;
2. `IsMinAvgAngleSet (eigSpacePhaseMatrix U _) 1 {0}` selects `{0}` (and rejects `{2}`) from
   the sample covariance matrices `sampleCovMatrix (X m)`;
3. `IsMaxAvgMISet (sensorMutualInfoMatrix net.stream P) 1 {0}` selects `{0}` (and rejects `{2}`)
   under the empirical sample measure `P`;
4. ReLU MLP `A` with parameters `θStar` reconstructs `net.stream 1` from `net.stream 0` with
   `batchMSE = 0`, `sensorMAE = 0`, `sensorNMAE = 0`, and `sensorR2 = 1`, while
   `adamTrainRollout paperAdamParams` performs nontrivial parameter descent. -/
theorem exists_unified_virtual_sensing_pipeline_witness :
    let A := reluMLPSpec (fun _ : Fin 3 ↦ 1)
    let outIdx : Fin (A.width (Fin.last 2)) := ⟨0, by simp [A, reluMLPSpec]⟩
    ∃ (net : SensorNetwork (Fin 3) (Fin 2) (Fin 4))
      (inf : SpatialInference net (Fin 1) Unit ℝ 1)
      (locs : Finset PolarCoord)
      (X : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ)
      (lam : Fin 3 → Fin 2 → ℝ)
      (U : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (P : Measure (Fin 4))
      (θStar : A.Parameters),
      net.InEnv ∧
      (∀ (m : Fin 3) (t : Fin 4), (X m) t 0 = net.stream m t) ∧
      IsOptimalSensorSubset inf locs ∅ (1 / 10 : ℝ) {0} ∧
      (∀ m : Fin 3, Matrix.IsSortedEigenDecomp (sampleCovMatrix (X m)) (lam m) (U m)) ∧
      IsMinAvgAngleSet (eigSpacePhaseMatrix U (by decide)) 1 {0} ∧
      ¬ IsMinAvgAngleSet (eigSpacePhaseMatrix U (by decide)) 1 {2} ∧
      IsProbabilityMeasure P ∧
      IsMaxAvgMISet (sensorMutualInfoMatrix net.stream P) 1 {0} ∧
      ¬ IsMaxAvgMISet (sensorMutualInfoMatrix net.stream P) 1 {2} ∧
      (∀ t : Fin 4,
        virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx = net.stream 1 t) ∧
      batchMSE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx)
        (net.stream 1) = 0 ∧
      sensorMAE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx)
        (net.stream 1) = 0 ∧
      sensorNMAE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx)
        (net.stream 1) 10 = 0 ∧
      sensorR2 (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx)
        (net.stream 1) = 1 ∧
      (adamTrainRollout paperAdamParams (fun _ _ _ ↦ (1 : ℝ)) 1
        (fun _ : Fin 1 ↦ (2 : ℝ))).params 0 < (2 : ℝ) := by
  classical
  dsimp only
  let x₀ : Fin 4 → ℝ := ![4, 0, 3, 1]
  let x₁ : Fin 4 → ℝ := ![8, 0, 6, 2]
  let x₂ : Fin 4 → ℝ := fun _ ↦ 0
  let loc₀ : PolarCoord := (1, 0)
  let loc₁ : PolarCoord := (2, Real.pi / 4)
  let loc₂ : PolarCoord := (3, Real.pi / 2)
  let locs : Finset PolarCoord := {loc₀, loc₁, loc₂}
  let net : SensorNetwork (Fin 3) (Fin 2) (Fin 4) :=
    { env := {p : PolarCoord | 0 < p.1}
      coord := ![loc₀, loc₁, loc₂]
      modality := ![0, 0, 1]
      stream := ![x₀, x₁, x₂] }
  let inf : SpatialInference net (Fin 1) Unit ℝ 1 :=
    { eval := fun _ S' obs _ _ ↦
        let mod0 := S'.attach.filter (fun s ↦ (obs s).2.1 = 0)
        if h : mod0.Nonempty then 1 - (obs h.choose).2.2 1 else 0
      target := fun _ _ _ ↦ 1
      avail := fun loc ↦
        insert 0 (if loc = loc₁ then {1} else if loc = loc₂ then {2} else ∅)
      div := fun y₁ y₂ ↦ |y₁ - y₂| }
  have hInEnv : net.InEnv := by
    intro s
    fin_cases s <;> simp [net, loc₀, loc₁, loc₂]
  have hmod0_stream1 : ∀ s : Fin 3, net.modality s = 0 → net.stream s 1 = 0 := by
    intro s hs
    fin_cases s <;> simp [net, x₀, x₁] at hs ⊢
  have heval_of_zero_mem : ∀ (k : Fin 1) (φ : Unit) (S : Finset (Fin 3)) (loc : PolarCoord),
      (0 : Fin 3) ∈ inf.localSensors loc S → inf.channelAt k S ∅ φ loc = 1 := by
    intro k φ S loc h0
    rw [SpatialInference.channelAt_def]
    dsimp [inf]
    have hne : ((inf.localSensors loc S).attach.filter
        (fun s ↦ (net.coord s.1, net.modality s.1, net.stream s.1).2.1 = 0)).Nonempty := by
      refine ⟨⟨0, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩⟩
      simp [net]
    split_ifs with h
    · rw [hmod0_stream1 h.choose.1 (Finset.mem_filter.mp h.choose_spec).2, sub_zero]
    · exact False.elim (h hne)
  have heval_of_subset_two : ∀ (S : Finset (Fin 3)) (loc : PolarCoord),
      inf.localSensors loc S ⊆ ({2} : Finset (Fin 3)) → inf.channelAt 0 S ∅ () loc = 0 := by
    intro S loc hsub
    rw [SpatialInference.channelAt_def]
    dsimp [inf]
    split_ifs with h
    · obtain ⟨⟨s, hs⟩, hmem⟩ := h
      have hs2 : s = 2 := Finset.mem_singleton.mp (hsub hs)
      subst hs2
      have hmod := (Finset.mem_filter.mp hmem).2
      simp [net] at hmod
    · rfl
  have h0_sing : ∀ loc : PolarCoord, (0 : Fin 3) ∈ inf.localSensors loc {0} := by
    intro loc
    simp [SpatialInference.localSensors_def, inf]
  have hSing : IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) {0} := by
    refine ⟨?_, ?_⟩
    · rw [isAccurateInference_def]
      intro k φ loc _
      rw [heval_of_zero_mem k φ _ loc (h0_sing loc)]
      simp [inf]
    · rw [isSpatiallyConsistent_def]
      intro k φ loc₁' _ loc₂' _ _
      rw [heval_of_zero_mem k φ _ loc₁' (h0_sing loc₁'),
        heval_of_zero_mem k φ _ loc₂' (h0_sing loc₂')]
      simp [inf]
  have hNotEmpty : ¬ IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) ∅ := by
    intro h
    have hacc := h.1 0 () loc₀ (by simp [locs])
    rw [heval_of_subset_two ∅ loc₀ (by simp)] at hacc
    simp [inf] at hacc
    norm_num at hacc
  have hOpt : IsOptimalSensorSubset inf locs ∅ (1 / 10 : ℝ) {0} := by
    refine ⟨hSing, fun S' hS' ↦ ?_⟩
    by_contra hlt
    simp only [Finset.card_singleton, not_le, Nat.lt_one_iff] at hlt
    exact hNotEmpty (Finset.card_eq_zero.mp hlt ▸ hS')
  let X₀ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![4, 0], ![0, 0], ![3, 0], ![1, 0]]
  let X₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![8, 0], ![0, 0], ![6, 0], ![2, 0]]
  let X₂ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, -2], ![0, 1], ![0, -1]]
  let X : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ := ![X₀, X₁, X₂]
  have hX_col0 : ∀ (m : Fin 3) (t : Fin 4), (X m) t 0 = net.stream m t := by
    intro m t
    fin_cases m <;> fin_cases t <;> simp [X, X₀, X₁, X₂, net, x₀, x₁, x₂]
  let lam0 : Fin 2 → ℝ := ![10 / 3, 0]
  let lam1 : Fin 2 → ℝ := ![40 / 3, 0]
  let lam : Fin 3 → Fin 2 → ℝ := ![lam0, lam1, lam0]
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let U : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![U₀, U₀, U₂]
  have hanti0 : Antitone lam0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam0] at hij ⊢; norm_num
  have hanti1 : Antitone lam1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam1] at hij ⊢; norm_num
  have hU₀_orth : U₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := Submonoid.one_mem _
  have hU₂_orth : U₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hcov₀ : sampleCovMatrix X₀ = U₀ * Matrix.diagonal lam0 * U₀ᵀ := by
    rw [sampleCovMatrix_eq_inv_sub_one_smul (by decide : 2 ≤ 4)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₀, U₀, lam0, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hcov₁ : sampleCovMatrix X₁ = U₀ * Matrix.diagonal lam1 * U₀ᵀ := by
    rw [sampleCovMatrix_eq_inv_sub_one_smul (by decide : 2 ≤ 4)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₁, U₀, lam1, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hcov₂ : sampleCovMatrix X₂ = U₂ * Matrix.diagonal lam0 * U₂ᵀ := by
    rw [sampleCovMatrix_eq_inv_sub_one_smul (by decide : 2 ≤ 4)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₂, U₂, lam0, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two]; norm_num
  have heig : ∀ m : Fin 3, Matrix.IsSortedEigenDecomp (sampleCovMatrix (X m)) (lam m) (U m) := by
    intro m
    fin_cases m
    · exact Matrix.isSortedEigenDecomp_iff.mpr ⟨hU₀_orth, hanti0, hcov₀⟩
    · exact Matrix.isSortedEigenDecomp_iff.mpr ⟨hU₀_orth, hanti1, hcov₁⟩
    · exact Matrix.isSortedEigenDecomp_iff.mpr ⟨hU₂_orth, hanti0, hcov₂⟩
  have hv₀_ne : principalEigVec U₀ (by decide) ≠ 0 := principalEigVec_ne_zero hU₀_orth (by decide)
  have hv₂_ne : principalEigVec U₂ (by decide) ≠ 0 := principalEigVec_ne_zero hU₂_orth (by decide)
  have horth02 : inner ℝ (principalEigVec U₀ (by decide)) (principalEigVec U₂ (by decide)) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [principalEigVec_def, U₀, U₂, dotProduct, Fin.sum_univ_two]
  have hang02 : principalAngle (principalEigVec U₀ (by decide))
      (principalEigVec U₂ (by decide)) = Real.pi / 2 :=
    (principalAngle_eq_pi_div_two_iff hv₀_ne hv₂_ne).mpr horth02
  have hang20 : principalAngle (principalEigVec U₂ (by decide))
      (principalEigVec U₀ (by decide)) = Real.pi / 2 :=
    (principalAngle_comm _ _).trans hang02
  let Ω := eigSpacePhaseMatrix U (by decide)
  have havg0 : avgPrincipalAngle Ω 0 = Real.pi / 4 := by
    rw [avgPrincipalAngle_def]
    have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    change (principalAngle (principalEigVec U₀ (by decide)) (principalEigVec U₀ (by decide)) +
      principalAngle (principalEigVec U₀ (by decide)) (principalEigVec U₂ (by decide))) /
      ((2 : ℕ) : ℝ) = Real.pi / 4
    rw [principalAngle_self hv₀_ne, hang02]
    norm_num
    linarith
  have havg1 : avgPrincipalAngle Ω 1 = Real.pi / 4 := by
    rw [avgPrincipalAngle_def]
    have herase : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    rw [herase, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    change (principalAngle (principalEigVec U₀ (by decide)) (principalEigVec U₀ (by decide)) +
      principalAngle (principalEigVec U₀ (by decide)) (principalEigVec U₂ (by decide))) /
      ((2 : ℕ) : ℝ) = Real.pi / 4
    rw [principalAngle_self hv₀_ne, hang02]
    norm_num
    linarith
  have havg2 : avgPrincipalAngle Ω 2 = Real.pi / 2 := by
    rw [avgPrincipalAngle_def]
    have herase : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [herase, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    change (principalAngle (principalEigVec U₂ (by decide)) (principalEigVec U₀ (by decide)) +
      principalAngle (principalEigVec U₂ (by decide)) (principalEigVec U₀ (by decide))) /
      ((2 : ℕ) : ℝ) = Real.pi / 2
    rw [hang20]
    norm_num
  have hmin0 : IsMinAvgAngleSet Ω 1 {0} := by
    refine ⟨Finset.card_singleton 0, fun S' hS' ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hS'
    simp only [Finset.sum_singleton]
    fin_cases m <;> dsimp only
    · exact le_rfl
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, havg0, havg1]
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, havg0, havg2]
      linarith [Real.pi_pos]
  have hnot2 : ¬ IsMinAvgAngleSet Ω 1 {2} := by
    intro h
    have hle := h.2 {0} (Finset.card_singleton 0)
    simp only [Finset.sum_singleton] at hle
    rw [havg2, havg0] at hle
    linarith [Real.pi_pos]
  let P : Measure (Fin 4) := (PMF.uniformFintype (Fin 4)).toMeasure
  have hx₀_meas : Measurable x₀ := Measurable.of_discrete
  have hx₁_meas : Measurable x₁ := Measurable.of_discrete
  have hx₂_meas : Measurable x₂ := Measurable.of_discrete
  have hmi01 : 0 < sensorMutualInfo x₀ x₁ P := by
    refine lt_of_le_of_ne (sensorMutualInfo_nonneg x₀ x₁ P) (Ne.symm fun h0 ↦ ?_)
    have hfin : InformationTheory.mutualInfoRV x₀ x₁ P ≠ ∞ := by
      rw [InformationTheory.mutualInfoRV_def]
      have hle : InformationTheory.mutualInfo (P.map fun ω ↦ (x₀ ω, x₁ ω)) ≤
          InformationTheory.mutualInfo (P.map fun ω : Fin 4 ↦ (ω, ω)) := by
        have hdiag_meas : Measurable (fun ω : Fin 4 ↦ (ω, ω)) := Measurable.of_discrete
        have hmap : (P.map fun ω ↦ (x₀ ω, x₁ ω)) =
            (P.map fun ω : Fin 4 ↦ (ω, ω)).map (fun z : Fin 4 × Fin 4 ↦ (x₀ z.1, x₁ z.2)) := by
          rw [Measure.map_map Measurable.of_discrete hdiag_meas]
          rfl
        rw [hmap]
        exact InformationTheory.mutualInfo_map_prodMap_le _ hx₀_meas hx₁_meas
      have hfin_id : InformationTheory.mutualInfo (P.map fun ω : Fin 4 ↦ (ω, ω)) ≠ ∞ := by
        simpa only [InformationTheory.mutualInfoRV_def] using
          InformationTheory.mutualInfoRV_ne_top_of_fintype
            (fun ω : Fin 4 ↦ ω) (fun ω : Fin 4 ↦ ω) P
      exact ne_top_of_le_ne_top hfin_id hle
    rw [sensorMutualInfo_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
      InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
        hx₀_meas.aemeasurable hx₁_meas.aemeasurable] at h0
    have heq := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp h0)
      {4} {0} (measurableSet_singleton 4) (measurableSet_singleton 0)
    have hinter : x₀ ⁻¹' ({4} : Set ℝ) ∩ x₁ ⁻¹' ({0} : Set ℝ) = ∅ := by
      ext t
      fin_cases t <;> simp [x₀, x₁]
    have hsub₀ : ({0} : Set (Fin 4)) ⊆ x₀ ⁻¹' ({4} : Set ℝ) := by
      intro t ht; simp only [Set.mem_singleton_iff] at ht; subst ht; simp [x₀]
    have hsub₁ : ({1} : Set (Fin 4)) ⊆ x₁ ⁻¹' ({0} : Set ℝ) := by
      intro t ht; simp only [Set.mem_singleton_iff] at ht; subst ht; simp [x₁]
    rw [hinter, measure_empty] at heq
    have hp₀ : P (x₀ ⁻¹' ({4} : Set ℝ)) ≠ 0 := by
      intro h0'
      have h0'' : P {0} = 0 := measure_mono_null hsub₀ h0'
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
        PMF.uniformFintype_apply, Fintype.card_fin] at h0''
      simp at h0''
    have hp₁ : P (x₁ ⁻¹' ({0} : Set ℝ)) ≠ 0 := by
      intro h0'
      have h0'' : P {1} = 0 := measure_mono_null hsub₁ h0'
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1),
        PMF.uniformFintype_apply, Fintype.card_fin] at h0''
      simp at h0''
    exact mul_ne_zero hp₀ hp₁ heq.symm
  have hmi02 : sensorMutualInfo x₀ x₂ P = 0 := by
    have h0 : InformationTheory.mutualInfoRV x₀ x₂ P = 0 :=
      (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
        hx₀_meas.aemeasurable hx₂_meas.aemeasurable).mpr
        (ProbabilityTheory.indepFun_const_right x₀ (0 : ℝ))
    rw [sensorMutualInfo_def, h0, ENNReal.toReal_zero]
  have hmi12 : sensorMutualInfo x₁ x₂ P = 0 := by
    have h0 : InformationTheory.mutualInfoRV x₁ x₂ P = 0 :=
      (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
        hx₁_meas.aemeasurable hx₂_meas.aemeasurable).mpr
        (ProbabilityTheory.indepFun_const_right x₁ (0 : ℝ))
    rw [sensorMutualInfo_def, h0, ENNReal.toReal_zero]
  let Γ := sensorMutualInfoMatrix net.stream P
  have hΓ01 : Γ 0 1 = sensorMutualInfo x₀ x₁ P := rfl
  have hΓ02 : Γ 0 2 = 0 := hmi02
  have hΓ10 : Γ 1 0 = sensorMutualInfo x₀ x₁ P :=
    sensorMutualInfo_comm hx₁_meas.aemeasurable hx₀_meas.aemeasurable
  have hΓ12 : Γ 1 2 = 0 := hmi12
  have hΓ20 : Γ 2 0 = 0 :=
    (sensorMutualInfo_comm hx₂_meas.aemeasurable hx₀_meas.aemeasurable).trans hmi02
  have hΓ21 : Γ 2 1 = 0 :=
    (sensorMutualInfo_comm hx₂_meas.aemeasurable hx₁_meas.aemeasurable).trans hmi12
  have hmi_avg0 : avgMutualInfo Γ 0 = sensorMutualInfo x₀ x₁ P / 2 := by
    rw [avgMutualInfo_def]
    have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hΓ01, hΓ02, add_zero]
    norm_num
  have hmi_avg1 : avgMutualInfo Γ 1 = sensorMutualInfo x₀ x₁ P / 2 := by
    rw [avgMutualInfo_def]
    have herase : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    rw [herase, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hΓ10, hΓ12, add_zero]
    norm_num
  have hmi_avg2 : avgMutualInfo Γ 2 = 0 := by
    rw [avgMutualInfo_def]
    have herase : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [herase, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hΓ20, hΓ21]
    norm_num
  have hmax_mi0 : IsMaxAvgMISet Γ 1 {0} := by
    refine ⟨Finset.card_singleton 0, fun S' hS' ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hS'
    simp only [Finset.sum_singleton]
    fin_cases m <;> dsimp only
    · exact le_rfl
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hmi_avg1, hmi_avg0]
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hmi_avg2, hmi_avg0]
      linarith
  have hnot_mi2 : ¬ IsMaxAvgMISet Γ 1 {2} := by
    intro h
    have hle := h.2 {0} (Finset.card_singleton 0)
    simp only [Finset.sum_singleton] at hle
    rw [hmi_avg2, hmi_avg0] at hle
    linarith
  let A := reluMLPSpec (fun _ : Fin 3 ↦ 1)
  let outIdx : Fin (A.width (Fin.last 2)) := ⟨0, by simp [A, reluMLPSpec]⟩
  let midIdx : Fin (A.width 1) := ⟨0, by simp [A, reluMLPSpec]⟩
  let inIdx : Fin (A.width 0) := ⟨0, by simp [A, reluMLPSpec]⟩
  let θStar : A.Parameters := fun i ↦
    if i = 0 then (Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ ↦ (0 : ℝ))
    else (Matrix.of (fun _ _ ↦ (2 : ℝ)), fun _ ↦ (0 : ℝ))
  have hθ0 : θStar 0 = (fun _ _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ)) := rfl
  have hθ1 : θStar 1 = (fun _ _ ↦ (2 : ℝ), fun _ ↦ (0 : ℝ)) := rfl
  have hpred : ∀ t : Fin 4,
      virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx = net.stream 1 t := by
    intro t
    have hx_nn : 0 ≤ net.stream 0 t := by
      fin_cases t <;> simp [net, x₀]
    have hlayer0 : A.evalPrefix θStar (fun _ ↦ net.stream 0 t) 1 = fun _ ↦ net.stream 0 t := by
      have hact0 : A.layerActivation (0 : Fin 2) = Real.relu :=
        reluMLPSpec_layerActivation_of_lt _ 0 (by decide)
      rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl,
        TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, hact0, hθ0,
        show (0 : Fin 2).castSucc = (0 : Fin 3) by rfl,
        TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
      funext j
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single inIdx
        (fun b _ hb ↦ absurd (Fin.ext (by
          have := b.isLt; simp [A, reluMLPSpec] at this; dsimp [inIdx]; omega)) hb)
        (fun h ↦ absurd (Finset.mem_univ inIdx) h)]
      simp [Real.relu_of_nonneg hx_nn]
    have hlast_act : A.layerActivation (1 : Fin 2) = id :=
      TauCeti.Neuromanifold.MLPSpec.layerActivation_of_val_add_one_eq A 1 rfl
    rw [virtualSensingPredict_def, TauCeti.Neuromanifold.MLPSpec.realize_def,
      show Fin.last 2 = (1 : Fin 2).succ by rfl,
      TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, hlast_act, hθ1,
      show (1 : Fin 2).castSucc = (1 : Fin 3) by rfl, hlayer0]
    simp only [id_eq, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single midIdx
      (fun b _ hb ↦ absurd (Fin.ext (by
        have := b.isLt; simp [A, reluMLPSpec] at this; dsimp [midIdx]; omega)) hb)
      (fun h ↦ absurd (Finset.mem_univ midIdx) h)]
    fin_cases t <;> simp [net, x₀, x₁] <;> norm_num
  have hfun_eq :
      (fun t : Fin 4 ↦ virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx) =
        net.stream 1 :=
    funext hpred
  have hmse : batchMSE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx)
      (net.stream 1) = 0 :=
    (batchMSE_eq_zero_iff (by decide : 0 < 4) _ _).mpr hfun_eq
  have hmae : sensorMAE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx)
      (net.stream 1) = 0 :=
    (sensorMAE_eq_zero_iff (by decide : 0 < 4) _ _).mpr hfun_eq
  have hnmae : sensorNMAE (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx)
      (net.stream 1) 10 = 0 := by
    rw [sensorNMAE_def, hmae, zero_div]
  have htss : 0 < Statistics.totalSumSquares (net.stream 1) := by
    rw [Statistics.totalSumSquares_pos_iff]
    refine ⟨0, 1, ?_⟩
    simp [net, x₁]
  have hr2 : sensorR2 (fun t ↦ virtualSensingPredict A θStar (fun _ ↦ net.stream 0 t) outIdx)
      (net.stream 1) = 1 :=
    (sensorR2_eq_one_iff htss).mpr hfun_eq
  have hadam :
      (adamTrainRollout paperAdamParams (fun _ _ _ ↦ (1 : ℝ)) 1
        (fun _ : Fin 1 ↦ (2 : ℝ))).params 0 < (2 : ℝ) := by
    have hadm := paperAdamParams_isAdmissible
    change (Optimization.adamStep paperAdamParams
      (Optimization.AdamState.init (fun _ : Fin 1 ↦ (2 : ℝ)))
      (fun _ ↦ (1 : ℝ))).params 0 < (2 : ℝ)
    rw [Optimization.adamStep_init_params paperAdamParams _ _ 0
      hadm.beta1_lt_one.ne hadm.beta2_lt_one.ne]
    simp only [abs_one]
    have hpos : 0 < paperAdamParams.lr / (1 + paperAdamParams.eps) :=
      div_pos hadm.lr_pos (by linarith [hadm.eps_pos])
    rw [← div_eq_mul_one_div]
    linarith
  exact ⟨net, inf, locs, X, lam, U, P, θStar, hInEnv, hX_col0, hOpt, heig, hmin0, hnot2,
    inferInstance, hmax_mi0, hnot_mi2, hpred, hmse, hmae, hnmae, hr2, hadam⟩

end Papers.arxiv_2605_08180
