module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Skifstad, Xinyue Annie Yang, Glen
   Chou, "Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal
   Control", arXiv:2604.19018 (v1), https://arxiv.org/abs/2604.19018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_19018.LtvLqrTracking
public import Papers.arxiv_2604_19018.TransformerDynamics

/-!
# Linear Feature Setpoint (LFS), Minimum-Norm Perturbation, and Activation-LQR (A-LQR)

Formalization of Sections 4.1–4.2 (`Method`: `Finding Targets via Linear Feature Setpoint (LFS)`
and `Reaching Setpoints via Activation-LQR (A-LQR)`), Section 6 / Appendix F (multi-concept
parallel steering), Section 8 (all-token `A-LQR+` steering), and Appendix A Theorem A.1 of
Julian Skifstad, Xinyue Annie Yang, and Glen Chou, *"Local Linearity of
LLMs Enables Activation Steering via Model-Based Linear Optimal Control"* (`arXiv:2604.19018v1`):

- **Contrastive feature directions**:
  empirical dataset mean activation `Papers.arxiv_2604_19018.datasetMeanActivation` and prompt
  rollout mean `Papers.arxiv_2604_19018.promptMeanActivation`, contrastive mean differences
  `Papers.arxiv_2604_19018.contrastiveVector` /
  `Papers.arxiv_2604_19018.datasetContrastiveVector` /
  `Papers.arxiv_2604_19018.promptContrastiveVector`, feature magnitude
  `Papers.arxiv_2604_19018.featureMagnitude` ($\mu_k = \|e_k\|_2$), and unit direction
  `Papers.arxiv_2604_19018.unitFeatureVector` ($v_k = e_k / \mu_k$).
- **Feature strength, deviation, and target activation**:
  `Papers.arxiv_2604_19018.featureStrength` ($\beta_k = v_k^\top z_k$),
  `Papers.arxiv_2604_19018.featureDeviation` ($\alpha_k = \beta_k^* - v_k^\top z_k$),
  `Papers.arxiv_2604_19018.minPerturbation` ($\alpha_k v_k$), and
  `Papers.arxiv_2604_19018.targetActivation` ($z_k' = z_k + \alpha_k v_k$).
- **Minimum-norm perturbation theorem** (Theorem 4.1 `\label{min_pert}` / Theorem A.1
  `\label{ap:min_pert}`):
  Pythagorean hyperplane decomposition
  `Papers.arxiv_2604_19018.norm_sq_eq_minPerturbation_add_orthog`,
  global minimum-norm optimality `Papers.arxiv_2604_19018.norm_minPerturbation_le` and
  `Papers.arxiv_2604_19018.isMinOn_norm_minPerturbation`, uniqueness
  `Papers.arxiv_2604_19018.eq_minPerturbation_iff` and
  `Papers.arxiv_2604_19018.unique_min_norm_perturbation`, and $\mathbb{R}^d$ specialization
  `Papers.arxiv_2604_19018.min_pert_euclidean`.
- **Linear Feature Setpoint (LFS) and Riccati-coupled Activation-LQR (A-LQR)**:
  layer-scaled setpoint `Papers.arxiv_2604_19018.lfsSetpoint` ($\beta_k^* = \lambda \mu_k$),
  setpoint tracking error `Papers.arxiv_2604_19018.lfsTrackingError`
  ($\delta z_k = z_k - z_k' = -\alpha_k v_k$), linearized transformer state matrix
  `Papers.arxiv_2604_19018.linearizedLayerMatrix` ($A_k = D\phi_k(\bar{z}_k)$ with $B_k = I$),
  Riccati-synthesized A-LQR gain `Papers.arxiv_2604_19018.alqrRiccatiGain`, closed-loop
  feedback laws `Papers.arxiv_2604_19018.alqrControl`,
  `Papers.arxiv_2604_19018.alqrMatrixControl`, `Papers.arxiv_2604_19018.alqrRiccatiControl`,
  linearized LTV tracking optimality `Papers.arxiv_2604_19018.alqrLtvTrackingCost_le` and
  `Papers.arxiv_2604_19018.alqrLtvDeviationCost_le`, Riccati bridge
  `Papers.arxiv_2604_19018.ltvOptimalControl_step_one_eq_alqrRiccatiControl`, multi-concept
  steering `Papers.arxiv_2604_19018.multiConceptAlqrControl`, and all-token `A-LQR+` steering
  wired into `steeredRollout` (`Papers.arxiv_2604_19018.alqrPlusControl`,
  `Papers.arxiv_2604_19018.alqrPlusRollout`,
  `Papers.arxiv_2604_19018.lastTokenEmbedding_alqrPlusRollout`).

## Main declarations

- `Papers.arxiv_2604_19018.datasetMeanActivation`,
  `Papers.arxiv_2604_19018.promptMeanActivation`,
  `Papers.arxiv_2604_19018.contrastiveVector`,
  `Papers.arxiv_2604_19018.datasetContrastiveVector`,
  `Papers.arxiv_2604_19018.promptContrastiveVector`,
  `Papers.arxiv_2604_19018.featureMagnitude`,
  `Papers.arxiv_2604_19018.unitFeatureVector`,
  `Papers.arxiv_2604_19018.norm_unitFeatureVector`,
  `Papers.arxiv_2604_19018.inner_unitFeatureVector_self`.
- `Papers.arxiv_2604_19018.featureStrength`,
  `Papers.arxiv_2604_19018.featureDeviation`,
  `Papers.arxiv_2604_19018.minPerturbation`,
  `Papers.arxiv_2604_19018.targetActivation`,
  `Papers.arxiv_2604_19018.featureStrength_targetActivation`.
- `Papers.arxiv_2604_19018.feasiblePerturbations`,
  `Papers.arxiv_2604_19018.norm_sq_eq_minPerturbation_add_orthog`,
  `Papers.arxiv_2604_19018.norm_minPerturbation_le`,
  `Papers.arxiv_2604_19018.norm_minPerturbation_lt_of_ne`,
  `Papers.arxiv_2604_19018.isMinOn_norm_minPerturbation`,
  `Papers.arxiv_2604_19018.eq_minPerturbation_iff`,
  `Papers.arxiv_2604_19018.unique_min_norm_perturbation`,
  `Papers.arxiv_2604_19018.min_pert_euclidean`.
- `Papers.arxiv_2604_19018.lfsSetpoint`,
  `Papers.arxiv_2604_19018.lfsSetpointFromVec`,
  `Papers.arxiv_2604_19018.lfsTrackingError`,
  `Papers.arxiv_2604_19018.lfsTrackingError_eq_neg_minPerturbation`,
  `Papers.arxiv_2604_19018.alqrControlWithNominal`,
  `Papers.arxiv_2604_19018.alqrControl`,
  `Papers.arxiv_2604_19018.alqrMatrixControl`,
  `Papers.arxiv_2604_19018.linearizedLayerMatrix`,
  `Papers.arxiv_2604_19018.alqrRiccatiMatrix`,
  `Papers.arxiv_2604_19018.alqrRiccatiGain`,
  `Papers.arxiv_2604_19018.alqrRiccatiControl`,
  `Papers.arxiv_2604_19018.alqrRiccatiRollout`,
  `Papers.arxiv_2604_19018.alqrLtvTrackingCost_le`,
  `Papers.arxiv_2604_19018.alqrLtvDeviationCost_le`,
  `Papers.arxiv_2604_19018.alqrLtvDeviationCost_eq_optimal_iff`,
  `Papers.arxiv_2604_19018.ltvOptimalControl_linearized_eq`,
  `Papers.arxiv_2604_19018.ltvOptimalControl_step_one_eq_alqrRiccatiControl`,
  `Papers.arxiv_2604_19018.ltvOptimalControl_eq_alqrRiccatiControl_of_eq`,
  `Papers.arxiv_2604_19018.multiConceptAlqrControl`,
  `Papers.arxiv_2604_19018.alqrPlusControl`,
  `Papers.arxiv_2604_19018.alqrPlusRollout`,
  `Papers.arxiv_2604_19018.lastTokenEmbedding_alqrPlusRollout`.

## Source correspondence

- `arxiv_version.tex`, Section 4.1, Section 4.2, Section 6 / Appendix F, Section 8, and Appendix A.

## Formalization Notes

None in Sections 4.1–4.2 or Theorem 4.1 / A.1.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2604_19018

/-! ### 1. Contrastive mean difference and unit feature vector -/

section ContrastiveFeatureDirections

variable {ι ι₁ ι₂ E : Type*}

/-- Contrastive mean-difference vector $e_k := z_{k,+} - z_{k,-}$ between representative and
contrastive mean activations at layer $k$ (Eq. `\eqref{mean_diff}`). -/
def contrastiveVector [Sub E] (zPos zNeg : E) : E :=
  zPos - zNeg

theorem contrastiveVector_def [Sub E] (zPos zNeg : E) :
    contrastiveVector zPos zNeg = zPos - zNeg := by rfl

@[simp, grind =]
lemma contrastiveVector_apply [Sub E] (zPos zNeg : E) :
    contrastiveVector zPos zNeg = zPos - zNeg := by rfl

/-- Feature vector magnitude $\mu_k := \|e_k\|_2$ (Eq. `\eqref{mean_diff_unit}`). -/
def featureMagnitude [Norm E] (e : E) : ℝ :=
  ‖e‖

theorem featureMagnitude_def [Norm E] (e : E) :
    featureMagnitude e = ‖e‖ := by rfl

@[grind =]
lemma featureMagnitude_apply [Norm E] (e : E) :
    featureMagnitude e = ‖e‖ := by rfl

lemma featureMagnitude_nonneg [SeminormedAddCommGroup E] (e : E) :
    0 ≤ featureMagnitude e :=
  norm_nonneg e

@[simp, grind =]
lemma featureMagnitude_pos_iff [NormedAddCommGroup E] {e : E} :
    0 < featureMagnitude e ↔ e ≠ 0 :=
  norm_pos_iff

section NormedSpace

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Empirical mean activation $z_{k,\pm} := \frac{1}{|\mathcal{D}_\pm|} \sum_{i \in \mathcal{D}_\pm}
z_k^{(i)}$ over a finite prompt dataset $\mathcal{D}_\pm$ (Eq. `\eqref{eq:means}`). -/
noncomputable def datasetMeanActivation (D : Finset ι) (z : ι → E) : E :=
  (D.card : ℝ)⁻¹ • ∑ i ∈ D, z i

theorem datasetMeanActivation_def (D : Finset ι) (z : ι → E) :
    datasetMeanActivation D z = (D.card : ℝ)⁻¹ • ∑ i ∈ D, z i := by rfl

@[simp, grind =]
lemma datasetMeanActivation_empty (z : ι → E) :
    datasetMeanActivation (∅ : Finset ι) z = 0 := by
  simp [datasetMeanActivation]

@[simp, grind =]
lemma datasetMeanActivation_singleton (i : ι) (z : ι → E) :
    datasetMeanActivation ({i} : Finset ι) z = z i := by
  simp [datasetMeanActivation]

/-- Prompt-rollout empirical mean activation $z_{k,\pm}$ obtained by running the unsteered
decoder layer rollout `unsteeredRollout ϕ (embed p) k` across every prompt $p \in \mathcal{D}_\pm$
(Section 4.1, lines 212–216, `\eqref{eq:means}`). -/
noncomputable def promptMeanActivation {Prompt : Type*} (D : Finset Prompt)
    (embed : Prompt → E) (ϕ : ℕ → E → E) (k : ℕ) : E :=
  datasetMeanActivation D (fun p ↦ unsteeredRollout ϕ (embed p) k)

theorem promptMeanActivation_def {Prompt : Type*} (D : Finset Prompt)
    (embed : Prompt → E) (ϕ : ℕ → E → E) (k : ℕ) :
    promptMeanActivation D embed ϕ k =
      datasetMeanActivation D (fun p ↦ unsteeredRollout ϕ (embed p) k) := by rfl

@[simp, grind =]
lemma promptMeanActivation_zero {Prompt : Type*} (D : Finset Prompt)
    (embed : Prompt → E) (ϕ : ℕ → E → E) :
    promptMeanActivation D embed ϕ 0 = datasetMeanActivation D embed := by
  simp [promptMeanActivation_def]

/-- Contrastive mean-difference vector $e_k := z_{k,+} - z_{k,-}$ computed directly from activation
datasets $\mathcal{D}_+$ and $\mathcal{D}_-$ (Eq. `\eqref{mean_diff}`). -/
noncomputable def datasetContrastiveVector (DPos : Finset ι₁) (zPos : ι₁ → E)
    (DNeg : Finset ι₂) (zNeg : ι₂ → E) : E :=
  contrastiveVector (datasetMeanActivation DPos zPos) (datasetMeanActivation DNeg zNeg)

theorem datasetContrastiveVector_def (DPos : Finset ι₁) (zPos : ι₁ → E)
    (DNeg : Finset ι₂) (zNeg : ι₂ → E) :
    datasetContrastiveVector DPos zPos DNeg zNeg =
      datasetMeanActivation DPos zPos - datasetMeanActivation DNeg zNeg := by rfl

/-- Contrastive mean-difference vector $e_k := z_{k,+} - z_{k,-}$ computed from unsteered decoder
forward passes over prompt datasets $\mathcal{D}_+$ and $\mathcal{D}_-$ (Eqs. `\eqref{eq:means}`
and `\eqref{mean_diff}`). -/
noncomputable def promptContrastiveVector {Prompt : Type*} (DPos : Finset Prompt)
    (DNeg : Finset Prompt) (embed : Prompt → E) (ϕ : ℕ → E → E) (k : ℕ) : E :=
  contrastiveVector (promptMeanActivation DPos embed ϕ k)
    (promptMeanActivation DNeg embed ϕ k)

theorem promptContrastiveVector_def {Prompt : Type*} (DPos : Finset Prompt)
    (DNeg : Finset Prompt) (embed : Prompt → E) (ϕ : ℕ → E → E) (k : ℕ) :
    promptContrastiveVector DPos DNeg embed ϕ k =
      promptMeanActivation DPos embed ϕ k - promptMeanActivation DNeg embed ϕ k := by rfl

/-- Unit feature direction $v_k := e_k / \mu_k = \|e_k\|_2^{-1} e_k$ (Eq.
`\eqref{mean_diff_unit}`). -/
noncomputable def unitFeatureVector (e : E) : E :=
  (featureMagnitude e)⁻¹ • e

theorem unitFeatureVector_def (e : E) :
    unitFeatureVector e = ‖e‖⁻¹ • e := by rfl

@[simp, grind =]
lemma unitFeatureVector_zero : unitFeatureVector (0 : E) = 0 := by
  simp [unitFeatureVector_def]

/-- Whenever the contrastive difference $e_k = z_{k,+} - z_{k,-}$ is nonzero, the unit feature
vector $v_k = e_k / \mu_k$ has unit norm $\|v_k\|_2 = 1$ (Eq. `\eqref{mean_diff_unit}`). -/
@[simp, grind =]
theorem norm_unitFeatureVector {e : E} (he : e ≠ 0) :
    ‖unitFeatureVector e‖ = 1 := by
  rw [unitFeatureVector_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]

/-- Rescaling the unit feature vector $v_k$ by $\mu_k = \|e_k\|_2$ recovers $e_k$. -/
@[simp, grind =]
theorem featureMagnitude_smul_unitFeatureVector (e : E) :
    featureMagnitude e • unitFeatureVector e = e := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  · rw [unitFeatureVector_def, featureMagnitude_def, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr he), one_smul]

end NormedSpace

/-- Whenever $e_k \neq 0$, the unit feature vector $v_k = e_k / \mu_k$ satisfies
$v_k^\top v_k = \langle v_k, v_k \rangle = 1$ (Section 4.1, line 237). -/
@[grind =]
theorem inner_unitFeatureVector_self [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : e ≠ 0) :
    ⟪unitFeatureVector e, unitFeatureVector e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitFeatureVector he, one_pow]

end ContrastiveFeatureDirections

/-! ### 2. Feature strength, deviation, and target state -/

section FeatureStrengthAndTarget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Semantic feature strength $\beta_k := v_k^\top z_k = \langle v_k, z_k \rangle$ of a latent
activation $z_k$ along feature direction $v_k$ (Section 4.1, Eq. (8)). -/
def featureStrength (v z : E) : ℝ :=
  ⟪v, z⟫

theorem featureStrength_def (v z : E) :
    featureStrength v z = ⟪v, z⟫ := by rfl

@[grind =]
lemma featureStrength_apply (v z : E) :
    featureStrength v z = ⟪v, z⟫ := by rfl

@[simp, grind =]
lemma featureStrength_add (v z x : E) :
    featureStrength v (z + x) = featureStrength v z + featureStrength v x :=
  inner_add_right v z x

@[simp, grind =]
lemma featureStrength_smul (v : E) (c : ℝ) (z : E) :
    featureStrength v (c • z) = c * featureStrength v z :=
  inner_smul_right v z c

/-- On `EuclideanSpace ℝ n`, `featureStrength v z` coincides with the standard matrix dot
product $v^\top z = v \cdot z$. -/
theorem featureStrength_euclidean_eq_dotProduct {n : Type*} [Fintype n]
    (v z : EuclideanSpace ℝ n) :
    featureStrength v z = v.ofLp ⬝ᵥ z.ofLp := by
  rw [featureStrength_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

/-- Deviation $\alpha_k := \beta_k^* - v_k^\top z_k = \beta_k^* - \beta_k$ of the current feature
strength from the desired target feature strength $\beta_k^*$ (Eq. `\eqref{alpha}`). -/
def featureDeviation (v : E) (βStar : ℝ) (z : E) : ℝ :=
  βStar - featureStrength v z

theorem featureDeviation_def (v : E) (βStar : ℝ) (z : E) :
    featureDeviation v βStar z = βStar - ⟪v, z⟫ := by rfl

@[simp, grind =]
lemma featureDeviation_add_featureStrength (v : E) (βStar : ℝ) (z : E) :
    featureDeviation v βStar z + featureStrength v z = βStar :=
  sub_add_cancel βStar (featureStrength v z)

/-- The minimum-norm perturbation $\alpha_k v_k = (\beta_k^* - v_k^\top z_k) v_k$ along the feature
direction $v_k$ (Eqs. `\eqref{eq:target}` and `\eqref{eq:unique}`). -/
def minPerturbation (v : E) (βStar : ℝ) (z : E) : E :=
  featureDeviation v βStar z • v

theorem minPerturbation_def (v : E) (βStar : ℝ) (z : E) :
    minPerturbation v βStar z = (βStar - ⟪v, z⟫) • v := by rfl

/-- Norm of the minimum perturbation $\alpha_k v_k$ when $\|v_k\|_2 = 1$:
$\|\alpha_k v_k\|_2 = |\alpha_k|$. -/
@[simp, grind =]
theorem norm_minPerturbation {v : E} (hv : ‖v‖ = 1) (βStar : ℝ) (z : E) :
    ‖minPerturbation v βStar z‖ = |featureDeviation v βStar z| := by
  rw [minPerturbation_def, norm_smul, Real.norm_eq_abs, hv, mul_one, ← featureDeviation_def]

/-- Target activation state $z_k' := z_k + \alpha_k v_k$ having feature strength $\beta_k^*$
(Eq. `\eqref{eq:target}`). -/
def targetActivation (v : E) (βStar : ℝ) (z : E) : E :=
  z + minPerturbation v βStar z

theorem targetActivation_def (v : E) (βStar : ℝ) (z : E) :
    targetActivation v βStar z = z + featureDeviation v βStar z • v := by rfl

/-- When $v_k$ is a unit vector ($\|v_k\|_2 = 1$, hence $v_k^\top v_k = 1$), the target state
$z_k' = z_k + \alpha_k v_k$ has exact feature strength $v_k^\top (z_k + \alpha_k v_k) = \beta_k^*$
(Section 4.1, line 238). -/
@[simp, grind =]
theorem featureStrength_targetActivation {v : E} (hv : ‖v‖ = 1) (βStar : ℝ) (z : E) :
    featureStrength v (targetActivation v βStar z) = βStar := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [targetActivation_def, featureStrength_add, featureStrength_smul, featureStrength_def,
    featureStrength_def, hvv, mul_one, featureDeviation_def, add_sub_cancel]

/-- At the target activation $z_k' = z_k + \alpha_k v_k$, the remaining feature strength deviation
vanishes. -/
@[simp, grind =]
theorem featureDeviation_targetActivation {v : E} (hv : ‖v‖ = 1) (βStar : ℝ) (z : E) :
    featureDeviation v βStar (targetActivation v βStar z) = 0 := by
  rw [featureDeviation_def, ← featureStrength_def, featureStrength_targetActivation hv, sub_self]

/-! ### 3. Minimum-norm perturbation theorem -/

/-- The affine hyperplane $\mathcal{H} := \{x \in E : v_k^\top (z_k + x) = \beta_k^*\}$ of feasible
perturbations achieving target feature strength $\beta_k^*$ (Eqs. `\eqref{eq:unique}` and
`\eqref{eq:app_unique}`). -/
def feasiblePerturbations (v : E) (βStar : ℝ) (z : E) : Set E :=
  {x : E | featureStrength v (z + x) = βStar}

theorem feasiblePerturbations_def (v : E) (βStar : ℝ) (z : E) :
    feasiblePerturbations v βStar z = {x : E | featureStrength v (z + x) = βStar} := by rfl

/-- A perturbation $x$ lies in the feasible hyperplane $\mathcal{H}$ if and only if
$v_k^\top x = \beta_k^* - v_k^\top z_k = \alpha_k$ (Appendix A, proof of Theorem A.1, line 878). -/
@[simp, grind =]
theorem mem_feasiblePerturbations_iff {v : E} {βStar : ℝ} {z x : E} :
    x ∈ feasiblePerturbations v βStar z ↔ ⟪v, x⟫ = featureDeviation v βStar z := by
  rw [feasiblePerturbations_def, Set.mem_ofPred_eq, featureStrength_add, featureStrength_def,
    featureStrength_def, featureDeviation_def, add_comm ⟪v, z⟫ ⟪v, x⟫, eq_sub_iff_add_eq]

/-- When $\|v_k\|_2 = 1$, $\alpha_k v_k$ belongs to the feasible hyperplane $\mathcal{H}$. -/
theorem minPerturbation_mem_feasiblePerturbations {v : E} (hv : ‖v‖ = 1) (βStar : ℝ) (z : E) :
    minPerturbation v βStar z ∈ feasiblePerturbations v βStar z := by
  rw [feasiblePerturbations_def, Set.mem_ofPred_eq, ← targetActivation,
    featureStrength_targetActivation hv]

/-- For any feasible perturbation $x \in \mathcal{H}$ and unit vector $v_k$, the orthogonal
component $x_\perp := x - \alpha_k v_k$ is orthogonal to $v_k$: $v_k^\top (x - \alpha_k v_k) = 0$
(Appendix A, proof of Theorem A.1, lines 879–880). -/
theorem inner_sub_minPerturbation_eq_zero {v : E} (hv : ‖v‖ = 1) {βStar : ℝ} {z x : E}
    (hx : x ∈ feasiblePerturbations v βStar z) :
    ⟪v, x - minPerturbation v βStar z⟫ = 0 := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [inner_sub_right, mem_feasiblePerturbations_iff.mp hx, minPerturbation_def, inner_smul_right,
    hvv, mul_one, ← featureDeviation_def, sub_self]

/-- **Pythagorean norm decomposition on the feasible hyperplane $\mathcal{H}$** (Appendix A, proof
of Theorem A.1, lines 879–881): for every feasible perturbation $x \in \mathcal{H}$ and unit
feature direction $v_k$, $\|x\|_2^2 = \|\alpha_k v_k\|_2^2 + \|x - \alpha_k v_k\|_2^2$. -/
theorem norm_sq_eq_minPerturbation_add_orthog {v : E} (hv : ‖v‖ = 1) {βStar : ℝ} {z x : E}
    (hx : x ∈ feasiblePerturbations v βStar z) :
    ‖x‖ ^ 2 = ‖minPerturbation v βStar z‖ ^ 2 + ‖x - minPerturbation v βStar z‖ ^ 2 := by
  have horth : ⟪minPerturbation v βStar z, x - minPerturbation v βStar z⟫ = 0 := by
    nth_rw 1 [minPerturbation_def]
    rw [← featureDeviation_def, real_inner_smul_left,
      inner_sub_minPerturbation_eq_zero hv hx, mul_zero]
  have hadd : minPerturbation v βStar z + (x - minPerturbation v βStar z) = x :=
    add_sub_cancel (minPerturbation v βStar z) x
  have hpyth := norm_add_sq_real (minPerturbation v βStar z) (x - minPerturbation v βStar z)
  rw [hadd, horth, mul_zero, add_zero] at hpyth
  linarith

/-- **Theorem 4.1 / A.1 (Minimum-norm lower bound)**:
for every perturbation $x$ such that $z_k + x$ has feature strength $\beta_k^*$,
$\|\alpha_k v_k\|_2 \le \|x\|_2$. -/
theorem norm_minPerturbation_le {v : E} (hv : ‖v‖ = 1) {βStar : ℝ} {z x : E}
    (hx : x ∈ feasiblePerturbations v βStar z) :
    ‖minPerturbation v βStar z‖ ≤ ‖x‖ := by
  have hsq : ‖minPerturbation v βStar z‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_minPerturbation_add_orthog hv hx]
    exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (minPerturbation v βStar z), norm_nonneg x]

/-- **Theorem 4.1 / A.1 (Strict minimum-norm inequality)**: for every
feasible perturbation $x \in \mathcal{H}$ with $x \neq \alpha_k v_k$,
$\|\alpha_k v_k\|_2 < \|x\|_2$. -/
theorem norm_minPerturbation_lt_of_ne {v : E} (hv : ‖v‖ = 1) {βStar : ℝ} {z x : E}
    (hx : x ∈ feasiblePerturbations v βStar z) (hne : x ≠ minPerturbation v βStar z) :
    ‖minPerturbation v βStar z‖ < ‖x‖ := by
  have hpos : 0 < ‖x - minPerturbation v βStar z‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hsq : ‖minPerturbation v βStar z‖ ^ 2 < ‖x‖ ^ 2 := by
    rw [norm_sq_eq_minPerturbation_add_orthog hv hx]
    linarith
  nlinarith [norm_nonneg (minPerturbation v βStar z), norm_nonneg x]

/-- `minPerturbation v βStar z` minimizes the norm functional `x ↦ ‖x‖` on the feasible hyperplane
`feasiblePerturbations v βStar z` (`IsMinOn`). -/
theorem isMinOn_norm_minPerturbation {v : E} (hv : ‖v‖ = 1) (βStar : ℝ) (z : E) :
    IsMinOn norm (feasiblePerturbations v βStar z) (minPerturbation v βStar z) :=
  fun _ hx ↦ norm_minPerturbation_le hv hx

/-- **Theorem 4.1 / A.1 (Uniqueness of minimum-norm perturbation)**: a perturbation $x \in E$
achieves feature strength
$v_k^\top (z_k + x) = \beta_k^*$ with $\|x\|_2 \le \|\alpha_k v_k\|_2$ if and only if
$x = \alpha_k v_k$. -/
theorem eq_minPerturbation_iff {v : E} (hv : ‖v‖ = 1) (βStar : ℝ) (z x : E) :
    (x ∈ feasiblePerturbations v βStar z ∧ ‖x‖ ≤ ‖minPerturbation v βStar z‖) ↔
      x = minPerturbation v βStar z := by
  refine ⟨fun ⟨hx, hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact not_lt_of_ge hle (norm_minPerturbation_lt_of_ne hv hx hne)
  · subst h
    exact ⟨minPerturbation_mem_feasiblePerturbations hv βStar z, le_rfl⟩

/-- **Theorem 4.1 / A.1**: $\alpha_k v_k$ is the
unique minimizer of $\|x\|_2$ over all $x \in E$ satisfying $v_k^\top (z_k + x) = \beta_k^*$. -/
theorem unique_min_norm_perturbation {v : E} (hv : ‖v‖ = 1) (βStar : ℝ) (z x : E) :
    (x ∈ feasiblePerturbations v βStar z ∧
        ∀ y ∈ feasiblePerturbations v βStar z, ‖x‖ ≤ ‖y‖) ↔
      x = minPerturbation v βStar z := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (eq_minPerturbation_iff hv βStar z x).mp
      ⟨hx, hmin _ (minPerturbation_mem_feasiblePerturbations hv βStar z)⟩
  · subst h
    exact ⟨minPerturbation_mem_feasiblePerturbations hv βStar z,
      fun _ hy ↦ norm_minPerturbation_le hv hy⟩

/-- **Euclidean $\mathbb{R}^d$ formulation of Theorem 4.1 and Theorem A.1**: for any unit vector
$v_k \in \mathbb{R}^d$, activation $z_k \in
\mathbb{R}^d$, and target feature strength $\beta_k^* \in \mathbb{R}$ with
$\alpha_k = \beta_k^* - v_k^\top z_k$, $\alpha_k v_k$ is the unique minimum-norm vector
$x \in \mathbb{R}^d$ satisfying $v_k^\top (z_k + x) = \beta_k^*$. -/
theorem min_pert_euclidean {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (βStar : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    (v.ofLp ⬝ᵥ (z + x).ofLp = βStar ∧
        ∀ y : EuclideanSpace ℝ (Fin d), v.ofLp ⬝ᵥ (z + y).ofLp = βStar → ‖x‖ ≤ ‖y‖) ↔
      x = (βStar - v.ofLp ⬝ᵥ z.ofLp) • v := by
  have hmem : ∀ w : EuclideanSpace ℝ (Fin d),
      v.ofLp ⬝ᵥ (z + w).ofLp = βStar ↔ w ∈ feasiblePerturbations v βStar z := fun w ↦ by
    rw [feasiblePerturbations_def, Set.mem_ofPred_eq, featureStrength_euclidean_eq_dotProduct]
  simp_rw [hmem]
  rw [unique_min_norm_perturbation hv βStar z x, minPerturbation_def, ← featureStrength_def,
    featureStrength_euclidean_eq_dotProduct]

end FeatureStrengthAndTarget

/-! ### 4. Linear Feature Setpoint and Activation-LQR -/

section LFSAndALQR

variable {E : Type*}

/-- The **Linear Feature Setpoint (LFS)** $\beta_k^* := \lambda \mu_k$ scaling the feature-strength
hyperparameter $\lambda \in \mathbb{R}$ by the layer-$k$ contrastive feature magnitude $\mu_k$
(Eq. `\eqref{eq:lfs}`). -/
def lfsSetpoint (lam μ : ℝ) : ℝ :=
  lam * μ

theorem lfsSetpoint_def (lam μ : ℝ) :
    lfsSetpoint lam μ = lam * μ := by rfl

@[simp, grind =]
lemma lfsSetpoint_apply (lam μ : ℝ) :
    lfsSetpoint lam μ = lam * μ := by rfl

/-- Linear Feature Setpoint $\beta_k^* = \lambda \|e_k\|_2$ computed directly from the contrastive
difference vector $e_k$ (Eqs. `\eqref{mean_diff_unit}` and `\eqref{eq:lfs}`). -/
def lfsSetpointFromVec [Norm E] (lam : ℝ) (e : E) : ℝ :=
  lfsSetpoint lam (featureMagnitude e)

theorem lfsSetpointFromVec_def [Norm E] (lam : ℝ) (e : E) :
    lfsSetpointFromVec lam e = lam * ‖e‖ := by rfl

section NormedALQR

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Setpoint tracking error $\delta z_k := z_k - z_k'$ between the current activation $z_k$ and the
LFS target activation $z_k' = z_k + \alpha_k v_k$ (Eq. `\eqref{lfs_delta}`). -/
def lfsTrackingError (v : E) (βStar : ℝ) (z : E) : E :=
  z - targetActivation v βStar z

theorem lfsTrackingError_def (v : E) (βStar : ℝ) (z : E) :
    lfsTrackingError v βStar z = z - targetActivation v βStar z := by rfl

/-- **Eq. `\eqref{lfs_delta}`**: the LFS setpoint tracking error satisfies
$\delta z_k = z_k - z_k' = -\alpha_k v_k$. -/
@[simp, grind =]
theorem lfsTrackingError_eq_neg_minPerturbation (v : E) (βStar : ℝ) (z : E) :
    lfsTrackingError v βStar z = -(featureDeviation v βStar z • v) := by
  rw [lfsTrackingError_def, targetActivation_def, sub_add_cancel_left]

/-- Closed-loop Activation-LQR (A-LQR) steering intervention
$u_k^* := \bar{u}_k - K_k \delta z_k$ with general nominal control $\bar{u}_k$ and gain operator
$K_k \colon E \toₗ[\mathbb{R}] E$ tracking the LFS deviation $\delta z_k = z_k - z_k'$
(Eq. `\eqref{eq:alqr}`). -/
def alqrControlWithNominal (uBar : E) (K : E →ₗ[ℝ] E) (v : E) (βStar : ℝ) (z : E) : E :=
  uBar - K (lfsTrackingError v βStar z)

theorem alqrControlWithNominal_def (uBar : E) (K : E →ₗ[ℝ] E) (v : E) (βStar : ℝ) (z : E) :
    alqrControlWithNominal uBar K v βStar z = uBar - K (lfsTrackingError v βStar z) := by rfl

/-- **Eq. (13a)**:
$u_k^* := \bar{u}_k - K_k \delta z_k = \bar{u}_k + K_k (\alpha_k v_k)$. -/
theorem alqrControlWithNominal_eq_add_smul (uBar : E) (K : E →ₗ[ℝ] E) (v : E) (βStar : ℝ)
    (z : E) :
    alqrControlWithNominal uBar K v βStar z =
      uBar + K (featureDeviation v βStar z • v) := by
  rw [alqrControlWithNominal_def, lfsTrackingError_eq_neg_minPerturbation, map_neg, sub_neg_eq_add]

/-- Closed-loop **Activation-LQR (A-LQR)** feedback policy $u_k^* = -K_k \delta z_k$ with nominal
control $\bar{u}_k = 0$ (Section 4.2, Eq. `\eqref{eq:alqr}`). -/
def alqrControl (K : E →ₗ[ℝ] E) (v : E) (βStar : ℝ) (z : E) : E :=
  alqrControlWithNominal 0 K v βStar z

theorem alqrControl_def (K : E →ₗ[ℝ] E) (v : E) (βStar : ℝ) (z : E) :
    alqrControl K v βStar z = alqrControlWithNominal 0 K v βStar z := by rfl

/-- **Eq. (13b)**: with $\bar{u}_k = 0$, the A-LQR closed-loop steering control
simplifies to $u_k^* = (\beta_k^* - v_k^\top z_k) K_k v_k$. -/
@[simp, grind =]
theorem alqrControl_eq_smul (K : E →ₗ[ℝ] E) (v : E) (βStar : ℝ) (z : E) :
    alqrControl K v βStar z = (βStar - ⟪v, z⟫) • K v := by
  rw [alqrControl_def, alqrControlWithNominal_eq_add_smul, zero_add, map_smul,
    featureDeviation_def]

/-- When the activation $z_k$ already has the target feature strength $v_k^\top z_k = \beta_k^*$,
the A-LQR intervention vanishes ($u_k^* = 0$). -/
@[grind =]
theorem alqrControl_eq_zero_of_featureStrength_eq (K : E →ₗ[ℝ] E) {v : E} {βStar : ℝ} {z : E}
    (h : featureStrength v z = βStar) :
    alqrControl K v βStar z = 0 := by
  rw [alqrControl_eq_smul, ← featureStrength_def, h, sub_self, zero_smul]

/-- Matrix realization of the A-LQR feedback law $u_k^* = (\beta_k^* - v_k^\top z_k) K_k v_k$ on
`EuclideanSpace ℝ n` for a gain matrix $K_k \in \mathbb{R}^{n \times n}$ (Eq. `\eqref{eq:alqr}`). -/
noncomputable def alqrMatrixControl {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (v : EuclideanSpace ℝ n) (βStar : ℝ) (z : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  alqrControl (Matrix.toEuclideanLin K) v βStar z

theorem alqrMatrixControl_def {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (v : EuclideanSpace ℝ n) (βStar : ℝ) (z : EuclideanSpace ℝ n) :
    alqrMatrixControl K v βStar z =
      (βStar - ⟪v, z⟫) • Matrix.toEuclideanLin K v := by
  simp [alqrMatrixControl]

/-- Coordinate representation of `alqrMatrixControl`:
$(u_k^*)_{\mathrm{ofLp}} = (\beta_k^* - v_k^\top z_k) (K_k v_k)$. -/
theorem ofLp_alqrMatrixControl {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (v : EuclideanSpace ℝ n) (βStar : ℝ) (z : EuclideanSpace ℝ n) :
    (alqrMatrixControl K v βStar z).ofLp =
      (βStar - v.ofLp ⬝ᵥ z.ofLp) • (K *ᵥ v.ofLp) := by
  rw [alqrMatrixControl_def, ← featureStrength_def, featureStrength_euclidean_eq_dotProduct]
  rfl

/-! ### 5. Riccati-coupled A-LQR on linearized transformer dynamics -/

section RiccatiALQR

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Linearized transformer state matrix $A_k := (\partial \phi_k / \partial z)|_{\bar{z}_k}$
extracted from the Fréchet derivative of layer $\phi_k$ around the nominal trajectory $\bar{z}_k$
(Eq. `\eqref{eq:linearized_llm}`). Together with $B_k := I$ (`1 : Matrix n n ℝ`), this defines the
LTV system `\eqref{linear_tf}` from `steeredStep`. -/
noncomputable def linearizedLayerMatrix
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (k : ℕ) : Matrix n n ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ (ϕ k) (zBar k)).toLinearMap

theorem linearizedLayerMatrix_def
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (k : ℕ) :
    linearizedLayerMatrix ϕ zBar k =
      Matrix.toEuclideanLin.symm (fderiv ℝ (ϕ k) (zBar k)).toLinearMap := by rfl

/-- Applying the linearized matrix $A_k$ recovers the Fréchet Jacobian $D\phi_k(\bar{z}_k)$. -/
@[simp, grind =]
theorem toEuclideanLin_linearizedLayerMatrix
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (k : ℕ) :
    (linearizedLayerMatrix ϕ zBar k).toEuclideanLin =
      (fderiv ℝ (ϕ k) (zBar k)).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem linearizedLayerMatrix_mulVec
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (k : ℕ) (δz : EuclideanSpace ℝ n) :
    linearizedLayerMatrix ϕ zBar k *ᵥ δz.ofLp = (fderiv ℝ (ϕ k) (zBar k) δz).ofLp := by
  have h : (linearizedLayerMatrix ϕ zBar k).toEuclideanLin δz = fderiv ℝ (ϕ k) (zBar k) δz := by
    rw [toEuclideanLin_linearizedLayerMatrix]
    rfl
  rw [← h]
  rfl

/-- Backward Riccati matrices $S_k$ for the linearized transformer LTV system with
$A_k = D\phi_k(\bar{z}_k)$ and $B_k = I$ (`1 : Matrix n n ℝ`, Eq. `\eqref{ricatti}`). -/
noncomputable def alqrRiccatiMatrix
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T k : ℕ) : Matrix n n ℝ :=
  ltvRiccatiMatrix (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R T k

theorem alqrRiccatiMatrix_def
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T k : ℕ) :
    alqrRiccatiMatrix ϕ zBar Q R T k =
      ltvRiccatiMatrix (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R T k := by rfl

/-- Riccati-synthesized **Activation-LQR (A-LQR)** feedback gain matrix
$K_k := (S_{k+1} + R_k)^{-1} S_{k+1} A_k$ obtained by solving the backward Riccati recursion
`\eqref{ricatti}` on the linearized transformer dynamics $A_k = D\phi_k(\bar{z}_k)$, $B_k = I$
(Section 4.2, Eqs. `\eqref{linear_tf}`–`\eqref{eq:alqr}`). -/
noncomputable def alqrRiccatiGain
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T k : ℕ) : Matrix n n ℝ :=
  ltvGain (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R T k

theorem alqrRiccatiGain_def
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T k : ℕ) :
    alqrRiccatiGain ϕ zBar Q R T k =
      ltvGain (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R T k := by rfl

/-- Closed-loop Riccati-coupled **A-LQR** steering intervention
$u_k^* = (\beta_k^* - v_k^\top z_k) K_k v_k$ using the Riccati gain `alqrRiccatiGain`
(Eq. `\eqref{eq:alqr}`). -/
noncomputable def alqrRiccatiControl
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T k : ℕ)
    (v : EuclideanSpace ℝ n) (βStar : ℝ) (z : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  alqrMatrixControl (alqrRiccatiGain ϕ zBar Q R T k) v βStar z

theorem alqrRiccatiControl_def
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T k : ℕ)
    (v : EuclideanSpace ℝ n) (βStar : ℝ) (z : EuclideanSpace ℝ n) :
    alqrRiccatiControl ϕ zBar Q R T k v βStar z =
      alqrMatrixControl (alqrRiccatiGain ϕ zBar Q R T k) v βStar z := by rfl

/-- **Eq. (13a)–(13b) Riccati feedback bridge**: `alqrRiccatiControl` coincides in coordinates with
the LTV affine tracking formula $\bar{u}_k - K_k \delta z_k$ (with $\bar{u}_k = 0$) evaluated at
the LFS tracking error $\delta z_k = z_k - z_k' = -\alpha_k v_k$. -/
theorem ofLp_alqrRiccatiControl_eq_neg_gain_mulVec
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T k : ℕ)
    (v : EuclideanSpace ℝ n) (βStar : ℝ) (z : EuclideanSpace ℝ n) :
    (alqrRiccatiControl ϕ zBar Q R T k v βStar z).ofLp =
      -(alqrRiccatiGain ϕ zBar Q R T k *ᵥ (lfsTrackingError v βStar z).ofLp) := by
  rw [alqrRiccatiControl_def, ofLp_alqrMatrixControl, lfsTrackingError_eq_neg_minPerturbation]
  change (βStar - v.ofLp ⬝ᵥ z.ofLp) • (alqrRiccatiGain ϕ zBar Q R T k *ᵥ v.ofLp) =
    -(alqrRiccatiGain ϕ zBar Q R T k *ᵥ (-((βStar - ⟪v, z⟫) • v)).ofLp)
  rw [← featureStrength_def, featureStrength_euclidean_eq_dotProduct]
  change _ = -(alqrRiccatiGain ϕ zBar Q R T k *ᵥ -((βStar - v.ofLp ⬝ᵥ z.ofLp) • v.ofLp))
  rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_smul]

/-- **Rank-1 LFS alignment equivalence**: when $z_k - \bar{z}_k = \delta z_k = -\alpha_k v_k$ (for
example, along the LFS perturbation direction from nominal state $\bar{z}_k = z_{k,+}$ with
$\bar{u}_k = 0$), the closed-loop Riccati tracking control $\bar{u}_k - K_k (z_k - \bar{z}_k)$
equals `alqrRiccatiControl`. -/
theorem alqrRiccatiControl_eq_tracking_feedback
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T k : ℕ)
    (v : EuclideanSpace ℝ n) (βStar : ℝ) (z : EuclideanSpace ℝ n)
    (halign : z - zBar k = lfsTrackingError v βStar z) :
    (alqrRiccatiControl ϕ zBar Q R T k v βStar z).ofLp =
      (0 : n → ℝ) - alqrRiccatiGain ϕ zBar Q R T k *ᵥ (z.ofLp - (zBar k).ofLp) := by
  rw [zero_sub, ofLp_alqrRiccatiControl_eq_neg_gain_mulVec, ← halign]
  rfl

/-- Closed-loop nonlinear transformer rollout under the Riccati-synthesized **A-LQR** policy
`alqrRiccatiControl` (`\eqref{steered_model}` and `\eqref{eq:alqr}`). -/
noncomputable def alqrRiccatiRollout
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T : ℕ)
    (v : ℕ → EuclideanSpace ℝ n) (βStar : ℕ → ℝ) (z₀ : EuclideanSpace ℝ n) :
    ℕ → EuclideanSpace ℝ n :=
  steeredRollout ϕ (fun k z ↦ alqrRiccatiControl ϕ zBar Q R T k (v k) (βStar k) z) z₀

theorem alqrRiccatiRollout_def
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) (T : ℕ)
    (v : ℕ → EuclideanSpace ℝ n) (βStar : ℕ → ℝ) (z₀ : EuclideanSpace ℝ n) :
    alqrRiccatiRollout ϕ zBar Q R T v βStar z₀ =
      steeredRollout ϕ (fun k z ↦ alqrRiccatiControl ϕ zBar Q R T k (v k) (βStar k) z) z₀ := by
  rfl

/-- **Global LTV optimality of the linearized A-LQR Riccati controller**: over $k \in \{1,
\dots, T-1\}$ for the linearized transformer dynamics
$A_k = D\phi_k(\bar{z}_k)$ and $B_k = I$ with $\bar{u}_k = 0$ and nominal dynamics
$\bar{z}_{k+1} = A_k \bar{z}_k$, the Riccati feedback controller `ltvTrackingControl` using gains
`alqrRiccatiGain` minimizes `ltvTrackingCost`. -/
theorem alqrLtvTrackingCost_le
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) {Q R : ℕ → Matrix n n ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hQ : ∀ i, 1 ≤ i → i ≤ T → (Q i).PosSemidef)
    (hR : ∀ i, 1 ≤ i → i < T → (R i).PosDef)
    (hnom : ∀ k, 1 ≤ k → k < T →
      (zBar (k + 1)).ofLp = linearizedLayerMatrix ϕ zBar k *ᵥ (zBar k).ofLp)
    (z₁ : EuclideanSpace ℝ n) (u : ℕ → n → ℝ) :
    let A := linearizedLayerMatrix ϕ zBar
    let B := fun _ : ℕ ↦ (1 : Matrix n n ℝ)
    let zB := fun k ↦ (zBar k).ofLp
    let uB := fun _ : ℕ ↦ (0 : n → ℝ)
    ltvTrackingCost A B Q R zB uB 1 T z₁.ofLp
        (ltvTrackingControl A B Q R zB uB 1 T z₁.ofLp) ≤
      ltvTrackingCost A B Q R zB uB 1 T z₁.ofLp u := by
  refine ltvTrackingCost_oneIndexed_ltvTrackingControl_le _ _ _ _ hT hQ hR (fun k hk1 hkT ↦ ?_)
    z₁.ofLp u
  rw [hnom k hk1 hkT, Matrix.one_mulVec, add_zero]

/-- **Uniqueness of the linearized A-LQR Riccati controller**: `ltvTrackingControl` with gain
`alqrRiccatiGain` is the unique minimizer of the linearized transformer tracking objective on
$k \in \{1, \dots, T-1\}$. -/
theorem alqrLtvTrackingCost_eq_optimal_iff
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) {Q R : ℕ → Matrix n n ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hQ : ∀ i, 1 ≤ i → i ≤ T → (Q i).PosSemidef)
    (hR : ∀ i, 1 ≤ i → i < T → (R i).PosDef)
    (hnom : ∀ k, 1 ≤ k → k < T →
      (zBar (k + 1)).ofLp = linearizedLayerMatrix ϕ zBar k *ᵥ (zBar k).ofLp)
    (z₁ : EuclideanSpace ℝ n) (u : ℕ → n → ℝ) :
    let A := linearizedLayerMatrix ϕ zBar
    let B := fun _ : ℕ ↦ (1 : Matrix n n ℝ)
    let zB := fun k ↦ (zBar k).ofLp
    let uB := fun _ : ℕ ↦ (0 : n → ℝ)
    ltvTrackingCost A B Q R zB uB 1 T z₁.ofLp u =
        ltvTrackingCost A B Q R zB uB 1 T z₁.ofLp
          (ltvTrackingControl A B Q R zB uB 1 T z₁.ofLp) ↔
      ∀ k, 1 ≤ k → k < T → u k = ltvTrackingControl A B Q R zB uB 1 T z₁.ofLp k := by
  refine ltvTrackingCost_eq_optimal_iff _ _ _ _ hT
    (fun i hi1 hiT ↦ hQ i hi1 (Nat.le_of_lt hiT)) (hQ T hT le_rfl) hR (fun k hk1 hkT ↦ ?_)
    z₁.ofLp u
  rw [hnom k hk1 hkT, Matrix.one_mulVec, add_zero]

/-- **Global LTV optimality in deviation coordinates**:
for any nominal trajectory `zBar` (without requiring $\bar{z}_{k+1} = A_k \bar{z}_k$, e.g., along a
nonlinear transformer rollout $\bar{z}_{k+1} = \phi_k(\bar{z}_k)$), the optimal deviation control
`ltvOptimalControl (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R 1 T δz₁.ofLp` minimizes the
1-indexed linearized deviation LQR objective over $k \in \{1, \dots, T-1\}$. -/
theorem alqrLtvDeviationCost_le
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) {Q R : ℕ → Matrix n n ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hQ : ∀ i, 1 ≤ i → i ≤ T → (Q i).PosSemidef)
    (hR : ∀ i, 1 ≤ i → i < T → (R i).PosDef)
    (δz₁ : EuclideanSpace ℝ n) (δu : ℕ → n → ℝ) :
    let A := linearizedLayerMatrix ϕ zBar
    let B := fun _ : ℕ ↦ (1 : Matrix n n ℝ)
    ltvLqrCost A B Q R 1 T δz₁.ofLp (ltvOptimalControl A B Q R 1 T δz₁.ofLp) ≤
      ltvLqrCost A B Q R 1 T δz₁.ofLp δu :=
  ltvLqrCost_oneIndexed_ltvOptimalControl_le _ _ hT hQ hR δz₁.ofLp δu

/-- **Uniqueness of optimal deviation control**:
`ltvLqrCost (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R 1 T δz₁.ofLp δu` achieves its
minimum iff `δu k = ltvOptimalControl ... 1 T δz₁.ofLp k` for all $1 \le k < T$. -/
theorem alqrLtvDeviationCost_eq_optimal_iff
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) {Q R : ℕ → Matrix n n ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hQ : ∀ i, 1 ≤ i → i ≤ T → (Q i).PosSemidef)
    (hR : ∀ i, 1 ≤ i → i < T → (R i).PosDef)
    (δz₁ : EuclideanSpace ℝ n) (δu : ℕ → n → ℝ) :
    let A := linearizedLayerMatrix ϕ zBar
    let B := fun _ : ℕ ↦ (1 : Matrix n n ℝ)
    ltvLqrCost A B Q R 1 T δz₁.ofLp δu =
        ltvLqrCost A B Q R 1 T δz₁.ofLp (ltvOptimalControl A B Q R 1 T δz₁.ofLp) ↔
      ∀ k, 1 ≤ k → k < T → δu k = ltvOptimalControl A B Q R 1 T δz₁.ofLp k :=
  ltvLqrCost_eq_optimal_iff _ _ (fun i hi1 hiT ↦ hQ i hi1 (Nat.le_of_lt hiT))
    (hQ T hT le_rfl) hR hT δz₁.ofLp δu

/-- On $1 \le k < T$, the optimal deviation control on the linearized transformer system equals
$-K_k \delta z_k^*$ with `alqrRiccatiGain` (`\eqref{eq:lqr_u}`, `\eqref{eq:alqr}`). -/
theorem ltvOptimalControl_linearized_eq
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) {T k : ℕ}
    (hk1 : 1 ≤ k) (hkT : k < T) (δz₁ : EuclideanSpace ℝ n) :
    ltvOptimalControl (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R 1 T δz₁.ofLp k =
      -(alqrRiccatiGain ϕ zBar Q R T k *ᵥ
        ltvOptimalTrajectory (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R 1 T δz₁.ofLp k) := by
  rw [ltvOptimalControl_of_mem _ _ _ _ hk1 hkT, alqrRiccatiGain_def]

/-- At layer $k = 1$ ($1 < T$), evaluating `ltvOptimalControl` on the initial LFS tracking error
$\delta z_1 = \mathrm{lfsTrackingError}(v, \beta^*, z_1) = -\alpha_1 v$ produces
`alqrRiccatiControl` verbatim. -/
theorem ltvOptimalControl_step_one_eq_alqrRiccatiControl
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) {T : ℕ} (hT : 1 < T)
    (v : EuclideanSpace ℝ n) (βStar : ℝ) (z₁ : EuclideanSpace ℝ n) :
    ltvOptimalControl (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R 1 T
        (lfsTrackingError v βStar z₁).ofLp 1 =
      (alqrRiccatiControl ϕ zBar Q R T 1 v βStar z₁).ofLp := by
  rw [ltvOptimalControl_linearized_eq ϕ zBar Q R le_rfl hT,
    ← ltvTrajectory_ltvOptimalControl, ltvTrajectory_of_le _ _ le_rfl,
    ofLp_alqrRiccatiControl_eq_neg_gain_mulVec]

/-- At any layer $1 \le k < T$, whenever the optimal LTV deviation state equals the LFS tracking
error $\delta z_k = -\alpha_k v_k$, `ltvOptimalControl` coincides with `alqrRiccatiControl`. -/
theorem ltvOptimalControl_eq_alqrRiccatiControl_of_eq
    (ϕ : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (zBar : ℕ → EuclideanSpace ℝ n) (Q R : ℕ → Matrix n n ℝ) {T k : ℕ}
    (hk1 : 1 ≤ k) (hkT : k < T) (δz₁ : EuclideanSpace ℝ n)
    (v : EuclideanSpace ℝ n) (βStar : ℝ) (z : EuclideanSpace ℝ n)
    (halign : ltvOptimalTrajectory (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R 1 T
      δz₁.ofLp k = (lfsTrackingError v βStar z).ofLp) :
    ltvOptimalControl (linearizedLayerMatrix ϕ zBar) (fun _ ↦ 1) Q R 1 T δz₁.ofLp k =
      (alqrRiccatiControl ϕ zBar Q R T k v βStar z).ofLp := by
  rw [ltvOptimalControl_linearized_eq ϕ zBar Q R hk1 hkT, halign,
    ofLp_alqrRiccatiControl_eq_neg_gain_mulVec]

end RiccatiALQR

/-- Multi-concept parallel A-LQR steering control
$u_k^* = \sum_{c \in \mathcal{C}} (\beta_{k,c}^* - v_{k,c}^\top z_k) K_k v_{k,c}$ tracking a finite
family of distinct semantic concept directions $\{v_{k,c}\}_{c \in \mathcal{C}}$ and setpoints
$\{\beta_{k,c}^*\}_{c \in \mathcal{C}}$ in parallel (Section 6, line 413, and Appendix F, line
1846). -/
def multiConceptAlqrControl {ι : Type*} (C : Finset ι) (K : E →ₗ[ℝ] E) (v : ι → E)
    (βStar : ι → ℝ) (z : E) : E :=
  ∑ c ∈ C, alqrControl K (v c) (βStar c) z

theorem multiConceptAlqrControl_def {ι : Type*} (C : Finset ι) (K : E →ₗ[ℝ] E) (v : ι → E)
    (βStar : ι → ℝ) (z : E) :
    multiConceptAlqrControl C K v βStar z =
      ∑ c ∈ C, (βStar c - ⟪v c, z⟫) • K (v c) := by
  simp [multiConceptAlqrControl]

@[simp, grind =]
lemma multiConceptAlqrControl_singleton {ι : Type*} (c : ι) (K : E →ₗ[ℝ] E) (v : ι → E)
    (βStar : ι → ℝ) (z : E) :
    multiConceptAlqrControl ({c} : Finset ι) K v βStar z = alqrControl K (v c) (βStar c) z := by
  simp [multiConceptAlqrControl]

/-- All-token **A-LQR+** steering policy (Section 8, lines 732–733): applies the same layer-$k$
gain operator $K_k$ to every token position $p \in \{1, \dots, P\}$ using its distinct online
token-level feature error $\beta_k^* - v_k^\top Z_k(p)$. -/
def alqrPlusControl {P : ℕ} (K : E →ₗ[ℝ] E) (v : E) (βStar : ℝ) (Z : Fin P → E) (p : Fin P) :
    E :=
  alqrControl K v βStar (Z p)

theorem alqrPlusControl_def {P : ℕ} (K : E →ₗ[ℝ] E) (v : E) (βStar : ℝ) (Z : Fin P → E)
    (p : Fin P) :
    alqrPlusControl K v βStar Z p = (βStar - ⟪v, Z p⟫) • K v := by
  simp [alqrPlusControl]

@[grind =]
lemma alqrPlusControl_lastToken {P : ℕ} (K : E →ₗ[ℝ] E) (v : E) (βStar : ℝ)
    (Z : Fin (P + 1) → E) :
    lastTokenEmbedding (alqrPlusControl K v βStar Z) =
      alqrControl K v βStar (lastTokenEmbedding Z) := by
  simp only [lastTokenEmbedding_def, alqrPlusControl_def, alqrControl_eq_smul]

/-- All-token **A-LQR+** closed-loop rollout over sequence representations $Z_k \in E^{P+1}$
(Section 8, lines 732–733). -/
def alqrPlusRollout {P : ℕ} (Φ : ℕ → (Fin (P + 1) → E) → (Fin (P + 1) → E))
    (K : ℕ → E →ₗ[ℝ] E) (v : ℕ → E) (βStar : ℕ → ℝ) (Z₀ : Fin (P + 1) → E) :
    ℕ → Fin (P + 1) → E :=
  steeredRollout Φ (fun k Z ↦ alqrPlusControl (K k) (v k) (βStar k) Z) Z₀

theorem alqrPlusRollout_def {P : ℕ} (Φ : ℕ → (Fin (P + 1) → E) → (Fin (P + 1) → E))
    (K : ℕ → E →ₗ[ℝ] E) (v : ℕ → E) (βStar : ℕ → ℝ) (Z₀ : Fin (P + 1) → E) :
    alqrPlusRollout Φ K v βStar Z₀ =
      steeredRollout Φ (fun k Z ↦ alqrPlusControl (K k) (v k) (βStar k) Z) Z₀ := by rfl

/-- When causal full-prompt transformer blocks $\Phi_k$ act on the final token via reduced blocks
$\phi_k$, extracting the final token of the all-token **A-LQR+** rollout yields the exact
last-token **A-LQR** closed-loop trajectory (Section 3 and Section 8). -/
theorem lastTokenEmbedding_alqrPlusRollout {P : ℕ}
    (Φ : ℕ → (Fin (P + 1) → E) → (Fin (P + 1) → E)) (ϕ : ℕ → E → E)
    (hlastΦ : ∀ k Z, lastTokenEmbedding (Φ k Z) = ϕ k (lastTokenEmbedding Z))
    (K : ℕ → E →ₗ[ℝ] E) (v : ℕ → E) (βStar : ℕ → ℝ) (Z₀ : Fin (P + 1) → E) (k : ℕ) :
    lastTokenEmbedding (alqrPlusRollout Φ K v βStar Z₀ k) =
      steeredRollout ϕ (fun j z ↦ alqrControl (K j) (v j) (βStar j) z)
        (lastTokenEmbedding Z₀) k :=
  lastTokenEmbedding_steeredRollout Φ _ ϕ _ hlastΦ
    (fun j Z ↦ alqrPlusControl_lastToken (K j) (v j) (βStar j) Z) Z₀ k

end NormedALQR

end LFSAndALQR

end Papers.arxiv_2604_19018
