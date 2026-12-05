module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Liu, "Fundamental questions on
   robustness and accuracy for classical and quantum learning algorithms", arXiv:2602.15079
   (v1), https://arxiv.org/abs/2602.15079. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.HolevoHelstrom
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2602_15079.Definitions
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quantum Features, Weak-Feature Ensembles, Feature Loss Bounds, and Dynamical Stability

Formalizes quantum state features, feature usefulness and robustness, feature-coupled versus
unconstrained robustness bounds, Bloch-sphere pure-qubit ensembles, linear and $K$-Lipschitz
nonlinear feature loss decompositions, and continuous-time learning stability under standard Lean
axioms (`arXiv:2602.15079v1`, Section 3.3 and Section 4, `main.tex` L840--1032).

## Source correspondence

Corresponds to `main.tex` L840--1032:
- **Section 3.3, Definitions 18--20 (L843--865, Eqs. 846, 854, 861)**:
  `quantumFeature`, `linearQuantumFeature`, `purityQuantumFeature`,
  `purityQuantumFeature_pureVecDensity`, `IsUsefulFeature`, `IsRobustFeature`,
  `IsUsefulNonRobustFeature`, `isUsefulNonRobustFeature_iff_zero`,
  `isUsefulNonRobustFeature_iff_forall_pos`, `isUsefulNonRobustFeature_of_neg_perturbed_corr`.
- **Section 3.3, Conjecture 1 analysis (L870)**:
  `boolSign`, `exists_unconstrained_high_robust_accuracy_with_nonRobust_feature`,
  `ciRobustAccuracy_le_of_feature_sign_classifier`,
  `ciRobustAccuracy_le_half_one_add_of_unit_feature`,
  `feature_sign_upper_bound_lt_one`, `feature_sign_upper_bound_mono`.
- **Section 3.3, Example 11 (L874--924, Eqs. 881, 887, 893, 899, 910, 916--922)**:
  `blochQubitVec`, `blochQubitState`, `isDensityMatrix_blochQubitState`,
  `re_trace_pureVecDensity_zero_mul_blochQubitState`, `blochZObservable`,
  `re_trace_blochZObservable_mul_blochQubitState`,
  `re_trace_blochZObservable_pos_of_mem_upperHemisphere`,
  `re_trace_blochZObservable_nonpos_of_mem_lowerHemisphere`,
  `shiftedBlochZObservable`, `shiftedBlochZObservable_eq_sub_smul_one`,
  `re_trace_shiftedBlochZObservable_mul_blochQubitState`,
  `shiftedBlochZObservable_nonpos_of_mem_lowerHemisphere`,
  `accuracy_eq_one_sub_of_upper_misclassification`, `accuracy_eq_one_sub_of_lower_exact`,
  `accuracy_shiftedBlochZObservable_lower_exact`,
  `ensemble_error_le_of_uncorrelated_weak_features`,
  `ensemble_ciRobustAccuracy_le_of_sign_reversed_features`,
  `ensemble_ciRobustAccuracy_eq_one_sub_accuracy_of_sign_reversed`,
  `tendsto_ensemble_variance_bound_zero`.
- **Section 3.3, Example 12 (L926--995, Eqs. 956, 960, 966--967, 972, 983)**:
  `additive_loss_tradeoff_decomposition`, `linear_feature_loss_diff_eq`,
  `lipschitz_feature_loss_diff_le`, `lipschitz_neg_feature_loss_diff_le`,
  `lipschitz_feature_loss_diff_le_abs_integral_of_nonneg`,
  `lipschitz_feature_loss_diff_le_abs_integral_of_nonpos`,
  `counterexample_example12_lipschitz_abs`.
- **Section 4, Dynamical systems stability and minimax risk (L996--1032, Eqs. 1005, 1011, 1013,
  1015, 1021, 1028)**:
  `hasDerivAt_comp_loss_gradientFlow`, `hasDerivAt_comp_loss_gradientFlow_of_hasGradientAt`,
  `loss_le_of_gradientFlow`, `loss_le_of_gradientFlow_of_hasGradientAt`,
  `hasDerivAt_comp_loss_controlledDynamics`,
  `hasDerivAt_comp_loss_controlledDynamics_of_hasGradientAt`,
  `node_contractive_of_dissipative`, `counterexample_node_jacobian_eigenvalues_nonexpansive`,
  `node_lipschitz_input_perturbation_bound`, `node_lipschitz_input_perturbation_bound_of_eq_init`,
  `counterexample_node_literal_lipschitz_product`,
  `advWorstCaseLoss`, `minimaxAdvRisk`,
  `globalLoss_le_expected_advWorstCaseLoss`, `sInf_globalLoss_le_minimaxAdvRisk`,
  `expected_advWorstCaseLoss_eq_ciRobustLoss_of_unique`.

## Formalization Notes

1. **Example 11, Eq. (881) and Eq. (910) (`main.tex` L881, L910--912)**: Eq. (881) writes
   $\mathrm{sgn}(\cos(\theta_0^2/2) - 1/2)$ instead of $\mathrm{sgn}(\cos^2(\theta_0/2) - 1/2) =
   \mathrm{sgn}(\frac{1}{2}\cos\theta_0)$ (`re_trace_pureVecDensity_zero_mul_blochQubitState`,
   `re_trace_blochZObservable_mul_blochQubitState`). Eq. (910) places $(1/d)$ outside
   $\mathrm{sgn}(\sum_{l=1}^d f_l(\sigma))$ rather than inside as an average
   (`L912` likewise says `"sum"` instead of average).
2. **Example 12, Eq. (983) (`main.tex` L983)**: places the absolute value outside the expectation;
   refuted by `counterexample_example12_lipschitz_abs` and repaired in
   `lipschitz_feature_loss_diff_le`.
3. **Section 4 NODE Jacobian eigenvalue and input-perturbation inequalities (`main.tex` L1013,
   L1015)**: nonpositive Jacobian eigenvalue real parts alone do not ensure contractive or
   non-expansive trajectories, as shown by nilpotent $J = \begin{pmatrix}0 & 1\\ 0 & 0\end{pmatrix}$
   (`counterexample_node_jacobian_eigenvalues_nonexpansive`; repaired via dissipativity in
   `node_contractive_of_dissipative`). Likewise L1015 multiplies $\|h_1 - h_2\|$ by
   $\|f(\mathcal{N}_\delta(\sigma)) - f(\sigma)\|$
   (`counterexample_node_literal_lipschitz_product`), repaired by Grönwall's bound
   (`node_lipschitz_input_perturbation_bound`).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_15079

/-! ### 1. Quantum Features, Usefulness, and Robustness -/

section QuantumFeatures

variable {m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]

/-- Real-valued quantum feature $f_\Lambda(\sigma) = \mathrm{Re}\,\mathrm{Tr}(\Lambda(\sigma))$
associated with a (possibly nonlinear) operator map $\Lambda$ on `Matrix m m 𝕜`. -/
def quantumFeature (Λ : Matrix m m 𝕜 → Matrix m m 𝕜) (σ : Matrix m m 𝕜) : ℝ :=
  RCLike.re (Λ σ).trace

lemma quantumFeature_def (Λ : Matrix m m 𝕜 → Matrix m m 𝕜) :
    quantumFeature Λ = fun σ ↦ RCLike.re (Λ σ).trace := by rfl

@[simp, grind =]
lemma quantumFeature_apply (Λ : Matrix m m 𝕜 → Matrix m m 𝕜) (σ : Matrix m m 𝕜) :
    quantumFeature Λ σ = RCLike.re (Λ σ).trace := by rfl

/-- Linear observable quantum feature $f_M(\sigma) = \mathrm{Re}\,\mathrm{Tr}(M \sigma)$ induced by
left multiplication with observable matrix $M$. -/
def linearQuantumFeature (M : Matrix m m 𝕜) (σ : Matrix m m 𝕜) : ℝ :=
  quantumFeature (fun ρ ↦ M * ρ) σ

lemma linearQuantumFeature_def (M : Matrix m m 𝕜) :
    linearQuantumFeature M = fun σ ↦ quantumFeature (fun ρ ↦ M * ρ) σ := by rfl

@[simp, grind =]
lemma linearQuantumFeature_apply (M : Matrix m m 𝕜) (σ : Matrix m m 𝕜) :
    linearQuantumFeature M σ = RCLike.re (M * σ).trace := by rfl

/-- Nonlinear purity quantum feature $\sigma \mapsto \mathrm{Re}\,\mathrm{Tr}(\sigma^2)$ induced by
$\Lambda(\rho) = \rho^2$. -/
def purityQuantumFeature (σ : Matrix m m 𝕜) : ℝ :=
  quantumFeature (fun ρ ↦ ρ * ρ) σ

lemma purityQuantumFeature_def :
    (purityQuantumFeature : Matrix m m 𝕜 → ℝ) = fun σ ↦ quantumFeature (fun ρ ↦ ρ * ρ) σ := by rfl

@[simp, grind =]
lemma purityQuantumFeature_apply (σ : Matrix m m 𝕜) :
    purityQuantumFeature σ = RCLike.re (σ * σ).trace := by rfl

/-- Every normalized pure quantum state $\sigma = |\psi\rangle\langle\psi|$ has unit purity. -/
theorem purityQuantumFeature_pureVecDensity {ψ : m → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) :
    purityQuantumFeature (Matrix.pureVecDensity ψ) = 1 := by
  rw [purityQuantumFeature_apply, Matrix.re_trace_pureVecDensity_mul_pureVecDensity,
    hψ, norm_one, one_pow]

end QuantumFeatures

section FeatureUsefulnessAndRobustness

variable {Ω State Δ : Type*} [MeasurableSpace Ω]

/-- A real-valued feature $f : \mathrm{State} \to \mathbb{R}$ is $k$-useful under measure $P$,
label map $c : \Omega \to \mathbb{R}$, and state map $\sigma : \Omega \to \mathrm{State}$ if
$c(\omega)\, f(\sigma(\omega))$ is $P$-integrable and its expectation is at least $k$. -/
def IsUsefulFeature (P : Measure Ω) (c : Ω → ℝ) (f : State → ℝ) (σ : Ω → State) (k : ℝ) : Prop :=
  Integrable (fun ω ↦ c ω * f (σ ω)) P ∧ k ≤ ∫ ω, c ω * f (σ ω) ∂P

@[simp, grind =]
lemma isUsefulFeature_iff {P : Measure Ω} {c : Ω → ℝ} {f : State → ℝ} {σ : Ω → State} {k : ℝ} :
    IsUsefulFeature P c f σ k ↔
      Integrable (fun ω ↦ c ω * f (σ ω)) P ∧ k ≤ ∫ ω, c ω * f (σ ω) ∂P := by rfl

lemma IsUsefulFeature.integrable {P : Measure Ω} {c : Ω → ℝ} {f : State → ℝ} {σ : Ω → State}
    {k : ℝ} (h : IsUsefulFeature P c f σ k) : Integrable (fun ω ↦ c ω * f (σ ω)) P := h.1

lemma IsUsefulFeature.le_integral {P : Measure Ω} {c : Ω → ℝ} {f : State → ℝ} {σ : Ω → State}
    {k : ℝ} (h : IsUsefulFeature P c f σ k) : k ≤ ∫ ω, c ω * f (σ ω) ∂P := h.2

lemma IsUsefulFeature.mono {P : Measure Ω} {c : Ω → ℝ} {f : State → ℝ} {σ : Ω → State}
    {k₁ k₂ : ℝ} (h : IsUsefulFeature P c f σ k₂) (hk : k₁ ≤ k₂) : IsUsefulFeature P c f σ k₁ :=
  ⟨h.1, hk.trans h.2⟩

/-- A feature $f$ is $(k, \gamma)$-robust with respect to $(P, c, N, \sigma)$ over a nonempty
perturbation index type $\Delta$ if $f$ is $k$-useful, the pointwise worst-case correlation
$\inf_\delta c(\omega)\, f(N_\delta(\sigma(\omega)))$ is bounded below and $P$-integrable, and its
expectation is at least $\gamma$. -/
def IsRobustFeature (P : Measure Ω) (c : Ω → ℝ) (f : State → ℝ)
    (N : Δ → State → State) (σ : Ω → State) (k γ : ℝ) : Prop :=
  IsUsefulFeature P c f σ k ∧
    Nonempty Δ ∧
    (∀ ω, BddBelow (Set.range fun δ ↦ c ω * f (N δ (σ ω)))) ∧
    Integrable (fun ω ↦ ⨅ δ, c ω * f (N δ (σ ω))) P ∧
    γ ≤ ∫ ω, (⨅ δ, c ω * f (N δ (σ ω))) ∂P

@[simp, grind =]
lemma isRobustFeature_iff {P : Measure Ω} {c : Ω → ℝ} {f : State → ℝ}
    {N : Δ → State → State} {σ : Ω → State} {k γ : ℝ} :
    IsRobustFeature P c f N σ k γ ↔
      IsUsefulFeature P c f σ k ∧
        Nonempty Δ ∧
        (∀ ω, BddBelow (Set.range fun δ ↦ c ω * f (N δ (σ ω)))) ∧
        Integrable (fun ω ↦ ⨅ δ, c ω * f (N δ (σ ω))) P ∧
        γ ≤ ∫ ω, (⨅ δ, c ω * f (N δ (σ ω))) ∂P := by rfl

/-- A feature $f$ is useful but non-robust over a nonempty perturbation index type $\Delta$ if it
is $k$-useful for some $k > 0$ yet fails to be $(k', \gamma)$-robust for every $k' \in \mathbb{R}$
and every $\gamma \ge 0$. -/
def IsUsefulNonRobustFeature (P : Measure Ω) (c : Ω → ℝ) (f : State → ℝ)
    (N : Δ → State → State) (σ : Ω → State) : Prop :=
  Nonempty Δ ∧ (∃ k > 0, IsUsefulFeature P c f σ k) ∧
    ∀ k, ∀ γ ≥ 0, ¬ IsRobustFeature P c f N σ k γ

@[simp, grind =]
lemma isUsefulNonRobustFeature_iff {P : Measure Ω} {c : Ω → ℝ} {f : State → ℝ}
    {N : Δ → State → State} {σ : Ω → State} :
    IsUsefulNonRobustFeature P c f N σ ↔
      Nonempty Δ ∧ (∃ k > 0, IsUsefulFeature P c f σ k) ∧
        ∀ k, ∀ γ ≥ 0, ¬ IsRobustFeature P c f N σ k γ := by rfl

/-- Equivalence between useful-non-robustness across all $k \in \mathbb{R}$ and non-robustness at
threshold $k = 0$ for all $\gamma \ge 0$. -/
theorem isUsefulNonRobustFeature_iff_zero (P : Measure Ω) (c : Ω → ℝ)
    (f : State → ℝ) (N : Δ → State → State) (σ : Ω → State) :
    IsUsefulNonRobustFeature P c f N σ ↔
      Nonempty Δ ∧ (∃ k > 0, IsUsefulFeature P c f σ k) ∧
        ∀ γ ≥ 0, ¬ IsRobustFeature P c f N σ 0 γ := by
  refine ⟨fun ⟨hne, hu, hnr⟩ ↦ ⟨hne, hu, fun γ hγ ↦ hnr 0 γ hγ⟩,
    fun ⟨hne, hu, hnr0⟩ ↦ ⟨hne, hu, ?_⟩⟩
  obtain ⟨k₀, hk₀, hu₀⟩ := hu
  exact fun _ γ hγ hr ↦ hnr0 γ hγ ⟨hu₀.mono hk₀.le, hr.2⟩

/-- Equivalence between useful-non-robustness across all $k \in \mathbb{R}$ and non-robustness
across all positive usefulness thresholds $k > 0$ and $\gamma \ge 0$. -/
theorem isUsefulNonRobustFeature_iff_forall_pos (P : Measure Ω) (c : Ω → ℝ)
    (f : State → ℝ) (N : Δ → State → State) (σ : Ω → State) :
    IsUsefulNonRobustFeature P c f N σ ↔
      Nonempty Δ ∧ (∃ k > 0, IsUsefulFeature P c f σ k) ∧
        ∀ k > 0, ∀ γ ≥ 0, ¬ IsRobustFeature P c f N σ k γ := by
  refine ⟨fun ⟨hne, hu, hnr⟩ ↦ ⟨hne, hu, fun k _ γ hγ ↦ hnr k γ hγ⟩,
    fun ⟨hne, hu, hnrPos⟩ ↦ ⟨hne, hu, ?_⟩⟩
  obtain ⟨k₀, hk₀, hu₀⟩ := hu
  exact fun _ γ hγ hr ↦ hnrPos k₀ hk₀ γ hγ ⟨hu₀, hr.2⟩

/-- Any $k$-useful feature ($k > 0$) whose worst-case perturbed correlation has strictly negative
expectation is useful and non-robust. -/
theorem isUsefulNonRobustFeature_of_neg_perturbed_corr [hΔ : Nonempty Δ]
    (P : Measure Ω) (c : Ω → ℝ) (f : State → ℝ) (N : Δ → State → State) (σ : Ω → State) {k : ℝ}
    (hk : 0 < k) (hu : IsUsefulFeature P c f σ k)
    (hneg : ∫ ω, (⨅ δ, c ω * f (N δ (σ ω))) ∂P < 0) :
    IsUsefulNonRobustFeature P c f N σ :=
  ⟨hΔ, ⟨k, hk, hu⟩, fun _ _ hγ hr ↦ by linarith [hr.2.2.2.2]⟩

end FeatureUsefulnessAndRobustness

/-! ### 2. Feature-Coupled Upper Bounds vs. Unconstrained Classifiers -/

section FeatureRobustnessBounds

/-- Binary sign encoding mapping `true` to $+1$ and `false` to $-1$. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_def : boolSign = fun b : Bool ↦ if b then (1 : ℝ) else -1 := by rfl

lemma boolSign_apply (b : Bool) : boolSign b = if b then 1 else -1 := by rfl

@[simp, grind =] lemma boolSign_true : boolSign true = 1 := by rfl
@[simp, grind =] lemma boolSign_false : boolSign false = -1 := by rfl
@[simp] lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by cases b <;> norm_num
@[simp]
lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> norm_num
@[simp] lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> norm_num

private noncomputable def uniformBool : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])

private lemma uniformBool_integral_eq (g : Bool → ℝ) :
    (∫ b, g b ∂uniformBool.toMeasure) = (1 / 2 : ℝ) * (g true + g false) := by
  rw [PMF.integral_eq_sum]
  simp only [Fintype.sum_bool, uniformBool, PMF.ofFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def ket0 : Fin 2 → ℂ := ![1, 0]
private def ket1 : Fin 2 → ℂ := ![0, 1]
private noncomputable def proj0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureVecDensity ket0
private noncomputable def proj1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureVecDensity ket1

private lemma pauliZ_eq_proj0_sub_proj1 : TauCeti.pauli ![0, 0, 1] = proj0 - proj1 := by
  ext i j; rw [TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp [proj0, proj1, Matrix.pureVecDensity_apply, ket0, ket1]

private lemma star_ket0_dot_ket0 : star ket0 ⬝ᵥ ket0 = 1 := by simp [ket0, dotProduct]
private lemma star_ket1_dot_ket1 : star ket1 ⬝ᵥ ket1 = 1 := by simp [ket1, dotProduct]

private lemma isDensityMatrix_proj0 : proj0.IsDensityMatrix :=
  Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct star_ket0_dot_ket0

private lemma isDensityMatrix_proj1 : proj1.IsDensityMatrix :=
  Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct star_ket1_dot_ket1

private lemma pauliX_conj_proj0 :
    TauCeti.pauli ![1, 0, 0] * proj0 * (TauCeti.pauli ![1, 0, 0])ᴴ = proj1 := by
  ext i j; rw [TauCeti.pauli_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, proj0, proj1,
    Matrix.pureVecDensity_apply]
  fin_cases i <;> fin_cases j <;> simp [ket0, ket1]

private lemma pauliX_conj_proj1 :
    TauCeti.pauli ![1, 0, 0] * proj1 * (TauCeti.pauli ![1, 0, 0])ᴴ = proj0 := by
  ext i j; rw [TauCeti.pauli_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, proj0, proj1,
    Matrix.pureVecDensity_apply]
  fin_cases i <;> fin_cases j <;> simp [ket0, ket1]

private lemma re_trace_proj0_mul_proj0 : (proj0 * proj0).trace.re = 1 := by
  rw [← RCLike.re_to_complex, proj0, Matrix.re_trace_pureVecDensity_mul_pureVecDensity,
    star_ket0_dot_ket0, norm_one, one_pow]

private lemma re_trace_proj0_mul_proj1 : (proj0 * proj1).trace.re = 0 := by
  rw [← RCLike.re_to_complex, proj0, proj1, Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
  have h01 : star ket0 ⬝ᵥ ket1 = 0 := by simp [ket0, ket1, dotProduct]
  rw [h01, norm_zero]; norm_num

private lemma re_trace_pauliZ_mul_proj0 : (TauCeti.pauli ![0, 0, 1] * proj0).trace.re = 1 := by
  rw [← RCLike.re_to_complex, pauliZ_eq_proj0_sub_proj1, sub_mul, Matrix.trace_sub, map_sub,
    proj0, proj1, Matrix.re_trace_pureVecDensity_mul_pureVecDensity,
    Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
  have h10 : star ket1 ⬝ᵥ ket0 = 0 := by simp [ket0, ket1, dotProduct]
  rw [star_ket0_dot_ket0, h10, norm_one, norm_zero]; norm_num

private lemma re_trace_pauliZ_mul_proj1 : (TauCeti.pauli ![0, 0, 1] * proj1).trace.re = -1 := by
  rw [← RCLike.re_to_complex, pauliZ_eq_proj0_sub_proj1, sub_mul, Matrix.trace_sub, map_sub,
    proj0, proj1, Matrix.re_trace_pureVecDensity_mul_pureVecDensity,
    Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
  have h01 : star ket0 ⬝ᵥ ket1 = 0 := by simp [ket0, ket1, dotProduct]
  rw [h01, star_ket1_dot_ket1, norm_zero, norm_one]; norm_num

private noncomputable def witnessFeatOp (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1] * ρ

private noncomputable def witnessState2Q (b : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  if b then (proj0, proj0) else (proj1, proj1)

private noncomputable def witnessPert2Q (δ : Bool)
    (s : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  if δ then (s.1, TauCeti.pauli ![1, 0, 0] * s.2 * (TauCeti.pauli ![1, 0, 0])ᴴ) else s

private noncomputable def witnessReadFirst
    (s : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) : Bool :=
  decide (0 < quantumFeature witnessFeatOp s.1)

private lemma witnessReadFirst_of_fst_proj0
    (s : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) (hs : s.1 = proj0) :
    witnessReadFirst s = true :=
  decide_eq_true (by
    rw [hs, quantumFeature_apply, witnessFeatOp, RCLike.re_to_complex, re_trace_pauliZ_mul_proj0]
    exact zero_lt_one)

private lemma witnessReadFirst_of_fst_proj1
    (s : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) (hs : s.1 = proj1) :
    witnessReadFirst s = false :=
  decide_eq_false (by
    rw [hs, quantumFeature_apply, witnessFeatOp, RCLike.re_to_complex, re_trace_pauliZ_mul_proj1]
    norm_num)

/-- Sharpness of feature-decoupled robustness on a genuine 2-qubit state space: there exist a
probability distribution over pairs of qubit density matrices, a Pauli-$Z$ quantum feature $f$ on
the second qubit that is $1$-useful and non-robust with worst-case perturbed correlation $-1$, and
a classifier $h$ reading the unperturbed first qubit that achieves both clean accuracy $A = 1$ and
corrupted-instance robust accuracy $\tilde{A} = 1$ across all perturbations. Consequently,
bounding $\tilde{A} < 1$ requires coupling $h$ to the non-robust feature $f$. -/
theorem exists_unconstrained_high_robust_accuracy_with_nonRobust_feature :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (c : Bool → Bool)
      (σ : Bool → Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)
      (N : Bool → (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) →
        Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)
      (Λ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (h : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ → Bool),
      (∀ ω, (σ ω).1.IsDensityMatrix ∧ (σ ω).2.IsDensityMatrix) ∧
      (∀ δ ω, (N δ (σ ω)).1.IsDensityMatrix ∧ (N δ (σ ω)).2.IsDensityMatrix) ∧
      IsUsefulFeature P (boolSign ∘ c) (fun s ↦ quantumFeature Λ s.2) σ 1 ∧
      IsUsefulNonRobustFeature P (boolSign ∘ c) (fun s ↦ quantumFeature Λ s.2) N σ ∧
      (∫ ω, (⨅ δ, boolSign (c ω) * quantumFeature Λ (N δ (σ ω)).2) ∂P) = -1 ∧
      accuracy P (h ∘ σ) c = 1 ∧
      (∀ δ, ciRobustAccuracy P (h ∘ N δ ∘ σ) c = 1) := by
  have huseful : IsUsefulFeature uniformBool.toMeasure (boolSign ∘ id)
      (fun s ↦ quantumFeature witnessFeatOp s.2) witnessState2Q 1 := by
    refine ⟨Integrable.of_finite, ?_⟩
    rw [uniformBool_integral_eq]
    simp only [Function.comp_apply, id_eq, witnessState2Q, ↓reduceIte, Bool.false_eq_true,
      boolSign_true, boolSign_false, quantumFeature_apply, witnessFeatOp, RCLike.re_to_complex,
      re_trace_pauliZ_mul_proj0, re_trace_pauliZ_mul_proj1]
    norm_num
  have hinf_eq : ∀ ω : Bool,
      (⨅ δ : Bool,
        (boolSign ∘ id) ω * quantumFeature witnessFeatOp (witnessPert2Q δ (witnessState2Q ω)).2) =
        -1 := by
    intro ω
    have hciInf : ∀ g : Bool → ℝ, (⨅ δ : Bool, g δ) = min (g true) (g false) := fun g ↦
      have hbdd : BddBelow (Set.range g) :=
        ⟨min (g true) (g false), by
          rintro _ ⟨b, rfl⟩; exact Bool.rec (min_le_right _ _) (min_le_left _ _) b⟩
      le_antisymm (le_min (ciInf_le hbdd true) (ciInf_le hbdd false))
        (le_ciInf fun b ↦ Bool.rec (min_le_right _ _) (min_le_left _ _) b)
    rw [hciInf]
    cases ω
    · simp only [Function.comp_apply, id_eq, witnessPert2Q, witnessState2Q, witnessFeatOp,
        ↓reduceIte, Bool.false_eq_true, boolSign_false, quantumFeature_apply, RCLike.re_to_complex,
        pauliX_conj_proj1, re_trace_pauliZ_mul_proj0, re_trace_pauliZ_mul_proj1]
      norm_num
    · simp only [Function.comp_apply, id_eq, witnessPert2Q, witnessState2Q, witnessFeatOp,
        ↓reduceIte, Bool.false_eq_true, boolSign_true, quantumFeature_apply, RCLike.re_to_complex,
        pauliX_conj_proj0, re_trace_pauliZ_mul_proj0, re_trace_pauliZ_mul_proj1]
      norm_num
  have hint_neg :
      (∫ ω, (⨅ δ,
        (boolSign ∘ id) ω * quantumFeature witnessFeatOp (witnessPert2Q δ (witnessState2Q ω)).2)
        ∂uniformBool.toMeasure) = -1 := by
    rw [uniformBool_integral_eq, hinf_eq true, hinf_eq false]; norm_num
  refine ⟨uniformBool.toMeasure, inferInstance, id, witnessState2Q, witnessPert2Q, witnessFeatOp,
    witnessReadFirst, ?_, ?_, huseful,
    ⟨inferInstance, ⟨1, zero_lt_one, huseful⟩, fun _ γ hγ hr ↦ by
      have h1 := hr.2.2.2.2
      dsimp only at h1
      linarith⟩,
    hint_neg, ?_, ?_⟩
  · intro ω; cases ω <;>
      first | exact ⟨isDensityMatrix_proj0, isDensityMatrix_proj0⟩
            | exact ⟨isDensityMatrix_proj1, isDensityMatrix_proj1⟩
  · intro δ ω; cases δ <;> cases ω <;>
      simp only [witnessPert2Q, witnessState2Q, ↓reduceIte, Bool.false_eq_true,
        pauliX_conj_proj0, pauliX_conj_proj1] <;>
      first | exact ⟨isDensityMatrix_proj0, isDensityMatrix_proj1⟩
            | exact ⟨isDensityMatrix_proj1, isDensityMatrix_proj0⟩
            | exact ⟨isDensityMatrix_proj0, isDensityMatrix_proj0⟩
            | exact ⟨isDensityMatrix_proj1, isDensityMatrix_proj1⟩
  · have hset : {ω : Bool | (witnessReadFirst ∘ witnessState2Q) ω = id ω} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ by
        cases ω
        · exact witnessReadFirst_of_fst_proj1 _ rfl
        · exact witnessReadFirst_of_fst_proj0 _ rfl
    rw [accuracy_def, hset, probReal_univ]
  · intro δ
    have hset :
        {ω : Bool | (witnessReadFirst ∘ witnessPert2Q δ ∘ witnessState2Q) ω = id ω} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ by
        cases δ <;> cases ω
        · exact witnessReadFirst_of_fst_proj1 _ rfl
        · exact witnessReadFirst_of_fst_proj0 _ rfl
        · exact witnessReadFirst_of_fst_proj1 _ rfl
        · exact witnessReadFirst_of_fst_proj0 _ rfl
    rw [ciRobustAccuracy_def, hset, probReal_univ]

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1
  exact zero_ne_one h1

/-- Upper bound on corrupted-instance robust accuracy for a feature-induced sign classifier
$h(s) = \mathrm{decide}(0 < f(s))$ when perturbed feature magnitudes lie in $[m_0, M]$ ($m_0 > 0$)
and the perturbed signed correlation satisfies
$\mathbf{E}[c(\omega)\, f(N(\sigma(\omega)))] \le \gamma$:
$\tilde{A} \le (\gamma + M) / (m_0 + M)$. -/
theorem ciRobustAccuracy_le_of_feature_sign_classifier {Ω State : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → Bool) (f : State → ℝ) (NPert : State → State) (σ : Ω → State)
    {m₀ M γ : ℝ} (hm₀ : 0 < m₀)
    (hlo : ∀ ω, m₀ ≤ |f (NPert (σ ω))|) (hhi : ∀ ω, |f (NPert (σ ω))| ≤ M)
    (hint : Integrable (fun ω ↦ boolSign (c ω) * f (NPert (σ ω))) P)
    (hcorr : ∫ ω, boolSign (c ω) * f (NPert (σ ω)) ∂P ≤ γ) :
    ciRobustAccuracy P ((fun s ↦ decide (0 < f s)) ∘ NPert ∘ σ) c ≤ (γ + M) / (m₀ + M) := by
  have ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hden : 0 < m₀ + M := by linarith [(hlo ω₀).trans (hhi ω₀)]
  set g : Ω → ℝ := fun ω ↦ boolSign (c ω) * f (NPert (σ ω)) + M
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦ by
    have habs : |boolSign (c ω) * f (NPert (σ ω))| ≤ M := by
      rw [abs_mul, abs_boolSign, one_mul]; exact hhi ω
    linarith [(abs_le.mp habs).1]
  have hsub : {ω | ((fun s ↦ decide (0 < f s)) ∘ NPert ∘ σ) ω = c ω} ⊆ {ω | m₀ + M ≤ g ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Function.comp_apply] at hω ⊢
    have hval := hlo ω
    cases hc : c ω
    · rw [hc] at hω
      have hle0 : f (NPert (σ ω)) ≤ 0 := by simpa [decide_eq_false_iff_not] using hω
      rw [abs_of_nonpos hle0] at hval
      simp only [g, hc, boolSign_false]; linarith
    · rw [hc] at hω
      have hgt0 : 0 < f (NPert (σ ω)) := of_decide_eq_true hω
      rw [abs_of_pos hgt0] at hval
      simp only [g, hc, boolSign_true]; linarith
  have hmarkov : (m₀ + M) * P.real {ω | m₀ + M ≤ g ω} ≤ ∫ ω, g ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hg_nonneg)
      (hint.add (integrable_const M)) (m₀ + M)
  have hint_g : ∫ ω, g ω ∂P ≤ γ + M := by
    rw [integral_add hint (integrable_const M), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    linarith
  rw [ciRobustAccuracy_def, le_div_iff₀ hden, mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hden.le).trans (hmarkov.trans hint_g)

/-- Specialization of `ciRobustAccuracy_le_of_feature_sign_classifier` to unit-magnitude feature
outputs $|f(N(\sigma(\omega)))| = 1$: $\tilde{A} \le (1 + \gamma) / 2$. -/
theorem ciRobustAccuracy_le_half_one_add_of_unit_feature {Ω State : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → Bool) (f : State → ℝ) (NPert : State → State) (σ : Ω → State) {γ : ℝ}
    (hunit : ∀ ω, |f (NPert (σ ω))| = 1)
    (hint : Integrable (fun ω ↦ boolSign (c ω) * f (NPert (σ ω))) P)
    (hcorr : ∫ ω, boolSign (c ω) * f (NPert (σ ω)) ∂P ≤ γ) :
    ciRobustAccuracy P ((fun s ↦ decide (0 < f s)) ∘ NPert ∘ σ) c ≤ (1 + γ) / 2 := by
  have hle := ciRobustAccuracy_le_of_feature_sign_classifier P c f NPert σ zero_lt_one
    (fun ω ↦ (hunit ω).ge) (fun ω ↦ (hunit ω).le) hint hcorr
  linarith

/-- Whenever the perturbed correlation bound satisfies $\gamma < m_0$ with $m_0 + M > 0$, the
robust-accuracy upper bound $(\gamma + M) / (m_0 + M)$ is strictly less than $1$. -/
lemma feature_sign_upper_bound_lt_one {m₀ M γ : ℝ} (hden : 0 < m₀ + M) (hγ : γ < m₀) :
    (γ + M) / (m₀ + M) < 1 := by
  rw [div_lt_one hden]; linarith

/-- Monotonicity of the robust-accuracy upper bound $(\gamma + M) / (m_0 + M)$ in $\gamma$. -/
lemma feature_sign_upper_bound_mono {m₀ M γ₁ γ₂ : ℝ} (hden : 0 ≤ m₀ + M) (hγ : γ₁ ≤ γ₂) :
    (γ₁ + M) / (m₀ + M) ≤ (γ₂ + M) / (m₀ + M) :=
  div_le_div_of_nonneg_right (by linarith) hden

end FeatureRobustnessBounds

/-! ### 3. Bloch-Sphere Pure Qubits and Weak-Feature Ensemble Concentration -/

section BlochAndWeakFeatures

/-- Bloch-sphere pure qubit state vector
$|\sigma_0\rangle = \cos(\theta / 2)\,|0\rangle + e^{i\varphi}\sin(\theta / 2)\,|1\rangle$ in
$\mathbb{C}^2$. -/
noncomputable def blochQubitVec (θ φ : ℝ) : Fin 2 → ℂ :=
  ![↑(Real.cos (θ / 2)), Complex.exp (Complex.I * ↑φ) * ↑(Real.sin (θ / 2))]

lemma blochQubitVec_def (θ φ : ℝ) :
    blochQubitVec θ φ =
      ![↑(Real.cos (θ / 2)), Complex.exp (Complex.I * ↑φ) * ↑(Real.sin (θ / 2))] := by rfl

@[simp, grind =]
lemma blochQubitVec_apply_zero (θ φ : ℝ) : blochQubitVec θ φ 0 = ↑(Real.cos (θ / 2)) := by rfl

@[simp, grind =]
lemma blochQubitVec_apply_one (θ φ : ℝ) :
    blochQubitVec θ φ 1 = Complex.exp (Complex.I * ↑φ) * ↑(Real.sin (θ / 2)) := by rfl

/-- Rank-one Bloch pure qubit density matrix
$\sigma_0(\theta, \varphi) = |\sigma_0\rangle\langle\sigma_0|$. -/
noncomputable def blochQubitState (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.pureVecDensity (blochQubitVec θ φ)

lemma blochQubitState_def (θ φ : ℝ) :
    blochQubitState θ φ = Matrix.pureVecDensity (blochQubitVec θ φ) := by rfl

/-- Unit-norm identity $\langle \sigma_0(\theta, \varphi), \sigma_0(\theta, \varphi) \rangle = 1$
for Bloch-sphere state vectors. -/
lemma star_blochQubitVec_dotProduct_self (θ φ : ℝ) :
    star (blochQubitVec θ φ) ⬝ᵥ blochQubitVec θ φ = 1 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, blochQubitVec_apply_zero,
    blochQubitVec_apply_one, RCLike.star_def, RCLike.conj_mul]
  have hnorm_exp : ‖Complex.exp (Complex.I * ↑φ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
  rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, sq_abs, sq_abs,
    ← RCLike.ofReal_add, Real.cos_sq_add_sin_sq, RCLike.ofReal_one]

/-- Every Bloch-sphere pure state `blochQubitState θ φ` is a valid quantum density matrix. -/
theorem isDensityMatrix_blochQubitState (θ φ : ℝ) : (blochQubitState θ φ).IsDensityMatrix :=
  Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct (star_blochQubitVec_dotProduct_self θ φ)

/-- Born-rule overlap $\mathrm{Re}\,\mathrm{Tr}(|0\rangle\langle 0|\,\sigma_0(\theta,\varphi)) =
\cos^2(\theta / 2)$. -/
theorem re_trace_pureVecDensity_zero_mul_blochQubitState (θ φ : ℝ) :
    RCLike.re (Matrix.pureVecDensity ![1, 0] * blochQubitState θ φ).trace =
      Real.cos (θ / 2) ^ 2 := by
  rw [blochQubitState_def, Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
  have hdot : star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ blochQubitVec θ φ = ↑(Real.cos (θ / 2)) := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma re_trace_pureVecDensity_one_mul_blochQubitState (θ φ : ℝ) :
    RCLike.re (Matrix.pureVecDensity ![0, 1] * blochQubitState θ φ).trace =
      Real.sin (θ / 2) ^ 2 := by
  rw [blochQubitState_def, Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
  have hdot : star (![0, 1] : Fin 2 → ℂ) ⬝ᵥ blochQubitVec θ φ =
      Complex.exp (Complex.I * ↑φ) * ↑(Real.sin (θ / 2)) := by
    simp [dotProduct, Fin.sum_univ_two]
  have hnorm_exp : ‖Complex.exp (Complex.I * ↑φ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
  rw [hdot, norm_mul, hnorm_exp, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Traceless Bloch hemisphere observable
$\lambda_0 = \frac{1}{2}(|0\rangle\langle 0| - |1\rangle\langle 1|)$. -/
noncomputable def blochZObservable : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • (Matrix.pureVecDensity ![1, 0] - Matrix.pureVecDensity ![0, 1])

lemma blochZObservable_def :
    blochZObservable =
      (1 / 2 : ℝ) • (Matrix.pureVecDensity ![1, 0] - Matrix.pureVecDensity ![0, 1]) := by
  rfl

/-- Exact Bloch observable expectation identities:
$\mathrm{Re}\,\mathrm{Tr}(\lambda_0 \sigma_0(\theta, \varphi)) = \cos^2(\theta / 2) - 1 / 2 =
\frac{1}{2}\cos\theta$. -/
theorem re_trace_blochZObservable_mul_blochQubitState (θ φ : ℝ) :
    RCLike.re (blochZObservable * blochQubitState θ φ).trace = Real.cos (θ / 2) ^ 2 - 1 / 2 ∧
      Real.cos (θ / 2) ^ 2 - 1 / 2 = (1 / 2) * Real.cos θ := by
  refine ⟨?_, ?_⟩
  · rw [blochZObservable_def, smul_mul_assoc, Matrix.trace_smul, RCLike.smul_re, sub_mul,
      Matrix.trace_sub, map_sub, re_trace_pureVecDensity_zero_mul_blochQubitState,
      re_trace_pureVecDensity_one_mul_blochQubitState]
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  · have hc2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ θ (two_ne_zero' ℝ)] using Real.cos_two_mul (θ / 2)
    linarith

/-- On the open upper Bloch hemisphere $\theta \in [0, \pi / 2)$, the expectation
$\mathrm{Re}\,\mathrm{Tr}(\lambda_0 \sigma_0(\theta, \varphi))$ is strictly positive. -/
theorem re_trace_blochZObservable_pos_of_mem_upperHemisphere {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (φ : ℝ) :
    0 < RCLike.re (blochZObservable * blochQubitState θ φ).trace := by
  obtain ⟨h1, h2⟩ := re_trace_blochZObservable_mul_blochQubitState θ φ
  rw [h1, h2]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  linarith

/-- On the closed lower Bloch hemisphere $\theta \in [\pi / 2, \pi]$, the expectation
$\mathrm{Re}\,\mathrm{Tr}(\lambda_0 \sigma_0(\theta, \varphi))$ is nonpositive. -/
theorem re_trace_blochZObservable_nonpos_of_mem_lowerHemisphere {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) Real.pi) (φ : ℝ) :
    RCLike.re (blochZObservable * blochQubitState θ φ).trace ≤ 0 := by
  obtain ⟨h1, h2⟩ := re_trace_blochZObservable_mul_blochQubitState θ φ
  rw [h1, h2]
  have hcos : Real.cos θ ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [Real.pi_pos, hθ.2])
  linarith

/-- Shifted Bloch observable
$\lambda'_0 = |0\rangle\langle 0| - (1/2 + \eta)\mathbf{1} =
(1/2 - \eta)|0\rangle\langle 0| - (1/2 + \eta)|1\rangle\langle 1|$. -/
noncomputable def shiftedBlochZObservable (η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 - η) • Matrix.pureVecDensity ![1, 0] - (1 / 2 + η) • Matrix.pureVecDensity ![0, 1]

lemma shiftedBlochZObservable_def (η : ℝ) :
    shiftedBlochZObservable η =
      (1 / 2 - η) • Matrix.pureVecDensity ![1, 0] -
        (1 / 2 + η) • Matrix.pureVecDensity ![0, 1] := by
  rfl

/-- Equivalent identity-matrix form
$\lambda'_0 = |0\rangle\langle 0| - (1/2 + \eta)\mathbf{1}$. -/
theorem shiftedBlochZObservable_eq_sub_smul_one (η : ℝ) :
    shiftedBlochZObservable η =
      Matrix.pureVecDensity ![1, 0] - (1 / 2 + η) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftedBlochZObservable_def, Matrix.pureVecDensity_apply, Complex.real_smul]; ring

/-- Exact expectation of the shifted Bloch observable on `blochQubitState θ φ`:
$\mathrm{Re}\,\mathrm{Tr}(\lambda'_0 \sigma_0(\theta, \varphi)) = \frac{1}{2}\cos\theta - \eta$. -/
theorem re_trace_shiftedBlochZObservable_mul_blochQubitState (η θ φ : ℝ) :
    RCLike.re (shiftedBlochZObservable η * blochQubitState θ φ).trace =
      (1 / 2) * Real.cos θ - η := by
  rw [shiftedBlochZObservable_def, sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, map_sub, RCLike.smul_re, RCLike.smul_re,
    re_trace_pureVecDensity_zero_mul_blochQubitState,
    re_trace_pureVecDensity_one_mul_blochQubitState]
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ θ (two_ne_zero' ℝ)] using Real.cos_two_mul (θ / 2)
  have hsq : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  rw [hcos, hsq]; ring

/-- For any $\eta \ge 0$, the shifted Bloch observable $\lambda'_0$ is nonpositive on the closed
lower Bloch hemisphere $\theta \in [\pi / 2, \pi]$. -/
theorem shiftedBlochZObservable_nonpos_of_mem_lowerHemisphere {η θ : ℝ} (hη : 0 ≤ η)
    (hθ : θ ∈ Set.Icc (Real.pi / 2) Real.pi) (φ : ℝ) :
    RCLike.re (shiftedBlochZObservable η * blochQubitState θ φ).trace ≤ 0 := by
  rw [re_trace_shiftedBlochZObservable_mul_blochQubitState]
  have hcos : Real.cos θ ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [Real.pi_pos, hθ.2])
  linarith

/-- Shifted-threshold hemisphere accuracy identity: if $P(c = \mathrm{true}) = 1/2$,
$P(c = \mathrm{true} \wedge h_0 = \mathrm{false}) = p$, and
$P(c = \mathrm{false} \wedge h_0 = \mathrm{false}) = 1/2$, then `accuracy P h₀ c = 1 - p`. -/
theorem accuracy_eq_one_sub_of_upper_misclassification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (h₀ c : Ω → Bool) {p : ℝ}
    (hc : MeasurableSet {ω | c ω = true}) (hh₀ : MeasurableSet {ω | h₀ ω = false})
    (hct : P.real {ω | c ω = true} = 1 / 2)
    (herr : P.real {ω | c ω = true ∧ h₀ ω = false} = p)
    (hlow : P.real {ω | c ω = false ∧ h₀ ω = false} = 1 / 2) :
    accuracy P h₀ c = 1 - p := by
  have hpart_true : {ω | c ω = true} =
      {ω | c ω = true ∧ h₀ ω = true} ∪ {ω | c ω = true ∧ h₀ ω = false} := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; cases c ω <;> cases h₀ ω <;> simp
  have hdisj_true : Disjoint {ω | c ω = true ∧ h₀ ω = true} {ω | c ω = true ∧ h₀ ω = false} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp_all
  have hup_ok : P.real {ω | c ω = true ∧ h₀ ω = true} = 1 / 2 - p := by
    have hu := measureReal_union hdisj_true (hc.inter hh₀) (μ := P)
    rw [← hpart_true, hct, herr] at hu; linarith
  have hpart_eq : {ω | h₀ ω = c ω} =
      {ω | c ω = true ∧ h₀ ω = true} ∪ {ω | c ω = false ∧ h₀ ω = false} := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; cases c ω <;> cases h₀ ω <;> simp
  have hdisj_eq : Disjoint {ω | c ω = true ∧ h₀ ω = true} {ω | c ω = false ∧ h₀ ω = false} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp_all
  have hm_low : MeasurableSet {ω | c ω = false ∧ h₀ ω = false} := by
    have hcf : {ω | c ω = false} = {ω | c ω = true}ᶜ := by ext ω; cases c ω <;> simp
    change MeasurableSet ({ω | c ω = false} ∩ {ω | h₀ ω = false})
    rw [hcf]; exact hc.compl.inter hh₀
  rw [accuracy_def, hpart_eq, measureReal_union hdisj_eq hm_low, hup_ok, hlow]; ring

/-- Shifted-threshold accuracy when $P(c = \mathrm{true}) = 1/2$, $h_0$ misclassifies mass $p$ on
the upper hemisphere, and $h_0$ classifies every lower-hemisphere sample correctly. -/
theorem accuracy_eq_one_sub_of_lower_exact {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h₀ c : Ω → Bool) {p : ℝ}
    (hc : MeasurableSet {ω | c ω = true}) (hh₀ : MeasurableSet {ω | h₀ ω = false})
    (hct : P.real {ω | c ω = true} = 1 / 2)
    (herr : P.real {ω | c ω = true ∧ h₀ ω = false} = p)
    (hexact : ∀ ω, c ω = false → h₀ ω = false) :
    P.real {ω | c ω = false} = 1 / 2 ∧
      P.real {ω | c ω = false ∧ h₀ ω = false} = 1 / 2 ∧
      accuracy P h₀ c = 1 - p := by
  have hcf_compl : {ω | c ω = false} = {ω | c ω = true}ᶜ := by ext ω; cases c ω <;> simp
  have hcf : P.real {ω | c ω = false} = 1 / 2 := by
    have hsum := measureReal_add_measureReal_compl (μ := P) hc
    rw [probReal_univ, ← hcf_compl, hct] at hsum; linarith
  have hlow_set : {ω | c ω = false ∧ h₀ ω = false} = {ω | c ω = false} :=
    Set.ext fun ω ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hexact ω h⟩⟩
  have hlow : P.real {ω | c ω = false ∧ h₀ ω = false} = 1 / 2 := by rw [hlow_set, hcf]
  exact ⟨hcf, hlow, accuracy_eq_one_sub_of_upper_misclassification P h₀ c hc hh₀ hct herr hlow⟩

/-- Concrete realization of `accuracy_eq_one_sub_of_lower_exact` for the shifted Bloch sign
classifier $h_0(\omega) = \mathrm{decide}(0 < \mathrm{Re}\,\mathrm{Tr}(\lambda'_0 \sigma_0))$
with $\eta \ge 0$. -/
theorem accuracy_shiftedBlochZObservable_lower_exact {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ φ : Ω → ℝ) (c : Ω → Bool) {η p : ℝ}
    (hη : 0 ≤ η) (hlower : ∀ ω, c ω = false → θ ω ∈ Set.Icc (Real.pi / 2) Real.pi)
    (hc : MeasurableSet {ω | c ω = true})
    (hh₀ : MeasurableSet
      {ω | decide (0 < RCLike.re (shiftedBlochZObservable η *
        blochQubitState (θ ω) (φ ω)).trace) = false})
    (hct : P.real {ω | c ω = true} = 1 / 2)
    (herr : P.real
      {ω | c ω = true ∧
        decide (0 < RCLike.re (shiftedBlochZObservable η *
          blochQubitState (θ ω) (φ ω)).trace) = false} = p) :
    accuracy P
      (fun ω ↦ decide (0 < RCLike.re (shiftedBlochZObservable η *
        blochQubitState (θ ω) (φ ω)).trace)) c = 1 - p := by
  have hexact : ∀ ω, c ω = false →
      decide (0 < RCLike.re (shiftedBlochZObservable η *
        blochQubitState (θ ω) (φ ω)).trace) = false := fun ω hω ↦
    decide_eq_false (not_lt.mpr
      (shiftedBlochZObservable_nonpos_of_mem_lowerHemisphere hη (hlower ω hω) (φ ω)))
  exact (accuracy_eq_one_sub_of_lower_exact P _ c hc hh₀ hct herr hexact).2.2

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hadd, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun P s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma chebyshev_centered_sum_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    (c : Ω → Bool) (f : Fin d → Ω → ℝ) {ξ v : ℝ} (hξ : 0 < ξ) (E : Set Ω)
    (hsub : E ⊆ {ω | ((d : ℝ) * ξ) ^ 2 ≤ (∑ l : Fin d, (f l ω - boolSign (c ω) * ξ)) ^ 2})
    (hint : ∀ l₁ l₂, Integrable
      (fun ω ↦ (f l₁ ω - boolSign (c ω) * ξ) * (f l₂ ω - boolSign (c ω) * ξ)) P)
    (horth : ∀ l₁ l₂, l₁ ≠ l₂ →
      ∫ ω, (f l₁ ω - boolSign (c ω) * ξ) * (f l₂ ω - boolSign (c ω) * ξ) ∂P = 0)
    (hvar : ∀ l, ∫ ω, (f l ω - boolSign (c ω) * ξ) ^ 2 ∂P ≤ v) :
    P.real E ≤ v / ((d : ℝ) * ξ ^ 2) := by
  let u : Fin d → Ω → ℝ := fun l ω ↦ f l ω - boolSign (c ω) * ξ
  have hexp : (fun ω ↦ (∑ l : Fin d, u l ω) ^ 2) =
      fun ω ↦ ∑ l₁ : Fin d, ∑ l₂ : Fin d, u l₁ ω * u l₂ ω :=
    funext fun _ ↦ by rw [sq, Finset.sum_mul_sum]
  have hint_inner : ∀ l₁ : Fin d, Integrable (fun ω ↦ ∑ l₂ : Fin d, u l₁ ω * u l₂ ω) P :=
    fun l₁ ↦ integrable_finset_sum_fun P Finset.univ fun l₂ _ ↦ hint l₁ l₂
  have hint_sq : Integrable (fun ω ↦ (∑ l : Fin d, u l ω) ^ 2) P := by
    rw [hexp]; exact integrable_finset_sum_fun P Finset.univ fun l₁ _ ↦ hint_inner l₁
  have hvar_sum : ∫ ω, (∑ l : Fin d, u l ω) ^ 2 ∂P ≤ (d : ℝ) * v := by
    rw [hexp, integral_finset_sum_fun P Finset.univ fun l₁ _ ↦ hint_inner l₁]
    have hdiag : ∀ l₁ : Fin d,
        (∫ ω, (∑ l₂ : Fin d, u l₁ ω * u l₂ ω) ∂P) = ∫ ω, (u l₁ ω) ^ 2 ∂P := fun l₁ ↦ by
      rw [integral_finset_sum_fun P Finset.univ fun l₂ _ ↦ hint l₁ l₂, Finset.sum_eq_single l₁]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (sq (u l₁ ω)).symm)
      · exact fun l₂ _ hne ↦ horth l₁ l₂ hne.symm
      · exact fun hmem ↦ absurd (Finset.mem_univ l₁) hmem
    calc ∑ l₁ : Fin d, ∫ ω, (∑ l₂ : Fin d, u l₁ ω * u l₂ ω) ∂P
        = ∑ l₁ : Fin d, ∫ ω, (u l₁ ω) ^ 2 ∂P := Finset.sum_congr rfl fun l₁ _ ↦ hdiag l₁
      _ ≤ ∑ _l₁ : Fin d, v := Finset.sum_le_sum fun l₁ _ ↦ hvar l₁
      _ = (d : ℝ) * v := by simp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdξ_sq_pos : 0 < ((d : ℝ) * ξ) ^ 2 := sq_pos_of_pos (mul_pos hd_pos hξ)
  have hmarkov : ((d : ℝ) * ξ) ^ 2 * P.real E ≤ (d : ℝ) * v :=
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) hdξ_sq_pos.le).trans
      (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq (((d : ℝ) * ξ) ^ 2))).trans
      hvar_sum
  have hdiv : P.real E ≤ ((d : ℝ) * v) / ((d : ℝ) * ξ) ^ 2 := by
    rw [le_div_iff₀ hdξ_sq_pos, mul_comm]; exact hmarkov
  exact hdiv.trans_eq (by have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp [hd_ne])

/-- Chebyshev ensemble concentration for $d \ge 1$ pairwise uncorrelated weak features centered at
$\mathrm{boolSign}(c(\omega))\,\xi$ ($\xi > 0$) with variance at most $v$: the ensemble sign
classifier $h_d(\omega) = \mathrm{decide}(0 < \sum_{l=1}^d f_l(\omega))$ has classification error
at most $v / (d\,\xi^2)$. -/
theorem ensemble_error_le_of_uncorrelated_weak_features {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    (c : Ω → Bool) (f : Fin d → Ω → ℝ) {ξ v : ℝ} (hξ : 0 < ξ)
    (hm : MeasurableSet {ω | decide (0 < ∑ l : Fin d, f l ω) = c ω})
    (hint : ∀ l₁ l₂, Integrable
      (fun ω ↦ (f l₁ ω - boolSign (c ω) * ξ) * (f l₂ ω - boolSign (c ω) * ξ)) P)
    (horth : ∀ l₁ l₂, l₁ ≠ l₂ →
      ∫ ω, (f l₁ ω - boolSign (c ω) * ξ) * (f l₂ ω - boolSign (c ω) * ξ) ∂P = 0)
    (hvar : ∀ l, ∫ ω, (f l ω - boolSign (c ω) * ξ) ^ 2 ∂P ≤ v) :
    1 - accuracy P (fun ω ↦ decide (0 < ∑ l : Fin d, f l ω)) c ≤ v / ((d : ℝ) * ξ ^ 2) := by
  set S : Set Ω := {ω | decide (0 < ∑ l : Fin d, f l ω) = c ω}
  have herr_eq : 1 - accuracy P (fun ω ↦ decide (0 < ∑ l : Fin d, f l ω)) c = P.real Sᶜ := by
    have hsum := measureReal_add_measureReal_compl (μ := P) hm
    rw [probReal_univ] at hsum; rw [accuracy_def]; linarith
  rw [herr_eq]
  refine chebyshev_centered_sum_prob_le P hd c f hξ Sᶜ (fun ω hω ↦ ?_) hint horth hvar
  simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdξ_pos : 0 < (d : ℝ) * ξ := mul_pos (Nat.cast_pos.mpr hd) hξ
  cases hc : c ω
  · rw [hc] at hω
    have hgt : 0 < ∑ l : Fin d, f l ω := by simpa [decide_eq_true_eq] using hω
    simp only [boolSign_false]; nlinarith
  · rw [hc] at hω
    have hle : ∑ l : Fin d, f l ω ≤ 0 := by simpa [decide_eq_false_iff_not] using hω
    simp only [boolSign_true, one_mul]; nlinarith

/-- Under sign-reversing perturbations $f'_l(\omega) = -f_l(\omega)$ on $d \ge 1$ uncorrelated weak
features, the ensemble sign classifier collapses to corrupted-instance robust accuracy
$\tilde{A} \le v / (d\,\xi^2)$. -/
theorem ensemble_ciRobustAccuracy_le_of_sign_reversed_features {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    (c : Ω → Bool) (f : Fin d → Ω → ℝ) {ξ v : ℝ} (hξ : 0 < ξ)
    (hint : ∀ l₁ l₂, Integrable
      (fun ω ↦ (f l₁ ω - boolSign (c ω) * ξ) * (f l₂ ω - boolSign (c ω) * ξ)) P)
    (horth : ∀ l₁ l₂, l₁ ≠ l₂ →
      ∫ ω, (f l₁ ω - boolSign (c ω) * ξ) * (f l₂ ω - boolSign (c ω) * ξ) ∂P = 0)
    (hvar : ∀ l, ∫ ω, (f l ω - boolSign (c ω) * ξ) ^ 2 ∂P ≤ v) :
    ciRobustAccuracy P (fun ω ↦ decide (0 < ∑ l : Fin d, -f l ω)) c ≤ v / ((d : ℝ) * ξ ^ 2) := by
  rw [ciRobustAccuracy_def]
  refine chebyshev_centered_sum_prob_le P hd c f hξ
    {ω | decide (0 < ∑ l : Fin d, -f l ω) = c ω} (fun ω hω ↦ ?_) hint horth hvar
  simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib] at hω ⊢
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdξ_pos : 0 < (d : ℝ) * ξ := mul_pos (Nat.cast_pos.mpr hd) hξ
  cases hc : c ω
  · rw [hc] at hω
    have hge : 0 ≤ ∑ l : Fin d, f l ω := by
      have hnot : ¬ (0 < -∑ l : Fin d, f l ω) := of_decide_eq_false hω
      linarith
    simp only [boolSign_false]; nlinarith
  · rw [hc] at hω
    have hlt : ∑ l : Fin d, f l ω < 0 := by
      have hpos : 0 < -∑ l : Fin d, f l ω := of_decide_eq_true hω
      linarith
    simp only [boolSign_true, one_mul]; nlinarith

/-- Exact complementary identity $\tilde{A} = 1 - A$ between clean accuracy and sign-reversed
corrupted-instance robust accuracy whenever the ensemble sum avoids the zero decision boundary. -/
theorem ensemble_ciRobustAccuracy_eq_one_sub_accuracy_of_sign_reversed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (c : Ω → Bool) (f : Fin d → Ω → ℝ)
    (hm : MeasurableSet {ω | decide (0 < ∑ l : Fin d, f l ω) = c ω})
    (hne : ∀ ω, ∑ l : Fin d, f l ω ≠ 0) :
    ciRobustAccuracy P (fun ω ↦ decide (0 < ∑ l : Fin d, -f l ω)) c =
      1 - accuracy P (fun ω ↦ decide (0 < ∑ l : Fin d, f l ω)) c := by
  have hset : {ω | decide (0 < ∑ l : Fin d, -f l ω) = c ω} =
      {ω | decide (0 < ∑ l : Fin d, f l ω) = c ω}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.sum_neg_distrib]
    rcases lt_trichotomy (∑ l : Fin d, f l ω) 0 with hlt | heq | hgt
    · have h1 : 0 < -∑ l : Fin d, f l ω := by linarith
      have h2 : ¬ (0 < ∑ l : Fin d, f l ω) := by linarith
      cases c ω <;> simp [h1, h2]
    · exact absurd heq (hne ω)
    · have h1 : ¬ (0 < -∑ l : Fin d, f l ω) := by linarith
      cases c ω <;> simp [h1, hgt]
  have hsum := measureReal_add_measureReal_compl (μ := P) hm
  rw [probReal_univ] at hsum
  rw [ciRobustAccuracy_def, accuracy_def, hset]; linarith

/-- As the ensemble dimension $d \to \infty$, the Chebyshev upper bound $v / (d\,\xi^2)$ converges
to $0$ for all $v, \xi \in \mathbb{R}$. -/
theorem tendsto_ensemble_variance_bound_zero (v ξ : ℝ) :
    Filter.Tendsto (fun d : ℕ ↦ v / ((d : ℝ) * ξ ^ 2)) Filter.atTop (nhds 0) := by
  have heq : (fun d : ℕ ↦ v / ((d : ℝ) * ξ ^ 2)) = fun d : ℕ ↦ (v / ξ ^ 2) * ((d : ℝ)⁻¹) :=
    funext fun d ↦ by rw [mul_comm (d : ℝ) (ξ ^ 2), div_mul_eq_div_div, div_eq_mul_inv]
  rw [heq, ← mul_zero (v / ξ ^ 2)]
  exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

end BlochAndWeakFeatures

/-! ### 4. Linear and Lipschitz Nonlinear Feature Loss Bounds -/

section FeatureLossDecomposition

/-- Additive feature loss decomposition: when clean and perturbed losses decompose as finite sums
across features $l \in \iota$, the global expected loss difference equals the sum of componentwise
expected loss differences. -/
theorem additive_loss_tradeoff_decomposition {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (lossClean lossPert : ι → Ω → ℝ)
    (hClean : ∀ l, Integrable (lossClean l) P) (hPert : ∀ l, Integrable (lossPert l) P) :
    (∫ ω, (∑ l : ι, lossClean l ω) ∂P) - (∫ ω, (∑ l : ι, lossPert l ω) ∂P) =
      ∑ l : ι, ((∫ ω, lossClean l ω ∂P) - (∫ ω, lossPert l ω ∂P)) := by
  rw [integral_finset_sum_fun P Finset.univ fun l _ ↦ hClean l,
    integral_finset_sum_fun P Finset.univ fun l _ ↦ hPert l, ← Finset.sum_sub_distrib]

private lemma sum_sub_sum_pert_eq_two_mul_nonRobust {ι State : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) (H : ι → State → ℝ) (N : State → State) (s : State)
    (hR : ∀ l ∈ R, H l (N s) = H l s) (hRc : ∀ l ∈ Rᶜ, H l (N s) = -H l s) :
    (∑ l : ι, H l s) - (∑ l : ι, H l (N s)) = 2 * ∑ l ∈ Rᶜ, H l s := by
  have h1 : ∑ l : ι, H l s = (∑ l ∈ R, H l s) + (∑ l ∈ Rᶜ, H l s) :=
    (Finset.sum_add_sum_compl R fun l ↦ H l s).symm
  have h2 : ∑ l : ι, H l (N s) = (∑ l ∈ R, H l s) - (∑ l ∈ Rᶜ, H l s) := by
    rw [← Finset.sum_add_sum_compl R fun l ↦ H l (N s),
      Finset.sum_congr rfl fun l hl ↦ hR l hl,
      Finset.sum_congr rfl fun l hl ↦ hRc l hl, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h1, h2]; ring

/-- Exact linear-loss trade-off identity under a partition of features into invariant features $R$
($H_l(N(\sigma)) = H_l(\sigma)$) and sign-reversing non-robust features $R^c$
($H_l(N(\sigma)) = -H_l(\sigma)$): the clean-to-perturbed expected linear loss gap equals twice the
magnitude of the expected non-robust correlation. -/
theorem linear_feature_loss_diff_eq {Ω State ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (P : Measure Ω) (R : Finset ι)
    (c : Ω → ℝ) (H : ι → State → ℝ) (N : State → State) (σ : Ω → State)
    (hR : ∀ ω, ∀ l ∈ R, H l (N (σ ω)) = H l (σ ω))
    (hRc : ∀ ω, ∀ l ∈ Rᶜ, H l (N (σ ω)) = -H l (σ ω))
    (hintClean : Integrable (fun ω ↦ -c ω * ∑ l : ι, H l (σ ω)) P)
    (hintPert : Integrable (fun ω ↦ -c ω * ∑ l : ι, H l (N (σ ω))) P) :
    |(∫ ω, (-c ω * ∑ l : ι, H l (σ ω)) ∂P) - (∫ ω, (-c ω * ∑ l : ι, H l (N (σ ω))) ∂P)| =
      2 * |∫ ω, c ω * (∑ l ∈ Rᶜ, H l (σ ω)) ∂P| := by
  rw [← integral_sub hintClean hintPert]
  have hcongr : (fun ω ↦ (-c ω * ∑ l : ι, H l (σ ω)) - (-c ω * ∑ l : ι, H l (N (σ ω)))) =
      fun ω ↦ (-2 : ℝ) * (c ω * ∑ l ∈ Rᶜ, H l (σ ω)) := funext fun ω ↦ by
    calc (-c ω * ∑ l : ι, H l (σ ω)) - (-c ω * ∑ l : ι, H l (N (σ ω)))
        = -c ω * ((∑ l : ι, H l (σ ω)) - (∑ l : ι, H l (N (σ ω)))) := by ring
      _ = -c ω * (2 * ∑ l ∈ Rᶜ, H l (σ ω)) := by
          rw [sum_sub_sum_pert_eq_two_mul_nonRobust R H N (σ ω) (hR ω) (hRc ω)]
      _ = (-2 : ℝ) * (c ω * ∑ l ∈ Rᶜ, H l (σ ω)) := by ring
  rw [hcongr, integral_const_mul, abs_mul]; norm_num

/-- Sharp $K$-Lipschitz nonlinear feature loss bound: for any $K$-Lipschitz map $g : \mathbb{R} \to
\mathbb{R}$ under feature partition $(R, R^c)$,
$|\mathbf{E}[g(c \sum_l H_l(\sigma))] - \mathbf{E}[g(c \sum_l H_l(N(\sigma)))]| \le
2K\,\mathbf{E}[|c \sum_{l \in R^c} H_l(\sigma)|]$. -/
theorem lipschitz_feature_loss_diff_le {Ω State ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (P : Measure Ω) (R : Finset ι)
    (c : Ω → ℝ) (H : ι → State → ℝ) (N : State → State) (σ : Ω → State)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g)
    (hR : ∀ ω, ∀ l ∈ R, H l (N (σ ω)) = H l (σ ω))
    (hRc : ∀ ω, ∀ l ∈ Rᶜ, H l (N (σ ω)) = -H l (σ ω))
    (hintClean : Integrable (fun ω ↦ g (c ω * ∑ l : ι, H l (σ ω))) P)
    (hintPert : Integrable (fun ω ↦ g (c ω * ∑ l : ι, H l (N (σ ω)))) P)
    (hintNonRob : Integrable (fun ω ↦ c ω * ∑ l ∈ Rᶜ, H l (σ ω)) P) :
    |(∫ ω, g (c ω * ∑ l : ι, H l (σ ω)) ∂P) -
        (∫ ω, g (c ω * ∑ l : ι, H l (N (σ ω))) ∂P)| ≤
      2 * (K : ℝ) * ∫ ω, |c ω * ∑ l ∈ Rᶜ, H l (σ ω)| ∂P := by
  rw [← integral_sub hintClean hintPert, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ ω, ‖g (c ω * ∑ l : ι, H l (σ ω)) - g (c ω * ∑ l : ι, H l (N (σ ω)))‖ ≤
      (2 * (K : ℝ)) * |c ω * ∑ l ∈ Rᶜ, H l (σ ω)| := fun ω ↦ by
    have hlip := hg.dist_le_mul (c ω * ∑ l : ι, H l (σ ω)) (c ω * ∑ l : ι, H l (N (σ ω)))
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hdiff : c ω * (∑ l : ι, H l (σ ω)) - c ω * (∑ l : ι, H l (N (σ ω))) =
        2 * (c ω * ∑ l ∈ Rᶜ, H l (σ ω)) := by
      calc c ω * (∑ l : ι, H l (σ ω)) - c ω * (∑ l : ι, H l (N (σ ω)))
          = c ω * ((∑ l : ι, H l (σ ω)) - (∑ l : ι, H l (N (σ ω)))) := by ring
        _ = c ω * (2 * ∑ l ∈ Rᶜ, H l (σ ω)) := by
            rw [sum_sub_sum_pert_eq_two_mul_nonRobust R H N (σ ω) (hR ω) (hRc ω)]
        _ = 2 * (c ω * ∑ l ∈ Rᶜ, H l (σ ω)) := by ring
    rw [hdiff, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hlip
    rw [Real.norm_eq_abs]; linarith
  calc ∫ ω, ‖g (c ω * ∑ l : ι, H l (σ ω)) - g (c ω * ∑ l : ι, H l (N (σ ω)))‖ ∂P
      ≤ ∫ ω, (2 * (K : ℝ)) * |c ω * ∑ l ∈ Rᶜ, H l (σ ω)| ∂P :=
        integral_mono (hintClean.sub hintPert).norm (hintNonRob.abs.const_mul _) hpt
    _ = 2 * (K : ℝ) * ∫ ω, |c ω * ∑ l ∈ Rᶜ, H l (σ ω)| ∂P := integral_const_mul _ _

/-- Sharp $K$-Lipschitz nonlinear feature loss bound for negated margin argument
$g(-c(\omega)\sum_l H_l(\sigma(\omega)))$. -/
theorem lipschitz_neg_feature_loss_diff_le {Ω State ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (P : Measure Ω) (R : Finset ι)
    (c : Ω → ℝ) (H : ι → State → ℝ) (N : State → State) (σ : Ω → State)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g)
    (hR : ∀ ω, ∀ l ∈ R, H l (N (σ ω)) = H l (σ ω))
    (hRc : ∀ ω, ∀ l ∈ Rᶜ, H l (N (σ ω)) = -H l (σ ω))
    (hintClean : Integrable (fun ω ↦ g (-c ω * ∑ l : ι, H l (σ ω))) P)
    (hintPert : Integrable (fun ω ↦ g (-c ω * ∑ l : ι, H l (N (σ ω)))) P)
    (hintNonRob : Integrable (fun ω ↦ c ω * ∑ l ∈ Rᶜ, H l (σ ω)) P) :
    |(∫ ω, g (-c ω * ∑ l : ι, H l (σ ω)) ∂P) -
        (∫ ω, g (-c ω * ∑ l : ι, H l (N (σ ω))) ∂P)| ≤
      2 * (K : ℝ) * ∫ ω, |c ω * ∑ l ∈ Rᶜ, H l (σ ω)| ∂P := by
  have hnegInt : Integrable (fun ω ↦ (-c ω) * ∑ l ∈ Rᶜ, H l (σ ω)) P :=
    hintNonRob.neg.congr (Filter.Eventually.of_forall fun _ ↦ (neg_mul _ _).symm)
  have h := lipschitz_feature_loss_diff_le P R (fun ω ↦ -c ω) H N σ hg hR hRc
    hintClean hintPert hnegInt
  simpa only [neg_mul, abs_neg] using h

/-- When the non-robust correlation $c(\omega)\sum_{l\in R^c} H_l(\sigma(\omega))$ is pointwise
nonnegative, the absolute value commutes outside the integral. -/
theorem lipschitz_feature_loss_diff_le_abs_integral_of_nonneg {Ω State ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (P : Measure Ω) (R : Finset ι)
    (c : Ω → ℝ) (H : ι → State → ℝ) (N : State → State) (σ : Ω → State)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g)
    (hR : ∀ ω, ∀ l ∈ R, H l (N (σ ω)) = H l (σ ω))
    (hRc : ∀ ω, ∀ l ∈ Rᶜ, H l (N (σ ω)) = -H l (σ ω))
    (hsign : ∀ ω, 0 ≤ c ω * ∑ l ∈ Rᶜ, H l (σ ω))
    (hintClean : Integrable (fun ω ↦ g (c ω * ∑ l : ι, H l (σ ω))) P)
    (hintPert : Integrable (fun ω ↦ g (c ω * ∑ l : ι, H l (N (σ ω)))) P)
    (hintNonRob : Integrable (fun ω ↦ c ω * ∑ l ∈ Rᶜ, H l (σ ω)) P) :
    2 * (K : ℝ) * ∫ ω, |c ω * ∑ l ∈ Rᶜ, H l (σ ω)| ∂P =
        2 * (K : ℝ) * |∫ ω, c ω * ∑ l ∈ Rᶜ, H l (σ ω) ∂P| ∧
      |(∫ ω, g (c ω * ∑ l : ι, H l (σ ω)) ∂P) -
          (∫ ω, g (c ω * ∑ l : ι, H l (N (σ ω))) ∂P)| ≤
        2 * (K : ℝ) * |∫ ω, c ω * ∑ l ∈ Rᶜ, H l (σ ω) ∂P| := by
  have heq : (∫ ω, |c ω * ∑ l ∈ Rᶜ, H l (σ ω)| ∂P) = |∫ ω, c ω * ∑ l ∈ Rᶜ, H l (σ ω) ∂P| := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ abs_of_nonneg (hsign ω)),
      abs_of_nonneg (integral_nonneg hsign)]
  exact ⟨by rw [heq], heq ▸
    lipschitz_feature_loss_diff_le P R c H N σ hg hR hRc hintClean hintPert hintNonRob⟩

/-- When the non-robust correlation $c(\omega)\sum_{l\in R^c} H_l(\sigma(\omega))$ is pointwise
nonpositive, the absolute value likewise commutes outside the integral. -/
theorem lipschitz_feature_loss_diff_le_abs_integral_of_nonpos {Ω State ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (P : Measure Ω) (R : Finset ι)
    (c : Ω → ℝ) (H : ι → State → ℝ) (N : State → State) (σ : Ω → State)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g)
    (hR : ∀ ω, ∀ l ∈ R, H l (N (σ ω)) = H l (σ ω))
    (hRc : ∀ ω, ∀ l ∈ Rᶜ, H l (N (σ ω)) = -H l (σ ω))
    (hsign : ∀ ω, c ω * ∑ l ∈ Rᶜ, H l (σ ω) ≤ 0)
    (hintClean : Integrable (fun ω ↦ g (c ω * ∑ l : ι, H l (σ ω))) P)
    (hintPert : Integrable (fun ω ↦ g (c ω * ∑ l : ι, H l (N (σ ω)))) P)
    (hintNonRob : Integrable (fun ω ↦ c ω * ∑ l ∈ Rᶜ, H l (σ ω)) P) :
    2 * (K : ℝ) * ∫ ω, |c ω * ∑ l ∈ Rᶜ, H l (σ ω)| ∂P =
        2 * (K : ℝ) * |∫ ω, c ω * ∑ l ∈ Rᶜ, H l (σ ω) ∂P| ∧
      |(∫ ω, g (c ω * ∑ l : ι, H l (σ ω)) ∂P) -
          (∫ ω, g (c ω * ∑ l : ι, H l (N (σ ω))) ∂P)| ≤
        2 * (K : ℝ) * |∫ ω, c ω * ∑ l ∈ Rᶜ, H l (σ ω) ∂P| := by
  have heq : (∫ ω, |c ω * ∑ l ∈ Rᶜ, H l (σ ω)| ∂P) = |∫ ω, c ω * ∑ l ∈ Rᶜ, H l (σ ω) ∂P| := by
    have hpt : (fun ω ↦ |c ω * ∑ l ∈ Rᶜ, H l (σ ω)|) =
        fun ω ↦ -(c ω * ∑ l ∈ Rᶜ, H l (σ ω)) := funext fun ω ↦ abs_of_nonpos (hsign ω)
    have hle : ∫ ω, c ω * ∑ l ∈ Rᶜ, H l (σ ω) ∂P ≤ 0 :=
      integral_nonpos_of_ae (Filter.Eventually.of_forall hsign)
    rw [hpt, integral_neg, abs_of_nonpos hle]
  exact ⟨by rw [heq], heq ▸
    lipschitz_feature_loss_diff_le P R c H N σ hg hR hRc hintClean hintPert hintNonRob⟩

/-- Genuine 2-qubit counterexample to pulling the absolute value outside the expectation in the
$K$-Lipschitz nonlinear feature loss bound: on `Bool` under the uniform distribution with
$g = |\cdot|$ (`LipschitzWith 1 abs`), $\iota = \mathrm{Fin}\,2$, $R = \{0\}$, $c \equiv 1$,
linear quantum features $H_0(\sigma(\mathrm{true})) = 1$, $H_0(\sigma(\mathrm{false})) = 0$,
$H_1(\sigma(\mathrm{true})) = 1$, $H_1(\sigma(\mathrm{false})) = -1$, and Pauli-$X$ bit-flip
channel $N$ on the second qubit, all partition hypotheses hold and
$|\mathbf{E}[g(c\sum_l H_l(\sigma))] - \mathbf{E}[g(c\sum_l H_l(N(\sigma)))]| = 1$, whereas
$2 \cdot 1 \cdot |\mathbf{E}[c \sum_{l \in R^c} H_l(\sigma)]| = 0 < 1$. -/
theorem counterexample_example12_lipschitz_abs :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (σ : Bool → Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)
      (N : (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) →
        Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)
      (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ → ℝ)
      (c : Bool → ℝ),
      let R : Finset (Fin 2) := {0}
      let g : ℝ → ℝ := abs
      (∀ ω, (σ ω).1.IsDensityMatrix ∧ (σ ω).2.IsDensityMatrix) ∧
      (∀ ω, (N (σ ω)).1.IsDensityMatrix ∧ (N (σ ω)).2.IsDensityMatrix) ∧
      LipschitzWith 1 g ∧
      H 0 (σ true) = 1 ∧ H 0 (σ false) = 0 ∧ H 1 (σ true) = 1 ∧ H 1 (σ false) = -1 ∧
      (∀ ω, ∀ l ∈ R, H l (N (σ ω)) = H l (σ ω)) ∧
      (∀ ω, ∀ l ∈ Rᶜ, H l (N (σ ω)) = -H l (σ ω)) ∧
      |(∫ ω, g (c ω * ∑ l : Fin 2, H l (σ ω)) ∂P) -
          (∫ ω, g (c ω * ∑ l : Fin 2, H l (N (σ ω))) ∂P)| = 1 ∧
      2 * ((1 : ℝ≥0) : ℝ) * |∫ ω, c ω * (∑ l ∈ Rᶜ, H l (σ ω)) ∂P| = 0 ∧
      2 * ((1 : ℝ≥0) : ℝ) * |∫ ω, c ω * (∑ l ∈ Rᶜ, H l (σ ω)) ∂P| <
        |(∫ ω, g (c ω * ∑ l : Fin 2, H l (σ ω)) ∂P) -
          (∫ ω, g (c ω * ∑ l : Fin 2, H l (N (σ ω))) ∂P)| := by
  let σ : Bool → Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
    fun b ↦ if b then (proj0, proj0) else (proj1, proj1)
  let N : (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) →
      Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
    fun s ↦ (s.1, TauCeti.pauli ![1, 0, 0] * s.2 * (TauCeti.pauli ![1, 0, 0])ᴴ)
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ → ℝ :=
    ![fun s ↦ linearQuantumFeature proj0 s.1,
      fun s ↦ linearQuantumFeature (TauCeti.pauli ![0, 0, 1]) s.2]
  let c : Bool → ℝ := fun _ ↦ 1
  have hlip_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y
  have hgap :
      |(∫ ω, |c ω * ∑ l : Fin 2, H l (σ ω)| ∂uniformBool.toMeasure) -
          (∫ ω, |c ω * ∑ l : Fin 2, H l (N (σ ω))| ∂uniformBool.toMeasure)| = 1 := by
    rw [uniformBool_integral_eq, uniformBool_integral_eq]
    simp only [c, σ, N, ↓reduceIte, Bool.false_eq_true, pauliX_conj_proj0, pauliX_conj_proj1,
      Fin.sum_univ_two, H, Matrix.cons_val_zero, Matrix.cons_val_one, linearQuantumFeature_apply,
      RCLike.re_to_complex, re_trace_proj0_mul_proj0, re_trace_proj0_mul_proj1,
      re_trace_pauliZ_mul_proj0, re_trace_pauliZ_mul_proj1]
    norm_num
  have hrhs0 :
      2 * ((1 : ℝ≥0) : ℝ) *
        |∫ ω, c ω * (∑ l ∈ ({0} : Finset (Fin 2))ᶜ, H l (σ ω)) ∂uniformBool.toMeasure| = 0 := by
    rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide, uniformBool_integral_eq]
    simp only [c, σ, ↓reduceIte, Bool.false_eq_true, Finset.sum_singleton, H,
      Matrix.cons_val_one, Matrix.cons_val_zero, linearQuantumFeature_apply, RCLike.re_to_complex,
      re_trace_pauliZ_mul_proj0, re_trace_pauliZ_mul_proj1]
    norm_num
  refine ⟨uniformBool.toMeasure, inferInstance, σ, N, H, c, ?_, ?_, hlip_abs,
    by simp [H, σ, re_trace_proj0_mul_proj0], by simp [H, σ, re_trace_proj0_mul_proj1],
    by simp [H, σ, re_trace_pauliZ_mul_proj0], by simp [H, σ, re_trace_pauliZ_mul_proj1],
    ?_, ?_, hgap, hrhs0, by linarith⟩
  · intro ω; cases ω <;>
      first | exact ⟨isDensityMatrix_proj0, isDensityMatrix_proj0⟩
            | exact ⟨isDensityMatrix_proj1, isDensityMatrix_proj1⟩
  · intro ω; cases ω <;>
      simp only [N, σ, ↓reduceIte, Bool.false_eq_true, pauliX_conj_proj0, pauliX_conj_proj1] <;>
      first | exact ⟨isDensityMatrix_proj0, isDensityMatrix_proj1⟩
            | exact ⟨isDensityMatrix_proj1, isDensityMatrix_proj0⟩
  · intro ω l hl; rw [Finset.mem_singleton.mp hl]; simp [H, N]
  · intro ω l hl
    have hl1 : l = 1 := by
      fin_cases l
      · exact absurd (Finset.mem_singleton_self 0) (Finset.mem_compl.mp hl)
      · rfl
    rw [hl1]; cases ω
    · simp [H, N, σ, pauliX_conj_proj1, re_trace_pauliZ_mul_proj0, re_trace_pauliZ_mul_proj1]
    · simp [H, N, σ, pauliX_conj_proj0, re_trace_pauliZ_mul_proj0, re_trace_pauliZ_mul_proj1]

end FeatureLossDecomposition

/-! ### 5. Dynamical Systems Stability and Minimax Adversarial Training -/

section DynamicalStabilityAndMinimax

section GradientFlowAndNODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gradient-flow Lyapunov identity: if $L$ has Fréchet derivative $\langle g, \cdot \rangle$ at
$\theta(t)$ and $\theta'(t) = -g$, the chain rule gives
$\frac{d}{dt} L(\theta(t)) = -\|g\|^2 \le 0$. -/
theorem hasDerivAt_comp_loss_gradientFlow {L : E → ℝ} {θ : ℝ → E} {g : E} {t : ℝ}
    (hgrad : HasFDerivAt L (innerSL ℝ g) (θ t)) (hflow : HasDerivAt θ (-g) t) :
    HasDerivAt (L ∘ θ) (-‖g‖ ^ 2) t ∧ -‖g‖ ^ 2 ≤ 0 := by
  refine ⟨?_, neg_nonpos.mpr (sq_nonneg _)⟩
  convert hgrad.comp_hasDerivAt t hflow using 1
  rw [innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Hilbert-space specialization of `hasDerivAt_comp_loss_gradientFlow` in terms of
`HasGradientAt`. -/
theorem hasDerivAt_comp_loss_gradientFlow_of_hasGradientAt [CompleteSpace E]
    {L : E → ℝ} {θ : ℝ → E} {g : E} {t : ℝ}
    (hgrad : HasGradientAt L g (θ t)) (hflow : HasDerivAt θ (-g) t) :
    HasDerivAt (L ∘ θ) (-‖g‖ ^ 2) t ∧ -‖g‖ ^ 2 ≤ 0 := by
  refine ⟨?_, neg_nonpos.mpr (sq_nonneg _)⟩
  convert hgrad.hasFDerivAt.comp_hasDerivAt t hflow using 1
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Monotonicity of loss along a continuous-time gradient flow on $[0, T]$ ($T \ge 0$): if $L$ has
Fréchet derivative $\langle \nabla L(\theta(t)), \cdot \rangle$ at $\theta(t)$ and
$\theta'(t) = -\nabla L(\theta(t))$ on $[0, T]$, then $L(\theta(T)) \le L(\theta(0))$. -/
theorem loss_le_of_gradientFlow {L : E → ℝ} {θ gradL : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hgrad : ∀ t ∈ Set.Icc 0 T, HasFDerivAt L (innerSL ℝ (gradL t)) (θ t))
    (hflow : ∀ t ∈ Set.Icc 0 T, HasDerivAt θ (-gradL t) t) : L (θ T) ≤ L (θ 0) := by
  have hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (L ∘ θ) (-‖gradL t‖ ^ 2) t :=
    fun t ht ↦ (hasDerivAt_comp_loss_gradientFlow (hgrad t ht) (hflow t ht)).1
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _)) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT

/-- Hilbert-space specialization of `loss_le_of_gradientFlow` in terms of `HasGradientAt`. -/
theorem loss_le_of_gradientFlow_of_hasGradientAt [CompleteSpace E]
    {L : E → ℝ} {θ gradL : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hgrad : ∀ t ∈ Set.Icc 0 T, HasGradientAt L (gradL t) (θ t))
    (hflow : ∀ t ∈ Set.Icc 0 T, HasDerivAt θ (-gradL t) t) : L (θ T) ≤ L (θ 0) := by
  have hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (L ∘ θ) (-‖gradL t‖ ^ 2) t :=
    fun t ht ↦ (hasDerivAt_comp_loss_gradientFlow_of_hasGradientAt (hgrad t ht) (hflow t ht)).1
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _)) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT

/-- Controlled learning dynamics Lyapunov derivative: if $L$ has Fréchet derivative
$\langle g, \cdot \rangle$ at $\theta(t)$ and $\theta'(t) = -g + u$, the chain rule gives
$\frac{d}{dt} L(\theta(t)) = -\|g\|^2 + \langle g, u \rangle$, which is nonpositive whenever
$\langle g, u \rangle \le \|g\|^2$. -/
theorem hasDerivAt_comp_loss_controlledDynamics {L : E → ℝ} {θ : ℝ → E} {g u : E} {t : ℝ}
    (hgrad : HasFDerivAt L (innerSL ℝ g) (θ t)) (hctrl : HasDerivAt θ (-g + u) t) :
    HasDerivAt (L ∘ θ) (-‖g‖ ^ 2 + inner ℝ g u) t ∧
      (inner ℝ g u ≤ ‖g‖ ^ 2 → -‖g‖ ^ 2 + inner ℝ g u ≤ 0) := by
  refine ⟨?_, fun hle ↦ by linarith⟩
  convert hgrad.comp_hasDerivAt t hctrl using 1
  rw [innerSL_apply_apply, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Hilbert-space specialization of `hasDerivAt_comp_loss_controlledDynamics` in terms of
`HasGradientAt`. -/
theorem hasDerivAt_comp_loss_controlledDynamics_of_hasGradientAt [CompleteSpace E]
    {L : E → ℝ} {θ : ℝ → E} {g u : E} {t : ℝ}
    (hgrad : HasGradientAt L g (θ t)) (hctrl : HasDerivAt θ (-g + u) t) :
    HasDerivAt (L ∘ θ) (-‖g‖ ^ 2 + inner ℝ g u) t ∧
      (inner ℝ g u ≤ ‖g‖ ^ 2 → -‖g‖ ^ 2 + inner ℝ g u ≤ 0) := by
  refine ⟨?_, fun hle ↦ by linarith⟩
  convert hgrad.hasFDerivAt.comp_hasDerivAt t hctrl using 1
  rw [InnerProductSpace.toDual_apply_apply, inner_add_right, inner_neg_right,
    real_inner_self_eq_norm_sq]

/-- Dissipative contraction of continuous-depth neural ODE trajectories: if $h_1, h_2 : \mathbb{R}
\to E$ satisfy $h_i'(t) = f_i(t)$ on $[0, T]$ ($T \ge 0$) and the dissipative monotonicity
condition $\langle f_1(t) - f_2(t), h_1(t) - h_2(t) \rangle \le 0$ holds on $[0, T]$, then
$\|h_1(T) - h_2(T)\| \le \|h_1(0) - h_2(0)\|$. -/
theorem node_contractive_of_dissipative {h₁ h₂ f₁ f₂ : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hd₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt h₁ (f₁ t) t)
    (hd₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt h₂ (f₂ t) t)
    (hdiss : ∀ t ∈ Set.Icc 0 T, inner ℝ (f₁ t - f₂ t) (h₁ t - h₂ t) ≤ 0) :
    ‖h₁ T - h₂ T‖ ≤ ‖h₁ 0 - h₂ 0‖ := by
  let φ : ℝ → ℝ := fun t ↦ ‖h₁ t - h₂ t‖ ^ 2
  have hφ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt φ (2 * inner ℝ (h₁ t - h₂ t) (f₁ t - f₂ t)) t :=
    fun t ht ↦ ((hd₁ t ht).sub (hd₂ t ht)).norm_sq
  have hant : AntitoneOn φ (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by have hd := hdiss t (interior_subset ht); rw [real_inner_comm] at hd; linarith)
  have habs : |‖h₁ T - h₂ T‖| ≤ |‖h₁ 0 - h₂ 0‖| := sq_le_sq.mp (hant ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

end GradientFlowAndNODE

section NodeStability

/-- Counterexample showing nonpositive Jacobian eigenvalue real parts alone do not ensure
contractive or non-expansive NODE trajectories (`main.tex` L1013): $\dot{h} = J h$ on
`EuclideanSpace ℝ (Fin 2)` with nilpotent $J = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
has only eigenvalue $0$ ($\mathrm{Re}(\mu) \le 0$), yet $h_1(t) = t e_0 + e_1$, $h_2(t) = 0$
grow strictly and unboundedly. -/
theorem counterexample_node_jacobian_eigenvalues_nonexpansive :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    ∃ (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (h₁ h₂ : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ x i, f x i = (J *ᵥ x.ofLp) i) ∧
      (∀ x, HasFDerivAt (fun y ↦ f y) f x) ∧
      (∀ μ : ℂ, ∀ v : Fin 2 → ℂ, v ≠ 0 →
        (J.map Complex.ofReal) *ᵥ v = μ • v → μ = 0 ∧ μ.re ≤ 0) ∧
      (∀ μ : ℂ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J.map Complex.ofReal).det = 0 → μ = 0) ∧
      (∀ t, HasDerivAt h₁ (f (h₁ t)) t) ∧
      (∀ t, HasDerivAt h₂ (f (h₂ t)) t) ∧
      (∀ T > 0, ‖h₁ 0 - h₂ 0‖ < ‖h₁ T - h₂ T‖) ∧
      Filter.Tendsto (fun T ↦ ‖h₁ T - h₂ T‖) Filter.atTop Filter.atTop := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (innerSL ℝ e₁).smulRight e₀
  let h₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀ + e₁
  let h₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₁]
  have he_inner : inner ℝ e₀ e₁ = 0 := by simp [PiLp.inner_apply, e₀, e₁]
  have hf_apply : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
      f x i = ((!![(0 : ℝ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) i := by
    intro x i
    have hix : inner ℝ e₁ x = x 1 := by simp [PiLp.inner_apply, e₁]
    fin_cases i <;>
      simp [f, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hix, e₀,
        Matrix.mulVec, dotProduct]
  have hnorm_sq : ∀ t : ℝ, ‖h₁ t - h₂ t‖ ^ 2 = t ^ 2 + 1 := fun t ↦ by
    have hdiff : h₁ t - h₂ t = t • e₀ + e₁ := sub_zero _
    rw [hdiff, norm_add_sq_real, norm_smul, he₀_norm, he₁_norm, inner_smul_left, he_inner,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  refine ⟨f, h₁, h₂, hf_apply, fun x ↦ f.hasFDerivAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ v hv heig
    by_contra h
    have hμ : μ ≠ 0 := fun h0 ↦ h ⟨h0, by simp [h0]⟩
    have hv1 : v 1 = 0 := by
      have hrow1 := congr_fun heig 1
      simp [Matrix.mulVec, dotProduct] at hrow1
      exact hrow1.resolve_left hμ
    have hv0 : v 0 = 0 := by
      have hrow0 := congr_fun heig 0
      simp [Matrix.mulVec, dotProduct, hv1] at hrow0
      exact hrow0.resolve_left hμ
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  · intro μ hdet
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
      Complex.ofReal_one, smul_eq_mul] at hdet
    norm_num at hdet
    exact hdet
  · intro t
    have hd : HasDerivAt h₁ ((1 : ℝ) • e₀) t := (hasDerivAt_id t).smul_const e₀ |>.add_const e₁
    have hfe : f (h₁ t) = (1 : ℝ) • e₀ := by
      ext i; rw [hf_apply]
      fin_cases i <;> simp [h₁, e₀, e₁, Matrix.mulVec, dotProduct]
    exact hfe.symm ▸ hd
  · intro t; simpa [h₂] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  · intro T hT
    have hsq_lt : ‖h₁ 0 - h₂ 0‖ ^ 2 < ‖h₁ T - h₂ T‖ ^ 2 := by rw [hnorm_sq 0, hnorm_sq T]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt
  · refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T _
    have hsq : T ^ 2 ≤ ‖h₁ T - h₂ T‖ ^ 2 := by rw [hnorm_sq T]; linarith
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Repaired Lipschitz NODE input-perturbation stability (`main.tex` L1015): if $f(\sigma, t,
\cdot)$ is $K$-Lipschitz on state space $E$, trajectories $h_1, h_2$ satisfy
$\dot{h}_1 = f(\sigma, t, h_1)$ and $\dot{h}_2 = f(N(\sigma), t, h_2)$ on $[0, T]$, and
$\mathrm{dist}(f(N(\sigma), t, h_2(t)), f(\sigma, t, h_2(t))) \le \varepsilon$, then
$\mathrm{dist}(h_1(t), h_2(t)) \le \mathrm{gronwallBound}\,\delta\,K\,\varepsilon\,t$
on $[0, T]$. -/
theorem node_lipschitz_input_perturbation_bound {E State : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State → ℝ → E → E} {σ : State} {N : State → State}
    {h₁ h₂ : ℝ → E} {K : ℝ≥0} {ε δ T : ℝ}
    (hLip : ∀ t, LipschitzWith K (f σ t))
    (hd₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt h₁ (f σ t (h₁ t)) t)
    (hd₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt h₂ (f (N σ) t (h₂ t)) t)
    (hPert : ∀ t ∈ Set.Ico 0 T, dist (f (N σ) t (h₂ t)) (f σ t (h₂ t)) ≤ ε)
    (hInit : dist (h₁ 0) (h₂ 0) ≤ δ) :
    ∀ t ∈ Set.Icc 0 T, dist (h₁ t) (h₂ t) ≤ gronwallBound δ (K : ℝ) ε t := by
  intro t ht
  have hbound := dist_le_of_approx_trajectories_ODE hLip
    (fun s hs ↦ (hd₁ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd₁ s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s _ ↦ by rw [dist_self])
    (fun s hs ↦ (hd₂ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd₂ s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    hPert hInit t ht
  simpa only [zero_add, sub_zero] using hbound

/-- Closed-form exponential Grönwall bound for `node_lipschitz_input_perturbation_bound` under
identical initial states $h_1(0) = h_2(0)$ and positive Lipschitz constant $K > 0$. -/
theorem node_lipschitz_input_perturbation_bound_of_eq_init {E State : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State → ℝ → E → E} {σ : State} {N : State → State}
    {h₁ h₂ : ℝ → E} {K : ℝ≥0} (hK : 0 < (K : ℝ)) {ε T : ℝ}
    (hLip : ∀ t, LipschitzWith K (f σ t))
    (hd₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt h₁ (f σ t (h₁ t)) t)
    (hd₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt h₂ (f (N σ) t (h₂ t)) t)
    (hPert : ∀ t ∈ Set.Ico 0 T, dist (f (N σ) t (h₂ t)) (f σ t (h₂ t)) ≤ ε)
    (hInit : h₁ 0 = h₂ 0) :
    ∀ t ∈ Set.Icc 0 T,
      dist (h₁ t) (h₂ t) ≤ ε / (K : ℝ) * (Real.exp ((K : ℝ) * t) - 1) := by
  intro t ht
  have h := node_lipschitz_input_perturbation_bound hLip hd₁ hd₂ hPert (δ := 0)
    (by simp [hInit]) t ht
  rw [gronwallBound_of_K_ne_0 hK.ne'] at h
  dsimp only at h
  rwa [zero_mul, zero_add] at h

/-- Counterexample refuting the literal multiplicative Lipschitz inequality in `main.tex` L1015:
even for the $1$-Lipschitz vector field $f(\sigma, t, h) = h$, zero input perturbation
$N(\sigma) = \sigma$ forces $L\,\|h_1 - h_2\|\,\|f(N(\sigma)) - f(\sigma)\| = 0$ for every $L$,
while $L = 1$ also fails for $f(\sigma, t, h) = h + \sigma$ with $N(\sigma) = \sigma + 1/2$. -/
theorem counterexample_node_literal_lipschitz_product :
    (∃ (f : ℝ → ℝ → ℝ → ℝ) (N : ℝ → ℝ) (σ t h₁ h₂ : ℝ),
      (∀ σ' t', LipschitzWith 1 (f σ' t')) ∧ N σ = σ ∧
      ∀ L : ℝ, ¬ (‖f σ t h₁ - f σ t h₂‖ ≤ L * ‖h₁ - h₂‖ * ‖f (N σ) t h₁ - f σ t h₁‖)) ∧
    (∃ (f : ℝ → ℝ → ℝ → ℝ) (N : ℝ → ℝ) (σ t h₁ h₂ : ℝ),
      (∀ σ' t', LipschitzWith 1 (f σ' t')) ∧ ‖f (N σ) t h₁ - f σ t h₁‖ = 1 / 2 ∧
      ¬ (‖f σ t h₁ - f σ t h₂‖ ≤ 1 * ‖h₁ - h₂‖ * ‖f (N σ) t h₁ - f σ t h₁‖)) := by
  refine ⟨⟨fun _ _ h ↦ h, id, 0, 0, 1, 0, fun _ _ ↦ LipschitzWith.id, rfl, fun L ↦ by simp⟩,
    ⟨fun σ _ h ↦ h + σ, fun σ ↦ σ + 1 / 2, 0, 0, 1, 0, fun _ _ ↦ ?_, by norm_num, by norm_num⟩⟩
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  simp [Real.dist_eq]

end NodeStability

section MinimaxAdversarialTraining

variable {Ω Θ State C Δ : Type*}

/-- Pointwise worst-case adversarial loss $\sup_{\delta \in \Delta} l(\theta, N_\delta(s), y)$. -/
noncomputable def advWorstCaseLoss (l : Θ → State → C → ℝ) (N : Δ → State → State)
    (θ : Θ) (s : State) (y : C) : ℝ :=
  ⨆ δ, l θ (N δ s) y

lemma advWorstCaseLoss_def (l : Θ → State → C → ℝ) (N : Δ → State → State) :
    advWorstCaseLoss l N = fun θ s y ↦ ⨆ δ, l θ (N δ s) y := by rfl

@[simp, grind =]
lemma advWorstCaseLoss_apply (l : Θ → State → C → ℝ) (N : Δ → State → State)
    (θ : Θ) (s : State) (y : C) :
    advWorstCaseLoss l N θ s y = ⨆ δ, l θ (N δ s) y := by rfl

/-- Minimax adversarial training risk
$\inf_{\theta \in \Theta_{\mathrm{set}}} \mathbf{E}_{\omega \sim P}
[\sup_{\delta \in \Delta} l(\theta, N_\delta(\sigma(\omega)), c(\omega))]$. -/
noncomputable def minimaxAdvRisk [MeasurableSpace Ω] (P : Measure Ω) (Θset : Set Θ)
    (l : Θ → State → C → ℝ) (N : Δ → State → State) (σ : Ω → State) (c : Ω → C) : ℝ :=
  sInf ((fun θ ↦ ∫ ω, advWorstCaseLoss l N θ (σ ω) (c ω) ∂P) '' Θset)

lemma minimaxAdvRisk_def [MeasurableSpace Ω] (P : Measure Ω) (Θset : Set Θ)
    (l : Θ → State → C → ℝ) (N : Δ → State → State) (σ : Ω → State) (c : Ω → C) :
    minimaxAdvRisk P Θset l N σ c =
      sInf ((fun θ ↦ ∫ ω, advWorstCaseLoss l N θ (σ ω) (c ω) ∂P) '' Θset) := by rfl

/-- When the perturbation family contains an identity perturbation $N_{\delta_0} = \mathrm{id}$,
the clean global loss at parameter $\theta$ is bounded above by the expected adversarial worst-case
loss. -/
theorem globalLoss_le_expected_advWorstCaseLoss [MeasurableSpace Ω]
    (P : Measure Ω) (l : Θ → State → C → ℝ) (N : Δ → State → State)
    (θ : Θ) (σ : Ω → State) (c : Ω → C) (hid : ∃ δ₀, ∀ s, N δ₀ s = s)
    (hbdd : ∀ ω, BddAbove (Set.range fun δ ↦ l θ (N δ (σ ω)) (c ω)))
    (hintClean : Integrable (fun ω ↦ l θ (σ ω) (c ω)) P)
    (hintAdv : Integrable (fun ω ↦ advWorstCaseLoss l N θ (σ ω) (c ω)) P) :
    globalLoss P (l θ) σ c ≤ ∫ ω, advWorstCaseLoss l N θ (σ ω) (c ω) ∂P := by
  obtain ⟨δ₀, hδ₀⟩ := hid; rw [globalLoss_def]
  refine integral_mono hintClean hintAdv fun ω ↦ ?_
  conv_lhs => rw [← hδ₀ (σ ω)]
  rw [advWorstCaseLoss_apply]
  exact le_ciSup (hbdd ω) δ₀

/-- Over any nonempty parameter set $\Theta_{\mathrm{set}}$, optimal clean risk is bounded above by
the minimax adversarial risk whenever an identity perturbation is included. -/
theorem sInf_globalLoss_le_minimaxAdvRisk [MeasurableSpace Ω]
    (P : Measure Ω) (Θset : Set Θ) (hΘ : Θset.Nonempty)
    (l : Θ → State → C → ℝ) (N : Δ → State → State) (σ : Ω → State) (c : Ω → C)
    (hid : ∃ δ₀, ∀ s, N δ₀ s = s)
    (hbddClean : BddBelow ((fun θ ↦ globalLoss P (l θ) σ c) '' Θset))
    (hbdd : ∀ θ ∈ Θset, ∀ ω, BddAbove (Set.range fun δ ↦ l θ (N δ (σ ω)) (c ω)))
    (hintClean : ∀ θ ∈ Θset, Integrable (fun ω ↦ l θ (σ ω) (c ω)) P)
    (hintAdv : ∀ θ ∈ Θset, Integrable (fun ω ↦ advWorstCaseLoss l N θ (σ ω) (c ω)) P) :
    sInf ((fun θ ↦ globalLoss P (l θ) σ c) '' Θset) ≤ minimaxAdvRisk P Θset l N σ c := by
  rw [minimaxAdvRisk_def]; refine le_csInf (hΘ.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact (csInf_le hbddClean ⟨θ, hθ, rfl⟩).trans
    (globalLoss_le_expected_advWorstCaseLoss P l N θ σ c hid (hbdd θ hθ)
      (hintClean θ hθ) (hintAdv θ hθ))

/-- For a singleton perturbation index type `[Unique Δ]`, the expected worst-case adversarial loss
coincides with the corrupted-instance robust loss `ciRobustLoss`. -/
theorem expected_advWorstCaseLoss_eq_ciRobustLoss_of_unique [MeasurableSpace Ω] [Unique Δ]
    (P : Measure Ω) (l : Θ → State → C → ℝ) (N : Δ → State → State)
    (θ : Θ) (σ : Ω → State) (c : State → C) :
    (∫ ω, advWorstCaseLoss l N θ (σ ω) (c (σ ω)) ∂P) = ciRobustLoss P (l θ) (N default) σ c := by
  rw [ciRobustLoss_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [advWorstCaseLoss_apply, ciSup_unique])

end MinimaxAdversarialTraining

end DynamicalStabilityAndMinimax

end Papers.arxiv_2602_15079
