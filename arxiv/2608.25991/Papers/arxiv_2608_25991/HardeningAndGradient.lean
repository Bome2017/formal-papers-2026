module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huilong Ren, "Plasticity as Directional
   Stationarity: Yielding, Flow, and Hardening from One Functional", arXiv:2608.25991 (v1),
   https://arxiv.org/abs/2608.25991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2608_25991.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hardening, Multiple Directions, Gradients, and Two-Surface Plasticity

Variational derivations of plastic dissipation, coupled and kinematic hardening laws (including
multi-backstress Armstrong--Frederick/Chaboche dynamic recovery and Voce/power-law isotropic
resistances), Koiter active-set normality, multi-field Gauss--Green gradient plasticity with
natural micro-free and essential micro-hard boundary conditions, active-set consistency matrices,
and the two-surface tension--compression prototype, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_25991.active_dissipation_balance`,
  `Papers.arxiv_2608_25991.dissipated_work_eq_threshold_sum`,
  `Papers.arxiv_2608_25991.dissipated_work_nonneg`: dissipation identity and nonnegativity over
  KKT-admissible multi-mechanism plastic variations.
- `Papers.arxiv_2608_25991.coupledHardeningEnergy`,
  `Papers.arxiv_2608_25991.coupledResistance`,
  `Papers.arxiv_2608_25991.hasDerivAt_coupledHardeningEnergy`: symmetric quadratic coupled and
  latent hardening potential and partial-derivative resistance formula.
- `Papers.arxiv_2608_25991.relativeStress`,
  `Papers.arxiv_2608_25991.chabocheKinematicEnergy`,
  `Papers.arxiv_2608_25991.chabocheRecoveryCost`,
  `Papers.arxiv_2608_25991.voceIsotropicStress`,
  `Papers.arxiv_2608_25991.chaboche_armstrong_frederick_work`,
  `Papers.arxiv_2608_25991.chaboche_reduced_yield_force`: multi-backstress Chaboche storage,
  Frobenius gradient, nonnegative recovery cost, and Armstrong--Frederick work cancellation.
- `Papers.arxiv_2608_25991.voceResistanceDensity`,
  `Papers.arxiv_2608_25991.powerResistanceDensity`,
  `Papers.arxiv_2608_25991.hasDerivAt_voceResistanceDensity`,
  `Papers.arxiv_2608_25991.hasDerivAt_powerResistanceDensity`,
  `Papers.arxiv_2608_25991.koiter_active_sum`: canonical scalar hardening densities and Koiter
  active-set conic normality reduction.
- `Papers.arxiv_2608_25991.gradientFlux`,
  `Papers.arxiv_2608_25991.gradientEffectiveResistance`,
  `Papers.arxiv_2608_25991.gradientMicrotraction`,
  `Papers.arxiv_2608_25991.multifieldGradientForce`,
  `Papers.arxiv_2608_25991.fderivDivergence_smul`,
  `Papers.arxiv_2608_25991.gradient_variation_integration_by_parts`,
  `Papers.arxiv_2608_25991.multifield_directional_variation`,
  `Papers.arxiv_2608_25991.ball3_multifield_directional_variation`,
  `Papers.arxiv_2608_25991.activeConsistencyMatrix`: multi-field gradient variation via
  `MeasureTheory.IsGaussGreenBoundaryDomain`, 3D ball instantiation, single-field Laplacian
  specialization, and active-set consistency matrix.
- `Papers.arxiv_2608_25991.twoSurfaceDensity`,
  `Papers.arxiv_2608_25991.twoSurfaceTensionForce`,
  `Papers.arxiv_2608_25991.twoSurfaceCompressionForce`,
  `Papers.arxiv_2608_25991.twoSurface_variational_kkt_iff`,
  `Papers.arxiv_2608_25991.twoSurface_independent_latent_witness`: two-surface
  tension--compression decomposition, KKT equivalence, single-variable collapse, and latent
  hardening witness.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`, §3.1–§3.4):
  `\label{sec:obstruction}`, `\label{eq:ss_two_surface_KKT}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open MeasureTheory Matrix Elasticity Metric
open scoped Matrix.Norms.Frobenius InnerProductSpace Gradient

/-! ### 1. Plastic Dissipation (§3.1) -/

/-- On an active mechanism ($F_a = 0$) with $R_a = \sigma_{0a} + Q_a$, the net generalized
plastic work minus energetic hardening force equals the rate-independent threshold $\sigma_{0a}$. -/
theorem active_dissipation_balance {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (σ₀ Q : ιA → ℝ) {a : ιA}
    (hact : multiReducedForce X M (fun b ↦ σ₀ b + Q b) a = 0) :
    (∑ I, ⟪X I, M I a⟫_ℝ) - Q a = σ₀ a := by
  rw [multiReducedForce_apply] at hact
  linarith

/-- Over any KKT-admissible plastic variation, the dissipated work
$\delta\mathcal{W}^{\mathrm{d}} = \sum_a (\mathcal{X} \bullet \mathcal{M}_a - Q_a)\,\delta\lambda_a$
reduces to the rate-independent threshold sum $\sum_a \sigma_{0a}\,\delta\lambda_a$. -/
theorem dissipated_work_eq_threshold_sum {ιI ιA : Type*} [Fintype ιI] [Fintype ιA]
    {Z : ιI → Type*} [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (σ₀ Q δlam : ιA → ℝ)
    (hKKT : IsDirectionalKKT (multiReducedForce X M (fun b ↦ σ₀ b + Q b)) δlam) :
    ∑ a, ((∑ I, ⟪X I, M I a⟫_ℝ) - Q a) * δlam a = ∑ a, σ₀ a * δlam a := by
  rw [isDirectionalKKT_iff] at hKKT
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcomp := hKKT.2.2 a
  rw [multiReducedForce_apply] at hcomp
  linarith

/-- Nonnegativity of plastic dissipation $\delta\mathcal{W}^{\mathrm{d}} \ge 0$ over any
KKT-admissible variation when all directional thresholds satisfy $\sigma_{0a} \ge 0$. -/
theorem dissipated_work_nonneg {ιI ιA : Type*} [Fintype ιI] [Fintype ιA]
    {Z : ιI → Type*} [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (σ₀ Q δlam : ιA → ℝ)
    (hσ₀ : ∀ a, 0 ≤ σ₀ a)
    (hKKT : IsDirectionalKKT (multiReducedForce X M (fun b ↦ σ₀ b + Q b)) δlam) :
    0 ≤ ∑ a, ((∑ I, ⟪X I, M I a⟫_ℝ) - Q a) * δlam a := by
  rw [dissipated_work_eq_threshold_sum X M σ₀ Q δlam hKKT]
  rw [isDirectionalKKT_iff] at hKKT
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hσ₀ a) (hKKT.2.1 a)

/-- Under rate parameterization $\delta\lambda_a = \dot\lambda_a\,\delta t$ with KKT-admissible
rates $\dot\lambda_a$, dissipated work factors into $\delta t$ times the dissipation rate. -/
theorem dissipated_work_rate_param {ιI ιA : Type*} [Fintype ιI] [Fintype ιA]
    {Z : ιI → Type*} [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (σ₀ Q dlam : ιA → ℝ) (δt : ℝ) (hδt : 0 ≤ δt)
    (hKKT : IsDirectionalKKT (multiReducedForce X M (fun b ↦ σ₀ b + Q b)) dlam) :
    ∑ a, ((∑ I, ⟪X I, M I a⟫_ℝ) - Q a) * (dlam a * δt) =
      (∑ a, σ₀ a * dlam a) * δt := by
  have hKKT' : IsDirectionalKKT (multiReducedForce X M (fun b ↦ σ₀ b + Q b))
      (fun a ↦ dlam a * δt) := by
    rw [isDirectionalKKT_iff] at hKKT ⊢
    refine ⟨hKKT.1, fun a ↦ mul_nonneg (hKKT.2.1 a) hδt, fun a ↦ ?_⟩
    rw [← mul_assoc, hKKT.2.2 a, zero_mul]
  rw [dissipated_work_eq_threshold_sum X M σ₀ Q _ hKKT', Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc (σ₀ a) (dlam a) δt).symm

/-! ### 2. Coupled Hardening, Chaboche Recovery, and Koiter Normality (§3.2) -/

/-- Quadratic coupled and latent hardening energy
$H(\lambda) = \frac{1}{2} \lambda^{\mathsf{T}} H_{\mathrm{mat}} \lambda$. -/
noncomputable def coupledHardeningEnergy {ιA : Type*} [Fintype ιA]
    (Hmat : Matrix ιA ιA ℝ) (lam : ιA → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct lam (Hmat *ᵥ lam)

theorem coupledHardeningEnergy_def {ιA : Type*} [Fintype ιA] (Hmat : Matrix ιA ιA ℝ) :
    coupledHardeningEnergy Hmat = fun lam ↦ (1 / 2 : ℝ) * dotProduct lam (Hmat *ᵥ lam) := by rfl

@[simp, grind =]
theorem coupledHardeningEnergy_apply {ιA : Type*} [Fintype ιA]
    (Hmat : Matrix ιA ιA ℝ) (lam : ιA → ℝ) :
    coupledHardeningEnergy Hmat lam = (1 / 2 : ℝ) * dotProduct lam (Hmat *ᵥ lam) := by rfl

/-- Coupled linear resistance vector $R_a = \sigma_{0a} + (H_{\mathrm{mat}} \lambda)_a$. -/
def coupledResistance {ιA : Type*} [Fintype ιA]
    (σ₀ : ιA → ℝ) (Hmat : Matrix ιA ιA ℝ) (lam : ιA → ℝ) (a : ιA) : ℝ :=
  σ₀ a + (Hmat *ᵥ lam) a

theorem coupledResistance_def {ιA : Type*} [Fintype ιA]
    (σ₀ : ιA → ℝ) (Hmat : Matrix ιA ιA ℝ) (lam : ιA → ℝ) :
    coupledResistance σ₀ Hmat lam = fun a ↦ σ₀ a + (Hmat *ᵥ lam) a := by rfl

@[simp, grind =]
theorem coupledResistance_apply {ιA : Type*} [Fintype ιA]
    (σ₀ : ιA → ℝ) (Hmat : Matrix ιA ιA ℝ) (lam : ιA → ℝ) (a : ιA) :
    coupledResistance σ₀ Hmat lam a = σ₀ a + (Hmat *ᵥ lam) a := by rfl

/-- Explicit index-sum expansion $R_a = \sigma_{0a} + \sum_b H_{ab} \lambda_b$. -/
theorem coupledResistance_eq_sum {ιA : Type*} [Fintype ιA]
    (σ₀ : ιA → ℝ) (Hmat : Matrix ιA ιA ℝ) (lam : ιA → ℝ) (a : ιA) :
    coupledResistance σ₀ Hmat lam a = σ₀ a + ∑ b, Hmat a b * lam b := by
  simp [coupledResistance_apply, mulVec, dotProduct]

/-- Coordinate derivative $\partial_{\lambda_a} (\frac{1}{2} \lambda^{\mathsf{T}} H \lambda) =
(H \lambda)_a$ for a symmetric hardening matrix $H$. -/
theorem hasDerivAt_coupledHardeningEnergy {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {Hmat : Matrix ιA ιA ℝ} (hSymm : Hmat.IsSymm) (lam : ιA → ℝ) (a : ιA) :
    HasDerivAt (fun t ↦ coupledHardeningEnergy Hmat (Function.update lam a t))
      ((Hmat *ᵥ lam) a) (lam a) := by
  let e : ιA → ℝ := Pi.single a 1
  have hupd : ∀ t : ℝ, Function.update lam a t = lam + (t - lam a) • e := by
    intro t
    ext b
    by_cases hba : b = a
    · subst hba; simp [e]
    · simp [e, hba]
  have hexp : ∀ t : ℝ, coupledHardeningEnergy Hmat (Function.update lam a t) =
      coupledHardeningEnergy Hmat lam + (t - lam a) * (Hmat *ᵥ lam) a +
        (1 / 2 : ℝ) * Hmat a a * (t - lam a) ^ 2 := by
    intro t
    rw [coupledHardeningEnergy_apply, coupledHardeningEnergy_apply, hupd t]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    have he_right : dotProduct e (Hmat *ᵥ lam) = (Hmat *ᵥ lam) a := by simp [e]
    have he_left : dotProduct lam (Hmat *ᵥ e) = (Hmat *ᵥ lam) a := by
      rw [dotProduct_mulVec, ← hSymm.eq]
      simp [e, vecMul, dotProduct, mulVec, Pi.single_apply, mul_comm, hSymm.apply]
    have hee : dotProduct e (Hmat *ᵥ e) = Hmat a a := by simp [e]
    rw [he_right, he_left, hee]
    ring
  simp_rw [hexp]
  have hsub : HasDerivAt (fun t : ℝ ↦ t - lam a) 1 (lam a) := (hasDerivAt_id (lam a)).sub_const _
  have h1 : HasDerivAt (fun t : ℝ ↦ coupledHardeningEnergy Hmat lam +
      (t - lam a) * (Hmat *ᵥ lam) a) ((Hmat *ᵥ lam) a) (lam a) := by
    simpa using (hsub.mul_const ((Hmat *ᵥ lam) a)).const_add (coupledHardeningEnergy Hmat lam)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Hmat a a * (t - lam a) ^ 2) 0 (lam a) := by
    simpa using (hsub.pow 2).const_mul ((1 / 2 : ℝ) * Hmat a a)
  convert h1.add h2 using 1
  simp

/-- Coupled resistance $R_a = \sigma_{0a} + \partial_{\lambda_a} H(\lambda)$ obtained by partial
differentiation of `coupledHardeningEnergy`. -/
theorem coupledResistance_eq_deriv {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (σ₀ : ιA → ℝ) {Hmat : Matrix ιA ιA ℝ} (hSymm : Hmat.IsSymm) (lam : ιA → ℝ) (a : ιA) :
    σ₀ a + deriv (fun t ↦ coupledHardeningEnergy Hmat (Function.update lam a t)) (lam a) =
      coupledResistance σ₀ Hmat lam a := by
  rw [(hasDerivAt_coupledHardeningEnergy hSymm lam a).deriv, coupledResistance_apply]

/-- Deviatoric relative stress $\xi = \mathrm{dev}\,\sigma - \sum_r \beta_r$ with respect to a
family of kinematic backstresses $\beta_r$. -/
noncomputable def relativeStress {ιB ι : Type*} [Fintype ιB] [Fintype ι] [DecidableEq ι]
    (σ : Matrix ι ι ℝ) (β : ιB → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  deviatoric σ - ∑ r, β r

theorem relativeStress_def {ιB ι : Type*} [Fintype ιB] [Fintype ι] [DecidableEq ι] :
    (relativeStress : Matrix ι ι ℝ → (ιB → Matrix ι ι ℝ) → Matrix ι ι ℝ) =
      fun σ β ↦ deviatoric σ - ∑ r, β r := by rfl

@[simp, grind =]
theorem relativeStress_apply {ιB ι : Type*} [Fintype ιB] [Fintype ι] [DecidableEq ι]
    (σ : Matrix ι ι ℝ) (β : ιB → Matrix ι ι ℝ) :
    relativeStress σ β = deviatoric σ - ∑ r, β r := by rfl

/-- When every backstress $\beta_r$ is traceless on a nonempty index set, `relativeStress` is
traceless. -/
theorem trace_relativeStress {ιB ι : Type*} [Fintype ιB] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ : Matrix ι ι ℝ) {β : ιB → Matrix ι ι ℝ} (hβ : ∀ r, (β r).trace = 0) :
    (relativeStress σ β).trace = 0 := by
  rw [relativeStress_apply, trace_sub, trace_deviatoric, trace_sum]
  simp [hβ]

/-- Multi-backstress Chaboche kinematic storage energy
$\psi^{\mathrm{kin}}(\alpha) = \sum_i \frac{3}{4 C_i} \alpha_i : \alpha_i$. -/
noncomputable def chabocheKinematicEnergy {ιB ι : Type*} [Fintype ιB] [Fintype ι]
    (C : ιB → ℝ) (α : ιB → Matrix ι ι ℝ) : ℝ :=
  ∑ i, (3 / (4 * C i)) * ⟪α i, α i⟫_ℝ

theorem chabocheKinematicEnergy_def {ιB ι : Type*} [Fintype ιB] [Fintype ι] (C : ιB → ℝ) :
    (chabocheKinematicEnergy C : (ιB → Matrix ι ι ℝ) → ℝ) =
      fun α ↦ ∑ i, (3 / (4 * C i)) * ⟪α i, α i⟫_ℝ := by rfl

@[simp, grind =]
theorem chabocheKinematicEnergy_apply {ιB ι : Type*} [Fintype ιB] [Fintype ι]
    (C : ιB → ℝ) (α : ιB → Matrix ι ι ℝ) :
    chabocheKinematicEnergy C α = ∑ i, (3 / (4 * C i)) * ⟪α i, α i⟫_ℝ := by rfl

/-- Dynamic-recovery directional dissipation cost
$D_{\mathrm{rec}}(\alpha) = \sum_i \frac{3 \gamma_i}{2 C_i} \alpha_i : \alpha_i$. -/
noncomputable def chabocheRecoveryCost {ιB ι : Type*} [Fintype ιB] [Fintype ι]
    (C γ : ιB → ℝ) (α : ιB → Matrix ι ι ℝ) : ℝ :=
  ∑ i, (3 * γ i / (2 * C i)) * ⟪α i, α i⟫_ℝ

theorem chabocheRecoveryCost_def {ιB ι : Type*} [Fintype ιB] [Fintype ι] (C γ : ιB → ℝ) :
    (chabocheRecoveryCost C γ : (ιB → Matrix ι ι ℝ) → ℝ) =
      fun α ↦ ∑ i, (3 * γ i / (2 * C i)) * ⟪α i, α i⟫_ℝ := by rfl

@[simp, grind =]
theorem chabocheRecoveryCost_apply {ιB ι : Type*} [Fintype ιB] [Fintype ι]
    (C γ : ιB → ℝ) (α : ιB → Matrix ι ι ℝ) :
    chabocheRecoveryCost C γ α = ∑ i, (3 * γ i / (2 * C i)) * ⟪α i, α i⟫_ℝ := by rfl

/-- Armstrong--Frederick backstress tangent direction
$\mathcal{M}_{\alpha_i} = \frac{2}{3} C_i N - \gamma_i \alpha_i$. -/
noncomputable def armstrongFrederickTangent {ι : Type*} (Ci γi : ℝ)
    (N αi : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((2 / 3 : ℝ) * Ci) • N - γi • αi

theorem armstrongFrederickTangent_def {ι : Type*} (Ci γi : ℝ) :
    (armstrongFrederickTangent Ci γi : Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun N αi ↦ ((2 / 3 : ℝ) * Ci) • N - γi • αi := by rfl

@[simp, grind =]
theorem armstrongFrederickTangent_apply {ι : Type*} (Ci γi : ℝ)
    (N αi : Matrix ι ι ℝ) :
    armstrongFrederickTangent Ci γi N αi = ((2 / 3 : ℝ) * Ci) • N - γi • αi := by rfl

/-- Saturating Voce isotropic hardening stress $R(p) = Q (1 - e^{-b p})$. -/
noncomputable def voceIsotropicStress (Q b p : ℝ) : ℝ :=
  Q * (1 - Real.exp (-b * p))

theorem voceIsotropicStress_def (Q b : ℝ) :
    voceIsotropicStress Q b = fun p ↦ Q * (1 - Real.exp (-b * p)) := by rfl

@[simp, grind =]
theorem voceIsotropicStress_apply (Q b p : ℝ) :
    voceIsotropicStress Q b p = Q * (1 - Real.exp (-b * p)) := by rfl

/-- Componentwise Frobenius gradient of the $i$-th Chaboche backstress energy mode
$A \mapsto \frac{3}{4 C_i} \langle A, A \rangle_{\mathrm{F}}$ equals $\frac{3}{2 C_i} \alpha_i$. -/
theorem hasGradientAt_chabocheMode {ιB ι : Type*} [Fintype ι]
    (C : ιB → ℝ) (α : ιB → Matrix ι ι ℝ) (i : ιB) :
    HasGradientAt (fun A : Matrix ι ι ℝ ↦ (3 / (4 * C i)) * ⟪A, A⟫_ℝ)
      ((3 / (2 * C i)) • α i) (α i) := by
  rw [hasGradientAt_iff_isLittleO]
  have h1 : ∀ B : Matrix ι ι ℝ,
      (3 / (4 * C i)) * ⟪B, B⟫_ℝ - (3 / (4 * C i)) * ⟪α i, α i⟫_ℝ -
          ⟪(3 / (2 * C i)) • α i, B - α i⟫_ℝ =
        (3 / (4 * C i)) * ‖B - α i‖ ^ 2 := fun B ↦ by
    rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, inner_sub_right,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm B (α i)]
    ring
  refine Asymptotics.isLittleO_norm_right.mp ?_
  have h0 : (fun B : Matrix ι ι ℝ ↦ (3 / (4 * C i)) * ‖B - α i‖ ^ 2) =o[nhds (α i)]
      fun B ↦ ‖B - α i‖ :=
    ((Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto
      ((continuous_id.sub (continuous_const (y := α i))).norm.tendsto' (α i) _
        (by simp))).const_mul_left (3 / (4 * C i))
  exact h0.congr_left fun B ↦ (h1 B).symm

/-- Nonnegativity of `chabocheRecoveryCost` when $C_i > 0$ and $\gamma_i \ge 0$. -/
theorem chabocheRecoveryCost_nonneg {ιB ι : Type*} [Fintype ιB] [Fintype ι]
    {C γ : ιB → ℝ} (hC : ∀ i, 0 < C i) (hγ : ∀ i, 0 ≤ γ i) (α : ιB → Matrix ι ι ℝ) :
    0 ≤ chabocheRecoveryCost C γ α := by
  rw [chabocheRecoveryCost_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ real_inner_self_nonneg
  exact div_nonneg (mul_nonneg (by norm_num) (hγ i)) (mul_nonneg (by norm_num) (hC i).le)

/-- Armstrong--Frederick directional work identity: pairing stress $\sigma$ with the von Mises
normal $N(\xi)$ and conjugate backstress forces $-\frac{3}{2 C_i}\alpha_i$ with
$\frac{2}{3} C_i N(\xi) - \gamma_i \alpha_i$ yields $q(\xi) + D_{\mathrm{rec}}(\alpha)$. -/
theorem chaboche_armstrong_frederick_work {ιB ι : Type*} [Fintype ιB] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (σ : Matrix ι ι ℝ) {C γ : ιB → ℝ}
    {α : ιB → Matrix ι ι ℝ} (hC : ∀ i, C i ≠ 0) (hα : ∀ i, (α i).trace = 0)
    (hq : 0 < vonMisesStress (relativeStress σ α)) :
    let ξ := relativeStress σ α
    let N := vonMisesNormal ξ
    ⟪σ, N⟫_ℝ +
        ∑ i, ⟪-((3 / (2 * C i)) • α i),
          armstrongFrederickTangent (C i) (γ i) N (α i)⟫_ℝ =
      vonMisesStress ξ + chabocheRecoveryCost C γ α := by
  intro ξ N
  have hξ_tr : ξ.trace = 0 := trace_relativeStress σ hα
  have hN_tr : N.trace = 0 := by
    change (vonMisesNormal ξ).trace = 0
    rw [vonMisesNormal_apply, trace_smul, hξ_tr, smul_zero]
  have hN_dev : deviatoric N = N := deviatoric_eq_self_iff.mpr hN_tr
  have hσN : ⟪σ, N⟫_ℝ = ⟪deviatoric σ, N⟫_ℝ := by
    rw [← hN_dev, frobenius_inner_deviatoric_right]
  have hsum : ∀ i,
      ⟪-((3 / (2 * C i)) • α i), armstrongFrederickTangent (C i) (γ i) N (α i)⟫_ℝ =
        -⟪α i, N⟫_ℝ + (3 * γ i / (2 * C i)) * ⟪α i, α i⟫_ℝ := by
    intro i
    rw [armstrongFrederickTangent_apply, inner_neg_left, inner_sub_right,
      Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
    have ht1 : ⟪α i, ((2 / 3 : ℝ) * C i) • N⟫_ℝ = ((2 / 3 : ℝ) * C i) * ⟪α i, N⟫_ℝ := by
      rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
        real_inner_comm]
    have ht2 : ⟪α i, γ i • α i⟫_ℝ = γ i * ⟪α i, α i⟫_ℝ := by
      rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
    rw [ht1, ht2]
    have hCi : C i ≠ 0 := hC i
    field_simp [hCi]
    ring
  simp_rw [hsum]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← chabocheRecoveryCost_apply, hσN]
  have hcombine : ⟪deviatoric σ, N⟫_ℝ + (-(∑ i, ⟪α i, N⟫_ℝ) + chabocheRecoveryCost C γ α) =
      ⟪ξ, N⟫_ℝ + chabocheRecoveryCost C γ α := by
    have hξ_def : ξ = deviatoric σ - ∑ i, α i := relativeStress_apply σ α
    rw [hξ_def, inner_sub_left, sum_inner]
    ring
  rw [hcombine]
  have hξN : ⟪ξ, N⟫_ℝ = vonMisesStress ξ := by
    change ⟪ξ, vonMisesNormal ξ⟫_ℝ = vonMisesStress ξ
    rw [vonMisesNormal_apply, real_inner_comm, Matrix.frobenius_inner_smul_left,
      RCLike.conj_to_real]
    have hnn : 0 ≤ (3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ :=
      mul_nonneg (by norm_num) real_inner_self_nonneg
    have hsq : vonMisesStress ξ ^ 2 = (3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ := by
      rw [vonMisesStress_apply, Real.sq_sqrt hnn]
    have hne : vonMisesStress ξ ≠ 0 := hq.ne'
    field_simp [hne]
    linarith
  rw [hξN]

/-- Subtracting the combined isotropic plus recovery resistance
$(\sigma_y + R(p)) + D_{\mathrm{rec}}(\alpha)$ cancels the recovery cost and yields the Chaboche
activation force $F = q(\xi) - (\sigma_y + Q(1 - e^{-b p}))$. -/
theorem chaboche_reduced_yield_force {ιB ι : Type*} [Fintype ιB] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (σ : Matrix ι ι ℝ) {C γ : ιB → ℝ}
    {α : ιB → Matrix ι ι ℝ} (σy Q b p : ℝ) (hC : ∀ i, C i ≠ 0) (hα : ∀ i, (α i).trace = 0)
    (hq : 0 < vonMisesStress (relativeStress σ α)) :
    let ξ := relativeStress σ α
    let N := vonMisesNormal ξ
    (⟪σ, N⟫_ℝ +
        ∑ i, ⟪-((3 / (2 * C i)) • α i),
          armstrongFrederickTangent (C i) (γ i) N (α i)⟫_ℝ) -
      ((σy + voceIsotropicStress Q b p) + chabocheRecoveryCost C γ α) =
      vonMisesStress ξ - (σy + voceIsotropicStress Q b p) := by
  intro ξ N
  rw [chaboche_armstrong_frederick_work σ hC hα hq]
  ring

/-- Saturating Voce activity resistance density
$W_{\mathrm{Voce}}(\lambda) = \sigma_0 \lambda + Q (\lambda + \frac{e^{-b \lambda} - 1}{b})$. -/
noncomputable def voceResistanceDensity (σ₀ Q b lam : ℝ) : ℝ :=
  σ₀ * lam + Q * (lam + (Real.exp (-b * lam) - 1) / b)

theorem voceResistanceDensity_def (σ₀ Q b : ℝ) :
    voceResistanceDensity σ₀ Q b =
      fun lam ↦ σ₀ * lam + Q * (lam + (Real.exp (-b * lam) - 1) / b) := by rfl

@[simp, grind =]
theorem voceResistanceDensity_apply (σ₀ Q b lam : ℝ) :
    voceResistanceDensity σ₀ Q b lam =
      σ₀ * lam + Q * (lam + (Real.exp (-b * lam) - 1) / b) := by rfl

/-- Power-law activity resistance density
$W_{\mathrm{pow}}(\lambda) = \sigma_0 \lambda + \frac{K}{n + 1} \lambda^{n + 1}$. -/
noncomputable def powerResistanceDensity (σ₀ K n lam : ℝ) : ℝ :=
  σ₀ * lam + (K / (n + 1)) * lam ^ (n + 1)

theorem powerResistanceDensity_def (σ₀ K n : ℝ) :
    powerResistanceDensity σ₀ K n =
      fun lam ↦ σ₀ * lam + (K / (n + 1)) * lam ^ (n + 1) := by rfl

@[simp, grind =]
theorem powerResistanceDensity_apply (σ₀ K n lam : ℝ) :
    powerResistanceDensity σ₀ K n lam = σ₀ * lam + (K / (n + 1)) * lam ^ (n + 1) := by rfl

/-- Derivative $W_{\mathrm{Voce}}'(\lambda) = \sigma_0 + Q (1 - e^{-b \lambda})$ of the Voce
resistance density for $b \ne 0$. -/
theorem hasDerivAt_voceResistanceDensity (σ₀ Q : ℝ) {b : ℝ} (hb : b ≠ 0) (lam : ℝ) :
    HasDerivAt (voceResistanceDensity σ₀ Q b) (σ₀ + voceIsotropicStress Q b lam) lam := by
  rw [voceResistanceDensity_def, voceIsotropicStress_apply]
  have h1 : HasDerivAt (fun x : ℝ ↦ σ₀ * x) σ₀ lam := by
    simpa using (hasDerivAt_id lam).const_mul σ₀
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-b * x)) (-b * Real.exp (-b * lam)) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -b * x) (-b) lam := by
      simpa using (hasDerivAt_id lam).const_mul (-b)
    have hcomp := (Real.hasDerivAt_exp (-b * lam)).comp lam hlin
    have hfun : (Real.exp ∘ fun x : ℝ ↦ -b * x) = fun x : ℝ ↦ Real.exp (-b * x) := rfl
    rw [hfun] at hcomp
    rwa [mul_comm (Real.exp (-b * lam)) (-b)] at hcomp
  have hquot : HasDerivAt (fun x : ℝ ↦ (Real.exp (-b * x) - 1) / b)
      (-Real.exp (-b * lam)) lam := by
    convert (hexp.sub_const 1).div_const b using 1
    field_simp [hb]
  have h2 : HasDerivAt (fun x : ℝ ↦ Q * (x + (Real.exp (-b * x) - 1) / b))
      (Q * (1 - Real.exp (-b * lam))) lam := by
    have hinner := ((hasDerivAt_id lam).add hquot).const_mul Q
    have hder : Q * (1 + -Real.exp (-b * lam)) = Q * (1 - Real.exp (-b * lam)) := by ring
    exact hinner.congr_deriv hder
  exact h1.add h2

/-- Derivative $W_{\mathrm{pow}}'(\lambda) = \sigma_0 + K \lambda^n$ of the power-law resistance
density for $\lambda > 0$ and $n + 1 \ne 0$. -/
theorem hasDerivAt_powerResistanceDensity (σ₀ K : ℝ) {n lam : ℝ}
    (hlam : 0 < lam) (hn : n + 1 ≠ 0) :
    HasDerivAt (powerResistanceDensity σ₀ K n) (σ₀ + K * lam ^ n) lam := by
  rw [powerResistanceDensity_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ σ₀ * x) σ₀ lam := by
    simpa using (hasDerivAt_id lam).const_mul σ₀
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) ((n + 1) * lam ^ n) lam := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := n + 1) (Or.inl hlam.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ (K / (n + 1)) * x ^ (n + 1)) (K * lam ^ n) lam := by
    convert hrpow.const_mul (K / (n + 1)) using 1
    field_simp [hn]
  exact h1.add h2

/-- Sharing one scalar activity variable along $\delta z_I = (\sum_a c_a \mathcal{M}_{Ia})
\delta\lambda$ collapses the multi-mechanism driving forces into a single weighted scalar force. -/
theorem shared_activity_force_collapse {ιI ιA : Type*} [Fintype ιI] [Fintype ιA]
    {Z : ιI → Type*} [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (c : ιA → ℝ) (R : ℝ) :
    (∑ I, ⟪X I, ∑ a, c a • M I a⟫_ℝ) - R =
      (∑ a, c a * ∑ I, ⟪X I, M I a⟫_ℝ) - R := by
  congr 1
  calc
    ∑ I, ⟪X I, ∑ a, c a • M I a⟫_ℝ
      = ∑ I, ∑ a, c a * ⟪X I, M I a⟫_ℝ := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [inner_sum]
          exact Finset.sum_congr rfl fun a _ ↦ real_inner_smul_right _ _ _
    _ = ∑ a, c a * ∑ I, ⟪X I, M I a⟫_ℝ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm

/-- Complementarity forces $\delta\lambda_a = 0$ on every inactive mechanism
$a \notin \mathcal{A}$. -/
theorem inactive_multiplier_eq_zero {ιA : Type*} [Fintype ιA] {F δlam : ιA → ℝ}
    (hKKT : IsDirectionalKKT F δlam) {a : ιA} (ha : a ∉ activeMechanismSet F) :
    δlam a = 0 := by
  rw [mem_activeMechanismSet_iff] at ha
  rw [isDirectionalKKT_iff] at hKKT
  exact (mul_eq_zero.mp (hKKT.2.2 a)).resolve_left ha

/-- Koiter active-set normality reduction: under multi-mechanism KKT complementarity,
$\sum_a \delta\lambda_a N_a = \sum_{a \in \mathcal{A}} \delta\lambda_a N_a$. -/
theorem koiter_active_sum {ιA E : Type*} [Fintype ιA] [AddCommMonoid E] [Module ℝ E]
    {F δlam : ιA → ℝ} (N : ιA → E) (hKKT : IsDirectionalKKT F δlam) :
    ∑ a : ιA, δlam a • N a = ∑ a ∈ activeMechanismSet F, δlam a • N a := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  rw [inactive_multiplier_eq_zero hKKT ha, zero_smul]

/-- Smooth Koiter conic normality: when each mechanism yield function $F_a(\sigma) = G_a(\sigma) -
R_a$ is differentiable with gradient $N_a = \nabla G_a(\sigma)$, KKT-admissible plastic strain
variations equal $\sum_{a \in \mathcal{A}} \delta\lambda_a \nabla F_a(\sigma)$. -/
theorem koiter_smooth_normality_sum {ιA H : Type*} [Fintype ιA]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : ιA → H → ℝ) (R δlam : ιA → ℝ) (N : ιA → H) (σ : H)
    (hGrad : ∀ a, HasGradientAt (G a) (N a) σ)
    (hKKT : IsDirectionalKKT (fun a ↦ G a σ - R a) δlam) :
    ∑ a : ιA, δlam a • N a =
      ∑ a ∈ activeMechanismSet (fun a ↦ G a σ - R a),
        δlam a • gradient (fun τ ↦ G a τ - R a) σ := by
  rw [koiter_active_sum N hKKT]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hF : HasGradientAt (fun τ ↦ G a τ - R a) (N a) σ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hGrad a).hasFDerivAt.sub (hasFDerivAt_const (R a) σ) using 1
    simp
  rw [hF.gradient]

/-! ### 3. Multi-Field and Gradient Variation (§3.3) -/

/-- Multi-mechanism gradient thermodynamic flux
$J_a(x) = \sum_b c_{ab} \nabla \lambda_b(x)$ on $\mathbb{R}^d$. -/
noncomputable def gradientFlux {ιA : Type*} [Fintype ιA] {d : ℕ}
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ιA) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ b, c a b • gradient (lam b) x

theorem gradientFlux_def {ιA : Type*} [Fintype ιA] {d : ℕ}
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ) (a : ιA) :
    gradientFlux c lam a = fun x ↦ ∑ b, c a b • gradient (lam b) x := by rfl

@[simp, grind =]
theorem gradientFlux_apply {ιA : Type*} [Fintype ιA] {d : ℕ}
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ιA) (x : EuclideanSpace ℝ (Fin d)) :
    gradientFlux c lam a x = ∑ b, c a b • gradient (lam b) x := by rfl

/-- Nonlocal effective gradient resistance
$R_a^{\mathrm{eff}}(x) = \sigma_{0a} + Q_a(x) - \mathrm{div}(\sum_b c_{ab} \nabla \lambda_b)(x)$. -/
noncomputable def gradientEffectiveResistance {ιA : Type*} [Fintype ιA] {d : ℕ}
    (σ₀ : ιA → ℝ) (Q : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ιA) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ₀ a + Q a x - fderivDivergence (gradientFlux c lam a) x

theorem gradientEffectiveResistance_def {ιA : Type*} [Fintype ιA] {d : ℕ}
    (σ₀ : ιA → ℝ) (Q : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ) (a : ιA) :
    gradientEffectiveResistance σ₀ Q c lam a =
      fun x ↦ σ₀ a + Q a x - fderivDivergence (gradientFlux c lam a) x := by rfl

@[simp, grind =]
theorem gradientEffectiveResistance_apply {ιA : Type*} [Fintype ιA] {d : ℕ}
    (σ₀ : ιA → ℝ) (Q : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ιA) (x : EuclideanSpace ℝ (Fin d)) :
    gradientEffectiveResistance σ₀ Q c lam a x =
      σ₀ a + Q a x - fderivDivergence (gradientFlux c lam a) x := by rfl

/-- Boundary microtraction
$t_a^\lambda(x) = (\sum_b c_{ab} \nabla \lambda_b(x)) \cdot n(x)$ along outward normal $n$. -/
noncomputable def gradientMicrotraction {ιA : Type*} [Fintype ιA] {d : ℕ}
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : ιA) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradientFlux c lam a x, n x⟫_ℝ

theorem gradientMicrotraction_def {ιA : Type*} [Fintype ιA] {d : ℕ}
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : ιA) :
    gradientMicrotraction c lam n a = fun x ↦ ⟪gradientFlux c lam a x, n x⟫_ℝ := by rfl

@[simp, grind =]
theorem gradientMicrotraction_apply {ιA : Type*} [Fintype ιA] {d : ℕ}
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : ιA) (x : EuclideanSpace ℝ (Fin d)) :
    gradientMicrotraction c lam n a x = ⟪gradientFlux c lam a x, n x⟫_ℝ := by rfl

/-- Multi-field nonlocal reduced driving force
$F_a(x) = \xi(x) : N_a(x) + \sum_I \mathcal{X}_I(x) \bullet M_{Ia}(x) - R_a^{\mathrm{eff}}(x)$. -/
noncomputable def multifieldGradientForce {ιI ιA ι : Type*} [Fintype ιI] [Fintype ιA]
    [Fintype ι] {d : ℕ} {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (ξ : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ)
    (N : ιA → EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ)
    (X : ∀ I, EuclideanSpace ℝ (Fin d) → Z I)
    (M : ∀ I, ιA → EuclideanSpace ℝ (Fin d) → Z I)
    (σ₀ : ιA → ℝ) (Q : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ιA) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪ξ x, N a x⟫_ℝ + (∑ I, ⟪X I x, M I a x⟫_ℝ) - gradientEffectiveResistance σ₀ Q c lam a x

theorem multifieldGradientForce_def {ιI ιA ι : Type*} [Fintype ιI] [Fintype ιA]
    [Fintype ι] {d : ℕ} {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (ξ : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ)
    (N : ιA → EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ)
    (X : ∀ I, EuclideanSpace ℝ (Fin d) → Z I)
    (M : ∀ I, ιA → EuclideanSpace ℝ (Fin d) → Z I)
    (σ₀ : ιA → ℝ) (Q : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ) (a : ιA) :
    multifieldGradientForce ξ N X M σ₀ Q c lam a =
      fun x ↦ ⟪ξ x, N a x⟫_ℝ + (∑ I, ⟪X I x, M I a x⟫_ℝ) -
        gradientEffectiveResistance σ₀ Q c lam a x := by rfl

@[simp, grind =]
theorem multifieldGradientForce_apply {ιI ιA ι : Type*} [Fintype ιI] [Fintype ιA]
    [Fintype ι] {d : ℕ} {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (ξ : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ)
    (N : ιA → EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ)
    (X : ∀ I, EuclideanSpace ℝ (Fin d) → Z I)
    (M : ∀ I, ιA → EuclideanSpace ℝ (Fin d) → Z I)
    (σ₀ : ιA → ℝ) (Q : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Matrix ιA ιA ℝ) (lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ιA) (x : EuclideanSpace ℝ (Fin d)) :
    multifieldGradientForce ξ N X M σ₀ Q c lam a x =
      ⟪ξ x, N a x⟫_ℝ + (∑ I, ⟪X I x, M I a x⟫_ℝ) -
        gradientEffectiveResistance σ₀ Q c lam a x := by rfl

/-- Product rule $\mathrm{div}(\eta J)(x) = \langle J(x), \nabla \eta(x) \rangle +
\eta(x)\,\mathrm{div}\,J(x)$ for coordinate divergence on $\mathbb{R}^d$. -/
theorem fderivDivergence_smul {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hη : DifferentiableAt ℝ η x) (hJ : DifferentiableAt ℝ J x) :
    fderivDivergence (fun y ↦ η y • J y) x =
      ⟪J x, gradient η x⟫_ℝ + η x * fderivDivergence J x := by
  rw [fderivDivergence_apply, fderivDivergence_apply]
  have hcoord : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (η y • J y) j) x (EuclideanSpace.single j 1) =
        J x j * fderiv ℝ η x (EuclideanSpace.single j 1) +
          η x * fderiv ℝ (fun y ↦ J y j) x (EuclideanSpace.single j 1) := by
    intro j
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hJj : DifferentiableAt ℝ (fun y ↦ J y j) x := pj.differentiableAt.comp x hJ
    have hmul : HasFDerivAt (fun y ↦ η y * J y j)
        (η x • fderiv ℝ (fun y ↦ J y j) x + J x j • fderiv ℝ η x) x :=
      hη.hasFDerivAt.mul hJj.hasFDerivAt
    change fderiv ℝ (fun y ↦ η y * J y j) x (EuclideanSpace.single j 1) = _
    rw [hmul.fderiv]
    simp [add_comm]
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hbasis : J x = ∑ j : Fin d, J x j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [inner_gradient_right]
  simp only [RCLike.conj_to_real]
  conv_rhs => rw [hbasis]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Constant scalar homogeneity $\mathrm{div}(c_0 J)(x) = c_0\,\mathrm{div}\,J(x)$. -/
theorem fderivDivergence_const_smul {d : ℕ} (c₀ : ℝ)
    {J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hJ : DifferentiableAt ℝ J x) :
    fderivDivergence (fun y ↦ c₀ • J y) x = c₀ * fderivDivergence J x := by
  rw [fderivDivergence_smul (differentiableAt_const c₀) hJ]
  simp

private lemma contDiff_one_gradientFlux {ιA : Type*} [Fintype ιA] {d : ℕ}
    (c : Matrix ιA ιA ℝ) {lam : ιA → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam : ∀ b, ContDiff ℝ 2 (lam b)) (a : ιA) :
    ContDiff ℝ 1 (gradientFlux c lam a) := by
  rw [gradientFlux_def]
  refine ContDiff.sum fun b _ ↦ ContDiff.smul (contDiff_const (c := c a b)) ?_
  exact (hlam b).gradient_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)

/-- Multi-field Gauss--Green integration-by-parts identity decomposing the gradient variation
$\int_\Omega \sum_{a,b} c_{ab} \nabla\lambda_b \cdot \nabla\delta\lambda_a$ into bulk divergence
resistance and boundary microtraction work. -/
theorem gradient_variation_integration_by_parts {ιA : Type*} [Fintype ιA] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ : IsGaussGreenBoundaryDomain Ω D)
    (c : Matrix ιA ιA ℝ)
    {lam δlam : ιA → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam : ∀ b, ContDiff ℝ 2 (lam b))
    (hδlam : ∀ a, ContDiff ℝ 1 (δlam a))
    (hIntDiv : ∀ a, IntegrableOn
      (fun x ↦ fderivDivergence (gradientFlux c lam a) x * δlam a x) Ω volume) :
    ∫ x in Ω, ∑ a, ∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ =
      -(∫ x in Ω, ∑ a, fderivDivergence (gradientFlux c lam a) x * δlam a x) +
        ∫ x in frontier Ω,
          ∑ a, gradientMicrotraction c lam D.outwardNormal a x * δlam a x
            ∂D.boundaryMeasure := by
  have hGG := (isGaussGreenBoundaryDomain_iff.mp hΩ).2.2.2.2.2.2.2
  have hmode : ∀ a : ιA,
      IntegrableOn (fun x ↦ ∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ) Ω volume ∧
      IntegrableOn (fun x ↦ gradientMicrotraction c lam D.outwardNormal a x * δlam a x)
        (frontier Ω) D.boundaryMeasure ∧
      (∫ x in Ω, ∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ) =
        -(∫ x in Ω, fderivDivergence (gradientFlux c lam a) x * δlam a x) +
          ∫ x in frontier Ω,
            gradientMicrotraction c lam D.outwardNormal a x * δlam a x ∂D.boundaryMeasure := by
    intro a
    have hFlux : ContDiff ℝ 1 (gradientFlux c lam a) := contDiff_one_gradientFlux c hlam a
    have hFa : ContDiff ℝ 1 (fun x ↦ δlam a x • gradientFlux c lam a x) :=
      (hδlam a).smul hFlux
    obtain ⟨hIntF, hIntBdy, hIntEq⟩ := hGG _ hFa
    have hpt_div : ∀ x,
        fderivDivergence (fun y ↦ δlam a y • gradientFlux c lam a y) x =
          (∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ) +
            fderivDivergence (gradientFlux c lam a) x * δlam a x := by
      intro x
      have hd1 : DifferentiableAt ℝ (δlam a) x :=
        (hδlam a).differentiable one_ne_zero x
      have hd2 : DifferentiableAt ℝ (gradientFlux c lam a) x :=
        hFlux.differentiable one_ne_zero x
      rw [fderivDivergence_smul hd1 hd2, gradientFlux_apply, sum_inner]
      have hsum : (∑ b, ⟪c a b • gradient (lam b) x, gradient (δlam a) x⟫_ℝ) =
          ∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ :=
        Finset.sum_congr rfl fun b _ ↦ real_inner_smul_left _ _ _
      rw [hsum, mul_comm (δlam a x)]
    have hpt_bdy : ∀ x,
        ⟪δlam a x • gradientFlux c lam a x, D.outwardNormal x⟫_ℝ =
          gradientMicrotraction c lam D.outwardNormal a x * δlam a x := by
      intro x
      rw [real_inner_smul_left, gradientMicrotraction_apply, mul_comm]
    have hIntGrad : IntegrableOn
        (fun x ↦ ∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ) Ω volume := by
      have hsub := hIntF.sub (hIntDiv a)
      refine hsub.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Pi.sub_apply, hpt_div x]
      ring
    have hIntBdy' : IntegrableOn
        (fun x ↦ gradientMicrotraction c lam D.outwardNormal a x * δlam a x)
        (frontier Ω) D.boundaryMeasure :=
      hIntBdy.congr (Filter.Eventually.of_forall hpt_bdy)
    refine ⟨hIntGrad, hIntBdy', ?_⟩
    have hsplit : (∫ x in Ω, fderivDivergence (fun y ↦ δlam a y • gradientFlux c lam a y) x) =
        (∫ x in Ω, ∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ) +
          ∫ x in Ω, fderivDivergence (gradientFlux c lam a) x * δlam a x := by
      simp_rw [hpt_div]
      exact integral_add hIntGrad (hIntDiv a)
    have hbdy_eq : (∫ x in frontier Ω,
          ⟪δlam a x • gradientFlux c lam a x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) =
        ∫ x in frontier Ω,
          gradientMicrotraction c lam D.outwardNormal a x * δlam a x ∂D.boundaryMeasure := by
      simp_rw [hpt_bdy]
    linarith
  rw [integral_finsetSum _ fun a _ ↦ (hmode a).1,
    integral_finsetSum _ fun a _ ↦ hIntDiv a,
    integral_finsetSum _ fun a _ ↦ (hmode a).2.1]
  calc
    ∑ a : ιA, ∫ x in Ω, ∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ
      = ∑ a : ιA, (-(∫ x in Ω, fderivDivergence (gradientFlux c lam a) x * δlam a x) +
          ∫ x in frontier Ω,
            gradientMicrotraction c lam D.outwardNormal a x * δlam a x ∂D.boundaryMeasure) :=
        Finset.sum_congr rfl fun a _ ↦ (hmode a).2.2
    _ = -(∑ a : ιA, ∫ x in Ω, fderivDivergence (gradientFlux c lam a) x * δlam a x) +
          ∑ a : ιA, ∫ x in frontier Ω,
            gradientMicrotraction c lam D.outwardNormal a x * δlam a x ∂D.boundaryMeasure := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- Full multi-field directional variation formula: substituting the admissible tangent cone
$\delta\varepsilon^p = \sum_a N_a\,\delta\lambda_a$,
$\delta z_I = \sum_a M_{Ia}\,\delta\lambda_a$ and integrating by parts yields bulk driving forces
$F_a$ and boundary microtractions $t_a^\lambda$. -/
theorem multifield_directional_variation {ιI ιA ι : Type*} [Fintype ιI] [Fintype ιA]
    [Fintype ι] {d : ℕ} {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ : IsGaussGreenBoundaryDomain Ω D) (hΩm : MeasurableSet Ω)
    (dPiEq : ℝ)
    (ξ δεp : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ)
    (N : ιA → EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ)
    (X δz : ∀ I, EuclideanSpace ℝ (Fin d) → Z I)
    (M : ∀ I, ιA → EuclideanSpace ℝ (Fin d) → Z I)
    (σ₀ : ιA → ℝ) (Q : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Matrix ιA ιA ℝ) (lam δlam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (hδεp : ∀ x ∈ Ω, δεp x = ∑ a, δlam a x • N a x)
    (hδz : ∀ I, ∀ x ∈ Ω, δz I x = ∑ a, δlam a x • M I a x)
    (hlam : ∀ b, ContDiff ℝ 2 (lam b))
    (hδlam : ∀ a, ContDiff ℝ 1 (δlam a))
    (hIntWork : ∀ a, IntegrableOn
      (fun x ↦ (⟪ξ x, N a x⟫_ℝ + ∑ I, ⟪X I x, M I a x⟫_ℝ) * δlam a x) Ω volume)
    (hIntLoc : ∀ a, IntegrableOn (fun x ↦ (σ₀ a + Q a x) * δlam a x) Ω volume)
    (hIntDiv : ∀ a, IntegrableOn
      (fun x ↦ fderivDivergence (gradientFlux c lam a) x * δlam a x) Ω volume) :
    dPiEq - (∫ x in Ω, (⟪ξ x, δεp x⟫_ℝ + ∑ I, ⟪X I x, δz I x⟫_ℝ)) +
        (∫ x in Ω, ∑ a, (σ₀ a + Q a x) * δlam a x) +
        (∫ x in Ω, ∑ a, ∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ) =
      dPiEq - (∫ x in Ω, ∑ a, multifieldGradientForce ξ N X M σ₀ Q c lam a x * δlam a x) +
        ∫ x in frontier Ω,
          ∑ a, gradientMicrotraction c lam D.outwardNormal a x * δlam a x
            ∂D.boundaryMeasure := by
  rw [gradient_variation_integration_by_parts hΩ c hlam hδlam hIntDiv]
  have hWorkEq : (∫ x in Ω, (⟪ξ x, δεp x⟫_ℝ + ∑ I, ⟪X I x, δz I x⟫_ℝ)) =
      ∫ x in Ω, ∑ a, (⟪ξ x, N a x⟫_ℝ + ∑ I, ⟪X I x, M I a x⟫_ℝ) * δlam a x := by
    refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
    rw [hδεp x hx, inner_sum]
    have h1 : (∑ a, ⟪ξ x, δlam a x • N a x⟫_ℝ) = ∑ a, ⟪ξ x, N a x⟫_ℝ * δlam a x :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          real_inner_comm, mul_comm]
    have h2 : (∑ I, ⟪X I x, δz I x⟫_ℝ) =
        ∑ a, (∑ I, ⟪X I x, M I a x⟫_ℝ) * δlam a x := by
      calc
        ∑ I, ⟪X I x, δz I x⟫_ℝ
          = ∑ I, ∑ a, ⟪X I x, M I a x⟫_ℝ * δlam a x := by
              refine Finset.sum_congr rfl fun I _ ↦ ?_
              rw [hδz I x hx, inner_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by
                rw [real_inner_smul_right, mul_comm]
        _ = ∑ a, ∑ I, ⟪X I x, M I a x⟫_ℝ * δlam a x := Finset.sum_comm
        _ = ∑ a, (∑ I, ⟪X I x, M I a x⟫_ℝ) * δlam a x :=
              Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ (add_mul _ _ _).symm
  have hIntForce : ∀ a, IntegrableOn
      (fun x ↦ multifieldGradientForce ξ N X M σ₀ Q c lam a x * δlam a x) Ω volume := by
    intro a
    have hsum := ((hIntWork a).sub (hIntLoc a)).add (hIntDiv a)
    refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Pi.add_apply, Pi.sub_apply, multifieldGradientForce_apply,
      gradientEffectiveResistance_apply]
    ring
  have hBulkEq : (∫ x in Ω, ∑ a, multifieldGradientForce ξ N X M σ₀ Q c lam a x * δlam a x) =
      (∫ x in Ω, ∑ a, (⟪ξ x, N a x⟫_ℝ + ∑ I, ⟪X I x, M I a x⟫_ℝ) * δlam a x) -
        (∫ x in Ω, ∑ a, (σ₀ a + Q a x) * δlam a x) +
          ∫ x in Ω, ∑ a, fderivDivergence (gradientFlux c lam a) x * δlam a x := by
    rw [integral_finsetSum _ fun a _ ↦ hIntForce a,
      integral_finsetSum _ fun a _ ↦ hIntWork a,
      integral_finsetSum _ fun a _ ↦ hIntLoc a,
      integral_finsetSum _ fun a _ ↦ hIntDiv a]
    have hterm : ∀ a : ιA,
        (∫ x in Ω, multifieldGradientForce ξ N X M σ₀ Q c lam a x * δlam a x) =
          (∫ x in Ω, (⟪ξ x, N a x⟫_ℝ + ∑ I, ⟪X I x, M I a x⟫_ℝ) * δlam a x) -
            (∫ x in Ω, (σ₀ a + Q a x) * δlam a x) +
              ∫ x in Ω, fderivDivergence (gradientFlux c lam a) x * δlam a x := by
      intro a
      have hpt : (fun x ↦ multifieldGradientForce ξ N X M σ₀ Q c lam a x * δlam a x) =
          fun x ↦ ((⟪ξ x, N a x⟫_ℝ + ∑ I, ⟪X I x, M I a x⟫_ℝ) * δlam a x -
            (σ₀ a + Q a x) * δlam a x) +
              fderivDivergence (gradientFlux c lam a) x * δlam a x := by
        ext x
        rw [multifieldGradientForce_apply, gradientEffectiveResistance_apply]
        ring
      have hsubInt := (hIntWork a).sub (hIntLoc a)
      have hadd := integral_add hsubInt (hIntDiv a)
      have hsub := integral_sub (hIntWork a) (hIntLoc a)
      simp only [Pi.sub_apply] at hadd hsub
      rw [hpt, hadd, hsub]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-- Boundary microtraction vanishing under either natural micro-free
($t_a^\lambda = 0$ on $\partial\Omega$) or essential micro-hard ($\delta\lambda_a = 0$ on
$\partial\Omega$) boundary conditions. -/
theorem boundary_microtraction_integral_eq_zero {ιA : Type*} [Fintype ιA] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (c : Matrix ιA ιA ℝ) (lam δlam : ιA → EuclideanSpace ℝ (Fin d) → ℝ)
    (hbc : ∀ a, (∀ x ∈ frontier Ω, gradientMicrotraction c lam D.outwardNormal a x = 0) ∨
      (∀ x ∈ frontier Ω, δlam a x = 0)) :
    ∫ x in frontier Ω,
        ∑ a, gradientMicrotraction c lam D.outwardNormal a x * δlam a x ∂D.boundaryMeasure =
      0 := by
  have hzero : Set.EqOn
      (fun x ↦ ∑ a, gradientMicrotraction c lam D.outwardNormal a x * δlam a x)
      (fun _ ↦ 0) (frontier Ω) := by
    intro x hx
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases hbc a with hfree | hhard
    · rw [hfree x hx, zero_mul]
    · rw [hhard x hx, mul_zero]
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet hzero, integral_zero]

/-- Non-vacuous 3D ball instantiation of the multi-field gradient directional variation formula
using `MeasureTheory.isGaussGreenBoundaryDomain_ball3` and
`MeasureTheory.ballGaussGreenBundle3`. -/
theorem ball3_multifield_directional_variation {ιI ιA ι : Type*} [Fintype ιI] [Fintype ιA]
    [Fintype ι] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R)
    (dPiEq : ℝ)
    (ξ δεp : EuclideanSpace ℝ (Fin 3) → Matrix ι ι ℝ)
    (N : ιA → EuclideanSpace ℝ (Fin 3) → Matrix ι ι ℝ)
    (X δz : ∀ I, EuclideanSpace ℝ (Fin 3) → Z I)
    (M : ∀ I, ιA → EuclideanSpace ℝ (Fin 3) → Z I)
    (σ₀ : ιA → ℝ) (Q : ιA → EuclideanSpace ℝ (Fin 3) → ℝ)
    (c : Matrix ιA ιA ℝ) (lam δlam : ιA → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hδεp : ∀ x ∈ ball x₀ R, δεp x = ∑ a, δlam a x • N a x)
    (hδz : ∀ I, ∀ x ∈ ball x₀ R, δz I x = ∑ a, δlam a x • M I a x)
    (hlam : ∀ b, ContDiff ℝ 2 (lam b))
    (hδlam : ∀ a, ContDiff ℝ 1 (δlam a))
    (hIntWork : ∀ a, IntegrableOn
      (fun x ↦ (⟪ξ x, N a x⟫_ℝ + ∑ I, ⟪X I x, M I a x⟫_ℝ) * δlam a x) (ball x₀ R) volume)
    (hIntLoc : ∀ a, IntegrableOn (fun x ↦ (σ₀ a + Q a x) * δlam a x) (ball x₀ R) volume)
    (hIntDiv : ∀ a, IntegrableOn
      (fun x ↦ fderivDivergence (gradientFlux c lam a) x * δlam a x) (ball x₀ R) volume)
    (hbc : ∀ a, (∀ x ∈ frontier (ball x₀ R),
        gradientMicrotraction c lam (ballGaussGreenBundle3 x₀ R).outwardNormal a x = 0) ∨
      (∀ x ∈ frontier (ball x₀ R), δlam a x = 0)) :
    dPiEq - (∫ x in ball x₀ R, (⟪ξ x, δεp x⟫_ℝ + ∑ I, ⟪X I x, δz I x⟫_ℝ)) +
        (∫ x in ball x₀ R, ∑ a, (σ₀ a + Q a x) * δlam a x) +
        (∫ x in ball x₀ R, ∑ a, ∑ b, c a b * ⟪gradient (lam b) x, gradient (δlam a) x⟫_ℝ) =
      dPiEq - ∫ x in ball x₀ R,
        ∑ a, multifieldGradientForce ξ N X M σ₀ Q c lam a x * δlam a x := by
  have hball := multifield_directional_variation (isGaussGreenBoundaryDomain_ball3 x₀ hR)
    measurableSet_ball dPiEq ξ δεp N X δz M σ₀ Q c lam δlam hδεp hδz hlam hδlam hIntWork
    hIntLoc hIntDiv
  rw [boundary_microtraction_integral_eq_zero c lam δlam hbc, add_zero] at hball
  exact hball

/-- Active-set consistency matrix
$\mathcal{H}_{ab} = N_a : \mathbb{C} : N_b + H_{ab}$. -/
noncomputable def activeConsistencyMatrix {ιA ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (N : ιA → Matrix ι ι ℝ) (Hmat : Matrix ιA ιA ℝ) :
    Matrix ιA ιA ℝ :=
  Matrix.of fun a b ↦ ⟪N a, applyMatrix C (N b)⟫_ℝ + Hmat a b

theorem activeConsistencyMatrix_def {ιA ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (N : ιA → Matrix ι ι ℝ) (Hmat : Matrix ιA ιA ℝ) :
    activeConsistencyMatrix C N Hmat =
      Matrix.of fun a b ↦ ⟪N a, applyMatrix C (N b)⟫_ℝ + Hmat a b := by rfl

@[simp, grind =]
theorem activeConsistencyMatrix_apply {ιA ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (N : ιA → Matrix ι ι ℝ) (Hmat : Matrix ιA ιA ℝ) (a b : ιA) :
    activeConsistencyMatrix C N Hmat a b = ⟪N a, applyMatrix C (N b)⟫_ℝ + Hmat a b := by rfl

/-- Symmetry of the active-set consistency matrix when the elasticity tensor $\mathbb{C}$ has
major symmetry and the hardening matrix $H_{\mathrm{mat}}$ is symmetric. -/
theorem isSymm_activeConsistencyMatrix {ιA ι : Type*} [Fintype ι]
    {C : FourthOrderTensor ι} (hC : HasMajorSymm C) (N : ιA → Matrix ι ι ℝ)
    {Hmat : Matrix ιA ιA ℝ} (hH : Hmat.IsSymm) :
    (activeConsistencyMatrix C N Hmat).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, activeConsistencyMatrix_apply, activeConsistencyMatrix_apply,
    frobenius_inner_applyMatrix_of_hasMajorSymm hC, real_inner_comm]
  have hHab : Hmat b a = Hmat a b := congrFun (congrFun hH.eq.symm b) a
  rw [hHab]

/-- Active-set consistency equation: for quadratic elasticity and linear coupled hardening
$H = \frac{1}{2} \lambda^{\mathsf{T}} H_{\mathrm{mat}} \lambda$, the directional variation of
active yield forces equals $N_a : \mathbb{C} : \delta\varepsilon -
\sum_{b \in \mathcal{A}} \mathcal{H}_{ab}\,\delta\lambda_b$. -/
theorem active_consistency_equation {ιA ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (N : ιA → Matrix ι ι ℝ) (Hmat : Matrix ιA ιA ℝ)
    (δε : Matrix ι ι ℝ) (A : Finset ιA) (δlam : ιA → ℝ) (a : ιA) :
    ⟪N a, applyMatrix C (δε - ∑ b ∈ A, δlam b • N b)⟫_ℝ -
        ∑ b ∈ A, Hmat a b * δlam b =
      ⟪N a, applyMatrix C δε⟫_ℝ -
        ∑ b ∈ A, activeConsistencyMatrix C N Hmat a b * δlam b := by
  have hlin : applyMatrix C (δε - ∑ b ∈ A, δlam b • N b) =
      applyMatrix C δε - ∑ b ∈ A, δlam b • applyMatrix C (N b) := by
    rw [applyMatrix_sub_right]
    congr 1
    induction A using Finset.cons_induction_on with
    | empty => simp [applyMatrix_zero_right]
    | cons c s hc ih =>
        rw [Finset.sum_cons, Finset.sum_cons, applyMatrix_add_right, applyMatrix_smul_right, ih]
  rw [hlin, inner_sub_right, inner_sum]
  have hsum : (∑ b ∈ A, ⟪N a, δlam b • applyMatrix C (N b)⟫_ℝ) =
      ∑ b ∈ A, ⟪N a, applyMatrix C (N b)⟫_ℝ * δlam b :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
        real_inner_comm, mul_comm]
  rw [hsum]
  have hadd : (∑ b ∈ A, activeConsistencyMatrix C N Hmat a b * δlam b) =
      (∑ b ∈ A, ⟪N a, applyMatrix C (N b)⟫_ℝ * δlam b) + ∑ b ∈ A, Hmat a b * δlam b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [activeConsistencyMatrix_apply, add_mul]
  rw [hadd]
  ring

/-- Single-field specialization of `gradientEffectiveResistance`: for one activity variable
(`ιA = Unit`) with $Q(x) = H \lambda(x)$ and gradient modulus $c_0$,
$R^{\mathrm{eff}}(x) = \sigma_0 + H \lambda(x) - c_0\,\mathrm{div}(\nabla\lambda)(x)$. -/
theorem single_field_gradientEffectiveResistance {d : ℕ}
    (σ₀ H c₀ : ℝ) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (hlam : ContDiff ℝ 2 lam) (x : EuclideanSpace ℝ (Fin d)) :
    gradientEffectiveResistance (fun _ : Unit ↦ σ₀) (fun _ x ↦ H * lam x)
        (Matrix.of (fun _ _ : Unit ↦ c₀)) (fun _ ↦ lam) () x =
      σ₀ + H * lam x - c₀ * fderivDivergence (gradient lam) x := by
  rw [gradientEffectiveResistance_apply]
  have hflux : gradientFlux (Matrix.of (fun _ _ : Unit ↦ c₀)) (fun _ ↦ lam) () =
      fun y ↦ c₀ • gradient lam y := by
    ext y
    simp [gradientFlux_apply]
  rw [hflux]
  have hgrad_diff : DifferentiableAt ℝ (gradient lam) x :=
    (hlam.gradient_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      one_ne_zero x
  rw [fderivDivergence_const_smul c₀ hgrad_diff]

/-! ### 4. Two-Surface Tension--Compression Example (§3.4) -/

/-- Two-surface scalar tension--compression energy density
$W_{\pm}(\varepsilon, \varepsilon^p, \lambda_+, \lambda_-) = \frac{1}{2} E (\varepsilon -
\varepsilon^p)^2 + \frac{1}{2} K (\varepsilon^p)^2 + \sigma_t \lambda_+ + \sigma_c \lambda_- +
\frac{1}{2} H_{++} \lambda_+^2 + H_{+-} \lambda_+ \lambda_- +
\frac{1}{2} H_{--} \lambda_-^2$. -/
noncomputable def twoSurfaceDensity (E K σt σc Hpp Hpm Hmm ε εp lamp lamm : ℝ) : ℝ :=
  (1 / 2 : ℝ) * E * (ε - εp) ^ 2 + (1 / 2 : ℝ) * K * εp ^ 2 +
    σt * lamp + σc * lamm +
    (1 / 2 : ℝ) * Hpp * lamp ^ 2 + Hpm * lamp * lamm + (1 / 2 : ℝ) * Hmm * lamm ^ 2

theorem twoSurfaceDensity_def (E K σt σc Hpp Hpm Hmm : ℝ) :
    twoSurfaceDensity E K σt σc Hpp Hpm Hmm =
      fun ε εp lamp lamm ↦ (1 / 2 : ℝ) * E * (ε - εp) ^ 2 + (1 / 2 : ℝ) * K * εp ^ 2 +
        σt * lamp + σc * lamm +
        (1 / 2 : ℝ) * Hpp * lamp ^ 2 + Hpm * lamp * lamm +
        (1 / 2 : ℝ) * Hmm * lamm ^ 2 := by rfl

@[simp, grind =]
theorem twoSurfaceDensity_apply (E K σt σc Hpp Hpm Hmm ε εp lamp lamm : ℝ) :
    twoSurfaceDensity E K σt σc Hpp Hpm Hmm ε εp lamp lamm =
      (1 / 2 : ℝ) * E * (ε - εp) ^ 2 + (1 / 2 : ℝ) * K * εp ^ 2 +
        σt * lamp + σc * lamm +
        (1 / 2 : ℝ) * Hpp * lamp ^ 2 + Hpm * lamp * lamm +
        (1 / 2 : ℝ) * Hmm * lamm ^ 2 := by rfl

/-- Tensile directional force $F_+ = \xi - (\sigma_t + H_{++}\lambda_+ + H_{+-}\lambda_-)$. -/
def twoSurfaceTensionForce (ξ σt Hpp Hpm lamp lamm : ℝ) : ℝ :=
  ξ - (σt + Hpp * lamp + Hpm * lamm)

theorem twoSurfaceTensionForce_def :
    twoSurfaceTensionForce =
      fun ξ σt Hpp Hpm lamp lamm ↦ ξ - (σt + Hpp * lamp + Hpm * lamm) := by rfl

@[simp, grind =]
theorem twoSurfaceTensionForce_apply (ξ σt Hpp Hpm lamp lamm : ℝ) :
    twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm =
      ξ - (σt + Hpp * lamp + Hpm * lamm) := by rfl

/-- Compressive directional force
$F_- = -\xi - (\sigma_c + H_{--}\lambda_- + H_{+-}\lambda_+)$. -/
def twoSurfaceCompressionForce (ξ σc Hmm Hpm lamp lamm : ℝ) : ℝ :=
  -ξ - (σc + Hmm * lamm + Hpm * lamp)

theorem twoSurfaceCompressionForce_def :
    twoSurfaceCompressionForce =
      fun ξ σc Hmm Hpm lamp lamm ↦ -ξ - (σc + Hmm * lamm + Hpm * lamp) := by rfl

@[simp, grind =]
theorem twoSurfaceCompressionForce_apply (ξ σc Hmm Hpm lamp lamm : ℝ) :
    twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm =
      -ξ - (σc + Hmm * lamm + Hpm * lamp) := by rfl

/-- Pointwise plastic-plus-hardening variation identity for the two-surface example along
$\delta\varepsilon^p = \delta\lambda_+ - \delta\lambda_-$ with $\xi = \sigma - \sigma_p$. -/
theorem twoSurface_pointwise_variation (E K σt σc Hpp Hpm Hmm ε εp lamp lamm δlamp δlamm : ℝ) :
    let σ := E * (ε - εp)
    let σp := K * εp
    let ξ := σ - σp
    let δεp := δlamp - δlamm
    (-(ξ * δεp) + (σt + Hpp * lamp + Hpm * lamm) * δlamp +
        (σc + Hmm * lamm + Hpm * lamp) * δlamm) =
      -(twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm * δlamp +
        twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm * δlamm) := by
  intro σ σp ξ δεp
  rw [twoSurfaceTensionForce_apply, twoSurfaceCompressionForce_apply]
  ring

/-- Gâteaux first variation of the two-surface integrand along
$(\delta\varepsilon, \delta\varepsilon^p, \delta\lambda_+, \delta\lambda_-)$ with
$\delta\varepsilon^p = \delta\lambda_+ - \delta\lambda_-$ splits into equilibrium work
$\sigma\,\delta\varepsilon$ minus $(F_+ \delta\lambda_+ + F_- \delta\lambda_-)$. -/
theorem hasDerivAt_twoSurfaceDensity_along_tangent
    (E K σt σc Hpp Hpm Hmm ε εp lamp lamm δε δlamp δlamm : ℝ) :
    let σ := E * (ε - εp)
    let σp := K * εp
    let ξ := σ - σp
    let δεp := δlamp - δlamm
    HasDerivAt
      (fun s : ℝ ↦
        twoSurfaceDensity E K σt σc Hpp Hpm Hmm
          (ε + s * δε) (εp + s * δεp) (lamp + s * δlamp) (lamm + s * δlamm))
      (σ * δε -
        (twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm * δlamp +
          twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm * δlamm))
      0 := by
  intro σ σp ξ δεp
  have hexp : ∀ s : ℝ,
      twoSurfaceDensity E K σt σc Hpp Hpm Hmm
          (ε + s * δε) (εp + s * δεp) (lamp + s * δlamp) (lamm + s * δlamm) =
        twoSurfaceDensity E K σt σc Hpp Hpm Hmm ε εp lamp lamm +
          s * (σ * δε -
            (twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm * δlamp +
              twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm * δlamm)) +
          s ^ 2 * ((1 / 2 : ℝ) * E * (δε - δεp) ^ 2 + (1 / 2 : ℝ) * K * δεp ^ 2 +
            (1 / 2 : ℝ) * Hpp * δlamp ^ 2 + Hpm * δlamp * δlamm +
            (1 / 2 : ℝ) * Hmm * δlamm ^ 2) := by
    intro s
    simp only [twoSurfaceDensity_apply, twoSurfaceTensionForce_apply,
      twoSurfaceCompressionForce_apply, σ, σp, ξ, δεp]
    ring
  simp_rw [hexp]
  have hlin : HasDerivAt
      (fun s : ℝ ↦
        twoSurfaceDensity E K σt σc Hpp Hpm Hmm ε εp lamp lamm +
          s * (σ * δε -
            (twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm * δlamp +
              twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm * δlamm)))
      (σ * δε -
        (twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm * δlamp +
          twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm * δlamm))
      0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add
      (twoSurfaceDensity E K σt σc Hpp Hpm Hmm ε εp lamp lamm)
  have hquad : HasDerivAt
      (fun s : ℝ ↦ s ^ 2 * ((1 / 2 : ℝ) * E * (δε - δεp) ^ 2 + (1 / 2 : ℝ) * K * δεp ^ 2 +
        (1 / 2 : ℝ) * Hpp * δlamp ^ 2 + Hpm * δlamp * δlamm +
        (1 / 2 : ℝ) * Hmm * δlamm ^ 2))
      0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _
  convert hlin.add hquad using 1
  simp

/-- Equivalence between `IsDirectionalKKT` on `Bool` (modeling the two mechanisms `+`/`-`) and
the explicit tension--compression complementarity conditions (`eq:ss_two_surface_KKT`). -/
theorem twoSurface_variational_kkt_iff (ξ σt σc Hpp Hpm Hmm lamp lamm δlamp δlamm : ℝ) :
    IsDirectionalKKT
        (fun b : Bool ↦ if b then twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm
          else twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm)
        (fun b : Bool ↦ if b then δlamp else δlamm) ↔
      (twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm ≤ 0 ∧
        twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm ≤ 0 ∧
        0 ≤ δlamp ∧ 0 ≤ δlamm ∧
        twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm * δlamp = 0 ∧
        twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm * δlamm = 0) := by
  rw [isDirectionalKKT_iff]
  constructor
  · intro ⟨hF, hlam, hcomp⟩
    exact ⟨by simpa using hF true, by simpa using hF false, by simpa using hlam true,
      by simpa using hlam false, by simpa using hcomp true, by simpa using hcomp false⟩
  · intro ⟨hFt, hFc, hlt, hlc, hct, hcc⟩
    refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩ <;> cases b <;> assumption

/-- Collapsing $(\lambda_+, \lambda_-)$ to a single scalar activity $\delta\lambda_\pm = c_\pm
\delta\lambda$ reduces the two-surface variation to one combined scalar force
$(c_+ F_+ + c_- F_-)\,\delta\lambda$. -/
theorem twoSurface_single_scalar_collapse (ξ σt σc Hpp Hpm Hmm lamp lamm cp cm δlam : ℝ) :
    twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm * (cp * δlam) +
        twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm * (cm * δlam) =
      (cp * twoSurfaceTensionForce ξ σt Hpp Hpm lamp lamm +
        cm * twoSurfaceCompressionForce ξ σc Hmm Hpm lamp lamm) * δlam := by
  ring

/-- Non-vacuous witness showing independent tensile-active vs compressive-active KKT regimes
under nonzero latent hardening $H_{+-} > 0$. -/
theorem twoSurface_independent_latent_witness :
    ∃ (σt σc Hpp Hpm Hmm lamp lamm ξ₁ δlamp₁ δlamm₁ ξ₂ δlamp₂ δlamm₂ : ℝ),
      0 < Hpm ∧
      IsDirectionalKKT
        (fun b : Bool ↦ if b then twoSurfaceTensionForce ξ₁ σt Hpp Hpm lamp lamm
          else twoSurfaceCompressionForce ξ₁ σc Hmm Hpm lamp lamm)
        (fun b : Bool ↦ if b then δlamp₁ else δlamm₁) ∧
      0 < δlamp₁ ∧ δlamm₁ = 0 ∧
      IsDirectionalKKT
        (fun b : Bool ↦ if b then twoSurfaceTensionForce ξ₂ σt Hpp Hpm lamp lamm
          else twoSurfaceCompressionForce ξ₂ σc Hmm Hpm lamp lamm)
        (fun b : Bool ↦ if b then δlamp₂ else δlamm₂) ∧
      δlamp₂ = 0 ∧ 0 < δlamm₂ := by
  refine ⟨10, 10, 2, 1, 2, 1, 1, 13, 1, 0, -13, 0, 1, by norm_num, ?_, by norm_num, rfl,
    ?_, rfl, by norm_num⟩
  · rw [twoSurface_variational_kkt_iff, twoSurfaceTensionForce_apply,
      twoSurfaceCompressionForce_apply]
    norm_num
  · rw [twoSurface_variational_kkt_iff, twoSurfaceTensionForce_apply,
      twoSurfaceCompressionForce_apply]
    norm_num

end Papers.arxiv_2608_25991
