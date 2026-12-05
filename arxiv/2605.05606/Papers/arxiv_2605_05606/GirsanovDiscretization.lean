module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Wang, Arnab Ganguly, "Variational
   Smoothing and Inference for SDEs from Sparse Data with Dynamic Neural Flows",
   arXiv:2605.05606 (v1), https://arxiv.org/abs/2605.05606. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2605_05606.BackwardScorePDE
public import Papers.arxiv_2605_05606.VariationalELBO
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Girsanov KL Divergence, Controlled ELBO, Euler–Maruyama Reparameterization, and Benchmark SDEs

Formalizes Section 3.2 (Computing and maximizing ELBO via Girsanov's theorem, Euler–Maruyama
time discretization, deterministic reparameterization map $\Phi$, and Monte Carlo ELBO),
Section 4 (2D Michaelis–Menten and 4D Ring-Coupled Double Well benchmark SDE systems),
Appendix B (Girsanov Radon–Nikodym and KL divergence between diffusion laws `\label{eq:kl-sde}`,
together with the controlled ELBO `\label{eq:elbo-controlled}` vs `\label{eq:elbo-expression}`),
and Appendix C (1D Geometric Brownian Motion and 1D Double Well systems) of Yu Wang and
Arnab Ganguly, *Variational Smoothing and Inference for SDEs from Sparse Data with Dynamic
Neural Flows* (`arXiv:2605.05606v1`).

## Main declarations

* `Papers.arxiv_2605_05606.girsanovDriftMismatch`,
  `Papers.arxiv_2605_05606.sum_sq_girsanovDriftMismatch_eq_inv_quadForm`,
  `Papers.arxiv_2605_05606.girsanovDriftMismatch_controlledPosteriorDrift`,
  `Papers.arxiv_2605_05606.sum_sq_girsanovDriftMismatch_controlledPosteriorDrift`,
  `Papers.arxiv_2605_05606.inv_quadForm_controlledPosteriorDrift_sub`: the Girsanov drift
  mismatch vector $u(x) = \sigma(x)^{-1}(b_1(x) - b_0(x))$ (Appendix B line 819), the quadratic
  identity $\|u(x)\|_2^2 = (b_1(x) - b_0(x))^\top a(x)^{-1}(b_1(x) - b_0(x))$, and the controlled
  posterior drift specialization $b_1 - b_0 = a(x)\widetilde{s}$ proving
  $\|u(\kappa, t, x)\|_2^2 = \widetilde{s}(\kappa, x, t)^\top a(x)\widetilde{s}(\kappa, x, t)$.
* `Papers.arxiv_2605_05606.girsanovTiltedPathMeasure`,
  `Papers.arxiv_2605_05606.toReal_klDiv_girsanovTiltedPathMeasure`,
  `Papers.arxiv_2605_05606.toReal_klDiv_prod_girsanovTiltedPathMeasure`: the measure-theoretic
  Girsanov KL divergence theorem (`\label{eq:kl-sde}`, Appendix B lines 841–858)
  $\mathrm{KL}(\Pi_1 \,\|\, \Pi_0) = \mathrm{KL}(\mu_1 \,\|\, \mu_0) +
  \frac{1}{2}\mathbb{E}_{\Pi_1}[\int_0^T \|u(X_1(t))\|^2\,\mathrm{d}t]$.
* `Papers.arxiv_2605_05606.controlledELBO`,
  `Papers.arxiv_2605_05606.pathELBO_eq_controlledELBO`,
  `Papers.arxiv_2605_05606.appendixB_elbo_expression_literal`,
  `Papers.arxiv_2605_05606.controlledELBO_ne_appendixB_elbo_expression_literal`: the explicit
  controlled ELBO theorem (`\label{eq:elbo-controlled}`, Section 3.2 Eq. (12)), together with the
  counterexample and repair for the $a^{-1}$ vs $a$ discrepancy in Appendix B Eq. (17).
* `Papers.arxiv_2605_05606.eulerMaruyamaOneStep`,
  `Papers.arxiv_2605_05606.reparameterizedTrajectory`,
  `Papers.arxiv_2605_05606.reparameterizedTrajectory_eq_add_sum`,
  `Papers.arxiv_2605_05606.differentiable_reparameterizedTrajectory`,
  `Papers.arxiv_2605_05606.monteCarloTrajectoryTerm`,
  `Papers.arxiv_2605_05606.monteCarloELBO`: the Euler–Maruyama one-step map $\phi_\kappa$,
  deterministic trajectory recursion $\Phi(\kappa, x_0, \bm{\xi}_{1:N_0})$, differentiability in
  $\kappa$ for backpropagation, and Monte Carlo
  ELBO.
* `Papers.arxiv_2605_05606.michaelisMentenDrift`,
  `Papers.arxiv_2605_05606.ringNeighbors`,
  `Papers.arxiv_2605_05606.ringDoubleWellDrift`,
  `Papers.arxiv_2605_05606.gbm1DDrift`,
  `Papers.arxiv_2605_05606.doubleWell1DDrift`,
  `Papers.arxiv_2605_05606.exists_exponential_backwardKolmogorov_and_score_witness`: the
  concrete benchmark SDE models of Section 4 and Appendix C and an explicit smooth positive
  backward-Kolmogorov / Proposition 1 witness.

## Source correspondence

* `main.tex` (`arXiv:2605.05606v1`):
  * Section 3.2, `\label{eq:elbo-controlled}` (lines 444–475): `controlledELBO`,
    `pathELBO_eq_controlledELBO`.
  * Section 3.2, `\label{eq:one-step-map}` and `\label{eq:elbo-mc}` (lines 477–513):
    `eulerMaruyamaOneStep`, `reparameterizedTrajectory`,
    `reparameterizedTrajectory_eq_add_sum`, `differentiable_reparameterizedTrajectory`,
    `monteCarloTrajectoryTerm`, `monteCarloELBO`.
  * Section 4 (lines 576–617): `michaelisMentenDrift`, `ringNeighbors`,
    `ringDoubleWellDrift`.
  * Appendix B, `\label{eq:kl-sde}` and `\label{eq:elbo-expression}` (lines 811–888):
    `girsanovDriftMismatch`, `sum_sq_girsanovDriftMismatch_eq_inv_quadForm`,
    `girsanovDriftMismatch_controlledPosteriorDrift`,
    `sum_sq_girsanovDriftMismatch_controlledPosteriorDrift`,
    `inv_quadForm_controlledPosteriorDrift_sub`, `girsanovTiltedPathMeasure`,
    `toReal_klDiv_girsanovTiltedPathMeasure`, `toReal_klDiv_prod_girsanovTiltedPathMeasure`,
    `appendixB_elbo_expression_literal`, `controlledELBO_ne_appendixB_elbo_expression_literal`.
  * Appendix C, `\label{app:gbm}` (lines 989–1014): `gbm1DDrift`, `doubleWell1DDrift`.

## Formalization Notes

* Appendix B, Equation (17) (`\label{eq:elbo-expression}`, `main.tex:876-887`) writes
  $\widetilde{s}(t, \widetilde{X}(t))^\top a^{-1}(\widetilde{X}(t))
  \widetilde{s}(t, \widetilde{X}(t))$ in the quadratic penalty integrand of the ELBO for the
  controlled posterior SDE `\eqref{eq:SDE-post-approx}` with drift
  $\widetilde{b}(\kappa, t, x) = b(\kappa, x) + a(x)\widetilde{s}(\kappa, x, t)$. Substituting
  $b_1 - b_0 = \widetilde{b} - b = a(x)\widetilde{s}$ into the Girsanov KL divergence
  $\frac{1}{2}\mathbb{E}[\int_0^T (b_1 - b_0)^\top a^{-1}(b_1 - b_0)\,\mathrm{d}t]$ from
  `\eqref{eq:kl-sde}` yields
  $(a(x)\widetilde{s})^\top a(x)^{-1}(a(x)\widetilde{s}) = \widetilde{s}^\top a(x)\widetilde{s}$
  (with $a$, not $a^{-1}$), matching Section 3.2 Equation (12) (`\label{eq:elbo-controlled}`,
  `main.tex:465-475`) and Equation (14) (`\label{eq:elbo-mc}`, `main.tex:498-510`). We provide a
  compiling counterexample (`controlledELBO_ne_appendixB_elbo_expression_literal`) on the paper's
  isotropic diffusion $\sigma = 0.3\,I_2$ ($a = 0.09\,I_2 \ne a^{-1}$) and prove the repaired
  statement (`inv_quadForm_controlledPosteriorDrift_sub` and `pathELBO_eq_controlledELBO`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset InformationTheory Matrix MeasureTheory Real Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_05606

/-! ### Section 1: Girsanov Drift Mismatch and Quadratic Form Calculus
(Appendix B, lines 811–860) -/

section GirsanovDriftCalculus

variable {K₀ : Type*} {d : ℕ}

/-- The Girsanov drift mismatch vector
$$u(x) = \sigma(x)^{-1}\big(b_1(x) - b_0(x)\big)$$
between two Itô diffusions sharing diffusion coefficient $\sigma(x)$ (Appendix B, line 819). -/
noncomputable def girsanovDriftMismatch (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b₀ b₁ : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  (σ x)⁻¹ *ᵥ (b₁ x - b₀ x)

/-- Unfolding equation for `girsanovDriftMismatch`. -/
theorem girsanovDriftMismatch_def (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b₀ b₁ : (Fin d → ℝ) → Fin d → ℝ) :
    girsanovDriftMismatch σ b₀ b₁ = fun x ↦ (σ x)⁻¹ *ᵥ (b₁ x - b₀ x) := rfl

/-- Pointwise evaluation of `girsanovDriftMismatch`. -/
@[simp, grind =]
theorem girsanovDriftMismatch_apply (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b₀ b₁ : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    girsanovDriftMismatch σ b₀ b₁ x = (σ x)⁻¹ *ᵥ (b₁ x - b₀ x) := rfl

/-- When the two drifts coincide, `girsanovDriftMismatch` is zero. -/
theorem girsanovDriftMismatch_self (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b₀ : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    girsanovDriftMismatch σ b₀ b₀ x = 0 := by
  simp [girsanovDriftMismatch_apply]

/-- The nonsingular inverse of $a(x) = \sigma(x)\sigma(x)^\top$ is
$(\sigma(x)^{-1})^\top \sigma(x)^{-1}$. -/
theorem inv_diffusionMatrix (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    (diffusionMatrix σ x)⁻¹ = ((σ x)⁻¹).transpose * (σ x)⁻¹ := by
  rw [diffusionMatrix_apply, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]

/-- **Girsanov drift quadratic form identity (Appendix B, lines 845–858)**:
for $a(x) = \sigma(x)\sigma(x)^\top$, the squared Euclidean norm
$\|u(x)\|_2^2 = \sum_{k=1}^d u_k(x)^2$ of $u(x) = \sigma(x)^{-1}(b_1(x) - b_0(x))$ equals
$$\big(b_1(x) - b_0(x)\big)^\top a(x)^{-1}\big(b_1(x) - b_0(x)\big).$$ -/
theorem sum_sq_girsanovDriftMismatch_eq_inv_quadForm
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b₀ b₁ : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    (∑ k : Fin d, (girsanovDriftMismatch σ b₀ b₁ x k) ^ 2) =
      diffusionQuadForm (diffusionMatrix σ x)⁻¹ (b₁ x - b₀ x) := by
  rw [diffusionQuadForm_eq_dotProduct, inv_diffusionMatrix σ x, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    girsanovDriftMismatch_apply]
  simp only [dotProduct, sq]

/-- For the controlled posterior SDE drift (`\label{eq:SDE-post-approx}`, Eq. (10))
$\widetilde{b}(\kappa, t, x) = b(\kappa, x) + a(x)\widetilde{s}(\kappa, x, t)$ with invertible
$\sigma(x)$, the Girsanov drift mismatch vector is
$$u(\kappa, t, x) = \sigma(x)^{-1}\big(\widetilde{b}(\kappa, t, x) - b(\kappa, x)\big) =
\sigma(x)^\top \widetilde{s}(\kappa, x, t).$$ -/
theorem girsanovDriftMismatch_controlledPosteriorDrift
    (b : K₀ → (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (κ : K₀) (t : ℝ) {x : Fin d → ℝ} (hσ : IsUnit (σ x).det) :
    girsanovDriftMismatch σ (b κ) (controlledPosteriorDrift b σ s_tilde κ t) x =
      (σ x).transpose *ᵥ s_tilde κ x t := by
  rw [girsanovDriftMismatch_apply, controlledPosteriorDrift_apply, add_sub_cancel_left,
    diffusionMatrix_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_left _ _ hσ]

/-- **Controlled posterior Girsanov energy identity (Section 3.2)**:
for the controlled posterior drift $\widetilde{b}(\kappa, t, x) = b(\kappa, x) +
a(x)\widetilde{s}(\kappa, x, t)$ with invertible $\sigma(x)$, the squared Girsanov drift norm
$\|u(\kappa, t, x)\|_2^2$ equals
$$\widetilde{s}(\kappa, x, t)^\top a(x) \widetilde{s}(\kappa, x, t).$$ -/
theorem sum_sq_girsanovDriftMismatch_controlledPosteriorDrift
    (b : K₀ → (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (κ : K₀) (t : ℝ) {x : Fin d → ℝ} (hσ : IsUnit (σ x).det) :
    (∑ k : Fin d,
        (girsanovDriftMismatch σ (b κ) (controlledPosteriorDrift b σ s_tilde κ t) x k) ^ 2) =
      diffusionQuadForm (diffusionMatrix σ x) (s_tilde κ x t) := by
  rw [girsanovDriftMismatch_controlledPosteriorDrift b σ s_tilde κ t hσ,
    diffusionQuadForm_diffusionMatrix]

/-- **Repaired Appendix B Eq. (17) quadratic form identity (`\label{eq:elbo-controlled}` vs
`\label{eq:elbo-expression}`)**:
substituting $b_1 - b_0 = \widetilde{b}(\kappa, t, x) - b(\kappa, x) =
a(x)\widetilde{s}(\kappa, x, t)$ into $(b_1 - b_0)^\top a(x)^{-1}(b_1 - b_0)$ yields
$$\big(\widetilde{b}(\kappa, t, x) - b(\kappa, x)\big)^\top a(x)^{-1}
\big(\widetilde{b}(\kappa, t, x) - b(\kappa, x)\big) =
\widetilde{s}(\kappa, x, t)^\top a(x) \widetilde{s}(\kappa, x, t)$$
with $a(x)$ (as in Section 3.2 `\label{eq:elbo-controlled}`), rather than $a(x)^{-1}$ (as written
in Appendix B `\label{eq:elbo-expression}`). -/
theorem inv_quadForm_controlledPosteriorDrift_sub
    (b : K₀ → (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (κ : K₀) (t : ℝ) {x : Fin d → ℝ} (hσ : IsUnit (σ x).det) :
    diffusionQuadForm (diffusionMatrix σ x)⁻¹
        (controlledPosteriorDrift b σ s_tilde κ t x - b κ x) =
      diffusionQuadForm (diffusionMatrix σ x) (s_tilde κ x t) := by
  rw [← sum_sq_girsanovDriftMismatch_eq_inv_quadForm σ (b κ)
      (controlledPosteriorDrift b σ s_tilde κ t) x,
    sum_sq_girsanovDriftMismatch_controlledPosteriorDrift b σ s_tilde κ t hσ]

end GirsanovDriftCalculus

/-! ### Section 2: Measure-Theoretic Girsanov KL Divergence and
Controlled ELBO (`\label{eq:elbo-controlled}` vs `\label{eq:elbo-expression}`) -/

section GirsanovKLAndControlledELBO

variable {K₀ Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {d d₀ M₀ : ℕ}

/-- Path measure tilted by a Girsanov exponential martingale density
$$\frac{\mathrm{d}P_1}{\mathrm{d}P_0}(\omega) = \exp\!\left(M(\omega) -
\frac{1}{2} E(\omega)\right),$$
where $M(\omega) = \int_0^T u(X(t))^\top \mathrm{d}W(t)$ is the $P_0$-Itô integral and
$E(\omega) = \int_0^T \|u(X(t))\|^2\,\mathrm{d}t$ is the integrated squared drift mismatch
(Appendix B, lines 824–833). -/
noncomputable def girsanovTiltedPathMeasure (P₀ : Measure Ω) (M E : Ω → ℝ) : Measure Ω :=
  P₀.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (M ω - (1 / 2 : ℝ) * E ω))

/-- Unfolding equation for `girsanovTiltedPathMeasure`. -/
theorem girsanovTiltedPathMeasure_def (P₀ : Measure Ω) (M E : Ω → ℝ) :
    girsanovTiltedPathMeasure P₀ M E =
      P₀.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (M ω - (1 / 2 : ℝ) * E ω)) := rfl

/-- `girsanovTiltedPathMeasure` is absolutely continuous with respect to $P_0$. -/
theorem girsanovTiltedPathMeasure_absolutelyContinuous (P₀ : Measure Ω) (M E : Ω → ℝ) :
    girsanovTiltedPathMeasure P₀ M E ≪ P₀ :=
  withDensity_absolutelyContinuous _ _

/-- **Girsanov KL divergence formula for coinciding initial laws (`\label{eq:kl-sde}`,
Appendix B lines 835–858)**:
let $P_1 = \mathrm{girsanovTiltedPathMeasure}\,P_0\,M\,E$ be a probability measure on $\Omega$.
Since $\widetilde{W}(t) = W(t) - \int_0^t u(X(s))\,\mathrm{d}s$ is a Brownian motion under $P_1$,
the $P_1$-stochastic integral $\widetilde{M}(\omega) = M(\omega) - E(\omega)$ has zero
$P_1$-expectation ($\int \omega, (M(\omega) - E(\omega))\,\partial P_1 = 0$), and the KL
divergence is given by
$$\mathrm{KL}(P_1 \,\|\, P_0) = \frac{1}{2}\,\mathbb{E}_{P_1}[E].$$ -/
theorem toReal_klDiv_girsanovTiltedPathMeasure {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {M E : Ω → ℝ}
    (hM_meas : Measurable M) (hE_meas : Measurable E)
    (hP₁_prob : IsProbabilityMeasure (girsanovTiltedPathMeasure P₀ M E))
    (hMtilde_int : Integrable (fun ω ↦ M ω - E ω) (girsanovTiltedPathMeasure P₀ M E))
    (hE_int : Integrable E (girsanovTiltedPathMeasure P₀ M E))
    (hMtilde_zero : ∫ ω, (M ω - E ω) ∂(girsanovTiltedPathMeasure P₀ M E) = 0) :
    (klDiv (girsanovTiltedPathMeasure P₀ M E) P₀).toReal =
      (1 / 2 : ℝ) * ∫ ω, E ω ∂(girsanovTiltedPathMeasure P₀ M E) := by
  let P₁ := girsanovTiltedPathMeasure P₀ M E
  have h_ac : P₁ ≪ P₀ := girsanovTiltedPathMeasure_absolutelyContinuous P₀ M E
  have hd_meas : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (M ω - (1 / 2 : ℝ) * E ω))) :=
    (hM_meas.sub (hE_meas.const_mul (1 / 2))).exp.ennreal_ofReal
  have hrn : P₁.rnDeriv P₀ =ᵐ[P₀]
      fun ω ↦ ENNReal.ofReal (Real.exp (M ω - (1 / 2 : ℝ) * E ω)) :=
    Measure.rnDeriv_withDensity P₀ hd_meas
  have hllr : llr P₁ P₀ =ᵐ[P₁] fun ω ↦ (M ω - E ω) + (1 / 2 : ℝ) * E ω := by
    refine h_ac.ae_le (hrn.mono fun ω hω ↦ ?_)
    rw [llr_def]
    dsimp only
    rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    ring
  have hllr_int : Integrable (llr P₁ P₀) P₁ :=
    (hMtilde_int.add (hE_int.const_mul (1 / 2))).congr hllr.symm
  rw [toReal_klDiv h_ac hllr_int]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr, integral_add hMtilde_int (hE_int.const_mul (1 / 2)),
    hMtilde_zero, zero_add, integral_const_mul]

/-- **General Girsanov KL divergence theorem with initial distributions $\mu_1, \mu_0$
(`\label{eq:kl-sde}`, Eq. (16), Appendix B lines 841–846)**:
for initial state laws $\mu_1, \mu_0$ on $\mathbb{R}^d$ with finite relative entropy
`klDiv μ₁ μ₀ ≠ ⊤` and Girsanov-tilted path law $P_1$ relative to $P_0$,
$$\mathrm{KL}(\mu_1 \otimes P_1 \,\|\, \mu_0 \otimes P_0) =
\mathrm{KL}(\mu_1 \,\|\, \mu_0) + \frac{1}{2}\,\mathbb{E}_{P_1}[E].$$ -/
theorem toReal_klDiv_prod_girsanovTiltedPathMeasure
    {μ₁ μ₀ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hμ_kl : klDiv μ₁ μ₀ ≠ ∞)
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {M E : Ω → ℝ}
    (hM_meas : Measurable M) (hE_meas : Measurable E)
    (hP₁_prob : IsProbabilityMeasure (girsanovTiltedPathMeasure P₀ M E))
    (hMtilde_int : Integrable (fun ω ↦ M ω - E ω) (girsanovTiltedPathMeasure P₀ M E))
    (hE_int : Integrable E (girsanovTiltedPathMeasure P₀ M E))
    (hMtilde_zero : ∫ ω, (M ω - E ω) ∂(girsanovTiltedPathMeasure P₀ M E) = 0) :
    (klDiv (μ₁.prod (girsanovTiltedPathMeasure P₀ M E)) (μ₀.prod P₀)).toReal =
      (klDiv μ₁ μ₀).toReal +
        (1 / 2 : ℝ) * ∫ ω, E ω ∂(girsanovTiltedPathMeasure P₀ M E) := by
  let P₁ := girsanovTiltedPathMeasure P₀ M E
  have h_ac : P₁ ≪ P₀ := girsanovTiltedPathMeasure_absolutelyContinuous P₀ M E
  have hd_meas : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (M ω - (1 / 2 : ℝ) * E ω))) :=
    (hM_meas.sub (hE_meas.const_mul (1 / 2))).exp.ennreal_ofReal
  have hrn : P₁.rnDeriv P₀ =ᵐ[P₀]
      fun ω ↦ ENNReal.ofReal (Real.exp (M ω - (1 / 2 : ℝ) * E ω)) :=
    Measure.rnDeriv_withDensity P₀ hd_meas
  have hllr : llr P₁ P₀ =ᵐ[P₁] fun ω ↦ (M ω - E ω) + (1 / 2 : ℝ) * E ω := by
    refine h_ac.ae_le (hrn.mono fun ω hω ↦ ?_)
    rw [llr_def]
    dsimp only
    rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    ring
  have hllr_int : Integrable (llr P₁ P₀) P₁ :=
    (hMtilde_int.add (hE_int.const_mul (1 / 2))).congr hllr.symm
  have hP_kl : klDiv P₁ P₀ ≠ ∞ := klDiv_ne_top h_ac hllr_int
  rw [TauCeti.klDiv_prod_prod, ENNReal.toReal_add hμ_kl hP_kl,
    toReal_klDiv_girsanovTiltedPathMeasure hM_meas hE_meas hP₁_prob hMtilde_int hE_int
      hMtilde_zero]

/-- Pathwise integrated score quadratic form
$$\int_0^T \widetilde{s}(\kappa, X(t), t)^\top a(X(t)) \widetilde{s}(\kappa, X(t), t)\,\mathrm{d}t$$
for a continuous trajectory $X \in C([0, T], \mathbb{R}^d)$. -/
noncomputable def pathIntegratedScoreEnergy
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (κ : K₀) (X : PathSpace T d) : ℝ :=
  ∫ t : Set.Icc (0 : ℝ) T,
    diffusionQuadForm (diffusionMatrix σ (X t)) (s_tilde κ (X t) (t : ℝ))
    ∂(Measure.comap Subtype.val (volume.restrict (Set.Icc (0 : ℝ) T)))

/-- Unfolding equation for `pathIntegratedScoreEnergy`. -/
theorem pathIntegratedScoreEnergy_def
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ) (κ : K₀) :
    pathIntegratedScoreEnergy (T := T) σ s_tilde κ = fun X ↦
      ∫ t : Set.Icc (0 : ℝ) T,
        diffusionQuadForm (diffusionMatrix σ (X t)) (s_tilde κ (X t) (t : ℝ))
        ∂(Measure.comap Subtype.val (volume.restrict (Set.Icc (0 : ℝ) T))) := rfl

/-- Nonnegativity of `pathIntegratedScoreEnergy`. -/
theorem pathIntegratedScoreEnergy_nonneg
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (κ : K₀) (X : PathSpace T d) :
    0 ≤ pathIntegratedScoreEnergy σ s_tilde κ X :=
  integral_nonneg fun t ↦ diffusionQuadForm_diffusionMatrix_nonneg σ (X t) (s_tilde κ (X t) (t : ℝ))

/-- The explicit controlled-diffusion ELBO (`\label{eq:elbo-controlled}`, Section 3.2 Eq. (12),
lines 465–475):
$$\mathrm{ELBO}(\widetilde{Q}, \kappa \mid \mathbf{y}_{1:M_0}) =
\mathbb{E}_{\widetilde{Q}}\!\left[
\sum_{m=1}^{M_0} \ln \rho_{\mathrm{obs}}(y_m \mid \widetilde{X}(t_m)) -
\frac{1}{2}\int_0^T \widetilde{s}(\kappa, \widetilde{X}(t), t)^\top a(\widetilde{X}(t))
\widetilde{s}(\kappa, \widetilde{X}(t), t)\,\mathrm{d}t\right].$$ -/
noncomputable def controlledELBO
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (Q_tilde : Measure (PathSpace T d)) (κ : K₀) : ℝ :=
  ∫ X, (pathLogObsLikelihood ρ_obs t y X -
    (1 / 2 : ℝ) * pathIntegratedScoreEnergy σ s_tilde κ X) ∂Q_tilde

/-- Unfolding equation for `controlledELBO`. -/
theorem controlledELBO_def
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (Q_tilde : Measure (PathSpace T d)) (κ : K₀) :
    controlledELBO σ ρ_obs s_tilde t y Q_tilde κ =
      ∫ X, (pathLogObsLikelihood ρ_obs t y X -
        (1 / 2 : ℝ) * pathIntegratedScoreEnergy σ s_tilde κ X) ∂Q_tilde := rfl

/-- **Controlled ELBO theorem (`\label{eq:elbo-controlled}`, Section 3.2 lines 465–475)**:
when $\widetilde{Q} = \mathrm{girsanovTiltedPathMeasure}(P_{\mathrm{pre}}(\kappa), M,
\mathrm{pathIntegratedScoreEnergy}\,\sigma\,\widetilde{s}\,\kappa)$ is the Girsanov-tilted law of
the controlled posterior SDE `\eqref{eq:SDE-post-approx}`, `pathELBO` equals `controlledELBO`. -/
theorem pathELBO_eq_controlledELBO
    {P_pre : K₀ → Measure (PathSpace T d)}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (κ : K₀) [IsProbabilityMeasure (P_pre κ)]
    {M : PathSpace T d → ℝ}
    (hM_meas : Measurable M)
    (hE_meas : Measurable (pathIntegratedScoreEnergy (T := T) σ s_tilde κ))
    (hQ_prob : IsProbabilityMeasure
      (girsanovTiltedPathMeasure (P_pre κ) M (pathIntegratedScoreEnergy (T := T) σ s_tilde κ)))
    (hMtilde_int : Integrable (fun X ↦ M X - pathIntegratedScoreEnergy (T := T) σ s_tilde κ X)
      (girsanovTiltedPathMeasure (P_pre κ) M (pathIntegratedScoreEnergy (T := T) σ s_tilde κ)))
    (hE_int : Integrable (pathIntegratedScoreEnergy (T := T) σ s_tilde κ)
      (girsanovTiltedPathMeasure (P_pre κ) M (pathIntegratedScoreEnergy (T := T) σ s_tilde κ)))
    (hlog_int : Integrable (pathLogObsLikelihood ρ_obs t y)
      (girsanovTiltedPathMeasure (P_pre κ) M (pathIntegratedScoreEnergy (T := T) σ s_tilde κ)))
    (hMtilde_zero : ∫ X, (M X - pathIntegratedScoreEnergy (T := T) σ s_tilde κ X)
      ∂(girsanovTiltedPathMeasure (P_pre κ) M
        (pathIntegratedScoreEnergy (T := T) σ s_tilde κ)) = 0) :
    let Q_tilde :=
      girsanovTiltedPathMeasure (P_pre κ) M (pathIntegratedScoreEnergy (T := T) σ s_tilde κ)
    pathELBO P_pre ρ_obs t y Q_tilde κ =
      controlledELBO σ ρ_obs s_tilde t y Q_tilde κ := by
  intro Q_tilde
  rw [pathELBO_def, controlledELBO_def,
    toReal_klDiv_girsanovTiltedPathMeasure hM_meas hE_meas hQ_prob hMtilde_int hE_int
      hMtilde_zero,
    integral_sub hlog_int (hE_int.const_mul (1 / 2)), integral_const_mul]

/-- The literal quadratic integrand written in Appendix B Eq. (17) (`\label{eq:elbo-expression}`,
line 884), which uses $a(X(t))^{-1}$ instead of $a(X(t))$ directly on $\widetilde{s}$:
$$\mathbb{E}_{\widetilde{Q}}\!\left[
\sum_{m=1}^{M_0} \ln \rho_{\mathrm{obs}}(y_m \mid \widetilde{X}(t_m)) -
\frac{1}{2}\int_0^T \widetilde{s}(\kappa, \widetilde{X}(t), t)^\top a(\widetilde{X}(t))^{-1}
\widetilde{s}(\kappa, \widetilde{X}(t), t)\,\mathrm{d}t\right].$$ -/
noncomputable def appendixB_elbo_expression_literal
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (Q_tilde : Measure (PathSpace T d)) (κ : K₀) : ℝ :=
  ∫ X, (pathLogObsLikelihood ρ_obs t y X -
    (1 / 2 : ℝ) * ∫ u : Set.Icc (0 : ℝ) T,
      diffusionQuadForm (diffusionMatrix σ (X u))⁻¹ (s_tilde κ (X u) (u : ℝ))
      ∂(Measure.comap Subtype.val (volume.restrict (Set.Icc (0 : ℝ) T)))) ∂Q_tilde

/-- **Counterexample to the literal $a^{-1}$ exponent in Appendix B Eq. (17)
(`\label{eq:elbo-expression}`, `main.tex:876-887`)**:
on the paper's 2D isotropic diffusion $\sigma(x) = 0.3\,I_2$ (Section 4, line 594, where
$a(x) = 0.09\,I_2$ and $a(x)^{-1} = (0.09)^{-1} I_2$) and constant nonzero score
$\widetilde{s} = (1, 0)$, the true Girsanov quadratic penalty $\widetilde{s}^\top a(x)\widetilde{s}
= 0.09$ differs strictly from the literal Appendix B Eq. (17)
expression $\widetilde{s}^\top a(x)^{-1}\widetilde{s} = 1 / 0.09$. -/
theorem controlledELBO_ne_appendixB_elbo_expression_literal :
    let σ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ (0.3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let v : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → ℝ := ![1, 1]
    IsUnit (σ x).det ∧
      diffusionQuadForm (diffusionMatrix σ x) v = (0.09 : ℝ) ∧
      diffusionQuadForm (diffusionMatrix σ x)⁻¹ v = (1 / 0.09 : ℝ) ∧
      diffusionQuadForm (diffusionMatrix σ x) v ≠
        diffusionQuadForm (diffusionMatrix σ x)⁻¹ v := by
  intro σ v x
  have hdet_val : (σ x).det = 0.09 := by
    dsimp only [σ]
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hunit : IsUnit (σ x).det := by
    rw [hdet_val]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have ha_eq : diffusionMatrix σ x = (0.09 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [diffusionMatrix_apply, σ, Matrix.mul_smul, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.mul_one, smul_smul]
    norm_num
  have hainv_eq : (diffusionMatrix σ x)⁻¹ = (1 / 0.09 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [ha_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.inv_def, Matrix.adjugate_fin_two] <;> norm_num
  have hq1 : diffusionQuadForm (diffusionMatrix σ x) v = 0.09 := by
    rw [ha_eq, diffusionQuadForm_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [v]
  have hq2 : diffusionQuadForm (diffusionMatrix σ x)⁻¹ v = 1 / 0.09 := by
    rw [hainv_eq, diffusionQuadForm_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [v]
  refine ⟨hunit, hq1, hq2, ?_⟩
  rw [hq1, hq2]
  norm_num

end GirsanovKLAndControlledELBO

/-! ### Section 3: Euler–Maruyama Time Discretization, Reparameterization Map $\Phi$, and Monte
Carlo ELBO -/

section ReparameterizationAndMonteCarloELBO

variable {K₀ : Type*} {d d₀ M₀ : ℕ}

/-- The one-step Euler–Maruyama map (`\label{eq:one-step-map}`, Section 3.2 line 481)
$$\phi_\kappa(s, u, y) = u + \widetilde{b}_{\bm{\theta}^*}(\kappa, s, u)\,\Delta +
\sigma(u)\sqrt{\Delta}\,y.$$ -/
noncomputable def eulerMaruyamaOneStep (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Δ : ℝ) (κ : K₀) (s : ℝ)
    (u y : Fin d → ℝ) : Fin d → ℝ :=
  u + Δ • b_tilde κ s u + Real.sqrt Δ • (σ u *ᵥ y)

/-- Unfolding equation for `eulerMaruyamaOneStep`. -/
theorem eulerMaruyamaOneStep_def (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Δ : ℝ) (κ : K₀) :
    eulerMaruyamaOneStep b_tilde σ Δ κ =
      fun s u y ↦ u + Δ • b_tilde κ s u + Real.sqrt Δ • (σ u *ᵥ y) := rfl

/-- Pointwise evaluation of `eulerMaruyamaOneStep`. -/
@[simp, grind =]
theorem eulerMaruyamaOneStep_apply (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Δ : ℝ) (κ : K₀) (s : ℝ)
    (u y : Fin d → ℝ) :
    eulerMaruyamaOneStep b_tilde σ Δ κ s u y =
      u + Δ • b_tilde κ s u + Real.sqrt Δ • (σ u *ᵥ y) := rfl

/-- The deterministic recursive trajectory reparameterization map
$\widetilde{X}^D = \Phi(\kappa, x_0, \bm{\xi}_{1:N_0})$ (`\label{eq:one-step-map}`, Section 3.2
lines 486–497) defined by $\widetilde{X}^D_0 = x_0$ and
$\widetilde{X}^D_{n+1} = \phi_\kappa(s_n, \widetilde{X}^D_n, \xi_n)$. -/
noncomputable def reparameterizedTrajectory (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (s_grid : ℕ → ℝ) (Δ : ℝ)
    (κ : K₀) (x₀ : Fin d → ℝ) (ξ : ℕ → Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => x₀
  | n + 1 =>
    eulerMaruyamaOneStep b_tilde σ Δ κ (s_grid n)
      (reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ n) (ξ n)

/-- Initial state $\Phi(\kappa, x_0, \bm{\xi})_0 = x_0$ of `reparameterizedTrajectory`. -/
@[simp, grind =]
theorem reparameterizedTrajectory_zero (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (s_grid : ℕ → ℝ) (Δ : ℝ)
    (κ : K₀) (x₀ : Fin d → ℝ) (ξ : ℕ → Fin d → ℝ) :
    reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ 0 = x₀ := rfl

/-- One-step recursion $\widetilde{X}^D_{n+1} = \phi_\kappa(s_n, \widetilde{X}^D_n, \xi_n)$ for
`reparameterizedTrajectory`. -/
@[simp, grind =]
theorem reparameterizedTrajectory_succ (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (s_grid : ℕ → ℝ) (Δ : ℝ)
    (κ : K₀) (x₀ : Fin d → ℝ) (ξ : ℕ → Fin d → ℝ) (n : ℕ) :
    reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ (n + 1) =
      eulerMaruyamaOneStep b_tilde σ Δ κ (s_grid n)
        (reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ n) (ξ n) := rfl

/-- Telescoping sum decomposition of the discretized trajectory $\widetilde{X}^D_n$:
$$\widetilde{X}^D_n = x_0 + \sum_{k=0}^{n-1} \Delta\,\widetilde{b}(\kappa, s_k, \widetilde{X}^D_k) +
\sum_{k=0}^{n-1} \sqrt{\Delta}\,\sigma(\widetilde{X}^D_k)\,\xi_k.$$ -/
theorem reparameterizedTrajectory_eq_add_sum (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (s_grid : ℕ → ℝ) (Δ : ℝ)
    (κ : K₀) (x₀ : Fin d → ℝ) (ξ : ℕ → Fin d → ℝ) (n : ℕ) :
    reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ n =
      x₀ +
        (∑ k ∈ Finset.range n,
          Δ • b_tilde κ (s_grid k) (reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ k)) +
        (∑ k ∈ Finset.range n,
          Real.sqrt Δ •
            (σ (reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ k) *ᵥ ξ k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reparameterizedTrajectory_succ, eulerMaruyamaOneStep_apply,
      Finset.sum_range_succ, Finset.sum_range_succ]
    nth_rw 1 [ih]
    abel

/-- **Differentiability of the reparameterized trajectory $\kappa \mapsto
\Phi(\kappa, x_0, \bm{\xi})_n$ (Section 3.2, line 512)**:
when $(\kappa, u) \mapsto \widetilde{b}(\kappa, s_n, u)$ and $u \mapsto \sigma(u)$ are
differentiable, the map $\kappa \mapsto \Phi(\kappa, x_0, \bm{\xi})_n$ is differentiable for every
time step $n \in \mathbb{N}$ and noise realization $\bm{\xi}$, enabling gradient backpropagation in
the M-step. -/
theorem differentiable_reparameterizedTrajectory {d₀_param : ℕ}
    {b_tilde : (Fin d₀_param → ℝ) → ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (s_grid : ℕ → ℝ) (Δ : ℝ) (x₀ : Fin d → ℝ) (ξ : ℕ → Fin d → ℝ)
    (hb : ∀ n : ℕ, Differentiable ℝ
      (fun p : (Fin d₀_param → ℝ) × (Fin d → ℝ) ↦ b_tilde p.1 (s_grid n) p.2))
    (hσ : ∀ i j : Fin d, Differentiable ℝ (fun u : Fin d → ℝ ↦ σ u i j)) (n : ℕ) :
    Differentiable ℝ
      (fun κ : Fin d₀_param → ℝ ↦ reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ n) := by
  induction n with
  | zero =>
    simp only [reparameterizedTrajectory_zero]
    exact differentiable_const x₀
  | succ n ih =>
    simp only [reparameterizedTrajectory_succ, eulerMaruyamaOneStep_apply]
    have hpair : Differentiable ℝ
        (fun κ : Fin d₀_param → ℝ ↦
          (κ, reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ n)) :=
      differentiable_id.prodMk ih
    have hb_comp : Differentiable ℝ
        (fun κ : Fin d₀_param → ℝ ↦
          b_tilde κ (s_grid n) (reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ n)) :=
      (hb n).comp hpair
    have hσ_comp : Differentiable ℝ
        (fun κ : Fin d₀_param → ℝ ↦
          σ (reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ n) *ᵥ ξ n) := by
      rw [differentiable_pi]
      intro i
      simp only [mulVec, dotProduct]
      exact Differentiable.fun_sum fun j _ ↦ ((hσ i j).comp ih).mul (differentiable_const (ξ n j))
    exact (ih.add (hb_comp.const_smul Δ)).add (hσ_comp.const_smul (Real.sqrt Δ))

/-- The single-trajectory discretized ELBO functional for a noise sample $\bm{\xi}^{(l)}$
(`\label{eq:elbo-mc}`, Eq. (14), lines 502–509):
$$\sum_{m=1}^{M_0} \ln \rho_{\mathrm{obs}}\big(y_m \mid \widetilde{X}^{D,(l)}_{n_m}\big) -
\frac{1}{2}\sum_{m=1}^{M_0}\sum_{n \in I_m}
g_{\theta_m^*}^\top\big(\widetilde{X}^{D,(l)}_n, s_n\big)\,
a\big(\widetilde{X}^{D,(l)}_n\big)\,
g_{\theta_m^*}\big(\widetilde{X}^{D,(l)}_n, s_n\big)\,\Delta.$$ -/
noncomputable def monteCarloTrajectoryTerm
    (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (g_score : Fin M₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (s_grid : ℕ → ℝ) (Δ : ℝ)
    (n_obs : Fin M₀ → ℕ) (I_interval : Fin M₀ → Finset ℕ)
    (y : Fin M₀ → Fin d₀ → ℝ) (x₀ : Fin d → ℝ)
    (κ : K₀) (ξ : ℕ → Fin d → ℝ) : ℝ :=
  let X_D := reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ
  (∑ m : Fin M₀, Real.log (ρ_obs (y m) (X_D (n_obs m)))) -
    (1 / 2 : ℝ) * ∑ m : Fin M₀, ∑ n ∈ I_interval m,
      diffusionQuadForm (diffusionMatrix σ (X_D n)) (g_score m (X_D n) (s_grid n)) * Δ

/-- Unfolding equation for `monteCarloTrajectoryTerm`. -/
theorem monteCarloTrajectoryTerm_def
    (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (g_score : Fin M₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (s_grid : ℕ → ℝ) (Δ : ℝ)
    (n_obs : Fin M₀ → ℕ) (I_interval : Fin M₀ → Finset ℕ)
    (y : Fin M₀ → Fin d₀ → ℝ) (x₀ : Fin d → ℝ)
    (κ : K₀) (ξ : ℕ → Fin d → ℝ) :
    monteCarloTrajectoryTerm b_tilde σ ρ_obs g_score s_grid Δ n_obs I_interval y x₀ κ ξ =
      (∑ m : Fin M₀,
        Real.log (ρ_obs (y m)
          (reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ (n_obs m)))) -
        (1 / 2 : ℝ) * ∑ m : Fin M₀, ∑ n ∈ I_interval m,
          diffusionQuadForm
            (diffusionMatrix σ (reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ n))
            (g_score m (reparameterizedTrajectory b_tilde σ s_grid Δ κ x₀ ξ n) (s_grid n)) *
            Δ := rfl

/-- The $L$-sample Monte Carlo approximation of the Evidence Lower Bound (`\label{eq:elbo-mc}`,
Eq. (14), Section 3.2 lines 498–511):
$$\mathrm{ELBO}_{\mathrm{MC}}(\widetilde{Q}^*, \kappa) =
\frac{1}{L}\sum_{l=1}^L \mathrm{monteCarloTrajectoryTerm}(\kappa, \bm{\xi}^{(l)}).$$ -/
noncomputable def monteCarloELBO {L : ℕ}
    (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (g_score : Fin M₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (s_grid : ℕ → ℝ) (Δ : ℝ)
    (n_obs : Fin M₀ → ℕ) (I_interval : Fin M₀ → Finset ℕ)
    (y : Fin M₀ → Fin d₀ → ℝ) (x₀ : Fin d → ℝ)
    (ξ_samples : Fin L → ℕ → Fin d → ℝ) (κ : K₀) : ℝ :=
  (1 / (L : ℝ)) * ∑ l : Fin L,
    monteCarloTrajectoryTerm b_tilde σ ρ_obs g_score s_grid Δ n_obs I_interval y x₀ κ
      (ξ_samples l)

/-- Unfolding equation for `monteCarloELBO`. -/
theorem monteCarloELBO_def {L : ℕ}
    (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (g_score : Fin M₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (s_grid : ℕ → ℝ) (Δ : ℝ)
    (n_obs : Fin M₀ → ℕ) (I_interval : Fin M₀ → Finset ℕ)
    (y : Fin M₀ → Fin d₀ → ℝ) (x₀ : Fin d → ℝ)
    (ξ_samples : Fin L → ℕ → Fin d → ℝ) (κ : K₀) :
    monteCarloELBO b_tilde σ ρ_obs g_score s_grid Δ n_obs I_interval y x₀ ξ_samples κ =
      (1 / (L : ℝ)) * ∑ l : Fin L,
        monteCarloTrajectoryTerm b_tilde σ ρ_obs g_score s_grid Δ n_obs I_interval y x₀ κ
          (ξ_samples l) := rfl

/-- When all $L > 0$ noise trajectories have identical discretized ELBO expectation under a law
$\mathbb{P}_\xi$, the expected Monte Carlo ELBO equals the single-trajectory expected discretized
ELBO. -/
theorem integral_monteCarloELBO {L : ℕ} (hL : 0 < L)
    {Ω_ξ : Type*} [MeasurableSpace Ω_ξ] (P_ξ : Measure Ω_ξ)
    (b_tilde : K₀ → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (g_score : Fin M₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (s_grid : ℕ → ℝ) (Δ : ℝ)
    (n_obs : Fin M₀ → ℕ) (I_interval : Fin M₀ → Finset ℕ)
    (y : Fin M₀ → Fin d₀ → ℝ) (x₀ : Fin d → ℝ)
    (ξ_rv : Fin L → Ω_ξ → ℕ → Fin d → ℝ) (κ : K₀)
    (hint : ∀ l : Fin L, Integrable
      (fun ω ↦ monteCarloTrajectoryTerm b_tilde σ ρ_obs g_score s_grid Δ n_obs I_interval y x₀ κ
        (ξ_rv l ω)) P_ξ)
    {μ_val : ℝ}
    (hmean : ∀ l : Fin L,
      (∫ ω, monteCarloTrajectoryTerm b_tilde σ ρ_obs g_score s_grid Δ n_obs I_interval y x₀ κ
        (ξ_rv l ω) ∂P_ξ) = μ_val) :
    (∫ ω, monteCarloELBO b_tilde σ ρ_obs g_score s_grid Δ n_obs I_interval y x₀
      (fun l ↦ ξ_rv l ω) κ ∂P_ξ) = μ_val := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  simp only [monteCarloELBO_def]
  rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hint l]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hL_ne]

end ReparameterizationAndMonteCarloELBO

/-! ### Section 4: Concrete Benchmark SDE Systems (Section 4 and Appendix C) and
Joint Intended-Domain Non-Vacuity -/

section BenchmarkModels

/-- The 2D Michaelis–Menten (MM) biochemical SDE drift (Section 4, lines 583–595):
$$b_1(x) = -k_1 x_1 x_2 + k_{-1}(J - x_2), \qquad
b_2(x) = -k_1 x_1 x_2 + (k_{-1} + k_2)(J - x_2),$$
modeling substrate $X_S = x_1$ and enzyme $X_E = x_2$ under conservation law $X_E + X_C = J$. -/
def michaelisMentenDrift (k₁ k_inv k₂ J : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-k₁ * x 0 * x 1 + k_inv * (J - x 1),
    -k₁ * x 0 * x 1 + (k_inv + k₂) * (J - x 1)]

/-- Unfolding equation for `michaelisMentenDrift`. -/
theorem michaelisMentenDrift_def (k₁ k_inv k₂ J : ℝ) :
    michaelisMentenDrift k₁ k_inv k₂ J = fun x ↦
      ![-k₁ * x 0 * x 1 + k_inv * (J - x 1),
        -k₁ * x 0 * x 1 + (k_inv + k₂) * (J - x 1)] := rfl

/-- First coordinate $b_1(x)$ of `michaelisMentenDrift`. -/
@[simp, grind =]
theorem michaelisMentenDrift_zero (k₁ k_inv k₂ J : ℝ) (x : Fin 2 → ℝ) :
    michaelisMentenDrift k₁ k_inv k₂ J x 0 = -k₁ * x 0 * x 1 + k_inv * (J - x 1) := rfl

/-- Second coordinate $b_2(x)$ of `michaelisMentenDrift`. -/
@[simp, grind =]
theorem michaelisMentenDrift_one (k₁ k_inv k₂ J : ℝ) (x : Fin 2 → ℝ) :
    michaelisMentenDrift k₁ k_inv k₂ J x 1 = -k₁ * x 0 * x 1 + (k_inv + k₂) * (J - x 1) := rfl

/-- Stoichiometric drift difference identity $b_2(x) - b_1(x) = k_2(J - x_2) = k_2 X_C$ for the
Michaelis–Menten system. -/
theorem michaelisMentenDrift_one_sub_zero (k₁ k_inv k₂ J : ℝ) (x : Fin 2 → ℝ) :
    michaelisMentenDrift k₁ k_inv k₂ J x 1 - michaelisMentenDrift k₁ k_inv k₂ J x 0 =
      k₂ * (J - x 1) := by
  simp only [michaelisMentenDrift_zero, michaelisMentenDrift_one]
  ring

/-- Enzyme-complex and substrate-complex-product conservation laws $X_E + X_C = J$ and
$X_S + X_C + X_P = J'$ (Section 4, line 589) for $X_C = J - X_E$ and
$X_P = J' - X_S - (J - X_E)$. -/
theorem michaelisMenten_conservation_laws (J J' : ℝ) (x : Fin 2 → ℝ) :
    let X_S := x 0
    let X_E := x 1
    let X_C := J - X_E
    let X_P := J' - X_S - X_C
    X_E + X_C = J ∧ X_S + X_C + X_P = J' := by
  intro X_S X_E X_C X_P
  dsimp only [X_S, X_E, X_C, X_P]
  constructor <;> ring

/-- Ring-topology neighbor set $\mathscr{N}(i) = \{i - 1, i + 1\} \subset \mathrm{Fin}\,4$
for the 4D Ring-Coupled Double Well system (Section 4, line 600). -/
def ringNeighbors (i : Fin 4) : Finset (Fin 4) := {i - 1, i + 1}

/-- Explicit verification of the ring neighbor topology $\mathscr{N}(1) = \mathscr{N}(3) =
\{4, 2\}$ and $\mathscr{N}(2) = \mathscr{N}(4) = \{1, 3\}$ (in 0-based indexing:
$\mathscr{N}(0) = \mathscr{N}(2) = \{3, 1\}$ and $\mathscr{N}(1) = \mathscr{N}(3) = \{0, 2\}$). -/
theorem ringNeighbors_values :
    ringNeighbors 0 = {3, 1} ∧
      ringNeighbors 2 = {3, 1} ∧
      ringNeighbors 1 = {0, 2} ∧
      ringNeighbors 3 = {0, 2} := by
  refine ⟨rfl, ?_, rfl, ?_⟩ <;>
    (ext j; fin_cases j <;> decide)

/-- The 4D Ring-Coupled Double Well SDE drift (Section 4, lines 596–601):
$$b_i(k, x) = k_i x_i - x_i^3 + \frac{1}{2}\sum_{j \in \mathscr{N}(i)} (x_j - x_i),
\qquad i \in \mathrm{Fin}\,4.$$ -/
noncomputable def ringDoubleWellDrift (k : Fin 4 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ k i * x i - (x i) ^ 3 + (1 / 2 : ℝ) * ∑ j ∈ ringNeighbors i, (x j - x i)

/-- Unfolding equation for `ringDoubleWellDrift`. -/
theorem ringDoubleWellDrift_def (k : Fin 4 → ℝ) :
    ringDoubleWellDrift k = fun x i ↦
      k i * x i - (x i) ^ 3 + (1 / 2 : ℝ) * ∑ j ∈ ringNeighbors i, (x j - x i) := rfl

/-- Pointwise evaluation of `ringDoubleWellDrift`. -/
@[simp, grind =]
theorem ringDoubleWellDrift_apply (k : Fin 4 → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    ringDoubleWellDrift k x i =
      k i * x i - (x i) ^ 3 + (1 / 2 : ℝ) * ∑ j ∈ ringNeighbors i, (x j - x i) := rfl

/-- The ring-coupling interaction in `ringDoubleWellDrift` has zero sum across the 4 nodes:
$$\sum_{i=1}^4 \frac{1}{2}\sum_{j \in \mathscr{N}(i)} (x_j - x_i) = 0.$$ -/
theorem sum_ringDoubleWell_coupling_eq_zero (x : Fin 4 → ℝ) :
    (∑ i : Fin 4, (1 / 2 : ℝ) * ∑ j ∈ ringNeighbors i, (x j - x i)) = 0 := by
  rw [Fin.sum_univ_four]
  have h0 : (∑ j ∈ ringNeighbors 0, (x j - x 0)) = (x 3 - x 0) + (x 1 - x 0) := by
    rw [show ringNeighbors 0 = {3, 1} from rfl,
      Finset.sum_pair (by decide : (3 : Fin 4) ≠ 1)]
  have h1 : (∑ j ∈ ringNeighbors 1, (x j - x 1)) = (x 0 - x 1) + (x 2 - x 1) := by
    rw [show ringNeighbors 1 = {0, 2} from rfl,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
  have h2 : (∑ j ∈ ringNeighbors 2, (x j - x 2)) = (x 1 - x 2) + (x 3 - x 2) := by
    rw [show ringNeighbors 2 = {1, 3} from rfl,
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
  have h3 : (∑ j ∈ ringNeighbors 3, (x j - x 3)) = (x 2 - x 3) + (x 0 - x 3) := by
    rw [show ringNeighbors 3 = {2, 0} from rfl,
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 0)]
  rw [h0, h1, h2, h3]
  ring

/-- For the paper's ground-truth parameter vector $k = (1, 1, 1, 1)$ (Section 4, line 615), the
homogeneous states $x = (0, 0, 0, 0)$, $(1, 1, 1, 1)$, and $(-1, -1, -1, -1)$ are equilibrium
points of `ringDoubleWellDrift`. -/
theorem ringDoubleWellDrift_equilibria :
    let k_true : Fin 4 → ℝ := fun _ ↦ 1
    ringDoubleWellDrift k_true (fun _ ↦ 0) = 0 ∧
      ringDoubleWellDrift k_true (fun _ ↦ 1) = 0 ∧
      ringDoubleWellDrift k_true (fun _ ↦ -1) = 0 := by
  intro k_true
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [ringDoubleWellDrift_apply, k_true, ringNeighbors] <;> norm_num)

/-- 1D Geometric Brownian Motion drift $b(\theta, x) = \theta x$ (Appendix C, line 999). -/
def gbm1DDrift (θ : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ θ * x 0

/-- Pointwise evaluation of `gbm1DDrift`. -/
@[simp, grind =]
theorem gbm1DDrift_apply (θ : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    gbm1DDrift θ x i = θ * x 0 := rfl

/-- 1D Double Well SDE drift $b(\kappa, x) = \kappa(x - x^3)$ (Appendix C, line 1012). -/
def doubleWell1DDrift (κ : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ κ * (x 0 - (x 0) ^ 3)

/-- Pointwise evaluation of `doubleWell1DDrift`. -/
@[simp, grind =]
theorem doubleWell1DDrift_apply (κ : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    doubleWell1DDrift κ x i = κ * (x 0 - (x 0) ^ 3) := rfl

/-- **Concrete non-degenerate intended-domain witness for Proposition 1
and the posterior SDE drift**:
for a 1D diffusion with constant drift $b(\kappa, x) = \kappa$ and isotropic diffusion
$\sigma(x) = \sigma_0 I_1$ ($\sigma_0 = 0.3$ as in Section 4 and Appendix C), the smooth strictly
positive backward message function
$$w(\kappa, x, t) = \exp\!\left(\alpha x_0 -
\left(\kappa \alpha + \frac{1}{2}\sigma_0^2 \alpha^2\right) t\right) > 0$$
with spatial wavenumber $\alpha = 1 \ne 0$:
1. satisfies the backward Kolmogorov equation
   $\partial_t w(\kappa, x, t) + \mathcal{A}^{(\kappa)} w(\kappa, x, t) = 0$ for all
   $(\kappa, x, t)$,
2. has log-message $h(\kappa, x, t) = \ln w(\kappa, x, t)$ satisfying Proposition 1's nonlinear
   backward PDE `\eqref{eq:backwardPDE-log-post}` with zero residual everywhere, and
3. induces a non-zero backward conditional score $s(\kappa, x, t) = \nabla_x \ln w(\kappa, x, t) =
   (1)$ and shifted posterior drift $\bar{b}(\kappa, t, x) = (\kappa + 0.09) \ne (\kappa) =
   b(\kappa, x)$. -/
theorem exists_exponential_backwardKolmogorov_and_score_witness :
    let b : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun κ _ _ ↦ κ
    let σ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ (0.3 : ℝ)
    let w : ℝ → (Fin 1 → ℝ) → ℝ → ℝ :=
      fun κ x t ↦ Real.exp (x 0 - (κ + (1 / 2 : ℝ) * (0.3 : ℝ) ^ 2) * t)
    (∀ κ x t, 0 < w κ x t) ∧
      (∀ κ x t, backwardKolmogorovResidual b σ w κ x t = 0) ∧
      (∀ κ x t, logBackwardPDEResidual b σ (logMessage w) κ x t = 0) ∧
      (∀ κ x t, backwardConditionalScore w κ x t 0 = 1) ∧
      (∀ κ x t, posteriorDrift b σ w κ t x 0 = κ + (0.09 : ℝ)) ∧
      (∀ κ x t, posteriorDrift b σ w κ t x ≠ b κ x) := by
  intro b σ w
  have hpos : ∀ κ x t, 0 < w κ x t := fun _ _ _ ↦ Real.exp_pos _
  let L0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0
  have h_w_partial : ∀ (κ t : ℝ) (x : Fin 1 → ℝ),
      spatialPartial 0 (fun y ↦ w κ y t) x = w κ x t := by
    intro κ t x
    rw [spatialPartial_apply]
    dsimp only [w]
    have hhas : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0 - (κ + (1 / 2 : ℝ) * (0.3 : ℝ) ^ 2) * t)
        L0 x :=
      (L0.hasFDerivAt (x := x)).sub_const ((κ + (1 / 2 : ℝ) * (0.3 : ℝ) ^ 2) * t)
    rw [hhas.exp.fderiv, smul_apply]
    simp only [L0, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have h_w_partial2 : ∀ (κ t : ℝ) (x : Fin 1 → ℝ),
      spatialPartial2 0 0 (fun y ↦ w κ y t) x = w κ x t := by
    intro κ t x
    rw [spatialPartial2_apply, show spatialPartial 0 (fun y ↦ w κ y t) = fun y ↦ w κ y t from
      funext (h_w_partial κ t), h_w_partial]
  have h_w_time : ∀ (κ : ℝ) (x : Fin 1 → ℝ) (t : ℝ),
      timePartial w κ x t = -(κ + (1 / 2 : ℝ) * (0.3 : ℝ) ^ 2) * w κ x t := by
    intro κ x t
    rw [timePartial_apply]
    dsimp only [w]
    have hhas : HasDerivAt (fun s : ℝ ↦ x 0 - (κ + (1 / 2 : ℝ) * (0.3 : ℝ) ^ 2) * s)
        (0 - (κ + (1 / 2 : ℝ) * (0.3 : ℝ) ^ 2) * 1) t :=
      (hasDerivAt_const t (x 0)).sub
        ((hasDerivAt_id t).const_mul (κ + (1 / 2 : ℝ) * (0.3 : ℝ) ^ 2))
    rw [hhas.exp.deriv]
    ring
  have h_kol : ∀ κ x t, backwardKolmogorovResidual b σ w κ x t = 0 := by
    intro κ x t
    rw [backwardKolmogorovResidual_apply, h_w_time, diffusionGenerator_apply,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
      h_w_partial, h_w_partial2]
    simp only [b, diffusionMatrix_apply, σ, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_one]
    ring
  have h_log_pde : ∀ κ x t, logBackwardPDEResidual b σ (logMessage w) κ x t = 0 := by
    intro κ x t
    have ht_diff : DifferentiableAt ℝ (fun s ↦ w κ x s) t := by
      dsimp only [w]; fun_prop
    have hx_diff : Differentiable ℝ (fun y ↦ w κ y t) := by
      dsimp only [w]; fun_prop
    have hnz : ∀ y, w κ y t ≠ 0 := fun y ↦ (hpos κ y t).ne'
    have hx2_diff : ∀ j : Fin 1,
        DifferentiableAt ℝ (spatialPartial j (fun y ↦ w κ y t)) x := by
      intro j
      rw [Subsingleton.elim j 0,
        show spatialPartial 0 (fun y ↦ w κ y t) = fun y ↦ w κ y t from funext (h_w_partial κ t)]
      exact hx_diff x
    exact logBackwardPDEResidual_logMessage_eq_zero b σ ht_diff hx_diff hnz hx2_diff (h_kol κ x t)
  have h_score : ∀ κ x t, backwardConditionalScore w κ x t 0 = 1 := by
    intro κ x t
    have hx_diff : DifferentiableAt ℝ (fun y ↦ w κ y t) x := by
      dsimp only [w]; fun_prop
    rw [backwardConditionalScore_apply, spatialGrad_apply]
    simp only [logMessage_apply]
    rw [spatialPartial_log 0 hx_diff (hpos κ x t).ne', h_w_partial,
      div_self (hpos κ x t).ne']
  have h_post : ∀ κ x t, posteriorDrift b σ w κ t x 0 = κ + (0.09 : ℝ) := by
    intro κ x t
    rw [posteriorDrift_apply, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_one,
      h_score, mul_one]
    simp only [b, diffusionMatrix_apply, σ, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_one]
    norm_num
  have h_post_ne : ∀ κ x t, posteriorDrift b σ w κ t x ≠ b κ x := by
    intro κ x t h
    have h0 := congrFun h 0
    rw [h_post] at h0
    dsimp only [b] at h0
    linarith
  exact ⟨hpos, h_kol, h_log_pde, h_score, h_post, h_post_ne⟩

end BenchmarkModels

end Papers.arxiv_2605_05606
