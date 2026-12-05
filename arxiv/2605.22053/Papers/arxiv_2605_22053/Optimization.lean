module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Stacked
   Intelligent Metasurface-Assisted Fluid Antenna Systems: Outage Probability", arXiv:2605.22053
   (v1), https://arxiv.org/abs/2605.22053. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22053.LeibnizDerivatives
public import Papers.arxiv_2605_22053.PhaseCalculus

/-!
# Closed-Form Outage Phase Gradient, Algorithm 1, and Intended-Domain Non-Vacuity

This module completes Section IV and Appendix A of `arXiv:2605.22053v1`:

1. **Logarithmic product-rule derivatives of the BDMA outage probability**: proves the general
   logarithmic product-rule identity (`hasDerivAt_prod_div`) and derives the closed-form partial
   derivatives $\frac{\partial P_{\mathrm{out}}}{\partial \tilde{\sigma}^2}$ and
   $\frac{\partial P_{\mathrm{out}}}{\partial |\delta|}$ of the overall BDMA outage probability
   $P_{\mathrm{out}} = \prod_{b=1}^{B} J_b$ (`outageDerivSigma`,
   `hasDerivAt_outageProbability_sigmaTildeSq`, `outageDerivDelta`,
   `hasDerivAt_outageProbability_absDelta`), together with joint differentiability
   `differentiableAt_outageProbability`.
2. **Closed-form SIM phase-shift gradient (Proposition 1) and Algorithm 1**: combines the
   two-channel chain rule `(tilde_sigma^2, |delta|) -> P_out` with the layerwise SIM phase
   derivatives from `PhaseCalculus.lean` to prove Proposition 1 (`outagePhaseGradVec`,
   `hasDerivAt_outageProbability_simPhase`), formalizes the multi-layer Algorithm 1 projected
   gradient step and trajectory (`simPhaseGradientStep`, `simPhaseGradientIter`), and proves a
   comprehensive intended-domain non-vacuity theorem (`intendedDomain_sim_fas_nonvacuous`) on a
   concrete multi-layer, multi-atom, multi-block SIM-FAS system.

## Main declarations

* `Papers.«arxiv-2605.22053».hasDerivAt_prod_div`: logarithmic product-rule derivative
  $\frac{\mathrm{d}}{\mathrm{d}x}\prod_b J_b(x) =
  \bigl(\prod_b J_b(x)\bigr)\sum_b \frac{J_b'(x)}{J_b(x)}$.
* `Papers.«arxiv-2605.22053».outageDerivSigma`,
  `Papers.«arxiv-2605.22053».hasDerivAt_outageProbability_sigmaTildeSq`: closed-form derivative
  $\frac{\partial P_{\mathrm{out}}}{\partial \tilde{\sigma}^2}$ (Equations (22) and (31)).
* `Papers.«arxiv-2605.22053».outageDerivDelta`,
  `Papers.«arxiv-2605.22053».hasDerivAt_outageProbability_absDelta`,
  `Papers.«arxiv-2605.22053».outageProbability_absDelta_plus_sign_counterexample`: closed-form
  derivative $\frac{\partial P_{\mathrm{out}}}{\partial |\delta|}$ (Equation (32)) and direct
  integral-level counterexample refuting the printed plus sign in Equation (32).
* `Papers.«arxiv-2605.22053».differentiableAt_outageProbability`: joint differentiability of
  $(\tilde{\sigma}^2, |\delta|) \mapsto P_{\mathrm{out}}$.
* `Papers.«arxiv-2605.22053».outagePhaseGradVec`,
  `Papers.«arxiv-2605.22053».hasDerivAt_outageProbability_simPhase`: Proposition 1 closed-form SIM
  phase gradient (`\label{prop1}`, Eq. (18), `\label{eq:dPout_dtheta}`).
* `Papers.«arxiv-2605.22053».simPhaseGradientStep`,
  `Papers.«arxiv-2605.22053».simPhaseGradientIter`: multi-layer projected gradient iteration of
  Algorithm 1 (`\label{Algoa1}`).
* `Papers.«arxiv-2605.22053».intendedDomain_sim_fas_nonvacuous`: concrete multi-layer, multi-atom,
  multi-block SIM–FAS non-vacuity verification.

## Source correspondence

* `FAS_SIM_SPL.tex` (`arXiv:2605.22053v1`), Section IV and
  Appendix A:
  - Proposition 1 (`\label{prop1}`, Eq. (18), `\label{eq:dPout_dtheta}`, lines 364–379) and
    Algorithm 1 (`\label{Algoa1}`, lines 344–360).
  - Appendix A (`\label{Prop1proof}`, Eq. (22) `\label{eq:dPout_dsigma}`, Eq. (31), Eq. (32)
    `\label{eq:A_dPout_ddelta}`, lines 472–614).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_22053

open Complex Matrix MeasureTheory Real Set
open scoped ComplexConjugate Matrix BigOperators Topology

/-! ### 1. Closed-form outage gradient, Algorithm 1, and intended-domain non-vacuity -/

section Proposition1AndNonVacuity

variable {B L M : ℕ}

private theorem hasDerivAt_finset_prod_div {ι : Type*} (s : Finset ι)
    {J : ι → ℝ → ℝ} {J' : ι → ℝ} {x : ℝ}
    (hJ : ∀ b ∈ s, HasDerivAt (J b) (J' b) x) (hne : ∀ b ∈ s, J b x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ ∏ b ∈ s, J b y)
      ((∏ b ∈ s, J b x) * ∑ b ∈ s, J' b / J b x) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [hasDerivAt_const]
  | @insert a s ha ih =>
      have hfun : (fun y : ℝ ↦ ∏ b ∈ insert a s, J b y) =
          fun y : ℝ ↦ J a y * ∏ b ∈ s, J b y :=
        funext fun y ↦ Finset.prod_insert ha
      rw [hfun, Finset.prod_insert ha, Finset.sum_insert ha]
      have h1 := hJ a (Finset.mem_insert_self a s)
      have h2 := ih (fun b hb ↦ hJ b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hne b (Finset.mem_insert_of_mem hb))
      have ha_ne : J a x ≠ 0 := hne a (Finset.mem_insert_self a s)
      refine (h1.mul h2).congr_deriv ?_
      field_simp [ha_ne]

/-- Logarithmic product-rule differentiation identity: for any finite family of differentiable
functions $J_b : \mathbb{R} \to \mathbb{R}$ with $J_b(x) \ne 0$, the product
$P(y) = \prod_b J_b(y)$ has derivative $P(x) \sum_b \frac{J_b'(x)}{J_b(x)}$ at $x$. -/
theorem hasDerivAt_prod_div {ι : Type*} [Fintype ι] {J : ι → ℝ → ℝ} {J' : ι → ℝ} {x : ℝ}
    (hJ : ∀ b, HasDerivAt (J b) (J' b) x) (hne : ∀ b, J b x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ ∏ b : ι, J b y)
      ((∏ b : ι, J b x) * ∑ b : ι, J' b / J b x) x :=
  hasDerivAt_finset_prod_div Finset.univ (fun b _ ↦ hJ b) (fun b _ ↦ hne b)

/-- Closed-form partial derivative $\frac{\partial P_{\mathrm{out}}}{\partial \tilde{\sigma}^2}$
of the overall BDMA outage probability with respect to $\tilde{\sigma}^2$ (Appendix A, Equations
(22) and (31), `\label{eq:dPout_dsigma}`). -/
def outageDerivSigma (LBlock : Fin B → ℕ) (σTildeSq absDelta γth : ℝ) (μ : Fin B → ℝ) : ℝ :=
  outageProbability LBlock σTildeSq absDelta γth μ *
    ∑ b : Fin B,
      blockOutageDerivSigma (LBlock b) σTildeSq (μ b) absDelta γth /
        blockOutageIntegral (LBlock b) σTildeSq (μ b) absDelta γth

/-- Unfolds `outageDerivSigma` to $P_{\mathrm{out}} \sum_{b=1}^{B} \frac{1}{J_b}\frac{\partial J_b}
{\partial \tilde{\sigma}^2}$. -/
theorem outageDerivSigma_def (LBlock : Fin B → ℕ) (σTildeSq absDelta γth : ℝ) (μ : Fin B → ℝ) :
    outageDerivSigma LBlock σTildeSq absDelta γth μ =
      outageProbability LBlock σTildeSq absDelta γth μ *
        ∑ b : Fin B,
          blockOutageDerivSigma (LBlock b) σTildeSq (μ b) absDelta γth /
            blockOutageIntegral (LBlock b) σTildeSq (μ b) absDelta γth := by rfl

/-- Closed-form partial derivative of the overall BDMA outage probability
$P_{\mathrm{out}} = \prod_{b=1}^{B} J_b$ with respect to $\tilde{\sigma}^2$ (Appendix A, Equations
(22) and (31), `\label{eq:dPout_dsigma}`):
$$\frac{\partial P_{\mathrm{out}}}{\partial \tilde{\sigma}^2} =
P_{\mathrm{out}} \sum_{b=1}^{B} \frac{1}{J_b}\,\frac{\partial J_b}{\partial \tilde{\sigma}^2}.$$ -/
theorem hasDerivAt_outageProbability_sigmaTildeSq (LBlock : Fin B → ℕ)
    {σTildeSq absDelta γth : ℝ} {μ : Fin B → ℝ}
    (hσ : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (hγ : 0 < γth)
    (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    HasDerivAt (fun s : ℝ ↦ outageProbability LBlock s absDelta γth μ)
      (outageDerivSigma LBlock σTildeSq absDelta γth μ) σTildeSq := by
  have hfun :
      (fun s : ℝ ↦ outageProbability LBlock s absDelta γth μ) =
        fun s : ℝ ↦ ∏ b : Fin B, blockOutageIntegral (LBlock b) s (μ b) absDelta γth :=
    funext fun s ↦ outageProbability_def LBlock s absDelta γth μ
  rw [hfun, outageDerivSigma_def, outageProbability_def]
  exact hasDerivAt_prod_div
    (fun b ↦ hasDerivAt_blockOutageIntegral_sigmaTildeSq (LBlock b) hσ (hμ₀ b) (hμ b) hγ)
    (fun b ↦ blockOutageIntegral_ne_zero (LBlock b) hσ (hμ₀ b) (hμ b) hδ hγ)

/-- Closed-form partial derivative $\frac{\partial P_{\mathrm{out}}}{\partial |\delta|}$ of the
overall BDMA outage probability with respect to $|\delta|$ (Appendix A, Equation (32),
`\label{eq:A_dPout_ddelta}`). -/
def outageDerivDelta (LBlock : Fin B → ℕ) (σTildeSq absDelta γth : ℝ) (μ : Fin B → ℝ) : ℝ :=
  outageProbability LBlock σTildeSq absDelta γth μ *
    ∑ b : Fin B,
      blockOutageDerivDelta (LBlock b) σTildeSq (μ b) absDelta γth /
        blockOutageIntegral (LBlock b) σTildeSq (μ b) absDelta γth

/-- Unfolds `outageDerivDelta` to $P_{\mathrm{out}} \sum_{b=1}^{B} \frac{1}{J_b}\frac{\partial J_b}
{\partial |\delta|}$. -/
theorem outageDerivDelta_def (LBlock : Fin B → ℕ) (σTildeSq absDelta γth : ℝ) (μ : Fin B → ℝ) :
    outageDerivDelta LBlock σTildeSq absDelta γth μ =
      outageProbability LBlock σTildeSq absDelta γth μ *
        ∑ b : Fin B,
          blockOutageDerivDelta (LBlock b) σTildeSq (μ b) absDelta γth /
            blockOutageIntegral (LBlock b) σTildeSq (μ b) absDelta γth := by rfl

/-- Closed-form partial derivative of the overall BDMA outage probability
$P_{\mathrm{out}} = \prod_{b=1}^{B} J_b$ with respect to $|\delta|$ (Appendix A, Equation (32),
`\label{eq:A_dPout_ddelta}`):
$$\frac{\partial P_{\mathrm{out}}}{\partial |\delta|} =
P_{\mathrm{out}} \sum_{b=1}^{B} \frac{1}{J_b}\int_0^\infty f_b(r_b; \tilde{\sigma}^2, |\delta|)
\left[-\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2} +
\frac{2 r_b}{\tilde{\sigma}^2\mu_b^2}\,\frac{I_1(u)}{I_0(u)}\right]
\bigl[1 - Q_1(a, b)\bigr]^{L_b}\,\mathrm{d}r_b.$$ -/
theorem hasDerivAt_outageProbability_absDelta (LBlock : Fin B → ℕ)
    {σTildeSq absDelta γth : ℝ} {μ : Fin B → ℝ}
    (hσ : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (hγ : 0 < γth)
    (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    HasDerivAt (fun d : ℝ ↦ outageProbability LBlock σTildeSq d γth μ)
      (outageDerivDelta LBlock σTildeSq absDelta γth μ) absDelta := by
  have hfun :
      (fun d : ℝ ↦ outageProbability LBlock σTildeSq d γth μ) =
        fun d : ℝ ↦ ∏ b : Fin B, blockOutageIntegral (LBlock b) σTildeSq (μ b) d γth :=
    funext fun d ↦ outageProbability_def LBlock σTildeSq d γth μ
  rw [hfun, outageDerivDelta_def, outageProbability_def]
  exact hasDerivAt_prod_div
    (fun b ↦ hasDerivAt_blockOutageIntegral_absDelta (LBlock b) hσ (hμ₀ b) (hμ b) hγ)
    (fun b ↦ blockOutageIntegral_ne_zero (LBlock b) hσ (hμ₀ b) (hμ b) hδ hγ)

/-- Direct integral-level counterexample refuting Equation (32) (`\label{eq:A_dPout_ddelta}`,
line 591) as printed with $+\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2}$ instead of
$-\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2}$: on the physical two-block domain ($B = 2, L_b = 2,
\tilde{\sigma}^2 = 1, \mu_b = 1/2, |\delta| = 1, \gamma_{\mathrm{th}} = 1$), the printed integral
formula strictly exceeds the true derivative $\frac{\partial P_{\mathrm{out}}}{\partial |\delta|}$
by $P_{\mathrm{out}} \sum_{b=1}^{2} \frac{4|\delta|}{\tilde{\sigma}^2\mu_b^2} > 0$. -/
theorem outageProbability_absDelta_plus_sign_counterexample :
    let LBlock : Fin 2 → ℕ := fun _ ↦ 2
    let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let σTildeSq : ℝ := 1
    let absDelta : ℝ := 1
    let γth : ℝ := 1
    let printedDeriv : ℝ :=
      outageProbability LBlock σTildeSq absDelta γth μ *
        ∑ b : Fin 2,
          (∫ rb in Ioi (0 : ℝ),
            let u := 2 * rb * absDelta / (σTildeSq * (μ b) ^ 2)
            let a := marcumScale σTildeSq (μ b) * rb
            let b₀ := Real.sqrt (2 * γth / (σTildeSq * (1 - (μ b) ^ 2)))
            blockCommonEnvelopePDF σTildeSq (μ b) absDelta rb *
              (2 * absDelta / (σTildeSq * (μ b) ^ 2) +
                2 * rb / (σTildeSq * (μ b) ^ 2) * (Real.besselI 1 u / Real.besselI 0 u)) *
              (1 - ProbabilityTheory.marcumQ1 a b₀) ^ (LBlock b)) /
            blockOutageIntegral (LBlock b) σTildeSq (μ b) absDelta γth
    ¬ HasDerivAt (fun d : ℝ ↦ outageProbability LBlock σTildeSq d γth μ) printedDeriv absDelta := by
  intro LBlock μ σTildeSq absDelta γth printedDeriv hplus
  have hσ : 0 < σTildeSq := zero_lt_one
  have hδ : 0 ≤ absDelta := zero_le_one
  have hγ : 0 < γth := zero_lt_one
  have hμ₀ : ∀ b : Fin 2, μ b ≠ 0 := fun _ ↦ by norm_num [μ]
  have hμ : ∀ b : Fin 2, |μ b| < 1 := fun _ ↦ by norm_num [μ]
  have htrue := hasDerivAt_outageProbability_absDelta LBlock hσ hδ hγ hμ₀ hμ
  have heq := htrue.unique hplus
  have hblock : ∀ b : Fin 2,
      (∫ rb in Ioi (0 : ℝ),
        let u := 2 * rb * absDelta / (σTildeSq * (μ b) ^ 2)
        let a := marcumScale σTildeSq (μ b) * rb
        let b₀ := Real.sqrt (2 * γth / (σTildeSq * (1 - (μ b) ^ 2)))
        blockCommonEnvelopePDF σTildeSq (μ b) absDelta rb *
          (2 * absDelta / (σTildeSq * (μ b) ^ 2) +
            2 * rb / (σTildeSq * (μ b) ^ 2) * (Real.besselI 1 u / Real.besselI 0 u)) *
          (1 - ProbabilityTheory.marcumQ1 a b₀) ^ (LBlock b)) =
        blockOutageDerivDelta (LBlock b) σTildeSq (μ b) absDelta γth +
          (4 * absDelta / (σTildeSq * (μ b) ^ 2)) *
            blockOutageIntegral (LBlock b) σTildeSq (μ b) absDelta γth := by
    intro b
    have h1 := integrableOn_blockOutageIntegrandDerivDelta (LBlock b) hσ (hμ₀ b) (hμ b) hγ
      (absDelta := absDelta)
    have h2 := (integrableOn_blockOutageIntegrand (LBlock b) hσ (hμ₀ b) (hμ b) hδ
      (γth := γth)).const_mul (4 * absDelta / (σTildeSq * (μ b) ^ 2))
    rw [blockOutageDerivDelta_def, blockOutageIntegral_def, ← integral_const_mul,
      ← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun rb _ ↦ ?_
    rw [blockOutageIntegrandDerivDelta_def]
    dsimp only
    ring
  have hprinted_eq : printedDeriv =
      outageDerivDelta LBlock σTildeSq absDelta γth μ +
        outageProbability LBlock σTildeSq absDelta γth μ *
          ∑ b : Fin 2, 4 * absDelta / (σTildeSq * (μ b) ^ 2) := by
    dsimp only [printedDeriv]
    rw [outageDerivDelta_def, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hblock b, add_div,
      mul_div_cancel_right₀ _ (blockOutageIntegral_ne_zero (LBlock b) hσ (hμ₀ b) (hμ b) hδ hγ)]
  have hP_pos : 0 < outageProbability LBlock σTildeSq absDelta γth μ :=
    outageProbability_pos LBlock hσ hδ hγ hμ₀ hμ
  have hsum_pos : (0 : ℝ) < ∑ b : Fin 2, 4 * absDelta / (σTildeSq * (μ b) ^ 2) := by
    rw [Fin.sum_univ_two]
    norm_num [σTildeSq, absDelta, μ]
  rw [hprinted_eq] at heq
  nlinarith

private theorem differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    {J : ι → ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ}
    (hJ : ∀ b ∈ s, DifferentiableAt ℝ (J b) p₀) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ∏ b ∈ s, J b p) p₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have hfun : (fun p : ℝ × ℝ ↦ ∏ b ∈ insert a s, J b p) =
          fun p : ℝ × ℝ ↦ J a p * ∏ b ∈ s, J b p :=
        funext fun p ↦ Finset.prod_insert ha
      rw [hfun]
      exact (hJ a (Finset.mem_insert_self a s)).mul
        (ih fun b hb ↦ hJ b (Finset.mem_insert_of_mem hb))

/-- The overall BDMA outage probability $(\tilde{\sigma}^2, |\delta|) \mapsto P_{\mathrm{out}}$ is
jointly differentiable at every point with $\tilde{\sigma}^2 > 0$, $\gamma_{\mathrm{th}} > 0$, and
$0 < |\mu_b| < 1$. -/
theorem differentiableAt_outageProbability (LBlock : Fin B → ℕ)
    {σTildeSq : ℝ} (hσ : 0 < σTildeSq) (absDelta : ℝ) {γth : ℝ} (hγ : 0 < γth)
    {μ : Fin B → ℝ} (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ outageProbability LBlock p.1 p.2 γth μ)
      (σTildeSq, absDelta) := by
  have hfun : (fun p : ℝ × ℝ ↦ outageProbability LBlock p.1 p.2 γth μ) =
      fun p : ℝ × ℝ ↦ ∏ b : Fin B, blockOutageIntegral (LBlock b) p.1 (μ b) p.2 γth :=
    funext fun p ↦ outageProbability_def LBlock p.1 p.2 γth μ
  rw [hfun]
  exact differentiableAt_finset_prod Finset.univ fun b _ ↦
    (hasFDerivAt_blockOutageIntegral (LBlock b) hσ (hμ₀ b) (hμ b) hγ).differentiableAt

/-- Closed-form analytical gradient vector $\nabla_{\boldsymbol{\theta}_\ell} P_{\mathrm{out}}
\in \mathbb{R}^M$ of the outage probability with respect to the phase-shift vector
$\boldsymbol{\theta}_\ell$ of layer $\ell$ (Proposition 1, `\label{prop1}`,
`\label{eq:dPout_dtheta}`):
$$\bigl(\nabla_{\boldsymbol{\theta}_\ell} P_{\mathrm{out}}\bigr)_m =
-\frac{2\alpha}{K + 1}\left(\frac{\partial P_{\mathrm{out}}}{\partial \tilde{\sigma}^2}\right)
\mathrm{Im}\!\left\{\mathrm{e}^{\mathrm{i}\theta_{\ell,m}} (\mathbf{g}_\ell)_m\right\}
- \sqrt{\frac{\alpha K}{K + 1}}\left(\frac{\partial P_{\mathrm{out}}}{\partial |\delta|}\right)
\mathrm{Im}\!\left\{\mathrm{e}^{\mathrm{i}\theta_{\ell,m}}
(\tilde{\mathbf{g}}_\ell^{(\delta)})_m\right\},$$
where $\frac{\partial P_{\mathrm{out}}}{\partial \tilde{\sigma}^2}$ and
$\frac{\partial P_{\mathrm{out}}}{\partial |\delta|}$ are given explicitly by the closed-form
Appendix A integrals `outageDerivSigma` and `outageDerivDelta`. -/
def outagePhaseGradVec (LBlock : Fin B → ℕ) (α K γth : ℝ) (μ : Fin B → ℝ)
    (θ : Fin (L + 1) → Fin M → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (w₁ hBar : Fin M → ℂ) (ℓ : Fin (L + 1)) : Fin M → ℝ :=
  let gSIM := simPrecodingVec L θ W w₁
  let σ₀ := effectiveVariance α K gSIM
  let δ₀ := ‖losComponent α K hBar gSIM‖
  let dP_dσ := outageDerivSigma LBlock σ₀ δ₀ γth μ
  let dP_dδ := outageDerivDelta LBlock σ₀ δ₀ γth μ
  fun m ↦
    -(2 * α / (K + 1)) * dP_dσ * (metaAtomPhase (θ ℓ m) * simVarianceGradVec θ W w₁ ℓ m).im -
      Real.sqrt (α * K / (K + 1)) * dP_dδ *
        (metaAtomPhase (θ ℓ m) * simNormalizedLosGradVec α K θ W w₁ hBar ℓ m).im

/-- Unfolds `outagePhaseGradVec` to its closed-form two-term analytical gradient expression in
terms of `outageDerivSigma` and `outageDerivDelta`. -/
theorem outagePhaseGradVec_def (LBlock : Fin B → ℕ) (α K γth : ℝ) (μ : Fin B → ℝ)
    (θ : Fin (L + 1) → Fin M → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (w₁ hBar : Fin M → ℂ) (ℓ : Fin (L + 1)) :
    outagePhaseGradVec LBlock α K γth μ θ W w₁ hBar ℓ =
      let gSIM := simPrecodingVec L θ W w₁
      let σ₀ := effectiveVariance α K gSIM
      let δ₀ := ‖losComponent α K hBar gSIM‖
      let dP_dσ := outageDerivSigma LBlock σ₀ δ₀ γth μ
      let dP_dδ := outageDerivDelta LBlock σ₀ δ₀ γth μ
      fun m ↦
        -(2 * α / (K + 1)) * dP_dσ *
            (metaAtomPhase (θ ℓ m) * simVarianceGradVec θ W w₁ ℓ m).im -
          Real.sqrt (α * K / (K + 1)) * dP_dδ *
            (metaAtomPhase (θ ℓ m) * simNormalizedLosGradVec α K θ W w₁ hBar ℓ m).im := by rfl

/-- **Proposition 1** (`\label{prop1}`, `\label{eq:dPout_dtheta}`): closed-form partial derivative
of the BDMA outage probability $P_{\mathrm{out}}$ with respect to the SIM meta-atom phase shift
$\theta_{\ell,m}$ on the physical domain $\alpha > 0$, $K \ge 0$, $\gamma_{\mathrm{th}} > 0$,
$0 < |\mu_b| < 1$, and $\delta \ne 0$:
$$\frac{\partial P_{\mathrm{out}}}{\partial \theta_{\ell,m}} =
\bigl(\nabla_{\boldsymbol{\theta}_\ell} P_{\mathrm{out}}\bigr)_m.$$ -/
theorem hasDerivAt_outageProbability_simPhase (LBlock : Fin B → ℕ) {α K γth : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hγ : 0 < γth) {μ : Fin B → ℝ}
    (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1)
    (θ : Fin (L + 1) → Fin M → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (w₁ hBar : Fin M → ℂ) (ℓ : Fin (L + 1)) (m : Fin M)
    (hδ : losComponent α K hBar (simPrecodingVec L θ W w₁) ≠ 0) :
    HasDerivAt
      (fun ϑ : ℝ ↦
        let g := simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁
        outageProbability LBlock (effectiveVariance α K g) ‖losComponent α K hBar g‖ γth μ)
      (outagePhaseGradVec LBlock α K γth μ θ W w₁ hBar ℓ m)
      (θ ℓ m) := by
  let gSIM := simPrecodingVec L θ W w₁
  have hg_ne : gSIM ≠ 0 := by
    intro hg0
    apply hδ
    dsimp only [gSIM] at hg0
    rw [losComponent_def, hg0, dotProduct_zero, mul_zero]
  have hσ₀ : 0 < effectiveVariance α K gSIM :=
    effectiveVariance_pos hα hK hg_ne
  have hδ₀ : 0 ≤ ‖losComponent α K hBar gSIM‖ := norm_nonneg _
  have hP_diff : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ outageProbability LBlock p.1 p.2 γth μ)
      (effectiveVariance α K (simPrecodingVec L (updateLayerPhase θ ℓ m (θ ℓ m)) W w₁),
        ‖losComponent α K hBar (simPrecodingVec L (updateLayerPhase θ ℓ m (θ ℓ m)) W w₁)‖) := by
    simpa only [updateLayerPhase_self] using
      differentiableAt_outageProbability LBlock hσ₀ ‖losComponent α K hBar gSIM‖ hγ hμ₀ hμ
  have hchain := hasDerivAt_bivariate_chainRule hP_diff
    (hasDerivAt_effectiveVariance_phase α K θ W w₁ ℓ m)
    (hasDerivAt_norm_losComponent_phase α K θ W w₁ hBar ℓ m hδ)
  simp only [updateLayerPhase_self] at hchain
  rw [(hasDerivAt_outageProbability_sigmaTildeSq LBlock hσ₀ hδ₀ hγ hμ₀ hμ).deriv,
    (hasDerivAt_outageProbability_absDelta LBlock hσ₀ hδ₀ hγ hμ₀ hμ).deriv] at hchain
  refine hchain.congr_deriv ?_
  rw [outagePhaseGradVec_def]
  dsimp only [gSIM]
  ring

/-- Multi-layer SIM phase-shift update step of Algorithm 1 (`\label{Algoa1}`):
$$\theta_{\ell,m}^{i+1} = P_{\Theta_\ell}\!\left(\theta_{\ell,m}^i +
\bar{\mu}_i\,\nabla_{\theta_{\ell,m}} P_{\mathrm{out}}(\boldsymbol{\theta}^i)\right).$$ -/
def simPhaseGradientStep (LBlock : Fin B → ℕ) (α K γth μBar : ℝ) (μ : Fin B → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (θ : Fin (L + 1) → Fin M → ℝ) : Fin (L + 1) → Fin M → ℝ :=
  fun ℓ ↦ projectedGradientStep μBar (θ ℓ) (outagePhaseGradVec LBlock α K γth μ θ W w₁ hBar ℓ)

/-- Unfolds `simPhaseGradientStep` to layerwise `projectedGradientStep` along
`outagePhaseGradVec`. -/
theorem simPhaseGradientStep_def (LBlock : Fin B → ℕ) (α K γth μBar : ℝ) (μ : Fin B → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (θ : Fin (L + 1) → Fin M → ℝ) (ℓ : Fin (L + 1)) :
    simPhaseGradientStep LBlock α K γth μBar μ W w₁ hBar θ ℓ =
      projectedGradientStep μBar (θ ℓ) (outagePhaseGradVec LBlock α K γth μ θ W w₁ hBar ℓ) := by
  rfl

/-- Every layer of the Algorithm 1 multi-layer update `simPhaseGradientStep` lies in the feasible
phase hypercube $[0, 2\pi)^M$. -/
theorem simPhaseGradientStep_mem_phaseAngleSet (LBlock : Fin B → ℕ) (α K γth μBar : ℝ)
    (μ : Fin B → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (θ : Fin (L + 1) → Fin M → ℝ) (ℓ : Fin (L + 1)) :
    simPhaseGradientStep LBlock α K γth μBar μ W w₁ hBar θ ℓ ∈ phaseAngleSet M :=
  projectedGradientStep_mem_phaseAngleSet _ _ _

/-- Every layer of the Algorithm 1 multi-layer update `simPhaseGradientStep` maps to the
unit-modulus manifold $\Theta_\ell$. -/
theorem metaAtomPhase_simPhaseGradientStep_mem_unitModulusSet (LBlock : Fin B → ℕ)
    (α K γth μBar : ℝ) (μ : Fin B → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (w₁ hBar : Fin M → ℂ) (θ : Fin (L + 1) → Fin M → ℝ) (ℓ : Fin (L + 1)) :
    (fun m ↦ metaAtomPhase (simPhaseGradientStep LBlock α K γth μBar μ W w₁ hBar θ ℓ m)) ∈
      unitModulusSet M :=
  metaAtomPhase_projectedGradientStep_mem_unitModulusSet _ _ _

/-- Iterative multi-layer projected gradient trajectory $\boldsymbol{\theta}^{(i)}$ generated by
Algorithm 1 (`\label{Algoa1}`) from an initial phase configuration $\boldsymbol{\theta}^{(0)}$ and
step-size schedule $\bar{\mu} : \mathbb{N} \to \mathbb{R}$. -/
def simPhaseGradientIter (LBlock : Fin B → ℕ) (α K γth : ℝ) (μ : Fin B → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (μBar : ℕ → ℝ) (θ₀ : Fin (L + 1) → Fin M → ℝ) : ℕ → Fin (L + 1) → Fin M → ℝ
  | 0 => θ₀
  | i + 1 =>
      simPhaseGradientStep LBlock α K γth (μBar i) μ W w₁ hBar
        (simPhaseGradientIter LBlock α K γth μ W w₁ hBar μBar θ₀ i)

@[simp, grind =]
theorem simPhaseGradientIter_zero (LBlock : Fin B → ℕ) (α K γth : ℝ) (μ : Fin B → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (μBar : ℕ → ℝ) (θ₀ : Fin (L + 1) → Fin M → ℝ) :
    simPhaseGradientIter LBlock α K γth μ W w₁ hBar μBar θ₀ 0 = θ₀ := by rfl

@[simp, grind =]
theorem simPhaseGradientIter_succ (LBlock : Fin B → ℕ) (α K γth : ℝ) (μ : Fin B → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (μBar : ℕ → ℝ) (θ₀ : Fin (L + 1) → Fin M → ℝ) (i : ℕ) :
    simPhaseGradientIter LBlock α K γth μ W w₁ hBar μBar θ₀ (i + 1) =
      simPhaseGradientStep LBlock α K γth (μBar i) μ W w₁ hBar
        (simPhaseGradientIter LBlock α K γth μ W w₁ hBar μBar θ₀ i) := by rfl

/-- If the initial phase configuration $\boldsymbol{\theta}^{(0)}$ is feasible in $[0, 2\pi)^M$,
every Algorithm 1 iterate $\boldsymbol{\theta}^{(i)}$ remains in $[0, 2\pi)^M$ across all layers
$\ell$ and iterations $i \in \mathbb{N}$. -/
theorem simPhaseGradientIter_mem_phaseAngleSet (LBlock : Fin B → ℕ) (α K γth : ℝ)
    (μ : Fin B → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (μBar : ℕ → ℝ) {θ₀ : Fin (L + 1) → Fin M → ℝ} (hθ₀ : ∀ ℓ, θ₀ ℓ ∈ phaseAngleSet M)
    (i : ℕ) (ℓ : Fin (L + 1)) :
    simPhaseGradientIter LBlock α K γth μ W w₁ hBar μBar θ₀ i ℓ ∈ phaseAngleSet M := by
  cases i with
  | zero => exact hθ₀ ℓ
  | succ i => exact simPhaseGradientStep_mem_phaseAngleSet LBlock α K γth (μBar i) μ W w₁ hBar _ ℓ

/-- Every Algorithm 1 iterate $\boldsymbol{\theta}^{(i)}$ induces unit-modulus complex phase-shift
vectors on $\Theta_\ell$ across all layers $\ell$ and iterations $i \in \mathbb{N}$. -/
theorem metaAtomPhase_simPhaseGradientIter_mem_unitModulusSet (LBlock : Fin B → ℕ) (α K γth : ℝ)
    (μ : Fin B → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (μBar : ℕ → ℝ) (θ₀ : Fin (L + 1) → Fin M → ℝ) (i : ℕ) (ℓ : Fin (L + 1)) :
    (fun m ↦
      metaAtomPhase (simPhaseGradientIter LBlock α K γth μ W w₁ hBar μBar θ₀ i ℓ m)) ∈
      unitModulusSet M :=
  metaAtomPhase_mem_unitModulusSet _

/-- Concrete intended-domain non-vacuity verification: instantiates a two-layer, two-atom
($L = 1, M = 2$), two-block ($B = 2, L_b = 2$) SIM–FAS system with positive path loss
$\alpha = 1 > 0$, Rician factor $K = 2 > 0$, transmit power $P = 1 > 0$, noise power
$\sigma^2 = 1 > 0$, target rate $R = 1 > 0$ (yielding $\gamma_{\mathrm{th}} = 1 > 0$),
intra-block correlation $\mu_b = 1/2 \in (0, 1)$, positive effective variance
$\tilde{\sigma}^2 = 2/3 > 0$, and nonzero LoS projection $\delta \ne 0$, verifying that all
feasible-set, positive-semidefiniteness, exact measure-theoretic rate-outage probability, strict
outage positivity, Algorithm 1 feasibility, and Proposition 1 closed-form phase-gradient
conclusions hold simultaneously. -/
theorem intendedDomain_sim_fas_nonvacuous :
    ∃ (α K P σSq R γth : ℝ) (LBlock : Fin 2 → ℕ) (μ : Fin 2 → ℝ)
      (θ : Fin 2 → Fin 2 → ℝ) (W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (w₁ hBar : Fin 2 → ℂ),
      0 < α ∧ 0 < K ∧ 0 < P ∧ 0 < σSq ∧ 0 < R ∧ γth = snrThreshold R σSq P ∧ 0 < γth ∧
      (∀ b, 0 < LBlock b) ∧
      (∀ b, 0 < μ b ∧ μ b < 1) ∧
      (bdmaCorrelationMatrix LBlock μ).PosSemidef ∧
      (∀ ℓ, θ ℓ ∈ phaseAngleSet 2) ∧
      0 < effectiveVariance α K (simPrecodingVec 1 θ W w₁) ∧
      losComponent α K hBar (simPrecodingVec 1 θ W w₁) ≠ 0 ∧
      (∃ _ : Nonempty (Σ b : Fin 2, Fin (LBlock b)),
        (bdmaChannelMeasure 2 LBlock α K).real
          {ω | Real.logb 2 (1 + postSelectionSNR P σSq
              (bdmaPortGainVec α K μ hBar (simPrecodingVec 1 θ W w₁) ω)) < R} =
          outageProbability LBlock (effectiveVariance α K (simPrecodingVec 1 θ W w₁))
            ‖losComponent α K hBar (simPrecodingVec 1 θ W w₁)‖ γth μ) ∧
      0 < outageProbability LBlock (effectiveVariance α K (simPrecodingVec 1 θ W w₁))
        ‖losComponent α K hBar (simPrecodingVec 1 θ W w₁)‖ γth μ ∧
      (∀ ℓ, simPhaseGradientStep LBlock α K γth 1 μ W w₁ hBar θ ℓ ∈ phaseAngleSet 2) ∧
      (∀ (ℓ m : Fin 2),
        HasDerivAt
          (fun ϑ : ℝ ↦ effectiveVariance α K (simPrecodingVec 1 (updateLayerPhase θ ℓ m ϑ) W w₁))
          (-(2 * α / (K + 1)) * (metaAtomPhase (θ ℓ m) * simVarianceGradVec θ W w₁ ℓ m).im)
          (θ ℓ m) ∧
        HasDerivAt
          (fun ϑ : ℝ ↦
            ‖losComponent α K hBar (simPrecodingVec 1 (updateLayerPhase θ ℓ m ϑ) W w₁)‖)
          (-Real.sqrt (α * K / (K + 1)) *
            (metaAtomPhase (θ ℓ m) * simNormalizedLosGradVec α K θ W w₁ hBar ℓ m).im)
          (θ ℓ m) ∧
        HasDerivAt
          (fun ϑ : ℝ ↦
            let g := simPrecodingVec 1 (updateLayerPhase θ ℓ m ϑ) W w₁
            outageProbability LBlock (effectiveVariance α K g) ‖losComponent α K hBar g‖ γth μ)
          (outagePhaseGradVec LBlock α K γth μ θ W w₁ hBar ℓ m)
          (θ ℓ m)) := by
  let α : ℝ := 1
  let K : ℝ := 2
  let P : ℝ := 1
  let σSq : ℝ := 1
  let R : ℝ := 1
  let γth : ℝ := 1
  let LBlock : Fin 2 → ℕ := fun _ ↦ 2
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let w₁ : Fin 2 → ℂ := fun _ ↦ 1
  let hBar : Fin 2 → ℂ := fun _ ↦ 1
  have hα : 0 < α := by norm_num [α]
  have hK : 0 < K := by norm_num [K]
  have hP : 0 < P := by norm_num [P]
  have hσSq : 0 < σSq := by norm_num [σSq]
  have hR : 0 < R := by norm_num [R]
  have hγ_eq : γth = snrThreshold R σSq P := by
    rw [snrThreshold_def]
    norm_num [γth, R, σSq, P]
  have hγ : 0 < γth := by norm_num [γth]
  have hμ₀ : ∀ b, μ b ≠ 0 := fun _ ↦ by norm_num [μ]
  have hμ_lt : ∀ b, |μ b| < 1 := fun _ ↦ by norm_num [μ]
  have hg : simPrecodingVec 1 θ W w₁ = fun _ ↦ 1 := by
    ext i
    rw [simPrecodingVec_succ, simPrecodingVec_zero]
    have hdiag : simLayerDiag (fun _ : Fin 2 ↦ (0 : ℝ)) = 1 := by
      ext r c
      by_cases h : r = c
      · subst h
        simp [metaAtomPhase_def]
      · simp [simLayerDiag_def, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    change ((simLayerDiag (fun _ : Fin 2 ↦ (0 : ℝ)) * W (Fin.last 0)) *ᵥ
      (simLayerDiag (fun _ : Fin 2 ↦ (0 : ℝ)) *ᵥ w₁)) i = 1
    rw [hdiag]
    simp [W, w₁]
  have hg_ne : simPrecodingVec 1 θ W w₁ ≠ 0 := by
    intro h0
    have h1 := congrFun (hg.symm.trans h0) 0
    norm_num at h1
  have hσ_pos : 0 < effectiveVariance α K (simPrecodingVec 1 θ W w₁) := by
    rw [effectiveVariance_def, hg, Fin.sum_univ_two]
    norm_num [α, K]
  have hδ_ne : losComponent α K hBar (simPrecodingVec 1 θ W w₁) ≠ 0 := by
    rw [losComponent_def, hg]
    have hdot : hBar ⬝ᵥ (fun _ : Fin 2 ↦ (1 : ℂ)) = 2 := by
      simp [dotProduct, hBar]
    rw [hdot]
    have hsqrt : (Real.sqrt (α * K / (K + 1)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num [α, K])).ne'
    exact mul_ne_zero hsqrt two_ne_zero
  have hne_idx : Nonempty (Σ b : Fin 2, Fin (LBlock b)) := ⟨⟨0, 0⟩⟩
  have hmeas_outage :
      (bdmaChannelMeasure 2 LBlock α K).real
        {ω | Real.logb 2 (1 + postSelectionSNR P σSq
            (bdmaPortGainVec α K μ hBar (simPrecodingVec 1 θ W w₁) ω)) < R} =
        outageProbability LBlock (effectiveVariance α K (simPrecodingVec 1 θ W w₁))
          ‖losComponent α K hBar (simPrecodingVec 1 θ W w₁)‖ γth μ := by
    rw [hγ_eq]
    exact bdmaChannelMeasure_rateOutage_eq_outageProbability LBlock hα hK.le hP hσSq hR.le
      hμ₀ hμ_lt hBar hg_ne
  refine ⟨α, K, P, σSq, R, γth, LBlock, μ, θ, W, w₁, hBar,
    hα, hK, hP, hσSq, hR, hγ_eq, hγ,
    fun _ ↦ by norm_num [LBlock],
    fun _ ↦ by norm_num [μ],
    posSemidef_bdmaCorrelationMatrix LBlock fun _ ↦ by norm_num [μ],
    fun ℓ ↦ ?_, hσ_pos, hδ_ne,
    ⟨hne_idx, hmeas_outage⟩,
    outageProbability_pos LBlock hσ_pos (norm_nonneg _) hγ hμ₀ hμ_lt,
    fun ℓ ↦ simPhaseGradientStep_mem_phaseAngleSet LBlock α K γth 1 μ W w₁ hBar θ ℓ,
    fun ℓ m ↦
      ⟨hasDerivAt_effectiveVariance_phase α K θ W w₁ ℓ m,
        hasDerivAt_norm_losComponent_phase α K θ W w₁ hBar ℓ m hδ_ne,
        hasDerivAt_outageProbability_simPhase LBlock hα hK.le hγ hμ₀ hμ_lt θ W w₁ hBar ℓ m hδ_ne⟩⟩
  rw [mem_phaseAngleSet_iff]
  intro m
  exact ⟨le_rfl, by positivity⟩

end Proposition1AndNonVacuity

end Papers.arxiv_2605_22053
