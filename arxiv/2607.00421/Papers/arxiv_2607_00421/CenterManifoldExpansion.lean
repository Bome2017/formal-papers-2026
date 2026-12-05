module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00421.Model
public import Papers.arxiv_2607_00421.DynamicProgram
public import Papers.arxiv_2607_00421.AdaptiveSystem
public import Papers.arxiv_2607_00421.ThresholdStability
public import Papers.arxiv_2607_00421.BifurcationComparison

import Mathlib.Topology.Algebra.Order.Field

/-!
# Castillo–Chavez–Song Center-Manifold Normal-Form Expansion at $\mathcal{R}_0 = 1$

This module formalizes the transcritical threshold, null eigenvectors, and second-order
Castillo–Chavez–Song normal-form expansion in Subsection 5.4 (`\ref{subsec:ccs}`, Eq.
`\eqref{eq:ccs}`) of Fabio Sanchez, *"When Self-Protection Backfires: Adaptive Contact Behavior
Expands the Endemic Basin in an Addiction Model with Nonlinear Relapse"* (`arXiv:2607.00421v1`):

1. **Critical social-influence rate and CCS coefficients (`\eqref{eq:ccs}`)**:
   - `criticalBeta`: critical social-influence rate `\beta_c = (\mu + \gamma) / \kappa` at which
     `\mathcal{R}_0 = 1`.
   - `classicalCCS_a`, `adaptiveCCS_a`, and `adaptiveCCS_b`: the classical and adaptive
     Castillo–Chavez–Song normal-form coefficients
     `a_{\mathrm{CCS}} = a_{\mathrm{cl}} + (2 \mu^2 (\gamma + \mu) / \gamma^2) m_1` and
     `b_{\mathrm{CCS}} = \kappa \mu / \gamma > 0`.
2. **Null eigenvectors of the critical Jacobian**:
   - `ccsRightEigenvector`, `ccsLeftEigenvector`, `afeJacobianCLM_ccsRightEigenvector`, and
     `inner_ccsLeftEigenvector_afeJacobianCLM`.
3. **Second-order normal-form expansion**:
   - `ccs_secondOrder_taylor`: explicit second-order Taylor expansion of
     `inner ℝ ccsLeftEigenvector (adaptiveVectorField p' q (afeState + ε • ccsRightEigenvector p))`
     around `(afeState, \beta_c)` with explicit `O(\varepsilon^3 + |\beta^*| \varepsilon^2)`
     remainder bound.

## Main declarations

- `Papers.arxiv_2607_00421.criticalBeta`
- `Papers.arxiv_2607_00421.classicalCCS_a`, `Papers.arxiv_2607_00421.adaptiveCCS_a`,
  `Papers.arxiv_2607_00421.adaptiveCCS_b`
- `Papers.arxiv_2607_00421.ccsRightEigenvector`, `Papers.arxiv_2607_00421.ccsLeftEigenvector`
- `Papers.arxiv_2607_00421.afeJacobianCLM_ccsRightEigenvector`,
  `Papers.arxiv_2607_00421.inner_ccsLeftEigenvector_afeJacobianCLM`
- `Papers.arxiv_2607_00421.ccs_secondOrder_taylor`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Subsection `\label{subsec:ccs}`, Eq. `\label{eq:ccs}`: critical threshold, CCS coefficients,
    null eigenvectors, and second-order center-manifold expansion.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-! ### Parameter-sweep invariance helpers -/

/-- Addicted continuation value `V_k(a)` is independent of the recruitment rate `β`. -/
lemma addictedValue_beta_indep (p : EpidemiologicalParams) (β : ℝ)
    (q : BehavioralParams) (k : ℕ) :
    addictedValue { p with β := β } q k = addictedValue p q k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [addictedValue_succ, recoveryProb_def, ih]

/-- Value-difference bound `K_max(τ)` is independent of the recruitment rate `β`. -/
lemma valueDiffUpperBound_beta_indep (p : EpidemiologicalParams) (β : ℝ)
    (q : BehavioralParams) (k : ℕ) :
    valueDiffUpperBound { p with β := β } q k = valueDiffUpperBound p q k := by
  simp [valueDiffUpperBound_def, addictedValue_beta_indep]

/-- Slow-manifold reformed fraction `s̃*(a)` is independent of the recruitment rate `β`. -/
lemma reformedBranch_beta_indep (p : EpidemiologicalParams) (β a : ℝ) :
    reformedBranch { p with β := β } a = reformedBranch p a := rfl

/-- Slow-manifold susceptible fraction `s*(a)` is independent of the recruitment rate `β`. -/
lemma susceptibleBranch_beta_indep (p : EpidemiologicalParams) (β a : ℝ) :
    susceptibleBranch { p with β := β } a = susceptibleBranch p a := rfl

/-! ### Critical transcritical parameter and Castillo–Chavez–Song coefficients -/

/-- Critical social-influence transmission rate `β_c = (μ + γ) / κ` at which `R₀ = 1`. -/
def criticalBeta (p : EpidemiologicalParams) : ℝ :=
  (p.μ + p.γ) / p.κ

lemma criticalBeta_def (p : EpidemiologicalParams) :
    criticalBeta p = (p.μ + p.γ) / p.κ :=
  rfl

lemma criticalBeta_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    0 < criticalBeta p :=
  div_pos (add_pos hp.mu_pos hp.gamma_pos) hp.kappa_pos

theorem basicReprodNum_criticalBeta {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    basicReprodNum { p with β := criticalBeta p } = 1 := by
  rw [basicReprodNum_def, criticalBeta_def]
  have hκ : p.κ ≠ 0 := hp.kappa_pos.ne'
  have hmg : p.μ + p.γ ≠ 0 := (add_pos hp.mu_pos hp.gamma_pos).ne'
  field_simp [hκ, hmg]

/-- Classical Castillo–Chavez–Song transcritical bifurcation coefficient
`a_cl = (2 μ / γ²) (φ γ - (μ + γ) (ν γ + μ + γ))`. -/
def classicalCCS_a (p : EpidemiologicalParams) : ℝ :=
  2 * p.μ / p.γ ^ 2 * (p.φ * p.γ - (p.μ + p.γ) * (p.ν * p.γ + p.μ + p.γ))

lemma classicalCCS_a_def (p : EpidemiologicalParams) :
    classicalCCS_a p =
      2 * p.μ / p.γ ^ 2 * (p.φ * p.γ - (p.μ + p.γ) * (p.ν * p.γ + p.μ + p.γ)) :=
  rfl

/-- Adaptive Castillo–Chavez–Song transcritical bifurcation coefficient
`a_CCS = a_cl + (2 μ² (γ + μ) / γ²) m₁`. -/
def adaptiveCCS_a (p : EpidemiologicalParams) (m1 : ℝ) : ℝ :=
  classicalCCS_a p + 2 * p.μ ^ 2 * (p.γ + p.μ) / p.γ ^ 2 * m1

lemma adaptiveCCS_a_def (p : EpidemiologicalParams) (m1 : ℝ) :
    adaptiveCCS_a p m1 =
      classicalCCS_a p + 2 * p.μ ^ 2 * (p.γ + p.μ) / p.γ ^ 2 * m1 :=
  rfl

/-- Adaptive Castillo–Chavez–Song bifurcation parameter coefficient `b_CCS = κ μ / γ > 0`. -/
def adaptiveCCS_b (p : EpidemiologicalParams) : ℝ :=
  p.κ * p.μ / p.γ

lemma adaptiveCCS_b_def (p : EpidemiologicalParams) :
    adaptiveCCS_b p = p.κ * p.μ / p.γ :=
  rfl

theorem adaptiveCCS_b_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    0 < adaptiveCCS_b p :=
  div_pos (mul_pos hp.kappa_pos hp.mu_pos) hp.gamma_pos

/-- Whenever the branch slope `m₁ > 0`, behavioral adaptation strictly increases the CCS
bifurcation coefficient `a_cl < a_CCS`. -/
theorem classicalCCS_a_lt_adaptiveCCS_a {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {m1 : ℝ} (hm1 : 0 < m1) :
    classicalCCS_a p < adaptiveCCS_a p m1 := by
  rw [adaptiveCCS_a_def]
  have hcoef : 0 < 2 * p.μ ^ 2 * (p.γ + p.μ) / p.γ ^ 2 := by
    have hμ : 0 < p.μ := hp.mu_pos
    have hγ : 0 < p.γ := hp.gamma_pos
    positivity
  linarith [mul_pos hcoef hm1]

/-- Right null eigenvector `w = (-(μ + γ) / γ, μ / γ, 1)ᵀ` of the critical Jacobian `J(1, 0, 0)`
tangent to the population simplex `s + a + s̃ = 1`. -/
def ccsRightEigenvector (p : EpidemiologicalParams) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(p.μ + p.γ) / p.γ, p.μ / p.γ, 1]

@[simp, grind =]
lemma ccsRightEigenvector_zero (p : EpidemiologicalParams) :
    ccsRightEigenvector p 0 = -(p.μ + p.γ) / p.γ := rfl

@[simp, grind =]
lemma ccsRightEigenvector_one (p : EpidemiologicalParams) :
    ccsRightEigenvector p 1 = p.μ / p.γ := rfl

@[simp, grind =]
lemma ccsRightEigenvector_two (p : EpidemiologicalParams) :
    ccsRightEigenvector p 2 = 1 := rfl

/-- Left null eigenvector `v = (0, 1, 0)ᵀ` of the critical Jacobian `J(1, 0, 0)`. -/
def ccsLeftEigenvector : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 1, 0]

@[simp, grind =]
lemma ccsLeftEigenvector_zero : ccsLeftEigenvector 0 = 0 := rfl

@[simp, grind =]
lemma ccsLeftEigenvector_one : ccsLeftEigenvector 1 = 1 := rfl

@[simp, grind =]
lemma ccsLeftEigenvector_two : ccsLeftEigenvector 2 = 0 := rfl

/-- Right null eigenvector verification `J(1, 0, 0) w = 0` at `β = β_c`. -/
theorem afeJacobianCLM_ccsRightEigenvector {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    afeJacobianCLM { p with β := criticalBeta p } (ccsRightEigenvector p) = 0 := by
  have hbk : criticalBeta p * p.κ = p.μ + p.γ := by
    rw [criticalBeta_def, div_mul_cancel₀ _ hp.kappa_pos.ne']
  have hγ : p.γ ≠ 0 := hp.gamma_pos.ne'
  ext i
  fin_cases i <;> simp [hbk] <;> field_simp [hγ] <;> ring

/-- Left null eigenvector verification `vᵀ J(1, 0, 0) h = 0` for all `h` at `β = β_c`. -/
theorem inner_ccsLeftEigenvector_afeJacobianCLM {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) (h : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ ccsLeftEigenvector (afeJacobianCLM { p with β := criticalBeta p } h) = 0 := by
  have hbk : criticalBeta p * p.κ = p.μ + p.γ := by
    rw [criticalBeta_def, div_mul_cancel₀ _ hp.kappa_pos.ne']
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [hbk]

/-! ### Second-order Castillo–Chavez–Song center-manifold Taylor expansion -/

private lemma ccs_mixing_remainder_bound {q : BehavioralParams} (hq : q.IsAdmissible)
    {w0 w1 L1 ε cs : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hL1 : 0 ≤ L1)
    (hε0 : 0 ≤ ε) (hw0_eps : w0 * ε ≤ 1 / 2)
    (hsum : (1 - w0 * ε) + w1 * ε + ε = 1)
    (hcs_ge : staticSusceptibleContact q / 2 ≤ cs)
    (hcs_le : cs ≤ staticSusceptibleContact q)
    (hcs_lin : staticSusceptibleContact q - cs ≤ L1 * (w1 * ε)) :
    |mixingFactor q cs (1 - w0 * ε) (w1 * ε) ε - (1 + (1 - activityRatio q) * w1 * ε)| ≤
      (4 / staticSusceptibleContact q *
        ((1 - activityRatio q) ^ 2 * w1 ^ 2 * staticSusceptibleContact q +
          (w0 + (1 - activityRatio q) * w1) * (L1 * w1))) * ε ^ 2 := by
  set c0 : ℝ := staticSusceptibleContact q
  set ρ : ℝ := activityRatio q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hca_pos : 0 < staticAddictedContact q := staticAddictedContact_pos hq
  have hρ_le : ρ ≤ 1 := activityRatio_le_one hq
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
  have hca_eq : staticAddictedContact q = ρ * c0 := by
    rw [staticAddictedContact_def]
    dsimp [ρ, c0]
    rw [activityRatio_def, staticSusceptibleContact_def]
    field_simp [hq.bs_pos.ne']
  have hcr_eq : staticReformedContact q = c0 := staticReformedContact_eq hq
  set x0 : ℝ := 1 - w0 * ε
  set x1 : ℝ := w1 * ε
  have hx0_ge : 1 / 2 ≤ x0 := by dsimp [x0]; linarith
  have hx0_le1 : x0 ≤ 1 := by dsimp [x0]; nlinarith
  have hx1_nn : 0 ≤ x1 := mul_nonneg hw1 hε0
  set barC : ℝ := meanContact q x0 x1 ε cs
  have hbarC_ge : c0 / 4 ≤ barC := by
    dsimp [barC]
    rw [meanContact_def]
    have h1 : c0 / 4 ≤ x0 * cs := by nlinarith
    have h2 : 0 ≤ x1 * staticAddictedContact q := mul_nonneg hx1_nn hca_pos.le
    have h3 : 0 ≤ ε * staticReformedContact q :=
      mul_nonneg hε0 (by rw [hcr_eq]; exact hc0_pos.le)
    linarith
  have hbarC_pos : 0 < barC := by linarith
  have hbarC_eq : barC = x0 * cs + x1 * (ρ * c0) + (1 - x0 - x1) * c0 := by
    dsimp [barC]
    rw [meanContact_def, hca_eq, hcr_eq]
    have hx2' : ε = 1 - x0 - x1 := by linarith
    rw [hx2']
  set EM : ℝ := mixingFactor q cs x0 x1 ε - (1 + (1 - ρ) * x1)
  have hEM_num : EM * barC = (1 - ρ) ^ 2 * x1 ^ 2 * c0 +
      ((1 - ρ) * x1 * x0 - (1 - x0)) * (c0 - cs) := by
    dsimp [EM]
    rw [mixingFactor_def]
    change (cs / barC - (1 + (1 - ρ) * x1)) * barC = _
    field_simp [hbarC_pos.ne']
    rw [hbarC_eq]
    ring
  have h1 : |(1 - ρ) ^ 2 * x1 ^ 2 * c0| = (1 - ρ) ^ 2 * w1 ^ 2 * c0 * ε ^ 2 := by
    have heq : (1 - ρ) ^ 2 * x1 ^ 2 * c0 = (1 - ρ) ^ 2 * w1 ^ 2 * c0 * ε ^ 2 := by
      dsimp [x1]; ring
    rw [heq, abs_of_nonneg (by positivity)]
  have h2 : |((1 - ρ) * x1 * x0 - (1 - x0)) * (c0 - cs)| ≤
      (w0 + (1 - ρ) * w1) * (L1 * w1) * ε ^ 2 := by
    have hcoef : |(1 - ρ) * x1 * x0 - (1 - x0)| ≤ (w0 + (1 - ρ) * w1) * ε := by
      calc
        |(1 - ρ) * x1 * x0 - (1 - x0)|
            ≤ |(1 - ρ) * x1 * x0| + |1 - x0| := abs_sub _ _
        _ = (1 - ρ) * x1 * x0 + (1 - x0) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
        _ ≤ (1 - ρ) * x1 * 1 + (1 - x0) := by gcongr
        _ = (w0 + (1 - ρ) * w1) * ε := by dsimp [x0, x1]; ring
    have hdiff : |c0 - cs| ≤ L1 * w1 * ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hcs_le)]
      exact hcs_lin.trans (le_of_eq (by ring))
    calc
      |((1 - ρ) * x1 * x0 - (1 - x0)) * (c0 - cs)|
          = |(1 - ρ) * x1 * x0 - (1 - x0)| * |c0 - cs| := abs_mul _ _
      _ ≤ ((w0 + (1 - ρ) * w1) * ε) * (L1 * w1 * ε) :=
          mul_le_mul hcoef hdiff (abs_nonneg _) (by positivity)
      _ = (w0 + (1 - ρ) * w1) * (L1 * w1) * ε ^ 2 := by ring
  have htot : |EM * barC| ≤ ((1 - ρ) ^ 2 * w1 ^ 2 * c0 +
      (w0 + (1 - ρ) * w1) * (L1 * w1)) * ε ^ 2 := by
    rw [hEM_num]
    exact (abs_add_le _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos hbarC_pos] at htot
  have hfin : |EM| ≤ (4 / c0 * ((1 - ρ) ^ 2 * w1 ^ 2 * c0 +
      (w0 + (1 - ρ) * w1) * (L1 * w1))) * ε ^ 2 := by
    calc
      |EM| = (|EM| * barC) / barC := by field_simp [hbarC_pos.ne']
      _ ≤ (((1 - ρ) ^ 2 * w1 ^ 2 * c0 + (w0 + (1 - ρ) * w1) * (L1 * w1)) * ε ^ 2) /
          (c0 / 4) := div_le_div₀ (by positivity) htot (by positivity) hbarC_ge
      _ = (4 / c0 * ((1 - ρ) ^ 2 * w1 ^ 2 * c0 + (w0 + (1 - ρ) * w1) * (L1 * w1))) * ε ^ 2 := by
        field_simp [hc0_pos.ne']
  simpa [EM, x0, x1, c0, ρ, mul_assoc] using hfin

private lemma ccs_taylor_algebra {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    (βStar ε ρ M EM Eg : ℝ)
    (hM : M = 1 + (1 - ρ) * (p.μ / p.γ) * ε + EM)
    (hEg : reducingFn p ε = p.κ * (1 - p.ν * ε + Eg)) :
    let w0 := (p.μ + p.γ) / p.γ
    let w1 := p.μ / p.γ
    let P1 :=
      (w0 * p.ν - (1 - ρ) * w1 * w0 - (1 - ρ) * w1 * p.ν * (1 - w0 * ε)) * ε ^ 2 +
        (1 - p.ν * ε + Eg) * (1 - w0 * ε) * EM +
        Eg * (1 + (1 - ρ) * w1 * ε) * (1 - w0 * ε)
    let P2 :=
      -(w0 * ε) + (1 - w0 * ε) *
        (-(p.ν * ε) + Eg + (1 - p.ν * ε + Eg) * ((1 - ρ) * w1 * ε + EM))
    (criticalBeta p + βStar) * reducingFn p ε * M * (w1 * ε) * (1 - w0 * ε) +
        p.φ * ε * (w1 * ε) - (p.μ + p.γ) * (w1 * ε) -
        ((1 / 2) * adaptiveCCS_a p (1 - ρ) * ε ^ 2 + adaptiveCCS_b p * βStar * ε) =
      ((p.μ + p.γ) * P1 + p.κ * βStar * P2) * w1 * ε := by
  intro w0 w1 P1 P2
  have hbetak : (criticalBeta p + βStar) * p.κ = (p.μ + p.γ) + p.κ * βStar := by
    rw [criticalBeta_def]
    field_simp [hp.kappa_pos.ne']
  rw [hEg, hM]
  have hscale : (criticalBeta p + βStar) * (p.κ * (1 - p.ν * ε + Eg)) =
      ((p.μ + p.γ) + p.κ * βStar) * (1 - p.ν * ε + Eg) := by
    calc
      (criticalBeta p + βStar) * (p.κ * (1 - p.ν * ε + Eg))
          = ((criticalBeta p + βStar) * p.κ) * (1 - p.ν * ε + Eg) := by ring
      _ = ((p.μ + p.γ) + p.κ * βStar) * (1 - p.ν * ε + Eg) := by rw [hbetak]
  rw [hscale, adaptiveCCS_a_def, classicalCCS_a_def, adaptiveCCS_b_def]
  dsimp [P1, P2, w0, w1]
  have hγ : p.γ ≠ 0 := hp.gamma_pos.ne'
  field_simp [hγ]
  ring

/-- Exact second-order Castillo–Chavez–Song expansion of the projected adaptive vector field
along `afeState + ε • w` around `(afeState, β_c)`:
`vᵀ F((1, 0, 0) + ε w; β_c + β*) = (1 / 2) a_CCS(1 - ρ) ε² + b_CCS β* ε + O(ε³ + |β*| ε²)`. -/
theorem ccs_secondOrder_taylor {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ r_eps > 0, ∃ C_rem ≥ 0,
      ∀ {ε βStar : ℝ}, 0 ≤ ε → ε ≤ r_eps → |βStar| ≤ criticalBeta p / 2 →
        let p' : EpidemiologicalParams := { p with β := criticalBeta p + βStar }
        let x : EuclideanSpace ℝ (Fin 3) := afeState + ε • ccsRightEigenvector p
        let vField := adaptiveVectorField p' q x
        let m1 : ℝ := 1 - activityRatio q
        |inner ℝ ccsLeftEigenvector vField -
          ((1 / 2) * adaptiveCCS_a p m1 * ε ^ 2 + adaptiveCCS_b p * βStar * ε)| ≤
            C_rem * (ε ^ 3 + |βStar| * ε ^ 2) := by
  obtain ⟨betaMax, hbetaMax_eq⟩ : ∃ betaMax, betaMax = 3 * criticalBeta p / 2 := ⟨_, rfl⟩
  have hbetaMax_pos : 0 < betaMax := by
    rw [hbetaMax_eq]
    linarith [criticalBeta_pos hp]
  obtain ⟨pMax, hpMax_eq⟩ : ∃ pMax : EpidemiologicalParams,
      pMax = { p with β := betaMax } := ⟨_, rfl⟩
  have hpMax : pMax.IsAdmissible := hpMax_eq ▸ ⟨hbetaMax_pos, hp.2⟩
  obtain ⟨L1, hL1_eq⟩ : ∃ L1, L1 = linearReductionConst pMax q := ⟨_, rfl⟩
  have hL1_nn : 0 ≤ L1 := hL1_eq ▸ linearReductionConst_nonneg hpMax hq
  obtain ⟨c0, hc0_eq⟩ : ∃ c0, c0 = staticSusceptibleContact q := ⟨_, rfl⟩
  have hc0_pos : 0 < c0 := hc0_eq ▸ staticSusceptibleContact_pos hq
  obtain ⟨w0, hw0_eq⟩ : ∃ w0, w0 = (p.μ + p.γ) / p.γ := ⟨_, rfl⟩
  obtain ⟨w1, hw1_eq⟩ : ∃ w1, w1 = p.μ / p.γ := ⟨_, rfl⟩
  have hw0_pos : 0 < w0 := hw0_eq ▸ div_pos (add_pos hp.mu_pos hp.gamma_pos) hp.gamma_pos
  have hw1_pos : 0 < w1 := hw1_eq ▸ div_pos hp.mu_pos hp.gamma_pos
  obtain ⟨r_eps, hr_eq⟩ :
      ∃ r_eps, r_eps = min (1 / (2 * w0)) (contactLowerBoundThreshold pMax q / w1) :=
    ⟨_, rfl⟩
  have hr_pos : 0 < r_eps :=
    hr_eq ▸ lt_min (div_pos one_pos (mul_pos two_pos hw0_pos))
      (div_pos (contactLowerBoundThreshold_pos hpMax hq) hw1_pos)
  obtain ⟨C_M, hCM_eq⟩ : ∃ C_M, C_M = 4 / c0 * ((1 - activityRatio q) ^ 2 * w1 ^ 2 * c0 +
      (w0 + (1 - activityRatio q) * w1) * (L1 * w1)) := ⟨_, rfl⟩
  have hC_M_nn : 0 ≤ C_M := by
    rw [hCM_eq]
    have h1 : 0 ≤ 1 - activityRatio q := sub_nonneg.mpr (activityRatio_le_one hq)
    positivity
  obtain ⟨C1, hC1_eq⟩ : ∃ C1, C1 = (p.μ + p.γ) *
      (w0 * p.ν + (1 - activityRatio q) * w1 * w0 +
        (1 - activityRatio q) * w1 * p.ν * (1 + r_eps * w0) +
        (1 + p.ν * r_eps) * (1 + r_eps * w0) * C_M +
        (1 + p.ν * r_eps) * (1 + (1 - activityRatio q) * w1 * r_eps) *
          (1 + r_eps * w0) * p.ν ^ 2) := ⟨_, rfl⟩
  obtain ⟨C2, hC2_eq⟩ : ∃ C2, C2 = p.κ *
      (w0 + (1 + r_eps * w0) *
        (p.ν + (1 - activityRatio q) * w1 + p.ν * (1 - activityRatio q) * w1 * r_eps +
          (1 + r_eps * p.ν) * (1 + (1 - activityRatio q) * w1 * r_eps) *
            (p.ν ^ 2 * r_eps + C_M))) :=
    ⟨_, rfl⟩
  obtain ⟨C_rem, hCrem_eq⟩ : ∃ C_rem, C_rem = max (C1 * w1) (C2 * w1) := ⟨_, rfl⟩
  have hC1_nn : 0 ≤ C1 := by
    rw [hC1_eq]
    have hmg := (add_pos hp.mu_pos hp.gamma_pos).le
    have h1 := sub_nonneg.mpr (activityRatio_le_one hq)
    have hν := hp.nu_nonneg
    have hr := hr_pos.le
    positivity
  refine ⟨r_eps, hr_pos, C_rem, hCrem_eq ▸ le_max_of_le_left (mul_nonneg hC1_nn hw1_pos.le),
    fun {ε βStar} hε0 hε_le hβ_le ↦ ?_⟩
  dsimp only
  have hβ_abs := abs_le.mp hβ_le
  have hbeta_pos : 0 < criticalBeta p + βStar := by linarith [criticalBeta_pos hp]
  have hbeta_le_max : criticalBeta p + βStar ≤ betaMax := by linarith
  obtain ⟨p', hp'_eq⟩ : ∃ p' : EpidemiologicalParams,
      p' = { p with β := criticalBeta p + βStar } := ⟨_, rfl⟩
  have hp' : p'.IsAdmissible := hp'_eq ▸ ⟨hbeta_pos, hp.2⟩
  obtain ⟨x, hx_eq⟩ : ∃ x : EuclideanSpace ℝ (Fin 3),
      x = afeState + ε • ccsRightEigenvector p := ⟨_, rfl⟩
  have hx0_eq : x 0 = 1 - w0 * ε := by simp [hx_eq, hw0_eq]; ring
  have hx1_eq : x 1 = w1 * ε := by simp [hx_eq, hw1_eq]; ring
  have hx2_eq : x 2 = ε := by simp [hx_eq]
  have hw0_eps : w0 * ε ≤ 1 / 2 := by
    have hle1 : w0 * ε ≤ w0 * r_eps := mul_le_mul_of_nonneg_left hε_le hw0_pos.le
    have hle2 : w0 * r_eps ≤ w0 * (1 / (2 * w0)) :=
      mul_le_mul_of_nonneg_left (hr_eq ▸ min_le_left _ _) hw0_pos.le
    have heq : w0 * (1 / (2 * w0)) = 1 / 2 := by field_simp [hw0_pos.ne']
    exact hle1.trans (hle2.trans heq.le)
  have hx0_half : 1 / 2 ≤ x 0 := by rw [hx0_eq]; linarith
  have hx1_nn : 0 ≤ x 1 := by rw [hx1_eq]; exact mul_nonneg hw1_pos.le hε0
  have hx2_nn : 0 ≤ x 2 := by rw [hx2_eq]; exact hε0
  have hx_sum : x 0 + x 1 + x 2 = 1 := by
    rw [hx0_eq, hx1_eq, hx2_eq, hw0_eq, hw1_eq]
    field_simp [hp.gamma_pos.ne']
    ring
  have hx1_le_th : x 1 ≤ contactLowerBoundThreshold p' q := by
    have h1 : x 1 ≤ contactLowerBoundThreshold pMax q := by
      rw [hx1_eq]
      have hle1 : w1 * ε ≤ w1 * r_eps := mul_le_mul_of_nonneg_left hε_le hw1_pos.le
      have hle2 : w1 * r_eps ≤ w1 * (contactLowerBoundThreshold pMax q / w1) :=
        mul_le_mul_of_nonneg_left (hr_eq ▸ min_le_right _ _) hw1_pos.le
      have heq : w1 * (contactLowerBoundThreshold pMax q / w1) =
          contactLowerBoundThreshold pMax q := by
        field_simp [hw1_pos.ne']
      exact hle1.trans (hle2.trans heq.le)
    have hth : contactLowerBoundThreshold pMax q ≤ contactLowerBoundThreshold p' q := by
      rw [contactLowerBoundThreshold_def, contactLowerBoundThreshold_def]
      have hnum : 0 ≤ flowUtilityStrongConcavity q * (staticSusceptibleContact q) ^ 2 :=
        mul_nonneg (flowUtilityStrongConcavity_pos hq).le (sq_nonneg _)
      have hden1 : 0 < 16 * asymptoticValueDiffBound q * p'.β * p'.κ := by
        have hv : 0 < asymptoticValueDiffBound q := asymptoticValueDiffBound_pos hq
        have hk : 0 < p'.κ := hp'.kappa_pos
        have hb : 0 < p'.β := hp'.beta_pos
        positivity
      have hden2 : 16 * asymptoticValueDiffBound q * p'.β * p'.κ ≤
          16 * asymptoticValueDiffBound q * pMax.β * pMax.κ := by
        have hv : 0 ≤ asymptoticValueDiffBound q := (asymptoticValueDiffBound_pos hq).le
        have hk : 0 ≤ p.κ := hp.kappa_pos.le
        rw [hp'_eq, hpMax_eq]
        change 16 * asymptoticValueDiffBound q * (criticalBeta p + βStar) * p.κ ≤
          16 * asymptoticValueDiffBound q * betaMax * p.κ
        gcongr
      exact div_le_div_of_nonneg_left hnum hden1 hden2
    exact h1.trans hth
  obtain ⟨cs, hcs_eq⟩ : ∃ cs, cs = optimalContact p' q (x 0) (x 1) (x 2) q.τ := ⟨_, rfl⟩
  have hcs_ge : c0 / 2 ≤ cs :=
    hcs_eq ▸ hc0_eq ▸ optimalContact_ge_half_static hp' hq
      hx0_half hx1_nn hx2_nn hx1_le_th q.τ
  have hcs_le : cs ≤ c0 :=
    hcs_eq ▸ hc0_eq ▸ (optimalContact_mem_Icc p' hq (by linarith) hx1_nn hx2_nn hx_sum q.τ).2
  have hcs_lin : staticSusceptibleContact q - cs ≤ L1 * (w1 * ε) := by
    obtain ⟨_, h1⟩ := optimalContact_reduction_le_linear hp' hq hx0_half hx1_nn hx2_nn hx_sum
      hx1_le_th le_rfl
    have hL_le : linearReductionConst p' q ≤ L1 := by
      rw [linearReductionConst_def, hL1_eq, linearReductionConst_def, hp'_eq, hpMax_eq]
      have hv_eq : valueDiffUpperBound { p with β := criticalBeta p + βStar } q q.τ =
          valueDiffUpperBound { p with β := betaMax } q q.τ :=
        (valueDiffUpperBound_beta_indep p (criticalBeta p + βStar) q q.τ).trans
          (valueDiffUpperBound_beta_indep p betaMax q q.τ).symm
      rw [hv_eq]
      have hv : 0 ≤ valueDiffUpperBound { p with β := betaMax } q q.τ :=
        valueDiffUpperBound_nonneg (hpMax_eq ▸ hpMax) hq q.τ
      have hku : 0 ≤ flowUtilityStrongConcavity q := (flowUtilityStrongConcavity_pos hq).le
      have hnum : 2 * valueDiffUpperBound { p with β := betaMax } q q.τ *
            (32 * (criticalBeta p + βStar) * p.κ / staticSusceptibleContact q) ≤
          2 * valueDiffUpperBound { p with β := betaMax } q q.τ *
            (32 * betaMax * p.κ / staticSusceptibleContact q) := by
        have hκ' := hp.kappa_pos.le
        have hc' := (staticSusceptibleContact_pos hq).le
        gcongr
      exact div_le_div_of_nonneg_right hnum hku
    rw [← hx1_eq]
    rw [← hcs_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hL_le hx1_nn)
  obtain ⟨ρ, hρ_eq⟩ : ∃ ρ, ρ = activityRatio q := ⟨_, rfl⟩
  have hρ_le : ρ ≤ 1 := hρ_eq ▸ activityRatio_le_one hq
  obtain ⟨M, hM_eq⟩ : ∃ M, M = mixingFactor q cs (1 - w0 * ε) (w1 * ε) ε := ⟨_, rfl⟩
  obtain ⟨EM, hEM_eq⟩ : ∃ EM, EM = M - (1 + (1 - ρ) * w1 * ε) := ⟨_, rfl⟩
  have hEM_abs : |EM| ≤ C_M * ε ^ 2 := by
    have hsum' : (1 - w0 * ε) + w1 * ε + ε = 1 := by
      rw [← hx0_eq, ← hx1_eq, ← hx2_eq]
      exact hx_sum
    have h := ccs_mixing_remainder_bound hq hw0_pos.le hw1_pos.le hL1_nn hε0 hw0_eps hsum'
      (hc0_eq ▸ hcs_ge) (hc0_eq ▸ hcs_le) hcs_lin
    rw [← hc0_eq, ← hCM_eq] at h
    rw [hEM_eq, hM_eq, hρ_eq]
    exact h
  obtain ⟨Eg, hEg_eq⟩ : ∃ Eg, Eg = p.ν ^ 2 * ε ^ 2 / (1 + p.ν * ε) := ⟨_, rfl⟩
  have hden1 : 1 ≤ 1 + p.ν * ε := by
    have hmul : 0 ≤ p.ν * ε := mul_nonneg hp.nu_nonneg hε0
    linarith
  have hg_den : 1 + p.ν * ε ≠ 0 := by linarith
  have hg_eq : reducingFn p ε = p.κ * (1 - p.ν * ε + Eg) := by
    rw [reducingFn_def, hEg_eq]
    field_simp [hg_den]
    ring
  have hEg_abs : |Eg| ≤ p.ν ^ 2 * ε ^ 2 := by
    rw [hEg_eq, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith))]
    exact div_le_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden1
  have hrate_eq : adaptiveEffectiveRate p' q x = (criticalBeta p + βStar) * reducingFn p ε * M := by
    rw [adaptiveEffectiveRate_def]
    have hx0_pos : 0 < x 0 := by linarith
    simp only [max_eq_left hx0_pos.le, max_eq_left hx1_nn, max_eq_left hx2_nn]
    rw [hp'_eq]
    change (criticalBeta p + βStar) * reducingFn p (x 2) *
      mixingFactor q (optimalContact { p with β := criticalBeta p + βStar } q (x 0) (x 1) (x 2) q.τ)
        (x 0) (x 1) (x 2) = (criticalBeta p + βStar) * reducingFn p ε * M
    rw [← hp'_eq, ← hcs_eq, hx0_eq, hx1_eq, hx2_eq, hM_eq]
  have hinner_eq : inner ℝ ccsLeftEigenvector (adaptiveVectorField p' q x) =
      adaptiveVectorField p' q x 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
  rw [← hp'_eq, ← hx_eq, hinner_eq, adaptiveVectorField_one, hrate_eq, hx0_eq, hx1_eq, hx2_eq]
  have hp'_phi : p'.φ = p.φ := by rw [hp'_eq]
  have hp'_mu : p'.μ = p.μ := by rw [hp'_eq]
  have hp'_gamma : p'.γ = p.γ := by rw [hp'_eq]
  rw [hp'_phi, hp'_mu, hp'_gamma, ← hρ_eq]
  obtain ⟨P1, hP1_eq⟩ : ∃ P1, P1 =
      (w0 * p.ν - (1 - ρ) * w1 * w0 - (1 - ρ) * w1 * p.ν * (1 - w0 * ε)) * ε ^ 2 +
        (1 - p.ν * ε + Eg) * (1 - w0 * ε) * EM +
        Eg * (1 + (1 - ρ) * w1 * ε) * (1 - w0 * ε) := ⟨_, rfl⟩
  obtain ⟨P2, hP2_eq⟩ : ∃ P2, P2 =
      -(w0 * ε) + (1 - w0 * ε) *
        (-(p.ν * ε) + Eg + (1 - p.ν * ε + Eg) * ((1 - ρ) * w1 * ε + EM)) := ⟨_, rfl⟩
  have hmain_alg : (criticalBeta p + βStar) * reducingFn p ε * M * (w1 * ε) * (1 - w0 * ε) +
      p.φ * ε * (w1 * ε) - (p.μ + p.γ) * (w1 * ε) -
      ((1 / 2) * adaptiveCCS_a p (1 - ρ) * ε ^ 2 + adaptiveCCS_b p * βStar * ε) =
      ((p.μ + p.γ) * P1 + p.κ * βStar * P2) * w1 * ε := by
    have halg := ccs_taylor_algebra hp βStar ε ρ M EM Eg
      (by rw [hEM_eq, hw1_eq]; ring) hg_eq
    simpa [← hw0_eq, ← hw1_eq, ← hP1_eq, ← hP2_eq] using halg
  have h1w0 : |1 - w0 * ε| ≤ 1 + r_eps * w0 := by
    calc
      |1 - w0 * ε| ≤ |1| + |w0 * ε| := abs_sub _ _
      _ = 1 + w0 * ε := by rw [abs_one, abs_of_nonneg (mul_nonneg hw0_pos.le hε0)]
      _ ≤ 1 + r_eps * w0 := by
        have h1 : w0 * ε ≤ r_eps * w0 := by
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hε_le hw0_pos.le
        exact add_le_add le_rfl h1
  have h1nu_tight : |1 - p.ν * ε + Eg| ≤ 1 + p.ν * r_eps := by
    have hEg_nn : 0 ≤ Eg :=
      hEg_eq ▸ div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
    have hlow : -(1 + p.ν * r_eps) ≤ 1 - p.ν * ε + Eg := by
      have h1 : p.ν * ε ≤ p.ν * r_eps := mul_le_mul_of_nonneg_left hε_le hp.nu_nonneg
      linarith
    have hhigh : 1 - p.ν * ε + Eg ≤ 1 + p.ν * r_eps := by
      have h2 : p.ν * ε ≤ 1 := by
        have h2a : p.ν * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hp.nu_le_one hε0
        linarith
      have h3 : Eg ≤ p.ν ^ 2 * ε ^ 2 := (le_abs_self Eg).trans hEg_abs
      have h4 : p.ν ^ 2 * ε ^ 2 ≤ p.ν * ε := by
        have hsq : p.ν ^ 2 * ε ^ 2 = (p.ν * ε) * (p.ν * ε) := by ring
        rw [hsq]
        exact mul_le_of_le_one_right (mul_nonneg hp.nu_nonneg hε0) h2
      have h5 : p.ν * ε ≤ p.ν * r_eps := mul_le_mul_of_nonneg_left hε_le hp.nu_nonneg
      linarith
    exact abs_le.mpr ⟨hlow, hhigh⟩
  have h1M : |1 + (1 - ρ) * w1 * ε| ≤ 1 + (1 - ρ) * w1 * r_eps := by
    have h1 := sub_nonneg.mpr hρ_le
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hε_le (by positivity))
  have hP1 : (p.μ + p.γ) * |P1| ≤ C1 * ε ^ 2 := by
    have hν := hp.nu_nonneg
    have h1ρ := sub_nonneg.mpr hρ_le
    have t1 : |(w0 * p.ν - (1 - ρ) * w1 * w0 - (1 - ρ) * w1 * p.ν * (1 - w0 * ε)) * ε ^ 2| ≤
        (w0 * p.ν + (1 - ρ) * w1 * w0 + (1 - ρ) * w1 * p.ν * (1 + r_eps * w0)) * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
      calc
        |w0 * p.ν - (1 - ρ) * w1 * w0 - (1 - ρ) * w1 * p.ν * (1 - w0 * ε)|
            ≤ |w0 * p.ν - (1 - ρ) * w1 * w0| +
              |(1 - ρ) * w1 * p.ν * (1 - w0 * ε)| := abs_sub _ _
        _ ≤ (|w0 * p.ν| + |(1 - ρ) * w1 * w0|) +
              |(1 - ρ) * w1 * p.ν * (1 - w0 * ε)| := by gcongr; exact abs_sub _ _
        _ = w0 * p.ν + (1 - ρ) * w1 * w0 + (1 - ρ) * w1 * p.ν * |1 - w0 * ε| := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
              abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ w0 * p.ν + (1 - ρ) * w1 * w0 + (1 - ρ) * w1 * p.ν * (1 + r_eps * w0) := by gcongr
    have t2 : |(1 - p.ν * ε + Eg) * (1 - w0 * ε) * EM| ≤
        (1 + p.ν * r_eps) * (1 + r_eps * w0) * (C_M * ε ^ 2) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h1nu_tight h1w0 (abs_nonneg _) (by positivity))
        hEM_abs (abs_nonneg _) (by positivity)
    have t3 : |Eg * (1 + (1 - ρ) * w1 * ε) * (1 - w0 * ε)| ≤
        (1 + p.ν * r_eps) * (1 + (1 - ρ) * w1 * r_eps) * (1 + r_eps * w0) * (p.ν ^ 2 * ε ^ 2) := by
      rw [abs_mul, abs_mul]
      have ha : |Eg| * |1 + (1 - ρ) * w1 * ε| * |1 - w0 * ε| ≤
          p.ν ^ 2 * ε ^ 2 * (1 + (1 - ρ) * w1 * r_eps) * (1 + r_eps * w0) :=
        mul_le_mul (mul_le_mul hEg_abs h1M (abs_nonneg _) (by positivity))
          h1w0 (abs_nonneg _) (by positivity)
      have hb : 1 ≤ 1 + p.ν * r_eps := by
        have : 0 ≤ p.ν * r_eps := mul_nonneg hp.nu_nonneg hr_pos.le
        linarith
      have ha_nn : 0 ≤ p.ν ^ 2 * ε ^ 2 * (1 + (1 - ρ) * w1 * r_eps) * (1 + r_eps * w0) := by
        positivity [hr_pos.le]
      calc
        |Eg| * |1 + (1 - ρ) * w1 * ε| * |1 - w0 * ε|
            ≤ p.ν ^ 2 * ε ^ 2 * (1 + (1 - ρ) * w1 * r_eps) * (1 + r_eps * w0) := ha
        _ = 1 * (p.ν ^ 2 * ε ^ 2 * (1 + (1 - ρ) * w1 * r_eps) * (1 + r_eps * w0)) :=
            (one_mul _).symm
        _ ≤ (1 + p.ν * r_eps) *
              (p.ν ^ 2 * ε ^ 2 * (1 + (1 - ρ) * w1 * r_eps) * (1 + r_eps * w0)) :=
            mul_le_mul_of_nonneg_right hb ha_nn
        _ = (1 + p.ν * r_eps) * (1 + (1 - ρ) * w1 * r_eps) *
              (1 + r_eps * w0) * (p.ν ^ 2 * ε ^ 2) := by ring
    have hP1_abs : |P1| ≤ (C1 / (p.μ + p.γ)) * ε ^ 2 := by
      rw [hP1_eq]
      calc
        |(w0 * p.ν - (1 - ρ) * w1 * w0 - (1 - ρ) * w1 * p.ν * (1 - w0 * ε)) * ε ^ 2 +
            (1 - p.ν * ε + Eg) * (1 - w0 * ε) * EM +
            Eg * (1 + (1 - ρ) * w1 * ε) * (1 - w0 * ε)|
            ≤ |(w0 * p.ν - (1 - ρ) * w1 * w0 - (1 - ρ) * w1 * p.ν * (1 - w0 * ε)) * ε ^ 2 +
                (1 - p.ν * ε + Eg) * (1 - w0 * ε) * EM| +
              |Eg * (1 + (1 - ρ) * w1 * ε) * (1 - w0 * ε)| := abs_add_le _ _
        _ ≤ |(w0 * p.ν - (1 - ρ) * w1 * w0 - (1 - ρ) * w1 * p.ν * (1 - w0 * ε)) * ε ^ 2| +
              |(1 - p.ν * ε + Eg) * (1 - w0 * ε) * EM| +
              |Eg * (1 + (1 - ρ) * w1 * ε) * (1 - w0 * ε)| := by gcongr; exact abs_add_le _ _
        _ ≤ (C1 / (p.μ + p.γ)) * ε ^ 2 := by
          rw [hC1_eq, ← hρ_eq]
          have hmg : p.μ + p.γ ≠ 0 := (add_pos hp.mu_pos hp.gamma_pos).ne'
          have hsum_le := add_le_add (add_le_add t1 t2) t3
          have hrhs : (w0 * p.ν + (1 - ρ) * w1 * w0 + (1 - ρ) * w1 * p.ν * (1 + r_eps * w0)) *
                ε ^ 2 +
              (1 + p.ν * r_eps) * (1 + r_eps * w0) * (C_M * ε ^ 2) +
              (1 + p.ν * r_eps) * (1 + (1 - ρ) * w1 * r_eps) * (1 + r_eps * w0) *
                (p.ν ^ 2 * ε ^ 2) =
              ((p.μ + p.γ) *
                (w0 * p.ν + (1 - ρ) * w1 * w0 + (1 - ρ) * w1 * p.ν * (1 + r_eps * w0) +
                  (1 + p.ν * r_eps) * (1 + r_eps * w0) * C_M +
                  (1 + p.ν * r_eps) * (1 + (1 - ρ) * w1 * r_eps) *
                    (1 + r_eps * w0) * p.ν ^ 2) / (p.μ + p.γ)) * ε ^ 2 := by
            field_simp [hmg]
          exact hsum_le.trans_eq hrhs
    calc
      (p.μ + p.γ) * |P1| ≤ (p.μ + p.γ) * ((C1 / (p.μ + p.γ)) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hP1_abs (add_pos hp.mu_pos hp.gamma_pos).le
      _ = C1 * ε ^ 2 := by field_simp [(add_pos hp.mu_pos hp.gamma_pos).ne']
  have hP2 : p.κ * |P2| ≤ C2 * ε := by
    have h1ρ := sub_nonneg.mpr hρ_le
    have tA : |Eg| ≤ p.ν ^ 2 * r_eps * ε := by
      calc
        |Eg| ≤ p.ν ^ 2 * ε ^ 2 := hEg_abs
        _ = p.ν ^ 2 * ε * ε := by ring
        _ ≤ p.ν ^ 2 * r_eps * ε := by gcongr
    have tB : |(1 - ρ) * w1 * ε + EM| ≤ ((1 - ρ) * w1 + C_M * r_eps) * ε := by
      calc
        |(1 - ρ) * w1 * ε + EM| ≤ |(1 - ρ) * w1 * ε| + |EM| := abs_add_le _ _
        _ ≤ (1 - ρ) * w1 * ε + C_M * ε ^ 2 := by
          rw [abs_of_nonneg (by positivity)]
          exact add_le_add le_rfl hEM_abs
        _ = (1 - ρ) * w1 * ε + C_M * ε * ε := by ring
        _ ≤ (1 - ρ) * w1 * ε + C_M * r_eps * ε := by gcongr
        _ = ((1 - ρ) * w1 + C_M * r_eps) * ε := by ring
    have h1 : |-(p.ν * ε) + Eg + (1 - p.ν * ε + Eg) * ((1 - ρ) * w1 * ε + EM)| ≤
        (p.ν + p.ν ^ 2 * r_eps + (1 + p.ν * r_eps) * ((1 - ρ) * w1 + C_M * r_eps)) * ε := by
      calc
        |-(p.ν * ε) + Eg + (1 - p.ν * ε + Eg) * ((1 - ρ) * w1 * ε + EM)|
            ≤ |-(p.ν * ε) + Eg| + |(1 - p.ν * ε + Eg) * ((1 - ρ) * w1 * ε + EM)| :=
              abs_add_le _ _
        _ ≤ (|-(p.ν * ε)| + |Eg|) + |1 - p.ν * ε + Eg| * |(1 - ρ) * w1 * ε + EM| := by
              rw [abs_mul]; gcongr; exact abs_add_le _ _
        _ = p.ν * ε + |Eg| + |1 - p.ν * ε + Eg| * |(1 - ρ) * w1 * ε + EM| := by
              rw [abs_neg, abs_of_nonneg (mul_nonneg hp.nu_nonneg hε0)]
        _ ≤ p.ν * ε + p.ν ^ 2 * r_eps * ε +
            (1 + p.ν * r_eps) * (((1 - ρ) * w1 + C_M * r_eps) * ε) := by
              have h1nu_nn : 0 ≤ 1 + p.ν * r_eps := by
                linarith [mul_nonneg hp.nu_nonneg hr_pos.le]
              gcongr
        _ = (p.ν + p.ν ^ 2 * r_eps +
            (1 + p.ν * r_eps) * ((1 - ρ) * w1 + C_M * r_eps)) * ε := by ring
    have hP2_le : |P2| ≤ (w0 + (1 + r_eps * w0) *
        (p.ν + p.ν ^ 2 * r_eps + (1 + p.ν * r_eps) * ((1 - ρ) * w1 + C_M * r_eps))) * ε := by
      rw [hP2_eq]
      calc
        |-(w0 * ε) + (1 - w0 * ε) *
            (-(p.ν * ε) + Eg + (1 - p.ν * ε + Eg) * ((1 - ρ) * w1 * ε + EM))|
            ≤ |-(w0 * ε)| + |(1 - w0 * ε) *
                (-(p.ν * ε) + Eg + (1 - p.ν * ε + Eg) * ((1 - ρ) * w1 * ε + EM))| :=
              abs_add_le _ _
        _ = w0 * ε + |1 - w0 * ε| *
            |-(p.ν * ε) + Eg + (1 - p.ν * ε + Eg) * ((1 - ρ) * w1 * ε + EM)| := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg hw0_pos.le hε0), abs_mul]
        _ ≤ w0 * ε + (1 + r_eps * w0) *
            ((p.ν + p.ν ^ 2 * r_eps + (1 + p.ν * r_eps) * ((1 - ρ) * w1 + C_M * r_eps)) * ε) := by
          gcongr
        _ = (w0 + (1 + r_eps * w0) *
            (p.ν + p.ν ^ 2 * r_eps +
              (1 + p.ν * r_eps) * ((1 - ρ) * w1 + C_M * r_eps))) * ε := by ring
    have hr_le1 : r_eps ≤ 1 := by
      have hw0_gt1 : 1 < w0 := by
        rw [hw0_eq, one_lt_div hp.gamma_pos]
        linarith [hp.mu_pos]
      have h1 : r_eps ≤ 1 / (2 * w0) := hr_eq ▸ min_le_left _ _
      have h2 : 1 / (2 * w0) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact h1.trans h2
    have hcoef_le : w0 + (1 + r_eps * w0) *
        (p.ν + p.ν ^ 2 * r_eps + (1 + p.ν * r_eps) * ((1 - ρ) * w1 + C_M * r_eps)) ≤ C2 / p.κ := by
      rw [hC2_eq, ← hρ_eq]
      have hκ_ne : p.κ ≠ 0 := hp.kappa_pos.ne'
      have h1w0_nn : 0 ≤ 1 + r_eps * w0 := by linarith [mul_nonneg hr_pos.le hw0_pos.le]
      have hA_ge1 : 1 ≤ 1 + r_eps * p.ν := by linarith [mul_nonneg hr_pos.le hp.nu_nonneg]
      have hB_ge1 : 1 ≤ 1 + (1 - ρ) * w1 * r_eps := by
        linarith [mul_nonneg (mul_nonneg h1ρ hw1_pos.le) hr_pos.le]
      have hB_ge_r : r_eps ≤ 1 + (1 - ρ) * w1 * r_eps := by linarith
      have hP_le : p.ν ^ 2 * r_eps ≤
          (1 + r_eps * p.ν) * (1 + (1 - ρ) * w1 * r_eps) * (p.ν ^ 2 * r_eps) := by
        have h1 : 1 ≤ (1 + r_eps * p.ν) * (1 + (1 - ρ) * w1 * r_eps) :=
          one_le_mul_of_one_le_of_one_le hA_ge1 hB_ge1
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg p.ν) hr_pos.le)
        linarith
      have hQ_le : (1 + p.ν * r_eps) * C_M * r_eps ≤
          (1 + r_eps * p.ν) * (1 + (1 - ρ) * w1 * r_eps) * C_M := by
        have h1 : (1 + r_eps * p.ν) * r_eps ≤ (1 + r_eps * p.ν) * (1 + (1 - ρ) * w1 * r_eps) :=
          mul_le_mul_of_nonneg_left hB_ge_r (by linarith)
        have h2 := mul_le_mul_of_nonneg_right h1 hC_M_nn
        linarith [show (1 + p.ν * r_eps) * C_M * r_eps = (1 + r_eps * p.ν) * r_eps * C_M by ring]
      have hinner_le : p.ν + p.ν ^ 2 * r_eps + (1 + p.ν * r_eps) * ((1 - ρ) * w1 + C_M * r_eps) ≤
          p.ν + (1 - ρ) * w1 + p.ν * (1 - ρ) * w1 * r_eps +
            (1 + r_eps * p.ν) * (1 + (1 - ρ) * w1 * r_eps) * (p.ν ^ 2 * r_eps + C_M) := by
        linarith
      have hprod_le := mul_le_mul_of_nonneg_left hinner_le h1w0_nn
      have hadd_le := add_le_add (le_refl w0) hprod_le
      have hrhs : w0 + (1 + r_eps * w0) *
          (p.ν + (1 - ρ) * w1 + p.ν * (1 - ρ) * w1 * r_eps +
            (1 + r_eps * p.ν) * (1 + (1 - ρ) * w1 * r_eps) * (p.ν ^ 2 * r_eps + C_M)) =
          p.κ * (w0 + (1 + r_eps * w0) *
            (p.ν + (1 - ρ) * w1 + p.ν * (1 - ρ) * w1 * r_eps +
              (1 + r_eps * p.ν) * (1 + (1 - ρ) * w1 * r_eps) * (p.ν ^ 2 * r_eps + C_M))) / p.κ := by
        field_simp [hκ_ne]
      exact hadd_le.trans_eq hrhs
    calc
      p.κ * |P2| ≤ p.κ * ((w0 + (1 + r_eps * w0) *
          (p.ν + p.ν ^ 2 * r_eps +
            (1 + p.ν * r_eps) * ((1 - ρ) * w1 + C_M * r_eps))) * ε) :=
        mul_le_mul_of_nonneg_left hP2_le hp.kappa_pos.le
      _ ≤ p.κ * ((C2 / p.κ) * ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef_le hε0) hp.kappa_pos.le
      _ = C2 * ε := by field_simp [hp.kappa_pos.ne']
  rw [hmain_alg, abs_mul, abs_mul, abs_of_nonneg hw1_pos.le, abs_of_nonneg hε0]
  have hsum_abs : |(p.μ + p.γ) * P1 + p.κ * βStar * P2| ≤
      C1 * ε ^ 2 + C2 * (|βStar| * ε) := by
    calc
      |(p.μ + p.γ) * P1 + p.κ * βStar * P2|
          ≤ |(p.μ + p.γ) * P1| + |p.κ * βStar * P2| := abs_add_le _ _
      _ = (p.μ + p.γ) * |P1| + |βStar| * (p.κ * |P2|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (add_pos hp.mu_pos hp.gamma_pos),
          abs_of_pos hp.kappa_pos]
        ring
      _ ≤ C1 * ε ^ 2 + |βStar| * (C2 * ε) := add_le_add hP1
        (mul_le_mul_of_nonneg_left hP2 (abs_nonneg _))
      _ = C1 * ε ^ 2 + C2 * (|βStar| * ε) := by ring
  calc
    |(p.μ + p.γ) * P1 + p.κ * βStar * P2| * w1 * ε
        ≤ (C1 * ε ^ 2 + C2 * (|βStar| * ε)) * w1 * ε := by gcongr
    _ = (C1 * w1) * ε ^ 3 + (C2 * w1) * (|βStar| * ε ^ 2) := by ring
    _ ≤ C_rem * ε ^ 3 + C_rem * (|βStar| * ε ^ 2) := by
      rw [hCrem_eq]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = C_rem * (ε ^ 3 + |βStar| * ε ^ 2) := by ring

end Papers.arxiv_2607_00421

end
