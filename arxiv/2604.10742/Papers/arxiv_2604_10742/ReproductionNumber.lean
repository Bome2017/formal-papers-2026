module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Minyu Feng, Yuhan Li, and Jürgen Kurths, "Epidemic Transmission Modelling on the Birth-death
Evolving Network with Indirect Contacts", arXiv:2604.10742 (v1),
https://arxiv.org/abs/2604.10742, DOI: https://doi.org/10.1016/j.apm.2026.116905. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2604_10742.TransitionProbabilities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Basic Reproduction Number, Epidemic Threshold, and Indirect-Contact Effects

This module formalizes the deterministic SIRS differential equation system, the Disease-Free
Equilibrium (DFE), the Next-Generation Matrix derivation of the basic reproduction number
`ℛ₀` (Theorem 2), the critical transmission threshold `β_c`, the unique positive
endemic equilibrium for `ℛ₀ > 1`, the effect of heritable indirect contacts on `ℛ₀` and `β_c`,
and the Section 3.4 numerical validation benchmark from Sections 2.3, 3, and 4 of Minyu Feng,
Yuhan Li, and Jürgen Kurths, *Epidemic Transmission Modelling on the Birth-death Evolving Network
with Indirect Contacts* (`arXiv:2604.10742v1`).

## Main declarations

- `Papers.arxiv_2604_10742.dSdt`, `Papers.arxiv_2604_10742.dIdt`,
  `Papers.arxiv_2604_10742.dRdt`, `Papers.arxiv_2604_10742.dNdt`,
  `Papers.arxiv_2604_10742.IsSIRSODESolution`,
  `Papers.arxiv_2604_10742.hasDerivAt_totalPopulation`,
  `Papers.arxiv_2604_10742.dNdt_eq_zero_iff_weighted_outflow_eq_ratio`,
  `Papers.arxiv_2604_10742.dIdt_zero_pos_of_piIIn_pos`: deterministic SIRS ODE system, total
  population balance, stationary inflow/outflow ratio, and persistent infection under `π_I^{in} > 0`
  (Equations 23–26, Sections 3.1 and 3.4).
- `Papers.arxiv_2604_10742.ngmF`, `Papers.arxiv_2604_10742.ngmV`,
  `Papers.arxiv_2604_10742.ngmFMatrix`, `Papers.arxiv_2604_10742.ngmVMatrix`,
  `Papers.arxiv_2604_10742.dfeR`, `Papers.arxiv_2604_10742.dfeS`,
  `Papers.arxiv_2604_10742.isDFE_iff_eq_dfe`,
  `Papers.arxiv_2604_10742.basicReproductionNumber`,
  `Papers.arxiv_2604_10742.thm2_basicReproductionNumber_of_isDFE`,
  `Papers.arxiv_2604_10742.thm2_basicReproductionNumber_eq`: Next-Generation Matrix splitting,
  unique DFE `(S*, 0, R*)`, and Theorem 2 (`\label{th:2}`, Equations 22, 27–33).
- `Papers.arxiv_2604_10742.criticalBeta`,
  `Papers.arxiv_2604_10742.basicReproductionNumber_lt_one_iff_beta_lt_criticalBeta`,
  `Papers.arxiv_2604_10742.one_lt_basicReproductionNumber_iff_criticalBeta_lt_beta`,
  `Papers.arxiv_2604_10742.dIdt_dfeS_pos_iff_one_lt_basicReproductionNumber`: epidemic threshold
  `β_c` and initial outbreak criterion (Section 3.4, Figure 8 `\label{fig:threshold}`).
- `Papers.arxiv_2604_10742.basicReproductionNumber_brutalDelete_lt_heritableDelete`,
  `Papers.arxiv_2604_10742.criticalBeta_heritableDelete_lt_brutalDelete`: newly created indirect
  contacts strictly raise `ℛ₀` and lower `β_c` via `SimpleGraph.averageDegree` (Sections 3.3, 4).
- `Papers.arxiv_2604_10742.endemicS`, `Papers.arxiv_2604_10742.endemicI`,
  `Papers.arxiv_2604_10742.endemicR`, `Papers.arxiv_2604_10742.isEquilibrium_endemic`,
  `Papers.arxiv_2604_10742.isEndemicEquilibrium_iff_eq_endemic`,
  `Papers.arxiv_2604_10742.endemicI_pos_iff_one_lt_basicReproductionNumber`: unique positive
  endemic equilibrium for `ℛ₀ > 1` (Sections 3.1–3.3).
- `Papers.arxiv_2604_10742.sec34BenchmarkRates`,
  `Papers.arxiv_2604_10742.sec34BenchmarkRates_isPhysical`,
  `Papers.arxiv_2604_10742.sec34BenchmarkRates_properties`: intended-domain non-vacuity and
  Section 3.4 benchmark verification.

## Source correspondence

- `main_revised-2round.tex` (`arXiv:2604.10742v1`):
  - Section 2.3, Theorem 2 (`\label{th:2}`, lines 516–565, Equations 22–33):
    `dSdt`, `dIdt`, `dRdt`, `dNdt`, `ngmF`, `ngmV`, `dfeR`, `dfeS`, `basicReproductionNumber`,
    `thm2_basicReproductionNumber_of_isDFE`, `thm2_basicReproductionNumber_eq`.
  - Section 3.1–3.3 (`\label{sec:IV}`, lines 719–902, Figures 3–7):
    `dNdt_eq_zero_iff_weighted_outflow_eq_ratio`, `endemicS`, `endemicI`, `endemicR`,
    `isEndemicEquilibrium_iff_eq_endemic`,
    `basicReproductionNumber_brutalDelete_lt_heritableDelete`,
    `criticalBeta_heritableDelete_lt_brutalDelete`.
  - Section 3.4 (lines 925–933, Figure 8 `\label{fig:threshold}`):
    `dIdt_zero_pos_of_piIIn_pos`, `criticalBeta`, `sec34BenchmarkRates`,
    `sec34BenchmarkRates_properties`.
-/

public section

namespace Papers.arxiv_2604_10742

/-! ### 1. Deterministic SIRS ODE System on the Evolving Network (Equations 23–26) -/

/-- Susceptible population rate of change
`dS/dt = R(t) α + π_S^{in} λ - S(t) π_S^{out} μ - S(t) I(t) β k` (Equation 23). -/
def dSdt (p : SIRSQueueRates) (k S I R : ℝ) : ℝ :=
  R * p.alpha + p.piSIn * p.lam - S * p.piSOut * p.mu - S * I * p.beta * k

lemma dSdt_def (p : SIRSQueueRates) (k S I R : ℝ) :
    dSdt p k S I R = R * p.alpha + p.piSIn * p.lam - S * p.piSOut * p.mu - S * I * p.beta * k := by
  rfl

/-- Infected population rate of change
`dI/dt = S(t) I(t) β k + π_I^{in} λ - I(t) γ - I(t) π_I^{out} μ` (Equation 24). -/
def dIdt (p : SIRSQueueRates) (k S I : ℝ) : ℝ :=
  S * I * p.beta * k + p.piIIn * p.lam - I * p.gamma - I * p.piIOut * p.mu

lemma dIdt_def (p : SIRSQueueRates) (k S I : ℝ) :
    dIdt p k S I = S * I * p.beta * k + p.piIIn * p.lam - I * p.gamma - I * p.piIOut * p.mu := by
  rfl

/-- Recovered population rate of change
`dR/dt = I(t) γ + π_R^{in} λ - R(t) α - R(t) π_R^{out} μ` (Equation 25). -/
def dRdt (p : SIRSQueueRates) (I R : ℝ) : ℝ :=
  I * p.gamma + p.piRIn * p.lam - R * p.alpha - R * p.piROut * p.mu

lemma dRdt_def (p : SIRSQueueRates) (I R : ℝ) :
    dRdt p I R = I * p.gamma + p.piRIn * p.lam - R * p.alpha - R * p.piROut * p.mu := by rfl

/-- Total population rate of change
`dN/dt = (π_S^{in} + π_I^{in} + π_R^{in}) λ - (S(t) π_S^{out} + I(t) π_I^{out} + R(t) π_R^{out}) μ`
(Equation 26). -/
def dNdt (p : SIRSQueueRates) (S I R : ℝ) : ℝ :=
  (p.piSIn + p.piIIn + p.piRIn) * p.lam - (S * p.piSOut + I * p.piIOut + R * p.piROut) * p.mu

lemma dNdt_def (p : SIRSQueueRates) (S I R : ℝ) :
    dNdt p S I R =
      (p.piSIn + p.piIIn + p.piRIn) * p.lam -
        (S * p.piSOut + I * p.piIOut + R * p.piROut) * p.mu := by rfl

/-- Each compartmental ODE rate equals the net queueing drift `rate_{*,in} - rate_{*,out}` from
Lemma 1 and Theorem 1. -/
theorem dSdt_eq_rateSIn_sub_rateSOut (p : SIRSQueueRates) (k S I R : ℝ) :
    dSdt p k S I R = rateSIn p R - rateSOut p S I k := by
  rw [dSdt_def, rateSIn_def, rateSOut_def]
  ring

theorem dIdt_eq_rateIIn_sub_rateIOut (p : SIRSQueueRates) (k S I : ℝ) :
    dIdt p k S I = rateIIn p S I k - rateIOut p I := by
  rw [dIdt_def, rateIIn_def, rateIOut_def]
  ring

theorem dRdt_eq_rateRIn_sub_rateROut (p : SIRSQueueRates) (I R : ℝ) :
    dRdt p I R = rateRIn p I - rateROut p R := by
  rw [dRdt_def, rateRIn_def, rateROut_def]
  ring

/-- The sum of the three compartmental rates `dS/dt + dI/dt + dR/dt` equals the total population
rate `dN/dt` (Equations 23–26). -/
theorem dSdt_add_dIdt_add_dRdt_eq_dNdt (p : SIRSQueueRates) (k S I R : ℝ) :
    dSdt p k S I R + dIdt p k S I + dRdt p I R = dNdt p S I R := by
  rw [dSdt_def, dIdt_def, dRdt_def, dNdt_def]
  ring

/-- Predicate asserting that `(S(t), I(t), R(t))` is a differentiable solution of the deterministic
SIRS ODE system (Equations 23–25) on `ℝ`. -/
def IsSIRSODESolution (p : SIRSQueueRates) (k : ℝ) (S I R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt S (dSdt p k (S t) (I t) (R t)) t ∧
    HasDerivAt I (dIdt p k (S t) (I t)) t ∧
    HasDerivAt R (dRdt p (I t) (R t)) t

lemma isSIRSODESolution_iff (p : SIRSQueueRates) (k : ℝ) (S I R : ℝ → ℝ) :
    IsSIRSODESolution p k S I R ↔
      ∀ t : ℝ,
        HasDerivAt S (dSdt p k (S t) (I t) (R t)) t ∧
        HasDerivAt I (dIdt p k (S t) (I t)) t ∧
        HasDerivAt R (dRdt p (I t) (R t)) t := Iff.rfl

/-- Any equilibrium `(S₀, I₀, R₀)` of the SIRS ODE system defines a constant solution in
`IsSIRSODESolution`. -/
theorem isSIRSODESolution_const_of_eq_zero {p : SIRSQueueRates} {k S₀ I₀ R₀ : ℝ}
    (hS : dSdt p k S₀ I₀ R₀ = 0) (hI : dIdt p k S₀ I₀ = 0) (hR : dRdt p I₀ R₀ = 0) :
    IsSIRSODESolution p k (fun _ ↦ S₀) (fun _ ↦ I₀) (fun _ ↦ R₀) := by
  intro t
  rw [hS, hI, hR]
  exact ⟨hasDerivAt_const t S₀, hasDerivAt_const t I₀, hasDerivAt_const t R₀⟩

/-- For any solution `(S, I, R)` of the deterministic SIRS ODE system (Equations 23–25), the total
population `N(t) = S(t) + I(t) + R(t)` satisfies Equation 26 (`dN/dt`). -/
theorem hasDerivAt_totalPopulation {p : SIRSQueueRates} {k : ℝ} {S I R : ℝ → ℝ}
    (hsol : IsSIRSODESolution p k S I R) (t : ℝ) :
    HasDerivAt (fun s ↦ S s + I s + R s) (dNdt p (S t) (I t) (R t)) t := by
  rcases hsol t with ⟨hS, hI, hR⟩
  rw [← dSdt_add_dIdt_add_dRdt_eq_dNdt p k (S t) (I t) (R t)]
  exact (hS.add hI).add hR

/-- Stationary total-population balance (Section 3.1, line 727): when the inflow weights sum to `1`
and `μ ≠ 0`, `dN/dt = 0` holds if and only if the outflow-weighted population
`S π_S^{out} + I π_I^{out} + R π_R^{out}` equals the migration ratio `λ / μ`. -/
theorem dNdt_eq_zero_iff_weighted_outflow_eq_ratio {p : SIRSQueueRates}
    (hsum : p.piSIn + p.piIIn + p.piRIn = 1) (hmu : p.mu ≠ 0) (S I R : ℝ) :
    dNdt p S I R = 0 ↔ S * p.piSOut + I * p.piIOut + R * p.piROut = p.lam / p.mu := by
  rw [dNdt_def, hsum, one_mul, sub_eq_zero, eq_div_iff hmu, eq_comm]

/-- Persistent infections under external infected inflow (Section 3.4, line 926): when
`π_I^{in} > 0` and `λ > 0`, `dI/dt > 0` at `I = 0`, so no disease-free equilibrium can exist. -/
theorem dIdt_zero_pos_of_piIIn_pos {p : SIRSQueueRates} (hpiI : 0 < p.piIIn) (hlam : 0 < p.lam)
    (k S : ℝ) :
    0 < dIdt p k S 0 := by
  rw [dIdt_def]
  have hmul : 0 < p.piIIn * p.lam := mul_pos hpiI hlam
  linarith

/-! ### 2. Next-Generation Matrix Splitting and Disease-Free Equilibrium (Equations 27–31) -/

/-- New-infection appearance rate `F(S, I, R) = S I β k` in the Next-Generation Matrix splitting
(Equation 27). -/
def ngmF (p : SIRSQueueRates) (k S I : ℝ) : ℝ :=
  S * I * p.beta * k

lemma ngmF_def (p : SIRSQueueRates) (k S I : ℝ) :
    ngmF p k S I = S * I * p.beta * k := by rfl

/-- Net transfer rate `V(S, I, R) = I γ + I π_I^{out} μ - π_I^{in} λ` out of the infected
compartment in the Next-Generation Matrix splitting (Equation 28). -/
def ngmV (p : SIRSQueueRates) (I : ℝ) : ℝ :=
  I * p.gamma + I * p.piIOut * p.mu - p.piIIn * p.lam

lemma ngmV_def (p : SIRSQueueRates) (I : ℝ) :
    ngmV p I = I * p.gamma + I * p.piIOut * p.mu - p.piIIn * p.lam := by rfl

/-- The infected rate of change splits as `dI/dt = F(S, I, R) - V(S, I, R)` (lines 531–538). -/
theorem dIdt_eq_ngmF_sub_ngmV (p : SIRSQueueRates) (k S I : ℝ) :
    dIdt p k S I = ngmF p k S I - ngmV p I := by
  rw [dIdt_def, ngmF_def, ngmV_def]
  ring

/-- Partial derivative `∂F/∂I = S* β k` of `F(S*, I, R*)` with respect to `I` (Equation 30). -/
theorem hasDerivAt_ngmF_I (p : SIRSQueueRates) (k S I : ℝ) :
    HasDerivAt (fun x ↦ ngmF p k S x) (S * p.beta * k) I := by
  have h : (fun x : ℝ ↦ ngmF p k S x) = fun x ↦ (S * p.beta * k) * x := by
    ext x
    rw [ngmF_def]
    ring
  rw [h]
  simpa using (hasDerivAt_id I).const_mul (S * p.beta * k)

@[simp]
theorem deriv_ngmF_I (p : SIRSQueueRates) (k S I : ℝ) :
    deriv (fun x ↦ ngmF p k S x) I = S * p.beta * k :=
  (hasDerivAt_ngmF_I p k S I).deriv

/-- Partial derivative `∂V/∂I = γ + π_I^{out} μ` of `V(S*, I, R*)` with respect to `I`
(Equation 31). -/
theorem hasDerivAt_ngmV_I (p : SIRSQueueRates) (I : ℝ) :
    HasDerivAt (fun x ↦ ngmV p x) (p.gamma + p.piIOut * p.mu) I := by
  have h : (fun x : ℝ ↦ ngmV p x) = fun x ↦ (p.gamma + p.piIOut * p.mu) * x - p.piIIn * p.lam := by
    ext x
    rw [ngmV_def]
    ring
  rw [h]
  simpa using ((hasDerivAt_id I).const_mul (p.gamma + p.piIOut * p.mu)).sub_const (p.piIIn * p.lam)

@[simp]
theorem deriv_ngmV_I (p : SIRSQueueRates) (I : ℝ) :
    deriv (fun x ↦ ngmV p x) I = p.gamma + p.piIOut * p.mu :=
  (hasDerivAt_ngmV_I p I).deriv

/-- The `1 × 1` Jacobian matrix `F = [∂F/∂I|_{DFE}]` of the Next-Generation Matrix method
(Equation 30). -/
noncomputable def ngmFMatrix (p : SIRSQueueRates) (k S : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ deriv (fun x ↦ ngmF p k S x) 0

/-- The `1 × 1` Jacobian matrix `V = [∂V/∂I|_{DFE}]` of the Next-Generation Matrix method
(Equation 31). -/
noncomputable def ngmVMatrix (p : SIRSQueueRates) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ deriv (fun x ↦ ngmV p x) 0

/-- Explicit inverse `V⁻¹ = [(∂V/∂I)⁻¹]` of the `1 × 1` transfer matrix `ngmVMatrix p`. -/
noncomputable def ngmVMatrixInv (p : SIRSQueueRates) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (deriv (fun x ↦ ngmV p x) 0)⁻¹

/-- When `γ + π_I^{out} μ ≠ 0`, `ngmVMatrixInv p` is the exact two-sided matrix inverse of
`ngmVMatrix p`. -/
theorem ngmVMatrix_mul_inv (p : SIRSQueueRates) (hV : p.gamma + p.piIOut * p.mu ≠ 0) :
    ngmVMatrix p * ngmVMatrixInv p = 1 ∧ ngmVMatrixInv p * ngmVMatrix p = 1 := by
  constructor <;>
  · ext i j
    fin_cases i
    fin_cases j
    simp [ngmVMatrix, ngmVMatrixInv, Matrix.mul_apply, hV]

/-- The `(0, 0)` entry (unique eigenvalue) of the `1 × 1` Next-Generation Matrix `F V⁻¹` equals
`S β k / (γ + π_I^{out} μ)` (Equation 32). -/
theorem ngmFMatrix_mul_ngmVMatrixInv_apply (p : SIRSQueueRates) (k S : ℝ) :
    (ngmFMatrix p k S * ngmVMatrixInv p) 0 0 =
      (S * p.beta * k) / (p.gamma + p.piIOut * p.mu) := by
  simp [ngmFMatrix, ngmVMatrixInv, Matrix.mul_apply, div_eq_mul_inv]

/-- Disease-Free Equilibrium recovered population `R* = π_R^{in} λ / (α + π_R^{out} μ)`
(Section 2.3, line 540). -/
noncomputable def dfeR (p : SIRSQueueRates) : ℝ :=
  p.piRIn * p.lam / (p.alpha + p.piROut * p.mu)

lemma dfeR_def (p : SIRSQueueRates) :
    dfeR p = p.piRIn * p.lam / (p.alpha + p.piROut * p.mu) := by rfl

/-- Disease-Free Equilibrium susceptible population
`S* = [π_R^{in} λ α + π_S^{in} λ (α + π_R^{out} μ)] / [π_S^{out} μ (α + π_R^{out} μ)]`
(Equation 29). -/
noncomputable def dfeS (p : SIRSQueueRates) : ℝ :=
  (p.piRIn * p.lam * p.alpha + p.piSIn * p.lam * (p.alpha + p.piROut * p.mu)) /
    (p.piSOut * p.mu * (p.alpha + p.piROut * p.mu))

lemma dfeS_def (p : SIRSQueueRates) :
    dfeS p =
      (p.piRIn * p.lam * p.alpha + p.piSIn * p.lam * (p.alpha + p.piROut * p.mu)) /
        (p.piSOut * p.mu * (p.alpha + p.piROut * p.mu)) := by rfl

/-- Relation between `S*` (`dfeS`) and `R*` (`dfeR`):
`S* = (R* α + π_S^{in} λ) / (π_S^{out} μ)` (first equality in Equation 29). -/
theorem dfeS_eq_of_dfeR (p : SIRSQueueRates) (hα : p.alpha + p.piROut * p.mu ≠ 0) :
    dfeS p = (dfeR p * p.alpha + p.piSIn * p.lam) / (p.piSOut * p.mu) := by
  rw [dfeS_def, dfeR_def]
  field_simp [hα]

/-- Under the disease-free inflow condition `π_I^{in} = 0` and non-zero outflow/recovery
denominators `α + π_R^{out} μ ≠ 0` and `π_S^{out} μ ≠ 0`, `(S*, 0, R*) = (dfeS p, 0, dfeR p)` is
the unique Disease-Free Equilibrium of the SIRS ODE system (lines 539–545). -/
theorem isDFE_iff_eq_dfe (p : SIRSQueueRates) (k S R : ℝ)
    (hpiI : p.piIIn = 0)
    (hα : p.alpha + p.piROut * p.mu ≠ 0)
    (hSOut : p.piSOut * p.mu ≠ 0) :
    (dSdt p k S 0 R = 0 ∧ dIdt p k S 0 = 0 ∧ dRdt p 0 R = 0) ↔
      S = dfeS p ∧ R = dfeR p := by
  rw [dSdt_def, dIdt_def, dRdt_def, dfeS_eq_of_dfeR p hα, dfeR_def, hpiI]
  constructor
  · rintro ⟨hS, _, hR⟩
    have hR_eq : R * (p.alpha + p.piROut * p.mu) = p.piRIn * p.lam := by linarith
    have hR_val : R = p.piRIn * p.lam / (p.alpha + p.piROut * p.mu) :=
      (eq_div_iff hα).mpr hR_eq
    have hS_eq : S * (p.piSOut * p.mu) = R * p.alpha + p.piSIn * p.lam := by linarith
    have hS_val : S = (R * p.alpha + p.piSIn * p.lam) / (p.piSOut * p.mu) :=
      (eq_div_iff hSOut).mpr hS_eq
    rw [hR_val] at hS_val
    exact ⟨hS_val, hR_val⟩
  · rintro ⟨rfl, rfl⟩
    have hR_mul :
        p.piRIn * p.lam / (p.alpha + p.piROut * p.mu) * (p.alpha + p.piROut * p.mu) =
          p.piRIn * p.lam := div_mul_cancel₀ _ hα
    have hS_mul :
        (p.piRIn * p.lam / (p.alpha + p.piROut * p.mu) * p.alpha + p.piSIn * p.lam) /
            (p.piSOut * p.mu) * (p.piSOut * p.mu) =
          p.piRIn * p.lam / (p.alpha + p.piROut * p.mu) * p.alpha + p.piSIn * p.lam :=
      div_mul_cancel₀ _ hSOut
    refine ⟨by linarith, by ring, by linarith⟩

/-- The constant Disease-Free Equilibrium trajectory `(S*, 0, R*)` is an exact solution of the
deterministic SIRS ODE system (`IsSIRSODESolution`). -/
theorem isSIRSODESolution_const_dfe (p : SIRSQueueRates) (k : ℝ)
    (hpiI : p.piIIn = 0)
    (hα : p.alpha + p.piROut * p.mu ≠ 0)
    (hSOut : p.piSOut * p.mu ≠ 0) :
    IsSIRSODESolution p k (fun _ ↦ dfeS p) (fun _ ↦ 0) (fun _ ↦ dfeR p) := by
  have hdfe := (isDFE_iff_eq_dfe p k (dfeS p) (dfeR p) hpiI hα hSOut).mpr ⟨rfl, rfl⟩
  exact isSIRSODESolution_const_of_eq_zero hdfe.1 hdfe.2.1 hdfe.2.2

/-! ### 3. Theorem 2: Basic Reproduction Number `ℛ₀` (`\label{th:2}`, Equations 22, 32, 33) -/

/-- Basic reproduction number `ℛ₀ = (F V⁻¹)_{0,0}` defined by the Next-Generation Matrix method at
the Disease-Free Equilibrium `(S*, 0, R*)` (Equations 30–32). -/
noncomputable def basicReproductionNumber (p : SIRSQueueRates) (k : ℝ) : ℝ :=
  (ngmFMatrix p k (dfeS p) * ngmVMatrixInv p) 0 0

lemma basicReproductionNumber_def (p : SIRSQueueRates) (k : ℝ) :
    basicReproductionNumber p k = (ngmFMatrix p k (dfeS p) * ngmVMatrixInv p) 0 0 := by rfl

/-- Expression of `ℛ₀` in terms of the DFE susceptible population `S*`:
`ℛ₀ = S* β k / (γ + π_I^{out} μ)` (Equation 32). -/
theorem basicReproductionNumber_eq_dfeS (p : SIRSQueueRates) (k : ℝ) :
    basicReproductionNumber p k = (dfeS p * p.beta * k) / (p.gamma + p.piIOut * p.mu) := by
  rw [basicReproductionNumber_def, ngmFMatrix_mul_ngmVMatrixInv_apply]

/-- Theorem 2 (`\label{th:2}`, Equations 22 and 33, equilibrium-driven statement): for any
Disease-Free Equilibrium `(S*, 0, R*)` of the deterministic SIRS ODE system under `π_I^{in} = 0`
with `α + π_R^{out} μ ≠ 0` and `π_S^{out} μ ≠ 0`, and any matrix inverse `Vinv` of the `1 × 1`
transfer Jacobian `V = [∂V/∂I]` (`ngmVMatrix p * Vinv = 1`, which forces `γ + π_I^{out} μ ≠ 0`),
the Next-Generation Matrix `F V⁻¹` evaluated at `(S*, 0, R*)` has unique entry
`ℛ₀ = λ β k [π_R^{in} α + π_S^{in} (α + π_R^{out} μ)] /`
`[π_S^{out} μ (α + π_R^{out} μ) (γ + π_I^{out} μ)]`. -/
theorem thm2_basicReproductionNumber_of_isDFE {p : SIRSQueueRates} {k S_star R_star : ℝ}
    {Vinv : Matrix (Fin 1) (Fin 1) ℝ}
    (hpiI : p.piIIn = 0)
    (hα : p.alpha + p.piROut * p.mu ≠ 0)
    (hSOut : p.piSOut * p.mu ≠ 0)
    (hVinv : ngmVMatrix p * Vinv = 1)
    (hDFE : dSdt p k S_star 0 R_star = 0 ∧ dIdt p k S_star 0 = 0 ∧ dRdt p 0 R_star = 0) :
    (ngmFMatrix p k S_star * Vinv) 0 0 =
      (p.lam * p.beta * k * (p.piRIn * p.alpha + p.piSIn * (p.alpha + p.piROut * p.mu))) /
        (p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) * (p.gamma + p.piIOut * p.mu)) := by
  have ⟨hS_eq, _⟩ := (isDFE_iff_eq_dfe p k S_star R_star hpiI hα hSOut).mp hDFE
  have hmul : (p.gamma + p.piIOut * p.mu) * Vinv 0 0 = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hVinv
    simpa [ngmVMatrix, Matrix.mul_apply] using h00
  have hVne : p.gamma + p.piIOut * p.mu ≠ 0 := fun hz ↦ by
    rw [hz, zero_mul] at hmul
    exact zero_ne_one hmul
  have hVinv00 : Vinv 0 0 = (p.gamma + p.piIOut * p.mu)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  have hFV : (ngmFMatrix p k S_star * Vinv) 0 0 =
      (S_star * p.beta * k) / (p.gamma + p.piIOut * p.mu) := by
    simp [ngmFMatrix, Matrix.mul_apply, hVinv00, div_eq_mul_inv]
  rw [hFV, hS_eq, dfeS_def]
  field_simp [hα, hSOut, hVne]

/-- Theorem 2 (`\label{th:2}`, Equations 22 and 33): closed-form identity for
`basicReproductionNumber p k`. -/
theorem thm2_basicReproductionNumber_eq (p : SIRSQueueRates) (k : ℝ) :
    basicReproductionNumber p k =
      (p.lam * p.beta * k * (p.piRIn * p.alpha + p.piSIn * (p.alpha + p.piROut * p.mu))) /
        (p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) * (p.gamma + p.piIOut * p.mu)) := by
  rw [basicReproductionNumber_eq_dfeS, dfeS_def, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]
  congr 1
  ring

/-! ### 4. Critical Transmission Threshold `β_c` and Initial Outbreak Criterion (Section 3.4) -/

/-- Theoretical epidemic threshold `β_c` for the transmission rate `β`, obtained by setting
`ℛ₀ = 1` in Theorem 2 (Section 3.4, Figure 8 `\label{fig:threshold}`). -/
noncomputable def criticalBeta (p : SIRSQueueRates) (k : ℝ) : ℝ :=
  (p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) * (p.gamma + p.piIOut * p.mu)) /
    (p.lam * k * (p.piRIn * p.alpha + p.piSIn * (p.alpha + p.piROut * p.mu)))

lemma criticalBeta_def (p : SIRSQueueRates) (k : ℝ) :
    criticalBeta p k =
      (p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) * (p.gamma + p.piIOut * p.mu)) /
        (p.lam * k * (p.piRIn * p.alpha + p.piSIn * (p.alpha + p.piROut * p.mu))) := by rfl

/-- The basic reproduction number equals the ratio `β / β_c`. -/
theorem basicReproductionNumber_eq_beta_div_criticalBeta (p : SIRSQueueRates) (k : ℝ) :
    basicReproductionNumber p k = p.beta / criticalBeta p k := by
  rw [thm2_basicReproductionNumber_eq p k, criticalBeta_def, div_div_eq_mul_div]
  congr 1
  ring

/-- When all model rates and weights in `β_c` are positive, the critical threshold `β_c` is
strictly positive. -/
theorem criticalBeta_pos (p : SIRSQueueRates) (k : ℝ)
    (hlam : 0 < p.lam) (hmu : 0 < p.mu) (hgamma : 0 < p.gamma) (halpha : 0 < p.alpha)
    (hk : 0 < k) (hpiSIn : 0 < p.piSIn) (hpiRIn : 0 ≤ p.piRIn)
    (hpiSOut : 0 < p.piSOut) (hpiIOut : 0 ≤ p.piIOut) (hpiROut : 0 ≤ p.piROut) :
    0 < criticalBeta p k := by
  rw [criticalBeta_def]
  have h1 : 0 < p.alpha + p.piROut * p.mu := by nlinarith
  have h2 : 0 < p.gamma + p.piIOut * p.mu := by nlinarith
  have h3 : 0 < p.piRIn * p.alpha + p.piSIn * (p.alpha + p.piROut * p.mu) := by nlinarith
  positivity

/-- Below the threshold `β_c`, the basic reproduction number satisfies `ℛ₀ < 1` (Section 3.4,
Figure 8). -/
theorem basicReproductionNumber_lt_one_iff_beta_lt_criticalBeta (p : SIRSQueueRates) (k : ℝ)
    (hbc : 0 < criticalBeta p k) :
    basicReproductionNumber p k < 1 ↔ p.beta < criticalBeta p k := by
  rw [basicReproductionNumber_eq_beta_div_criticalBeta p k, div_lt_one hbc]

/-- Above the threshold `β_c`, the basic reproduction number satisfies `1 < ℛ₀` (Section 3.4,
Figure 8). -/
theorem one_lt_basicReproductionNumber_iff_criticalBeta_lt_beta (p : SIRSQueueRates) (k : ℝ)
    (hbc : 0 < criticalBeta p k) :
    1 < basicReproductionNumber p k ↔ criticalBeta p k < p.beta := by
  rw [basicReproductionNumber_eq_beta_div_criticalBeta p k, one_lt_div hbc]

/-- At the DFE susceptible level `S = S*` with `π_I^{in} = 0`, the infected growth rate factors as
`dI/dt = (γ + π_I^{out} μ) (ℛ₀ - 1) I`. -/
theorem dIdt_at_dfeS_eq (p : SIRSQueueRates) (k I : ℝ)
    (hpiI : p.piIIn = 0) (hV : p.gamma + p.piIOut * p.mu ≠ 0) :
    dIdt p k (dfeS p) I =
      (p.gamma + p.piIOut * p.mu) * (basicReproductionNumber p k - 1) * I := by
  rw [dIdt_def, hpiI, basicReproductionNumber_eq_dfeS]
  field_simp [hV]
  ring

/-- At the DFE susceptible population `S = S*` with `π_I^{in} = 0` and an initial infected
population `I > 0`, the infection grows initially (`dI/dt > 0`) if and only if `1 < ℛ₀`
(equivalently `β > β_c`). -/
theorem dIdt_dfeS_pos_iff_one_lt_basicReproductionNumber (p : SIRSQueueRates) (k I : ℝ)
    (hpiI : p.piIIn = 0) (hV : 0 < p.gamma + p.piIOut * p.mu) (hI : 0 < I) :
    0 < dIdt p k (dfeS p) I ↔ 1 < basicReproductionNumber p k := by
  rw [dIdt_at_dfeS_eq p k I hpiI (ne_of_gt hV)]
  constructor
  · intro hpos
    have h1 : 0 < (p.gamma + p.piIOut * p.mu) * (basicReproductionNumber p k - 1) :=
      pos_of_mul_pos_left hpos (le_of_lt hI)
    have h2 : 0 < basicReproductionNumber p k - 1 :=
      pos_of_mul_pos_right h1 (le_of_lt hV)
    linarith
  · intro hgt
    have hsub : 0 < basicReproductionNumber p k - 1 := sub_pos.mpr hgt
    positivity

/-! ### 5. Effect of Indirect Contacts on `ℛ₀` and `β_c` (Sections 3.3 and 4) -/

section IndirectContactEffect

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When a vertex `a` leaves the network and inheritor `a' : {v : V // v ≠ a}` forms at least one
new indirect contact (`(indirectContacts G a a').Nonempty`), totally heritable deletion strictly
increases the basic reproduction number `ℛ₀` (evaluated at the canonical `SimpleGraph.averageDegree`
of the remaining network `{v : V // v ≠ a}`) compared to brutal deletion (Sections 3.3 and 4). -/
theorem basicReproductionNumber_brutalDelete_lt_heritableDelete
    (p : SIRSQueueRates) (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} {a' : {v : V // v ≠ a}} (hne : (indirectContacts G a a').Nonempty)
    (hlam : 0 < p.lam) (hmu : 0 < p.mu) (hbeta : 0 < p.beta) (hgamma : 0 < p.gamma)
    (halpha : 0 < p.alpha) (hpiSIn : 0 < p.piSIn) (hpiRIn : 0 ≤ p.piRIn)
    (hpiSOut : 0 < p.piSOut) (hpiIOut : 0 ≤ p.piIOut) (hpiROut : 0 ≤ p.piROut) :
    basicReproductionNumber p (brutalDelete G a).averageDegree <
      basicReproductionNumber p (heritableDelete G a a').averageDegree := by
  rw [basicReproductionNumber_eq_dfeS, basicReproductionNumber_eq_dfeS]
  have hk := averageDegree_brutalDelete_lt_heritableDelete G hne
  have h1 : 0 < p.alpha + p.piROut * p.mu := by nlinarith
  have hdfeS_pos : 0 < dfeS p := by
    rw [dfeS_def]
    positivity
  have hV_pos : 0 < p.gamma + p.piIOut * p.mu := by nlinarith
  have hmul : dfeS p * p.beta * (brutalDelete G a).averageDegree <
      dfeS p * p.beta * (heritableDelete G a a').averageDegree :=
    mul_lt_mul_of_pos_left hk (mul_pos hdfeS_pos hbeta)
  exact div_lt_div_of_pos_right hmul hV_pos

/-- When a vertex `a` leaves the network and inheritor `a' : {v : V // v ≠ a}` forms at least one
new indirect contact on a graph where brutal deletion retains at least one edge
(`0 < (brutalDelete G a).averageDegree`), totally heritable deletion strictly lowers the critical
epidemic threshold `β_c` compared to brutal deletion (Section 4, line 971). -/
theorem criticalBeta_heritableDelete_lt_brutalDelete
    (p : SIRSQueueRates) (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} {a' : {v : V // v ≠ a}} (hne : (indirectContacts G a a').Nonempty)
    (hbrut : 0 < (brutalDelete G a).averageDegree)
    (hlam : 0 < p.lam) (hmu : 0 < p.mu) (hgamma : 0 < p.gamma)
    (halpha : 0 < p.alpha) (hpiSIn : 0 < p.piSIn) (hpiRIn : 0 ≤ p.piRIn)
    (hpiSOut : 0 < p.piSOut) (hpiIOut : 0 ≤ p.piIOut) (hpiROut : 0 ≤ p.piROut) :
    criticalBeta p (heritableDelete G a a').averageDegree <
      criticalBeta p (brutalDelete G a).averageDegree := by
  have hk := averageDegree_brutalDelete_lt_heritableDelete G hne
  have h1 : 0 < p.alpha + p.piROut * p.mu := by nlinarith
  have h2 : 0 < p.gamma + p.piIOut * p.mu := by nlinarith
  have h3 : 0 < p.piRIn * p.alpha + p.piSIn * (p.alpha + p.piROut * p.mu) := by nlinarith
  have hnum : 0 < p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) * (p.gamma + p.piIOut * p.mu) := by
    positivity
  have hden_brut : 0 < p.lam * (brutalDelete G a).averageDegree *
      (p.piRIn * p.alpha + p.piSIn * (p.alpha + p.piROut * p.mu)) := by
    positivity
  have hden_lt :
      p.lam * (brutalDelete G a).averageDegree *
          (p.piRIn * p.alpha + p.piSIn * (p.alpha + p.piROut * p.mu)) <
        p.lam * (heritableDelete G a a').averageDegree *
          (p.piRIn * p.alpha + p.piSIn * (p.alpha + p.piROut * p.mu)) := by
    have hkl : p.lam * (brutalDelete G a).averageDegree <
        p.lam * (heritableDelete G a a').averageDegree :=
      mul_lt_mul_of_pos_left hk hlam
    exact mul_lt_mul_of_pos_right hkl h3
  rw [criticalBeta_def, criticalBeta_def]
  exact div_lt_div_of_pos_left hnum hden_brut hden_lt

end IndirectContactEffect

/-! ### 6. Unique Positive Endemic Equilibrium for `ℛ₀ > 1` (Sections 3.1–3.3) -/

/-- Endemic equilibrium susceptible population `S_ee = (γ + π_I^{out} μ) / (β k) = S* / ℛ₀`
when `π_I^{in} = 0` and `ℛ₀ > 1`. -/
noncomputable def endemicS (p : SIRSQueueRates) (k : ℝ) : ℝ :=
  (p.gamma + p.piIOut * p.mu) / (p.beta * k)

lemma endemicS_def (p : SIRSQueueRates) (k : ℝ) :
    endemicS p k = (p.gamma + p.piIOut * p.mu) / (p.beta * k) := by rfl

/-- Endemic equilibrium infected population
`I_ee = (S* - S_ee) π_S^{out} μ (α + π_R^{out} μ) /`
`[γ π_R^{out} μ + π_I^{out} μ (α + π_R^{out} μ)]`
when `π_I^{in} = 0` and `ℛ₀ > 1`. -/
noncomputable def endemicI (p : SIRSQueueRates) (k : ℝ) : ℝ :=
  ((dfeS p - endemicS p k) * p.piSOut * p.mu * (p.alpha + p.piROut * p.mu)) /
    (p.gamma * p.piROut * p.mu + p.piIOut * p.mu * (p.alpha + p.piROut * p.mu))

lemma endemicI_def (p : SIRSQueueRates) (k : ℝ) :
    endemicI p k =
      ((dfeS p - endemicS p k) * p.piSOut * p.mu * (p.alpha + p.piROut * p.mu)) /
        (p.gamma * p.piROut * p.mu + p.piIOut * p.mu * (p.alpha + p.piROut * p.mu)) := by rfl

/-- Endemic equilibrium recovered population
`R_ee = (I_ee γ + π_R^{in} λ) / (α + π_R^{out} μ)` when `π_I^{in} = 0` and `ℛ₀ > 1`. -/
noncomputable def endemicR (p : SIRSQueueRates) (k : ℝ) : ℝ :=
  (endemicI p k * p.gamma + p.piRIn * p.lam) / (p.alpha + p.piROut * p.mu)

lemma endemicR_def (p : SIRSQueueRates) (k : ℝ) :
    endemicR p k =
      (endemicI p k * p.gamma + p.piRIn * p.lam) / (p.alpha + p.piROut * p.mu) := by rfl

/-- The endemic equilibrium state `(endemicS p k, endemicI p k, endemicR p k)` is an exact
stationary point (`dS/dt = dI/dt = dR/dt = 0`) of the deterministic SIRS ODE system (Equations
23–25) under `π_I^{in} = 0`. -/
theorem isEquilibrium_endemic (p : SIRSQueueRates) (k : ℝ)
    (hpiI : p.piIIn = 0)
    (hbk : p.beta * k ≠ 0)
    (hα : p.alpha + p.piROut * p.mu ≠ 0)
    (hden : p.gamma * p.piROut * p.mu + p.piIOut * p.mu * (p.alpha + p.piROut * p.mu) ≠ 0)
    (hSOut : p.piSOut * p.mu ≠ 0) :
    dSdt p k (endemicS p k) (endemicI p k) (endemicR p k) = 0 ∧
    dIdt p k (endemicS p k) (endemicI p k) = 0 ∧
    dRdt p (endemicI p k) (endemicR p k) = 0 := by
  have hS_bk : endemicS p k * (p.beta * k) = p.gamma + p.piIOut * p.mu := by
    rw [endemicS_def]
    exact div_mul_cancel₀ _ hbk
  have hI : dIdt p k (endemicS p k) (endemicI p k) = 0 := by
    rw [dIdt_def, hpiI]
    have hmul : endemicS p k * endemicI p k * p.beta * k =
        (endemicS p k * (p.beta * k)) * endemicI p k := by ring
    rw [hmul, hS_bk]
    ring
  have hR_α : endemicR p k * (p.alpha + p.piROut * p.mu) =
      endemicI p k * p.gamma + p.piRIn * p.lam := by
    rw [endemicR_def]
    exact div_mul_cancel₀ _ hα
  have hR : dRdt p (endemicI p k) (endemicR p k) = 0 := by
    rw [dRdt_def]
    linarith
  have hdfeR_α : dfeR p * (p.alpha + p.piROut * p.mu) = p.piRIn * p.lam := by
    rw [dfeR_def]
    exact div_mul_cancel₀ _ hα
  have hdfeS_out : dfeS p * (p.piSOut * p.mu) = dfeR p * p.alpha + p.piSIn * p.lam := by
    rw [dfeS_eq_of_dfeR p hα]
    exact div_mul_cancel₀ _ hSOut
  have hI_den :
      endemicI p k * (p.gamma * p.piROut * p.mu + p.piIOut * p.mu * (p.alpha + p.piROut * p.mu)) =
        (dfeS p - endemicS p k) * p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) := by
    rw [endemicI_def]
    exact div_mul_cancel₀ _ hden
  have hS_mul :
      dSdt p k (endemicS p k) (endemicI p k) (endemicR p k) * (p.alpha + p.piROut * p.mu) = 0 := by
    rw [dSdt_def]
    calc
      (endemicR p k * p.alpha + p.piSIn * p.lam - endemicS p k * p.piSOut * p.mu -
            endemicS p k * endemicI p k * p.beta * k) *
          (p.alpha + p.piROut * p.mu) =
          (endemicR p k * (p.alpha + p.piROut * p.mu) - dfeR p * (p.alpha + p.piROut * p.mu)) *
              p.alpha -
            endemicI p k * p.gamma * p.alpha +
            (dfeR p * p.alpha + p.piSIn * p.lam - dfeS p * (p.piSOut * p.mu)) *
              (p.alpha + p.piROut * p.mu) +
            ((dfeS p - endemicS p k) * p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) -
              endemicI p k * (p.gamma * p.piROut * p.mu +
                p.piIOut * p.mu * (p.alpha + p.piROut * p.mu))) -
            (endemicS p k * (p.beta * k) - (p.gamma + p.piIOut * p.mu)) *
              endemicI p k * (p.alpha + p.piROut * p.mu) := by ring
      _ = 0 := by
        rw [hR_α, hdfeR_α, hdfeS_out, hI_den, hS_bk]
        ring
  have hS : dSdt p k (endemicS p k) (endemicI p k) (endemicR p k) = 0 :=
    (mul_eq_zero.mp hS_mul).resolve_right hα
  exact ⟨hS, hI, hR⟩

/-- Existence and uniqueness of the endemic equilibrium: under `π_I^{in} = 0` and non-zero
denominators, an equilibrium `(S, I, R)` of the SIRS ODE system with `I ≠ 0` is uniquely given by
`(endemicS p k, endemicI p k, endemicR p k)`. -/
theorem isEndemicEquilibrium_iff_eq_endemic (p : SIRSQueueRates) (k S I R : ℝ)
    (hpiI : p.piIIn = 0)
    (hI_ne : I ≠ 0)
    (hbk : p.beta * k ≠ 0)
    (hα : p.alpha + p.piROut * p.mu ≠ 0)
    (hden : p.gamma * p.piROut * p.mu + p.piIOut * p.mu * (p.alpha + p.piROut * p.mu) ≠ 0)
    (hSOut : p.piSOut * p.mu ≠ 0) :
    (dSdt p k S I R = 0 ∧ dIdt p k S I = 0 ∧ dRdt p I R = 0) ↔
      S = endemicS p k ∧ I = endemicI p k ∧ R = endemicR p k := by
  constructor
  · rintro ⟨hS, hI, hR⟩
    rw [dIdt_def, hpiI] at hI
    have hI_fac : I * (S * (p.beta * k) - (p.gamma + p.piIOut * p.mu)) = 0 := by linarith
    have hS_bk : S * (p.beta * k) = p.gamma + p.piIOut * p.mu := by
      have hsub := (mul_eq_zero.mp hI_fac).resolve_left hI_ne
      linarith
    have hS_eq : S = endemicS p k := by
      rw [endemicS_def]
      exact (eq_div_iff hbk).mpr hS_bk
    rw [dRdt_def] at hR
    have hR_α : R * (p.alpha + p.piROut * p.mu) = I * p.gamma + p.piRIn * p.lam := by linarith
    have hR_eq : R = (I * p.gamma + p.piRIn * p.lam) / (p.alpha + p.piROut * p.mu) :=
      (eq_div_iff hα).mpr hR_α
    have hdfeR_α : dfeR p * (p.alpha + p.piROut * p.mu) = p.piRIn * p.lam := by
      rw [dfeR_def]
      exact div_mul_cancel₀ _ hα
    have hdfeS_out : dfeS p * (p.piSOut * p.mu) = dfeR p * p.alpha + p.piSIn * p.lam := by
      rw [dfeS_eq_of_dfeR p hα]
      exact div_mul_cancel₀ _ hSOut
    rw [dSdt_def] at hS
    have hI_lin :
        I * (p.gamma * p.piROut * p.mu + p.piIOut * p.mu * (p.alpha + p.piROut * p.mu)) =
          (dfeS p - S) * p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) := by
      have h0 :
          (R * p.alpha + p.piSIn * p.lam - S * p.piSOut * p.mu - S * I * p.beta * k) *
            (p.alpha + p.piROut * p.mu) = 0 := by
        rw [hS, zero_mul]
      have hdecomp :
          (R * p.alpha + p.piSIn * p.lam - S * p.piSOut * p.mu - S * I * p.beta * k) *
              (p.alpha + p.piROut * p.mu) =
            (R * (p.alpha + p.piROut * p.mu) - dfeR p * (p.alpha + p.piROut * p.mu)) * p.alpha -
              I * p.gamma * p.alpha +
              (dfeR p * p.alpha + p.piSIn * p.lam - dfeS p * (p.piSOut * p.mu)) *
                (p.alpha + p.piROut * p.mu) +
              ((dfeS p - S) * p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) -
                I * (p.gamma * p.piROut * p.mu +
                  p.piIOut * p.mu * (p.alpha + p.piROut * p.mu))) -
              (S * (p.beta * k) - (p.gamma + p.piIOut * p.mu)) *
                I * (p.alpha + p.piROut * p.mu) := by ring
      rw [hdecomp, hR_α, hdfeR_α, hdfeS_out, hS_bk] at h0
      linarith
    have hI_eq : I = endemicI p k := by
      rw [endemicI_def, ← hS_eq]
      exact (eq_div_iff hden).mpr hI_lin
    have hR_val : R = endemicR p k := by
      rw [hR_eq, hI_eq, endemicR_def]
    exact ⟨hS_eq, hI_eq, hR_val⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact isEquilibrium_endemic p k hpiI hbk hα hden hSOut

/-- The constant endemic equilibrium trajectory `(endemicS, endemicI, endemicR)` is an exact
solution of the deterministic SIRS ODE system (`IsSIRSODESolution`). -/
theorem isSIRSODESolution_const_endemic (p : SIRSQueueRates) (k : ℝ)
    (hpiI : p.piIIn = 0)
    (hbk : p.beta * k ≠ 0)
    (hα : p.alpha + p.piROut * p.mu ≠ 0)
    (hden : p.gamma * p.piROut * p.mu + p.piIOut * p.mu * (p.alpha + p.piROut * p.mu) ≠ 0)
    (hSOut : p.piSOut * p.mu ≠ 0) :
    IsSIRSODESolution p k (fun _ ↦ endemicS p k) (fun _ ↦ endemicI p k) (fun _ ↦ endemicR p k) := by
  have heq := isEquilibrium_endemic p k hpiI hbk hα hden hSOut
  exact isSIRSODESolution_const_of_eq_zero heq.1 heq.2.1 heq.2.2

/-- For positive model parameters, the endemic infected population `endemicI p k` is strictly
positive if and only if `1 < ℛ₀` (equivalently `β > β_c`). -/
theorem endemicI_pos_iff_one_lt_basicReproductionNumber (p : SIRSQueueRates) (k : ℝ)
    (hmu : 0 < p.mu) (hbeta : 0 < p.beta) (hgamma : 0 < p.gamma) (halpha : 0 < p.alpha)
    (hk : 0 < k) (hpiSOut : 0 < p.piSOut) (hpiIOut : 0 ≤ p.piIOut) (hpiROut : 0 < p.piROut) :
    0 < endemicI p k ↔ 1 < basicReproductionNumber p k := by
  have hα : 0 < p.alpha + p.piROut * p.mu := by nlinarith
  have hV : 0 < p.gamma + p.piIOut * p.mu := by nlinarith
  have hbk : 0 < p.beta * k := mul_pos hbeta hk
  have hden : 0 < p.gamma * p.piROut * p.mu + p.piIOut * p.mu * (p.alpha + p.piROut * p.mu) := by
    positivity
  have hfac : 0 < p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) := by positivity
  have hnum_eq :
      (dfeS p - endemicS p k) * p.piSOut * p.mu * (p.alpha + p.piROut * p.mu) =
        (dfeS p - endemicS p k) * (p.piSOut * p.mu * (p.alpha + p.piROut * p.mu)) := by
    ring
  rw [endemicI_def, div_pos_iff_of_pos_right hden, hnum_eq, mul_pos_iff_of_pos_right hfac,
    sub_pos, endemicS_def, basicReproductionNumber_eq_dfeS, one_lt_div hV, div_lt_iff₀ hbk]
  constructor <;> intro h <;> linarith

/-! ### 7. Intended-Domain Non-Vacuity and Section 3.4 Benchmark Verification -/

/-- Exact benchmark parameter set from Section 3.4 (line 926, Figure 8 `\label{fig:threshold}`):
`λ = 45, μ = 0.05, β = 0.005, γ = 0.7, α = 0.4, π_S^{in} = 0.85, π_I^{in} = 0, π_R^{in} = 0.15,
π_S^{out} = 0.90, π_I^{out} = 0.05, π_R^{out} = 0.05`. -/
noncomputable def sec34BenchmarkRates : SIRSQueueRates where
  lam := 45
  mu := 5 / 100
  beta := 5 / 1000
  gamma := 7 / 10
  alpha := 4 / 10
  piSIn := 85 / 100
  piIIn := 0
  piRIn := 15 / 100
  piSOut := 90 / 100
  piIOut := 5 / 100
  piROut := 5 / 100

/-- Intended-domain joint non-vacuity: `sec34BenchmarkRates` satisfies all standing physical rate
and proportion constraints in `SIRSQueueRates.IsPhysical`. -/
theorem sec34BenchmarkRates_isPhysical : sec34BenchmarkRates.IsPhysical := by
  rw [SIRSQueueRates.isPhysical_iff]
  dsimp [sec34BenchmarkRates]
  norm_num

/-- For the Section 3.4 benchmark parameters, the DFE populations are `R* = 2700 / 161` and
`S* = 160850 / 161` (`≈ 999.07`); with stationary average degree `k = 8` (`m = 4`), the
theoretical threshold `β_c = 45241 / 514720000 ≈ 0.00008789` lies strictly inside
`(0.000087, 0.000088)` (matching `β_C = 0.000088` in Figure 8); both the DFE and positive endemic
equilibrium instantiate `IsSIRSODESolution`; and on the Figure 1(a) network, heritable deletion
strictly raises `ℛ₀` and lowers `β_c` compared to brutal deletion. -/
theorem sec34BenchmarkRates_properties :
    dfeR sec34BenchmarkRates = 2700 / 161 ∧
    dfeS sec34BenchmarkRates = 160850 / 161 ∧
    (87 / 1000000 : ℝ) < criticalBeta sec34BenchmarkRates 8 ∧
    criticalBeta sec34BenchmarkRates 8 < (88 / 1000000 : ℝ) ∧
    1 < basicReproductionNumber sec34BenchmarkRates 8 ∧
    0 < endemicI sec34BenchmarkRates 8 ∧
    IsSIRSODESolution sec34BenchmarkRates 8
      (fun _ ↦ dfeS sec34BenchmarkRates) (fun _ ↦ 0) (fun _ ↦ dfeR sec34BenchmarkRates) ∧
    IsSIRSODESolution sec34BenchmarkRates 8
      (fun _ ↦ endemicS sec34BenchmarkRates 8)
      (fun _ ↦ endemicI sec34BenchmarkRates 8)
      (fun _ ↦ endemicR sec34BenchmarkRates 8) ∧
    basicReproductionNumber sec34BenchmarkRates (brutalDelete fig1aGraph 0).averageDegree <
      basicReproductionNumber sec34BenchmarkRates
        (heritableDelete fig1aGraph 0 ⟨1, by decide⟩).averageDegree ∧
    criticalBeta sec34BenchmarkRates
        (heritableDelete fig1aGraph 0 ⟨1, by decide⟩).averageDegree <
      criticalBeta sec34BenchmarkRates (brutalDelete fig1aGraph 0).averageDegree := by
  have hnum :
      dfeR sec34BenchmarkRates = 2700 / 161 ∧
      dfeS sec34BenchmarkRates = 160850 / 161 ∧
      (87 / 1000000 : ℝ) < criticalBeta sec34BenchmarkRates 8 ∧
      criticalBeta sec34BenchmarkRates 8 < (88 / 1000000 : ℝ) ∧
      1 < basicReproductionNumber sec34BenchmarkRates 8 ∧
      0 < endemicI sec34BenchmarkRates 8 := by
    simp only [dfeR_def, dfeS_def, criticalBeta_def, basicReproductionNumber_eq_dfeS,
      endemicI_def, endemicS_def, sec34BenchmarkRates]
    norm_num
  have hdfeSol :
      IsSIRSODESolution sec34BenchmarkRates 8
        (fun _ ↦ dfeS sec34BenchmarkRates) (fun _ ↦ 0) (fun _ ↦ dfeR sec34BenchmarkRates) := by
    refine isSIRSODESolution_const_dfe sec34BenchmarkRates 8 rfl ?_ ?_ <;>
    · dsimp [sec34BenchmarkRates]; norm_num
  have hendSol :
      IsSIRSODESolution sec34BenchmarkRates 8
        (fun _ ↦ endemicS sec34BenchmarkRates 8)
        (fun _ ↦ endemicI sec34BenchmarkRates 8)
        (fun _ ↦ endemicR sec34BenchmarkRates 8) := by
    refine isSIRSODESolution_const_endemic sec34BenchmarkRates 8 rfl ?_ ?_ ?_ ?_ <;>
    · dsimp [sec34BenchmarkRates]; norm_num
  have hfig := indirectContacts_fig1aGraph
  have hne : (indirectContacts fig1aGraph 0 ⟨1, by decide⟩).Nonempty := by
    rw [hfig.1]
    exact Finset.singleton_nonempty _
  have hR0_lt :
      basicReproductionNumber sec34BenchmarkRates (brutalDelete fig1aGraph 0).averageDegree <
        basicReproductionNumber sec34BenchmarkRates
          (heritableDelete fig1aGraph 0 ⟨1, by decide⟩).averageDegree := by
    refine basicReproductionNumber_brutalDelete_lt_heritableDelete sec34BenchmarkRates fig1aGraph
      hne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · dsimp [sec34BenchmarkRates]; norm_num
  have hbc_lt :
      criticalBeta sec34BenchmarkRates
          (heritableDelete fig1aGraph 0 ⟨1, by decide⟩).averageDegree <
        criticalBeta sec34BenchmarkRates (brutalDelete fig1aGraph 0).averageDegree := by
    refine criticalBeta_heritableDelete_lt_brutalDelete sec34BenchmarkRates fig1aGraph
      hne (by rw [hfig.2.2.2.1]; norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · dsimp [sec34BenchmarkRates]; norm_num
  exact ⟨hnum.1, hnum.2.1, hnum.2.2.1, hnum.2.2.2.1, hnum.2.2.2.2.1, hnum.2.2.2.2.2,
    hdfeSol, hendSol, hR0_lt, hbc_lt⟩

end Papers.arxiv_2604_10742
