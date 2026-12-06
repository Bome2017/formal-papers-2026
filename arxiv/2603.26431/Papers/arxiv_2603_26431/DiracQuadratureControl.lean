module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26431.HybridEntropyControl
public import Papers.arxiv_2603_26431.LinearGaussianEntropy

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dirac-Quadrature Optimal Control Objectives and Continuous-Noise Bridge

This module formalizes the continuous-time Dirac-quadrature optimal experimental design objectives
for the instantaneous and Gaussian tilting surrogates, their minimization counterparts, the zero-FIM
reduction of the tilted integrand to the instantaneous integrand, and the exact continuous-noise
quadrature bridge from the hybrid mutual information rate (`arXiv:2603.26431v3`), under standard
Lean axioms.

## Main declarations

1. **Configuration likelihoods and information-gain vs minimization objectives**:
   `diracQuadConfigLikelihood`, `diracQuadConfigLikelihood_pos`,
   `diracQuadConfigLikelihood_const_false`, `log_diracQuadConfigLikelihood_const_false`,
   `surrogateInfoGainRate`, `surrogateMinCostIntegrand`,
   `surrogateMinCostIntegrand_eq_neg_surrogateInfoGainRate`,
   `instDiracQuadIntegrand`, `instDiracQuadObjective`,
   `instDiracQuadMinIntegrand`, `instDiracQuadMinObjective`, `instDiracQuadMinObjective_eq_neg`,
   `tiltDiracQuadIntegrand`, `tiltDiracQuadObjective`,
   `tiltDiracQuadMinIntegrand`, `tiltDiracQuadMinObjective`, `tiltDiracQuadMinObjective_eq_neg`,
   `tiltDiracQuadIntegrand_zero_eq_inst`, `tiltDiracQuadMinIntegrand_zero_eq_inst`.
2. **Continuous-noise quadrature bridge**:
   `hybridMutualInfoRate_diracMixtureMeasure_eq`,
   `densityDiffEntropy_marginal_sub_conditional_diracMixtureMeasure_eq`.

## Source correspondence

* `sections/in_practice.tex`: Section 5.3 (positive Dirac-quadrature information-gain
  approximation `instDiracQuadObjective`; `eq:optimisation_prbl_inst`: instantaneous surrogate
  optimal control problem) and Section 5.4 (`eq:optimisation_prbl_tilt`: Gaussian tilting
  surrogate optimal control problem). Both the literal positive information-gain objectives and
  the sign-repaired minimization objectives (`instDiracQuadMinObjective`,
  `tiltDiracQuadMinObjective`) are provided; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_26431

section DiracQuadratureControl

section Likelihood

variable {N d X Y : Type*} [Fintype N] [Fintype d] [Add Y] [Sub Y]

/-- Predictive likelihood $\mathcal{L}_{k q}^{\eta}$ under a finite Dirac particle mixture with
weights $\mu : N \to \mathbb{R}$ and quadrature node $\xi_q : d \to Y$:
$$\mathcal{L}_{k q}^\eta = \sum_{\ell \in N} \mu_\ell \prod_{j : \eta_j = 1}
p_{\varepsilon_j}\bigl(h_j(x_k) - h_j(x_\ell) + \xi_{q, j}\bigr).$$ -/
def diracQuadConfigLikelihood (μ : N → ℝ) (p_ε : d → Y → ℝ) (h_obs : d → X → Y) (x_p : N → X)
    (ξ_q : d → Y) (η : d → Bool) (k : N) : ℝ :=
  ∑ l : N, μ l * ∏ j : d, if η j then p_ε j (h_obs j (x_p k) - h_obs j (x_p l) + ξ_q j) else 1

/-- Definitional unfolding of `diracQuadConfigLikelihood`. -/
theorem diracQuadConfigLikelihood_def (μ : N → ℝ) (p_ε : d → Y → ℝ) (h_obs : d → X → Y)
    (x_p : N → X) (ξ_q : d → Y) (η : d → Bool) (k : N) :
    diracQuadConfigLikelihood μ p_ε h_obs x_p ξ_q η k =
      ∑ l : N,
        μ l * ∏ j : d,
          if η j then p_ε j (h_obs j (x_p k) - h_obs j (x_p l) + ξ_q j) else 1 := by rfl

/-- Strict positivity of `diracQuadConfigLikelihood` whenever $\mu$ is nonnegative with positive
total mass and every sensor noise density $p_{\varepsilon_j}$ is strictly positive. -/
theorem diracQuadConfigLikelihood_pos {μ : N → ℝ} {p_ε : d → Y → ℝ} (h_obs : d → X → Y)
    (x_p : N → X) (ξ_q : d → Y) (η : d → Bool) (k : N)
    (hμ_nn : ∀ l, 0 ≤ μ l) (hμ_pos : 0 < ∑ l : N, μ l) (hp_pos : ∀ j y, 0 < p_ε j y) :
    0 < diracQuadConfigLikelihood μ p_ε h_obs x_p ξ_q η k := by
  have hex : ∃ l₀ : N, 0 < μ l₀ := by
    by_contra! hle; linarith [Finset.sum_nonpos (s := Finset.univ) fun l _ ↦ hle l]
  obtain ⟨l₀, hl₀⟩ := hex
  have hprod_pos : ∀ l : N,
      0 < ∏ j : d, if η j then p_ε j (h_obs j (x_p k) - h_obs j (x_p l) + ξ_q j) else 1 :=
    fun l ↦ Finset.prod_pos fun j _ ↦ by cases η j; exacts [by simp, by simpa using hp_pos j _]
  rw [diracQuadConfigLikelihood_def]
  exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hμ_nn l) (hprod_pos l).le)
    ⟨l₀, Finset.mem_univ l₀, mul_pos hl₀ (hprod_pos l₀)⟩

/-- On the null configuration $\eta \equiv \mathrm{false}$, `diracQuadConfigLikelihood` reduces to
$\sum_\ell \mu_\ell = 1$. -/
@[simp, grind =]
theorem diracQuadConfigLikelihood_const_false {μ : N → ℝ} (p_ε : d → Y → ℝ) (h_obs : d → X → Y)
    (x_p : N → X) (ξ_q : d → Y) (k : N) (hμ_one : ∑ l : N, μ l = 1) :
    diracQuadConfigLikelihood μ p_ε h_obs x_p ξ_q (fun _ ↦ false) k = 1 := by
  simp [diracQuadConfigLikelihood_def, hμ_one]

/-- Logarithm of `diracQuadConfigLikelihood` vanishes on the null configuration when
$\sum_\ell \mu_\ell = 1$. -/
theorem log_diracQuadConfigLikelihood_const_false {μ : N → ℝ} (p_ε : d → Y → ℝ)
    (h_obs : d → X → Y) (x_p : N → X) (ξ_q : d → Y) (k : N) (hμ_one : ∑ l : N, μ l = 1) :
    Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p ξ_q (fun _ ↦ false) k) = 0 := by
  rw [diracQuadConfigLikelihood_const_false p_ε h_obs x_p ξ_q k hμ_one, Real.log_one]

end Likelihood

section Objectives

variable {N Q d X Y ι_θ : Type*} [Fintype N] [Fintype Q] [Fintype d] [DecidableEq d]
  [Fintype ι_θ] [DecidableEq ι_θ] [Add Y] [Sub Y]

/-- Positive instantaneous Dirac-quadrature information-gain rate (to be maximized):
$$-\left[\sum_{k, q, \eta} \mu_k\, s_q\, \pi_\eta(w)\,\log\mathcal{L}_{k q}^\eta +
\sum_{j \in d} w_j\, H_j\right].$$ -/
def surrogateInfoGainRate (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y) (x_p : N → X) (w : d → ℝ) : ℝ :=
  -(∑ k : N, ∑ q : Q, ∑ η : d → Bool,
      μ k * s_q q * configWeight w η *
        Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k) +
    ∑ j : d, w j * H_ε j)

/-- Definitional unfolding of `surrogateInfoGainRate`. -/
theorem surrogateInfoGainRate_def (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y) (x_p : N → X) (w : d → ℝ) :
    surrogateInfoGainRate μ s_q ξ_q p_ε H_ε h_obs x_p w =
      -(∑ k : N, ∑ q : Q, ∑ η : d → Bool,
          μ k * s_q q * configWeight w η *
            Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k) +
        ∑ j : d, w j * H_ε j) := by rfl

/-- Minimization cost integrand equal to the negated information-gain rate:
$$\sum_{k, q, \eta} \mu_k\, s_q\, \pi_\eta(w)\,\log\mathcal{L}_{k q}^\eta +
\sum_{j \in d} w_j\, H_j.$$ -/
def surrogateMinCostIntegrand (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y) (x_p : N → X) (w : d → ℝ) : ℝ :=
  (∑ k : N, ∑ q : Q, ∑ η : d → Bool,
      μ k * s_q q * configWeight w η *
        Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k)) +
    ∑ j : d, w j * H_ε j

/-- Definitional unfolding of `surrogateMinCostIntegrand`. -/
theorem surrogateMinCostIntegrand_def (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y) (x_p : N → X) (w : d → ℝ) :
    surrogateMinCostIntegrand μ s_q ξ_q p_ε H_ε h_obs x_p w =
      (∑ k : N, ∑ q : Q, ∑ η : d → Bool,
          μ k * s_q q * configWeight w η *
            Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k)) +
        ∑ j : d, w j * H_ε j := by rfl

/-- `surrogateMinCostIntegrand` is the exact negation of `surrogateInfoGainRate`. -/
@[simp, grind =]
theorem surrogateMinCostIntegrand_eq_neg_surrogateInfoGainRate
    (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y) (x_p : N → X) (w : d → ℝ) :
    surrogateMinCostIntegrand μ s_q ξ_q p_ε H_ε h_obs x_p w =
      -surrogateInfoGainRate μ s_q ξ_q p_ε H_ε h_obs x_p w := by
  rw [surrogateMinCostIntegrand_def, surrogateInfoGainRate_def, neg_neg]

/-- `surrogateInfoGainRate` is the exact negation of `surrogateMinCostIntegrand`. -/
theorem surrogateInfoGainRate_eq_neg_surrogateMinCostIntegrand
    (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y) (x_p : N → X) (w : d → ℝ) :
    surrogateInfoGainRate μ s_q ξ_q p_ε H_ε h_obs x_p w =
      -surrogateMinCostIntegrand μ s_q ξ_q p_ε H_ε h_obs x_p w := by
  rw [surrogateInfoGainRate_def, surrogateMinCostIntegrand_def]

/-- Instantaneous surrogate Dirac-quadrature information-gain integrand at time $t$. -/
def instDiracQuadIntegrand (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) : ℝ :=
  surrogateInfoGainRate m s_q ξ_q p_ε H_ε h_obs (fun k ↦ x_p k t) (w t)

/-- Definitional unfolding of `instDiracQuadIntegrand`. -/
theorem instDiracQuadIntegrand_def (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) :
    instDiracQuadIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t =
      surrogateInfoGainRate m s_q ξ_q p_ε H_ε h_obs (fun k ↦ x_p k t) (w t) := by rfl

/-- Instantaneous surrogate Dirac-quadrature minimization integrand at time $t$. -/
def instDiracQuadMinIntegrand (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) : ℝ :=
  surrogateMinCostIntegrand m s_q ξ_q p_ε H_ε h_obs (fun k ↦ x_p k t) (w t)

/-- Definitional unfolding of `instDiracQuadMinIntegrand`. -/
theorem instDiracQuadMinIntegrand_def (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) :
    instDiracQuadMinIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t =
      surrogateMinCostIntegrand m s_q ξ_q p_ε H_ε h_obs (fun k ↦ x_p k t) (w t) := by rfl

@[simp, grind =]
theorem instDiracQuadMinIntegrand_eq_neg (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) :
    instDiracQuadMinIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t =
      -instDiracQuadIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t := by
  simp [instDiracQuadMinIntegrand_def, instDiracQuadIntegrand_def]

/-- Continuous-time Dirac-quadrature information-gain objective $J_{\mathrm{inst}}(w, u)$ on
$[0, T]$. -/
def instDiracQuadObjective (T : ℝ) (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, instDiracQuadIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t

/-- Definitional unfolding of `instDiracQuadObjective`. -/
theorem instDiracQuadObjective_def (T : ℝ) (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) :
    instDiracQuadObjective T m s_q ξ_q p_ε H_ε h_obs x_p w =
      ∫ t in (0 : ℝ)..T, instDiracQuadIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t := by rfl

/-- Repaired minimization objective $-J_{\mathrm{inst}}(w, u)$ on $[0, T]$. -/
def instDiracQuadMinObjective (T : ℝ) (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, instDiracQuadMinIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t

/-- Definitional unfolding of `instDiracQuadMinObjective`. -/
theorem instDiracQuadMinObjective_def (T : ℝ) (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) :
    instDiracQuadMinObjective T m s_q ξ_q p_ε H_ε h_obs x_p w =
      ∫ t in (0 : ℝ)..T, instDiracQuadMinIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t := by rfl

/-- `instDiracQuadMinObjective` equals `-instDiracQuadObjective`. -/
theorem instDiracQuadMinObjective_eq_neg (T : ℝ) (m : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) :
    instDiracQuadMinObjective T m s_q ξ_q p_ε H_ε h_obs x_p w =
      -instDiracQuadObjective T m s_q ξ_q p_ε H_ε h_obs x_p w := by
  rw [instDiracQuadMinObjective_def, instDiracQuadObjective_def]
  simp_rw [instDiracQuadMinIntegrand_eq_neg, intervalIntegral.integral_neg]

/-- Gaussian tilting surrogate Dirac-quadrature information-gain integrand at time $t$. -/
def tiltDiracQuadIntegrand (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) : ℝ :=
  surrogateInfoGainRate (tiltedParticleWeight m θ_p θ_ref (F t)) s_q ξ_q p_ε H_ε h_obs
    (fun k ↦ x_p k t) (w t)

/-- Definitional unfolding of `tiltDiracQuadIntegrand`. -/
theorem tiltDiracQuadIntegrand_def (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) :
    tiltDiracQuadIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t =
      surrogateInfoGainRate (tiltedParticleWeight m θ_p θ_ref (F t)) s_q ξ_q p_ε H_ε h_obs
        (fun k ↦ x_p k t) (w t) := by rfl

/-- Gaussian tilting surrogate Dirac-quadrature minimization integrand at time $t$. -/
def tiltDiracQuadMinIntegrand (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) : ℝ :=
  surrogateMinCostIntegrand (tiltedParticleWeight m θ_p θ_ref (F t)) s_q ξ_q p_ε H_ε h_obs
    (fun k ↦ x_p k t) (w t)

/-- Definitional unfolding of `tiltDiracQuadMinIntegrand`. -/
theorem tiltDiracQuadMinIntegrand_def (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) :
    tiltDiracQuadMinIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t =
      surrogateMinCostIntegrand (tiltedParticleWeight m θ_p θ_ref (F t)) s_q ξ_q p_ε H_ε h_obs
        (fun k ↦ x_p k t) (w t) := by rfl

@[simp, grind =]
theorem tiltDiracQuadMinIntegrand_eq_neg (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) (t : ℝ) :
    tiltDiracQuadMinIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t =
      -tiltDiracQuadIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t := by
  simp [tiltDiracQuadMinIntegrand_def, tiltDiracQuadIntegrand_def]

/-- Continuous-time Dirac-quadrature information-gain objective $J_{\mathrm{tilt}}(w, u)$ on
$[0, T]$. -/
def tiltDiracQuadObjective (T : ℝ) (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, tiltDiracQuadIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t

/-- Definitional unfolding of `tiltDiracQuadObjective`. -/
theorem tiltDiracQuadObjective_def (T : ℝ) (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) :
    tiltDiracQuadObjective T m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w =
      ∫ t in (0 : ℝ)..T,
        tiltDiracQuadIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t := by rfl

/-- Repaired minimization objective $-J_{\mathrm{tilt}}(w, u)$ on $[0, T]$. -/
def tiltDiracQuadMinObjective (T : ℝ) (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, tiltDiracQuadMinIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t

/-- Definitional unfolding of `tiltDiracQuadMinObjective`. -/
theorem tiltDiracQuadMinObjective_def (T : ℝ) (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) :
    tiltDiracQuadMinObjective T m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w =
      ∫ t in (0 : ℝ)..T,
        tiltDiracQuadMinIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t := by rfl

/-- `tiltDiracQuadMinObjective` equals `-tiltDiracQuadObjective`. -/
theorem tiltDiracQuadMinObjective_eq_neg (T : ℝ) (m : N → ℝ) (θ_p : N → EuclideanSpace ℝ ι_θ)
    (θ_ref : EuclideanSpace ℝ ι_θ) (F : ℝ → Matrix ι_θ ι_θ ℝ)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → ℝ → X) (w : ℝ → d → ℝ) :
    tiltDiracQuadMinObjective T m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w =
      -tiltDiracQuadObjective T m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w := by
  rw [tiltDiracQuadMinObjective_def, tiltDiracQuadObjective_def]
  simp_rw [tiltDiracQuadMinIntegrand_eq_neg, intervalIntegral.integral_neg]

/-- At zero accumulated Fisher information ($F(t) = 0$) with normalized prior weights
$\sum_k m_k = 1$, `tiltDiracQuadIntegrand` reduces identically to `instDiracQuadIntegrand`. -/
theorem tiltDiracQuadIntegrand_zero_eq_inst
    {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ) (θ_ref : EuclideanSpace ℝ ι_θ)
    (F : ℝ → Matrix ι_θ ι_θ ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) {t : ℝ}
    (hm₁ : ∑ k : N, m k = 1) (hFt : F t = 0) :
    tiltDiracQuadIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t =
      instDiracQuadIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t := by
  have hμ : tiltedParticleWeight m θ_p θ_ref (F t) = m :=
    funext fun k ↦ by rw [hFt, tiltedParticleWeight_zero θ_p θ_ref hm₁ k]
  rw [tiltDiracQuadIntegrand_def, instDiracQuadIntegrand_def, hμ]

/-- At zero accumulated Fisher information ($F(t) = 0$) with normalized prior weights
$\sum_k m_k = 1$, `tiltDiracQuadMinIntegrand` reduces identically to `instDiracQuadMinIntegrand`. -/
theorem tiltDiracQuadMinIntegrand_zero_eq_inst
    {m : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ) (θ_ref : EuclideanSpace ℝ ι_θ)
    (F : ℝ → Matrix ι_θ ι_θ ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    (p_ε : d → Y → ℝ) (H_ε : d → ℝ) (h_obs : d → X → Y)
    (x_p : N → ℝ → X) (w : ℝ → d → ℝ) {t : ℝ}
    (hm₁ : ∑ k : N, m k = 1) (hFt : F t = 0) :
    tiltDiracQuadMinIntegrand m θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w t =
      instDiracQuadMinIntegrand m s_q ξ_q p_ε H_ε h_obs x_p w t := by
  rw [tiltDiracQuadMinIntegrand_eq_neg, instDiracQuadMinIntegrand_eq_neg,
    tiltDiracQuadIntegrand_zero_eq_inst θ_p θ_ref F s_q ξ_q p_ε H_ε h_obs x_p w hm₁ hFt]

end Objectives

private lemma prod_subtype_eq_prod_ite {d : Type*} [Fintype d] (η : d → Bool)
    (g : {j : d // η j = true} → ℝ) (g_all : d → ℝ)
    (hg : ∀ (j : d) (h : η j = true), g ⟨j, h⟩ = g_all j) :
    (∏ j : {j : d // η j = true}, g j) = ∏ j : d, if η j then g_all j else 1 := by
  classical
  have hrhs : (∏ j : d, if η j then g_all j else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : d ↦ η j = true), g_all j := by
    rw [Finset.prod_filter]
  rw [hrhs]; symm
  exact Finset.prod_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : d // η j = true}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
    (fun j hj ↦ (hg j (Finset.mem_filter.mp hj).2).symm)

private lemma pred_mul_log_pred_diracMixture_eq {N ι_θ d X Y : Type*}
    [Fintype N] [Finite ι_θ] [Fintype d] [AddCommGroup Y]
    {μ : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ) (hμ₀ : ∀ k, 0 ≤ μ k)
    (p_ε : d → Y → ℝ) (h_obs : d → X → Y) (x_traj : EuclideanSpace ℝ ι_θ → X)
    (η : d → Bool) (v : {j : d // η j = true} → Y) :
    let shift : EuclideanSpace ℝ ι_θ → d → Y := fun θ j ↦ h_obs j (x_traj θ)
    let c_k (k : N) : {j : d // η j = true} → Y := fun j ↦ h_obs j.1 (x_traj (θ_p k))
    configPredictiveDensity (diracMixtureMeasure μ θ_p) p_ε shift η v *
      Real.log (configPredictiveDensity (diracMixtureMeasure μ θ_p) p_ε shift η v) =
      ∑ k : N, μ k * ((∏ j : {j : d // η j = true}, p_ε j.1 ((-c_k k + v) j)) *
        Real.log (diracQuadConfigLikelihood μ p_ε h_obs (fun l ↦ x_traj (θ_p l))
          (fun j ↦ if h : η j = true then (-c_k k + v) ⟨j, h⟩ else 0) η k)) := by
  intro shift c_k
  have hpred : configPredictiveDensity (diracMixtureMeasure μ θ_p) p_ε shift η v =
      ∑ k : N, μ k * ∏ j : {j : d // η j = true}, p_ε j.1 (v j - h_obs j.1 (x_traj (θ_p k))) := by
    rw [configPredictiveDensity_def, integral_diracMixtureMeasure_real θ_p hμ₀]
  conv_lhs => rw [hpred]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc]; congr 1
  have hfac : (∏ j : {j : d // η j = true}, p_ε j.1 (v j - h_obs j.1 (x_traj (θ_p k)))) =
      ∏ j : {j : d // η j = true}, p_ε j.1 ((-c_k k + v) j) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [c_k, neg_add_eq_sub]
  rw [hfac]; congr 2
  rw [diracQuadConfigLikelihood_def]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (μ l * ·) ?_
  refine prod_subtype_eq_prod_ite η _ _ fun j hj ↦ ?_
  simp only [hj, ↓reduceDIte, c_k, Pi.add_apply, Pi.neg_apply]; congr 1; abel

/-- **Exact continuous-noise quadrature bridge**: for any finite Dirac mixture
`diracMixtureMeasure μ θ_p` with nonnegative particle weights `μ`, `hybridMutualInfoRate` equals
the negated sum of the active-sensor noise expectation of $\log \mathcal{L}_{k}^\eta(\xi)$ and the
weighted sensor noise entropies, matching `surrogateInfoGainRate` prior to numerical quadrature. -/
theorem hybridMutualInfoRate_diracMixtureMeasure_eq {N ι_θ d X Y : Type*}
    [Fintype N] [Finite ι_θ] [Fintype d] [DecidableEq d]
    [MeasurableSpace Y] [AddCommGroup Y] [MeasurableAdd₂ Y]
    (μ_ref : Measure Y) [SigmaFinite μ_ref] [μ_ref.IsAddLeftInvariant]
    {μ : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ) (hμ₀ : ∀ k, 0 ≤ μ k)
    (p_ε : d → Y → ℝ) (h_obs : d → X → Y) (x_traj : EuclideanSpace ℝ ι_θ → X) (w : d → ℝ)
    (hquad_int : ∀ (k : N) (η : d → Bool),
      Integrable (fun ξ : {j : d // η j = true} → Y ↦
        (∏ j : {j : d // η j = true}, p_ε j.1 (ξ j)) *
          Real.log (diracQuadConfigLikelihood μ p_ε h_obs (fun l ↦ x_traj (θ_p l))
            (fun j ↦ if h : η j = true then ξ ⟨j, h⟩ else 0) η k))
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref)) :
    hybridMutualInfoRate (diracMixtureMeasure μ θ_p) μ_ref p_ε
        (fun θ j ↦ h_obs j (x_traj θ)) w =
      -(∑ k : N, ∑ η : d → Bool,
          μ k * configWeight w η *
            ∫ ξ : {j : d // η j = true} → Y,
              (∏ j : {j : d // η j = true}, p_ε j.1 (ξ j)) *
                Real.log (diracQuadConfigLikelihood μ p_ε h_obs (fun l ↦ x_traj (θ_p l))
                  (fun j ↦ if h : η j = true then ξ ⟨j, h⟩ else 0) η k)
              ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) +
        ∑ j : d, w j * densityDiffEntropy μ_ref (p_ε j)) := by
  let shift : EuclideanSpace ℝ ι_θ → d → Y := fun θ j ↦ h_obs j (x_traj θ)
  have hrate : ∀ η : d → Bool,
      configRateTerm (diracMixtureMeasure μ θ_p) μ_ref p_ε shift η =
        -∑ k : N, μ k *
          ∫ ξ : {j : d // η j = true} → Y,
            (∏ j : {j : d // η j = true}, p_ε j.1 (ξ j)) *
              Real.log (diracQuadConfigLikelihood μ p_ε h_obs (fun l ↦ x_traj (θ_p l))
                (fun j ↦ if h : η j = true then ξ ⟨j, h⟩ else 0) η k)
            ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) := fun η ↦ by
    let c_k (k : N) : {j : d // η j = true} → Y := fun j ↦ h_obs j.1 (x_traj (θ_p k))
    let g_k (k : N) (ξ : {j : d // η j = true} → Y) : ℝ :=
      (∏ j : {j : d // η j = true}, p_ε j.1 (ξ j)) *
        Real.log (diracQuadConfigLikelihood μ p_ε h_obs (fun l ↦ x_traj (θ_p l))
          (fun j ↦ if h : η j = true then ξ ⟨j, h⟩ else 0) η k)
    rw [configRateTerm_def, densityDiffEntropy_def]
    dsimp only [shift]
    simp_rw [pred_mul_log_pred_diracMixture_eq θ_p hμ₀ p_ε h_obs x_traj η]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((hquad_int k η).comp_add_left (-c_k k)).const_mul (μ k)]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, MeasureTheory.integral_add_left_eq_self (g_k k) (-c_k k)]
  rw [hybridMutualInfoRate_def]
  have hsum : (∑ η : d → Bool, configWeight w η * configRateTerm
      (diracMixtureMeasure μ θ_p) μ_ref p_ε shift η) =
      -∑ k : N, ∑ η : d → Bool, μ k * configWeight w η *
        ∫ ξ : {j : d // η j = true} → Y,
          (∏ j : {j : d // η j = true}, p_ε j.1 (ξ j)) *
            Real.log (diracQuadConfigLikelihood μ p_ε h_obs (fun l ↦ x_traj (θ_p l))
              (fun j ↦ if h : η j = true then ξ ⟨j, h⟩ else 0) η k)
          ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) := by
    calc (∑ η : d → Bool, configWeight w η * configRateTerm
            (diracMixtureMeasure μ θ_p) μ_ref p_ε shift η)
        = ∑ η : d → Bool, -∑ k : N, μ k * configWeight w η *
            ∫ ξ : {j : d // η j = true} → Y,
              (∏ j : {j : d // η j = true}, p_ε j.1 (ξ j)) *
                Real.log (diracQuadConfigLikelihood μ p_ε h_obs (fun l ↦ x_traj (θ_p l))
                  (fun j ↦ if h : η j = true then ξ ⟨j, h⟩ else 0) η k)
              ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) := by
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [hrate η, mul_neg, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by rw [Finset.sum_neg_distrib, Finset.sum_comm]
  rw [hsum]; ring

/-- **Full hybrid cemetery mutual-information bridge for a normalized Dirac mixture**: combines
cancellation of $H(\pi(w))$ with `hybridMutualInfoRate_diracMixtureMeasure_eq`. -/
theorem densityDiffEntropy_marginal_sub_conditional_diracMixtureMeasure_eq {N ι_θ d X Y : Type*}
    [Fintype N] [Finite ι_θ] [Fintype d] [DecidableEq d]
    [MeasurableSpace Y] [AddCommGroup Y] [MeasurableAdd₂ Y]
    (μ_ref : Measure Y) [SigmaFinite μ_ref] [μ_ref.IsAddLeftInvariant]
    {μ : N → ℝ} (θ_p : N → EuclideanSpace ℝ ι_θ)
    (hμ₀ : ∀ k, 0 ≤ μ k) (hμ₁ : ∑ k : N, μ k = 1)
    {p_ε : d → Y → ℝ} (h_obs : d → X → Y) (x_traj : EuclideanSpace ℝ ι_θ → X) {w : d → ℝ}
    (hp_int : ∀ j, Integrable (p_ε j) μ_ref)
    (hp_one : ∀ j, ∫ y, p_ε j y ∂μ_ref = 1)
    (hp_log : ∀ j, Integrable (fun y ↦ p_ε j y * Real.log (p_ε j y)) μ_ref)
    (hquad_int : ∀ (k : N) (η : d → Bool),
      Integrable (fun ξ : {j : d // η j = true} → Y ↦
        (∏ j : {j : d // η j = true}, p_ε j.1 (ξ j)) *
          Real.log (diracQuadConfigLikelihood μ p_ε h_obs (fun l ↦ x_traj (θ_p l))
            (fun j ↦ if h : η j = true then ξ ⟨j, h⟩ else 0) η k))
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref)) :
    let q_meas := diracMixtureMeasure μ θ_p
    let shift : EuclideanSpace ℝ ι_θ → d → Y := fun θ j ↦ h_obs j (x_traj θ)
    densityDiffEntropy (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref)
        (fun y ↦ ∫ θ, hybridStageDensity p_ε (shift θ) w y ∂q_meas) -
      ∫ θ, densityDiffEntropy (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref)
        (hybridStageDensity p_ε (shift θ) w) ∂q_meas =
      -(∑ k : N, ∑ η : d → Bool,
          μ k * configWeight w η *
            ∫ ξ : {j : d // η j = true} → Y,
              (∏ j : {j : d // η j = true}, p_ε j.1 (ξ j)) *
                Real.log (diracQuadConfigLikelihood μ p_ε h_obs (fun l ↦ x_traj (θ_p l))
                  (fun j ↦ if h : η j = true then ξ ⟨j, h⟩ else 0) η k)
              ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) +
        ∑ j : d, w j * densityDiffEntropy μ_ref (p_ε j)) := by
  intro q_meas shift
  let _ : IsProbabilityMeasure q_meas := isProbabilityMeasure_diracMixtureMeasure θ_p hμ₀ hμ₁
  have hprod_int (k : N) (η : d → Bool) :
      Integrable (fun v : {j : d // η j = true} → Y ↦
        ∏ j : {j : d // η j = true}, p_ε j.1 (v j - shift (θ_p k) j.1))
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) :=
    Integrable.fintype_prod
      (f := fun (j : {j : d // η j = true}) (y : Y) ↦ p_ε j.1 (y - shift (θ_p k) j.1)) fun j ↦ by
      rw [show (fun y ↦ p_ε j.1 (y - shift (θ_p k) j.1)) =
        fun y ↦ p_ε j.1 (-shift (θ_p k) j.1 + y) from funext fun _ ↦ by simp [neg_add_eq_sub]]
      exact (hp_int j.1).comp_add_left _
  have hmarg_eq (η : d → Bool) :
      configPredictiveDensity q_meas p_ε shift η = fun v ↦
        ∑ k : N, μ k * ∏ j : {j : d // η j = true}, p_ε j.1 (v j - shift (θ_p k) j.1) :=
    funext fun _ ↦ by rw [configPredictiveDensity_def, integral_diracMixtureMeasure_real θ_p hμ₀]
  have hmarg_int (η : d → Bool) :
      Integrable (configPredictiveDensity q_meas p_ε shift η)
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) := by
    rw [hmarg_eq η]; exact integrable_finsetSum Finset.univ fun k _ ↦ (hprod_int k η).const_mul _
  have hmarg_one (η : d → Bool) :
      ∫ v : {j : d // η j = true} → Y, configPredictiveDensity q_meas p_ε shift η v
        ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) = 1 := by
    simp_rw [hmarg_eq η]
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hprod_int k η).const_mul (μ k)]
    have hk_one (k : N) :
        ∫ v : {j : d // η j = true} → Y,
            (∏ j : {j : d // η j = true}, p_ε j.1 (v j - shift (θ_p k) j.1))
            ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) = 1 := by
      let f : {j : d // η j = true} → Y → ℝ := fun j y ↦ p_ε j.1 (y - shift (θ_p k) j.1)
      change (∫ v : {j : d // η j = true} → Y, (∏ j, f j (v j))
        ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref)) = 1
      rw [integral_fintype_prod_eq_prod]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      dsimp only [f]
      rw [show (fun y ↦ p_ε j.1 (y - shift (θ_p k) j.1)) =
        fun y ↦ p_ε j.1 (-shift (θ_p k) j.1 + y) from funext fun _ ↦ by simp [neg_add_eq_sub],
        MeasureTheory.integral_add_left_eq_self (p_ε j.1) _, hp_one j.1]
    simp_rw [integral_const_mul, hk_one, mul_one, hμ₁]
  have hmarg_log (η : d → Bool) :
      Integrable (fun v : {j : d // η j = true} → Y ↦
        configPredictiveDensity q_meas p_ε shift η v *
          Real.log (configPredictiveDensity q_meas p_ε shift η v))
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) := by
    dsimp only [q_meas, shift]
    simp_rw [pred_mul_log_pred_diracMixture_eq θ_p hμ₀ p_ε h_obs x_traj η]
    exact integrable_finsetSum Finset.univ fun k _ ↦
      ((hquad_int k η).comp_add_left
        (-fun j : {j : d // η j = true} ↦ h_obs j.1 (x_traj (θ_p k)))).const_mul (μ k)
  rw [densityDiffEntropy_marginal_sub_conditional_eq q_meas μ_ref shift hp_int hp_one hp_log
    hmarg_int hmarg_one hmarg_log,
    hybridMutualInfoRate_diracMixtureMeasure_eq μ_ref θ_p hμ₀ p_ε h_obs x_traj w hquad_int]

end DiracQuadratureControl

end Papers.arxiv_2603_26431
