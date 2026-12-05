module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06146.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Geometry of the PBE Mean Flow and Challenges with Oblivious Policies

Complete formalization under standard Lean axioms of Sections 2.1 and 2.2 of Prashant Mehta and
Sean Meyn, *Optimistic Training and Convergence of Q-Learning -- Extended Version*
(`arXiv:2602.06146v1`).

## Main declarations

* `Papers.arxiv_2602_06146.pbeBiasVec`,
  `Papers.arxiv_2602_06146.hasFDerivAt_pbeMeanFlow_of_mem_policyContinuityRegion`,
  `Papers.arxiv_2602_06146.pbeMeanFlow_eq_jacobian_sub_bias`,
  `Papers.arxiv_2602_06146.concaveOn_pbeMeanFlow_coord`: piecewise-linear structure,
  Fréchet differentiability on the region of policy continuity, and coordinatewise concavity
  of the oblivious PBE mean-flow vector field on finite state-action spaces.
* `Papers.arxiv_2602_06146.phiPlus`, `Papers.arxiv_2602_06146.phiMinus`,
  `Papers.arxiv_2602_06146.oblivious1DR`, `Papers.arxiv_2602_06146.oblivious1DRPlus`,
  `Papers.arxiv_2602_06146.oblivious1DRMinus`,
  `Papers.arxiv_2602_06146.oblivious1DMeanFlow`,
  `Papers.arxiv_2602_06146.oblivious1DRPlus_le_oblivious1DRMinus`,
  `Papers.arxiv_2602_06146.oblivious1DRPlus_le_oblivious1DR`,
  `Papers.arxiv_2602_06146.oblivious1DMeanFlow_eq_piecewise`: one-dimensional continuous-state
  binary-action oblivious Q-learning mean-flow model and exact two-ray piecewise-linear formula.
* `Papers.arxiv_2602_06146.prop_Qprobs_oblivious_case1`,
  `Papers.arxiv_2602_06146.prop_Qprobs_oblivious_case2_repaired`,
  `Papers.arxiv_2602_06146.prop_Qprobs_oblivious_case3_repaired`: trichotomy of equilibria
  and ODE stability/divergence for one-dimensional oblivious Q-learning.
* `Papers.arxiv_2602_06146.erratum_Qprobs_oblivious_case2_counterexample`,
  `Papers.arxiv_2602_06146.erratum_Qprobs_oblivious_case3_counterexample`: explicit real-carrier
  Gaussian-state Markov-kernel counterexamples to the swapped sign conditions printed in Cases 2
  and 3 of Proposition `t:Qprobs_Oblivious` in `arXiv:2602.06146v1`.
* `Papers.arxiv_2602_06146.ar1StationaryVar`, `Papers.arxiv_2602_06146.ar1StationaryLaw`,
  `Papers.arxiv_2602_06146.hasLaw_ar1_step`, `Papers.arxiv_2602_06146.ar1StateKernel`,
  `Papers.arxiv_2602_06146.invariant_ar1StateKernel`,
  `Papers.arxiv_2602_06146.ar1ObliviousKernel`,
  `Papers.arxiv_2602_06146.invariant_ar1ObliviousKernel`,
  `Papers.arxiv_2602_06146.ar1Feature`, `Papers.arxiv_2602_06146.ar1Cost`,
  `Papers.arxiv_2602_06146.integrable_ar1Feature_mul_ar1Cost`: stationary Gaussian AR(1) law,
  kernel invariance, logistic basis, and quadratic cost integrability for the scalar
  linear-Gaussian example.

## Source correspondence

Corresponds to Section 2.1 (Lemma `t:Aoblivious`, equations `\eqref{e:Aoblivious}` and
`\eqref{e:barfQ_pwlinear}`) and Section 2.2 (equations `\eqref{e:1dfee-theta}`,
`\eqref{e:AsimpleOblivious}`, Proposition `t:Qprobs_Oblivious`, and the Gaussian AR(1) example
`\eqref{e:linEx}`) of `WhyQ_Feb5_arxiv.tex` (`arXiv:2602.06146v1`).

## Formalization Notes

In `arXiv:2602.06146v1`, Cases 2 and 3 of Proposition `t:Qprobs_Oblivious` interchange the sign
of $\mathbb{E}_\varpi[\psi(Z_k) c(Z_k)]$ (reflecting the sign convention $b =
-\mathbb{E}_\varpi[\psi(Z_k) c(Z_k)]$ in `\eqref{e:barfQ_pwlinear}` versus $\bar{f}(0) =
+\mathbb{E}_\varpi[\psi(Z_k) c(Z_k)]$). Both repaired cases and explicit counterexamples to the
literal printed sign conditions are proved here; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2602_06146

/-! ### 1. Finite-Space Oblivious Mean-Flow Geometry (Section 2.1, Lemma `t:Aoblivious`) -/

section FiniteOblivious

variable {S A : Type*} {d : ℕ}

/-- Projected Bellman equation bias vector
$b = -\mathbb{E}_\varpi[\psi(Z) c(Z)] = -\sum_{z=(x,u)} \varpi(z) c(x, u) \psi(z)$
associated with a steady-state state-action distribution $\varpi$. -/
noncomputable def pbeBiasVec [Fintype S] [Fintype A]
    (c : S → A → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ϖ : S × A → ℝ) : EuclideanSpace ℝ (Fin d) :=
  -(∑ z : S × A, (ϖ z * c z.1 z.2) • ψ z)

/-- Definitional formula for `pbeBiasVec`. -/
lemma pbeBiasVec_def [Fintype S] [Fintype A]
    (c : S → A → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ϖ : S × A → ℝ) :
    pbeBiasVec c ψ ϖ = -(∑ z : S × A, (ϖ z * c z.1 z.2) • ψ z) :=
  rfl

/-- Coordinatewise evaluation of `pbeBiasVec`. -/
@[simp]
lemma pbeBiasVec_apply [Fintype S] [Fintype A]
    (c : S → A → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ϖ : S × A → ℝ) (i : Fin d) :
    pbeBiasVec c ψ ϖ i = -∑ z : S × A, ϖ z * c z.1 z.2 * ψ z i := by
  simp [pbeBiasVec_def, mul_assoc]

private lemma pbeMeanFlow_coord_apply [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pbeMeanFlow P c γ ψ ϖ θ i =
      ∑ z : S × A, ϖ z * bellmanResidual P c γ ψ θ z.1 z.2 * ψ z i := by
  simp [pbeMeanFlow_def, mul_assoc]

/-- Piecewise-linear representation of the oblivious PBE mean flow: for every parameter
$\theta \in \mathbb{R}^d$ and any $Q^\theta$-greedy policy $\phi$,
$\bar{f}(\theta) = A_\phi \theta - b$. -/
theorem pbeMeanFlow_eq_jacobian_sub_bias [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) {φ : S → A} (hφ : IsGreedyPolicy ψ θ φ) :
    pbeMeanFlow P c γ ψ ϖ θ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ φ) θ - pbeBiasVec c ψ ϖ := by
  ext i
  have hlin (x : S) (u : A) :
      linearQ ψ θ x u = ∑ j : Fin d, ψ (x, u) j * θ.ofLp j := by
    rw [linearQ_def, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hmin (x' : S) :
      minQ ψ θ x' = ∑ j : Fin d, ψ (x', φ x') j * θ.ofLp j := by
    rw [← hφ x', hlin]
  rw [pbeMeanFlow_coord_apply, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct, pbeBiasVec_apply]
  simp only [pbePolicyJacobian_apply, bellmanResidual_def, hlin, hmin]
  have hjac :
      (∑ j : Fin d,
          (-∑ z : S × A, ϖ z * ψ z i *
              (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j)) * θ.ofLp j) =
        ∑ z : S × A, ϖ z *
          (-(∑ j : Fin d, ψ (z.1, z.2) j * θ.ofLp j) +
            γ * ∑ x' : S, P z.1 z.2 x' * ∑ j : Fin d, ψ (x', φ x') j * θ.ofLp j) *
          ψ z i := by
    simp_rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h1 :
        ∑ j : Fin d,
            -(ϖ z * ψ z i *
                (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j) * θ.ofLp j) =
          -(ϖ z * ψ z i *
              ((∑ j : Fin d, ψ z j * θ.ofLp j) -
                γ * ∑ j : Fin d, (∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j) * θ.ofLp j)) := by
      have h2 :
          ∑ j : Fin d,
              -(ϖ z * ψ z i *
                  (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j) * θ.ofLp j) =
            -(ϖ z * ψ z i *
                ∑ j : Fin d,
                  (ψ z j * θ.ofLp j -
                    γ * ((∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j) * θ.ofLp j))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1]
    have hswap :
        ∑ j : Fin d, (∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j) * θ.ofLp j =
          ∑ x' : S, P z.1 z.2 x' * ∑ j : Fin d, ψ (x', φ x') j * θ.ofLp j := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ ↦ by rw [← Finset.mul_sum]
    rw [hswap, Prod.mk.eta, Finset.sum_neg_distrib]
    ring
  rw [hjac, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- Fréchet differentiability of the oblivious PBE mean flow on the region of policy continuity:
at any $\theta \in \mathcal{C}^\Theta$ with $Q^\theta$-greedy policy $\phi$, $\bar{f}$ has
Fréchet derivative $A_\phi$. -/
theorem hasFDerivAt_pbeMeanFlow_of_mem_policyContinuityRegion
    [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ policyContinuityRegion ψ)
    {φ : S → A} (hφ : IsGreedyPolicy ψ θ φ) :
    HasFDerivAt (pbeMeanFlow P c γ ψ ϖ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ φ)) θ := by
  obtain ⟨r, hr, Δ, hΔ, hgap⟩ :=
    exists_ball_strict_gap_of_mem_policyContinuityRegion hθ hφ
  set L := Matrix.toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ φ)
  have haff : HasFDerivAt (fun θ' ↦ L θ' - pbeBiasVec c ψ ϖ) L θ :=
    L.hasFDerivAt.sub_const (pbeBiasVec c ψ ϖ)
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds θ hr] with θ' hθ'
  have hφ' : IsGreedyPolicy ψ θ' φ := by
    rw [isGreedyPolicy_iff_le]
    intro x u
    by_cases hu : u = φ x
    · subst hu; exact le_rfl
    · have hle := hgap θ' (Metric.ball_subset_closedBall hθ') x u hu
      linarith
  exact pbeMeanFlow_eq_jacobian_sub_bias P c γ ψ ϖ θ' hφ'

/-- Coordinatewise concavity of the oblivious PBE mean flow: when the MDP transition kernel $P$,
discount $\gamma$, steady-state weights $\varpi$, and feature coordinates $\psi$ are nonnegative,
each coordinate $\theta \mapsto \bar{f}_i(\theta)$ is concave on $\mathbb{R}^d$. -/
theorem concaveOn_pbeMeanFlow_coord [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ψ : S × A → EuclideanSpace ℝ (Fin d)}
    {ϖ : S × A → ℝ} (hϖ : ∀ z, 0 ≤ ϖ z)
    (hψ : ∀ z i, 0 ≤ ψ z i) (i : Fin d) :
    ConcaveOn ℝ Set.univ (fun θ ↦ pbeMeanFlow P c γ ψ ϖ θ i) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hminQ_conc (x' : S) :
      a * minQ ψ θ₁ x' + b * minQ ψ θ₂ x' ≤ minQ ψ (a • θ₁ + b • θ₂) x' := by
    rw [le_minQ_iff]
    intro u'
    rw [linearQ_add, linearQ_smul, linearQ_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (minQ_le ψ θ₁ x' u') ha)
      (mul_le_mul_of_nonneg_left (minQ_le ψ θ₂ x' u') hb)
  have hres_conc (x : S) (u : A) :
      a * bellmanResidual P c γ ψ θ₁ x u + b * bellmanResidual P c γ ψ θ₂ x u ≤
        bellmanResidual P c γ ψ (a • θ₁ + b • θ₂) x u := by
    simp only [bellmanResidual_def, linearQ_add, linearQ_smul]
    have hsum :
        a * (∑ x' : S, P x u x' * minQ ψ θ₁ x') +
          b * (∑ x' : S, P x u x' * minQ ψ θ₂ x') ≤
          ∑ x' : S, P x u x' * minQ ψ (a • θ₁ + b • θ₂) x' := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x' _ ↦ ?_
      calc a * (P x u x' * minQ ψ θ₁ x') + b * (P x u x' * minQ ψ θ₂ x')
          = P x u x' * (a * minQ ψ θ₁ x' + b * minQ ψ θ₂ x') := by ring
        _ ≤ P x u x' * minQ ψ (a • θ₁ + b • θ₂) x' :=
            mul_le_mul_of_nonneg_left (hminQ_conc x') (hP.nonneg x u x')
    have hc_eq : a * c x u + b * c x u = c x u := by
      calc a * c x u + b * c x u = (a + b) * c x u := by ring
        _ = c x u := by rw [hab, one_mul]
    have hγsum :
        γ * (a * (∑ x' : S, P x u x' * minQ ψ θ₁ x') +
            b * (∑ x' : S, P x u x' * minQ ψ θ₂ x')) ≤
          γ * ∑ x' : S, P x u x' * minQ ψ (a • θ₁ + b • θ₂) x' :=
      mul_le_mul_of_nonneg_left hsum hγ
    linarith
  simp only [smul_eq_mul, pbeMeanFlow_coord_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hwz : 0 ≤ ϖ z * ψ z i := mul_nonneg (hϖ z) (hψ z i)
  calc a * (ϖ z * bellmanResidual P c γ ψ θ₁ z.1 z.2 * ψ z i) +
        b * (ϖ z * bellmanResidual P c γ ψ θ₂ z.1 z.2 * ψ z i)
      = (ϖ z * ψ z i) *
          (a * bellmanResidual P c γ ψ θ₁ z.1 z.2 +
            b * bellmanResidual P c γ ψ θ₂ z.1 z.2) := by ring
    _ ≤ (ϖ z * ψ z i) * bellmanResidual P c γ ψ (a • θ₁ + b • θ₂) z.1 z.2 :=
        mul_le_mul_of_nonneg_left (hres_conc z.1 z.2) hwz
    _ = ϖ z * bellmanResidual P c γ ψ (a • θ₁ + b • θ₂) z.1 z.2 * ψ z i := by ring

end FiniteOblivious

/-! ### 2. One-Dimensional Continuous-State Oblivious Q-Learning (Section 2.2) -/

section ContinuousOblivious1D

/-- Positive-ray greedy policy $\phi^\oplus(x) = \mathbf{1}\{\psi_0(x) \ge \psi_1(x)\}$ on
$\mathbb{R}$ with binary actions $\mathrm{Fin}\;2$. -/
noncomputable def phiPlus (ψ : ℝ × Fin 2 → ℝ) (x : ℝ) : Fin 2 :=
  if ψ (x, 1) ≤ ψ (x, 0) then 1 else 0

/-- Definitional formula for `phiPlus`. -/
lemma phiPlus_def (ψ : ℝ × Fin 2 → ℝ) (x : ℝ) :
    phiPlus ψ x = if ψ (x, 1) ≤ ψ (x, 0) then 1 else 0 :=
  rfl

/-- Negative-ray greedy policy $\phi^\ominus(x) = \mathbf{1}\{\psi_0(x) \le \psi_1(x)\}$ on
$\mathbb{R}$ with binary actions $\mathrm{Fin}\;2$. -/
noncomputable def phiMinus (ψ : ℝ × Fin 2 → ℝ) (x : ℝ) : Fin 2 :=
  if ψ (x, 0) ≤ ψ (x, 1) then 1 else 0

/-- Definitional formula for `phiMinus`. -/
lemma phiMinus_def (ψ : ℝ × Fin 2 → ℝ) (x : ℝ) :
    phiMinus ψ x = if ψ (x, 0) ≤ ψ (x, 1) then 1 else 0 :=
  rfl

/-- Evaluating $\psi$ at $\phi^\oplus(x)$ yields $\min(\psi_0(x), \psi_1(x))$. -/
lemma psi_phiPlus_eq_min (ψ : ℝ × Fin 2 → ℝ) (x : ℝ) :
    ψ (x, phiPlus ψ x) = min (ψ (x, 0)) (ψ (x, 1)) := by
  rw [phiPlus_def]
  split_ifs with h
  · exact (min_eq_right h).symm
  · exact (min_eq_left (le_of_not_ge h)).symm

/-- Evaluating $\psi$ at $\phi^\ominus(x)$ yields $\max(\psi_0(x), \psi_1(x))$. -/
lemma psi_phiMinus_eq_max (ψ : ℝ × Fin 2 → ℝ) (x : ℝ) :
    ψ (x, phiMinus ψ x) = max (ψ (x, 0)) (ψ (x, 1)) := by
  rw [phiMinus_def]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

/-- Pointwise comparison $\psi(x, \phi^\oplus(x)) \le \psi(x, u)$ for every
$u \in \mathrm{Fin}\;2$. -/
lemma psi_phiPlus_le (ψ : ℝ × Fin 2 → ℝ) (x : ℝ) (u : Fin 2) :
    ψ (x, phiPlus ψ x) ≤ ψ (x, u) := by
  rw [psi_phiPlus_eq_min ψ x]
  fin_cases u
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Feature second moment $R = \mathbb{E}_\varpi[\psi(Z)^2]$ under a state-action measure
$\varpi$ on $\mathbb{R} \times \mathrm{Fin}\;2$. -/
noncomputable def oblivious1DR (ϖ : Measure (ℝ × Fin 2)) (ψ : ℝ × Fin 2 → ℝ) : ℝ :=
  ∫ z, (ψ z) ^ 2 ∂ϖ

/-- Definitional formula for `oblivious1DR`. -/
lemma oblivious1DR_def (ϖ : Measure (ℝ × Fin 2)) (ψ : ℝ × Fin 2 → ℝ) :
    oblivious1DR ϖ ψ = ∫ z, (ψ z) ^ 2 ∂ϖ :=
  rfl

/-- Positive-ray lag-one correlation
$R_{1,\oplus} = \mathbb{E}_\varpi[\psi(Z_k) \psi(X_{k+1}, \phi^\oplus(X_{k+1}))]$ under the
stationary one-step transition law $\varpi \otimes_m \kappa$. -/
noncomputable def oblivious1DRPlus (ϖ : Measure (ℝ × Fin 2))
    (κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)) (ψ : ℝ × Fin 2 → ℝ) : ℝ :=
  ∫ p, ψ p.1 * ψ (p.2.1, phiPlus ψ p.2.1) ∂(ϖ ⊗ₘ κ)

/-- Definitional formula for `oblivious1DRPlus`. -/
lemma oblivious1DRPlus_def (ϖ : Measure (ℝ × Fin 2))
    (κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)) (ψ : ℝ × Fin 2 → ℝ) :
    oblivious1DRPlus ϖ κ ψ = ∫ p, ψ p.1 * ψ (p.2.1, phiPlus ψ p.2.1) ∂(ϖ ⊗ₘ κ) :=
  rfl

/-- Negative-ray lag-one correlation
$R_{1,\ominus} = \mathbb{E}_\varpi[\psi(Z_k) \psi(X_{k+1}, \phi^\ominus(X_{k+1}))]$ under the
stationary one-step transition law $\varpi \otimes_m \kappa$. -/
noncomputable def oblivious1DRMinus (ϖ : Measure (ℝ × Fin 2))
    (κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)) (ψ : ℝ × Fin 2 → ℝ) : ℝ :=
  ∫ p, ψ p.1 * ψ (p.2.1, phiMinus ψ p.2.1) ∂(ϖ ⊗ₘ κ)

/-- Definitional formula for `oblivious1DRMinus`. -/
lemma oblivious1DRMinus_def (ϖ : Measure (ℝ × Fin 2))
    (κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)) (ψ : ℝ × Fin 2 → ℝ) :
    oblivious1DRMinus ϖ κ ψ = ∫ p, ψ p.1 * ψ (p.2.1, phiMinus ψ p.2.1) ∂(ϖ ⊗ₘ κ) :=
  rfl

/-- One-dimensional oblivious Q-learning mean-flow scalar field
$\bar{f}(\theta) = \mathbb{E}_\varpi[\psi(Z_k)(-\theta \psi(Z_k) + c(Z_k) + \gamma
\min_{u' \in \{0,1\}} \theta \psi(X_{k+1}, u'))]$. -/
noncomputable def oblivious1DMeanFlow (ϖ : Measure (ℝ × Fin 2))
    (κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)) (c : ℝ × Fin 2 → ℝ) (γ : ℝ)
    (ψ : ℝ × Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  ∫ p, ψ p.1 * (-θ * ψ p.1 + c p.1 + γ * min (θ * ψ (p.2.1, 0)) (θ * ψ (p.2.1, 1)))
    ∂(ϖ ⊗ₘ κ)

/-- Definitional formula for `oblivious1DMeanFlow`. -/
lemma oblivious1DMeanFlow_def (ϖ : Measure (ℝ × Fin 2))
    (κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)) (c : ℝ × Fin 2 → ℝ) (γ : ℝ)
    (ψ : ℝ × Fin 2 → ℝ) (θ : ℝ) :
    oblivious1DMeanFlow ϖ κ c γ ψ θ =
      ∫ p, ψ p.1 * (-θ * ψ p.1 + c p.1 + γ * min (θ * ψ (p.2.1, 0)) (θ * ψ (p.2.1, 1)))
        ∂(ϖ ⊗ₘ κ) :=
  rfl

private lemma continuous_of_continuous_coord {ψ : ℝ × Fin 2 → ℝ}
    (hψ_cont : ∀ u : Fin 2, Continuous (fun x ↦ ψ (x, u))) :
    Continuous ψ :=
  continuous_prod_of_discrete_right.mpr hψ_cont

private lemma integrable_bounded_of_continuous {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hB : ∀ a, |f a| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using hB a)

private lemma integrable_psi_sq {ϖ : Measure (ℝ × Fin 2)} [IsFiniteMeasure ϖ]
    {ψ : ℝ × Fin 2 → ℝ} (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M) :
    Integrable (fun z ↦ (ψ z) ^ 2) ϖ := by
  obtain ⟨M, hM⟩ := hψ_bdd
  refine integrable_bounded_of_continuous ϖ
    (((continuous_of_continuous_coord hψ_cont).pow 2).measurable) (B := M ^ 2) fun z ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hψ_nonneg z) (hM z) 2

private lemma integrable_compProd_psi_phiPlus (ϖ : Measure (ℝ × Fin 2))
    [IsProbabilityMeasure ϖ] (κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)) [IsMarkovKernel κ]
    {ψ : ℝ × Fin 2 → ℝ} (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M) :
    Integrable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      ψ p.1 * ψ (p.2.1, phiPlus ψ p.2.1)) (ϖ ⊗ₘ κ) := by
  obtain ⟨M, hM⟩ := hψ_bdd
  have hM0 : 0 ≤ M := le_trans (hψ_nonneg (0, 0)) (hM (0, 0))
  have hmeas1 : Measurable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ ψ p.1) :=
    (continuous_of_continuous_coord hψ_cont).measurable.comp measurable_fst
  have hmeas2 : Measurable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      ψ (p.2.1, phiPlus ψ p.2.1)) := by
    simp_rw [psi_phiPlus_eq_min ψ]
    exact (((hψ_cont 0).min (hψ_cont 1)).measurable).comp (measurable_fst.comp measurable_snd)
  refine integrable_bounded_of_continuous (ϖ ⊗ₘ κ) (hmeas1.mul hmeas2) (B := M * M) fun p ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (hψ_nonneg p.1) (hψ_nonneg _))]
  exact mul_le_mul (hM p.1) (hM (p.2.1, phiPlus ψ p.2.1)) (hψ_nonneg _) hM0

private lemma integrable_compProd_psi_phiMinus (ϖ : Measure (ℝ × Fin 2))
    [IsProbabilityMeasure ϖ] (κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)) [IsMarkovKernel κ]
    {ψ : ℝ × Fin 2 → ℝ} (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M) :
    Integrable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      ψ p.1 * ψ (p.2.1, phiMinus ψ p.2.1)) (ϖ ⊗ₘ κ) := by
  obtain ⟨M, hM⟩ := hψ_bdd
  have hM0 : 0 ≤ M := le_trans (hψ_nonneg (0, 0)) (hM (0, 0))
  have hmeas1 : Measurable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ ψ p.1) :=
    (continuous_of_continuous_coord hψ_cont).measurable.comp measurable_fst
  have hmeas2 : Measurable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      ψ (p.2.1, phiMinus ψ p.2.1)) := by
    simp_rw [psi_phiMinus_eq_max ψ]
    exact (((hψ_cont 0).max (hψ_cont 1)).measurable).comp (measurable_fst.comp measurable_snd)
  refine integrable_bounded_of_continuous (ϖ ⊗ₘ κ) (hmeas1.mul hmeas2) (B := M * M) fun p ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (hψ_nonneg p.1) (hψ_nonneg _))]
  exact mul_le_mul (hM p.1) (hM (p.2.1, phiMinus ψ p.2.1)) (hψ_nonneg _) hM0

private lemma integral_fst_compProd_eq {ϖ : Measure (ℝ × Fin 2)} [IsProbabilityMeasure ϖ]
    {κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)} [IsMarkovKernel κ]
    {g : ℝ × Fin 2 → ℝ} (hg : Integrable g ϖ) :
    Integrable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ g p.1) (ϖ ⊗ₘ κ) ∧
      ∫ p, g p.1 ∂(ϖ ⊗ₘ κ) = ∫ z, g z ∂ϖ := by
  have hfst : (ϖ ⊗ₘ κ).map Prod.fst = ϖ := Measure.fst_compProd ϖ κ
  have haesm : AEStronglyMeasurable g ((ϖ ⊗ₘ κ).map Prod.fst) := by
    rw [hfst]; exact hg.aestronglyMeasurable
  have hint : Integrable (g ∘ Prod.fst) (ϖ ⊗ₘ κ) :=
    (integrable_map_measure haesm measurable_fst.aemeasurable).mp (by rwa [hfst])
  refine ⟨hint, ?_⟩
  have heq := integral_map measurable_fst.aemeasurable haesm
  rw [hfst] at heq
  exact heq.symm

private lemma integral_snd_compProd_eq_of_invariant {ϖ : Measure (ℝ × Fin 2)}
    [IsProbabilityMeasure ϖ] {κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)} [IsMarkovKernel κ]
    (hInv : κ.Invariant ϖ) {g : ℝ × Fin 2 → ℝ} (hg : Integrable g ϖ) :
    Integrable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ g p.2) (ϖ ⊗ₘ κ) ∧
      ∫ p, g p.2 ∂(ϖ ⊗ₘ κ) = ∫ z, g z ∂ϖ := by
  have hsnd : (ϖ ⊗ₘ κ).map Prod.snd = ϖ := by
    change (ϖ ⊗ₘ κ).snd = ϖ
    rw [Measure.snd_compProd, hInv.def]
  have haesm : AEStronglyMeasurable g ((ϖ ⊗ₘ κ).map Prod.snd) := by
    rw [hsnd]; exact hg.aestronglyMeasurable
  have hint : Integrable (g ∘ Prod.snd) (ϖ ⊗ₘ κ) :=
    (integrable_map_measure haesm measurable_snd.aemeasurable).mp (by rwa [hsnd])
  refine ⟨hint, ?_⟩
  have heq := integral_map measurable_snd.aemeasurable haesm
  rw [hsnd] at heq
  exact heq.symm

/-- Nonnegativity of `oblivious1DR`. -/
lemma oblivious1DR_nonneg (ϖ : Measure (ℝ × Fin 2)) (ψ : ℝ × Fin 2 → ℝ) :
    0 ≤ oblivious1DR ϖ ψ :=
  integral_nonneg fun z ↦ sq_nonneg (ψ z)

/-- Ordering of the lag-one correlations: $R_{1,\oplus} \le R_{1,\ominus}$. -/
theorem oblivious1DRPlus_le_oblivious1DRMinus {ϖ : Measure (ℝ × Fin 2)}
    [IsProbabilityMeasure ϖ] {κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)} [IsMarkovKernel κ]
    {ψ : ℝ × Fin 2 → ℝ} (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M) :
    oblivious1DRPlus ϖ κ ψ ≤ oblivious1DRMinus ϖ κ ψ := by
  refine integral_mono
    (integrable_compProd_psi_phiPlus ϖ κ hψ_cont hψ_nonneg hψ_bdd)
    (integrable_compProd_psi_phiMinus ϖ κ hψ_cont hψ_nonneg hψ_bdd)
    fun p ↦ mul_le_mul_of_nonneg_left ?_ (hψ_nonneg p.1)
  rw [psi_phiPlus_eq_min ψ p.2.1, psi_phiMinus_eq_max ψ p.2.1]
  exact min_le_max

/-- Stationary Cauchy--Schwarz bound $R_{1,\oplus} \le R$: under a $\kappa$-invariant probability
measure $\varpi$, the positive-ray lag-one correlation never exceeds the second moment $R$. -/
theorem oblivious1DRPlus_le_oblivious1DR {ϖ : Measure (ℝ × Fin 2)}
    [IsProbabilityMeasure ϖ] {κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)} [IsMarkovKernel κ]
    (hInv : κ.Invariant ϖ) {ψ : ℝ × Fin 2 → ℝ}
    (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M) :
    oblivious1DRPlus ϖ κ ψ ≤ oblivious1DR ϖ ψ := by
  have hsq := integrable_psi_sq (ϖ := ϖ) hψ_cont hψ_nonneg hψ_bdd
  obtain ⟨hint1, heq1⟩ := integral_fst_compProd_eq (κ := κ) hsq
  obtain ⟨hint2, heq2⟩ := integral_snd_compProd_eq_of_invariant hInv hsq
  have hdom : Integrable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      ((ψ p.1) ^ 2 + (ψ p.2) ^ 2) / 2) (ϖ ⊗ₘ κ) :=
    (hint1.add hint2).div_const 2
  have hmono : oblivious1DRPlus ϖ κ ψ ≤
      ∫ p, ((ψ p.1) ^ 2 + (ψ p.2) ^ 2) / 2 ∂(ϖ ⊗ₘ κ) := by
    refine integral_mono (integrable_compProd_psi_phiPlus ϖ κ hψ_cont hψ_nonneg hψ_bdd) hdom
      fun p ↦ ?_
    have hle : ψ (p.2.1, phiPlus ψ p.2.1) ≤ ψ p.2 := psi_phiPlus_le ψ p.2.1 p.2.2
    have hmul : ψ p.1 * ψ (p.2.1, phiPlus ψ p.2.1) ≤ ψ p.1 * ψ p.2 :=
      mul_le_mul_of_nonneg_left hle (hψ_nonneg p.1)
    have hamgm : ψ p.1 * ψ p.2 ≤ ((ψ p.1) ^ 2 + (ψ p.2) ^ 2) / 2 := by
      nlinarith [sq_nonneg (ψ p.1 - ψ p.2)]
    exact le_trans hmul hamgm
  have hrhs : ∫ p, ((ψ p.1) ^ 2 + (ψ p.2) ^ 2) / 2 ∂(ϖ ⊗ₘ κ) = oblivious1DR ϖ ψ := by
    rw [integral_div, integral_add hint1 hint2, heq1, heq2, oblivious1DR_def]
    ring
  linarith

/-- Exact piecewise-linear formula for the one-dimensional oblivious mean flow:
$\bar{f}(\theta) = (-R + \gamma R_{1,\oplus}) \theta + \beta$ for $\theta \ge 0$ and
$\bar{f}(\theta) = (-R + \gamma R_{1,\ominus}) \theta + \beta$ for $\theta < 0$, where
$\beta = \int \psi(z) c(z) \, d\varpi(z)$. -/
theorem oblivious1DMeanFlow_eq_piecewise {ϖ : Measure (ℝ × Fin 2)}
    [IsProbabilityMeasure ϖ] {κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)} [IsMarkovKernel κ]
    (c : ℝ × Fin 2 → ℝ) (γ : ℝ) {ψ : ℝ × Fin 2 → ℝ}
    (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M)
    (hc : Integrable (fun z ↦ ψ z * c z) ϖ) (θ : ℝ) :
    oblivious1DMeanFlow ϖ κ c γ ψ θ =
      if 0 ≤ θ then
        (-oblivious1DR ϖ ψ + γ * oblivious1DRPlus ϖ κ ψ) * θ + ∫ z, ψ z * c z ∂ϖ
      else
        (-oblivious1DR ϖ ψ + γ * oblivious1DRMinus ϖ κ ψ) * θ + ∫ z, ψ z * c z ∂ϖ := by
  obtain ⟨hint_sq, heq_sq⟩ :=
    integral_fst_compProd_eq (κ := κ) (integrable_psi_sq (ϖ := ϖ) hψ_cont hψ_nonneg hψ_bdd)
  obtain ⟨hint_c, heq_c⟩ := integral_fst_compProd_eq (κ := κ) hc
  have h12 : Integrable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      -θ * (ψ p.1) ^ 2 + ψ p.1 * c p.1) (ϖ ⊗ₘ κ) :=
    (hint_sq.const_mul (-θ)).add hint_c
  split_ifs with hθ
  · have hpt (p : (ℝ × Fin 2) × (ℝ × Fin 2)) :
        ψ p.1 * (-θ * ψ p.1 + c p.1 + γ * min (θ * ψ (p.2.1, 0)) (θ * ψ (p.2.1, 1))) =
          (-θ * (ψ p.1) ^ 2 + ψ p.1 * c p.1) +
            (γ * θ) * (ψ p.1 * ψ (p.2.1, phiPlus ψ p.2.1)) := by
      rw [← mul_min_of_nonneg _ _ hθ, ← psi_phiPlus_eq_min ψ p.2.1]
      ring
    have h3 : Integrable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
        (γ * θ) * (ψ p.1 * ψ (p.2.1, phiPlus ψ p.2.1))) (ϖ ⊗ₘ κ) :=
      (integrable_compProd_psi_phiPlus ϖ κ hψ_cont hψ_nonneg hψ_bdd).const_mul (γ * θ)
    rw [oblivious1DMeanFlow_def]
    simp_rw [hpt]
    rw [integral_add h12 h3, integral_add (hint_sq.const_mul (-θ)) hint_c, integral_const_mul,
      integral_const_mul, heq_sq, heq_c, ← oblivious1DR_def, ← oblivious1DRPlus_def]
    ring
  · have hθ_le : θ ≤ 0 := le_of_not_ge hθ
    have hpt (p : (ℝ × Fin 2) × (ℝ × Fin 2)) :
        ψ p.1 * (-θ * ψ p.1 + c p.1 + γ * min (θ * ψ (p.2.1, 0)) (θ * ψ (p.2.1, 1))) =
          (-θ * (ψ p.1) ^ 2 + ψ p.1 * c p.1) +
            (γ * θ) * (ψ p.1 * ψ (p.2.1, phiMinus ψ p.2.1)) := by
      have hmin_eq : min (θ * ψ (p.2.1, 0)) (θ * ψ (p.2.1, 1)) =
          θ * ψ (p.2.1, phiMinus ψ p.2.1) := by
        rw [psi_phiMinus_eq_max ψ p.2.1]
        by_cases hab : ψ (p.2.1, 0) ≤ ψ (p.2.1, 1)
        · rw [max_eq_right hab, min_eq_right (mul_le_mul_of_nonpos_left hab hθ_le)]
        · have hba : ψ (p.2.1, 1) ≤ ψ (p.2.1, 0) := le_of_not_ge hab
          rw [max_eq_left hba, min_eq_left (mul_le_mul_of_nonpos_left hba hθ_le)]
      rw [hmin_eq]
      ring
    have h3 : Integrable (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
        (γ * θ) * (ψ p.1 * ψ (p.2.1, phiMinus ψ p.2.1))) (ϖ ⊗ₘ κ) :=
      (integrable_compProd_psi_phiMinus ϖ κ hψ_cont hψ_nonneg hψ_bdd).const_mul (γ * θ)
    rw [oblivious1DMeanFlow_def]
    simp_rw [hpt]
    rw [integral_add h12 h3, integral_add (hint_sq.const_mul (-θ)) hint_c, integral_const_mul,
      integral_const_mul, heq_sq, heq_c, ← oblivious1DR_def, ← oblivious1DRMinus_def]
    ring

private lemma oblivious1DR_pos_of_lt_mul_RMinus {ϖ : Measure (ℝ × Fin 2)}
    [IsProbabilityMeasure ϖ] {κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)} [IsMarkovKernel κ]
    {γ : ℝ} {ψ : ℝ × Fin 2 → ℝ}
    (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M)
    (hlt : oblivious1DR ϖ ψ < γ * oblivious1DRMinus ϖ κ ψ) :
    0 < oblivious1DR ϖ ψ := by
  have hnn := oblivious1DR_nonneg ϖ ψ
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · exfalso
    obtain ⟨hint_sq, heq_sq⟩ :=
      integral_fst_compProd_eq (κ := κ) (integrable_psi_sq (ϖ := ϖ) hψ_cont hψ_nonneg hψ_bdd)
    have hsq_zero : ∫ p, (ψ p.1) ^ 2 ∂(ϖ ⊗ₘ κ) = 0 := by
      rw [heq_sq, ← oblivious1DR_def, ← hzero]
    have hae_zero : (fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ (ψ p.1) ^ 2) =ᵐ[ϖ ⊗ₘ κ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun p ↦ sq_nonneg _) hint_sq).mp hsq_zero
    have hrm_zero : oblivious1DRMinus ϖ κ ψ = 0 := by
      rw [oblivious1DRMinus_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_zero] with p hp
      have hp0 : ψ p.1 = 0 := sq_eq_zero_iff.mp hp
      simp [hp0]
    rw [← hzero, hrm_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  · exact hpos

private lemma piecewise_dissipative {sPlus sMinus β : ℝ} (hs : sPlus ≤ sMinus) (a b : ℝ) :
    (a - b) *
      ((if 0 ≤ a then sPlus * a + β else sMinus * a + β) -
        (if 0 ≤ b then sPlus * b + β else sMinus * b + β)) ≤
      sMinus * (a - b) ^ 2 := by
  wlog hab : b ≤ a generalizing a b
  · have hsym := this b a (le_of_not_ge hab)
    calc (a - b) *
          ((if 0 ≤ a then sPlus * a + β else sMinus * a + β) -
            (if 0 ≤ b then sPlus * b + β else sMinus * b + β))
        = (b - a) *
          ((if 0 ≤ b then sPlus * b + β else sMinus * b + β) -
            (if 0 ≤ a then sPlus * a + β else sMinus * a + β)) := by ring
      _ ≤ sMinus * (b - a) ^ 2 := hsym
      _ = sMinus * (a - b) ^ 2 := by ring
  have hdiff :
      (if 0 ≤ a then sPlus * a + β else sMinus * a + β) -
        (if 0 ≤ b then sPlus * b + β else sMinus * b + β) ≤ sMinus * (a - b) := by
    split_ifs with ha hb hb
    · nlinarith
    · nlinarith
    · exfalso; linarith
    · linarith
  have hsub : 0 ≤ a - b := sub_nonneg.mpr hab
  calc (a - b) *
        ((if 0 ≤ a then sPlus * a + β else sMinus * a + β) -
          (if 0 ≤ b then sPlus * b + β else sMinus * b + β))
      ≤ (a - b) * (sMinus * (a - b)) := mul_le_mul_of_nonneg_left hdiff hsub
    _ = sMinus * (a - b) ^ 2 := by ring

/-- **Case 1 of the one-dimensional oblivious Q-learning trichotomy**: when
$\gamma R_{1,\ominus} < R$, the oblivious PBE admits a unique solution $\theta^* \in \mathbb{R}$,
and $\theta^*$ is globally exponentially asymptotically stable for the mean-flow ODE
$\dot{\vartheta}_t = \bar{f}(\vartheta_t)$. -/
theorem prop_Qprobs_oblivious_case1 {ϖ : Measure (ℝ × Fin 2)}
    [IsProbabilityMeasure ϖ] {κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)} [IsMarkovKernel κ]
    (c : ℝ × Fin 2 → ℝ) {γ : ℝ} (hγ₀ : 0 < γ)
    {ψ : ℝ × Fin 2 → ℝ} (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M)
    (hc : Integrable (fun z ↦ ψ z * c z) ϖ)
    (hCase1 : γ * oblivious1DRMinus ϖ κ ψ < oblivious1DR ϖ ψ) :
    ∃ θStar : ℝ,
      oblivious1DMeanFlow ϖ κ c γ ψ θStar = 0 ∧
      (∀ θ : ℝ, oblivious1DMeanFlow ϖ κ c γ ψ θ = 0 → θ = θStar) ∧
      ∃ lam > (0 : ℝ), ∀ ϑ : ℝ → ℝ,
        ContinuousOn ϑ (Set.Ici 0) →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt ϑ (oblivious1DMeanFlow ϖ κ c γ ψ (ϑ t)) (Set.Ici 0) t) →
        ∀ t : ℝ, 0 ≤ t → |ϑ t - θStar| ≤ |ϑ 0 - θStar| * Real.exp (-lam * t) := by
  set sPlus : ℝ := -oblivious1DR ϖ ψ + γ * oblivious1DRPlus ϖ κ ψ
  set sMinus : ℝ := -oblivious1DR ϖ ψ + γ * oblivious1DRMinus ϖ κ ψ
  set β : ℝ := ∫ z, ψ z * c z ∂ϖ
  have hpw (θ : ℝ) :
      oblivious1DMeanFlow ϖ κ c γ ψ θ =
        if 0 ≤ θ then sPlus * θ + β else sMinus * θ + β :=
    oblivious1DMeanFlow_eq_piecewise (ϖ := ϖ) (κ := κ) c γ hψ_cont hψ_nonneg hψ_bdd hc θ
  have hPlusLeMinus : sPlus ≤ sMinus := by
    have hle := oblivious1DRPlus_le_oblivious1DRMinus (ϖ := ϖ) (κ := κ) hψ_cont hψ_nonneg hψ_bdd
    linarith [mul_le_mul_of_nonneg_left hle (le_of_lt hγ₀)]
  have hsMinus_neg : sMinus < 0 := by linarith
  have hsPlus_neg : sPlus < 0 := lt_of_le_of_lt hPlusLeMinus hsMinus_neg
  set θStar : ℝ := if 0 ≤ β then -β / sPlus else -β / sMinus
  have hRoot : oblivious1DMeanFlow ϖ κ c γ ψ θStar = 0 := by
    by_cases hβ : 0 ≤ β
    · have hθ : θStar = -β / sPlus := ite_eq_left_iff.mpr fun h ↦ absurd hβ h
      have hnn : 0 ≤ θStar := by
        rw [hθ]
        exact div_nonneg_of_nonpos (by linarith) (le_of_lt hsPlus_neg)
      rw [hpw θStar, ite_eq_left_iff.mpr fun h ↦ absurd hnn h, hθ]
      field_simp [ne_of_lt hsPlus_neg]
      ring
    · have hθ : θStar = -β / sMinus := ite_eq_right_iff.mpr fun h ↦ absurd h hβ
      have hneg : ¬ (0 ≤ θStar) := by
        rw [hθ, not_le]
        exact div_neg_of_pos_of_neg (by linarith) hsMinus_neg
      rw [hpw θStar, ite_eq_right_iff.mpr fun h ↦ absurd h hneg, hθ]
      field_simp [ne_of_lt hsMinus_neg]
      ring
  have hDiss (θ : ℝ) :
      (θ - θStar) * oblivious1DMeanFlow ϖ κ c γ ψ θ ≤ sMinus * (θ - θStar) ^ 2 := by
    have h0 := hRoot
    rw [hpw θStar] at h0
    have hd := piecewise_dissipative (β := β) hPlusLeMinus θ θStar
    rw [h0, sub_zero] at hd
    rw [hpw θ]
    exact hd
  have hUnique (θ : ℝ) (h0 : oblivious1DMeanFlow ϖ κ c γ ψ θ = 0) : θ = θStar := by
    have hd := hDiss θ
    rw [h0, mul_zero] at hd
    have hsq_le : (θ - θStar) ^ 2 ≤ 0 := by nlinarith
    have hsq_eq : (θ - θStar) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)
  refine ⟨θStar, hRoot, hUnique, -sMinus, by linarith, ?_⟩
  intro ϑ hCont hDeriv t ht
  set lam : ℝ := -sMinus
  set V : ℝ → ℝ := fun s ↦ (ϑ s - θStar) ^ 2 * Real.exp (2 * lam * s)
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    ((hCont.sub continuousOn_const).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hV_anti : AntitoneOn V (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hV_cont
      (f' := fun s ↦
        (2 * (ϑ s - θStar) * oblivious1DMeanFlow ϖ κ c γ ψ (ϑ s) +
          2 * lam * (ϑ s - θStar) ^ 2) * Real.exp (2 * lam * s)) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs ⊢
      have hs_ge : s ∈ Set.Ici (0 : ℝ) := le_of_lt hs
      have hϑ_at : HasDerivAt ϑ (oblivious1DMeanFlow ϖ κ c γ ψ (ϑ s)) s :=
        (hDeriv s hs_ge).hasDerivAt (Ici_mem_nhds hs)
      have hsub := hϑ_at.sub_const θStar
      have h1 : HasDerivAt (fun u ↦ (ϑ u - θStar) ^ 2)
          (2 * (ϑ s - θStar) * oblivious1DMeanFlow ϖ κ c γ ψ (ϑ s)) s := by
        have hmul_sq := hsub.mul hsub
        simp_rw [← sq] at hmul_sq
        exact hmul_sq.congr_deriv (by ring)
      have h2 : HasDerivAt (fun u ↦ Real.exp (2 * lam * u))
          (Real.exp (2 * lam * s) * (2 * lam)) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * lam)).exp
      exact (h1.mul h2).hasDerivWithinAt.congr_deriv (by ring)
    · intro s _
      have hd := hDiss (ϑ s)
      have hexp : 0 ≤ Real.exp (2 * lam * s) := Real.exp_nonneg _
      have hcoef : 2 * (ϑ s - θStar) * oblivious1DMeanFlow ϖ κ c γ ψ (ϑ s) +
          2 * lam * (ϑ s - θStar) ^ 2 ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hcoef hexp
  have hVt : V t ≤ V 0 := hV_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [V, mul_zero, Real.exp_zero, mul_one] at hVt
  have hsq : (ϑ t - θStar) ^ 2 ≤ (|ϑ 0 - θStar| * Real.exp (-lam * t)) ^ 2 := by
    have hexp0 : 2 * lam * t + (-2 * lam * t) = 0 := by ring
    have h1 : (ϑ t - θStar) ^ 2 ≤ (ϑ 0 - θStar) ^ 2 * Real.exp (-2 * lam * t) := by
      calc (ϑ t - θStar) ^ 2
          = ((ϑ t - θStar) ^ 2 * Real.exp (2 * lam * t)) * Real.exp (-2 * lam * t) := by
            rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
        _ ≤ (ϑ 0 - θStar) ^ 2 * Real.exp (-2 * lam * t) :=
            mul_le_mul_of_nonneg_right hVt (Real.exp_nonneg _)
    have hexp2 : (2 : ℕ) * (-lam * t) = -2 * lam * t := by push_cast; ring
    have h2 : (|ϑ 0 - θStar| * Real.exp (-lam * t)) ^ 2 =
        (ϑ 0 - θStar) ^ 2 * Real.exp (-2 * lam * t) := by
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul, hexp2]
    linarith
  have hrhs_nn : 0 ≤ |ϑ 0 - θStar| * Real.exp (-lam * t) :=
    mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have habs : |ϑ t - θStar| ≤ |(|ϑ 0 - θStar| * Real.exp (-lam * t))| :=
    sq_le_sq.mp hsq
  rwa [abs_of_nonneg hrhs_nn] at habs

/-- **Case 2 (repaired) of the one-dimensional oblivious Q-learning trichotomy**: when
$R < \gamma R_{1,\ominus}$ and $\int \psi(z) c(z) \, d\varpi(z) > 0$, the oblivious PBE admits
exact root set $\{\theta^{*-}, \theta^{*+}\}$ with $\theta^{*-} < 0 < \theta^{*+}$, and every
forward mean-flow trajectory starting at $\vartheta_0 < \theta^{*-}$ diverges to $-\infty$. -/
theorem prop_Qprobs_oblivious_case2_repaired {ϖ : Measure (ℝ × Fin 2)}
    [IsProbabilityMeasure ϖ] {κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)} [IsMarkovKernel κ]
    (hInv : κ.Invariant ϖ) (c : ℝ × Fin 2 → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {ψ : ℝ × Fin 2 → ℝ} (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M)
    (hc : Integrable (fun z ↦ ψ z * c z) ϖ)
    (hCase2 : oblivious1DR ϖ ψ < γ * oblivious1DRMinus ϖ κ ψ)
    (hβ : 0 < ∫ z, ψ z * c z ∂ϖ) :
    ∃ θMinus < (0 : ℝ), ∃ θPlus > (0 : ℝ),
      {θ : ℝ | oblivious1DMeanFlow ϖ κ c γ ψ θ = 0} = {θMinus, θPlus} ∧
      ∀ ϑ : ℝ → ℝ,
        ContinuousOn ϑ (Set.Ici 0) →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt ϑ (oblivious1DMeanFlow ϖ κ c γ ψ (ϑ t)) (Set.Ici 0) t) →
        ϑ 0 < θMinus →
        Tendsto ϑ atTop atBot := by
  set R : ℝ := oblivious1DR ϖ ψ
  set sPlus : ℝ := -R + γ * oblivious1DRPlus ϖ κ ψ
  set sMinus : ℝ := -R + γ * oblivious1DRMinus ϖ κ ψ
  set β : ℝ := ∫ z, ψ z * c z ∂ϖ
  have hpw (θ : ℝ) :
      oblivious1DMeanFlow ϖ κ c γ ψ θ =
        if 0 ≤ θ then sPlus * θ + β else sMinus * θ + β :=
    oblivious1DMeanFlow_eq_piecewise (ϖ := ϖ) (κ := κ) c γ hψ_cont hψ_nonneg hψ_bdd hc θ
  have hR_pos : 0 < R :=
    oblivious1DR_pos_of_lt_mul_RMinus hψ_cont hψ_nonneg hψ_bdd hCase2
  have hRPlus_le_R : oblivious1DRPlus ϖ κ ψ ≤ R :=
    oblivious1DRPlus_le_oblivious1DR hInv hψ_cont hψ_nonneg hψ_bdd
  have hsPlus_neg : sPlus < 0 := by
    have h1 : γ * oblivious1DRPlus ϖ κ ψ ≤ γ * R :=
      mul_le_mul_of_nonneg_left hRPlus_le_R (le_of_lt hγ₀)
    have h2 : γ * R < 1 * R := mul_lt_mul_of_pos_right hγ₁ hR_pos
    linarith
  have hsMinus_pos : 0 < sMinus := by linarith
  set θMinus : ℝ := -β / sMinus
  set θPlus : ℝ := -β / sPlus
  have hθMinus_neg : θMinus < 0 := div_neg_of_neg_of_pos (by linarith) hsMinus_pos
  have hθPlus_pos : 0 < θPlus := div_pos_of_neg_of_neg (by linarith) hsPlus_neg
  refine ⟨θMinus, hθMinus_neg, θPlus, hθPlus_pos, ?_, ?_⟩
  · ext θ
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [hpw θ]
    split_ifs with hθ
    · constructor
      · intro h0
        right
        have hs_ne : sPlus ≠ 0 := ne_of_lt hsPlus_neg
        calc θ = (sPlus * θ) / sPlus := (mul_div_cancel_left₀ θ hs_ne).symm
          _ = -β / sPlus := by rw [show sPlus * θ = -β by linarith]
      · rintro (rfl | rfl)
        · exfalso; linarith
        · simp only [θPlus]
          field_simp [ne_of_lt hsPlus_neg]
          ring
    · constructor
      · intro h0
        left
        have hs_ne : sMinus ≠ 0 := ne_of_gt hsMinus_pos
        calc θ = (sMinus * θ) / sMinus := (mul_div_cancel_left₀ θ hs_ne).symm
          _ = -β / sMinus := by rw [show sMinus * θ = -β by linarith]
      · rintro (rfl | rfl)
        · simp only [θMinus]
          field_simp [ne_of_gt hsMinus_pos]
          ring
        · exfalso; linarith
  · intro ϑ hCont hDeriv hϑ0
    have hUpper (θ : ℝ) : oblivious1DMeanFlow ϖ κ c γ ψ θ ≤ sMinus * (θ - θMinus) := by
      have hβ_eq : β = -sMinus * θMinus := by
        simp only [θMinus]
        field_simp [ne_of_gt hsMinus_pos]
      rw [hpw θ, hβ_eq]
      split_ifs with hθ
      · nlinarith
      · linarith
    set W : ℝ → ℝ := fun s ↦ (ϑ s - θMinus) * Real.exp (-sMinus * s)
    have hW_cont : ContinuousOn W (Set.Ici 0) :=
      (hCont.sub continuousOn_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hW_anti : AntitoneOn W (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hW_cont
        (f' := fun s ↦
          (oblivious1DMeanFlow ϖ κ c γ ψ (ϑ s) - sMinus * (ϑ s - θMinus)) *
            Real.exp (-sMinus * s)) ?_ ?_
      · intro s hs
        rw [interior_Ici] at hs ⊢
        have hϑ_at : HasDerivAt ϑ (oblivious1DMeanFlow ϖ κ c γ ψ (ϑ s)) s :=
          (hDeriv s (le_of_lt hs)).hasDerivAt (Ici_mem_nhds hs)
        have h1 := hϑ_at.sub_const θMinus
        have h2 : HasDerivAt (fun u ↦ Real.exp (-sMinus * u))
            (Real.exp (-sMinus * s) * (-sMinus)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-sMinus)).exp
        refine (h1.mul h2).hasDerivWithinAt.congr_deriv ?_
        ring
      · intro s _
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hUpper (ϑ s)]) (Real.exp_nonneg _)
    have hDom : ∀ᶠ t : ℝ in atTop, ϑ t ≤ θMinus + (ϑ 0 - θMinus) * Real.exp (sMinus * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hWt : W t ≤ W 0 := hW_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
      simp only [W, mul_zero, Real.exp_zero, mul_one] at hWt
      have hmul := mul_le_mul_of_nonneg_right hWt (Real.exp_nonneg (sMinus * t))
      have hexp0 : -sMinus * t + sMinus * t = 0 := by ring
      have hexp : (ϑ t - θMinus) * Real.exp (-sMinus * t) * Real.exp (sMinus * t) =
          ϑ t - θMinus := by
        rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
      linarith
    have hLim : Tendsto (fun t ↦ θMinus + (ϑ 0 - θMinus) * Real.exp (sMinus * t))
        atTop atBot := by
      have hexp_top : Tendsto (fun t ↦ Real.exp (sMinus * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hsMinus_pos tendsto_id)
      have hc_pos : 0 < θMinus - ϑ 0 := by linarith
      have hpos_top : Tendsto (fun t ↦ (θMinus - ϑ 0) * Real.exp (sMinus * t)) atTop atTop :=
        Tendsto.const_mul_atTop hc_pos hexp_top
      have hmul_bot : Tendsto (fun t ↦ (ϑ 0 - θMinus) * Real.exp (sMinus * t)) atTop atBot := by
        have hneg := tendsto_neg_atTop_atBot.comp hpos_top
        refine hneg.congr fun t ↦ ?_
        dsimp only [Function.comp_apply]
        ring
      exact tendsto_const_nhds.add_atBot hmul_bot
    exact tendsto_atBot_mono' atTop hDom hLim

/-- **Case 3 (repaired) of the one-dimensional oblivious Q-learning trichotomy**: when
$R < \gamma R_{1,\ominus}$ and $\int \psi(z) c(z) \, d\varpi(z) < 0$, the oblivious PBE has no
solution in $\mathbb{R}$. -/
theorem prop_Qprobs_oblivious_case3_repaired {ϖ : Measure (ℝ × Fin 2)}
    [IsProbabilityMeasure ϖ] {κ : Kernel (ℝ × Fin 2) (ℝ × Fin 2)} [IsMarkovKernel κ]
    (hInv : κ.Invariant ϖ) (c : ℝ × Fin 2 → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {ψ : ℝ × Fin 2 → ℝ} (hψ_cont : ∀ u, Continuous (fun x ↦ ψ (x, u)))
    (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_bdd : ∃ M : ℝ, ∀ z, ψ z ≤ M)
    (hc : Integrable (fun z ↦ ψ z * c z) ϖ)
    (hCase3 : oblivious1DR ϖ ψ < γ * oblivious1DRMinus ϖ κ ψ)
    (hβ : ∫ z, ψ z * c z ∂ϖ < 0) :
    ∀ θ : ℝ, oblivious1DMeanFlow ϖ κ c γ ψ θ ≠ 0 := by
  intro θ
  have hpw := oblivious1DMeanFlow_eq_piecewise (ϖ := ϖ) (κ := κ) c γ hψ_cont hψ_nonneg hψ_bdd hc θ
  have hR_pos : 0 < oblivious1DR ϖ ψ :=
    oblivious1DR_pos_of_lt_mul_RMinus hψ_cont hψ_nonneg hψ_bdd hCase3
  have hRPlus_le_R : oblivious1DRPlus ϖ κ ψ ≤ oblivious1DR ϖ ψ :=
    oblivious1DRPlus_le_oblivious1DR hInv hψ_cont hψ_nonneg hψ_bdd
  have hsPlus_neg : -oblivious1DR ϖ ψ + γ * oblivious1DRPlus ϖ κ ψ < 0 := by
    have h1 : γ * oblivious1DRPlus ϖ κ ψ ≤ γ * oblivious1DR ϖ ψ :=
      mul_le_mul_of_nonneg_left hRPlus_le_R (le_of_lt hγ₀)
    have h2 : γ * oblivious1DR ϖ ψ < 1 * oblivious1DR ϖ ψ :=
      mul_lt_mul_of_pos_right hγ₁ hR_pos
    linarith
  rw [hpw]
  split_ifs with hθ
  · have hmul : (-oblivious1DR ϖ ψ + γ * oblivious1DRPlus ϖ κ ψ) * θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hsPlus_neg) hθ
    linarith
  · have hθ_neg : θ < 0 := lt_of_not_ge hθ
    have hsMinus_pos : 0 < -oblivious1DR ϖ ψ + γ * oblivious1DRMinus ϖ κ ψ := by linarith
    have hmul : (-oblivious1DR ϖ ψ + γ * oblivious1DRMinus ϖ κ ψ) * θ < 0 :=
      mul_neg_of_pos_of_neg hsMinus_pos hθ_neg
    linarith

end ContinuousOblivious1D

/-! ### 3. Scalar AR(1) Gaussian Model and Erratum 1 Counterexamples -/

section GaussianAR1AndErrata

/-- Uniform probability measure $\frac{1}{2} \delta_0 + \frac{1}{2} \delta_1$ on binary actions
$\mathrm{Fin}\;2$. -/
noncomputable def unifActionMeasure : Measure (Fin 2) :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1

/-- `unifActionMeasure` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureUnifActionMeasure :
    IsProbabilityMeasure unifActionMeasure := by
  refine ⟨?_⟩
  simp only [unifActionMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, ← ENNReal.coe_add]
  norm_num

/-- Integral of any function on `Fin 2` against `unifActionMeasure`. -/
@[simp]
lemma integral_unifActionMeasure (g : Fin 2 → ℝ) :
    ∫ u, g u ∂unifActionMeasure = (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [Measure.real, unifActionMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  have h00 : Set.indicator ({0} : Set (Fin 2)) (1 : Fin 2 → ℝ≥0∞) 0 = 1 := by simp
  have h10 : Set.indicator ({0} : Set (Fin 2)) (1 : Fin 2 → ℝ≥0∞) 1 = 0 := by
    simp [show (1 : Fin 2) ≠ 0 by decide]
  have h01 : Set.indicator ({1} : Set (Fin 2)) (1 : Fin 2 → ℝ≥0∞) 0 = 0 := by
    simp [show (0 : Fin 2) ≠ 1 by decide]
  have h11 : Set.indicator ({1} : Set (Fin 2)) (1 : Fin 2 → ℝ≥0∞) 1 = 1 := by simp
  rw [h00, h10, h01, h11]
  norm_num

/-- Stationary variance $(1 - \alpha^2)^{-1} \in \mathbb{R}_{\ge 0}$ of the scalar AR(1)
Gaussian process $X_{k+1} = \alpha X_k + W_{k+1}$ for $|\alpha| < 1$. -/
noncomputable def ar1StationaryVar (α : ℝ) (hα : |α| < 1) : ℝ≥0 :=
  NNReal.mk (1 - α ^ 2)⁻¹ (inv_nonneg.mpr (by nlinarith [sq_abs α, abs_nonneg α]))

/-- Stationary Gaussian state law $\mathcal{N}(0, (1 - \alpha^2)^{-1})$ of the scalar AR(1)
process $X_{k+1} = \alpha X_k + W_{k+1}$ with unit Gaussian noise for $|\alpha| < 1$. -/
noncomputable def ar1StationaryLaw (α : ℝ) (hα : |α| < 1) : Measure ℝ :=
  gaussianReal 0 (ar1StationaryVar α hα)

/-- `ar1StationaryLaw α hα` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureAr1StationaryLaw (α : ℝ) (hα : |α| < 1) :
    IsProbabilityMeasure (ar1StationaryLaw α hα) := by
  rw [ar1StationaryLaw]
  infer_instance

private lemma ar1StationaryVar_fixedPoint {α : ℝ} (hα : |α| < 1) :
    NNReal.mk (α ^ 2) (sq_nonneg α) * ar1StationaryVar α hα + 1 = ar1StationaryVar α hα := by
  ext
  change α ^ 2 * (1 - α ^ 2)⁻¹ + 1 = (1 - α ^ 2)⁻¹
  have hpos : 0 < 1 - α ^ 2 := by nlinarith [sq_abs α, abs_nonneg α]
  field_simp [ne_of_gt hpos]
  ring

/-- Invariance of `ar1StationaryLaw α hα` under the one-step AR(1) map $X' = \alpha X + W$
when $X \sim \mathcal{N}(0, (1 - \alpha^2)^{-1})$ and $W \sim \mathcal{N}(0, 1)$ are
independent. -/
theorem hasLaw_ar1_step {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {α : ℝ} (hα : |α| < 1) {X W : Ω → ℝ} (hIndep : IndepFun X W P)
    (hX : HasLaw X (ar1StationaryLaw α hα) P) (hW : HasLaw W (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ α * X ω + W ω) (ar1StationaryLaw α hα) P := by
  have hαX : HasLaw (fun ω ↦ α * X ω)
      (gaussianReal (α * 0) (NNReal.mk (α ^ 2) (sq_nonneg α) * ar1StationaryVar α hα)) P :=
    gaussianReal_const_mul hX α
  have hIndep' : IndepFun (fun ω ↦ α * X ω) W P :=
    hIndep.comp (measurable_const_mul α) measurable_id
  have hmap : P.map ((fun ω ↦ α * X ω) + W) =
      gaussianReal (α * 0 + 0)
        (NNReal.mk (α ^ 2) (sq_nonneg α) * ar1StationaryVar α hα + 1) :=
    gaussianReal_add_gaussianReal_of_indepFun hIndep' hαX hW
  rw [mul_zero, add_zero, ar1StationaryVar_fixedPoint hα] at hmap
  exact ⟨(hαX.aemeasurable.add hW.aemeasurable), hmap⟩

/-- Markov transition kernel $x \mapsto \mathcal{N}(\alpha x, 1)$ of the scalar AR(1) Gaussian
state process $X_{k+1} = \alpha X_k + W_{k+1}$. -/
noncomputable def ar1StateKernel (α : ℝ) : Kernel ℝ ℝ where
  toFun x := gaussianReal (α * x) 1
  measurable' :=
    measurable_gaussianReal.comp ((measurable_const_mul α).prodMk measurable_const)

/-- Pointwise evaluation of `ar1StateKernel`. -/
@[simp]
lemma ar1StateKernel_apply (α x : ℝ) :
    ar1StateKernel α x = gaussianReal (α * x) 1 :=
  rfl

/-- `ar1StateKernel α` is a Markov kernel on `ℝ`. -/
instance instIsMarkovKernelAr1StateKernel (α : ℝ) :
    IsMarkovKernel (ar1StateKernel α) :=
  ⟨fun x ↦ by rw [ar1StateKernel_apply]; infer_instance⟩

/-- `ar1StationaryLaw α hα` is invariant under `ar1StateKernel α`. -/
theorem invariant_ar1StateKernel {α : ℝ} (hα : |α| < 1) :
    (ar1StateKernel α).Invariant (ar1StationaryLaw α hα) := by
  set μ := ar1StationaryLaw α hα
  set μ₁ := μ.map (α * ·)
  set ν := gaussianReal 0 (1 : ℝ≥0)
  have hμ₁ : μ₁ = gaussianReal 0 (NNReal.mk (α ^ 2) (sq_nonneg α) * ar1StationaryVar α hα) := by
    simpa [μ₁, μ, ar1StationaryLaw] using
      gaussianReal_map_const_mul (μ := 0) (v := ar1StationaryVar α hα) α
  have hconv : μ₁ ∗ ν = μ := by
    rw [hμ₁, gaussianReal_conv_gaussianReal, add_zero, ar1StationaryVar_fixedPoint hα]
    rfl
  have : IsProbabilityMeasure μ₁ := by rw [hμ₁]; infer_instance
  have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
  rw [Kernel.Invariant]
  ext s hs
  have hconv_s : (μ₁ ∗ ν) s = μ s := congr_arg (fun m : Measure ℝ ↦ m s) hconv
  rw [← hconv_s, Measure.conv, Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.map_apply hadd_meas hs, Measure.prod_apply (hadd_meas hs)]
  have hmeas_g : Measurable (fun y : ℝ ↦ ν (Prod.mk y ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s))) :=
    measurable_measure_prodMk_left (hadd_meas hs)
  rw [lintegral_map hmeas_g (measurable_const_mul α)]
  refine lintegral_congr fun x ↦ ?_
  have hshift : ν ((fun w : ℝ ↦ α * x + w) ⁻¹' s) = gaussianReal (α * x) 1 s := by
    have hm := congr_arg (fun m : Measure ℝ ↦ m s)
      (gaussianReal_map_const_add (μ := 0) (v := 1) (α * x))
    rw [Measure.map_apply (measurable_const_add (α * x)) hs, zero_add] at hm
    exact hm
  simpa [ar1StateKernel_apply, Set.preimage] using hshift.symm

/-- Joint state-action Markov kernel on $\mathbb{R} \times \mathrm{Fin}\;2$ for the AR(1) Gaussian
process under the oblivious uniform policy $\nu(0) = \nu(1) = 1/2$. -/
noncomputable def ar1ObliviousKernel (α : ℝ) :
    Kernel (ℝ × Fin 2) (ℝ × Fin 2) :=
  Kernel.comap (ar1StateKernel α) Prod.fst measurable_fst ×ₖ
    Kernel.const (ℝ × Fin 2) unifActionMeasure

/-- `ar1ObliviousKernel α` is a Markov kernel. -/
instance instIsMarkovKernelAr1ObliviousKernel (α : ℝ) :
    IsMarkovKernel (ar1ObliviousKernel α) := by
  rw [ar1ObliviousKernel]
  infer_instance

/-- Joint stationary state-action measure
$\varpi_\alpha = \mathcal{N}(0, (1 - \alpha^2)^{-1}) \otimes \mathrm{Unif}(\mathrm{Fin}\;2)$
for the AR(1) Gaussian model with $|\alpha| < 1$. -/
noncomputable def ar1ObliviousStationary (α : ℝ) (hα : |α| < 1) :
    Measure (ℝ × Fin 2) :=
  (ar1StationaryLaw α hα).prod unifActionMeasure

/-- `ar1ObliviousStationary α hα` is a probability measure on `ℝ × Fin 2`. -/
instance instIsProbabilityMeasureAr1ObliviousStationary (α : ℝ) (hα : |α| < 1) :
    IsProbabilityMeasure (ar1ObliviousStationary α hα) := by
  rw [ar1ObliviousStationary]
  infer_instance

/-- `ar1ObliviousStationary α hα` is invariant under `ar1ObliviousKernel α`. -/
theorem invariant_ar1ObliviousKernel {α : ℝ} (hα : |α| < 1) :
    (ar1ObliviousKernel α).Invariant (ar1ObliviousStationary α hα) := by
  rw [Kernel.Invariant]
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
  have hpt (z : ℝ × Fin 2) :
      ar1ObliviousKernel α z (s ×ˢ t) = ar1StateKernel α z.1 s * unifActionMeasure t := by
    rw [ar1ObliviousKernel, Kernel.prod_apply_prod, Kernel.comap_apply, Kernel.const_apply]
  simp_rw [hpt]
  have hmeas_z : Measurable (fun z : ℝ × Fin 2 ↦ ar1StateKernel α z.1 s) :=
    (Kernel.measurable_coe (ar1StateKernel α) hs).comp measurable_fst
  rw [lintegral_mul_const _ hmeas_z]
  have hfst : ∫⁻ z, ar1StateKernel α z.1 s ∂ar1ObliviousStationary α hα =
      ∫⁻ x, ar1StateKernel α x s ∂ar1StationaryLaw α hα := by
    have hm : (ar1ObliviousStationary α hα).map Prod.fst = ar1StationaryLaw α hα :=
      Measure.fst_prod
    rw [← hm, lintegral_map (Kernel.measurable_coe _ hs) measurable_fst]
  rw [hfst, ← Measure.bind_apply hs (Kernel.aemeasurable _), (invariant_ar1StateKernel hα).def]

/-- Logistic-type linear basis $\psi(x, 1) = e^x / (1 + e^x)$ and
$\psi(x, 0) = r + \psi(m - x, 1)$ used in the AR(1) Gaussian example. -/
noncomputable def ar1Feature (r m : ℝ) (z : ℝ × Fin 2) : ℝ :=
  if z.2 = 0 then r + Real.exp (m - z.1) / (1 + Real.exp (m - z.1))
  else Real.exp z.1 / (1 + Real.exp z.1)

@[simp]
private lemma ar1Feature_zero (r m x : ℝ) :
    ar1Feature r m (x, 0) = r + Real.exp (m - x) / (1 + Real.exp (m - x)) :=
  rfl

@[simp]
private lemma ar1Feature_one (r m x : ℝ) :
    ar1Feature r m (x, 1) = Real.exp x / (1 + Real.exp x) :=
  rfl

/-- Quadratic state-action cost $c(x, u) = x^2 + w u^2$ in the AR(1) Gaussian example. -/
def ar1Cost (w : ℝ) (z : ℝ × Fin 2) : ℝ :=
  z.1 ^ 2 + w * ((z.2 : ℕ) : ℝ) ^ 2

@[simp]
private lemma ar1Cost_zero (w x : ℝ) : ar1Cost w (x, 0) = x ^ 2 := by
  simp [ar1Cost]

@[simp]
private lemma ar1Cost_one (w x : ℝ) : ar1Cost w (x, 1) = x ^ 2 + w := by
  simp [ar1Cost]

/-- Continuity in the state coordinate $x$ of `ar1Feature r m`. -/
lemma continuous_ar1Feature (r m : ℝ) (u : Fin 2) :
    Continuous (fun x : ℝ ↦ ar1Feature r m (x, u)) := by
  have hden (y : ℝ) : 1 + Real.exp y ≠ 0 := by linarith [Real.exp_pos y]
  have hu : u = 0 ∨ u = 1 := by omega
  rcases hu with rfl | rfl
  · simp only [ar1Feature_zero]
    exact continuous_const.add
      ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).div
        (continuous_const.add (Real.continuous_exp.comp (continuous_const.sub continuous_id)))
        fun x ↦ hden (m - x))
  · simp only [ar1Feature_one]
    exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) hden

/-- Nonnegativity of `ar1Feature r m` when $r \ge 0$. -/
lemma ar1Feature_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℝ) (z : ℝ × Fin 2) :
    0 ≤ ar1Feature r m z := by
  have hlog (y : ℝ) : 0 ≤ Real.exp y / (1 + Real.exp y) :=
    div_nonneg (Real.exp_nonneg y) (by linarith [Real.exp_pos y])
  rcases z with ⟨x, u⟩
  have hu : u = 0 ∨ u = 1 := by omega
  rcases hu with rfl | rfl
  · rw [ar1Feature_zero]
    linarith [hlog (m - x)]
  · rw [ar1Feature_one]
    exact hlog x

/-- Uniform upper bound `ar1Feature r m z ≤ |r| + 1`. -/
lemma ar1Feature_le (r m : ℝ) (z : ℝ × Fin 2) :
    ar1Feature r m z ≤ |r| + 1 := by
  have hlog (y : ℝ) : Real.exp y / (1 + Real.exp y) ≤ 1 :=
    (div_le_one (by linarith [Real.exp_pos y])).mpr (by linarith)
  rcases z with ⟨x, u⟩
  have hu : u = 0 ∨ u = 1 := by omega
  rcases hu with rfl | rfl
  · rw [ar1Feature_zero]
    linarith [le_abs_self r, hlog (m - x)]
  · rw [ar1Feature_one]
    linarith [abs_nonneg r, hlog x]

/-- Integrability of `z ↦ ar1Feature r m z * ar1Cost w z` under `ar1ObliviousStationary α hα`. -/
theorem integrable_ar1Feature_mul_ar1Cost {α : ℝ} (hα : |α| < 1) (r m w : ℝ) :
    Integrable (fun z ↦ ar1Feature r m z * ar1Cost w z) (ar1ObliviousStationary α hα) := by
  have hsq_law : Integrable (fun x : ℝ ↦ x ^ 2) (ar1StationaryLaw α hα) := by
    simpa [ar1StationaryLaw] using (memLp_id_gaussianReal (μ := 0) (v := ar1StationaryVar α hα) 2
      |>.integrable_sq)
  have hfst : (ar1ObliviousStationary α hα).map Prod.fst = ar1StationaryLaw α hα :=
    Measure.fst_prod
  have haesm_sq : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2)
      ((ar1ObliviousStationary α hα).map Prod.fst) := by
    rw [hfst]; exact hsq_law.aestronglyMeasurable
  have hsq_prod : Integrable (fun z : ℝ × Fin 2 ↦ z.1 ^ 2) (ar1ObliviousStationary α hα) :=
    (integrable_map_measure haesm_sq measurable_fst.aemeasurable).mp (by rwa [hfst])
  have hdom : Integrable (fun z : ℝ × Fin 2 ↦ (|r| + 1) * (z.1 ^ 2 + |w|))
      (ar1ObliviousStationary α hα) :=
    (hsq_prod.add (integrable_const |w|)).const_mul (|r| + 1)
  have hmeas_c : Measurable (ar1Cost w) := by
    have hc_cont : ∀ u : Fin 2, Continuous (fun x : ℝ ↦ ar1Cost w (x, u)) := by
      intro u
      have hu : u = 0 ∨ u = 1 := by omega
      rcases hu with rfl | rfl
      · simp only [ar1Cost_zero]; fun_prop
      · simp only [ar1Cost_one]; fun_prop
    exact (continuous_of_continuous_coord hc_cont).measurable
  have hmeas : AEStronglyMeasurable (fun z ↦ ar1Feature r m z * ar1Cost w z)
      (ar1ObliviousStationary α hα) :=
    (((continuous_of_continuous_coord (continuous_ar1Feature r m)).measurable).mul
      hmeas_c).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hf_abs : |ar1Feature r m z| ≤ |r| + 1 := by
    have hlog0 (y : ℝ) : 0 ≤ Real.exp y / (1 + Real.exp y) :=
      div_nonneg (Real.exp_nonneg y) (by linarith [Real.exp_pos y])
    have hlog1 (y : ℝ) : Real.exp y / (1 + Real.exp y) ≤ 1 :=
      (div_le_one (by linarith [Real.exp_pos y])).mpr (by linarith)
    rcases z with ⟨x, u⟩
    have hu : u = 0 ∨ u = 1 := by omega
    rcases hu with rfl | rfl
    · rw [ar1Feature_zero]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (hlog0 (m - x))]; linarith [hlog1 (m - x)])
    · rw [ar1Feature_one, abs_of_nonneg (hlog0 x)]
      linarith [abs_nonneg r, hlog1 x]
  have hc_abs : |ar1Cost w z| ≤ z.1 ^ 2 + |w| := by
    rcases z with ⟨x, u⟩
    have hu : u = 0 ∨ u = 1 := by omega
    rcases hu with rfl | rfl
    · rw [ar1Cost_zero, abs_of_nonneg (sq_nonneg x)]
      linarith [abs_nonneg w]
    · rw [ar1Cost_one]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg x)])
  exact mul_le_mul hf_abs hc_abs (abs_nonneg _) (by positivity)

/-- Explicit oblivious stationary measure
$\varpi_{\mathrm{err}} = \mathcal{N}(0, 1) \otimes \mathrm{Unif}(\mathrm{Fin}\;2)$ used in the
counterexamples for Cases 2 and 3. -/
noncomputable def obliviousErratumMeasure : Measure (ℝ × Fin 2) :=
  (gaussianReal 0 1).prod unifActionMeasure

/-- `obliviousErratumMeasure` is a probability measure on `ℝ × Fin 2`. -/
instance instIsProbabilityMeasureObliviousErratumMeasure :
    IsProbabilityMeasure obliviousErratumMeasure := by
  rw [obliviousErratumMeasure]
  infer_instance

/-- Explicit i.i.d. oblivious Markov kernel $\kappa_{\mathrm{err}}(z, \cdot) =
\varpi_{\mathrm{err}}$ on $\mathbb{R} \times \mathrm{Fin}\;2$ (the $\alpha = 0$ specialization
of the AR(1) Gaussian model). -/
noncomputable def obliviousErratumKernel : Kernel (ℝ × Fin 2) (ℝ × Fin 2) :=
  Kernel.const (ℝ × Fin 2) obliviousErratumMeasure

/-- `obliviousErratumKernel` is a Markov kernel. -/
instance instIsMarkovKernelObliviousErratumKernel :
    IsMarkovKernel obliviousErratumKernel := by
  rw [obliviousErratumKernel]
  infer_instance

/-- `obliviousErratumMeasure` is the **unique** invariant probability measure of
`obliviousErratumKernel`. -/
theorem invariant_obliviousErratumKernel_iff (μ : Measure (ℝ × Fin 2))
    [IsProbabilityMeasure μ] :
    obliviousErratumKernel.Invariant μ ↔ μ = obliviousErratumMeasure := by
  constructor
  · intro hInv
    rw [← hInv.def, obliviousErratumKernel]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp
  · rintro rfl
    rw [Kernel.Invariant, obliviousErratumKernel]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp

/-- Explicit bounded continuous nonnegative feature $\psi_{\mathrm{err}}(x, 0) = 1$,
$\psi_{\mathrm{err}}(x, 1) = 3$ on $\mathbb{R} \times \mathrm{Fin}\;2$. -/
def obliviousErratumFeature (z : ℝ × Fin 2) : ℝ :=
  if z.2 = 0 then 1 else 3

private lemma continuous_obliviousErratumFeature (u : Fin 2) :
    Continuous (fun x : ℝ ↦ obliviousErratumFeature (x, u)) := by
  fin_cases u <;> simp [obliviousErratumFeature, continuous_const]

private lemma nonneg_obliviousErratumFeature (z : ℝ × Fin 2) :
    0 ≤ obliviousErratumFeature z := by
  rcases z with ⟨x, u⟩
  fin_cases u <;> norm_num [obliviousErratumFeature]

private lemma bdd_obliviousErratumFeature :
    ∃ M : ℝ, ∀ z, obliviousErratumFeature z ≤ M :=
  ⟨3, fun ⟨_, u⟩ ↦ by fin_cases u <;> norm_num [obliviousErratumFeature]⟩

private lemma integral_snd_obliviousErratumMeasure (g : Fin 2 → ℝ) :
    ∫ z, g z.2 ∂obliviousErratumMeasure = (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 := by
  have hsnd : obliviousErratumMeasure.map Prod.snd = unifActionMeasure := by
    change obliviousErratumMeasure.snd = unifActionMeasure
    rw [obliviousErratumMeasure, Measure.snd_prod]
  have haesm : AEStronglyMeasurable g (obliviousErratumMeasure.map Prod.snd) := by
    rw [hsnd]
    exact (Integrable.of_finite (μ := unifActionMeasure) (f := g)).aestronglyMeasurable
  rw [← integral_map measurable_snd.aemeasurable haesm, hsnd, integral_unifActionMeasure]

private lemma obliviousErratum_R_eq :
    oblivious1DR obliviousErratumMeasure obliviousErratumFeature = 5 := by
  rw [oblivious1DR_def]
  have hpt (z : ℝ × Fin 2) :
      (obliviousErratumFeature z) ^ 2 = (if z.2 = 0 then (1 : ℝ) else 9) := by
    rcases z with ⟨x, u⟩
    fin_cases u <;> norm_num [obliviousErratumFeature]
  simp_rw [hpt]
  rw [integral_snd_obliviousErratumMeasure (fun u : Fin 2 ↦ if u = 0 then (1 : ℝ) else 9)]
  norm_num

private lemma obliviousErratum_RMinus_eq :
    oblivious1DRMinus obliviousErratumMeasure obliviousErratumKernel
      obliviousErratumFeature = 6 := by
  rw [oblivious1DRMinus_def]
  have hmax (x : ℝ) :
      obliviousErratumFeature (x, phiMinus obliviousErratumFeature x) = 3 := by
    rw [psi_phiMinus_eq_max obliviousErratumFeature x]
    norm_num [obliviousErratumFeature]
  simp_rw [hmax]
  have hint : Integrable obliviousErratumFeature obliviousErratumMeasure := by
    refine integrable_bounded_of_continuous obliviousErratumMeasure
      (continuous_of_continuous_coord continuous_obliviousErratumFeature).measurable (B := 3)
      fun ⟨_, u⟩ ↦ ?_
    fin_cases u <;> norm_num [obliviousErratumFeature]
  obtain ⟨_, heq1⟩ :=
    integral_fst_compProd_eq (κ := obliviousErratumKernel) hint
  have hmul :
      ∫ p, obliviousErratumFeature p.1 * 3
          ∂(obliviousErratumMeasure ⊗ₘ obliviousErratumKernel) =
        (∫ p, obliviousErratumFeature p.1
          ∂(obliviousErratumMeasure ⊗ₘ obliviousErratumKernel)) * 3 :=
    integral_mul_const 3 _
  rw [hmul, heq1]
  have hpsi : ∫ z, obliviousErratumFeature z ∂obliviousErratumMeasure = 2 := by
    have hpt (z : ℝ × Fin 2) :
        obliviousErratumFeature z = (if z.2 = 0 then (1 : ℝ) else 3) := rfl
    simp_rw [hpt]
    rw [integral_snd_obliviousErratumMeasure (fun u : Fin 2 ↦ if u = 0 then (1 : ℝ) else 3)]
    norm_num
  rw [hpsi]
  norm_num

/-- **Counterexample to the literal Case 2 sign condition**: under `obliviousErratumKernel` (with
unique invariant probability measure `obliviousErratumMeasure`), bounded continuous nonnegative
`obliviousErratumFeature`, $\gamma = 9/10 \in (0, 1)$, and constant cost $c \equiv -1$, both
literal hypotheses $R < \gamma R_{1,\ominus}$ ($5 < 27/5$) and
$\int \psi(z) c(z) \, d\varpi(z) < 0$ ($-2 < 0$) hold, yet `oblivious1DMeanFlow` has **no** root
in $\mathbb{R}$. -/
theorem erratum_Qprobs_oblivious_case2_counterexample :
    obliviousErratumKernel.Invariant obliviousErratumMeasure ∧
      (∀ μ : Measure (ℝ × Fin 2), IsProbabilityMeasure μ →
        obliviousErratumKernel.Invariant μ → μ = obliviousErratumMeasure) ∧
      oblivious1DR obliviousErratumMeasure obliviousErratumFeature <
        (9 / 10 : ℝ) * oblivious1DRMinus obliviousErratumMeasure obliviousErratumKernel
          obliviousErratumFeature ∧
      ∫ z, obliviousErratumFeature z * (-1 : ℝ) ∂obliviousErratumMeasure < 0 ∧
      ∀ θ : ℝ, oblivious1DMeanFlow obliviousErratumMeasure obliviousErratumKernel
        (fun _ ↦ (-1 : ℝ)) (9 / 10 : ℝ) obliviousErratumFeature θ ≠ 0 := by
  have hInv : obliviousErratumKernel.Invariant obliviousErratumMeasure :=
    (invariant_obliviousErratumKernel_iff obliviousErratumMeasure).mpr rfl
  have hUniq : ∀ μ : Measure (ℝ × Fin 2), IsProbabilityMeasure μ →
      obliviousErratumKernel.Invariant μ → μ = obliviousErratumMeasure :=
    fun μ _ hμ ↦ (invariant_obliviousErratumKernel_iff μ).mp hμ
  have hR : oblivious1DR obliviousErratumMeasure obliviousErratumFeature <
      (9 / 10 : ℝ) * oblivious1DRMinus obliviousErratumMeasure obliviousErratumKernel
        obliviousErratumFeature := by
    rw [obliviousErratum_R_eq, obliviousErratum_RMinus_eq]
    norm_num
  have hInt : Integrable (fun z ↦ obliviousErratumFeature z * (-1 : ℝ))
      obliviousErratumMeasure := by
    refine integrable_bounded_of_continuous obliviousErratumMeasure
      ((continuous_of_continuous_coord continuous_obliviousErratumFeature).measurable.mul
        measurable_const) (B := 3) fun ⟨_, u⟩ ↦ ?_
    fin_cases u <;> norm_num [obliviousErratumFeature]
  have hβ : ∫ z, obliviousErratumFeature z * (-1 : ℝ) ∂obliviousErratumMeasure < 0 := by
    have hpt (z : ℝ × Fin 2) :
        obliviousErratumFeature z * (-1 : ℝ) = (if z.2 = 0 then (-1 : ℝ) else -3) := by
      rcases z with ⟨x, u⟩
      fin_cases u <;> norm_num [obliviousErratumFeature]
    simp_rw [hpt]
    rw [integral_snd_obliviousErratumMeasure
      (fun u : Fin 2 ↦ if u = 0 then (-1 : ℝ) else -3)]
    norm_num
  refine ⟨hInv, hUniq, hR, hβ, ?_⟩
  exact prop_Qprobs_oblivious_case3_repaired hInv (fun _ ↦ (-1 : ℝ)) (by norm_num)
    (by norm_num) continuous_obliviousErratumFeature nonneg_obliviousErratumFeature
    bdd_obliviousErratumFeature hInt hR hβ

/-- **Counterexample to the literal Case 3 sign condition**: under `obliviousErratumKernel` (with
unique invariant probability measure `obliviousErratumMeasure`), bounded continuous nonnegative
`obliviousErratumFeature`, $\gamma = 9/10 \in (0, 1)$, and constant cost $c \equiv 1$, both
literal hypotheses $R < \gamma R_{1,\ominus}$ ($5 < 27/5$) and
$\int \psi(z) c(z) \, d\varpi(z) > 0$ ($2 > 0$) hold, yet `oblivious1DMeanFlow` admits **two**
distinct roots $\theta_1 < 0 < \theta_2$. -/
theorem erratum_Qprobs_oblivious_case3_counterexample :
    obliviousErratumKernel.Invariant obliviousErratumMeasure ∧
      (∀ μ : Measure (ℝ × Fin 2), IsProbabilityMeasure μ →
        obliviousErratumKernel.Invariant μ → μ = obliviousErratumMeasure) ∧
      oblivious1DR obliviousErratumMeasure obliviousErratumFeature <
        (9 / 10 : ℝ) * oblivious1DRMinus obliviousErratumMeasure obliviousErratumKernel
          obliviousErratumFeature ∧
      0 < ∫ z, obliviousErratumFeature z * (1 : ℝ) ∂obliviousErratumMeasure ∧
      ∃ θ₁ < (0 : ℝ), ∃ θ₂ > (0 : ℝ),
        oblivious1DMeanFlow obliviousErratumMeasure obliviousErratumKernel
          (fun _ ↦ (1 : ℝ)) (9 / 10 : ℝ) obliviousErratumFeature θ₁ = 0 ∧
        oblivious1DMeanFlow obliviousErratumMeasure obliviousErratumKernel
          (fun _ ↦ (1 : ℝ)) (9 / 10 : ℝ) obliviousErratumFeature θ₂ = 0 := by
  have hInv : obliviousErratumKernel.Invariant obliviousErratumMeasure :=
    (invariant_obliviousErratumKernel_iff obliviousErratumMeasure).mpr rfl
  have hUniq : ∀ μ : Measure (ℝ × Fin 2), IsProbabilityMeasure μ →
      obliviousErratumKernel.Invariant μ → μ = obliviousErratumMeasure :=
    fun μ _ hμ ↦ (invariant_obliviousErratumKernel_iff μ).mp hμ
  have hR : oblivious1DR obliviousErratumMeasure obliviousErratumFeature <
      (9 / 10 : ℝ) * oblivious1DRMinus obliviousErratumMeasure obliviousErratumKernel
        obliviousErratumFeature := by
    rw [obliviousErratum_R_eq, obliviousErratum_RMinus_eq]
    norm_num
  have hInt : Integrable (fun z ↦ obliviousErratumFeature z * (1 : ℝ))
      obliviousErratumMeasure := by
    refine integrable_bounded_of_continuous obliviousErratumMeasure
      ((continuous_of_continuous_coord continuous_obliviousErratumFeature).measurable.mul
        measurable_const) (B := 3) fun ⟨_, u⟩ ↦ ?_
    fin_cases u <;> norm_num [obliviousErratumFeature]
  have hβ : 0 < ∫ z, obliviousErratumFeature z * (1 : ℝ) ∂obliviousErratumMeasure := by
    have hpt (z : ℝ × Fin 2) :
        obliviousErratumFeature z * (1 : ℝ) = (if z.2 = 0 then (1 : ℝ) else 3) := by
      rcases z with ⟨x, u⟩
      fin_cases u <;> norm_num [obliviousErratumFeature]
    simp_rw [hpt]
    rw [integral_snd_obliviousErratumMeasure
      (fun u : Fin 2 ↦ if u = 0 then (1 : ℝ) else 3)]
    norm_num
  obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hSet, _⟩ :=
    prop_Qprobs_oblivious_case2_repaired hInv (fun _ ↦ (1 : ℝ)) (by norm_num)
      (by norm_num) continuous_obliviousErratumFeature nonneg_obliviousErratumFeature
      bdd_obliviousErratumFeature hInt hR hβ
  have hRoot1 : oblivious1DMeanFlow obliviousErratumMeasure obliviousErratumKernel
      (fun _ ↦ (1 : ℝ)) (9 / 10 : ℝ) obliviousErratumFeature θ₁ = 0 := by
    have hmem : θ₁ ∈ ({θ₁, θ₂} : Set ℝ) := Set.mem_insert θ₁ {θ₂}
    rwa [← hSet] at hmem
  have hRoot2 : oblivious1DMeanFlow obliviousErratumMeasure obliviousErratumKernel
      (fun _ ↦ (1 : ℝ)) (9 / 10 : ℝ) obliviousErratumFeature θ₂ = 0 := by
    have hmem : θ₂ ∈ ({θ₁, θ₂} : Set ℝ) :=
      Set.mem_insert_of_mem θ₁ (Set.mem_singleton θ₂)
    rwa [← hSet] at hmem
  exact ⟨hInv, hUniq, hR, hβ, θ₁, hθ₁, θ₂, hθ₂, hRoot1, hRoot2⟩

end GaussianAR1AndErrata

end Papers.arxiv_2602_06146
