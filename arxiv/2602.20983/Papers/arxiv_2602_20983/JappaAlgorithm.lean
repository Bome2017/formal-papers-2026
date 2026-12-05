module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent
   Metasurfaces", arXiv:2602.20983 (v1), https://arxiv.org/abs/2602.20983. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2602_20983.Defs
public import Papers.arxiv_2602_20983.ScaOptimization

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_20983.ChannelEstimation

/-!
# JAPPA Subproblem Convexity, Algorithm 2 Convergence, Complexity, and Joint Feasibility

Convexity, inner-approximation soundness, self-feasibility, and monotonic objective convergence of
the iterative Joint AP-Mode Selection and Power Allocation (JAPPA) Algorithm 2 under arbitrary
information-receiver pilot sharing `PsetI` (using `sinrConstraintConvexRepaired` and `/ 0`-guarded
AM-GM bounds from `ScaOptimization`), together with real variable/constraint/IPM complexity counts
and a non-degenerate 2-layer passive-SIM pilot-sharing joint feasibility witness, under standard
Lean axioms.

## Main declarations

* `JappaSpace`, `jappaRelaxedFeasibleSet`, `jappaSubproblemFeasibleSet`, `concaveOn_sqrt_mul`,
  `concaveOn_jappaSurrogateObj`.
* `convex_jappaSubproblemFeasibleSet`, `jappaSubproblemFeasibleSet_subset_relaxed`,
  `self_mem_jappaSubproblemFeasibleSet`, `isSwiptOriginFeasible_of_jappaRelaxed_of_binary`,
  `isSwiptOriginFeasibleSim_of_jappaRelaxed_of_binary`, `jappa_algorithm2_monotone_and_convergent`.
* `jappaVarCount`, `jappaLinConstraintCount`, `jappaQuadConstraintCount`, `jappaIpmComplexity`,
  `jappaIpmComplexity_pos`, `finrank_jappaSpace`.
* `intended_domain_joint_swipt_jappa_feasible`.

## Source correspondence (`arXiv:2602.20983v1`)

* Section V-B (`\label{opt:JAP:final}`), Algorithm 2 (`\label{alg1}`), and per-iteration
  interior-point complexity analysis (`\mathcal{O}(\sqrt{A_l + A_q}(A_v + A_l + A_q) A_v^2)`).
* Replaces the literal linear-$q_{k'_i}$ pilot-contamination sum in `\label{eq:ctSINR3}` with the
  `/ 0`-safe squared AM-GM upper bound `sinrConstraintConvexRepaired`, preserving the exact
  variable dimension `jappaVarCount M K_I K_E = M * (K_E + K_I + 1) + K_E` while supporting
  arbitrary pilot-sharing sets `PsetI` and energy-harvesting access points ($a_m = 0$).
-/

public section

namespace Papers.arxiv_2602_20983

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

/-! ### 1. JAPPA Ambient Space, Feasible Sets, and Subproblem Convexity -/

/-- Ambient real vector space of joint AP-mode, power-allocation, and harvested-energy
variables. -/
abbrev JappaSpace (M K_I K_E : ℕ) : Type :=
  (Fin M → ℝ) × (Fin M → Fin K_I → ℝ) × (Fin M → Fin K_E → ℝ) × (Fin K_E → ℝ)

/-- Feasible set of the continuous-mode relaxed SWIPT optimization problem on `JappaSpace`. -/
def jappaRelaxedFeasibleSet {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ) : Set (JappaSpace M K_I K_E) :=
  {x | (∀ ke : Fin K_E, x.2.2.2 ke ≤ nlehHarvestedEnergy phi xi chi
          (averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar
            x.1 x.2.1 x.2.2.1 ke)) ∧
      (∀ ki : Fin K_I, seMin ki ≤ spectralEfficiency tau tauC
          (closedFormSINR rhoD PsetI alphaZF barE x.1 x.2.1 x.2.2.1 ki)) ∧
      (∀ ke : Fin K_E, 0 ≤ x.2.2.2 ke ∧ gammaMin ke ≤ x.2.2.2 ke ∧ x.2.2.2 ke < phi) ∧
      (∀ m : Fin M, (∑ ki : Fin K_I, x.2.1 m ki) ≤ x.1 m ^ 2) ∧
      (∀ m : Fin M, (∑ ke : Fin K_E, x.2.2.1 m ke) ≤ 1 - x.1 m ^ 2) ∧
      (∀ m : Fin M, x.1 m ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ x.2.1 m ki) ∧
      (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ x.2.2.1 m ke)}

theorem jappaRelaxedFeasibleSet_def {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ) :
    jappaRelaxedFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE alphaZF barE
        dBar eBar fBar hBar gammaMin seMin =
      {x | (∀ ke : Fin K_E, x.2.2.2 ke ≤ nlehHarvestedEnergy phi xi chi
              (averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar
                x.1 x.2.1 x.2.2.1 ke)) ∧
          (∀ ki : Fin K_I, seMin ki ≤ spectralEfficiency tau tauC
              (closedFormSINR rhoD PsetI alphaZF barE x.1 x.2.1 x.2.2.1 ki)) ∧
          (∀ ke : Fin K_E, 0 ≤ x.2.2.2 ke ∧ gammaMin ke ≤ x.2.2.2 ke ∧ x.2.2.2 ke < phi) ∧
          (∀ m : Fin M, (∑ ki : Fin K_I, x.2.1 m ki) ≤ x.1 m ^ 2) ∧
          (∀ m : Fin M, (∑ ke : Fin K_E, x.2.2.1 m ke) ≤ 1 - x.1 m ^ 2) ∧
          (∀ m : Fin M, x.1 m ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ x.2.1 m ki) ∧
          (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ x.2.2.1 m ke)} := by rfl

@[simp]
theorem mem_jappaRelaxedFeasibleSet_iff {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ)
    (N : ℕ) (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ) (x : JappaSpace M K_I K_E) :
    x ∈ jappaRelaxedFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE alphaZF barE
        dBar eBar fBar hBar gammaMin seMin ↔
      (∀ ke : Fin K_E, x.2.2.2 ke ≤ nlehHarvestedEnergy phi xi chi
          (averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar
            x.1 x.2.1 x.2.2.1 ke)) ∧
        (∀ ki : Fin K_I, seMin ki ≤ spectralEfficiency tau tauC
          (closedFormSINR rhoD PsetI alphaZF barE x.1 x.2.1 x.2.2.1 ki)) ∧
        (∀ ke : Fin K_E, 0 ≤ x.2.2.2 ke ∧ gammaMin ke ≤ x.2.2.2 ke ∧ x.2.2.2 ke < phi) ∧
        (∀ m : Fin M, (∑ ki : Fin K_I, x.2.1 m ki) ≤ x.1 m ^ 2) ∧
        (∀ m : Fin M, (∑ ke : Fin K_E, x.2.2.1 m ke) ≤ 1 - x.1 m ^ 2) ∧
        (∀ m : Fin M, x.1 m ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ x.2.1 m ki) ∧
        (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ x.2.2.1 m ke) := by rfl

/-- Feasible set $\widehat{\mathcal{F}}(x_0)$ of the convexified JAPPA SCA subproblem around `x0`
for arbitrary pilot-sharing sets `PsetI`, using `sinrConstraintConvexRepaired`. -/
def jappaSubproblemFeasibleSet {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ) (x0 : JappaSpace M K_I K_E) :
    Set (JappaSpace M K_I K_E) :=
  {x | (∀ ke : Fin K_E, heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N PsetE
          dBar eBar fBar hBar x0.1 x0.2.1 x0.2.2.1 x0.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ke) ∧
      (∀ ki : Fin K_I, sinrConstraintConvexRepaired rhoD (sinrThreshold tau tauC (seMin ki))
          PsetI alphaZF barE x0.1 x0.2.1 x0.2.2.1 x.1 x.2.1 x.2.2.1 ki) ∧
      (∀ ke : Fin K_E, 0 ≤ x.2.2.2 ke ∧ gammaMin ke ≤ x.2.2.2 ke ∧ x.2.2.2 ke < phi) ∧
      (∀ m : Fin M, (∑ ki : Fin K_I, x.2.1 m ki) ≤ x0.1 m * (2 * x.1 m - x0.1 m)) ∧
      (∀ m : Fin M, (∑ ke : Fin K_E, x.2.2.1 m ke) ≤ 1 - x.1 m ^ 2) ∧
      (∀ m : Fin M, x.1 m ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ x.2.1 m ki) ∧
      (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ x.2.2.1 m ke)}

theorem jappaSubproblemFeasibleSet_def {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ)
    (N : ℕ) (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ) (x0 : JappaSpace M K_I K_E) :
    jappaSubproblemFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE alphaZF barE
        dBar eBar fBar hBar gammaMin seMin x0 =
      {x | (∀ ke : Fin K_E, heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N PsetE
              dBar eBar fBar hBar x0.1 x0.2.1 x0.2.2.1 x0.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ke) ∧
          (∀ ki : Fin K_I, sinrConstraintConvexRepaired rhoD (sinrThreshold tau tauC (seMin ki))
              PsetI alphaZF barE x0.1 x0.2.1 x0.2.2.1 x.1 x.2.1 x.2.2.1 ki) ∧
          (∀ ke : Fin K_E, 0 ≤ x.2.2.2 ke ∧ gammaMin ke ≤ x.2.2.2 ke ∧ x.2.2.2 ke < phi) ∧
          (∀ m : Fin M, (∑ ki : Fin K_I, x.2.1 m ki) ≤ x0.1 m * (2 * x.1 m - x0.1 m)) ∧
          (∀ m : Fin M, (∑ ke : Fin K_E, x.2.2.1 m ke) ≤ 1 - x.1 m ^ 2) ∧
          (∀ m : Fin M, x.1 m ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ x.2.1 m ki) ∧
          (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ x.2.2.1 m ke)} := by rfl

@[simp]
theorem mem_jappaSubproblemFeasibleSet_iff {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ)
    (N : ℕ) (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ) (x0 x : JappaSpace M K_I K_E) :
    x ∈ jappaSubproblemFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE alphaZF barE
        dBar eBar fBar hBar gammaMin seMin x0 ↔
      (∀ ke : Fin K_E, heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N PsetE
          dBar eBar fBar hBar x0.1 x0.2.1 x0.2.2.1 x0.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ke) ∧
        (∀ ki : Fin K_I, sinrConstraintConvexRepaired rhoD (sinrThreshold tau tauC (seMin ki))
          PsetI alphaZF barE x0.1 x0.2.1 x0.2.2.1 x.1 x.2.1 x.2.2.1 ki) ∧
        (∀ ke : Fin K_E, 0 ≤ x.2.2.2 ke ∧ gammaMin ke ≤ x.2.2.2 ke ∧ x.2.2.2 ke < phi) ∧
        (∀ m : Fin M, (∑ ki : Fin K_I, x.2.1 m ki) ≤ x0.1 m * (2 * x.1 m - x0.1 m)) ∧
        (∀ m : Fin M, (∑ ke : Fin K_E, x.2.2.1 m ke) ≤ 1 - x.1 m ^ 2) ∧
        (∀ m : Fin M, x.1 m ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ x.2.1 m ki) ∧
        (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ x.2.2.1 m ke) := by rfl

/-- Joint concavity of $(u, v) \mapsto \sqrt{u v}$ on $\mathbb{R}_{\geq 0}^2$. -/
theorem concaveOn_sqrt_mul :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 * p.2)) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun p hp q hq t s ht hs _ ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  apply Real.le_sqrt_of_sq_le
  rw [Real.sqrt_mul hp.1, Real.sqrt_mul hq.1]
  have hid : (t * Real.sqrt p.1 ^ 2 + s * Real.sqrt q.1 ^ 2) *
      (t * Real.sqrt p.2 ^ 2 + s * Real.sqrt q.2 ^ 2) -
      (t * (Real.sqrt p.1 * Real.sqrt p.2) + s * (Real.sqrt q.1 * Real.sqrt q.2)) ^ 2 =
      t * s * (Real.sqrt p.1 * Real.sqrt q.2 - Real.sqrt q.1 * Real.sqrt p.2) ^ 2 := by ring
  rw [Real.sq_sqrt hp.1, Real.sq_sqrt hp.2, Real.sq_sqrt hq.1, Real.sq_sqrt hq.2] at hid
  linarith [mul_nonneg (mul_nonneg ht hs)
    (sq_nonneg (Real.sqrt p.1 * Real.sqrt q.2 - Real.sqrt q.1 * Real.sqrt p.2))]

private theorem sq_convex_combo {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) (u v : ℝ) :
    (t * u + s * v) ^ 2 ≤ t * u ^ 2 + s * v ^ 2 := by
  have hid := show (t + s) * (t * u ^ 2 + s * v ^ 2) - (t * u + s * v) ^ 2 =
    t * s * (u - v) ^ 2 by ring
  rw [hts, one_mul] at hid
  linarith [mul_nonneg (mul_nonneg ht hs) (sq_nonneg (u - v))]

/-- Concavity of the affine surrogate objective `jappaSurrogateObj` on `JappaSpace`. -/
theorem concaveOn_jappaSurrogateObj {M K_I K_E : ℕ} (lamPen : ℝ) (a0 : Fin M → ℝ) :
    ConcaveOn ℝ Set.univ
      (fun x : JappaSpace M K_I K_E ↦ jappaSurrogateObj lamPen a0 x.1 x.2.2.2) := by
  refine ⟨convex_univ, fun x _ y _ t s _ _ hts ↦ ?_⟩
  simp only [jappaSurrogateObj_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (∑ m : Fin M, (t * x.1 m + s * y.1 m - a0 m * (2 * (t * x.1 m + s * y.1 m) - a0 m))) =
    t * (∑ m : Fin M, (x.1 m - a0 m * (2 * x.1 m - a0 m))) +
      s * (∑ m : Fin M, (y.1 m - a0 m * (2 * y.1 m - a0 m))) by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by linear_combination -a0 m ^ 2 * hts]
  exact le_of_eq (by ring)

private theorem heAuxLinearZ_combo {M K_I K_E : ℕ} (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ)
    (hBar : Fin M → Fin K_E → ℝ) (t s : ℝ) (xI yI : Fin M → Fin K_I → ℝ)
    (xE yE : Fin M → Fin K_E → ℝ) (m : Fin M) (ke : Fin K_E) :
    heAuxLinearZ N PsetE dBar eBar fBar hBar (t • xI + s • yI) (t • xE + s • yE) m ke =
      t * heAuxLinearZ N PsetE dBar eBar fBar hBar xI xE m ke +
        s * heAuxLinearZ N PsetE dBar eBar fBar hBar yI yE m ke := by
  simp only [heAuxLinearZ_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  ring

private theorem heConstraintConvexEq44_combo {M K_I K_E : ℕ} {tau tauC sigmaSq rhoD phi xi : ℝ}
    (chi : ℝ) (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    {x0 x y : JappaSpace M K_I K_E} {ke : Fin K_E} {t s : ℝ} (htau : tau ≤ tauC)
    (hSig : 0 ≤ sigmaSq) (hRhoD : 0 ≤ rhoD) (hxi : 0 < xi)
    (hy0 : 0 < tildeGamma phi xi chi (x0.2.2.2 ke))
    (hx3 : 0 ≤ x.2.2.2 ke ∧ x.2.2.2 ke < phi) (hy3 : 0 ≤ y.2.2.2 ke ∧ y.2.2.2 ke < phi)
    (hx : heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N PsetE dBar eBar fBar hBar
      x0.1 x0.2.1 x0.2.2.1 x0.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ke)
    (hy : heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N PsetE dBar eBar fBar hBar
      x0.1 x0.2.1 x0.2.2.1 x0.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ke)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N PsetE dBar eBar fBar hBar
      x0.1 x0.2.1 x0.2.2.1 x0.2.2.2 (t • x.1 + s • y.1) (t • x.2.1 + s • y.2.1)
      (t • x.2.2.1 + s • y.2.2.1) (t • x.2.2.2 + s • y.2.2.2) ke := by
  have hZ := fun m ↦
    heAuxLinearZ_combo N PsetE dBar eBar fBar hBar t s x.2.1 y.2.1 x.2.2.1 y.2.2.1 m ke
  have hxi_ub := (convexOn_nlehInverseUpper phi chi hxi hy0).2
    (tildeGamma_mem_Ioo xi chi hx3.1 hx3.2) (tildeGamma_mem_Ioo xi chi hy3.1 hy3.2) ht hs hts
  simp only [smul_eq_mul] at hxi_ub
  rw [← show tildeGamma phi xi chi (t * x.2.2.2 ke + s * y.2.2.2 ke) =
      t * tildeGamma phi xi chi (x.2.2.2 ke) + s * tildeGamma phi xi chi (y.2.2.2 ke) by
    simp only [tildeGamma_apply]; linear_combination -(phi * nlehOmega xi chi) * hts] at hxi_ub
  have hsq :
      (∑ m : Fin M, (t * x.1 m + s * y.1 m - heAuxLinearZ N PsetE dBar eBar fBar hBar
        (t • x.2.1 + s • y.2.1) (t • x.2.2.1 + s • y.2.2.1) m ke) ^ 2) ≤
      t * (∑ m : Fin M, (x.1 m - heAuxLinearZ N PsetE dBar eBar fBar hBar x.2.1 x.2.2.1 m ke) ^ 2) +
        s * (∑ m : Fin M,
          (y.1 m - heAuxLinearZ N PsetE dBar eBar fBar hBar y.2.1 y.2.2.1 m ke) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ by
      rw [hZ m]
      exact (sq_convex_combo ht hs hts _ _).trans_eq' (by ring)
  rw [heConstraintConvexEq44_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show heBaseESum PsetE dBar eBar fBar (t • x.2.2.1 + s • y.2.2.1) ke =
      t * heBaseESum PsetE dBar eBar fBar x.2.2.1 ke +
        s * heBaseESum PsetE dBar eBar fBar y.2.2.1 ke by
      simp only [heBaseESum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring,
    show (∑ m : Fin M, (x0.1 m + heAuxLinearZ N PsetE dBar eBar fBar hBar x0.2.1 x0.2.2.1 m ke) *
        (2 * (t * x.1 m + s * y.1 m + heAuxLinearZ N PsetE dBar eBar fBar hBar
        (t • x.2.1 + s • y.2.1) (t • x.2.2.1 + s • y.2.2.1) m ke) - x0.1 m -
        heAuxLinearZ N PsetE dBar eBar fBar hBar x0.2.1 x0.2.2.1 m ke)) =
      t * (∑ m : Fin M, (x0.1 m + heAuxLinearZ N PsetE dBar eBar fBar hBar x0.2.1 x0.2.2.1 m ke) *
        (2 * (x.1 m + heAuxLinearZ N PsetE dBar eBar fBar hBar x.2.1 x.2.2.1 m ke) - x0.1 m -
        heAuxLinearZ N PsetE dBar eBar fBar hBar x0.2.1 x0.2.2.1 m ke)) +
      s * (∑ m : Fin M, (x0.1 m + heAuxLinearZ N PsetE dBar eBar fBar hBar x0.2.1 x0.2.2.1 m ke) *
        (2 * (y.1 m + heAuxLinearZ N PsetE dBar eBar fBar hBar y.2.1 y.2.2.1 m ke) - x0.1 m -
        heAuxLinearZ N PsetE dBar eBar fBar hBar x0.2.1 x0.2.2.1 m ke)) by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hZ m]
      linear_combination
        (x0.1 m + heAuxLinearZ N PsetE dBar eBar fBar hBar x0.2.1 x0.2.2.1 m ke) ^ 2 * hts]
  linarith [add_le_add (mul_le_mul_of_nonneg_left hx ht) (mul_le_mul_of_nonneg_left hy hs),
    congrArg (4 * (tauC - tau) * sigmaSq * ·) hts,
    mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (sub_nonneg.mpr htau) hSig) hRhoD)]

private theorem sinrConstraintConvexRepaired_combo {M K_I K_E : ℕ} {rhoD sinrTh : ℝ}
    {PsetI : Fin K_I → Finset (Fin K_I)} {alphaZF barE : Fin M → Fin K_I → ℝ}
    {x0 x y : JappaSpace M K_I K_E} {ki : Fin K_I} {t s : ℝ} (hRhoD : 0 ≤ rhoD) (hT : 0 < sinrTh)
    (hAlpha : ∀ m : Fin M, 0 ≤ alphaZF m ki) (hBarE : ∀ m : Fin M, 0 ≤ barE m ki)
    (hx6 : ∀ m : Fin M, 0 ≤ x.1 m) (hx7 : ∀ m : Fin M, 0 ≤ x.2.1 m ki)
    (hy6 : ∀ m : Fin M, 0 ≤ y.1 m) (hy7 : ∀ m : Fin M, 0 ≤ y.2.1 m ki)
    (hx : sinrConstraintConvexRepaired rhoD sinrTh PsetI alphaZF barE
      x0.1 x0.2.1 x0.2.2.1 x.1 x.2.1 x.2.2.1 ki)
    (hy : sinrConstraintConvexRepaired rhoD sinrTh PsetI alphaZF barE
      x0.1 x0.2.1 x0.2.2.1 y.1 y.2.1 y.2.2.1 ki)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    sinrConstraintConvexRepaired rhoD sinrTh PsetI alphaZF barE x0.1 x0.2.1 x0.2.2.1
      (t • x.1 + s • y.1) (t • x.2.1 + s • y.2.1) (t • x.2.2.1 + s • y.2.2.1) ki := by
  have hq0 : 0 ≤ qTerm alphaZF x0.1 x0.2.1 ki := qTerm_nonneg x0.1 x0.2.1 hAlpha
  have hq_mul := mul_le_mul_of_nonneg_left (by
    simp only [qTerm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hc := concaveOn_sqrt_mul.2 (x := (x.1 m, x.2.1 m ki)) ⟨hx6 m, hx7 m⟩
      (y := (y.1 m, y.2.1 m ki)) ⟨hy6 m, hy7 m⟩ ht hs hts
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    linarith [mul_le_mul_of_nonneg_left hc (hAlpha m)] :
    t * qTerm alphaZF x.1 x.2.1 ki + s * qTerm alphaZF y.1 y.2.1 ki ≤
      qTerm alphaZF (t • x.1 + s • y.1) (t • x.2.1 + s • y.2.1) ki)
    (by positivity : 0 ≤ 2 * (4 * rhoD * qTerm alphaZF x0.1 x0.2.1 ki / sinrTh))
  have hpc_sq :
      (∑ ki' ∈ (PsetI ki).erase ki,
        (qTermLinearUpper alphaZF x0.1 x0.2.1 (t • x.1 + s • y.1)
          (t • x.2.1 + s • y.2.1) ki') ^ 2) ≤
      t * (∑ ki' ∈ (PsetI ki).erase ki,
          (qTermLinearUpper alphaZF x0.1 x0.2.1 x.1 x.2.1 ki') ^ 2) +
        s * (∑ ki' ∈ (PsetI ki).erase ki,
          (qTermLinearUpper alphaZF x0.1 x0.2.1 y.1 y.2.1 ki') ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ki' _ ↦ ?_
    rw [qTermLinearUpper_linear]
    exact sq_convex_combo ht hs hts _ _
  have hom_lin : ∀ m : Fin M,
      omegaDiff (t • x.2.1 + s • y.2.1) (t • x.2.2.1 + s • y.2.2.1) m =
        t * omegaDiff x.2.1 x.2.2.1 m + s * omegaDiff y.2.1 y.2.2.1 m := fun m ↦ by
    simp only [omegaDiff_apply, etaISum_apply, etaESum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hom_sq : (∑ m : Fin M, barE m ki * (t * x.1 m + s * y.1 m +
      omegaDiff (t • x.2.1 + s • y.2.1) (t • x.2.2.1 + s • y.2.2.1) m) ^ 2) ≤
      t * (∑ m : Fin M, barE m ki * (x.1 m + omegaDiff x.2.1 x.2.2.1 m) ^ 2) +
        s * (∑ m : Fin M, barE m ki * (y.1 m + omegaDiff y.2.1 y.2.2.1 m) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [hom_lin m, show t * x.1 m + s * y.1 m +
        (t * omegaDiff x.2.1 x.2.2.1 m + s * omegaDiff y.2.1 y.2.2.1 m) =
      t * (x.1 m + omegaDiff x.2.1 x.2.2.1 m) + s * (y.1 m + omegaDiff y.2.1 y.2.2.1 m) by ring]
    linarith [mul_le_mul_of_nonneg_left (sq_convex_combo ht hs hts
      (x.1 m + omegaDiff x.2.1 x.2.2.1 m) (y.1 m + omegaDiff y.2.1 y.2.2.1 m)) (hBarE m)]
  rw [sinrConstraintConvexRepaired_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ m : Fin M, etaESum (t • x.2.2.1 + s • y.2.2.1) m * barE m ki) =
      t * (∑ m : Fin M, etaESum x.2.2.1 m * barE m ki) +
        s * (∑ m : Fin M, etaESum y.2.2.1 m * barE m ki) by
      simp only [etaESum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul]; ring,
    show (∑ m : Fin M, barE m ki * (x0.1 m - omegaDiff x0.2.1 x0.2.2.1 m) *
        (2 * (t * x.1 m + s * y.1 m - omegaDiff (t • x.2.1 + s • y.2.1)
          (t • x.2.2.1 + s • y.2.2.1) m) - (x0.1 m - omegaDiff x0.2.1 x0.2.2.1 m))) =
      t * (∑ m : Fin M, barE m ki * (x0.1 m - omegaDiff x0.2.1 x0.2.2.1 m) *
        (2 * (x.1 m - omegaDiff x.2.1 x.2.2.1 m) - (x0.1 m - omegaDiff x0.2.1 x0.2.2.1 m))) +
      s * (∑ m : Fin M, barE m ki * (x0.1 m - omegaDiff x0.2.1 x0.2.2.1 m) *
        (2 * (y.1 m - omegaDiff y.2.1 y.2.2.1 m) - (x0.1 m - omegaDiff x0.2.1 x0.2.2.1 m))) by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hom_lin m]
      linear_combination barE m ki * (x0.1 m - omegaDiff x0.2.1 x0.2.2.1 m) ^ 2 * hts]
  linarith [add_le_add (mul_le_mul_of_nonneg_left hx ht) (mul_le_mul_of_nonneg_left hy hs),
    congrArg ((4 : ℝ) * ·) hts,
    congrArg (· * ((4 * rhoD * qTerm alphaZF x0.1 x0.2.1 ki / sinrTh) *
      qTerm alphaZF x0.1 x0.2.1 ki)) hts,
    mul_le_mul_of_nonneg_left hpc_sq (by positivity : 0 ≤ 4 * rhoD),
    mul_le_mul_of_nonneg_left hom_sq hRhoD]

/-- Convexity of `jappaSubproblemFeasibleSet` on `JappaSpace` for arbitrary IR pilot-sharing sets
`PsetI` and arbitrary expansion points `x0`. -/
theorem convex_jappaSubproblemFeasibleSet {M K_I K_E : ℕ} {tau tauC sigmaSq rhoD phi xi : ℝ}
    (chi : ℝ) (N : ℕ) (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    {alphaZF barE : Fin M → Fin K_I → ℝ} (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) {seMin : Fin K_I → ℝ} {x0 : JappaSpace M K_I K_E}
    (htau0 : 0 ≤ tau) (htau : tau < tauC) (hSig : 0 ≤ sigmaSq) (hRhoD : 0 ≤ rhoD)
    (hxi : 0 < xi) (hSePos : ∀ ki : Fin K_I, 0 < seMin ki)
    (hAlpha : ∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ alphaZF m ki)
    (hBarE : ∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ barE m ki)
    (hy0 : ∀ ke : Fin K_E, 0 < tildeGamma phi xi chi (x0.2.2.2 ke)) :
    Convex ℝ (jappaSubproblemFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      alphaZF barE dBar eBar fBar hBar gammaMin seMin x0) := by
  intro x hx y hy t s ht hs hts
  rw [mem_jappaSubproblemFeasibleSet_iff] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩ := hy
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  refine ⟨fun ke ↦ heConstraintConvexEq44_combo chi N PsetE dBar eBar fBar hBar htau.le hSig
      hRhoD hxi (hy0 ke) ⟨(hx3 ke).1, (hx3 ke).2.2⟩ ⟨(hy3 ke).1, (hy3 ke).2.2⟩ (hx1 ke)
      (hy1 ke) ht hs hts,
    fun ki ↦ sinrConstraintConvexRepaired_combo hRhoD (sinrThreshold_pos htau0 htau (hSePos ki))
      (fun m ↦ hAlpha m ki) (fun m ↦ hBarE m ki) (fun m ↦ (hx6 m).1) (fun m ↦ hx7 m ki)
      (fun m ↦ (hy6 m).1) (fun m ↦ hy7 m ki) (hx2 ki) (hy2 ki) ht hs hts,
    fun ke ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_,
    fun m ki ↦ add_nonneg (mul_nonneg ht (hx7 m ki)) (mul_nonneg hs (hy7 m ki)),
    fun m ke ↦ add_nonneg (mul_nonneg ht (hx8 m ke)) (mul_nonneg hs (hy8 m ke))⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hg := congrArg (gammaMin ke * ·) hts
    have hp := congrArg (phi * ·) hts
    refine ⟨add_nonneg (mul_nonneg ht (hx3 ke).1) (mul_nonneg hs (hy3 ke).1), ?_, ?_⟩
    · linarith
        [mul_le_mul_of_nonneg_left (hx3 ke).2.1 ht, mul_le_mul_of_nonneg_left (hy3 ke).2.1 hs]
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp only [zero_mul, zero_add] at hts ⊢
        rw [hts, one_mul]
        exact (hy3 ke).2.2
      · linarith [mul_lt_mul_of_pos_left (hx3 ke).2.2 ht_pos,
          mul_le_mul_of_nonneg_left (hy3 ke).2.2.le hs]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [congrArg (x0.1 m ^ 2 * ·) hts,
      mul_le_mul_of_nonneg_left (hx4 m) ht, mul_le_mul_of_nonneg_left (hy4 m) hs]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hx5 m) ht, mul_le_mul_of_nonneg_left (hy5 m) hs,
      sq_convex_combo ht hs hts (x.1 m) (y.1 m)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ht (hx6 m).1) (mul_nonneg hs (hy6 m).1), by
      linarith [mul_le_mul_of_nonneg_left (hx6 m).2 ht, mul_le_mul_of_nonneg_left (hy6 m).2 hs]⟩

/-! ### 2. Inner-Approximation Soundness, Self-Feasibility, and Algorithm 2 Convergence -/

/-- Inner-approximation soundness $\widehat{\mathcal{F}}(x_0) \subseteq
\mathcal{F}_{\mathrm{rel}}$ for arbitrary pilot-sharing sets `PsetI` and arbitrary expansion
points `x0`. -/
theorem jappaSubproblemFeasibleSet_subset_relaxed {M K_I K_E : ℕ}
    {tau tauC sigmaSq rhoD phi xi : ℝ} (chi : ℝ) (N : ℕ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    {alphaZF barE : Fin M → Fin K_I → ℝ} (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) {seMin : Fin K_I → ℝ} {x0 x : JappaSpace M K_I K_E}
    (htau0 : 0 ≤ tau) (htau : tau < tauC) (hSig : 0 ≤ sigmaSq) (hRhoD : 0 < rhoD)
    (hxi : 0 < xi) (hSePos : ∀ ki : Fin K_I, 0 < seMin ki)
    (hAlpha : ∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ alphaZF m ki)
    (hBarE : ∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ barE m ki)
    (heps0 : ∀ ke : Fin K_E, 0 ≤ x0.2.2.2 ke ∧ x0.2.2.2 ke < phi)
    (hx : x ∈ jappaSubproblemFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      alphaZF barE dBar eBar fBar hBar gammaMin seMin x0) :
    x ∈ jappaRelaxedFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      alphaZF barE dBar eBar fBar hBar gammaMin seMin := by
  rw [mem_jappaSubproblemFeasibleSet_iff] at hx
  rw [mem_jappaRelaxedFeasibleSet_iff]
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8⟩ := hx
  refine ⟨fun ke ↦ heConstraintConvexEq44_imp_he_ge chi N PsetE dBar eBar fBar hBar
      x0.1 x0.2.1 x0.2.2.1 x0.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ke htau.le hSig hRhoD hxi
      (heps0 ke).1 (heps0 ke).2 (hx3 ke).1 (hx3 ke).2.2 (hx1 ke),
    fun ki ↦ ?_, hx3, fun m ↦ (hx4 m).trans (tangent_quad_le_sq (x.1 m) (x0.1 m)),
    hx5, hx6, hx7, hx8⟩
  have hTpos := sinrThreshold_pos htau0 htau (hSePos ki)
  have hsinr := sinrConstraintConvexRepaired_imp_closedFormSINR_ge hRhoD.le hTpos hAlpha
    (fun m ↦ hBarE m ki) hx6 hx7 hx8 (hx2 ki)
  exact (spectralEfficiency_ge_iff_sinr_ge (seMin ki) htau0 htau (by linarith)).mpr hsinr

/-- Tight self-feasibility $x_0 \in \mathcal{F}_{\mathrm{rel}} \implies x_0 \in
\widehat{\mathcal{F}}(x_0)$ for arbitrary pilot-sharing sets `PsetI`: energy-harvesting access
points ($a_0 m = 0$) automatically satisfy `etaI0 m ki' = 0` from the relaxed power bound, while
active information access points ($a_0 m > 0$) satisfy `hPilotActive` (which is vacuous under
orthogonal pilots). -/
theorem self_mem_jappaSubproblemFeasibleSet {M K_I K_E : ℕ} {tau tauC sigmaSq rhoD phi xi : ℝ}
    (chi : ℝ) (N : ℕ) {PsetI : Fin K_I → Finset (Fin K_I)} (PsetE : Fin K_E → Finset (Fin K_E))
    {alphaZF barE : Fin M → Fin K_I → ℝ} (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) {seMin : Fin K_I → ℝ} {x0 : JappaSpace M K_I K_E}
    (htau0 : 0 ≤ tau) (htau : tau < tauC) (hRhoD : 0 < rhoD) (hxi : 0 < xi)
    (hSePos : ∀ ki : Fin K_I, 0 < seMin ki)
    (hAlpha : ∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ alphaZF m ki)
    (hBarE : ∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ barE m ki)
    (hPilotActive : ∀ m : Fin M, 0 < x0.1 m → ∀ ki : Fin K_I,
      ∀ ki' ∈ (PsetI ki).erase ki, 0 < x0.2.1 m ki')
    (hx0 : x0 ∈ jappaRelaxedFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      alphaZF barE dBar eBar fBar hBar gammaMin seMin) :
    x0 ∈ jappaSubproblemFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      alphaZF barE dBar eBar fBar hBar gammaMin seMin x0 := by
  rw [mem_jappaRelaxedFeasibleSet_iff] at hx0
  rw [mem_jappaSubproblemFeasibleSet_iff]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx0
  refine ⟨fun ke ↦ ?_, fun ki ↦ ?_, h3, fun m ↦ (h4 m).trans_eq (by ring), h5, h6, h7, h8⟩
  · rw [heConstraintConvexEq44_self_iff phi xi chi N PsetE dBar eBar fBar hBar
      x0.1 x0.2.1 x0.2.2.1 x0.2.2.2 ke hRhoD.ne']
    exact (he_ge_iff_rf_ge_nlehInverse chi hxi (h3 ke).1 (h3 ke).2.2).mp (h1 ke)
  · have hsinr_nn := closedFormSINR_nonneg (PsetI := PsetI) (alphaZF := alphaZF)
      hRhoD.le (fun m ↦ hBarE m ki) h6 h7 h8
    have hSelf : ∀ ki' ∈ (PsetI ki).erase ki, ∀ m : Fin M,
        (x0.1 m = 0 ∧ x0.2.1 m ki' = 0) ∨ (0 < x0.1 m ∧ 0 < x0.2.1 m ki') := by
      intro ki' hki' m
      rcases eq_or_lt_of_le (h6 m).1 with h0 | hpos
      · left
        have hsum0 : (∑ j : Fin K_I, x0.2.1 m j) ≤ 0 := by
          have := h4 m
          rw [← h0] at this
          simpa using this
        have hle0 : x0.2.1 m ki' ≤ 0 :=
          (Finset.single_le_sum (fun j _ ↦ h7 m j) (Finset.mem_univ ki')).trans hsum0
        exact ⟨h0.symm, le_antisymm hle0 (h7 m ki')⟩
      · exact Or.inr ⟨hpos, hPilotActive m hpos ki ki' hki'⟩
    rw [sinrConstraintConvexRepaired_self_iff hRhoD.le
      (sinrThreshold_pos htau0 htau (hSePos ki)) hAlpha (fun m ↦ hBarE m ki) h6 h7 h8 hSelf]
    exact (spectralEfficiency_ge_iff_sinr_ge (seMin ki) htau0 htau (by linarith)).mp (h2 ki)

/-- Binary-mode points in `jappaRelaxedFeasibleSet` satisfy `IsSwiptOriginFeasible`, where `L`
denotes the total number of SIM metasurface layers (`Fin L`, i.e., `L = L' + 1` when coupled to
an `(L' + 1)`-layer cascade `simCascadeMatrixAll`). -/
theorem isSwiptOriginFeasible_of_jappaRelaxed_of_binary {M K_I K_E L S : ℕ}
    {tau tauC sigmaSq rhoD phi xi chi : ℝ} {N : ℕ} {PsetI : Fin K_I → Finset (Fin K_I)}
    {PsetE : Fin K_E → Finset (Fin K_E)} {alphaZF barE : Fin M → Fin K_I → ℝ}
    {dBar : Fin M → Fin K_E → ℝ} {eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ}
    {hBar : Fin M → Fin K_E → ℝ} {gammaMin : Fin K_E → ℝ} {seMin : Fin K_I → ℝ}
    {x : JappaSpace M K_I K_E} {theta : Fin M → Fin L → Fin S → ℝ}
    (hx : x ∈ jappaRelaxedFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      alphaZF barE dBar eBar fBar hBar gammaMin seMin)
    (hBin : ∀ m : Fin M, x.1 m = 0 ∨ x.1 m = 1)
    (hTheta : ∀ m : Fin M, ∀ l : Fin L, ∀ s : Fin S, 0 ≤ theta m l s ∧ theta m l s ≤ 2 * Real.pi) :
    IsSwiptOriginFeasible tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      alphaZF barE dBar eBar fBar hBar gammaMin seMin x.1 x.2.1 x.2.2.1 theta := by
  rw [mem_jappaRelaxedFeasibleSet_iff] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx
  rw [isSwiptOriginFeasible_iff]
  exact ⟨fun ke ↦ (h3 ke).2.1.trans (h1 ke), h2,
    fun m ↦ power_budget_of_relaxed_power_constraints (h6 m) (h4 m) (h5 m), h7, h8, hBin, hTheta⟩

/-- Phase-coupled bridge: binary-mode points in `jappaRelaxedFeasibleSet` evaluated on the
`(L + 1)`-layer SIM coefficients induced by `simCascadeMatrixAll` satisfy
`IsSwiptOriginFeasibleSim`. -/
theorem isSwiptOriginFeasibleSim_of_jappaRelaxed_of_binary {M K_I K_E L S N : ℕ}
    {H₁ : Fin M → Matrix (Fin S) (Fin N) ℂ} {H : Fin M → Fin L → Matrix (Fin S) (Fin S) ℂ}
    {tau tauC sigmaSq rhoD rhoU phi xi chi kappa : ℝ}
    {PsetI : Fin K_I → Finset (Fin K_I)} {PsetE : Fin K_E → Finset (Fin K_E)}
    {barBetaI : Fin M → Fin K_I → ℝ} {barBetaE : Fin M → Fin K_E → ℝ}
    {zBarI : Fin M → Fin K_I → Fin S → ℂ} {zBarE : Fin M → Fin K_E → Fin S → ℂ}
    {gammaMin : Fin K_E → ℝ} {seMin : Fin K_I → ℝ}
    {x : JappaSpace M K_I K_E} {theta : Fin M → Fin (L + 1) → Fin S → ℝ}
    (hx : x ∈ jappaRelaxedFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      (fun m ki ↦ alphaZFApprox kappa (barBetaI m) (Matrix.of fun s ki' ↦ zBarI m ki' s)
        (simCascadeMatrixAll (H₁ m) (H m) (theta m)) ki)
      (fun m ki ↦ closedFormErrorVar tau rhoU sigmaSq (barBetaI m ki)
        (∑ ki' ∈ PsetI ki, barBetaI m ki') (simCascadeMatrixAll (H₁ m) (H m) (theta m)))
      (fun m ke ↦ heSelfCoeff
        (alphaPMRTApprox kappa (barBetaE m) (Matrix.of fun s ke' ↦ zBarE m ke' s)
          (simCascadeMatrixAll (H₁ m) (H m) (theta m)) ke)
        kappa (barBetaE m ke) (simCascadeMatrixAll (H₁ m) (H m) (theta m)) (zBarE m ke)
        (mmseGamma tau rhoU sigmaSq (barBetaE m ke) (∑ ke' ∈ PsetE ke, barBetaE m ke')
          (simCascadeMatrixAll (H₁ m) (H m) (theta m)))
        (fourthMomentSelf
          (losChannelMean (barBetaE m ke) kappa
            (simCascadeMatrixAll (H₁ m) (H m) (theta m)) (zBarE m ke))
          (mmseEstCovMatrix tau rhoU sigmaSq (barBetaE m ke) (∑ ke' ∈ PsetE ke, barBetaE m ke')
            (simCascadeMatrixAll (H₁ m) (H m) (theta m)))))
      (fun m ke ke' ↦ hePilotCrossCoeff
        (alphaPMRTApprox kappa (barBetaE m) (Matrix.of fun s ke'' ↦ zBarE m ke'' s)
          (simCascadeMatrixAll (H₁ m) (H m) (theta m)) ke')
        kappa (barBetaE m ke) (barBetaE m ke') (simCascadeMatrixAll (H₁ m) (H m) (theta m))
        (zBarE m ke')
        (mmseGamma tau rhoU sigmaSq (barBetaE m ke) (∑ j ∈ PsetE ke, barBetaE m j)
          (simCascadeMatrixAll (H₁ m) (H m) (theta m)))
        (mmseGamma tau rhoU sigmaSq (barBetaE m ke') (∑ j ∈ PsetE ke', barBetaE m j)
          (simCascadeMatrixAll (H₁ m) (H m) (theta m)))
        (fourthMomentPilotCross (barBetaE m ke) (barBetaE m ke')
          (losChannelMean (barBetaE m ke) kappa
            (simCascadeMatrixAll (H₁ m) (H m) (theta m)) (zBarE m ke))
          (losChannelMean (barBetaE m ke') kappa
            (simCascadeMatrixAll (H₁ m) (H m) (theta m)) (zBarE m ke'))
          (mmseEstCovMatrix tau rhoU sigmaSq (barBetaE m ke) (∑ j ∈ PsetE ke, barBetaE m j)
            (simCascadeMatrixAll (H₁ m) (H m) (theta m)))))
      (fun m ke ke' ↦ heOrthCrossCoeff
        (alphaPMRTApprox kappa (barBetaE m) (Matrix.of fun s ke'' ↦ zBarE m ke'' s)
          (simCascadeMatrixAll (H₁ m) (H m) (theta m)) ke')
        kappa (barBetaE m ke) (barBetaE m ke') (simCascadeMatrixAll (H₁ m) (H m) (theta m))
        (zBarE m ke) (zBarE m ke')
        (mmseGamma tau rhoU sigmaSq (barBetaE m ke') (∑ j ∈ PsetE ke', barBetaE m j)
          (simCascadeMatrixAll (H₁ m) (H m) (theta m))))
      (fun m ke ↦ heIrCrossCoeff kappa (barBetaE m ke)
        (simCascadeMatrixAll (H₁ m) (H m) (theta m)) (zBarE m ke))
      gammaMin seMin)
    (hBin : ∀ m : Fin M, x.1 m = 0 ∨ x.1 m = 1)
    (hTheta : ∀ m : Fin M, ∀ l : Fin (L + 1), ∀ s : Fin S,
      0 ≤ theta m l s ∧ theta m l s ≤ 2 * Real.pi) :
    IsSwiptOriginFeasibleSim H₁ H tau tauC sigmaSq rhoD rhoU phi xi chi kappa
      PsetI PsetE barBetaI barBetaE zBarI zBarE gammaMin seMin x.1 x.2.1 x.2.2.1 theta := by
  rw [isSwiptOriginFeasibleSim_iff]
  exact isSwiptOriginFeasible_of_jappaRelaxed_of_binary hx hBin hTheta

/-- Monotonic improvement and objective convergence of the iterative JAPPA Algorithm 2 sequence
for arbitrary pilot-sharing sets `PsetI`. -/
theorem jappa_algorithm2_monotone_and_convergent {M K_I K_E : ℕ}
    {tau tauC sigmaSq rhoD phi xi : ℝ} (chi : ℝ) (N : ℕ)
    {PsetI : Fin K_I → Finset (Fin K_I)} (PsetE : Fin K_E → Finset (Fin K_E))
    {alphaZF barE : Fin M → Fin K_I → ℝ} (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) {seMin : Fin K_I → ℝ} {lamPen : ℝ}
    (x : ℕ → JappaSpace M K_I K_E) (htau0 : 0 ≤ tau) (htau : tau < tauC)
    (hSig : 0 ≤ sigmaSq) (hRhoD : 0 < rhoD) (hxi : 0 < xi)
    (hSePos : ∀ ki : Fin K_I, 0 < seMin ki)
    (hAlpha : ∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ alphaZF m ki)
    (hBarE : ∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ barE m ki) (hlam : 0 ≤ lamPen)
    (hPilotActive : ∀ n : ℕ, ∀ m : Fin M, 0 < (x n).1 m → ∀ ki : Fin K_I,
      ∀ ki' ∈ (PsetI ki).erase ki, 0 < (x n).2.1 m ki')
    (hInit : x 0 ∈ jappaRelaxedFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
      alphaZF barE dBar eBar fBar hBar gammaMin seMin)
    (hStepFeas : ∀ n : ℕ, x (n + 1) ∈ jappaSubproblemFeasibleSet tau tauC sigmaSq rhoD phi xi chi
      N PsetI PsetE alphaZF barE dBar eBar fBar hBar gammaMin seMin (x n))
    (hStepOpt : ∀ n : ℕ, ∀ y ∈ jappaSubproblemFeasibleSet tau tauC sigmaSq rhoD phi xi chi N
      PsetI PsetE alphaZF barE dBar eBar fBar hBar gammaMin seMin (x n),
      jappaSurrogateObj lamPen (x n).1 y.1 y.2.2.2 ≤
        jappaSurrogateObj lamPen (x n).1 (x (n + 1)).1 (x (n + 1)).2.2.2) :
    (∀ n : ℕ, x n ∈ jappaRelaxedFeasibleSet tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
        alphaZF barE dBar eBar fBar hBar gammaMin seMin) ∧
      Monotone (fun n : ℕ ↦ jappaPenalizedObj lamPen (x n).1 (x n).2.2.2) ∧
      (∀ n : ℕ, jappaPenalizedObj lamPen (x n).1 (x n).2.2.2 ≤ (K_E : ℝ) * phi) ∧
      ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ jappaPenalizedObj lamPen (x n).1 (x n).2.2.2)
        Filter.atTop (nhds L) := by
  have hRel : ∀ n : ℕ, x n ∈ jappaRelaxedFeasibleSet tau tauC sigmaSq rhoD phi xi chi N
      PsetI PsetE alphaZF barE dBar eBar fBar hBar gammaMin seMin := fun n ↦ by
    induction n with
    | zero => exact hInit
    | succ n ih =>
      have h3 := (mem_jappaRelaxedFeasibleSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp ih
      exact jappaSubproblemFeasibleSet_subset_relaxed chi N PsetI PsetE dBar eBar fBar hBar
        gammaMin htau0 htau hSig hRhoD hxi hSePos hAlpha hBarE
        (fun ke ↦ ⟨(h3.2.2.1 ke).1, (h3.2.2.1 ke).2.2⟩) (hStepFeas n)
  have hMono : Monotone (fun n : ℕ ↦ jappaPenalizedObj lamPen (x n).1 (x n).2.2.2) :=
    monotone_nat_of_le_succ fun n ↦ by
      calc jappaPenalizedObj lamPen (x n).1 (x n).2.2.2
          = jappaSurrogateObj lamPen (x n).1 (x n).1 (x n).2.2.2 :=
              (jappaSurrogateObj_self _ _ _).symm
        _ ≤ jappaSurrogateObj lamPen (x n).1 (x (n + 1)).1 (x (n + 1)).2.2.2 :=
              hStepOpt n (x n) (self_mem_jappaSubproblemFeasibleSet chi N PsetE dBar eBar fBar
                hBar gammaMin htau0 htau hRhoD hxi hSePos hAlpha hBarE (hPilotActive n) (hRel n))
        _ ≤ jappaPenalizedObj lamPen (x (n + 1)).1 (x (n + 1)).2.2.2 :=
              jappaSurrogateObj_le_jappaPenalizedObj _ _ _ hlam
  have hBdd : ∀ n : ℕ, jappaPenalizedObj lamPen (x n).1 (x n).2.2.2 ≤ (K_E : ℝ) * phi := by
    intro n
    have hn := (mem_jappaRelaxedFeasibleSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hRel n)
    rw [jappaPenalizedObj_apply]
    have heps : (∑ ke : Fin K_E, (x n).2.2.2 ke) ≤ (K_E : ℝ) * phi :=
      (Finset.sum_le_sum fun ke _ ↦ (hn.2.2.1 ke).2.2.le).trans_eq (by simp)
    have hpen : 0 ≤ lamPen * ∑ m : Fin M, ((x n).1 m - (x n).1 m ^ 2) := mul_nonneg hlam
      (Finset.sum_nonneg fun m _ ↦ by
        have ha := hn.2.2.2.2.2.1 m
        linarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)])
    linarith
  exact ⟨hRel, hMono, hBdd, _,
    tendsto_atTop_ciSup hMono ⟨(K_E : ℝ) * phi, by rintro _ ⟨n, rfl⟩; exact hBdd n⟩⟩

/-! ### 3. JAPPA Variable, Constraint, and Per-Iteration IPM Complexity Counts -/

/-- Real scalar variable count $A_v = M(K_{\mathtt{E}} + K_{\mathtt{I}} + 1) + K_{\mathtt{E}}$. -/
def jappaVarCount (M K_I K_E : ℕ) : ℕ := M * (K_E + K_I + 1) + K_E

theorem jappaVarCount_def : jappaVarCount = fun M K_I K_E ↦ M * (K_E + K_I + 1) + K_E := by rfl

@[simp]
theorem jappaVarCount_apply (M K_I K_E : ℕ) :
    jappaVarCount M K_I K_E = M * (K_E + K_I + 1) + K_E := by rfl

/-- Linear constraint count $A_l = 2M + K_{\mathtt{E}}$ of each JAPPA subproblem. -/
def jappaLinConstraintCount (M K_E : ℕ) : ℕ := 2 * M + K_E

theorem jappaLinConstraintCount_def : jappaLinConstraintCount = fun M K_E ↦ 2 * M + K_E := by rfl

@[simp]
theorem jappaLinConstraintCount_apply (M K_E : ℕ) :
    jappaLinConstraintCount M K_E = 2 * M + K_E := by rfl

/-- Convex quadratic/nonlinear constraint count $A_q = M + K_{\mathtt{E}} + K_{\mathtt{I}}$. -/
def jappaQuadConstraintCount (M K_I K_E : ℕ) : ℕ := M + K_E + K_I

theorem jappaQuadConstraintCount_def :
    jappaQuadConstraintCount = fun M K_I K_E ↦ M + K_E + K_I := by rfl

@[simp]
theorem jappaQuadConstraintCount_apply (M K_I K_E : ℕ) :
    jappaQuadConstraintCount M K_I K_E = M + K_E + K_I := by rfl

/-- Per-iteration interior-point complexity factor
$\sqrt{A_l + A_q}(A_v + A_l + A_q) A_v^2$ of each JAPPA convex subproblem. -/
noncomputable def jappaIpmComplexity (M K_I K_E : ℕ) : ℝ :=
  let Av : ℝ := (jappaVarCount M K_I K_E : ℝ)
  let Al : ℝ := (jappaLinConstraintCount M K_E : ℝ)
  let Aq : ℝ := (jappaQuadConstraintCount M K_I K_E : ℝ)
  Real.sqrt (Al + Aq) * (Av + Al + Aq) * Av ^ 2

theorem jappaIpmComplexity_def :
    jappaIpmComplexity = fun M K_I K_E ↦
      Real.sqrt ((jappaLinConstraintCount M K_E : ℝ) +
          (jappaQuadConstraintCount M K_I K_E : ℝ)) *
        ((jappaVarCount M K_I K_E : ℝ) + (jappaLinConstraintCount M K_E : ℝ) +
          (jappaQuadConstraintCount M K_I K_E : ℝ)) *
        (jappaVarCount M K_I K_E : ℝ) ^ 2 := by rfl

@[simp]
theorem jappaIpmComplexity_apply (M K_I K_E : ℕ) :
    jappaIpmComplexity M K_I K_E =
      Real.sqrt ((jappaLinConstraintCount M K_E : ℝ) +
          (jappaQuadConstraintCount M K_I K_E : ℝ)) *
        ((jappaVarCount M K_I K_E : ℝ) + (jappaLinConstraintCount M K_E : ℝ) +
          (jappaQuadConstraintCount M K_I K_E : ℝ)) *
        (jappaVarCount M K_I K_E : ℝ) ^ 2 := by rfl

/-- Strict positivity of `jappaIpmComplexity` whenever at least one AP or ER is present. -/
theorem jappaIpmComplexity_pos {M K_I K_E : ℕ} (h : 0 < M ∨ 0 < K_E) :
    0 < jappaIpmComplexity M K_I K_E := by
  rw [jappaIpmComplexity_apply]
  have hv : 0 < (jappaVarCount M K_I K_E : ℝ) := by
    rw [jappaVarCount_apply]
    exact Nat.cast_pos.mpr (by rcases h with hM | hKE <;> nlinarith)
  have hl : 0 < (jappaLinConstraintCount M K_E : ℝ) := by
    rw [jappaLinConstraintCount_apply]
    exact Nat.cast_pos.mpr (by omega)
  have hq : 0 ≤ (jappaQuadConstraintCount M K_I K_E : ℝ) := Nat.cast_nonneg _
  positivity

/-- Exact equality between $\dim_{\mathbb{R}} \mathrm{JappaSpace}$ and `jappaVarCount`. -/
theorem finrank_jappaSpace (M K_I K_E : ℕ) :
    Module.finrank ℝ (JappaSpace M K_I K_E) = jappaVarCount M K_I K_E := by
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Module.finrank_self, jappaVarCount_apply]
  ring

/-! ### 4. Intended-Domain Multi-AP 2-Layer Passive-SIM Pilot-Sharing Feasibility Witness -/

private noncomputable def witnessH1 : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ :=
  fun _ ↦ Matrix.of fun s n ↦ if s.val = n.val then (1 / 2 : ℂ) else 0

private noncomputable def witnessH : Fin 2 → Fin 1 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun _ _ ↦ Matrix.diagonal fun _ ↦ (1 / 2 : ℂ)

private noncomputable def witnessTheta : Fin 2 → Fin 2 → Fin 4 → ℝ := fun _ _ _ ↦ 0

private noncomputable def witnessF (m : Fin 2) : Matrix (Fin 4) (Fin 2) ℂ :=
  simCascadeMatrixAll (witnessH1 m) (witnessH m) (witnessTheta m)

private noncomputable def witnessZBarI : Fin 2 → Fin 2 → Fin 4 → ℂ :=
  fun _ ki s ↦ losSteeringEntry 1 2 (elemCoordZ 2 s.val) (elemCoordY 2 s.val) 0
    (if ki = 0 then 0 else Real.pi / 2)

private noncomputable def witnessZBarE : Fin 2 → Fin 2 → Fin 4 → ℂ :=
  fun _ _ s ↦ losSteeringEntry 1 2 (elemCoordZ 2 s.val) (elemCoordY 2 s.val) 0 0

private theorem witnessZBarE_eq_one (m : Fin 2) (ke : Fin 2) (s : Fin 4) :
    witnessZBarE m ke s = 1 := by
  simp [witnessZBarE, losSteeringEntry_apply]

private theorem witnessZBarI_eval (m : Fin 2) (ki : Fin 2) (s : Fin 4) :
    witnessZBarI m ki s = if ki = 0 then 1 else if s.val % 2 = 0 then -1 else 1 := by
  fin_cases ki
  · simp [witnessZBarI, losSteeringEntry_apply]
  · fin_cases s
    · have harg : Complex.I * ((2 * Real.pi * 1 / 2 *
          ((elemCoordZ 2 0 : ℝ) * Real.sin 0 +
            (elemCoordY 2 0 : ℝ) * Real.sin (Real.pi / 2) * Real.cos 0) : ℝ) : ℂ) =
          Real.pi * Complex.I := by
        simp [elemCoordY_apply, Real.sin_pi_div_two]; ring
      simp only [witnessZBarI, losSteeringEntry_apply]
      split_ifs <;> try contradiction
      · exact (congrArg Complex.exp harg).trans Complex.exp_pi_mul_I
    · have harg : Complex.I * ((2 * Real.pi * 1 / 2 *
          ((elemCoordZ 2 1 : ℝ) * Real.sin 0 +
            (elemCoordY 2 1 : ℝ) * Real.sin (Real.pi / 2) * Real.cos 0) : ℝ) : ℂ) =
          2 * Real.pi * Complex.I := by
        simp [elemCoordY_apply, Real.sin_pi_div_two]; ring
      simp only [witnessZBarI, losSteeringEntry_apply]
      split_ifs <;> try contradiction
      · exact (congrArg Complex.exp harg).trans Complex.exp_two_pi_mul_I
    · have harg : Complex.I * ((2 * Real.pi * 1 / 2 *
          ((elemCoordZ 2 2 : ℝ) * Real.sin 0 +
            (elemCoordY 2 2 : ℝ) * Real.sin (Real.pi / 2) * Real.cos 0) : ℝ) : ℂ) =
          Real.pi * Complex.I := by
        simp [elemCoordY_apply, Real.sin_pi_div_two]; ring
      simp only [witnessZBarI, losSteeringEntry_apply]
      split_ifs <;> try contradiction
      · exact (congrArg Complex.exp harg).trans Complex.exp_pi_mul_I
    · have harg : Complex.I * ((2 * Real.pi * 1 / 2 *
          ((elemCoordZ 2 3 : ℝ) * Real.sin 0 +
            (elemCoordY 2 3 : ℝ) * Real.sin (Real.pi / 2) * Real.cos 0) : ℝ) : ℂ) =
          2 * Real.pi * Complex.I := by
        simp [elemCoordY_apply, Real.sin_pi_div_two]; ring
      simp only [witnessZBarI, losSteeringEntry_apply]
      split_ifs <;> try contradiction
      · exact (congrArg Complex.exp harg).trans Complex.exp_two_pi_mul_I

private theorem witness_sim_facts (m : Fin 2) :
    witnessF m = (Matrix.of fun s n ↦ if s.val = n.val then (1 / 4 : ℂ) else 0) ∧
      simTraceGain (witnessF m) = 1 / 8 ∧
      losTraceGain (witnessF m) (fun _ ↦ 1) = 1 / 8 ∧
      mmseGamma 3 1 1 1 1 (witnessF m) = 3 / 152 ∧
      closedFormErrorVar 3 1 1 1 2 (witnessF m) = 19 / 176 ∧
      mmseEstCovMatrix 3 1 1 1 1 (witnessF m) =
        ((3 / 304 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ ki : Fin 2, alphaZFApprox 24 (fun _ : Fin 2 ↦ 1)
        (Matrix.of fun s ki' ↦ witnessZBarI m ki' s) (witnessF m) ki = 2) ∧
      ‖witnessH1 m‖ < 1 ∧
      ‖witnessH m 0‖ < 1 ∧
      ‖witnessF m‖ < 1 := by
  have hF : witnessF m = Matrix.of fun s n ↦ if s.val = n.val then (1 / 4 : ℂ) else 0 := by
    simp only [witnessF, simCascadeMatrixAll_def, simCascadeMatrix_def, simLayerProduct_succ,
      simLayerProduct_zero, mul_one]
    ext s n
    fin_cases s <;> fin_cases n <;>
      simp [witnessH, witnessH1, witnessTheta, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hS : simTraceGain (witnessF m) = 1 / 8 := by
    rw [hF, simTraceGain_apply]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, map_ofNat]
    norm_num
  have hL : losTraceGain (witnessF m) (fun _ ↦ 1) = 1 / 8 := by
    rw [hF, losTraceGain_apply]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, map_ofNat]
    norm_num
  have hG1 : mmseGamma 3 1 1 1 1 (witnessF m) = 3 / 152 := by
    rw [mmseGamma_apply, hS]; norm_num
  have hE2 : closedFormErrorVar 3 1 1 1 2 (witnessF m) = 19 / 176 := by
    rw [closedFormErrorVar_apply, mmseGamma_apply, hS]; norm_num
  have hH1 : ‖witnessH1 m‖ < 1 := by
    have hsq : ‖witnessH1 m‖ * ‖witnessH1 m‖ ≤ 1 / 4 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
        show (witnessH1 m)ᴴ * (witnessH1 m) = Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℂ) by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [witnessH1, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num,
        Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num
    nlinarith [norm_nonneg (witnessH1 m)]
  have hH0 : ‖witnessH m 0‖ < 1 := by
    have hle : ‖witnessH m 0‖ ≤ 1 / 2 := by
      dsimp [witnessH]
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num
    linarith
  have hFnorm : ‖witnessF m‖ < 1 := by
    rw [witnessF, simCascadeMatrixAll_def]
    exact l2_opNorm_simCascadeMatrix_lt_one _ _ _ _ hH1 (fun l ↦ by fin_cases l; exact hH0)
  refine ⟨hF, hS, hL, hG1, hE2, ?_, ?_, hH1, hH0, hFnorm⟩
  · rw [mmseEstCovMatrix_def, mmseFilterMatrix_def, mmsePilotDenomMatrix_def,
      show (witnessF m)ᴴ * (witnessF m) =
        ((1 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
        rw [hF]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num,
      show (((3 * 1 * 1 : ℝ) : ℂ) • (((1 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
        ((16 / 19 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
        apply Matrix.inv_eq_right_inv; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num]
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals linear_combination (1 / 304 : ℂ) * hsq3
  · intro ki
    have hinv :
        (proxyWishartMatrix 24 (fun _ : Fin 2 ↦ 1)
          (Matrix.of fun s ki' ↦ witnessZBarI m ki' s) (witnessF m))⁻¹ =
        ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      apply Matrix.inv_eq_right_inv
      rw [proxyWishartMatrix_def, hF]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, witnessZBarI_eval,
          map_ofNat] <;> norm_num
    rw [alphaZFApprox_apply, hinv]
    fin_cases ki <;> simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re, one_div, Real.sqrt_inv, inv_inv]
    all_goals rw [show (4 : ℝ) = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]

private theorem witness_fourthMomentSelf_nonneg (m : Fin 2) :
    0 ≤ fourthMomentSelf (losChannelMean 1 24 (witnessF m) (fun _ ↦ 1))
      (mmseEstCovMatrix 3 1 1 1 1 (witnessF m)) := by
  rw [(witness_sim_facts m).2.2.2.2.2.1, fourthMomentSelf_apply]
  set g := losChannelMean 1 24 (witnessF m) (fun _ ↦ 1)
  have hdot :
      0 ≤ (star g ⬝ᵥ ((((3 / 304 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ g)).re := by
    rw [show (star g ⬝ᵥ ((((3 / 304 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ g)).re =
      (3 / 304) * ((g 0).re ^ 2 + (g 0).im ^ 2 + (g 1).re ^ 2 + (g 1).im ^ 2) by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re]; ring]
    positivity
  rw [show (((3 / 304 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace.re = 3 / 152 by
      simp [Matrix.trace]; norm_num,
    show ((((3 / 304 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (((3 / 304 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace.re = 9 / 46208 by
      simp [Matrix.trace]; norm_num]
  positivity

/-- Concrete non-degenerate multi-AP ($M = 2$, $a = [1, 0]$), multi-antenna ($N = 2$), 2-layer
passive SIM ($L = 1$, i.e., $L + 1 = 2$ layers coupled via `simCascadeMatrixAll`), multi-element
($S = 4$), multi-user ($K_{\mathtt{I}} = 2, K_{\mathtt{E}} = 2$) CF-mMIMO SWIPT network with
non-trivial IR pilot sharing ($\mathcal{P}_0 = \mathcal{P}_1 = \{0, 1\}$), strictly passive
propagation matrices ($\|\mathbf{H}_1\| < 1$, $\|\mathbf{H}\| < 1$, $\|\mathbf{F}\| < 1$), and
strictly positive QoS thresholds simultaneously feasible for `IsSwiptOriginFeasibleSim`,
`jappaRelaxedFeasibleSet`, and `jappaSubproblemFeasibleSet`. -/
theorem intended_domain_joint_swipt_jappa_feasible :
    ∃ (H₁ : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ)
      (H : Fin 2 → Fin 1 → Matrix (Fin 4) (Fin 4) ℂ)
      (theta : Fin 2 → Fin 2 → Fin 4 → ℝ)
      (PsetI : Fin 2 → Finset (Fin 2))
      (PsetE : Fin 2 → Finset (Fin 2))
      (barBetaI : Fin 2 → Fin 2 → ℝ) (barBetaE : Fin 2 → Fin 2 → ℝ)
      (zBarI : Fin 2 → Fin 2 → Fin 4 → ℂ) (zBarE : Fin 2 → Fin 2 → Fin 4 → ℂ)
      (gammaMin : Fin 2 → ℝ) (seMin : Fin 2 → ℝ)
      (x0 : JappaSpace 2 2 2),
      let F : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun m ↦
        simCascadeMatrixAll (H₁ m) (H m) (theta m)
      let ZbarI : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun m ↦
        Matrix.of fun s ki ↦ zBarI m ki s
      let ZbarE : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun m ↦
        Matrix.of fun s ke ↦ zBarE m ke s
      let alphaZF : Fin 2 → Fin 2 → ℝ := fun m ki ↦
        alphaZFApprox 24 (barBetaI m) (ZbarI m) (F m) ki
      let alphaPMRT : Fin 2 → Fin 2 → ℝ := fun m ke ↦
        alphaPMRTApprox 24 (barBetaE m) (ZbarE m) (F m) ke
      let gammaE : Fin 2 → Fin 2 → ℝ := fun m ke ↦
        mmseGamma 3 1 1 (barBetaE m ke) (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
      let barE : Fin 2 → Fin 2 → ℝ := fun m ki ↦
        closedFormErrorVar 3 1 1 (barBetaI m ki) (∑ ki' ∈ PsetI ki, barBetaI m ki') (F m)
      let gBarE : Fin 2 → Fin 2 → Fin 2 → ℂ := fun m ke ↦
        losChannelMean (barBetaE m ke) 24 (F m) (zBarE m ke)
      let SigmaE : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun m ke ↦
        mmseEstCovMatrix 3 1 1 (barBetaE m ke) (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
      let dBar : Fin 2 → Fin 2 → ℝ := fun m ke ↦
        heSelfCoeff (alphaPMRT m ke) 24 (barBetaE m ke) (F m) (zBarE m ke) (gammaE m ke)
          (fourthMomentSelf (gBarE m ke) (SigmaE m ke))
      let eBar : Fin 2 → Fin 2 → Fin 2 → ℝ := fun m ke ke' ↦
        hePilotCrossCoeff (alphaPMRT m ke') 24 (barBetaE m ke) (barBetaE m ke') (F m)
          (zBarE m ke') (gammaE m ke) (gammaE m ke')
          (fourthMomentPilotCross (barBetaE m ke) (barBetaE m ke')
            (gBarE m ke) (gBarE m ke') (SigmaE m ke))
      let fBar : Fin 2 → Fin 2 → Fin 2 → ℝ := fun m ke ke' ↦
        heOrthCrossCoeff (alphaPMRT m ke') 24 (barBetaE m ke) (barBetaE m ke') (F m)
          (zBarE m ke) (zBarE m ke') (gammaE m ke')
      let hBar : Fin 2 → Fin 2 → ℝ := fun m ke ↦
        heIrCrossCoeff 24 (barBetaE m ke) (F m) (zBarE m ke)
      (∀ m : Fin 2, ‖H₁ m‖ < 1) ∧
      (∀ m : Fin 2, ∀ l : Fin 1, ‖H m l‖ < 1) ∧
      (∀ m : Fin 2, ‖F m‖ < 1) ∧
      (∀ ki : Fin 2, ((PsetI ki).erase ki).Nonempty) ∧
      x0.1 0 = 1 ∧ x0.1 1 = 0 ∧
      (∀ ki : Fin 2, 0 < x0.2.1 0 ki) ∧ (∀ ki : Fin 2, x0.2.1 1 ki = 0) ∧
      (∀ ke : Fin 2, 0 < gammaMin ke) ∧ (∀ ki : Fin 2, 0 < seMin ki) ∧
      IsSwiptOriginFeasibleSim H₁ H 3 200 1 8 1 1 1 1 24 PsetI PsetE
        barBetaI barBetaE zBarI zBarE gammaMin seMin x0.1 x0.2.1 x0.2.2.1 theta ∧
      x0 ∈ jappaRelaxedFeasibleSet 3 200 1 8 1 1 1 2 PsetI PsetE alphaZF barE dBar eBar fBar
        hBar gammaMin seMin ∧
      x0 ∈ jappaSubproblemFeasibleSet 3 200 1 8 1 1 1 2 PsetI PsetE alphaZF barE dBar eBar
        fBar hBar gammaMin seMin x0 := by
  let a : Fin 2 → ℝ := ![1, 0]
  let etaI : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 0 then 1 / 2 else 0
  let etaE : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 0 then 0 else 1 / 2
  let barBeta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ riceanScaledBeta 25 24
  refine ⟨witnessH1, witnessH, witnessTheta, fun _ ↦ Finset.univ, fun ke ↦ {ke},
    barBeta, barBeta, witnessZBarI, witnessZBarE, fun _ ↦ 1 / 10, fun _ ↦ 197 / 400,
    (a, etaI, etaE, fun _ ↦ 1 / 10), ?_⟩
  dsimp only
  have hBeta : ∀ m ki, barBeta m ki = 1 := fun _ _ ↦ by
    simp [barBeta, riceanScaledBeta_apply]; norm_num
  have hBetaEq : barBeta = fun _ _ ↦ (1 : ℝ) := funext fun m ↦ funext fun k ↦ hBeta m k
  have hZEEq : witnessZBarE = fun _ _ _ ↦ (1 : ℂ) :=
    funext fun m ↦ funext fun ke ↦ funext fun s ↦ witnessZBarE_eq_one m ke s
  have hSumI : ∀ m : Fin 2, (∑ ki' ∈ (Finset.univ : Finset (Fin 2)), barBeta m ki') = 2 := by
    intro m; simp [hBeta]
  have hSumE : ∀ m ke, (∑ ke' ∈ ({ke} : Finset (Fin 2)), barBeta m ke') = 1 := by
    intro m ke; simp [hBeta]
  set alphaZF : Fin 2 → Fin 2 → ℝ := fun m ki ↦
    alphaZFApprox 24 (barBeta m) (Matrix.of fun s ki' ↦ witnessZBarI m ki' s) (witnessF m) ki
  set alphaPMRT : Fin 2 → Fin 2 → ℝ := fun m ke ↦
    alphaPMRTApprox 24 (barBeta m) (Matrix.of fun s ke' ↦ witnessZBarE m ke' s) (witnessF m) ke
  set gammaE : Fin 2 → Fin 2 → ℝ := fun m ke ↦
    mmseGamma 3 1 1 (barBeta m ke) (∑ ke' ∈ ({ke} : Finset (Fin 2)), barBeta m ke') (witnessF m)
  set barE : Fin 2 → Fin 2 → ℝ := fun m ki ↦
    closedFormErrorVar 3 1 1 (barBeta m ki)
      (∑ ki' ∈ (Finset.univ : Finset (Fin 2)), barBeta m ki') (witnessF m)
  set gBarE : Fin 2 → Fin 2 → Fin 2 → ℂ := fun m ke ↦
    losChannelMean (barBeta m ke) 24 (witnessF m) (witnessZBarE m ke)
  set SigmaE : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun m ke ↦
    mmseEstCovMatrix 3 1 1 (barBeta m ke)
      (∑ ke' ∈ ({ke} : Finset (Fin 2)), barBeta m ke') (witnessF m)
  set dBar : Fin 2 → Fin 2 → ℝ := fun m ke ↦
    heSelfCoeff (alphaPMRT m ke) 24 (barBeta m ke) (witnessF m) (witnessZBarE m ke) (gammaE m ke)
      (fourthMomentSelf (gBarE m ke) (SigmaE m ke))
  set eBar : Fin 2 → Fin 2 → Fin 2 → ℝ := fun m ke ke' ↦
    hePilotCrossCoeff (alphaPMRT m ke') 24 (barBeta m ke) (barBeta m ke') (witnessF m)
      (witnessZBarE m ke') (gammaE m ke) (gammaE m ke')
      (fourthMomentPilotCross (barBeta m ke) (barBeta m ke')
        (gBarE m ke) (gBarE m ke') (SigmaE m ke))
  set fBar : Fin 2 → Fin 2 → Fin 2 → ℝ := fun m ke ke' ↦
    heOrthCrossCoeff (alphaPMRT m ke') 24 (barBeta m ke) (barBeta m ke') (witnessF m)
      (witnessZBarE m ke) (witnessZBarE m ke') (gammaE m ke')
  set hBar : Fin 2 → Fin 2 → ℝ := fun m ke ↦
    heIrCrossCoeff 24 (barBeta m ke) (witnessF m) (witnessZBarE m ke)
  have hBarE : ∀ m : Fin 2, ∀ ki : Fin 2, barE m ki = 19 / 176 := by
    intro m ki
    dsimp only [barE]
    rw [hBeta m ki, hSumI m]
    exact (witness_sim_facts m).2.2.2.2.1
  have hAlphaZF : ∀ m : Fin 2, ∀ ki : Fin 2, alphaZF m ki = 2 := by
    intro m ki
    dsimp only [alphaZF]
    rw [hBetaEq]
    exact (witness_sim_facts m).2.2.2.2.2.2.1 ki
  have hGammaE : ∀ m : Fin 2, ∀ ke : Fin 2, gammaE m ke = 3 / 152 := by
    intro m ke
    dsimp only [gammaE]
    rw [hBeta m ke, hSumE m ke]
    exact (witness_sim_facts m).2.2.2.1
  have hRel : (a, etaI, etaE, fun _ ↦ 1 / 10) ∈ jappaRelaxedFeasibleSet 3 200 1 8 1 1 1 2
      (fun _ ↦ Finset.univ) (fun ke ↦ {ke}) alphaZF barE dBar eBar fBar hBar
      (fun _ ↦ 1 / 10) (fun _ ↦ 197 / 400) := by
    rw [mem_jappaRelaxedFeasibleSet_iff]
    refine ⟨fun ke ↦ ?_, fun ki ↦ ?_, fun _ ↦ by norm_num,
      fun m ↦ by fin_cases m <;> simp [a, etaI],
      fun m ↦ by fin_cases m <;> simp [a, etaE],
      fun m ↦ by fin_cases m <;> norm_num [a],
      fun m ki ↦ by fin_cases m <;> fin_cases ki <;> norm_num [etaI],
      fun m ke ↦ by fin_cases m <;> fin_cases ke <;> norm_num [etaE]⟩
    · have hRf_ge : (1 : ℝ) ≤
          averageRfEnergy 3 200 1 8 2 (fun ke ↦ {ke}) dBar eBar fBar hBar a etaI etaE ke := by
        rw [averageRfEnergy_apply]
        have hs_all :
            0 ≤ (∑ m : Fin 2, (1 - a m) * etaE m ke * dBar m ke) +
              (∑ m : Fin 2, ∑ ke' ∈ ({ke} : Finset (Fin 2)).erase ke,
                (1 - a m) * etaE m ke' * eBar m ke ke') +
              (∑ m : Fin 2, ∑ ke' ∈ Finset.univ \ {ke}, (1 - a m) * etaE m ke' * fBar m ke ke') +
              ∑ m : Fin 2, ∑ ki : Fin 2, a m * etaI m ki * (1 / (2 : ℝ)) * hBar m ke := by
          refine add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun m _ ↦ ?_)
            (Finset.sum_nonneg fun _ _ ↦ by simp))
            (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun ke' _ ↦ ?_))
            (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun ki _ ↦ ?_)
          · obtain ⟨_, hS, hL, _, _⟩ := witness_sim_facts m
            dsimp only [dBar, gBarE, SigmaE]
            rw [heSelfCoeff_apply, hBeta m ke, hSumE m ke, hZEEq, hGammaE m ke, hS, hL]
            refine mul_nonneg (by fin_cases m <;> fin_cases ke <;> norm_num [a, etaE])
              (mul_nonneg (sq_nonneg _) (by linarith [witness_fourthMomentSelf_nonneg m]))
          · obtain ⟨_, hS, hL, _, _⟩ := witness_sim_facts m
            dsimp only [fBar]
            rw [heOrthCrossCoeff_apply, hBetaEq, hZEEq, hGammaE m ke', hS, hL]
            have : 0 ≤ (1 - a m) * etaE m ke' := by
              fin_cases m <;> fin_cases ke' <;> norm_num [a, etaE]
            positivity
          · obtain ⟨_, hS, hL, _⟩ := witness_sim_facts m
            dsimp only [hBar]
            rw [heIrCrossCoeff_apply, hBeta m ke, hZEEq, hS, hL]
            have : 0 ≤ a m * etaI m ki := by fin_cases m <;> fin_cases ki <;> norm_num [a, etaI]
            positivity
        linarith
      have h1m : 0 < 1 - nlehOmega 1 1 := sub_pos.mpr (nlehOmega_mem_Ioo 1 1).2
      have hOm_le : (1 + Real.exp (1 * 1))⁻¹ ≤ (3 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by rw [mul_one]; linarith [Real.add_one_le_exp (1 : ℝ)])
      have hhe1 : (1 / 10 : ℝ) ≤ nlehHarvestedEnergy 1 1 1 1 := by
        rw [nlehHarvestedEnergy_apply, nlehLogistic_apply, le_div_iff₀ h1m, nlehOmega_apply,
          show (-(1 : ℝ) * (1 - 1)) = 0 by ring, Real.exp_zero]
        linarith
      rw [nlehHarvestedEnergy_apply] at hhe1 ⊢
      refine hhe1.trans (div_le_div_of_nonneg_right ?_ h1m.le)
      linarith [(nlehLogistic_le_nlehLogistic_iff (phi := 1) (xi := 1) 1 (by norm_num)
        (by norm_num)).mpr hRf_ge]
    · have hsinr : closedFormSINR 8 (fun _ ↦ Finset.univ) alphaZF barE a etaI etaE ki = 88 / 103 :=
        by
          have hsqrt4 : Real.sqrt (1 * 8 * (1 / 2 : ℝ)) = 2 := by
            rw [show (1 * (8 : ℝ) * (1 / 2 : ℝ)) = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
          rw [closedFormSINR_apply, pilotContaminationSINRTerm_apply,
            interferenceErrorSINRTerm_apply]
          fin_cases ki
          · change (∑ m : Fin 2, alphaZF m 0 * Real.sqrt (a m * 8 * etaI m 0)) ^ 2 /
                (∑ ki' ∈ (Finset.univ : Finset (Fin 2)).erase 0,
                    (∑ m : Fin 2, alphaZF m ki' * Real.sqrt (a m * 8 * etaI m ki')) ^ 2 +
                  ((∑ ki' : Fin 2, ∑ m : Fin 2, a m * 8 * etaI m ki' * barE m 0) +
                    ∑ ke : Fin 2, ∑ m : Fin 2, (1 - a m) * 8 * etaE m ke * barE m 0) + 1) =
                88 / 103
            rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
            simp only [Finset.sum_singleton, Fin.sum_univ_two, hAlphaZF, hBarE, a, etaI, etaE,
              Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, hsqrt4]
            norm_num
          · change (∑ m : Fin 2, alphaZF m 1 * Real.sqrt (a m * 8 * etaI m 1)) ^ 2 /
                (∑ ki' ∈ (Finset.univ : Finset (Fin 2)).erase 1,
                    (∑ m : Fin 2, alphaZF m ki' * Real.sqrt (a m * 8 * etaI m ki')) ^ 2 +
                  ((∑ ki' : Fin 2, ∑ m : Fin 2, a m * 8 * etaI m ki' * barE m 1) +
                    ∑ ke : Fin 2, ∑ m : Fin 2, (1 - a m) * 8 * etaE m ke * barE m 1) + 1) =
                88 / 103
            rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
            simp only [Finset.sum_singleton, Fin.sum_univ_two, hAlphaZF, hBarE, a, etaI, etaE,
              Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, hsqrt4]
            norm_num
      change (197 / 400 : ℝ) ≤
        spectralEfficiency 3 200 (closedFormSINR 8 (fun _ ↦ Finset.univ) alphaZF barE a etaI etaE
          ki)
      rw [hsinr, spectralEfficiency_ge_iff_sinr_ge (197 / 400) (by norm_num) (by norm_num)
        (by norm_num), sinrThreshold_apply,
        show (197 / 400 : ℝ) / (1 - 3 / 200) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
  have hSub := self_mem_jappaSubproblemFeasibleSet 1 2 (fun ke ↦ {ke}) dBar eBar fBar hBar
    (fun _ ↦ 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun m ki ↦ by rw [hAlphaZF m ki]; norm_num)
    (fun m ki ↦ by rw [hBarE m ki]; norm_num)
    (fun m hm ki ki' _ ↦ by
      fin_cases m
      · simp [etaI]
      · simp [a] at hm) hRel
  have hOrig := isSwiptOriginFeasibleSim_of_jappaRelaxed_of_binary hRel
    (fun m ↦ by fin_cases m <;> simp [a]) (fun _ _ _ ↦ ⟨le_rfl, by positivity⟩)
  exact ⟨fun m ↦ (witness_sim_facts m).2.2.2.2.2.2.2.1,
    fun m l ↦ by fin_cases l; exact (witness_sim_facts m).2.2.2.2.2.2.2.2.1,
    fun m ↦ (witness_sim_facts m).2.2.2.2.2.2.2.2.2,
    fun ki ↦ by
      fin_cases ki
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩,
    rfl, rfl, fun ki ↦ by simp [etaI], fun ki ↦ by simp [etaI],
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, hOrig, hRel, hSub⟩

end Papers.arxiv_2602_20983
