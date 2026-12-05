module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Tonini, Soroush Rastegarpour,
Hamid Reza Feyzmahdavian, Nicola Bastianello, Karl Henrik Johansson, "Safe Exploration for
Nonlinear Processes Using Online Gaussian Process Learning", arXiv:2605.09772 (v1),
https://arxiv.org/abs/2605.09772. Original paper copyright (c) 2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_09772/README.md.
-/

public import Papers.arxiv_2605_09772.ProbabilisticInvariance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unrepaired Theorem 4.1 and Genuine 2D Non-Vacuity Witnesses

Formal counterexamples and intended-domain non-vacuity witnesses for S. Tonini,
S. Rastegarpour, H. R. Feyzmahdavian, N. Bastianello, and K. H. Johansson,
*Safe Exploration for Nonlinear Processes Using Online Gaussian Process Learning*
(`arXiv:2605.09772v1`):

1. `counterexample_thm_pcis_positive_slack`: 1D discrete-time counterexample showing that when
   the CLF-QP (`\eqref{eq:pcis_constraint}`) is solved at $x_k \in \mathcal{S}_t$ with
   positive slack $s^\star > 0$ (the unique global QP minimizer), the one-step successor
   $x_{k+1}$ can escape both $\mathcal{X}$ and $\mathcal{S}_t$ while $V(x_{k+1}) > V(x_k)$.
2. `counterexample_thm_pcis_non_sublevel_set`: 2D discrete-time counterexample showing that
   even when the unique global CLF-QP minimizer for every $\rho > 0$ attains zero slack
   $s^\star = 0$ and satisfies $V(x_{k+1}) \le (1 - \lambda) V(x_k)$, an arbitrary point
   $x_k \in \mathcal{S}_t$ (outside a sublevel set $\Omega_\alpha(P) \subseteq \mathcal{S}_t$)
   can transition to $x_{k+1} \notin \mathcal{X}$ and $x_{k+1} \notin \mathcal{S}_t$.
3. `poly2D_intended_domain_nonvacuity`: genuine non-degenerate 2D polynomial Euler-discretized
   joint non-vacuity witness satisfying `IsNominalCLF`, `lyapunovSublevelSet P α ⊆ discGPPCIS`,
   zero-slack QP feasibility, `InComponentwiseEnvelope`, `InDiscretizationBound`, and
   one-step invariance.
4. `poly2D_contGPPCIS_nonvacuity`: genuine non-degenerate continuous-time 2D polynomial
   non-vacuity witness with strictly positive GP standard deviation $\sigma(x_0) > 0$ and
   $g(x_0) \neq \mu(x_0)$.
-/

namespace Papers.arxiv_2605_09772

open scoped Matrix Real

public section

/-! ### Part 1: Strengthened Counterexamples to Unrepaired Theorem 4.1 -/

section Counterexamples

private lemma posDef_twoByTwo_threeOneOne :
    (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : star v ⬝ᵥ (Matrix.of ![![(3 : ℝ), 1], ![1, 1]] *ᵥ v) =
        2 * (v 0) ^ 2 + (v 0 + v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hquad]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i
        fin_cases i <;> simp [hv0, h1]
      have hpos : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hv1
      simp [hv0, hpos]
    · have hpos : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
      have hsq : 0 ≤ (v 0 + v 1) ^ 2 := sq_nonneg _
      linarith

/-- Strengthened Theorem 4.1 counterexample (positive-slack escape): at $x_k \in \mathcal{S}_t$,
the unique global minimizer $(u^\star, s^\star)$ of the relaxed CLF-QP has $s^\star > 0$ and
drives $x_{k+1}$ outside both $\mathcal{X}$ and $\mathcal{S}_t$ with $V(x_{k+1}) > V(x_k)$. -/
theorem counterexample_thm_pcis_positive_slack :
    ∃ (P Ad Bd K : Matrix (Fin 1) (Fin 1) ℝ) (lam : ℝ) (X U : Set (Fin 1 → ℝ))
      (g μ σ : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (β η dt : ℝ)
      (Rs : Matrix (Fin 1) (Fin 1) ℝ) (ρ : ℝ) (xk uStar : Fin 1 → ℝ)
      (sStar : ℝ) (xNext : Fin 1 → ℝ),
      IsNominalCLF P Ad Bd K lam X ∧
      (∀ x ∈ X, InComponentwiseEnvelope g μ σ β x) ∧
      InDiscretizationBound P Ad Bd g μ η dt xk xNext uStar ∧
      InStateEstimateBound xk xk 0 ∧
      Rs.PosDef ∧ 0 < ρ ∧ 0 < sStar ∧
      xk ∈ discGPPCIS P Ad Bd μ σ β η dt lam X U ∧
      IsDiscPcisConstraintFeasible P Ad Bd μ σ β η dt lam U xk uStar sStar ∧
      (∀ u s, IsDiscPcisConstraintFeasible P Ad Bd μ σ β η dt lam U xk u s →
        clfQpCost Rs (nominalLinearFeedback K xk) uStar ρ sStar ≤
          clfQpCost Rs (nominalLinearFeedback K xk) u ρ s ∧
        (clfQpCost Rs (nominalLinearFeedback K xk) uStar ρ sStar =
          clfQpCost Rs (nominalLinearFeedback K xk) u ρ s → u = uStar ∧ s = sStar)) ∧
      xNext = Ad *ᵥ xk + Bd *ᵥ uStar + g xk ∧
      xNext ∉ X ∧
      xNext ∉ discGPPCIS P Ad Bd μ σ β η dt lam X U ∧
      quadLyapunov P xk < quadLyapunov P xNext := by
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Ad : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Bd : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let lam : ℝ := 3 / 4
  let X : Set (Fin 1 → ℝ) := boxSet ![-1] ![1]
  let U : Set (Fin 1 → ℝ) := boxSet ![-2] ![2]
  let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ ![3 / 4]
  let μ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ ![3 / 4]
  let σ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := 0
  let β : ℝ := 1
  let η : ℝ := 0
  let dt : ℝ := 1
  let Rs : Matrix (Fin 1) (Fin 1) ℝ := 1
  let ρ : ℝ := 1 / 8
  let xk : Fin 1 → ℝ := ![1]
  let uStar : Fin 1 → ℝ := ![-23 / 36]
  let sStar : ℝ := 319 / 324
  let xNext : Fin 1 → ℝ := ![10 / 9]
  refine ⟨P, Ad, Bd, K, lam, X, U, g, μ, σ, β, η, dt, Rs, ρ, xk, uStar, sStar, xNext,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Matrix.PosDef.one, by norm_num [lam], fun x _ ↦ ?_⟩
    simp only [P, Ad, Bd, K, lam, quadLyapunov_def, nominalClosedLoopMap_def,
      nominalLinearFeedback_def, dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, ite_true]
    nlinarith [sq_nonneg (x 0)]
  · intro x _
    rw [inComponentwiseEnvelope_iff]
    intro i
    fin_cases i
    simp [g, μ, σ, β]
  · rw [inDiscretizationBound_iff, discEulerModelDelta_def]
    have hV : quadLyapunov P xNext - quadLyapunov P xk -
        (quadLyapunov P (Ad *ᵥ xk + Bd *ᵥ uStar + μ xk) - quadLyapunov P xk +
          quadLyapunovGrad P xk ⬝ᵥ (g xk - μ xk)) = 0 := by
      simp only [P, Ad, Bd, g, μ, xk, uStar, xNext, quadLyapunov_def, quadLyapunovGrad_def,
        dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.one_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one]
      norm_num
    rw [hV]
    norm_num [η, dt]
  · rw [inStateEstimateBound_iff]
    simp
  · exact Matrix.PosDef.one
  · norm_num [ρ]
  · norm_num [sStar]
  · rw [mem_discGPPCIS_iff]
    refine ⟨?_, ![-5 / 4], ?_⟩
    · rw [mem_boxSet_iff]
      intro i
      fin_cases i; norm_num [X, xk]
    · rw [isDiscPcisConstraintFeasible_iff, discLyapunovSafetyLHS_def]
      refine ⟨?_, le_rfl, ?_⟩
      · rw [mem_boxSet_iff]
        intro i
        fin_cases i; norm_num [U]
      · simp only [P, Ad, Bd, μ, σ, β, η, dt, lam, xk, quadLyapunov_def, quadLyapunovGrad_def,
          dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.one_apply, Pi.add_apply,
          Pi.zero_apply, Matrix.cons_val_fin_one]
        norm_num
  · rw [isDiscPcisConstraintFeasible_iff, discLyapunovSafetyLHS_def]
    refine ⟨?_, by norm_num [sStar], ?_⟩
    · rw [mem_boxSet_iff]
      intro i
      fin_cases i; norm_num [U, uStar]
    · simp only [P, Ad, Bd, μ, σ, β, η, dt, lam, xk, uStar, sStar, quadLyapunov_def,
        quadLyapunovGrad_def, dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.one_apply,
        Pi.add_apply, Pi.zero_apply, Matrix.cons_val_fin_one]
      norm_num
  · intro u s hFeas
    rcases (isDiscPcisConstraintFeasible_iff ..).mp hFeas with ⟨_, _, hLHS⟩
    rw [discLyapunovSafetyLHS_def] at hLHS
    have hQuadBound : (u 0 + 7 / 4) ^ 2 - 1 / 4 ≤ s := by
      simp only [P, Ad, Bd, μ, σ, β, η, dt, lam, xk, quadLyapunov_def, quadLyapunovGrad_def,
        dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.one_apply, Pi.add_apply,
        Pi.zero_apply, Matrix.cons_val_fin_one, ite_true, mul_zero, zero_mul] at hLHS
      linarith
    have hCostStar : clfQpCost Rs (nominalLinearFeedback K xk) uStar ρ sStar = 41 / 288 := by
      simp only [clfQpCost_def, nominalLinearFeedback_def, Rs, K, xk, uStar, ρ, sStar, dotProduct,
        Fin.sum_univ_one, Matrix.mulVec, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_fin_one]
      norm_num
    have hCostU : clfQpCost Rs (nominalLinearFeedback K xk) u ρ s =
        (u 0 + 1 / 2) ^ 2 + (1 / 8) * s := by
      simp only [clfQpCost_def, nominalLinearFeedback_def, Rs, K, xk, ρ, dotProduct,
        Fin.sum_univ_one, Matrix.mulVec, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_fin_one, ite_true]
      ring
    have hDecomp : clfQpCost Rs (nominalLinearFeedback K xk) u ρ s -
        clfQpCost Rs (nominalLinearFeedback K xk) uStar ρ sStar =
        (9 / 8) * (u 0 + 23 / 36) ^ 2 + (1 / 8) * (s - ((u 0 + 7 / 4) ^ 2 - 1 / 4)) := by
      rw [hCostStar, hCostU]
      ring
    have hTerm1 : 0 ≤ (9 / 8 : ℝ) * (u 0 + 23 / 36) ^ 2 := by positivity
    have hTerm2 : 0 ≤ (1 / 8 : ℝ) * (s - ((u 0 + 7 / 4) ^ 2 - 1 / 4)) := by linarith
    refine ⟨by linarith, fun hEq ↦ ?_⟩
    have hDiff0 : (9 / 8 : ℝ) * (u 0 + 23 / 36) ^ 2 +
        (1 / 8 : ℝ) * (s - ((u 0 + 7 / 4) ^ 2 - 1 / 4)) = 0 := by linarith
    have hu0 : u 0 = -23 / 36 := by
      have hsq0 : (u 0 + 23 / 36) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq0]
    have hu : u = uStar := by
      ext i
      fin_cases i
      simp [uStar, hu0]
    have hs : s = sStar := by
      have hs0 : s - ((u 0 + 7 / 4) ^ 2 - 1 / 4) = 0 := by linarith
      rw [hu0] at hs0
      norm_num [sStar] at hs0 ⊢
      linarith
    exact ⟨hu, hs⟩
  · ext i
    fin_cases i
    simp [Ad, Bd, g, xk, uStar, xNext]
    norm_num
  · intro hx
    have h0 := ((mem_boxSet_iff ..).mp hx 0).2
    simp only [xNext, Matrix.cons_val_fin_one] at h0
    norm_num at h0
  · intro hx
    have hxX := discGPPCIS_subset P Ad Bd μ σ β η dt lam X U hx
    have h0 := ((mem_boxSet_iff ..).mp hxX 0).2
    simp only [xNext, Matrix.cons_val_fin_one] at h0
    norm_num at h0
  · simp only [P, xk, xNext, quadLyapunov_def, dotProduct, Fin.sum_univ_one, Matrix.mulVec,
      Matrix.one_apply, Matrix.cons_val_fin_one]
    norm_num

/-- Strengthened Theorem 4.1 counterexample (zero-slack non-sublevel escape): even when the
unique global CLF-QP minimizer for every $\rho > 0$ has zero slack $s^\star = 0$ and satisfies
$V(x_{k+1}) \le (1 - \lambda) V(x_k)$, an arbitrary point $x_k \in \mathcal{S}_t$ can exit
$\mathcal{X}$ and $\mathcal{S}_t$ in one step. -/
theorem counterexample_thm_pcis_non_sublevel_set :
    ∃ (P Ad Bd K : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (X U : Set (Fin 2 → ℝ))
      (g μ σ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (β η dt : ℝ)
      (Rs : Matrix (Fin 2) (Fin 2) ℝ) (xk uk xNext : Fin 2 → ℝ),
      IsNominalCLF P Ad Bd K lam X ∧
      (∀ x ∈ X, InComponentwiseEnvelope g μ σ β x) ∧
      InDiscretizationBound P Ad Bd g μ η dt xk xNext uk ∧
      InStateEstimateBound xk xk 0 ∧
      Rs.PosDef ∧
      xk ∈ discGPPCIS P Ad Bd μ σ β η dt lam X U ∧
      IsDiscPcisConstraintFeasible P Ad Bd μ σ β η dt lam U xk uk 0 ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ u s, IsDiscPcisConstraintFeasible P Ad Bd μ σ β η dt lam U xk u s →
        clfQpCost Rs (nominalLinearFeedback K xk) uk ρ 0 ≤
          clfQpCost Rs (nominalLinearFeedback K xk) u ρ s ∧
        (clfQpCost Rs (nominalLinearFeedback K xk) uk ρ 0 =
          clfQpCost Rs (nominalLinearFeedback K xk) u ρ s → u = uk ∧ s = 0)) ∧
      xNext = Ad *ᵥ xk + Bd *ᵥ uk + g xk ∧
      quadLyapunov P xNext ≤ (1 - lam) * quadLyapunov P xk ∧
      xNext ∉ X ∧
      xNext ∉ discGPPCIS P Ad Bd μ σ β η dt lam X U := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ad : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let Bd : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![-1 / 2, 1 / 2]]
  let lam : ℝ := 3 / 4
  let X : Set (Fin 2 → ℝ) := boxSet ![-1, -1 / 4] ![1, 1 / 4]
  let U : Set (Fin 2 → ℝ) := boxSet ![-1, -1] ![1, 1]
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := 0
  let μ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := 0
  let σ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := 0
  let β : ℝ := 1
  let η : ℝ := 0
  let dt : ℝ := 1
  let Rs : Matrix (Fin 2) (Fin 2) ℝ := 1
  let xk : Fin 2 → ℝ := ![1, 0]
  let uk : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
  let xNext : Fin 2 → ℝ := ![0, 1 / 2]
  have hFeasUk : IsDiscPcisConstraintFeasible P Ad Bd μ σ β η dt lam U xk uk 0 := by
    rw [isDiscPcisConstraintFeasible_iff, discLyapunovSafetyLHS_def]
    refine ⟨?_, le_rfl, ?_⟩
    · rw [mem_boxSet_iff]
      intro i
      fin_cases i <;> norm_num [U, uk]
    · simp only [P, Ad, Bd, μ, σ, β, η, dt, lam, xk, uk, quadLyapunov_def, quadLyapunovGrad_def,
        dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
  have hNomEq : nominalLinearFeedback K xk = uk := by
    ext i
    fin_cases i <;>
      simp [K, xk, uk, Matrix.mulVec] <;>
      norm_num
  refine ⟨P, Ad, Bd, K, lam, X, U, g, μ, σ, β, η, dt, Rs, xk, uk, xNext,
    ?_, ?_, ?_, ?_, Matrix.PosDef.one, ?_, hFeasUk, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Matrix.PosDef.one, by norm_num [lam], fun x _ ↦ ?_⟩
    simp only [P, Ad, Bd, K, lam, quadLyapunov_def, nominalClosedLoopMap_def,
      nominalLinearFeedback_def, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.add_apply, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq, ite_true,
      ite_false]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · intro x _
    rw [inComponentwiseEnvelope_iff]
    intro i
    fin_cases i <;> simp [g, μ, σ, β]
  · rw [inDiscretizationBound_iff, discEulerModelDelta_def]
    have hV : quadLyapunov P xNext - quadLyapunov P xk -
        (quadLyapunov P (Ad *ᵥ xk + Bd *ᵥ uk + μ xk) - quadLyapunov P xk +
          quadLyapunovGrad P xk ⬝ᵥ (g xk - μ xk)) = 0 := by
      simp only [P, Ad, Bd, g, μ, xk, uk, xNext, quadLyapunov_def, quadLyapunovGrad_def,
        dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [hV]
    norm_num [η, dt]
  · rw [inStateEstimateBound_iff]
    simp
  · rw [mem_discGPPCIS_iff]
    refine ⟨?_, uk, hFeasUk⟩
    rw [mem_boxSet_iff]
    intro i
    fin_cases i <;> norm_num [X, xk]
  · intro ρ hρ u s hFeas
    have hs0 : 0 ≤ s := ((isDiscPcisConstraintFeasible_iff ..).mp hFeas).2.1
    have hZero : clfQpCost Rs (nominalLinearFeedback K xk) uk ρ 0 = 0 := by
      rw [hNomEq, clfQpCost_def]
      simp
    rw [hZero]
    refine ⟨clfQpCost_nonneg Matrix.PosDef.one.posSemidef _ u hρ.le hs0, fun hEq ↦ ?_⟩
    rcases (clfQpCost_eq_zero_iff Matrix.PosDef.one (nominalLinearFeedback K xk) u hρ hs0).mp
      hEq.symm with ⟨hu, hs⟩
    exact ⟨hu.trans hNomEq, hs⟩
  · ext i
    fin_cases i <;>
      simp [Ad, Bd, g, xk, uk, xNext, Matrix.smul_mulVec]
    norm_num
  · simp only [P, lam, xk, xNext, quadLyapunov_def, dotProduct, Fin.sum_univ_two, Matrix.mulVec,
      Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · intro hx
    have h1 := ((mem_boxSet_iff ..).mp hx 1).2
    simp only [xNext, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    norm_num at h1
  · intro hx
    have hxX := discGPPCIS_subset P Ad Bd μ σ β η dt lam X U hx
    have h1 := ((mem_boxSet_iff ..).mp hxX 1).2
    simp only [xNext, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    norm_num at h1

end Counterexamples

/-! ### Part 2: Genuine Non-Degenerate 2D Polynomial Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma poly2D_quadLyapunov_eval (x : Fin 2 → ℝ) :
    quadLyapunov (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) x =
      3 * (x 0) ^ 2 + 2 * (x 0) * (x 1) + (x 1) ^ 2 := by
  simp only [quadLyapunov_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma poly2D_quadLyapunovGrad_apply_zero (x : Fin 2 → ℝ) :
    quadLyapunovGrad (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) x 0 = 6 * x 0 + 2 * x 1 := by
  simp only [quadLyapunovGrad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma poly2D_quadLyapunovGrad_apply_one (x : Fin 2 → ℝ) :
    quadLyapunovGrad (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) x 1 = 2 * x 0 + 2 * x 1 := by
  simp only [quadLyapunovGrad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma poly2D_nominalClosedLoop_eval (x : Fin 2 → ℝ) :
    nominalClosedLoopMap
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + poly2DSamplingStep • poly2DMatA)
      (poly2DSamplingStep • poly2DMatB)
      (Matrix.of ![![(1 : ℝ), 0]]) x =
      ![x 0 + (1 / 100) * x 1, -(1 / 100) * x 0 + (49 / 50) * x 1] := by
  ext i
  fin_cases i <;>
    simp only [nominalClosedLoopMap_def, nominalLinearFeedback_def, poly2DSamplingStep_def,
      poly2DMatA_def, poly2DMatB_def, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq, ite_true, ite_false] <;>
    ring

private lemma poly2D_nominal_quad_decay (x : Fin 2 → ℝ) :
    quadLyapunov (Matrix.of ![![(3 : ℝ), 1], ![1, 1]])
      (nominalClosedLoopMap
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + poly2DSamplingStep • poly2DMatA)
        (poly2DSamplingStep • poly2DMatB)
        (Matrix.of ![![(1 : ℝ), 0]]) x) -
    quadLyapunov (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) x +
    (1 / 500 : ℝ) * quadLyapunov (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) x =
      -(118 / 10000) * (x 0) ^ 2 - (156 / 10000) * (x 1) ^ 2 -
        (21 / 10000) * (x 0 - x 1) ^ 2 := by
  rw [poly2D_nominalClosedLoop_eval, poly2D_quadLyapunov_eval, poly2D_quadLyapunov_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma poly2D_sublevel_feas_nominal {x : Fin 2 → ℝ}
    (hx : x ∈ lyapunovSublevelSet (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) (1 / 1000)) :
    x ∈ boxSet ![-20, -20] ![20, 20] ∧
      IsDiscPcisConstraintFeasible
        (Matrix.of ![![(3 : ℝ), 1], ![1, 1]])
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + poly2DSamplingStep • poly2DMatA)
        (poly2DSamplingStep • poly2DMatB)
        (fun x ↦ poly2DSamplingStep • poly2DResidual x)
        (fun x ↦ ![0, poly2DSamplingStep * (x 1) ^ 2])
        1 0 poly2DSamplingStep (1 / 500)
        (boxSet (fun _ : Fin 1 ↦ (-10 : ℝ)) (fun _ : Fin 1 ↦ (10 : ℝ)))
        x (nominalLinearFeedback (Matrix.of ![![(1 : ℝ), 0]]) x) 0 := by
  rw [mem_lyapunovSublevelSet_iff, poly2D_quadLyapunov_eval] at hx
  have hx0_sq : (x 0) ^ 2 ≤ 1 / 2000 := by
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hx1_sq : (x 1) ^ 2 ≤ 3 / 1000 := by
    nlinarith [sq_nonneg (x 0 + (1 / 3 : ℝ) * x 1)]
  have hx0_abs : |x 0| ≤ 1 / 10 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hx1_abs : |x 1| ≤ 1 / 10 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hx0_bounds := abs_le.mp hx0_abs
  have hx1_bounds := abs_le.mp hx1_abs
  refine ⟨?_, ?_⟩
  · rw [mem_boxSet_iff]
    intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  · rw [isDiscPcisConstraintFeasible_iff, discLyapunovSafetyLHS_def]
    refine ⟨?_, le_rfl, ?_⟩
    · rw [mem_boxSet_iff]
      intro i
      fin_cases i
      simp [nominalLinearFeedback_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      constructor <;> linarith
    · set y : Fin 2 → ℝ :=
        nominalClosedLoopMap
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + poly2DSamplingStep • poly2DMatA)
          (poly2DSamplingStep • poly2DMatB)
          (Matrix.of ![![(1 : ℝ), 0]]) x
      have hy_eq : y = ![x 0 + (1 / 100) * x 1, -(1 / 100) * x 0 + (49 / 50) * x 1] :=
        poly2D_nominalClosedLoop_eval x
      set δ : ℝ := (1 / 100 : ℝ) * (x 1) ^ 2
      have hStepVec :
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + poly2DSamplingStep • poly2DMatA) *ᵥ x +
            (poly2DSamplingStep • poly2DMatB) *ᵥ
              nominalLinearFeedback (Matrix.of ![![(1 : ℝ), 0]]) x +
            poly2DSamplingStep • poly2DResidual x =
            ![y 0, y 1 + δ] := by
        ext i
        fin_cases i <;>
          simp [y, δ, nominalClosedLoopMap_def, nominalLinearFeedback_def,
            poly2DSamplingStep_def, poly2DMatA_def, poly2DMatB_def, poly2DResidual_def,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hVStep :
          quadLyapunov (Matrix.of ![![(3 : ℝ), 1], ![1, 1]])
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) + poly2DSamplingStep • poly2DMatA) *ᵥ x +
              (poly2DSamplingStep • poly2DMatB) *ᵥ
                nominalLinearFeedback (Matrix.of ![![(1 : ℝ), 0]]) x +
              poly2DSamplingStep • poly2DResidual x) =
            quadLyapunov (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) y +
              2 * (y 0 + y 1) * δ + δ ^ 2 := by
        rw [hStepVec, poly2D_quadLyapunov_eval, poly2D_quadLyapunov_eval]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have hSumSigma :
          (∑ i : Fin 2, 1 * (![0, poly2DSamplingStep * (x 1) ^ 2] : Fin 2 → ℝ) i *
            |quadLyapunovGrad (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) x i|) =
            2 * δ * |x 0 + x 1| := by
        rw [Fin.sum_univ_two]
        simp only [δ, poly2DSamplingStep_def, poly2D_quadLyapunovGrad_apply_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
          zero_add, one_mul]
        have habs : |2 * x 0 + 2 * x 1| = 2 * |x 0 + x 1| := by
          rw [show 2 * x 0 + 2 * x 1 = 2 * (x 0 + x 1) by ring, abs_mul, abs_of_pos (by norm_num)]
        rw [habs]
        ring
      have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
      have hδ_le : δ ≤ 1 / 10000 := by dsimp only [δ]; nlinarith
      have hy_sum_le : y 0 + y 1 ≤ 1 / 5 := by
        rw [hy_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
      have hx_sum_abs : |x 0 + x 1| ≤ 1 / 5 := by
        rw [abs_le]
        constructor <;> linarith
      have hPert : 2 * (y 0 + y 1) * δ + δ ^ 2 + 2 * δ * |x 0 + x 1| ≤
          (100 / 10000 : ℝ) * (x 1) ^ 2 := by
        have h1 : 2 * (y 0 + y 1) * δ ≤ (2 / 5) * δ := by nlinarith
        have h2 : δ ^ 2 ≤ (1 / 10000) * δ := by nlinarith
        have h3 : 2 * δ * |x 0 + x 1| ≤ (2 / 5) * δ := by nlinarith
        have h4 : (2 / 5 + 1 / 10000 + 2 / 5) * δ ≤ 1 * δ := by nlinarith
        dsimp only [δ] at h1 h2 h3 h4 ⊢
        linarith
      have hNom :
          quadLyapunov (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) y -
            quadLyapunov (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) x +
            (1 / 500 : ℝ) * quadLyapunov (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) x =
            -(118 / 10000) * (x 0) ^ 2 - (156 / 10000) * (x 1) ^ 2 -
              (21 / 10000) * (x 0 - x 1) ^ 2 :=
        poly2D_nominal_quad_decay x
      have hSq0 : 0 ≤ (118 / 10000 : ℝ) * (x 0) ^ 2 := by positivity
      have hSq1 : 0 ≤ (x 1) ^ 2 := sq_nonneg (x 1)
      have hSqDiff : 0 ≤ (21 / 10000 : ℝ) * (x 0 - x 1) ^ 2 := by positivity
      rw [hVStep, hSumSigma]
      simp only [zero_mul, add_zero]
      linarith

private lemma poly2D_sublevel_sub_discGPPCIS :
    lyapunovSublevelSet (Matrix.of ![![(3 : ℝ), 1], ![1, 1]]) (1 / 1000) ⊆
      discGPPCIS
        (Matrix.of ![![(3 : ℝ), 1], ![1, 1]])
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + poly2DSamplingStep • poly2DMatA)
        (poly2DSamplingStep • poly2DMatB)
        (fun x ↦ poly2DSamplingStep • poly2DResidual x)
        (fun x ↦ ![0, poly2DSamplingStep * (x 1) ^ 2])
        1 0 poly2DSamplingStep (1 / 500)
        (boxSet ![-20, -20] ![20, 20])
        (boxSet (fun _ : Fin 1 ↦ (-10 : ℝ)) (fun _ : Fin 1 ↦ (10 : ℝ))) := by
  intro x hx
  rcases poly2D_sublevel_feas_nominal hx with ⟨hxX, hFeas⟩
  exact (mem_discGPPCIS_iff ..).mpr ⟨hxX, nominalLinearFeedback (Matrix.of ![![(1 : ℝ), 0]]) x,
    hFeas⟩

/-- Genuine non-degenerate 2D polynomial Euler-discretized joint non-vacuity witness:
all assumptions (`IsNominalCLF`, $\Omega_\alpha(P) \subseteq \mathcal{S}_t$, zero-slack QP
feasibility, `InComponentwiseEnvelope`, `InDiscretizationBound`) and one-step invariance hold
simultaneously at a non-trivial state $x_0 = (1/100, -1/100)^\top$ with $g(x_0) \neq 0$ and
$\sigma(x_0) \neq 0$. -/
theorem poly2D_intended_domain_nonvacuity :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 1]]
    let Ad := (1 : Matrix (Fin 2) (Fin 2) ℝ) + poly2DSamplingStep • poly2DMatA
    let Bd := poly2DSamplingStep • poly2DMatB
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let X : Set (Fin 2 → ℝ) := boxSet ![-20, -20] ![20, 20]
    let U : Set (Fin 1 → ℝ) := boxSet (fun _ : Fin 1 ↦ -10) (fun _ : Fin 1 ↦ 10)
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ poly2DSamplingStep • poly2DResidual x
    let μ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := g
    let σ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![0, poly2DSamplingStep * (x 1) ^ 2]
    let β : ℝ := 1
    let η : ℝ := 0
    let lam : ℝ := 1 / 500
    let α : ℝ := 1 / 1000
    let x₀ : Fin 2 → ℝ := ![1 / 100, -1 / 100]
    let u₀ := nominalLinearFeedback K x₀
    let xNext := Ad *ᵥ x₀ + Bd *ᵥ u₀ + g x₀
    x₀ ≠ 0 ∧ g x₀ ≠ 0 ∧ σ x₀ ≠ 0 ∧ K ≠ 0 ∧ (0 : ℝ) < α ∧
      x₀ ∈ lyapunovSublevelSet P α ∧
      IsNominalCLF P Ad Bd K lam X ∧
      lyapunovSublevelSet P α ⊆ discGPPCIS P Ad Bd μ σ β η poly2DSamplingStep lam X U ∧
      IsDiscPcisConstraintFeasible P Ad Bd μ σ β η poly2DSamplingStep lam U x₀ u₀ 0 ∧
      InComponentwiseEnvelope g μ σ β x₀ ∧
      InDiscretizationBound P Ad Bd g μ η poly2DSamplingStep x₀ xNext u₀ ∧
      xNext ∈ lyapunovSublevelSet P α ∧
      xNext ∈ discGPPCIS P Ad Bd μ σ β η poly2DSamplingStep lam X U ∧
      xNext ∈ X ∧
      u₀ ∈ U := by
  intro P Ad Bd K X U g μ σ β η lam α x₀ u₀ xNext
  have hP : P.PosDef := posDef_twoByTwo_threeOneOne
  have hx₀_mem : x₀ ∈ lyapunovSublevelSet P α := by
    rw [mem_lyapunovSublevelSet_iff, poly2D_quadLyapunov_eval]
    simp only [x₀, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hSub : lyapunovSublevelSet P α ⊆
      discGPPCIS P Ad Bd μ σ β η poly2DSamplingStep lam X U :=
    poly2D_sublevel_sub_discGPPCIS
  have hFeas₀ : IsDiscPcisConstraintFeasible P Ad Bd μ σ β η poly2DSamplingStep lam U x₀ u₀ 0 :=
    (poly2D_sublevel_feas_nominal hx₀_mem).2
  have hEnv₀ : InComponentwiseEnvelope g μ σ β x₀ := by
    rw [inComponentwiseEnvelope_iff]
    intro i
    fin_cases i <;>
      simp only [g, μ, σ, β, x₀, poly2DSamplingStep_def, poly2DResidual_def, Pi.smul_apply,
        smul_eq_mul, sub_self, abs_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      norm_num
  have hDisc₀ : InDiscretizationBound P Ad Bd g μ η poly2DSamplingStep x₀ xNext u₀ := by
    rw [inDiscretizationBound_iff, discEulerModelDelta_def]
    have hzero : quadLyapunov P xNext - quadLyapunov P x₀ -
        (quadLyapunov P (Ad *ᵥ x₀ + Bd *ᵥ u₀ + μ x₀) - quadLyapunov P x₀ +
          quadLyapunovGrad P x₀ ⬝ᵥ (g x₀ - μ x₀)) = 0 := by
      simp [xNext, g, μ]
    rw [hzero]
    simp [η]
  have hInv := sublevelSet_step_invariance_of_discGPPCIS hP.posSemidef (by norm_num [lam])
    hSub hx₀_mem hFeas₀ hEnv₀ hDisc₀
  refine ⟨?_, ?_, ?_, ?_, by norm_num [α], hx₀_mem, ?_, hSub, hFeas₀, hEnv₀, hDisc₀, hInv⟩
  · intro h0
    have h := congrFun h0 0
    simp only [x₀, Pi.zero_apply, Matrix.cons_val_zero] at h
    norm_num at h
  · intro h0
    have h := congrFun h0 1
    simp only [g, x₀, poly2DSamplingStep_def, poly2DResidual_def, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    norm_num at h
  · intro h0
    have h := congrFun h0 1
    simp only [σ, x₀, poly2DSamplingStep_def, Pi.zero_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    norm_num at h
  · intro h0
    have h := congrFun (congrFun h0 0) 0
    simp only [K, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero] at h
    norm_num at h
  · refine ⟨hP, by norm_num [lam], fun x _ ↦ ?_⟩
    have hNom := poly2D_nominal_quad_decay x
    have hSq0 : 0 ≤ (118 / 10000 : ℝ) * (x 0) ^ 2 := by positivity
    have hSq1 : 0 ≤ (156 / 10000 : ℝ) * (x 1) ^ 2 := by positivity
    have hSqDiff : 0 ≤ (21 / 10000 : ℝ) * (x 0 - x 1) ^ 2 := by positivity
    dsimp only [P, Ad, Bd, K, lam]
    linarith

/-- Genuine non-degenerate continuous-time 2D polynomial non-vacuity witness with strictly
positive GP uncertainty $\sigma(x_0) = 1/10 > 0$ and $g(x_0) \neq \mu(x_0)$:
$x_0 = (1, -1)^\top$ satisfies `InEuclideanGPEnvelope`, belongs to `contGPPCIS`, and admits
an admissible control $u \in \mathcal{U}$ achieving $\nabla V(x_0)^\top f(x_0, u) \le
-\lambda V(x_0)$. -/
theorem poly2D_contGPPCIS_nonvacuity :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 1]]
    let μ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![0, (x 1) ^ 2 - 1 / 20]
    let σ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1 / 10
    let β : ℝ := 1
    let lam : ℝ := 1 / 10
    let X : Set (Fin 2 → ℝ) := boxSet ![-20, -20] ![20, 20]
    let U : Set (Fin 1 → ℝ) := boxSet (fun _ : Fin 1 ↦ -10) (fun _ : Fin 1 ↦ 10)
    let x₀ : Fin 2 → ℝ := ![1, -1]
    x₀ ≠ 0 ∧ poly2DResidual x₀ ≠ μ x₀ ∧ 0 < σ x₀ ∧
      InEuclideanGPEnvelope poly2DResidual μ σ β x₀ ∧
      x₀ ∈ contGPPCIS P poly2DMatA poly2DMatB μ σ β lam X U ∧
      ∃ u ∈ U, quadLyapunovGrad P x₀ ⬝ᵥ
        controlAffinePlant poly2DMatA poly2DMatB poly2DResidual x₀ u ≤
          -lam * quadLyapunov P x₀ := by
  intro P μ σ β lam X U x₀
  have hEnv : InEuclideanGPEnvelope poly2DResidual μ σ β x₀ := by
    rw [inEuclideanGPEnvelope_iff]
    have hdot : (poly2DResidual x₀ - μ x₀) ⬝ᵥ (poly2DResidual x₀ - μ x₀) = (1 / 20 : ℝ) ^ 2 := by
      simp only [poly2DResidual_def, μ, x₀, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [hdot, Real.sqrt_sq (by norm_num)]
    norm_num [β, σ]
  have hx₀_pcis : x₀ ∈ contGPPCIS P poly2DMatA poly2DMatB μ σ β lam X U := by
    rw [mem_contGPPCIS_iff]
    refine ⟨?_, ![0], ?_, ?_⟩
    · rw [mem_boxSet_iff]
      intro i
      fin_cases i <;> norm_num [X, x₀]
    · rw [mem_boxSet_iff]
      intro i
      fin_cases i; norm_num [U]
    · rw [contLyapunovSafetyLHS_def]
      have hgradDot : quadLyapunovGrad P x₀ ⬝ᵥ quadLyapunovGrad P x₀ = (4 : ℝ) ^ 2 := by
        simp only [P, x₀, quadLyapunovGrad_def, dotProduct, Fin.sum_univ_two, Matrix.mulVec,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        norm_num
      rw [hgradDot, Real.sqrt_sq (by norm_num)]
      simp only [P, poly2DMatA_def, poly2DMatB_def, μ, σ, β, lam, x₀, quadLyapunov_def,
        quadLyapunovGrad_def, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mulVec,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  refine ⟨?_, ?_, by norm_num [σ], hEnv, hx₀_pcis,
    exists_contLyapunov_decay_of_mem_contGPPCIS hx₀_pcis hEnv⟩
  · intro h0
    have h := congrFun h0 0
    simp only [x₀, Pi.zero_apply, Matrix.cons_val_zero] at h
    norm_num at h
  · intro hEq
    have h := congrFun hEq 1
    simp only [poly2DResidual_def, μ, x₀, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    norm_num at h

end NonVacuityWitnesses

end

end Papers.arxiv_2605_09772
