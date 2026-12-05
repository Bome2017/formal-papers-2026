module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangyan Liao, Chenglei Yu, Yuchen Yang,
   Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu, "Path Integral Value Matching for
   Linear Quadratic Stochastic Optimal Control", arXiv:2608.10777 (v1),
   https://arxiv.org/abs/2608.10777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Papers.arxiv_2608_10777.BootstrappingConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Theorem 3.3 Joint Intended-Domain Non-Vacuity Witness on MultiWienerSpace

This module constructs an explicit, non-degenerate LQ-SOC problem and value function
`V x t = cos (x 0) + 2 * (1 - t)` with terminal cost `g x = cos (x 0)` and running cost
`f x t = 2 + (1 / 2) * cos (x 0) + (1 / 2) * (sin (x 0)) ^ 2 ≥ 1 > 0` on
`MultiWienerSpace (Fin d)` (`1 ≤ d`), jointly satisfying:
* `IsHJBSolution prob V` with `|V| ≤ 3` and `‖u*‖² ≤ 1`;
* `IsControlledDiffusionFrom prob (toNNRealUnit t) (isFilteredIndepPreBrownian_multiWiener d) 0`
  for every `(x, t) ∈ ℝ^d × [0, 1]`;
* `IsFellerBootstrapping prob (fun _ _ ↦ multiWienerMeasure (Fin d)) (wienerShiftedTrajectory d) ε`
  for every step `ε > 0`; and
* `tendstoUniformly_valueIteration_of_bootstrapping` (`V_seq k → V` uniformly on
  `SpaceTimeUnit d`) for any continuous bounded-below initial function `V_seq 0` pinned to
  `prob.g` at `t = 1`.

## Main declarations

* `Papers.arxiv_2608_10777.exists_theorem33_bootstrapping_multiWiener_witness`

## Source correspondence

* `chapters/3_method.tex`.
* `chapters/5_appendix.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2608_10777

section Theorem33WienerWitness

private def coord0CLM {d : ℕ} (hd : 1 ≤ d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj ⟨0, hd⟩

private lemma coord0CLM_apply {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    coord0CLM hd x = x ⟨0, hd⟩ := rfl

private lemma coord0_single {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    coord0CLM hd (EuclideanSpace.single i (1 : ℝ)) = if i = ⟨0, hd⟩ then 1 else 0 := by
  simp [coord0CLM_apply, eq_comm]

private lemma euclidean_single_zero_eq {d : ℕ} (hd : 1 ≤ d) (k : Fin d) :
    EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) k = if k = ⟨0, hd⟩ then 1 else 0 := by
  simp

private lemma contDiff_cos_coord0 {d : ℕ} (hd : 1 ≤ d) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y ⟨0, hd⟩)) :=
  Real.contDiff_cos.comp (coord0CLM hd).contDiff

private lemma fderiv_cos_coord0 {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y ⟨0, hd⟩)) x =
      (-Real.sin (x ⟨0, hd⟩)) • coord0CLM hd := by
  have hd_cos : HasDerivAt Real.cos (-Real.sin (x ⟨0, hd⟩)) (x ⟨0, hd⟩) :=
    Real.hasDerivAt_cos (x ⟨0, hd⟩)
  have hf := hd_cos.comp_hasFDerivAt x (coord0CLM hd).hasFDerivAt
  change fderiv ℝ (fun y ↦ Real.cos (coord0CLM hd y)) x = _
  have heq : (fun y ↦ Real.cos (coord0CLM hd y)) = Real.cos ∘ coord0CLM hd := rfl
  rw [heq, hf.fderiv]

private lemma fderiv_cos_coord0_add_const {d : ℕ} (hd : 1 ≤ d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y ⟨0, hd⟩) + c) x =
      (-Real.sin (x ⟨0, hd⟩)) • coord0CLM hd := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y ⟨0, hd⟩))
      ((-Real.sin (x ⟨0, hd⟩)) • coord0CLM hd) x := by
    rw [← fderiv_cos_coord0 hd x]
    exact (contDiff_cos_coord0 hd).differentiable (by decide) x |>.hasFDerivAt
  simpa using (h1.fun_add (hasFDerivAt_const c x)).fderiv

private lemma grad_cos_coord0_add_const {d : ℕ} (hd : 1 ≤ d) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.cos (z ⟨0, hd⟩) + c) y
      (EuclideanSpace.single i (1 : ℝ)) =
      if i = ⟨0, hd⟩ then -Real.sin (y ⟨0, hd⟩) else 0 := by
  rw [fderiv_cos_coord0_add_const hd c y, smul_apply, coord0_single hd i, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 3.3**:
for any `1 ≤ d` and `0 < ε`, the non-quadratic bounded smooth problem with `b = 0`, `σ = I`,
`g(x) = cos(x₀)`, `f(x, t) = 2 + (1/2) cos(x₀) + (1/2) sin²(x₀) ≥ 1`, and value function
`V(x, t) = cos(x₀) + 2(1 - t)` jointly satisfies:
1. `IsHJBSolution prob V` with non-constant `g`, `1 ≤ prob.f`, `|V| ≤ 3`, `‖u*‖² ≤ 1`;
2. `IsControlledDiffusionFrom prob (toNNRealUnit t) (isFilteredIndepPreBrownian_multiWiener d) 0`
   at every `(x, t) ∈ ℝ^d × [0, 1]`;
3. `IsFellerBootstrapping prob (fun _ _ ↦ multiWienerMeasure (Fin d))
   (wienerShiftedTrajectory d) ε`;
4. `bootstrappingExpectationOp` fixed-point identity without callback axioms; and
5. uniform value-iteration convergence (`TendstoUniformly`) of Theorem 3.3 starting from
   `V_seq 0 x t = prob.g x`. -/
theorem exists_theorem33_bootstrapping_multiWiener_witness {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ≥0} (hε : 0 < ε) :
    let Ω := MultiWienerSpace (Fin d)
    let P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω :=
      fun _ _ ↦ multiWienerMeasure (Fin d)
    let X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
      wienerShiftedTrajectory d
    let prob : LQOptimalControl d d :=
      { b := 0
        σ := fun _ ↦ 1
        f := fun x _ ↦ 2 + (1 / 2 : ℝ) * Real.cos (x ⟨0, hd⟩) +
          (1 / 2 : ℝ) * (Real.sin (x ⟨0, hd⟩)) ^ 2
        g := fun x ↦ Real.cos (x ⟨0, hd⟩) }
    let V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ Real.cos (x ⟨0, hd⟩) + 2 * (1 - t)
    IsFellerBootstrapping prob P_xt X_xt ε ∧
    ∃ (V_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
      IsHJBSolution prob V ∧
      (∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ prob.f x r) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, -3 ≤ V x t ∧ V x t ≤ 3) ∧
      (∀ x t, IsControlledDiffusionFrom prob (toNNRealUnit t)
        (isFilteredIndepPreBrownian_multiWiener d) 0 (X_xt x t)) ∧
      (∀ x (t : Set.Icc (0 : ℝ) 1), coleHopfTransform V x t.1 =
        bootstrappingExpectationOp prob P_xt X_xt ε (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t)) ∧
      (∀ k x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
        V_seq (k + 1) x t.1 = valueIterationStep prob P_xt X_xt ε (V_seq k) x t) ∧
      TendstoUniformly (fun k (p : SpaceTimeUnit d) ↦ V_seq k p.1 p.2.1)
        (fun p : SpaceTimeUnit d ↦ V p.1 p.2.1) atTop := by
  intro Ω P_xt X_xt prob V
  have hf_cont : Continuous (Function.uncurry prob.f) := by
    have heq : Function.uncurry prob.f = fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        2 + (1 / 2 : ℝ) * Real.cos (coord0CLM hd p.1) +
          (1 / 2 : ℝ) * (Real.sin (coord0CLM hd p.1)) ^ 2 := by
      ext ⟨x, t⟩; rfl
    rw [heq]
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ coord0CLM hd p.1) :=
      (coord0CLM hd).continuous.comp continuous_fst
    exact (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp hc))).add
      (continuous_const.mul ((Real.continuous_sin.comp hc).pow 2))
  have hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ prob.f x r := fun x r _ ↦ by
    dsimp only [prob]
    nlinarith [Real.neg_one_le_cos (x ⟨0, hd⟩), sq_nonneg (Real.sin (x ⟨0, hd⟩))]
  have hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r :=
    fun x r hr ↦ zero_le_one.trans (hf_lb x r hr)
  have hFeller := isFellerBootstrapping_multiWiener prob hf_cont hf_nn ε
  have hV_c12 : IsSpaceTimeC12 (fun t x ↦ V x t) := by
    refine ⟨fun x t ↦ ?_, ?_, fun t ↦ (contDiff_cos_coord0 hd).add contDiff_const, ?_, ?_⟩
    · have hd_t : HasDerivAt (fun s : ℝ ↦ Real.cos (x ⟨0, hd⟩) + 2 * (1 - s)) (-2 : ℝ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        simpa [mul_neg, mul_one] using (hasDerivAt_const t (Real.cos (x ⟨0, hd⟩))).fun_add
          (h1.const_mul 2)
      exact hd_t.differentiableAt
    · have heq : (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
          deriv (fun s ↦ V x s) t) = fun _ ↦ (-2 : ℝ) := by
        ext ⟨t, x⟩
        have hd_t : HasDerivAt (fun s : ℝ ↦ Real.cos (x ⟨0, hd⟩) + 2 * (1 - s)) (-2 : ℝ) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
          simpa [mul_neg, mul_one] using (hasDerivAt_const t (Real.cos (x ⟨0, hd⟩))).fun_add
            (h1.const_mul 2)
        exact hd_t.deriv
      rw [heq]; exact continuous_const
    · have heq : (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ V y t) x) =
          fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (-Real.sin (coord0CLM hd p.2)) • coord0CLM hd := by
        ext ⟨t, x⟩ v
        change fderiv ℝ (fun y ↦ Real.cos (y ⟨0, hd⟩) + 2 * (1 - t)) x v = _
        rw [fderiv_cos_coord0_add_const hd (2 * (1 - t)) x]
        rfl
      rw [heq]
      exact ((Real.continuous_sin.comp
        ((coord0CLM hd).continuous.comp continuous_snd)).neg).smul continuous_const
    · have heq : (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z t) y) x) =
          fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (-Real.cos (coord0CLM hd p.2)) • ((coord0CLM hd).smulRight (coord0CLM hd)) := by
        ext ⟨t, x⟩ v w
        have hfn : (fun y ↦ fderiv ℝ (fun z ↦ V z t) y) =
            fun y ↦ (-Real.sin (coord0CLM hd y)) • coord0CLM hd := by
          ext y u
          change fderiv ℝ (fun z ↦ Real.cos (z ⟨0, hd⟩) + 2 * (1 - t)) y u = _
          rw [fderiv_cos_coord0_add_const hd (2 * (1 - t)) y]
          rfl
        have hd_sin : HasDerivAt (fun r : ℝ ↦ -Real.sin r) (-Real.cos (coord0CLM hd x))
            (coord0CLM hd x) :=
          (Real.hasDerivAt_sin (coord0CLM hd x)).neg
        have hfd : HasFDerivAt (fun y ↦ (-Real.sin (coord0CLM hd y)) • coord0CLM hd)
            (((-Real.cos (coord0CLM hd x)) • coord0CLM hd).smulRight (coord0CLM hd)) x :=
          (hd_sin.comp_hasFDerivAt x (coord0CLM hd).hasFDerivAt).smul_const (coord0CLM hd)
        rw [Function.uncurry_apply_pair, hfn, hfd.fderiv]
        simp [ContinuousLinearMap.smulRight_apply, mul_assoc]
      rw [heq]
      exact ((Real.continuous_cos.comp
        ((coord0CLM hd).continuous.comp continuous_snd)).neg).smul continuous_const
  have hspaceGrad_V (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
      spaceGrad V x t i = if i = ⟨0, hd⟩ then -Real.sin (x ⟨0, hd⟩) else 0 := by
    rw [spaceGrad_apply]
    exact grad_cos_coord0_add_const hd (2 * (1 - t)) x i
  have hopt_at (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      optimalControl prob.σ V x t =
        (Real.sin (x ⟨0, hd⟩)) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
    ext r
    rw [optimalControl_coord]
    have hsum : ∑ i : Fin d, prob.σ t i r * spaceGrad V x t i = spaceGrad V x t r := by
      simp [prob, Matrix.one_apply]
    have hlhs : -∑ i : Fin d, prob.σ t i r * spaceTimeGradCoord (fun s y ↦ V y s) i t x =
        -(∑ i : Fin d, prob.σ t i r * spaceGrad V x t i) := by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [spaceTimeGradCoord_apply, spaceGrad_apply]
    rw [hlhs, hsum, hspaceGrad_V x t r, PiLp.smul_apply, smul_eq_mul, euclidean_single_zero_eq hd r]
    split_ifs <;> ring
  have hV : IsHJBSolution prob V := by
    rw [isHJBSolution_iff]
    refine ⟨hV_c12, fun x ↦ by simp [V, prob], fun x t _ ↦ ?_⟩
    have htime : timeDeriv V x t = -2 := by
      rw [timeDeriv_apply]
      have hd_t : HasDerivAt (fun s : ℝ ↦ Real.cos (x ⟨0, hd⟩) + 2 * (1 - s)) (-2 : ℝ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        simpa [mul_neg, mul_one] using (hasDerivAt_const t (Real.cos (x ⟨0, hd⟩))).fun_add
          (h1.const_mul 2)
      exact hd_t.deriv
    have hnorm_opt : ‖optimalControl prob.σ V x t‖ ^ 2 = (Real.sin (x ⟨0, hd⟩)) ^ 2 := by
      rw [hopt_at x t, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, sq_abs]
    have hhess : diffusionHessianTrace prob.σ V x t = -Real.cos (x ⟨0, hd⟩) := by
      rw [diffusionHessianTrace_apply]
      have hgrad_fn (i : Fin d) :
          (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun z ↦ V z t) y
            (EuclideanSpace.single i 1)) =
          fun y ↦ if i = ⟨0, hd⟩ then -Real.sin (y ⟨0, hd⟩) else 0 := by
        ext y
        exact grad_cos_coord0_add_const hd (2 * (1 - t)) y i
      have hsig (i j : Fin d) :
          ∑ k : Fin d, prob.σ t i k * prob.σ t j k = if i = j then 1 else 0 := by
        dsimp only [prob]
        simp [Matrix.one_apply]
      have hterm (i j : Fin d) :
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z t) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single j 1) * (∑ k : Fin d, prob.σ t i k * prob.σ t j k) =
          if i = ⟨0, hd⟩ ∧ j = ⟨0, hd⟩ then -Real.cos (x ⟨0, hd⟩) else 0 := by
        rw [hgrad_fn i, hsig i j]
        by_cases hi : i = ⟨0, hd⟩
        · subst hi
          by_cases hj : j = ⟨0, hd⟩
          · subst hj
            have hfd_sin : HasFDerivAt
                (fun y : EuclideanSpace ℝ (Fin d) ↦ -Real.sin (coord0CLM hd y))
                ((-Real.cos (x ⟨0, hd⟩)) • coord0CLM hd) x := by
              have hd_s : HasDerivAt (fun r : ℝ ↦ -Real.sin r) (-Real.cos (x ⟨0, hd⟩))
                  (coord0CLM hd x) :=
                (Real.hasDerivAt_sin (x ⟨0, hd⟩)).neg
              exact hd_s.comp_hasFDerivAt x (coord0CLM hd).hasFDerivAt
            have hif : (fun y : EuclideanSpace ℝ (Fin d) ↦
                if (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ then -Real.sin (y ⟨0, hd⟩) else 0) =
                fun y ↦ -Real.sin (coord0CLM hd y) := by ext y; simp [coord0CLM_apply]
            rw [hif, hfd_sin.fderiv]
            simp [coord0_single hd]
          · simp [Ne.symm hj, hj]
        · have hfun0 : (fun y : EuclideanSpace ℝ (Fin d) ↦
              if i = ⟨0, hd⟩ then -Real.sin (y ⟨0, hd⟩) else 0) = fun _ ↦ (0 : ℝ) := by
            ext y; simp [hi]
          rw [hfun0, fderiv_const_apply]
          simp [hi]
      simp_rw [hterm]
      simp [ite_and]
    have hb_eq : prob.b x t = 0 := rfl
    rw [htime, hb_eq, inner_zero_right, hnorm_opt, hhess]
    dsimp only [prob]
    ring
  have hV_bdd : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, -3 ≤ V x t ∧ V x t ≤ 3 := fun x t ht ↦ by
    dsimp only [V]
    have hc1 := Real.neg_one_le_cos (x ⟨0, hd⟩)
    have hc2 := Real.cos_le_one (x ⟨0, hd⟩)
    constructor <;> linarith [ht.1, ht.2]
  have hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (-3 : ℝ) ≤ V x t := fun x t ht ↦ (hV_bdd x t ht).1
  have hV_ub : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V x t ≤ (3 : ℝ) := fun x t ht ↦ (hV_bdd x t ht).2
  have hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ (1 : ℝ) := by
    intro x τ _
    rw [hopt_at x τ, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, sq_abs]
    exact Real.sin_sq_le_one _
  have hX0_all (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1) :
      IsControlledDiffusionFrom prob (toNNRealUnit t)
        (isFilteredIndepPreBrownian_multiWiener d) 0 (X_xt x t) := by
    have hraw := isControlledDiffusionFrom_multiWiener_zero_shift (prob := prob)
      (show prob.b = 0 by rfl) (show prob.σ = fun _ ↦ 1 by rfl) (toNNRealUnit_le_one t) x
    simpa only [X_xt, wienerShiftedTrajectory_def] using hraw
  have hinit (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1) :
      X_xt x t (toNNRealUnit t) =ᵐ[P_xt x t] fun _ ↦ x :=
    .of_forall fun ω ↦ wienerShiftedTrajectory_at_start d x t ω
  have hf_path (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1) :
      ∀ᵐ ω ∂(P_xt x t), IntegrableOn (fun τ ↦ prob.f (X_xt x t τ ω) (τ : ℝ))
        (Set.Ioc (toNNRealUnit t) 1) nnvolume := by
    refine .of_forall fun ω ↦ ?_
    have hcont_X : Continuous (fun τ : ℝ≥0 ↦ X_xt x t τ ω) := by
      have heq : (fun τ : ℝ≥0 ↦ X_xt x t τ ω) = fun τ ↦
          x + WithLp.toLp 2 (fun i ↦ multiWienerCoord i (max τ (toNNRealUnit t)) ω -
            multiWienerCoord i (toNNRealUnit t) ω) := by
        funext τ; simp only [X_xt, wienerShiftedTrajectory_def]
      rw [heq]
      exact continuous_const.add
        ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <| continuous_pi fun i ↦
          ((continuous_multiWienerCoord i ω).comp (continuous_id.max continuous_const)).sub
            continuous_const)
    exact ((hf_cont.comp (hcont_X.prodMk NNReal.continuous_coe)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hfix (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1) :
      coleHopfTransform V x t.1 =
        bootstrappingExpectationOp prob P_xt X_xt ε (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t) :=
    coleHopfTransform_eq_bootstrappingExpectationOp_of_isHJBSolution prob ε
      (fun _ _ ↦ isFilteredIndepPreBrownian_multiWiener d) hX0_all hinit hV hf_cont hf_path
      hu_opt_bd hV_lb x t
  let V_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    Nat.rec (fun x _ ↦ prob.g x) fun _ prev x t ↦
      if ht : (0 : ℝ) ≤ t ∧ t < 1 then
        valueIterationStep prob P_xt X_xt ε prev x ⟨t, ht.1, ht.2.le⟩
      else prob.g x
  have hV0_cont : Continuous (Function.uncurry (V_seq 0)) :=
    (Real.continuous_cos.comp ((coord0CLM hd).continuous.comp continuous_fst))
  have hV0_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (-1 : ℝ) ≤ V_seq 0 x t := fun x _ _ ↦
    Real.neg_one_le_cos _
  have hV_seq_term : ∀ k x, V_seq k x 1 = prob.g x := fun k x ↦ by
    cases k with
    | zero => rfl
    | succ k => simp [V_seq]
  have hV_seq_step : ∀ k x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      V_seq (k + 1) x t.1 = valueIterationStep prob P_xt X_xt ε (V_seq k) x t := by
    intro k x t ht
    have hmem : (0 : ℝ) ≤ t.1 ∧ t.1 < 1 := ⟨t.2.1, ht⟩
    change (if ht' : (0 : ℝ) ≤ t.1 ∧ t.1 < 1 then
      valueIterationStep prob P_xt X_xt ε (V_seq k) x ⟨t.1, ht'.1, ht'.2.le⟩ else prob.g x) = _
    split_ifs
    rfl
  have hconv := tendstoUniformly_valueIteration_of_bootstrapping prob P_xt X_xt hε hFeller hf_cont
    zero_lt_one hf_lb (fun _ _ ↦ isFilteredIndepPreBrownian_multiWiener d) hX0_all hinit hf_path
    hV hu_opt_bd hV_lb hV_ub V_seq hV0_cont hV0_lb hV_seq_term hV_seq_step
  exact ⟨hFeller, V_seq, hV, hf_lb, hV_bdd, hX0_all, hfix, hV_seq_step, hconv⟩

end Theorem33WienerWitness

end Papers.arxiv_2608_10777
end
