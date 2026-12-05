module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089 (v2), https://arxiv.org/abs/2605.19089v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19089.Copp3AndExamples
public import Papers.arxiv_2605_19089.CoppConvergence
public import Papers.arxiv_2605_19089.GoppConvergence
public import Papers.arxiv_2605_19089.GoppInexactConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Concrete Non-Degenerate COPP2 and GOPP3 Joint-Satisfiability Instantiations

Provides explicit finite-horizon (`N = 2`) chain-of-integrator problem instances witnessing that
the hypotheses of the main COPP2 and GOPP3 convergence, reachability, control-bound, and KKT
theorems of `arXiv:2605.19089v2` (`2026-10-30`) are jointly satisfied on non-degenerate domain
objects under standard Lean axioms:

1. **COPP2 instance (`nondegenerateCopp2Program`)**: 2-stage (`d = 1, N = 2, Δ = 1`) quadratic
   path parameterization with coupled affine state-control constraints (`|u| ≤ 1`, `1 ≤ x + u ≤ 5`),
   box state bounds `[1, 4]`, distinct feasible trajectories, `IsCOPP`, `HasLipschitzControlBounds`,
   uniform Lipschitz bounds (`prop_lipschitz_rddp_v2`), polytopic backward reachable sets, existence
   of an `IsBidirectionalRddpSequence`, Theorem 1 gap certificates, and full-limit Theorem 2
   global optimality convergence (`nondegenerateCopp2Program_joint`).
2. **GOPP3 instance (`nondegenerateGopp3Program`)**: 2-stage (`d = 2, N = 2, Δ = 1`) third-order
   problem featuring genuinely non-convex `C^1` DC jerk constraints (`jerkUpperDcFun`,
   `jerkLowerDcFun` with `f₂ ≠ 0`), terminal equality/box structure, distinct non-optimal and
   improved feasible trajectories, uniform convexified Slater's condition at every feasible
   trajectory (`nondegenerateGopp3Program_slater_all_feasible`), exact DC KKT convergence and
   polytopic convexified COPP3 one-step reachable set (`nondegenerateGopp3Program_joint`), and
   strictly conservative inexact Theorem 3 KKT convergence
   (`nondegenerateGopp3Program_inexact_joint`).

## Main declarations

- `Papers.arxiv_2605_19089.nondegenerateCopp2Program`,
  `Papers.arxiv_2605_19089.nondegenerateCopp2Program_isCOPP`,
  `Papers.arxiv_2605_19089.nondegenerateCopp2Program_joint`
- `Papers.arxiv_2605_19089.nondegenerateGopp3Program`,
  `Papers.arxiv_2605_19089.nondegenerateGopp3Program_isGOPP`,
  `Papers.arxiv_2605_19089.nondegenerateGopp3Program_slater_all_feasible`,
  `Papers.arxiv_2605_19089.nondegenerateGopp3Program_joint`,
  `Papers.arxiv_2605_19089.nondegenerateGopp3Program_inexact_joint`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Section 3.2 (`prop:Lipschitz` via `prop_lipschitz_rddp_v2`, `thm:near_optimality_gap`,
  `thm:adrp_optimal`), Section 5.1 (`subsec:ardp_copp2`), and Lemma 1
  (`lemma:convexity_reachset_valfunc`) via `nondegenerateCopp2Program_joint`
- Section 4 (`subsec:gopp_process`, `alg:ardp_gopp`, `def:local_exactness`, `thm:general_KKT`,
  `thm:KKT_exact_reachable_set`), Section 5.2.2 (`sub2sec:backward_set_copp3_clip`), and
  Appendix A Example 2 (`eq:jerk_constraint`) via `nondegenerateGopp3Program_joint` and
  `nondegenerateGopp3Program_inexact_joint`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Finset Metric
open scoped Topology BigOperators

namespace Papers.arxiv_2605_19089

/-! ### Private Affine, Quadratic, and DC Regularization Helpers -/

section Helpers

private def coordCLM (d : ℕ) (m : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ v.ofLp m
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma coordCLM_apply (d : ℕ) (m : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    coordCLM d m v = v.ofLp m := rfl

private def prodStateCLM (d : ℕ) (m : Fin d) : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
  (coordCLM d m).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ)

private lemma prodStateCLM_apply (d : ℕ) (m : Fin d) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    prodStateCLM d m p = p.1.ofLp m := rfl

private def prodUCLM (d : ℕ) : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ

private lemma prodUCLM_apply (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    prodUCLM d p = p.2 := rfl

private def lpPairCLM (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.toContinuousLinearMap

private lemma lpPairCLM_apply (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    lpPairCLM d p = WithLp.toLp 2 p := rfl

private def lpPairInlCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (lpPairCLM d).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)

private def strongDualAddConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (c : ℝ) : E →ᴬ[ℝ] ℝ :=
  L.toContinuousAffineMap + ContinuousAffineMap.const ℝ E c

private lemma strongDualAddConst_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (c : ℝ) (x : E) : strongDualAddConst L c x = L x + c := rfl

private def lpPairStateCLM (d : ℕ) (m : Fin d) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
  (coordCLM d m).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).toContinuousLinearMap)

private lemma lpPairStateCLM_apply (d : ℕ) (m : Fin d)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    lpPairStateCLM d m z = z.ofLp.1.ofLp m := rfl

private def lpPairUCLM (d : ℕ) : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).toContinuousLinearMap

private lemma lpPairUCLM_apply (d : ℕ) (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    lpPairUCLM d z = z.ofLp.2 := rfl

private lemma convexOn_sq_sub (c : ℝ) : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (t - c) ^ 2) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * (t₁ - c) ^ 2 + b * (t₂ - c) ^ 2 - (a * t₁ + b * t₂ - c) ^ 2 =
      a * b * (t₁ - t₂) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']; ring
  nlinarith [sq_nonneg (t₁ - t₂), mul_nonneg ha hb]

private lemma convexOn_continuousAffineMap' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E →ᴬ[ℝ] ℝ) : ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hb' : 1 - a = b := by linarith
  have hcomb : a • x + b • y = AffineMap.lineMap y x a := by
    rw [AffineMap.lineMap_apply_module, hb', add_comm]
  have hlin : g.toAffineMap (AffineMap.lineMap y x a) = AffineMap.lineMap (g y) (g x) a :=
    g.toAffineMap.apply_lineMap y x a
  change g.toAffineMap (a • x + b • y) ≤ a • g x + b • g y
  rw [hcomb, hlin, AffineMap.lineMap_apply_module, hb']
  simp only [smul_eq_mul]; linarith

private def constAffDcFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (c : ℝ) : DcFun (Set.univ : Set E) where
  f₁ x := L x + c
  f₂ _ := 0
  f₁_convex := ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [map_add, map_smul, smul_eq_mul]
    have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith⟩
  f₂_convex := convexOn_const 0 convex_univ
  f₁_diff x _ := (L.hasFDerivAt.add_const c).differentiableAt
  f₂_diff _ _ := differentiableAt_const 0
  f₁_fderiv_cont := by
    have heq : fderiv ℝ (fun x : E ↦ L x + c) = fun _ ↦ L := by
      ext x v
      exact congrArg (fun T : E →L[ℝ] ℝ ↦ T v) (L.hasFDerivAt.add_const c).fderiv
    rw [heq]; exact continuousOn_const
  f₂_fderiv_cont := by
    have heq : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext x v; simp
    rw [heq]; exact continuousOn_const

private lemma constAffDcFun_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (c : ℝ) (x : E) : (constAffDcFun L c).val x = L x + c := by
  rw [DcFun.val_apply]; simp [constAffDcFun]

private lemma constAffDcFun_convexify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (c : ℝ) (xRef x : E) :
    (constAffDcFun L c).convexify xRef x = L x + c := by
  have hf2 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) xRef = 0 := (hasFDerivAt_const (0 : ℝ) xRef).fderiv
  rw [DcFun.convexify_apply]
  change (L x + c) - ((0 : ℝ) + fderiv ℝ (fun _ : E ↦ (0 : ℝ)) xRef (x - xRef)) = L x + c
  rw [hf2, zero_apply, add_zero, sub_zero]

private def opp3QuadStageDcFun :
    DcFun (Set.univ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) where
  f₁ z := z.ofLp.2 ^ 2
  f₂ _ := 0
  f₁_convex := ((convexOn_sq_sub 0).comp_linearMap (lpPairUCLM 2).toLinearMap).congr
    (by intro z _; simp [lpPairUCLM_apply])
  f₂_convex := convexOn_const 0 convex_univ
  f₁_diff z _ := ((hasDerivAt_pow 2 (lpPairUCLM 2 z)).comp_hasFDerivAt z
    (lpPairUCLM 2).hasFDerivAt).differentiableAt
  f₂_diff _ _ := differentiableAt_const 0
  f₁_fderiv_cont := by
    have hf : ∀ z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ),
        HasFDerivAt (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ w.ofLp.2 ^ 2)
          ((2 * z.ofLp.2) • lpPairUCLM 2) z := fun z ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z.ofLp.2) (lpPairUCLM 2 z) := by
        simpa [lpPairUCLM_apply] using hasDerivAt_pow 2 (lpPairUCLM 2 z)
      exact h1.comp_hasFDerivAt z (lpPairUCLM 2).hasFDerivAt
    have heq : fderiv ℝ (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ w.ofLp.2 ^ 2) =
        fun z ↦ (2 * z.ofLp.2) • lpPairUCLM 2 := funext fun z ↦ (hf z).fderiv
    rw [heq]
    exact ((continuous_const.mul (lpPairUCLM 2).continuous).smul continuous_const).continuousOn
  f₂_fderiv_cont := by
    have heq : fderiv ℝ (fun _ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ (0 : ℝ)) =
        fun _ ↦ 0 := by ext z v; simp
    rw [heq]; exact continuousOn_const

private lemma opp3QuadStageDcFun_val (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    opp3QuadStageDcFun.val z = z.ofLp.2 ^ 2 := by
  rw [DcFun.val_apply]; dsimp only [opp3QuadStageDcFun]; rw [sub_zero]

private def opp3QuadTermDcFun : DcFun (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) where
  f₁ x := 4 * (x.ofLp 0 - 3) ^ 2 + x.ofLp 1 ^ 2
  f₂ _ := 0
  f₁_convex := by
    have h0 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 4 * (x.ofLp 0 - 3) ^ 2) :=
      (((convexOn_sq_sub 3).comp_linearMap (coordCLM 2 0).toLinearMap).smul
        (by norm_num : (0 : ℝ) ≤ 4)).congr (by intro x _; rfl)
    have h1 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 ^ 2) :=
      ((convexOn_sq_sub 0).comp_linearMap (coordCLM 2 1).toLinearMap).congr
        (by intro x _; simp [coordCLM_apply])
    exact h0.add h1
  f₂_convex := convexOn_const 0 convex_univ
  f₁_diff x _ := by
    have h0 : HasDerivAt (fun t : ℝ ↦ 4 * (t - 3) ^ 2) (8 * (x.ofLp 0 - 3)) (coordCLM 2 0 x) := by
      convert (((hasDerivAt_id' (coordCLM 2 0 x)).sub_const (3 : ℝ)).pow 2).const_mul 4 using 1
      rw [coordCLM_apply]; norm_num; ring
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x.ofLp 1) (coordCLM 2 1 x) := by
      simpa [coordCLM_apply] using hasDerivAt_pow 2 (coordCLM 2 1 x)
    exact ((h0.comp_hasFDerivAt x (coordCLM 2 0).hasFDerivAt).add
      (h1.comp_hasFDerivAt x (coordCLM 2 1).hasFDerivAt)).differentiableAt
  f₂_diff _ _ := differentiableAt_const 0
  f₁_fderiv_cont := by
    have hf : ∀ x : EuclideanSpace ℝ (Fin 2),
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 4 * (w.ofLp 0 - 3) ^ 2 + w.ofLp 1 ^ 2)
          ((8 * (x.ofLp 0 - 3)) • coordCLM 2 0 + (2 * x.ofLp 1) • coordCLM 2 1) x := fun x ↦ by
      have h0 : HasDerivAt (fun t : ℝ ↦ 4 * (t - 3) ^ 2)
          (8 * (x.ofLp 0 - 3)) (coordCLM 2 0 x) := by
        convert (((hasDerivAt_id' (coordCLM 2 0 x)).sub_const (3 : ℝ)).pow 2).const_mul 4 using 1
        rw [coordCLM_apply]; norm_num; ring
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x.ofLp 1) (coordCLM 2 1 x) := by
        simpa [coordCLM_apply] using hasDerivAt_pow 2 (coordCLM 2 1 x)
      exact (h0.comp_hasFDerivAt x (coordCLM 2 0).hasFDerivAt).add
        (h1.comp_hasFDerivAt x (coordCLM 2 1).hasFDerivAt)
    have heq : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦
          4 * (w.ofLp 0 - 3) ^ 2 + w.ofLp 1 ^ 2) =
        fun x ↦ (8 * (x.ofLp 0 - 3)) • coordCLM 2 0 + (2 * x.ofLp 1) • coordCLM 2 1 :=
      funext fun x ↦ (hf x).fderiv
    rw [heq]
    exact (((continuous_const.mul ((coordCLM 2 0).continuous.sub continuous_const)).smul
        continuous_const).add
      ((continuous_const.mul (coordCLM 2 1).continuous).smul continuous_const)).continuousOn
  f₂_fderiv_cont := by
    have heq : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      ext x v; simp
    rw [heq]; exact continuousOn_const

private lemma opp3QuadTermDcFun_val (x : EuclideanSpace ℝ (Fin 2)) :
    opp3QuadTermDcFun.val x = 4 * (x.ofLp 0 - 3) ^ 2 + x.ofLp 1 ^ 2 := by
  rw [DcFun.val_apply]; dsimp only [opp3QuadTermDcFun]; rw [sub_zero]

private lemma jerk_convexify_at_anchor_neg {c ε x₀ : ℝ} (hc : 0 < c) (hε : 0 < ε)
    {zRef : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)} (hzRef : ε ≤ zRef.ofLp.1.ofLp 0)
    (hquad : 0 < 3 * zRef.ofLp.1.ofLp 0 - x₀)
    (d : DcFun (Set.univ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))))
    (hf₁ : d.f₁ (WithLp.toLp 2 (WithLp.toLp 2 ![x₀, 0], (0 : ℝ))) = 0)
    (hf₂ : d.f₂ = fun z ↦ c * regInvSqrt ε (z.ofLp.1.ofLp 0)) :
    d.convexify zRef (WithLp.toLp 2 (WithLp.toLp 2 ![x₀, 0], (0 : ℝ))) < 0 := by
  let zHat : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) := WithLp.toLp 2 (WithLp.toLp 2 ![x₀, 0], 0)
  let t : ℝ := zRef.ofLp.1.ofLp 0
  have hmax : max ε t = t := max_eq_right hzRef
  have ht_pos : 0 < t := lt_of_lt_of_le hε hzRef
  have hden_pos : 0 < 2 * t * Real.sqrt (2 * t) :=
    mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hd : HasFDerivAt d.f₂
      ((c * (-1 / (2 * t * Real.sqrt (2 * t)))) • lpPairStateCLM 2 0) zRef := by
    rw [hf₂]
    have h1 : HasDerivAt (fun s : ℝ ↦ c * regInvSqrt ε s)
        (c * (-1 / (2 * t * Real.sqrt (2 * t)))) (lpPairStateCLM 2 0 zRef) := by
      have ht_eq : lpPairStateCLM 2 0 zRef = t := rfl
      rw [ht_eq]
      simpa only [hmax] using (hasDerivAt_regInvSqrt hε t).const_mul c
    exact h1.comp_hasFDerivAt zRef (lpPairStateCLM 2 0).hasFDerivAt
  rw [DcFun.convexify_apply, hf₁, hd.fderiv, smul_apply, smul_eq_mul, zero_sub]
  have hf₂_ref : d.f₂ zRef = c / Real.sqrt (2 * t) := by
    rw [hf₂]; dsimp only; rw [regInvSqrt_of_ge hzRef, mul_one_div]
  have hproj : lpPairStateCLM 2 0 (zHat - zRef) = x₀ - t := by
    simp [lpPairStateCLM_apply, zHat, t]
  rw [hf₂_ref, hproj]
  have hid : c / Real.sqrt (2 * t) + c * (-1 / (2 * t * Real.sqrt (2 * t))) * (x₀ - t) =
      c * (3 * t - x₀) / (2 * t * Real.sqrt (2 * t)) := by
    field_simp [hden_pos.ne']
    ring
  rw [hid, neg_lt_zero]
  exact div_pos (mul_pos hc hquad) hden_pos

end Helpers

/-! ### 1. Concrete Non-Degenerate COPP2 Instantiation (`N = 2, d = 1, Δ = 1`) -/

section ConcreteCopp2

/-- Concrete non-degenerate 2-stage (`d = 1, N = 2, Δ = 1`) COPP2 program with quadratic tracking
costs, state box `[1, 4]`, coupled affine mixed constraints `|u| ≤ 1` and `1 ≤ x + u ≤ 5`, fixed
initial state `{2}`, and non-singleton terminal box `[1, 4]`. -/
def nondegenerateCopp2Program : OppProgram 1 2 (fun _ ↦ Fin 2) (fun _ ↦ Fin 4) where
  dynMat _ := chainIntegratorCLM 1 1
  dynVec _ := chainIntegratorVec 1 1
  stageCost _ x u := (x.ofLp 0 - 2) ^ 2 + u ^ 2
  termCost x := (x.ofLp 0 - 2) ^ 2
  stateCon _ x i := match i.1 with
    | 0 => x.ofLp 0 - 4
    | _ => 1 - x.ofLp 0
  mixCon _ x u j := match j.1 with
    | 0 => u - 1
    | 1 => -u - 1
    | 2 => x.ofLp 0 + u - 5
    | _ => -x.ofLp 0 - u + 1
  initSet := {opp2State 2}
  termSet := { x : EuclideanSpace ℝ (Fin 1) | 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 4 }

private lemma copp2_stateCon_affine (i : Fin 2) :
    ∃ g : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ,
      ∀ (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)),
        nondegenerateCopp2Program.stateCon k x i = g x := by
  let c0 := (coordCLM 1 0).toContinuousAffineMap
  let k4 := ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 1)) (4 : ℝ)
  let k1 := ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 1)) (1 : ℝ)
  fin_cases i
  · exact ⟨c0 - k4, fun _ _ ↦ rfl⟩
  · exact ⟨k1 - c0, fun _ _ ↦ rfl⟩

private lemma copp2_mixCon_affine (j : Fin 4) :
    ∃ g : (EuclideanSpace ℝ (Fin 1) × ℝ) →ᴬ[ℝ] ℝ,
      ∀ (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ),
        nondegenerateCopp2Program.mixCon k x u j = g (x, u) := by
  let cx := (prodStateCLM 1 0).toContinuousAffineMap
  let cu := (prodUCLM 1).toContinuousAffineMap
  let k1 := ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) (1 : ℝ)
  let k5 := ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) (5 : ℝ)
  fin_cases j
  · exact ⟨cu - k1, fun _ _ _ ↦ rfl⟩
  · exact ⟨-cu - k1, fun _ _ _ ↦ rfl⟩
  · exact ⟨cx + cu - k5, fun _ _ _ ↦ rfl⟩
  · exact ⟨-cx - cu + k1, fun _ _ _ ↦ rfl⟩

/-- `nondegenerateCopp2Program` satisfies `IsCOPP`. -/
theorem nondegenerateCopp2Program_isCOPP : IsCOPP nondegenerateCopp2Program := by
  let P := nondegenerateCopp2Program
  have hterm_conv : ConvexOn ℝ Set.univ P.termCost :=
    (convexOn_sq_sub 2).comp_linearMap (coordCLM 1 0).toLinearMap
  have hstage_conv : ∀ k : Fin 2,
      ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ P.stageCost k q.1 q.2) :=
    fun _ ↦ ((convexOn_sq_sub 2).comp_linearMap (prodStateCLM 1 0).toLinearMap).add
      ((convexOn_sq_sub 0).comp_linearMap (prodUCLM 1).toLinearMap |>.congr (by
        intro q _; simp [prodUCLM_apply]))
  have hstate_conv : ∀ (k : Fin 2) (i : Fin 2),
      ConvexOn ℝ Set.univ (fun z ↦ P.stateCon k z i) := fun k i ↦ by
    rcases copp2_stateCon_affine i with ⟨g, hg⟩
    simpa only [show (fun z ↦ P.stateCon k z i) = g from funext (hg k)] using
      convexOn_continuousAffineMap' g
  have hmix_conv : ∀ (k : Fin 2) (j : Fin 4),
      ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ P.mixCon k q.1 q.2 j) :=
    fun k j ↦ by
      rcases copp2_mixCon_affine j with ⟨g, hg⟩
      simpa only [show (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ P.mixCon k q.1 q.2 j) = g from
        funext fun q ↦ hg k q.1 q.2] using convexOn_continuousAffineMap' g
  have hstage_cont : ∀ k : Fin 2,
      Continuous (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ P.stageCost k q.1 q.2) := fun _ ↦
    (((coordCLM 1 0).continuous.comp continuous_fst).sub continuous_const |>.pow 2).add
      (continuous_snd.pow 2)
  have hterm_cont : Continuous P.termCost :=
    ((coordCLM 1 0).continuous.sub continuous_const).pow 2
  have hstate_cont : ∀ (k : Fin 2) (i : Fin 2), Continuous (fun z ↦ P.stateCon k z i) :=
    fun k i ↦ by
      rcases copp2_stateCon_affine i with ⟨g, hg⟩
      simpa only [show (fun z ↦ P.stateCon k z i) = g from funext (hg k)] using g.continuous
  have hmix_cont : ∀ (k : Fin 2) (j : Fin 4),
      Continuous (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ P.mixCon k q.1 q.2 j) := fun k j ↦ by
    rcases copp2_mixCon_affine j with ⟨g, hg⟩
    simpa only [show (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ P.mixCon k q.1 q.2 j) = g from
      funext fun q ↦ hg k q.1 q.2] using g.continuous
  have hterm_cpt : IsCompact P.termSet := by
    have hcl : IsClosed P.termSet :=
      (isClosed_le continuous_const (coordCLM 1 0).continuous).inter
        (isClosed_le (coordCLM 1 0).continuous continuous_const)
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4).of_isClosed_subset hcl ?_
    rintro x ⟨hx1, hx4⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 1, ‖x.ofLp i‖ ^ 2 = |x.ofLp 0| ^ 2 := by simp [Real.norm_eq_abs]
    rw [hsq, Real.sqrt_sq (abs_nonneg _), abs_le]
    exact ⟨by linarith, by linarith⟩
  have hstage_cpt : ∀ k : Fin 2, IsCompact { p : EuclideanSpace ℝ (Fin 1) × ℝ |
      (∀ i : Fin 2, P.stateCon k p.1 i ≤ 0) ∧ (∀ j : Fin 4, P.mixCon k p.1 p.2 j ≤ 0) } := by
    intro k
    have hcl : IsClosed { p : EuclideanSpace ℝ (Fin 1) × ℝ |
        (∀ i : Fin 2, P.stateCon k p.1 i ≤ 0) ∧ (∀ j : Fin 4, P.mixCon k p.1 p.2 j ≤ 0) } := by
      rw [show { p : EuclideanSpace ℝ (Fin 1) × ℝ |
          (∀ i : Fin 2, P.stateCon k p.1 i ≤ 0) ∧ (∀ j : Fin 4, P.mixCon k p.1 p.2 j ≤ 0) } =
        (⋂ i : Fin 2, { p | P.stateCon k p.1 i ≤ 0 }) ∩
          (⋂ j : Fin 4, { p | P.mixCon k p.1 p.2 j ≤ 0 }) by ext p; simp]
      exact (isClosed_iInter fun i ↦
          isClosed_le ((hstate_cont k i).comp continuous_fst) continuous_const).inter
        (isClosed_iInter fun j ↦ isClosed_le (hmix_cont k j) continuous_const)
    refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset hcl ?_
    rintro ⟨x, u⟩ ⟨hs, hm⟩
    have hs0 : x.ofLp 0 - 4 ≤ 0 := hs 0
    have hs1 : 1 - x.ofLp 0 ≤ 0 := hs 1
    have hm0 : u - 1 ≤ 0 := hm 0
    have hm1 : -u - 1 ≤ 0 := hm 1
    refine ⟨?_, by linarith, by linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 1, ‖x.ofLp i‖ ^ 2 = |x.ofLp 0| ^ 2 := by simp [Real.norm_eq_abs]
    rw [hsq, Real.sqrt_sq (abs_nonneg _), abs_le]
    exact ⟨by linarith, by linarith⟩
  have hterm_conv_set : Convex ℝ P.termSet := by
    rintro x ⟨hx1, hx4⟩ y ⟨hy1, hy4⟩ a b ha hb hab
    have hlin : (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 := by simp [smul_eq_mul]
    change 1 ≤ (a • x + b • y).ofLp 0 ∧ (a • x + b • y).ofLp 0 ≤ 4
    rw [hlin]
    exact ⟨by nlinarith, by nlinarith⟩
  have hfeas : P.IsFeasibleTrajectory (fun _ ↦ opp2State 2) (fun _ ↦ 0) := by
    rw [P.isFeasibleTrajectory_iff]
    refine ⟨fun _ ↦ by
        ext i; fin_cases i
        simp [P, nondegenerateCopp2Program],
      fun _ i ↦ by (fin_cases i <;> simp [P, nondegenerateCopp2Program]); norm_num,
      fun _ j ↦ by (fin_cases j <;> simp [P, nondegenerateCopp2Program]); norm_num,
      rfl, by simp [P, nondegenerateCopp2Program]; norm_num⟩
  exact
    { stageCost_locLip := fun k _ ↦
        VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
          (hstage_conv k) (hstage_cont k).continuousAt
      termCost_locLip := fun _ ↦
        VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
          hterm_conv hterm_cont.continuousAt
      stateCon_locLip := fun k i _ ↦
        VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
          (hstate_conv k i) (hstate_cont k i).continuousAt
      mixCon_locLip := fun k j _ ↦
        VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
          (hmix_conv k j) (hmix_cont k j).continuousAt
      initSet_compact := isCompact_singleton
      termSet_compact := hterm_cpt
      stageSet_compact := hstage_cpt
      stageCost_convex := hstage_conv
      termCost_convex := hterm_conv
      stateCon_convex := hstate_conv
      mixCon_convex := hmix_conv
      initSet_convex := convex_singleton _
      termSet_convex := hterm_conv_set
      feasible := ⟨fun _ ↦ opp2State 2, fun _ ↦ 0, hfeas⟩ }

/-- Joint non-degeneracy witness for COPP2: `nondegenerateCopp2Program` simultaneously satisfies
`IsCOPP`, `HasLipschitzControlBounds` (via `copp2_hasLipschitzControlBounds_of_affine`), uniform
Lipschitz bounds (`prop_lipschitz_rddp_v2`), polytopic backward reachable sets
(`isPolytope_backwardReachableSet_of_affine`), non-unique feasible trajectories with distinct costs
`0` and `3`, and full v2 bidirectional RDDP existence and global optimality convergence
(`exists_bidirectionalRddpSequence_of_isCOPP`, `thm_near_optimality_gap`, and
`copp2_bidirectional_rddp_optimal`). -/
theorem nondegenerateCopp2Program_joint :
    let P := nondegenerateCopp2Program
    let xAlt : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![opp2State 2, opp2State 3, opp2State 3]
    let uAlt : Fin 2 → ℝ := ![1, 0]
    IsCOPP P ∧
    HasLipschitzControlBounds P ∧
    (∃ C_V : Fin 3 → ℝ,
      (∀ k : Fin 3, 0 < C_V k) ∧
      (∀ (S : (k : Fin 2) → Finset (EuclideanSpace ℝ (Fin 1)))
          (hne : ∀ k : Fin 2, (S k).Nonempty),
          (∀ k : Fin 2,
            (S k : Set (EuclideanSpace ℝ (Fin 1))) ⊆ P.backwardReachableSet k.castSucc) →
          ∃ cutSlope : (k : Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
            IsBoundedSubgradCutPass P C_V ⟨S, hne, cutSlope⟩) ∧
      (∀ (k : Fin 2) (C : RddpCutPass 1 2), IsBoundedSubgradCutPass P C_V C →
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) (C.oneStepApproxValue P k) ∧
        ∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
          |C.oneStepApproxValue P k y₁ - C.oneStepApproxValue P k y₂| ≤
            C_V k.castSucc * ‖y₁ - y₂‖) ∧
      (∀ (k : Fin 3) (C : RddpCutPass 1 2), IsBoundedSubgradCutPass P C_V C →
        ConvexOn ℝ (P.backwardReachableSet k) (C.cutApproxValue P k) ∧
        ∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
          |C.cutApproxValue P k y₁ - C.cutApproxValue P k y₂| ≤ C_V k * ‖y₁ - y₂‖) ∧
      ∀ k : Fin 3,
        ConvexOn ℝ (P.backwardReachableSet k) (P.valueFunction k) ∧
        ∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
          |P.valueFunction k y₁ - P.valueFunction k y₂| ≤ C_V k * ‖y₁ - y₂‖) ∧
    (∀ k : Fin 3, Convex.IsPolytope (P.backwardReachableSet k)) ∧
    P.IsFeasibleTrajectory xAlt uAlt ∧
    P.optimalValue = 0 ∧
    P.totalCost xAlt uAlt = 3 ∧
    ∃ cutSeq xSeq uSeq,
      IsBidirectionalRddpSequence P cutSeq xSeq uSeq ∧
      (0 ≤ P.totalCost (xSeq 0) (uSeq 0) - P.optimalValue ∧
        P.totalCost (xSeq 0) (uSeq 0) - P.optimalValue ≤ ddpGap P (cutSeq 0) (xSeq 0) (uSeq 0)) ∧
      (∀ p : ℕ, ∀ k : Fin 3, xSeq p k ∈ P.bidirectionalReachableSet k) ∧
      Filter.liminf (fun p ↦ ddpGap P (cutSeq p) (xSeq p) (uSeq p)) atTop = 0 ∧
      Tendsto (historicalBestCost P xSeq uSeq) atTop (𝓝 P.optimalValue) ∧
      Tendsto (fun p ↦ ddpGap P (cutSeq p) (xSeq p) (uSeq p)) atTop (𝓝 0) ∧
      Tendsto (fun p ↦ P.totalCost (xSeq p) (uSeq p)) atTop (𝓝 P.optimalValue) ∧
      (∀ xOpt uOpt, P.IsGlobalOptimalTrajectory xOpt uOpt →
        Tendsto (fun p ↦ ddpGap P (cutSeq p) xOpt uOpt) atTop (𝓝 0)) ∧
      ∃ zStar : JointTrajSpace 1 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ jointTrajMk (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 zStar) ∧
        P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) := by
  let P := nondegenerateCopp2Program
  let xAlt : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![opp2State 2, opp2State 3, opp2State 3]
  let uAlt : Fin 2 → ℝ := ![1, 0]
  have hcopp := nondegenerateCopp2Program_isCOPP
  have hlip : HasLipschitzControlBounds P := by
    refine copp2_hasLipschitzControlBounds_of_affine (Δ := fun _ ↦ 1) hcopp (fun _ ↦ one_pos)
      (fun _ ↦ rfl) (fun _ ↦ rfl) fun k ↦ ⟨![0, 0, 1, -1], ![1, -1, 1, -1], ![-1, -1, -5, 1], ?_⟩
    intro x u j
    fin_cases j <;> simp [P, nondegenerateCopp2Program] <;> ring
  have hterm_poly : TauCeti.IsConvexPolyhedron P.termSet := by
    let g : Fin 2 → (EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ) := fun i ↦ match i.1 with
      | 0 => (coordCLM 1 0).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 1)) 4
      | _ => ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 1)) 1 -
          (coordCLM 1 0).toContinuousAffineMap
    have heq : P.termSet = { x | ∀ i : Fin 2, g i x ≤ 0 } := by
      ext x
      simp only [P, nondegenerateCopp2Program, mem_ofPred_eq, Fin.forall_fin_two]
      exact ⟨fun ⟨h1, h4⟩ ↦ ⟨by change x.ofLp 0 - 4 ≤ 0; linarith,
          by change 1 - x.ofLp 0 ≤ 0; linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨by change 1 - x.ofLp 0 ≤ 0 at h1; linarith,
          by change x.ofLp 0 - 4 ≤ 0 at h0; linarith⟩⟩
    rw [heq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hpoly : ∀ k : Fin 3, Convex.IsPolytope (P.backwardReachableSet k) :=
    isPolytope_backwardReachableSet_of_affine hcopp (fun _ i ↦ by
      rcases copp2_stateCon_affine i with ⟨g, hg⟩; exact ⟨g, fun x ↦ hg _ x⟩)
      (fun _ j ↦ by rcases copp2_mixCon_affine j with ⟨g, hg⟩; exact ⟨g, fun x u ↦ hg _ x u⟩)
      hterm_poly
  have hfeas0 : P.IsFeasibleTrajectory (fun _ ↦ opp2State 2) (fun _ ↦ 0) := by
    rw [P.isFeasibleTrajectory_iff]
    refine ⟨fun _ ↦ by
        ext i; fin_cases i
        simp [P, nondegenerateCopp2Program],
      fun _ i ↦ by (fin_cases i <;> simp [P, nondegenerateCopp2Program]); norm_num,
      fun _ j ↦ by (fin_cases j <;> simp [P, nondegenerateCopp2Program]); norm_num,
      rfl, by simp [P, nondegenerateCopp2Program]; norm_num⟩
  have hfeasAlt : P.IsFeasibleTrajectory xAlt uAlt := by
    rw [P.isFeasibleTrajectory_iff]
    refine ⟨fun k ↦ by
        fin_cases k
        · ext i; fin_cases i; simp [P, nondegenerateCopp2Program, xAlt, uAlt]; norm_num
        · ext i; fin_cases i; simp [P, nondegenerateCopp2Program, xAlt, uAlt],
      fun k i ↦ by
        fin_cases k <;> fin_cases i <;>
          simp [P, nondegenerateCopp2Program, xAlt] <;> norm_num,
      fun k j ↦ by
        fin_cases k <;> fin_cases j <;>
          simp [P, nondegenerateCopp2Program, xAlt, uAlt] <;> norm_num,
      rfl, by simp [xAlt, P, nondegenerateCopp2Program]; norm_num⟩
  have hopt_val : P.optimalValue = 0 := by
    refine le_antisymm ?_ ?_
    · refine (optimalValue_le_totalCost hcopp.toHasSmoothCompactAssumptions hfeas0).trans_eq ?_
      simp [nondegenerateCopp2Program, OppProgram.totalCost_def]
    · rw [OppProgram.optimalValue_def]
      refine le_csInf ⟨P.totalCost (fun _ ↦ opp2State 2) (fun _ ↦ 0),
        fun _ ↦ opp2State 2, fun _ ↦ 0, hfeas0, rfl⟩ ?_
      rintro _ ⟨x, u, _, rfl⟩
      rw [P.totalCost_def]
      exact add_nonneg (Finset.sum_nonneg fun k _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg _)
  have hcostAlt : P.totalCost xAlt uAlt = 3 := by
    rw [P.totalCost_def, Fin.sum_univ_two]
    simp [P, nondegenerateCopp2Program, xAlt, uAlt]
    norm_num
  rcases exists_bidirectionalRddpSequence_of_isCOPP hcopp hlip with ⟨cutSeq, xSeq, uSeq, hbi⟩
  have hrddp := (isBidirectionalRddpSequence_iff.1 hbi).1
  have hgap0 := thm_near_optimality_gap hcopp hlip ((isRddpCoppSequence_iff.1 hrddp).1 0)
    ((isRddpCoppSequence_iff.1 hrddp).2.1 0)
  rcases copp2_bidirectional_rddp_optimal hcopp hlip hbi with
    ⟨hreach, hliminf, hhist, ⟨hgap_tend, hcost_tend, hopt_gap, _⟩, hsubseq⟩
  exact ⟨hcopp, hlip, prop_lipschitz_rddp_v2 hcopp hlip, hpoly, hfeasAlt, hopt_val, hcostAlt,
    cutSeq, xSeq, uSeq, hbi, hgap0, hreach, hliminf, hhist, hgap_tend, hcost_tend, hopt_gap,
    hsubseq⟩

end ConcreteCopp2

/-! ### 2. Concrete Non-Degenerate GOPP3 Instantiation with DC Jerk (`N = 2, d = 2, Δ = 1`) -/

section ConcreteGopp3

/-- Concrete non-degenerate 2-stage (`d = 2, N = 2, Δ = 1`) GOPP3 program with quadratic control and
terminal tracking costs, fixed initial state `(2, 0)`, box state/terminal bounds `[1, 4] × [-1, 1]`,
control bounds `|u| ≤ 1`, and genuinely non-convex `C^1` DC axial jerk bounds (`jerkUpperDcFun`,
`jerkLowerDcFun` with `ε = 1 / 2`, `jMax = 2`, `jMin = -2`). -/
def nondegenerateGopp3Program :
    GoppProgram 2 2 (fun _ ↦ Fin 4) (fun _ ↦ Fin 4) Empty (Fin 2) (Fin 4) Empty where
  dynMat _ := chainIntegratorCLM 2 1
  dynVec _ := chainIntegratorVec 2 1
  stageCostDc _ := opp3QuadStageDcFun
  termCostDc := opp3QuadTermDcFun
  stateConDc _ i := match i.1 with
    | 0 => constAffDcFun (coordCLM 2 0) (-4)
    | 1 => constAffDcFun (-coordCLM 2 0) 1
    | 2 => constAffDcFun (coordCLM 2 1) (-1)
    | _ => constAffDcFun (-coordCLM 2 1) (-1)
  mixConDc _ j := match j.1 with
    | 0 => constAffDcFun (lpPairUCLM 2) (-1)
    | 1 => constAffDcFun (-lpPairUCLM 2) (-1)
    | 2 => jerkUpperDcFun (1 / 2) (by norm_num) 1 0 0 2 (by norm_num)
    | _ => jerkLowerDcFun (1 / 2) (by norm_num) 1 0 0 (-2) (by norm_num)
  initDcSet :=
    { ineq := Empty.elim
      eqLin := fun j ↦ coordCLM 2 j
      eqConst := fun j ↦ match j.1 with | 0 => -2 | _ => 0 }
  termDcSet :=
    { ineq := fun j ↦ match j.1 with
        | 0 => constAffDcFun (coordCLM 2 0) (-4)
        | 1 => constAffDcFun (-coordCLM 2 0) 1
        | 2 => constAffDcFun (coordCLM 2 1) (-1)
        | _ => constAffDcFun (-coordCLM 2 1) (-1)
      eqLin := Empty.elim
      eqConst := Empty.elim }

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i <;> [exact h0; exact h1]

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

private lemma gopp3_stateConDc_0 (k : Fin 2) :
    nondegenerateGopp3Program.stateConDc k 0 = constAffDcFun (coordCLM 2 0) (-4) := rfl

private lemma gopp3_stateConDc_1 (k : Fin 2) :
    nondegenerateGopp3Program.stateConDc k 1 = constAffDcFun (-coordCLM 2 0) 1 := rfl

private lemma gopp3_stateConDc_2 (k : Fin 2) :
    nondegenerateGopp3Program.stateConDc k 2 = constAffDcFun (coordCLM 2 1) (-1) := rfl

private lemma gopp3_stateConDc_3 (k : Fin 2) :
    nondegenerateGopp3Program.stateConDc k 3 = constAffDcFun (-coordCLM 2 1) (-1) := rfl

private lemma gopp3_mixConDc_0 (k : Fin 2) :
    nondegenerateGopp3Program.mixConDc k 0 = constAffDcFun (lpPairUCLM 2) (-1) := rfl

private lemma gopp3_mixConDc_1 (k : Fin 2) :
    nondegenerateGopp3Program.mixConDc k 1 = constAffDcFun (-lpPairUCLM 2) (-1) := rfl

private lemma gopp3_mixConDc_2 (k : Fin 2) :
    nondegenerateGopp3Program.mixConDc k 2 =
      jerkUpperDcFun (1 / 2) (by norm_num) 1 0 0 2 (by norm_num) := rfl

private lemma gopp3_mixConDc_3 (k : Fin 2) :
    nondegenerateGopp3Program.mixConDc k 3 =
      jerkLowerDcFun (1 / 2) (by norm_num) 1 0 0 (-2) (by norm_num) := rfl

private lemma gopp3_initEqConst_0 :
    nondegenerateGopp3Program.initDcSet.eqConst 0 = -2 := rfl

private lemma gopp3_initEqConst_1 :
    nondegenerateGopp3Program.initDcSet.eqConst 1 = 0 := rfl

private lemma gopp3_initEqLin (j : Fin 2) :
    nondegenerateGopp3Program.initDcSet.eqLin j = coordCLM 2 j := rfl

private lemma gopp3_termIneq_0 :
    nondegenerateGopp3Program.termDcSet.ineq 0 = constAffDcFun (coordCLM 2 0) (-4) := rfl

private lemma gopp3_termIneq_1 :
    nondegenerateGopp3Program.termDcSet.ineq 1 = constAffDcFun (-coordCLM 2 0) 1 := rfl

private lemma gopp3_termIneq_2 :
    nondegenerateGopp3Program.termDcSet.ineq 2 = constAffDcFun (coordCLM 2 1) (-1) := rfl

private lemma gopp3_termIneq_3 :
    nondegenerateGopp3Program.termDcSet.ineq 3 = constAffDcFun (-coordCLM 2 1) (-1) := rfl

/-- `nondegenerateGopp3Program` satisfies `IsGOPP`. -/
theorem nondegenerateGopp3Program_isGOPP : IsGOPP nondegenerateGopp3Program := by
  let G := nondegenerateGopp3Program
  refine isGOPP_of_compact G ?_ ?_ ?_
  · have hinit : G.initDcSet.toSet = {WithLp.toLp 2 ![2, 0]} := by
      ext x
      simp only [DcSet.mem_toSet_iff, mem_singleton_iff]
      constructor
      · rintro ⟨_, heq⟩
        have h0 := heq 0; have h1 := heq 1
        dsimp only [G] at h0 h1
        rw [gopp3_initEqLin, gopp3_initEqConst_0, coordCLM_apply] at h0
        rw [gopp3_initEqLin, gopp3_initEqConst_1, coordCLM_apply] at h1
        ext i; fin_cases i <;> simp <;> linarith
      · rintro rfl
        refine ⟨fun i ↦ Empty.elim i, fin2_cases ?_ ?_⟩
        · dsimp only [G]; rw [gopp3_initEqLin, gopp3_initEqConst_0, coordCLM_apply]; simp
        · dsimp only [G]; rw [gopp3_initEqLin, gopp3_initEqConst_1, coordCLM_apply]; simp
    rw [hinit]
    exact isCompact_singleton
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5).of_isClosed_subset
      G.termDcSet.isClosed_toSet ?_
    intro x hx
    rw [DcSet.mem_toSet_iff] at hx
    have h0 := hx.1 0; have h1 := hx.1 1; have h2 := hx.1 2; have h3 := hx.1 3
    dsimp only [G] at h0 h1 h2 h3
    rw [gopp3_termIneq_0, constAffDcFun_val, coordCLM_apply] at h0
    rw [gopp3_termIneq_1, constAffDcFun_val, neg_apply, coordCLM_apply] at h1
    rw [gopp3_termIneq_2, constAffDcFun_val, coordCLM_apply] at h2
    rw [gopp3_termIneq_3, constAffDcFun_val, neg_apply, coordCLM_apply] at h3
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg x]
  · intro k
    have hcl : IsClosed { p : EuclideanSpace ℝ (Fin 2) × ℝ |
        (∀ i : Fin 4, (G.stateConDc k i).val p.1 ≤ 0) ∧
          (∀ j : Fin 4, (G.mixConDc k j).val (WithLp.toLp 2 (p.1, p.2)) ≤ 0) } := by
      rw [show { p : EuclideanSpace ℝ (Fin 2) × ℝ |
          (∀ i : Fin 4, (G.stateConDc k i).val p.1 ≤ 0) ∧
            (∀ j : Fin 4, (G.mixConDc k j).val (WithLp.toLp 2 (p.1, p.2)) ≤ 0) } =
        (⋂ i : Fin 4, { p | (G.stateConDc k i).val p.1 ≤ 0 }) ∩
          (⋂ j : Fin 4, { p | (G.mixConDc k j).val (WithLp.toLp 2 (p.1, p.2)) ≤ 0 }) by
        ext p; simp]
      exact (isClosed_iInter fun i ↦ isClosed_le
          ((G.stateConDc k i).continuous_val_univ.comp continuous_fst) continuous_const).inter
        (isClosed_iInter fun j ↦ isClosed_le
          ((G.mixConDc k j).continuous_val_univ.comp (lpPairCLM 2).continuous) continuous_const)
    refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset hcl ?_
    rintro ⟨x, u⟩ ⟨hs, hm⟩
    have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2; have hs3 := hs 3
    have hm0 := hm 0; have hm1 := hm 1
    dsimp only [G] at hs0 hs1 hs2 hs3 hm0 hm1
    rw [gopp3_stateConDc_0, constAffDcFun_val, coordCLM_apply] at hs0
    rw [gopp3_stateConDc_1, constAffDcFun_val, neg_apply, coordCLM_apply] at hs1
    rw [gopp3_stateConDc_2, constAffDcFun_val, coordCLM_apply] at hs2
    rw [gopp3_stateConDc_3, constAffDcFun_val, neg_apply, coordCLM_apply] at hs3
    rw [gopp3_mixConDc_0, constAffDcFun_val, lpPairUCLM_apply] at hm0
    rw [gopp3_mixConDc_1, constAffDcFun_val, neg_apply, lpPairUCLM_apply] at hm1
    refine ⟨?_, by linarith, by linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg x]

/-- Every feasible trajectory `zRef` of `nondegenerateGopp3Program` satisfies the convexified
Slater condition `HasConvexifiedSlaterAt zRef`, witnessed uniformly by the stationary interior
trajectory `(2, 0), u = 0`. -/
theorem nondegenerateGopp3Program_slater_all_feasible {zRef : JointTrajSpace 2 2}
    (hzRef : zRef ∈ nondegenerateGopp3Program.toOppProgram.feasibleSetJoint) :
    nondegenerateGopp3Program.HasConvexifiedSlaterAt zRef := by
  let G := nondegenerateGopp3Program
  let xHat : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
  let uHat : Fin 2 → ℝ := fun _ ↦ 0
  let zHat : JointTrajSpace 2 2 := jointTrajMk xHat uHat
  have hfeas := G.toOppProgram.mem_feasibleSetJoint_iff.1 hzRef
  have hx1_ge : ∀ k : Fin 2, 1 ≤ (jointTrajState zRef k.castSucc).ofLp 0 := fun k ↦ by
    have h1 := ((G.toOppProgram.isFeasibleTrajectory_iff _ _).1 hfeas).2.1 k 1
    rw [GoppProgram.toOppProgram_stateCon] at h1
    dsimp only [G] at h1
    rw [gopp3_stateConDc_1, constAffDcFun_val, neg_apply, coordCLM_apply] at h1
    linarith
  refine (G.hasConvexifiedSlaterAt_iff zRef).2 ⟨zHat, ?_, ?_⟩
  · rintro (⟨k, i⟩ | (j | j))
    · simp only [GoppProgram.convexifiedNonlinearProgram_eqCon,
        GoppProgram.toNonlinearProgram_eqCon_inl, zHat,
        jointTrajState_jointTrajMk, jointTrajControl_jointTrajMk]
      have hdyn : xHat k.succ = G.dynMat k (xHat k.castSucc) + uHat k • G.dynVec k := by
        ext m; fin_cases m <;>
          simp [G, nondegenerateGopp3Program, xHat, uHat]
      simp [hdyn]
    · rw [GoppProgram.convexifiedNonlinearProgram_eqCon,
        GoppProgram.toNonlinearProgram_eqCon_inr_inl, jointTrajState_jointTrajMk]
      dsimp only [G]
      revert j; refine fin2_cases ?_ ?_
      · rw [gopp3_initEqLin, gopp3_initEqConst_0, coordCLM_apply]; simp [xHat]
      · rw [gopp3_initEqLin, gopp3_initEqConst_1, coordCLM_apply]; simp [xHat]
    · exact Empty.elim j
  · rintro (⟨k, i⟩ | (⟨k, j⟩ | (j | j)))
    · rw [GoppProgram.convexifiedNonlinearProgram_ineqCon_inl, jointTrajState_jointTrajMk, neg_pos]
      dsimp only [G]
      revert i; refine fin4_cases ?_ ?_ ?_ ?_
      · rw [gopp3_stateConDc_0, constAffDcFun_convexify, coordCLM_apply]; simp [xHat]; norm_num
      · rw [gopp3_stateConDc_1, constAffDcFun_convexify, neg_apply, coordCLM_apply]; simp [xHat]
      · rw [gopp3_stateConDc_2, constAffDcFun_convexify, coordCLM_apply]; simp [xHat]
      · rw [gopp3_stateConDc_3, constAffDcFun_convexify, neg_apply, coordCLM_apply]; simp [xHat]
    · rw [GoppProgram.convexifiedNonlinearProgram_ineqCon_inr_inl, jointTrajState_jointTrajMk,
        jointTrajControl_jointTrajMk, neg_pos]
      dsimp only [G]
      have hge1 : (1 / 2 : ℝ) ≤ (WithLp.toLp 2
          (jointTrajState zRef k.castSucc, jointTrajControl zRef k)).ofLp.1.ofLp 0 := by
        linarith [hx1_ge k]
      have hquad : 0 < 3 * (WithLp.toLp 2
          (jointTrajState zRef k.castSucc, jointTrajControl zRef k)).ofLp.1.ofLp 0 - 2 := by
        linarith [hx1_ge k]
      revert j; refine fin4_cases ?_ ?_ ?_ ?_
      · rw [gopp3_mixConDc_0, constAffDcFun_convexify, lpPairUCLM_apply]; norm_num [uHat]
      · rw [gopp3_mixConDc_1, constAffDcFun_convexify, neg_apply, lpPairUCLM_apply]; norm_num [uHat]
      · rw [gopp3_mixConDc_2]
        exact jerk_convexify_at_anchor_neg (c := 2) (ε := 1 / 2) (x₀ := 2) (by norm_num)
          (by norm_num) hge1 hquad _ (by rw [jerkUpperDcFun_f₁]; simp)
          (jerkUpperDcFun_f₂ (1 / 2) (by norm_num) 1 0 0 2 (by norm_num))
      · rw [gopp3_mixConDc_3]
        exact jerk_convexify_at_anchor_neg (c := 2) (ε := 1 / 2) (x₀ := 2) (by norm_num)
          (by norm_num) hge1 hquad _ (by rw [jerkLowerDcFun_f₁]; simp)
          (by rw [jerkLowerDcFun_f₂]; norm_num)
    · exact Empty.elim j
    · rw [GoppProgram.convexifiedNonlinearProgram_ineqCon_inr_inr_inr, jointTrajState_jointTrajMk,
        neg_pos]
      dsimp only [G]
      revert j; refine fin4_cases ?_ ?_ ?_ ?_
      · rw [gopp3_termIneq_0, constAffDcFun_convexify, coordCLM_apply]; simp [xHat]; norm_num
      · rw [gopp3_termIneq_1, constAffDcFun_convexify, neg_apply, coordCLM_apply]; simp [xHat]
      · rw [gopp3_termIneq_2, constAffDcFun_convexify, coordCLM_apply]; simp [xHat]
      · rw [gopp3_termIneq_3, constAffDcFun_convexify, neg_apply, coordCLM_apply]; simp [xHat]

private lemma gopp3_hat_feasible :
    let xHat : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
    let uHat : Fin 2 → ℝ := fun _ ↦ 0
    nondegenerateGopp3Program.toOppProgram.IsFeasibleTrajectory xHat uHat := by
  let G := nondegenerateGopp3Program
  let xHat : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
  let uHat : Fin 2 → ℝ := fun _ ↦ 0
  rw [OppProgram.isFeasibleTrajectory_iff]
  refine ⟨fun k ↦ by ext m; fin_cases m <;> simp [nondegenerateGopp3Program],
    fun k i ↦ by
      rw [GoppProgram.toOppProgram_stateCon]; dsimp only [G]
      revert i; refine fin4_cases ?_ ?_ ?_ ?_
      · rw [gopp3_stateConDc_0, constAffDcFun_val, coordCLM_apply]; simp; norm_num
      · rw [gopp3_stateConDc_1, constAffDcFun_val, neg_apply, coordCLM_apply]; simp
      · rw [gopp3_stateConDc_2, constAffDcFun_val, coordCLM_apply]; simp
      · rw [gopp3_stateConDc_3, constAffDcFun_val, neg_apply, coordCLM_apply]; simp,
    fun k j ↦ by
      rw [GoppProgram.toOppProgram_mixCon]; dsimp only [G]
      revert j; refine fin4_cases ?_ ?_ ?_ ?_
      · rw [gopp3_mixConDc_0, constAffDcFun_val, lpPairUCLM_apply]; norm_num [uHat]
      · rw [gopp3_mixConDc_1, constAffDcFun_val, neg_apply, lpPairUCLM_apply]; norm_num [uHat]
      · rw [gopp3_mixConDc_2,
          jerkUpperDcFun_val_of_ge (by norm_num) 1 0 0 2 (by norm_num) (by simp; norm_num)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero]
        have hpos : (0 : ℝ) ≤ 2 / Real.sqrt (2 * 2) := by positivity
        linarith
      · rw [gopp3_mixConDc_3,
          jerkLowerDcFun_val_of_ge (by norm_num) 1 0 0 (-2) (by norm_num) (by simp; norm_num)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
          sub_zero]
        rw [neg_div]
        have hpos : (0 : ℝ) ≤ 2 / Real.sqrt (2 * 2) := by positivity
        linarith,
    by
      rw [GoppProgram.toOppProgram_initSet, DcSet.mem_toSet_iff]; dsimp only [G]
      refine ⟨fun i ↦ Empty.elim i, fin2_cases ?_ ?_⟩
      · rw [gopp3_initEqLin, gopp3_initEqConst_0, coordCLM_apply]; simp
      · rw [gopp3_initEqLin, gopp3_initEqConst_1, coordCLM_apply]; simp,
    by
      rw [GoppProgram.toOppProgram_termSet, DcSet.mem_toSet_iff]; dsimp only [G]
      refine ⟨fin4_cases ?_ ?_ ?_ ?_, fun j ↦ Empty.elim j⟩
      · rw [gopp3_termIneq_0]; dsimp only [constAffDcFun]; simp [coordCLM_apply]; norm_num
      · rw [gopp3_termIneq_1]; dsimp only [constAffDcFun]; simp [coordCLM_apply]
      · rw [gopp3_termIneq_2]; dsimp only [constAffDcFun]; simp [coordCLM_apply]
      · rw [gopp3_termIneq_3]; dsimp only [constAffDcFun]; simp [coordCLM_apply]⟩

private lemma gopp3_feasible_state_coords {x : Fin 3 → EuclideanSpace ℝ (Fin 2)} {u : Fin 2 → ℝ}
    (hfeas : nondegenerateGopp3Program.toOppProgram.IsFeasibleTrajectory x u) :
    (x 0).ofLp 0 = 2 ∧ (x 0).ofLp 1 = 0 ∧ -1 ≤ u 0 ∧ u 0 ≤ 1 ∧
      (x 1).ofLp 0 = 2 + u 0 / 2 ∧ (x 1).ofLp 1 = u 0 := by
  rcases (OppProgram.isFeasibleTrajectory_iff _ _ _).1 hfeas with ⟨hd, _, hm, hi, _⟩
  rw [GoppProgram.toOppProgram_initSet, DcSet.mem_toSet_iff] at hi
  have heq0 := hi.2 0; have heq1 := hi.2 1
  rw [gopp3_initEqLin, gopp3_initEqConst_0, coordCLM_apply] at heq0
  rw [gopp3_initEqLin, gopp3_initEqConst_1, coordCLM_apply] at heq1
  have hm0 := hm 0 0; have hm1 := hm 0 1
  rw [GoppProgram.toOppProgram_mixCon] at hm0 hm1
  rw [gopp3_mixConDc_0, constAffDcFun_val, lpPairUCLM_apply] at hm0
  rw [gopp3_mixConDc_1, constAffDcFun_val, neg_apply, lpPairUCLM_apply] at hm1
  have hupd := chainIntegrator_opp3_update 1 (x 0) (u 0)
  have hd0 := hd 0
  rw [GoppProgram.toOppProgram_dynMat, GoppProgram.toOppProgram_dynVec] at hd0
  change x 1 = chainIntegratorCLM 2 1 (x 0) + u 0 • chainIntegratorVec 2 1 at hd0
  have hx10 : (x 1).ofLp 0 = (x 0).ofLp 0 + 1 * (x 0).ofLp 1 + (1 / 2 : ℝ) * 1 ^ 2 * u 0 :=
    hd0 ▸ hupd.1
  have hx11 : (x 1).ofLp 1 = (x 0).ofLp 1 + 1 * u 0 := hd0 ▸ hupd.2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma gopp3_convexifyAt_termSet_isConvexPolyhedron
    (xRef : Fin 3 → EuclideanSpace ℝ (Fin 2)) (uRef : Fin 2 → ℝ) :
    TauCeti.IsConvexPolyhedron (nondegenerateGopp3Program.convexifyAt xRef uRef).termSet := by
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := ![
    strongDualAddConst (coordCLM 2 0) (-4),
    strongDualAddConst (-coordCLM 2 0) 1,
    strongDualAddConst (coordCLM 2 1) (-1),
    strongDualAddConst (-coordCLM 2 1) (-1)]
  have heq : (nondegenerateGopp3Program.convexifyAt xRef uRef).termSet =
      { x | ∀ j : Fin 4, g j x ≤ 0 } := by
    rw [GoppProgram.convexifyAt_termSet]
    ext x
    rw [DcSet.mem_convexify_iff, mem_ofPred_eq]
    refine ⟨fun ⟨h, _⟩ j ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, fun j ↦ Empty.elim j⟩⟩ <;>
      fin_cases j <;> dsimp
    · have hj := h 0; rw [gopp3_termIneq_0, constAffDcFun_convexify] at hj
      simpa [g, strongDualAddConst_apply] using hj
    · have hj := h 1; rw [gopp3_termIneq_1, constAffDcFun_convexify] at hj
      simpa [g, strongDualAddConst_apply] using hj
    · have hj := h 2; rw [gopp3_termIneq_2, constAffDcFun_convexify] at hj
      simpa [g, strongDualAddConst_apply] using hj
    · have hj := h 3; rw [gopp3_termIneq_3, constAffDcFun_convexify] at hj
      simpa [g, strongDualAddConst_apply] using hj
    · have hj := h 0; simp [g, strongDualAddConst_apply] at hj
      rw [gopp3_termIneq_0, constAffDcFun_convexify]; linarith
    · have hj := h 1; simp [g, strongDualAddConst_apply] at hj
      rw [gopp3_termIneq_1, constAffDcFun_convexify, neg_apply]; linarith
    · have hj := h 2; simp [g, strongDualAddConst_apply] at hj
      rw [gopp3_termIneq_2, constAffDcFun_convexify]; linarith
    · have hj := h 3; simp [g, strongDualAddConst_apply] at hj
      rw [gopp3_termIneq_3, constAffDcFun_convexify, neg_apply]; linarith
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma gopp3_convexifyAt_stateCon_affine
    (xRef : Fin 3 → EuclideanSpace ℝ (Fin 2)) (uRef : Fin 2 → ℝ) (k : Fin 2) (i : Fin 4) :
    ∃ (L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ),
      ∀ x, (nondegenerateGopp3Program.convexifyAt xRef uRef).stateCon k x i = L x + c := by
  revert i; refine fin4_cases ?_ ?_ ?_ ?_
  · exact ⟨coordCLM 2 0, -4, fun x ↦ by
      rw [GoppProgram.convexifyAt_stateCon, gopp3_stateConDc_0, constAffDcFun_convexify]⟩
  · exact ⟨-coordCLM 2 0, 1, fun x ↦ by
      rw [GoppProgram.convexifyAt_stateCon, gopp3_stateConDc_1, constAffDcFun_convexify]⟩
  · exact ⟨coordCLM 2 1, -1, fun x ↦ by
      rw [GoppProgram.convexifyAt_stateCon, gopp3_stateConDc_2, constAffDcFun_convexify]⟩
  · exact ⟨-coordCLM 2 1, -1, fun x ↦ by
      rw [GoppProgram.convexifyAt_stateCon, gopp3_stateConDc_3, constAffDcFun_convexify]⟩

private lemma dcFun_convexify_split_affine
    (dc : DcFun (Set.univ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))))
    (M : StrongDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)))
    (hf₁ : dc.f₁ = (M : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ))
    (zRef : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ∃ (L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (b c : ℝ),
      ∀ x u, dc.convexify zRef (WithLp.toLp 2 (x, u)) = L x + b * u + c := by
  let df2 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ := fderiv ℝ dc.f₂ zRef
  let Mtot : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ := M - df2
  let eU : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) := WithLp.toLp 2 (0, (1 : ℝ))
  refine ⟨Mtot.comp (lpPairInlCLM 2), Mtot eU, df2 zRef - dc.f₂ zRef, fun x u ↦ ?_⟩
  have hsplit : WithLp.toLp 2 (x, u) = lpPairInlCLM 2 x + u • eU := by
    apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).injective
    ext <;> simp [lpPairInlCLM, lpPairCLM, eU]
  have hval : dc.f₁ (WithLp.toLp 2 (x, u)) = M (WithLp.toLp 2 (x, u)) := congrFun hf₁ _
  rw [DcFun.convexify_apply, hval, map_sub df2, hsplit, map_add M, map_smul M,
    map_add df2, map_smul df2]
  simp only [Mtot, ContinuousLinearMap.comp_apply, sub_apply, smul_eq_mul]
  ring

private lemma gopp3_convexifyAt_mixCon_affine
    (xRef : Fin 3 → EuclideanSpace ℝ (Fin 2)) (uRef : Fin 2 → ℝ) (k : Fin 2) :
    ∃ (L : Fin 4 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (b c : Fin 4 → ℝ),
      (∀ x u j, (nondegenerateGopp3Program.convexifyAt xRef uRef).mixCon k x u j =
        L j x + b j * u + c j) ∧ (∃ j : Fin 4, 0 < b j) ∧ (∃ j : Fin 4, b j < 0) := by
  let zRef := WithLp.toLp 2 (xRef k.castSucc, uRef k)
  rcases dcFun_convexify_split_affine (nondegenerateGopp3Program.mixConDc k 2) (lpPairUCLM 2)
    (by ext z; rw [gopp3_mixConDc_2, jerkUpperDcFun_f₁]; simp [lpPairUCLM_apply]) zRef with
    ⟨L2, b2, c2, h2⟩
  rcases dcFun_convexify_split_affine (nondegenerateGopp3Program.mixConDc k 3) (-lpPairUCLM 2)
    (by ext z; rw [gopp3_mixConDc_3, jerkLowerDcFun_f₁]; simp [lpPairUCLM_apply]) zRef with
    ⟨L3, b3, c3, h3⟩
  refine ⟨![0, 0, L2, L3], ![1, -1, b2, b3], ![-1, -1, c2, c3], fun x u j ↦ ?_,
    ⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
  revert j; refine fin4_cases ?_ ?_ ?_ ?_
  · rw [GoppProgram.convexifyAt_mixCon, gopp3_mixConDc_0, constAffDcFun_convexify,
      lpPairUCLM_apply]
    simp
  · rw [GoppProgram.convexifyAt_mixCon, gopp3_mixConDc_1, constAffDcFun_convexify, neg_apply,
      lpPairUCLM_apply]
    simp
  · simpa [GoppProgram.convexifyAt_mixCon, zRef] using h2 x u
  · simpa [GoppProgram.convexifyAt_mixCon, zRef] using h3 x u

/-- Joint non-degeneracy witness for GOPP3 (`nondegenerateGopp3Program`): establishes `IsGOPP`,
existence of two distinct feasible trajectories `(xHat, uHat)` (cost `4`) and `(xAlt, uAlt)`
(strictly lower cost `3 / 2 < 4`), KKT stationarity at an accumulation point via
`thm_kkt_exact_reachable_set`, and `Convex.IsPolytope` for the convexified COPP3 one-step exact
backward reachable set via `isPolytope_copp3OneStepExactSet_of_affine`. -/
theorem nondegenerateGopp3Program_joint :
    let G := nondegenerateGopp3Program
    let xHat : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
    let uHat : Fin 2 → ℝ := fun _ ↦ 0
    let xAlt : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![9 / 4, 1 / 2], WithLp.toLp 2 ![5 / 2, 0]]
    let uAlt : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    IsGOPP G ∧
    G.toOppProgram.IsFeasibleTrajectory xHat uHat ∧
    G.toOppProgram.IsFeasibleTrajectory xAlt uAlt ∧
    G.toOppProgram.totalCost xAlt uAlt < G.toOppProgram.totalCost xHat uHat ∧
    (∃ (xSeq : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2)) (uSeq : ℕ → Fin 2 → ℝ),
      xSeq 0 = xHat ∧ uSeq 0 = uHat ∧ IsExactDcSequence G xSeq uSeq ∧
      Antitone (fun q ↦ G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
      ∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
        MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) ∧
        ∃ (μ : GoppEqIdx 2 2 (Fin 2) Empty → ℝ)
          (lam : GoppIneqIdx 2 (fun _ ↦ Fin 4) (fun _ ↦ Fin 4) Empty (Fin 4) → ℝ),
          G.toNonlinearProgram.IsKKTPoint zStar μ lam) ∧
    Convex.IsPolytope
      (copp3OneStepExactSet (G.convexifyAt xHat uHat) (G.convexifyAt xHat uHat).termSet 1) := by
  let G := nondegenerateGopp3Program
  let xHat : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
  let uHat : Fin 2 → ℝ := fun _ ↦ 0
  let xAlt : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![9 / 4, 1 / 2], WithLp.toLp 2 ![5 / 2, 0]]
  let uAlt : Fin 2 → ℝ := ![1 / 2, -1 / 2]
  have hG := nondegenerateGopp3Program_isGOPP
  have hfeasHat : G.toOppProgram.IsFeasibleTrajectory xHat uHat := gopp3_hat_feasible
  have hfeasAlt : G.toOppProgram.IsFeasibleTrajectory xAlt uAlt := by
    have hsqrt_le : Real.sqrt (2 * (9 / 4 : ℝ)) ≤ 4 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hsqrt_pos : 0 < Real.sqrt (2 * (9 / 4 : ℝ)) := Real.sqrt_pos.2 (by norm_num)
    have hdiv_ge : (1 / 2 : ℝ) ≤ 2 / Real.sqrt (2 * (9 / 4 : ℝ)) := by
      rw [le_div_iff₀ hsqrt_pos]; linarith
    have hsq4 : Real.sqrt (2 * 2) = 2 := by
      rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [OppProgram.isFeasibleTrajectory_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      constructor
      · ext m; (fin_cases m <;>
          simp [G, nondegenerateGopp3Program, xAlt, uAlt]); norm_num
      · ext m; fin_cases m <;>
          simp [G, nondegenerateGopp3Program, xAlt, uAlt] <;> norm_num
    · rw [Fin.forall_fin_two]
      constructor
      · intro i; rw [GoppProgram.toOppProgram_stateCon]; dsimp only [G]
        revert i; refine fin4_cases ?_ ?_ ?_ ?_
        · rw [gopp3_stateConDc_0, constAffDcFun_val, coordCLM_apply]; simp [xAlt]; norm_num
        · rw [gopp3_stateConDc_1, constAffDcFun_val, neg_apply, coordCLM_apply]; simp [xAlt]
        · rw [gopp3_stateConDc_2, constAffDcFun_val, coordCLM_apply]; simp [xAlt]
        · rw [gopp3_stateConDc_3, constAffDcFun_val, neg_apply, coordCLM_apply]; simp [xAlt]
      · intro i; rw [GoppProgram.toOppProgram_stateCon]; dsimp only [G]
        revert i; refine fin4_cases ?_ ?_ ?_ ?_
        · rw [gopp3_stateConDc_0, constAffDcFun_val, coordCLM_apply]; simp [xAlt]; norm_num
        · rw [gopp3_stateConDc_1, constAffDcFun_val, neg_apply, coordCLM_apply]
          simp [xAlt]; norm_num
        · rw [gopp3_stateConDc_2, constAffDcFun_val, coordCLM_apply]; simp [xAlt]; norm_num
        · rw [gopp3_stateConDc_3, constAffDcFun_val, neg_apply, coordCLM_apply]
          simp [xAlt]; norm_num
    · rw [Fin.forall_fin_two]
      constructor
      · intro j
        rw [GoppProgram.toOppProgram_mixCon]; dsimp only [G]
        revert j; refine fin4_cases ?_ ?_ ?_ ?_
        · rw [gopp3_mixConDc_0, constAffDcFun_val, lpPairUCLM_apply]; norm_num [uAlt]
        · rw [gopp3_mixConDc_1, constAffDcFun_val, neg_apply, lpPairUCLM_apply]; norm_num [uAlt]
        · rw [gopp3_mixConDc_2,
            jerkUpperDcFun_val_of_ge (by norm_num) 1 0 0 2 (by norm_num)
              (by simp [xAlt]; norm_num)]
          simp only [xAlt, uAlt, Fin.castSucc_zero, Fin.isValue, Matrix.cons_val_zero]
          rw [hsq4]; norm_num
        · rw [gopp3_mixConDc_3,
            jerkLowerDcFun_val_of_ge (by norm_num) 1 0 0 (-2) (by norm_num)
              (by simp [xAlt]; norm_num)]
          simp only [xAlt, uAlt, Fin.castSucc_zero, Fin.isValue, Matrix.cons_val_zero]
          rw [hsq4]; norm_num
      · intro j
        rw [GoppProgram.toOppProgram_mixCon]; dsimp only [G]
        revert j; refine fin4_cases ?_ ?_ ?_ ?_
        · rw [gopp3_mixConDc_0, constAffDcFun_val, lpPairUCLM_apply]; norm_num [uAlt]
        · rw [gopp3_mixConDc_1, constAffDcFun_val, neg_apply, lpPairUCLM_apply]; norm_num [uAlt]
        · rw [gopp3_mixConDc_2,
            jerkUpperDcFun_val_of_ge (by norm_num) 1 0 0 2 (by norm_num)
              (by simp [xAlt]; norm_num)]
          simp only [xAlt, uAlt, Fin.castSucc_one, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, mul_zero, zero_mul, zero_add]
          have hpos : (0 : ℝ) ≤ 2 / Real.sqrt (2 * (9 / 4 : ℝ)) := by positivity
          linarith
        · rw [gopp3_mixConDc_3,
            jerkLowerDcFun_val_of_ge (by norm_num) 1 0 0 (-2) (by norm_num)
              (by simp [xAlt]; norm_num)]
          simp only [xAlt, uAlt, Fin.castSucc_one, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, mul_zero, zero_mul, zero_add]
          rw [neg_div]
          linarith
    · rw [GoppProgram.toOppProgram_initSet, DcSet.mem_toSet_iff]; dsimp only [G]
      refine ⟨fun i ↦ Empty.elim i, fin2_cases ?_ ?_⟩
      · rw [gopp3_initEqLin, gopp3_initEqConst_0, coordCLM_apply]; simp [xAlt]
      · rw [gopp3_initEqLin, gopp3_initEqConst_1, coordCLM_apply]; simp [xAlt]
    · rw [GoppProgram.toOppProgram_termSet, DcSet.mem_toSet_iff]; dsimp only [G]
      refine ⟨fin4_cases ?_ ?_ ?_ ?_, fun j ↦ Empty.elim j⟩
      · rw [gopp3_termIneq_0]; dsimp only [constAffDcFun]
        simp [coordCLM_apply, xAlt, Fin.last]; norm_num
      · rw [gopp3_termIneq_1]; dsimp only [constAffDcFun]
        simp [coordCLM_apply, xAlt, Fin.last]; norm_num
      · rw [gopp3_termIneq_2]; dsimp only [constAffDcFun]
        simp [coordCLM_apply, xAlt, Fin.last]
      · rw [gopp3_termIneq_3]; dsimp only [constAffDcFun]
        simp [coordCLM_apply, xAlt, Fin.last]
  have hcost_lt : G.toOppProgram.totalCost xAlt uAlt < G.toOppProgram.totalCost xHat uHat := by
    rw [OppProgram.totalCost_def, OppProgram.totalCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [G, nondegenerateGopp3Program, GoppProgram.toOppProgram_stageCost,
      GoppProgram.toOppProgram_termCost, opp3QuadStageDcFun_val, opp3QuadTermDcFun_val,
      xAlt, uAlt, xHat, uHat, Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue, Fin.last,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hfeas0 : ∃ x u, (G.convexifyAt xHat uHat).IsFeasibleTrajectory x u :=
    ⟨xHat, uHat, (G.isFeasibleTrajectory_convexifyAt_self_iff xHat uHat).2 hfeasHat⟩
  rcases exists_exactDcSequence hG hfeas0 with ⟨xSeq, uSeq, hx0, hu0, hseq⟩
  have hanti : Antitone (fun q ↦ G.toOppProgram.totalCost (xSeq q) (uSeq q)) :=
    thm_kkt_exact_cost_antitone_of_init_feasible hseq (by simpa [hx0, hu0] using hfeasHat)
  rcases thm_kkt_exact_reachable_set hG hseq with ⟨_, _, _, ⟨zStar, hzStar, hacc⟩, hkkt⟩
  rcases hkkt zStar hacc (Or.inl (nondegenerateGopp3Program_slater_all_feasible hzStar)) with
    ⟨μ, lam, hzKKT⟩
  have hcopp_conv : IsCOPP (G.convexifyAt xHat uHat) := G.isCOPP_convexifyAt hG hfeas0
  have hterm_poly : TauCeti.IsConvexPolyhedron (G.convexifyAt xHat uHat).termSet :=
    gopp3_convexifyAt_termSet_isConvexPolyhedron xHat uHat
  have hpre_ne : (copp3PreProjectionSet (G.convexifyAt xHat uHat)
      (G.convexifyAt xHat uHat).termSet 1).Nonempty := by
    have hf := (G.isFeasibleTrajectory_convexifyAt_self_iff xHat uHat).2 hfeasHat
    have hfp := (OppProgram.isFeasibleTrajectory_iff _ _ _).1 hf
    refine ⟨(xHat 1, uHat 1), ?_⟩
    rw [mem_copp3PreProjectionSet_iff]
    refine ⟨hfp.2.1 1, hfp.2.2.1 1, ?_⟩
    have hnext : (G.convexifyAt xHat uHat).dynMat 1 (xHat 1) +
        uHat 1 • (G.convexifyAt xHat uHat).dynVec 1 = xHat (Fin.last 2) := (hfp.1 1).symm
    rw [hnext]
    exact hfp.2.2.2.2
  have hstate_aff : ∀ i : Fin 4, ∃ g : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ,
      ∀ x, (G.convexifyAt xHat uHat).stateCon 1 x i = g x := fun i ↦
    let ⟨L, c, h⟩ := gopp3_convexifyAt_stateCon_affine xHat uHat 1 i
    ⟨strongDualAddConst L c, h⟩
  have hmix_aff : ∀ j : Fin 4, ∃ g : (EuclideanSpace ℝ (Fin 2) × ℝ) →ᴬ[ℝ] ℝ,
      ∀ x u, (G.convexifyAt xHat uHat).mixCon 1 x u j = g (x, u) := by
    rcases gopp3_convexifyAt_mixCon_affine xHat uHat 1 with ⟨L, b, c, hmix, _, _⟩
    exact fun j ↦ ⟨strongDualAddConst ((L j).comp (ContinuousLinearMap.fst ℝ _ ℝ) +
      b j • ContinuousLinearMap.snd ℝ _ ℝ) (c j), fun x u ↦ by
      rw [hmix x u j]; simp [strongDualAddConst_apply, smul_eq_mul]⟩
  have hpoly3 : Convex.IsPolytope
      (copp3OneStepExactSet (G.convexifyAt xHat uHat) (G.convexifyAt xHat uHat).termSet 1) :=
    isPolytope_copp3OneStepExactSet_of_affine hcopp_conv.toHasSmoothCompactAssumptions
      hterm_poly 1 hpre_ne hstate_aff hmix_aff
  exact ⟨hG, hfeasHat, hfeasAlt, hcost_lt,
    ⟨xSeq, uSeq, hx0, hu0, hseq, hanti, zStar, hzStar, hacc, μ, lam, hzKKT⟩, hpoly3⟩

/-- Joint non-degeneracy and inexact Theorem 3 (`thm:general_KKT`) witness for GOPP3
(`nondegenerateGopp3Program`): with strictly conservative state constraint `x.ofLp 0 - 3 ≤ 0`
(strictly excluding `zBad = (7 / 2, 0)` from conservative stage-1 reachability while keeping
`zBad` in exact convexified stage-1 reachability for every `G`-feasible trajectory) and
positive tolerances `eps q = 1 / (q + 1)`, verifies `IsInexactConservativeDcSequence`,
`IsClarkeCutPass`, `HasOneStepLocalExactness` (`δ = 1 / 5`), feasibility, real-cost
monotonicity (`q ≥ 1`), real-cost convergence, cluster-point existence, and KKT stationarity. -/
theorem nondegenerateGopp3Program_inexact_joint :
    let G := nondegenerateGopp3Program
    let xHat : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
    let uHat : Fin 2 → ℝ := fun _ ↦ 0
    let rConFn : ∀ _ : ℕ, (Fin 3 → EuclideanSpace ℝ (Fin 2)) → (Fin 2 → ℝ) →
        (k : Fin 2) → EuclideanSpace ℝ (Fin 2) → Unit → ℝ :=
      fun _ _ _ _ x _ ↦ x.ofLp 0 - 3
    let eps : ℕ → ℝ := fun q ↦ 1 / ((q : ℝ) + 1)
    let zBad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 2, 0]
    (∀ q xRef uRef, G.toOppProgram.IsFeasibleTrajectory xRef uRef →
      zBad ∈ (G.convexifyAt xRef uRef).backwardReachableSet 1 ∧
      zBad ∉ (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).backwardReachableSet 1) ∧
    ∃ (cutSeq : ℕ → RddpCutPass 2 2) (xSeq : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (uSeq : ℕ → Fin 2 → ℝ),
      xSeq 0 = xHat ∧ uSeq 0 = uHat ∧
      IsInexactConservativeDcSequence G (fun q ↦ rConFn q (xSeq q) (uSeq q)) eps cutSeq xSeq uSeq ∧
      (∀ q : ℕ, IsClarkeCutPass
        (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rConFn q (xSeq q) (uSeq q))) (cutSeq q)) ∧
      HasOneStepLocalExactness G (fun q ↦ rConFn q (xSeq q) (uSeq q)) xSeq uSeq ∧
      (∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q)
          (rConFn q (xSeq q) (uSeq q))).IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1)) ∧
        G.toOppProgram.IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1))) ∧
      (∀ q ≥ 1, (G.conservativeConvexifyAt (xSeq q) (uSeq q)
          (rConFn q (xSeq q) (uSeq q))).IsFeasibleTrajectory (xSeq q) (uSeq q) ∧
        G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
      (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
      (∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
        atTop (𝓝 L)) ∧
      ∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
        MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) ∧
        ∃ (μ : GoppEqIdx 2 2 (Fin 2) Empty → ℝ)
          (lam : GoppIneqIdx 2 (fun _ ↦ Fin 4) (fun _ ↦ Fin 4) Empty (Fin 4) → ℝ),
          G.toNonlinearProgram.IsKKTPoint zStar μ lam := by
  let G := nondegenerateGopp3Program
  let xHat : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
  let uHat : Fin 2 → ℝ := fun _ ↦ 0
  let rConFn : ∀ _ : ℕ, (Fin 3 → EuclideanSpace ℝ (Fin 2)) → (Fin 2 → ℝ) →
      (k : Fin 2) → EuclideanSpace ℝ (Fin 2) → Unit → ℝ :=
    fun _ _ _ _ x _ ↦ x.ofLp 0 - 3
  let eps : ℕ → ℝ := fun q ↦ 1 / ((q : ℝ) + 1)
  let zBad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 2, 0]
  have hG := nondegenerateGopp3Program_isGOPP
  have hstrict : ∀ q xRef uRef, G.toOppProgram.IsFeasibleTrajectory xRef uRef →
      zBad ∈ (G.convexifyAt xRef uRef).backwardReachableSet 1 ∧
      zBad ∉ (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).backwardReachableSet 1 := by
    intro q xRef uRef hfeas
    rcases gopp3_feasible_state_coords hfeas with ⟨_, _, hu0_ge, _, hx1_eq, _⟩
    have hx1_ge : (3 / 2 : ℝ) ≤ (xRef 1).ofLp 0 := by linarith
    refine ⟨?_, fun hz ↦ ?_⟩
    · refine ((G.convexifyAt xRef uRef).mem_backwardReachableSet_castSucc_iff 1 zBad).2
        ⟨fin4_cases ?_ ?_ ?_ ?_, 0,
          (G.convexifyAt xRef uRef).mem_admissibleControlSet_iff.2 ⟨fin4_cases ?_ ?_ ?_ ?_, ?_⟩⟩
      · rw [GoppProgram.convexifyAt_stateCon]; dsimp only [G]
        rw [gopp3_stateConDc_0, constAffDcFun_convexify, coordCLM_apply]; simp [zBad]; norm_num
      · rw [GoppProgram.convexifyAt_stateCon]; dsimp only [G]
        rw [gopp3_stateConDc_1, constAffDcFun_convexify, neg_apply, coordCLM_apply]
        simp [zBad]; norm_num
      · rw [GoppProgram.convexifyAt_stateCon]; dsimp only [G]
        rw [gopp3_stateConDc_2, constAffDcFun_convexify, coordCLM_apply]; simp [zBad]
      · rw [GoppProgram.convexifyAt_stateCon]; dsimp only [G]
        rw [gopp3_stateConDc_3, constAffDcFun_convexify, neg_apply, coordCLM_apply]; simp [zBad]
      · rw [GoppProgram.convexifyAt_mixCon]; dsimp only [G]
        rw [gopp3_mixConDc_0, constAffDcFun_convexify, lpPairUCLM_apply]; norm_num
      · rw [GoppProgram.convexifyAt_mixCon]; dsimp only [G]
        rw [gopp3_mixConDc_1, constAffDcFun_convexify, neg_apply, lpPairUCLM_apply]; norm_num
      · rw [GoppProgram.convexifyAt_mixCon]; dsimp only [G]; rw [gopp3_mixConDc_2]
        exact le_of_lt (jerk_convexify_at_anchor_neg (c := 2) (ε := 1 / 2) (x₀ := 7 / 2)
          (by norm_num) (by norm_num) (by simp; linarith) (by simp; linarith) _
          (by rw [jerkUpperDcFun_f₁]; simp)
          (jerkUpperDcFun_f₂ (1 / 2) (by norm_num) 1 0 0 2 (by norm_num)))
      · rw [GoppProgram.convexifyAt_mixCon]; dsimp only [G]; rw [gopp3_mixConDc_3]
        exact le_of_lt (jerk_convexify_at_anchor_neg (c := 2) (ε := 1 / 2) (x₀ := 7 / 2)
          (by norm_num) (by norm_num) (by simp; linarith) (by simp; linarith) _
          (by rw [jerkLowerDcFun_f₁]; simp) (by rw [jerkLowerDcFun_f₂]; norm_num))
      · have hstep : (G.convexifyAt xRef uRef).dynMat 1 zBad +
            (0 : ℝ) • (G.convexifyAt xRef uRef).dynVec 1 = zBad := by
          ext m; fin_cases m <;> simp [G, nondegenerateGopp3Program, zBad]
        rw [show (1 : Fin 2).succ = Fin.last 2 from rfl, OppProgram.backwardReachableSet_last,
          GoppProgram.convexifyAt_termSet, hstep, DcSet.mem_convexify_iff]
        refine ⟨fin4_cases ?_ ?_ ?_ ?_, fun j ↦ Empty.elim j⟩
        · rw [gopp3_termIneq_0, constAffDcFun_convexify, coordCLM_apply]; simp [zBad]; norm_num
        · rw [gopp3_termIneq_1, constAffDcFun_convexify, neg_apply, coordCLM_apply]
          simp [zBad]; norm_num
        · rw [gopp3_termIneq_2, constAffDcFun_convexify, coordCLM_apply]; simp [zBad]
        · rw [gopp3_termIneq_3, constAffDcFun_convexify, neg_apply, coordCLM_apply]; simp [zBad]
    · have hbad := (((G.conservativeConvexifyAt xRef uRef
        (rConFn q xRef uRef)).mem_backwardReachableSet_castSucc_iff 1 zBad).1 hz).1 (Sum.inr ())
      rw [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_stateCon_inr] at hbad
      dsimp only [rConFn, zBad] at hbad
      simp only [Matrix.cons_val_zero] at hbad
      linarith
  have hr_conv : ∀ q xRef uRef (k : Fin 2) (_i : Unit),
      ConvexOn ℝ Set.univ (fun z ↦ rConFn q xRef uRef k z _i) := fun _ _ _ _ _ ↦
    convexOn_continuousAffineMap' (strongDualAddConst (coordCLM 2 0) (-3))
  have hr_lip : ∀ q xRef uRef (k : Fin 2) (_i : Unit) (x : EuclideanSpace ℝ (Fin 2)),
      VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rConFn q xRef uRef k z _i) x :=
    fun q xRef uRef k _ _ ↦ VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      (hr_conv q xRef uRef k ())
      ((coordCLM 2 0).continuous.sub continuous_const).continuousAt
  have hlip_sub : ∀ q xRef uRef,
      (∃ x u, (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).IsFeasibleTrajectory x u) →
      HasLipschitzControlBounds (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)) := by
    intro q xRef uRef hfeas
    have hcopp := G.isCOPP_conservativeConvexifyAt hG (hr_conv q xRef uRef)
      (hr_lip q xRef uRef) hfeas
    refine hasLipschitzControlBounds_of_polyhedral_affine hcopp
      (by simpa only [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_termSet] using
        gopp3_convexifyAt_termSet_isConvexPolyhedron xRef uRef)
      (fun k idx ↦ by
        rw [G.conservativeConvexifyAt_def]
        rcases idx with i | ⟨⟩
        · simpa only [OppProgram.withExtraStateCon_stateCon_inl] using
            gopp3_convexifyAt_stateCon_affine xRef uRef k i
        · exact ⟨coordCLM 2 0, -3, fun x ↦ by
            rw [OppProgram.withExtraStateCon_stateCon_inr]; rfl⟩)
      (fun k ↦ by
        simpa only [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_mixCon] using
          gopp3_convexifyAt_mixCon_affine xRef uRef k)
  have hfeas0 : ∃ x u,
      (G.conservativeConvexifyAt xHat uHat (rConFn 0 xHat uHat)).IsFeasibleTrajectory x u := by
    refine ⟨xHat, uHat, ?_⟩
    rw [G.conservativeConvexifyAt_def, OppProgram.isFeasibleTrajectory_withExtraStateCon_iff]
    refine ⟨(G.isFeasibleTrajectory_convexifyAt_self_iff xHat uHat).2 gopp3_hat_feasible,
      fun _ _ ↦ by simp [rConFn, xHat]; norm_num⟩
  have hreq21 : ∀ q ≥ 1, ∀ xRef uRef, G.toOppProgram.IsFeasibleTrajectory xRef uRef →
      ∀ k : Fin 3, xRef k ∈
        (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).backwardReachableSet k := by
    intro q _ xRef uRef hfeas k
    rcases gopp3_feasible_state_coords hfeas with ⟨hx0, _, _, hu0_le, hx1, _⟩
    have hcons : (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).IsFeasibleTrajectory
        xRef uRef := by
      rw [G.conservativeConvexifyAt_def, OppProgram.isFeasibleTrajectory_withExtraStateCon_iff]
      refine ⟨(G.isFeasibleTrajectory_convexifyAt_self_iff xRef uRef).2 hfeas, fun j _ ↦ ?_⟩
      fin_cases j <;> dsimp <;> linarith
    exact hcons.mem_backwardReachableSet _ k
  have heps_pos : ∀ q : ℕ, 0 < eps q := fun q ↦ by dsimp only [eps]; positivity
  have heps_tend : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases thm_general_KKT rConFn hG hr_conv hr_lip hlip_sub hfeas0 hreq21 heps_pos with
    ⟨cutSeq, xSeq, uSeq, hx0, hu0, hseq, hcl, hf1, hf2, hcost_le, hcost_tend,
      ⟨zStar, hzStar, hacc⟩, hkkt⟩
  have hloc : HasOneStepLocalExactness G (fun q ↦ rConFn q (xSeq q) (uSeq q)) xSeq uSeq := by
    rw [hasOneStepLocalExactness_iff]
    refine ⟨(1 / 5 : ℝ), by norm_num, fun q hq k ↦ ?_⟩
    let P := G.convexifyAt (xSeq q) (uSeq q)
    rw [G.conservativeConvexifyAt_def,
      P.withExtraStateCon_backwardReachableSet_inter_ball_eq_oneStep_iff]
    rintro x ⟨hx_one, hx_ball⟩
    rcases (P.mem_oneStepExactWithExtraStateCon_iff _).1 hx_one with ⟨hs, u, hm, hsucc⟩
    have hxq_le : (xSeq q k.castSucc).ofLp 0 ≤ 5 / 2 := by
      rcases gopp3_feasible_state_coords (hf2 q hq).2 with ⟨hxq0, _, _, huq0, hxq1, _⟩
      fin_cases k <;> dsimp <;> linarith
    refine (OppProgram.mem_backwardReachableSet_castSucc_iff _ k x).2 ⟨?_, u, ?_⟩
    · rintro (i | ⟨⟩)
      · rw [OppProgram.withExtraStateCon_stateCon_inl]; exact hs i
      · rw [OppProgram.withExtraStateCon_stateCon_inr]; dsimp only [rConFn]
        rw [Metric.mem_ball, dist_eq_norm] at hx_ball
        have hcoord : |x.ofLp 0 - (xSeq q k.castSucc).ofLp 0| ≤ ‖x - xSeq q k.castSucc‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - xSeq q k.castSucc) 0
        have hlt : x.ofLp 0 - (xSeq q k.castSucc).ofLp 0 < 1 / 5 :=
          (le_abs_self _).trans_lt (hcoord.trans_lt hx_ball)
        linarith
    · rw [OppProgram.mem_admissibleControlSet_iff, OppProgram.withExtraStateCon_mixCon,
        OppProgram.withExtraStateCon_dynMat, OppProgram.withExtraStateCon_dynVec]
      exact ⟨hm, hsucc⟩
  rcases hkkt heps_tend hloc zStar hacc
      (Or.inl (nondegenerateGopp3Program_slater_all_feasible hzStar).hasRefinedConvexifiedSlaterAt)
      with ⟨μ, lam, hzKKT⟩
  exact ⟨hstrict, cutSeq, xSeq, uSeq, hx0, hu0, hseq, hcl, hloc, hf1, hf2, hcost_le, hcost_tend,
    zStar, hzStar, hacc, μ, lam, hzKKT⟩

end ConcreteGopp3

end Papers.arxiv_2605_19089

end
