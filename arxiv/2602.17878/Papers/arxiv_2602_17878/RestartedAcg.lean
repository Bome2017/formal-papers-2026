module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17878.Acg

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Mul

/-!
# Restarted Accelerated Composite Gradient (ACG) Method

Formalization of Algorithm 2 (Restarted ACG), its outer embedding into the Fast Lower Oracle
Approximation (FLOrA) framework, the outer convergence rate bound, and the sharp inner iteration
complexity bound, proved under standard Lean axioms. (The explicit 1D counterexample to the printed
`1 / 2` logarithmic coefficient and the LASSO non-vacuity witness live in
`RestartedAcgCounterexample.lean`.)

## Main declarations

- **Algorithm 2 definitions and regularity (`Papers.arxiv_2602_17878`)**:
  `restartedAcgSubSmooth`, `restartedAcgSubGrad`, `strongConvexOn_restartedAcgSubSmooth`,
  `hasLipschitzGrad_restartedAcgSubSmooth`, `restartedAcgInnerStop`, `restartedAcgNextW`,
  `restartedAcgNextV`, `IsRestartedAcgStep`, `IsRestartedAcgPrefix`.
- **FLOrA embedding and outer complexity**:
  `isFloraStep_of_restartedAcgStep`, `isFloraPrefix_of_restartedAcgPrefix`,
  `restartedAcg_obj_gap_le_of_prefix`.
- **Inner complexity bound**:
  `restartedAcgPrintedBound`, `restartedAcgInnerBound`, `restartedAcg_innerStop_of_ge_innerBound`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`):

- Subsection 2.2:
  `restartedAcgSubSmooth`, `restartedAcgSubGrad`, `restartedAcgInnerStop`, `restartedAcgNextW`,
  `restartedAcgNextV`, `IsRestartedAcgStep`, `IsRestartedAcgPrefix`.
- Subsection 5.1 & Appendix D.2:
  `isFloraStep_of_restartedAcgStep`, `isFloraPrefix_of_restartedAcgPrefix`,
  `restartedAcg_obj_gap_le_of_prefix`, `restartedAcgPrintedBound`, `restartedAcgInnerBound`,
  `restartedAcg_innerStop_of_ge_innerBound`.

## Formalization Notes

- Statement discrepancy in `\label{prop:inner_to_outer}` (`\eqref{eq:bound}`): the printed
  logarithmic coefficient `1 / 4 + (1 / 2) * √(2 * λ * (L_f - μ_f) / (1 + λ * μ_f))` is too
  small by a factor of `1 / 2` on the radical (witnessed in `RestartedAcgCounterexample.lean` by
  `exists_counterexample_prop_inner_to_outer_unrepaired` for `f x = x ^ 2`, `h = 0`, `L_f = 2`,
  `μ_f = 1`, `λ = 100`, `σ = 7 / 10`, where the printed bound evaluates to `8` but the inner
  stopping criterion fails for every `1 ≤ j ≤ 8`). Removing the spurious `1 / 2` yields the sharp
  sufficient bound `restartedAcgInnerBound` (`restartedAcg_innerStop_of_ge_innerBound`).
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Algorithm 2 definitions and subproblem regularity -/

section RestartedAcgBasic

variable {H : Type*} [NormedAddCommGroup H]

/-- Smooth component `f u + (2 * lam)⁻¹ * ‖u - tv‖ ^ 2` of the proximal subproblem
(`\eqref{eq:setup}`). -/
def restartedAcgSubSmooth (f : H → ℝ) (lam : ℝ) (tv u : H) : ℝ :=
  f u + (2 * lam)⁻¹ * ‖u - tv‖ ^ 2

/-- Unapplied definitional formula for `restartedAcgSubSmooth`. -/
theorem restartedAcgSubSmooth_def (f : H → ℝ) (lam : ℝ) (tv : H) :
    restartedAcgSubSmooth f lam tv = fun u ↦ f u + (2 * lam)⁻¹ * ‖u - tv‖ ^ 2 := by rfl

@[simp, grind =]
theorem restartedAcgSubSmooth_apply (f : H → ℝ) (lam : ℝ) (tv u : H) :
    restartedAcgSubSmooth f lam tv u = f u + (2 * lam)⁻¹ * ‖u - tv‖ ^ 2 := by rfl

end RestartedAcgBasic

section RestartedAcgGrad

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Gradient `grad_f u + lam⁻¹ • (u - tv)` of `restartedAcgSubSmooth f lam tv`
(`\eqref{eq:setup}`). -/
def restartedAcgSubGrad (grad_f : H → H) (lam : ℝ) (tv u : H) : H :=
  grad_f u + lam⁻¹ • (u - tv)

/-- Unapplied definitional formula for `restartedAcgSubGrad`. -/
theorem restartedAcgSubGrad_def (grad_f : H → H) (lam : ℝ) (tv : H) :
    restartedAcgSubGrad grad_f lam tv = fun u ↦ grad_f u + lam⁻¹ • (u - tv) := by rfl

@[simp, grind =]
theorem restartedAcgSubGrad_apply (grad_f : H → H) (lam : ℝ) (tv u : H) :
    restartedAcgSubGrad grad_f lam tv u = grad_f u + lam⁻¹ • (u - tv) := by rfl

end RestartedAcgGrad

section RestartedAcgNextW

/-- Outer primal iterate selection `w_{k + 1} ∈ argmin {φ(w_k), φ(y_j)}` in Step 3 of
Algorithm `\ref{alg:restart}`. -/
def restartedAcgNextW {H : Type*} (f : H → ℝ) (h : H → EReal) (w_k y_j : H) : H :=
  if TauCeti.erealCompositeObj f h w_k ≤ TauCeti.erealCompositeObj f h y_j then w_k else y_j

/-- Definitional formula for `restartedAcgNextW`. -/
theorem restartedAcgNextW_def {H : Type*} (f : H → ℝ) (h : H → EReal) (w_k y_j : H) :
    restartedAcgNextW f h w_k y_j =
      if TauCeti.erealCompositeObj f h w_k ≤ TauCeti.erealCompositeObj f h y_j then w_k
      else y_j := by rfl

/-- Monotonicity `φ(restartedAcgNextW f h w_k y_j) ≤ φ(w_k)`. -/
theorem erealCompositeObj_restartedAcgNextW_le_left {H : Type*} (f : H → ℝ) (h : H → EReal)
    (w_k y_j : H) :
    TauCeti.erealCompositeObj f h (restartedAcgNextW f h w_k y_j) ≤
      TauCeti.erealCompositeObj f h w_k := by
  rw [restartedAcgNextW_def]; split_ifs with hle
  · exact le_rfl
  · exact le_of_not_ge hle

/-- Descent property `φ(restartedAcgNextW f h w_k y_j) ≤ φ(y_j)`. -/
theorem erealCompositeObj_restartedAcgNextW_le_right {H : Type*} (f : H → ℝ) (h : H → EReal)
    (w_k y_j : H) :
    TauCeti.erealCompositeObj f h (restartedAcgNextW f h w_k y_j) ≤
      TauCeti.erealCompositeObj f h y_j := by
  rw [restartedAcgNextW_def]; split_ifs with hle
  · exact hle
  · exact le_rfl

end RestartedAcgNextW

section RestartedAcgDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `(μ_f + lam⁻¹)`-strong convexity of `restartedAcgSubSmooth f lam tv` when `f` is
`μ_f`-strongly convex. -/
theorem strongConvexOn_restartedAcgSubSmooth {f : H → ℝ} {μ_f lam : ℝ} (tv : H)
    (hf_sc : StrongConvexOn univ μ_f f) :
    StrongConvexOn univ (μ_f + lam⁻¹) (restartedAcgSubSmooth f lam tv) := by
  rw [strongConvexOn_iff_convex] at hf_sc ⊢
  have heq :
      (fun u : H ↦ restartedAcgSubSmooth f lam tv u - (μ_f + lam⁻¹) / 2 * ‖u‖ ^ 2) =
        fun u ↦ (f u - μ_f / 2 * ‖u‖ ^ 2) + (-lam⁻¹ * ⟪u, tv⟫) +
          (2 * lam)⁻¹ * ‖tv‖ ^ 2 := by
    ext u
    rw [restartedAcgSubSmooth_apply, norm_sub_sq_real u tv, mul_inv]
    ring
  have hlin : ConvexOn ℝ univ (fun u : H ↦ -lam⁻¹ * ⟪u, tv⟫) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]; linarith⟩
  exact heq ▸ (hf_sc.add hlin).add_const ((2 * lam)⁻¹ * ‖tv‖ ^ 2)

private lemma hasFDerivAt_inv_two_mul_quad (lam : ℝ) (tv x : H) :
    HasFDerivAt (fun u : H ↦ (2 * lam)⁻¹ * ‖u - tv‖ ^ 2)
      (innerSL ℝ (lam⁻¹ • (x - tv))) x := by
  have hsq := ((hasStrictFDerivAt_norm_sq (x - tv)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const tv)).const_mul (2 * lam)⁻¹
  refine hsq.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, real_inner_smul_left, mul_inv]
  ring

/-- `((L_f - μ_f) + (μ_f + lam⁻¹))`-Lipschitz gradient regularity of
`restartedAcgSubSmooth f lam tv` when `f` has `L_f`-Lipschitz gradient `grad_f` and `0 ≤ lam`. -/
theorem hasLipschitzGrad_restartedAcgSubSmooth {L_f μ_f lam : ℝ} {f : H → ℝ} {grad_f : H → H}
    (tv : H) (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hlam : 0 ≤ lam) :
    TauCeti.HasLipschitzGrad ((L_f - μ_f) + (μ_f + lam⁻¹))
      (restartedAcgSubSmooth f lam tv) (restartedAcgSubGrad grad_f lam tv) := by
  have hinv_nn : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam
  refine ⟨by linarith [hf_lip.nonneg], fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := (hf_lip.hasFDerivAt x).add (hasFDerivAt_inv_two_mul_quad lam tv x)
    rwa [restartedAcgSubSmooth_def, restartedAcgSubGrad_apply, map_add]
  · rw [restartedAcgSubGrad_apply, restartedAcgSubGrad_apply,
      show (grad_f x + lam⁻¹ • (x - tv)) - (grad_f y + lam⁻¹ • (y - tv)) =
        (grad_f x - grad_f y) + lam⁻¹ • (x - y) by module]
    calc ‖(grad_f x - grad_f y) + lam⁻¹ • (x - y)‖
        ≤ ‖grad_f x - grad_f y‖ + ‖lam⁻¹ • (x - y)‖ := norm_add_le _ _
      _ ≤ L_f * ‖x - y‖ + lam⁻¹ * ‖x - y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hinv_nn]
          exact add_le_add (hf_lip.lipschitz x y) le_rfl
      _ = ((L_f - μ_f) + (μ_f + lam⁻¹)) * ‖x - y‖ := by ring

/-- Inner ACG stopping criterion in Step 2 of Algorithm `\ref{alg:restart}`
(`\eqref{ineq:lora_restart_acg}`). -/
def restartedAcgInnerStop (f : H → ℝ) (grad_f : H → H) (h : H → EReal)
    (L_f μ_f lam σ : ℝ) (tv : H) (j : ℕ) : Prop :=
  1 ≤ j ∧
    let g := restartedAcgSubSmooth f lam tv
    let grad_g := restartedAcgSubGrad grad_f lam tv
    let L := L_f - μ_f
    let μ := μ_f + lam⁻¹
    ‖lam • acgS g grad_g h L μ tv j‖ ^ 2 +
      2 * lam * (TauCeti.compositeObj g h (acgY g grad_g h L μ tv j) -
        acgTheta g grad_g h L μ tv j (acgX g grad_g h L μ tv j)) ≤
      σ * ‖acgY g grad_g h L μ tv j - tv‖ ^ 2

/-- Unapplied definitional formula for `restartedAcgInnerStop`. -/
theorem restartedAcgInnerStop_def (f : H → ℝ) (grad_f : H → H) (h : H → EReal)
    (L_f μ_f lam σ : ℝ) (tv : H) (j : ℕ) :
    restartedAcgInnerStop f grad_f h L_f μ_f lam σ tv j =
      (1 ≤ j ∧
        let g := restartedAcgSubSmooth f lam tv
        let grad_g := restartedAcgSubGrad grad_f lam tv
        let L := L_f - μ_f
        let μ := μ_f + lam⁻¹
        ‖lam • acgS g grad_g h L μ tv j‖ ^ 2 +
          2 * lam * (TauCeti.compositeObj g h (acgY g grad_g h L μ tv j) -
            acgTheta g grad_g h L μ tv j (acgX g grad_g h L μ tv j)) ≤
          σ * ‖acgY g grad_g h L μ tv j - tv‖ ^ 2) := by rfl

@[simp, grind =]
theorem restartedAcgInnerStop_iff {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f μ_f lam σ : ℝ} {tv : H} {j : ℕ} :
    restartedAcgInnerStop f grad_f h L_f μ_f lam σ tv j ↔
      1 ≤ j ∧
        let g := restartedAcgSubSmooth f lam tv
        let grad_g := restartedAcgSubGrad grad_f lam tv
        let L := L_f - μ_f
        let μ := μ_f + lam⁻¹
        ‖lam • acgS g grad_g h L μ tv j‖ ^ 2 +
          2 * lam * (TauCeti.compositeObj g h (acgY g grad_g h L μ tv j) -
            acgTheta g grad_g h L μ tv j (acgX g grad_g h L μ tv j)) ≤
          σ * ‖acgY g grad_g h L μ tv j - tv‖ ^ 2 := by rfl

/-- Outer auxiliary momentum update `v_{k + 1}` in Step 3 of Algorithm `\ref{alg:restart}`
(`\eqref{def:vkp1}`). -/
def restartedAcgNextV (μ_f lam : ℝ) (k : ℕ) (v_k x_j s_j : H) (A_j : ℝ) : H :=
  (floraTau μ_f lam (k + 1))⁻¹ •
    (floraTau μ_f lam k • v_k + (floraBStep μ_f lam k * μ_f) • x_j -
      (floraBStep μ_f lam k * ((A_j + lam) / lam)) • s_j)

/-- Definitional formula for `restartedAcgNextV`. -/
theorem restartedAcgNextV_def (μ_f lam : ℝ) (k : ℕ) (v_k x_j s_j : H) (A_j : ℝ) :
    restartedAcgNextV μ_f lam k v_k x_j s_j A_j =
      (floraTau μ_f lam (k + 1))⁻¹ •
        (floraTau μ_f lam k • v_k + (floraBStep μ_f lam k * μ_f) • x_j -
          (floraBStep μ_f lam k * ((A_j + lam) / lam)) • s_j) := by rfl

/-- Single outer step relation of Algorithm `\ref{alg:restart}` at iteration `k` with inner step
count `j`. -/
def IsRestartedAcgStep (f : H → ℝ) (grad_f : H → H) (h : H → EReal)
    (L_f μ_f lam σ : ℝ) (k : ℕ) (v_k w_k tv_k v_next w_next : H) (j : ℕ) : Prop :=
  tv_k = floraTildeX μ_f lam k v_k w_k ∧
    restartedAcgInnerStop f grad_f h L_f μ_f lam σ tv_k j ∧
    let g := restartedAcgSubSmooth f lam tv_k
    let grad_g := restartedAcgSubGrad grad_f lam tv_k
    let L := L_f - μ_f
    let μ := μ_f + lam⁻¹
    w_next = restartedAcgNextW f h w_k (acgY g grad_g h L μ tv_k j) ∧
      v_next = restartedAcgNextV μ_f lam k v_k (acgX g grad_g h L μ tv_k j)
        (acgS g grad_g h L μ tv_k j) (acgACum L μ j)

/-- Definitional unfolding of `IsRestartedAcgStep`. -/
theorem isRestartedAcgStep_def (f : H → ℝ) (grad_f : H → H) (h : H → EReal)
    (L_f μ_f lam σ : ℝ) (k : ℕ) (v_k w_k tv_k v_next w_next : H) (j : ℕ) :
    IsRestartedAcgStep f grad_f h L_f μ_f lam σ k v_k w_k tv_k v_next w_next j =
      (tv_k = floraTildeX μ_f lam k v_k w_k ∧
        restartedAcgInnerStop f grad_f h L_f μ_f lam σ tv_k j ∧
        let g := restartedAcgSubSmooth f lam tv_k
        let grad_g := restartedAcgSubGrad grad_f lam tv_k
        let L := L_f - μ_f
        let μ := μ_f + lam⁻¹
        w_next = restartedAcgNextW f h w_k (acgY g grad_g h L μ tv_k j) ∧
          v_next = restartedAcgNextV μ_f lam k v_k (acgX g grad_g h L μ tv_k j)
            (acgS g grad_g h L μ tv_k j) (acgACum L μ j)) := by rfl

@[simp, grind =]
theorem isRestartedAcgStep_iff {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f μ_f lam σ : ℝ} {k : ℕ} {v_k w_k tv_k v_next w_next : H} {j : ℕ} :
    IsRestartedAcgStep f grad_f h L_f μ_f lam σ k v_k w_k tv_k v_next w_next j ↔
      tv_k = floraTildeX μ_f lam k v_k w_k ∧
        restartedAcgInnerStop f grad_f h L_f μ_f lam σ tv_k j ∧
        let g := restartedAcgSubSmooth f lam tv_k
        let grad_g := restartedAcgSubGrad grad_f lam tv_k
        let L := L_f - μ_f
        let μ := μ_f + lam⁻¹
        w_next = restartedAcgNextW f h w_k (acgY g grad_g h L μ tv_k j) ∧
          v_next = restartedAcgNextV μ_f lam k v_k (acgX g grad_g h L μ tv_k j)
            (acgS g grad_g h L μ tv_k j) (acgACum L μ j) := by rfl

/-- Finite `K`-step outer prefix of Algorithm `\ref{alg:restart}` under standing CSCO
assumptions. -/
def IsRestartedAcgPrefix (f : H → ℝ) (grad_f : H → H) (h : H → EReal)
    (L_f μ_f lam σ : ℝ) (v w tv : ℕ → H) (j_inner : ℕ → ℕ) (K : ℕ) : Prop :=
  IsClosedProperConvex h ∧ StrongConvexOn univ μ_f f ∧
    TauCeti.HasLipschitzGrad L_f f grad_f ∧
    0 < L_f ∧ 0 ≤ μ_f ∧ 2 * μ_f ≤ L_f ∧ 0 < lam ∧ 0 < σ ∧ σ < 1 ∧
    h (w 0) ≠ ⊤ ∧ v 0 = w 0 ∧
    ∀ k < K, IsRestartedAcgStep f grad_f h L_f μ_f lam σ k
      (v k) (w k) (tv k) (v (k + 1)) (w (k + 1)) (j_inner k)

/-- Definitional unfolding of `IsRestartedAcgPrefix`. -/
theorem isRestartedAcgPrefix_def (f : H → ℝ) (grad_f : H → H) (h : H → EReal)
    (L_f μ_f lam σ : ℝ) (v w tv : ℕ → H) (j_inner : ℕ → ℕ) (K : ℕ) :
    IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv j_inner K =
      (IsClosedProperConvex h ∧ StrongConvexOn univ μ_f f ∧
        TauCeti.HasLipschitzGrad L_f f grad_f ∧
        0 < L_f ∧ 0 ≤ μ_f ∧ 2 * μ_f ≤ L_f ∧ 0 < lam ∧ 0 < σ ∧ σ < 1 ∧
        h (w 0) ≠ ⊤ ∧ v 0 = w 0 ∧
        ∀ k < K, IsRestartedAcgStep f grad_f h L_f μ_f lam σ k
          (v k) (w k) (tv k) (v (k + 1)) (w (k + 1)) (j_inner k)) := by rfl

@[simp, grind =]
theorem isRestartedAcgPrefix_iff {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f μ_f lam σ : ℝ} {v w tv : ℕ → H} {j_inner : ℕ → ℕ} {K : ℕ} :
    IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv j_inner K ↔
      IsClosedProperConvex h ∧ StrongConvexOn univ μ_f f ∧
        TauCeti.HasLipschitzGrad L_f f grad_f ∧
        0 < L_f ∧ 0 ≤ μ_f ∧ 2 * μ_f ≤ L_f ∧ 0 < lam ∧ 0 < σ ∧ σ < 1 ∧
        h (w 0) ≠ ⊤ ∧ v 0 = w 0 ∧
        ∀ k < K, IsRestartedAcgStep f grad_f h L_f μ_f lam σ k
          (v k) (w k) (tv k) (v (k + 1)) (w (k + 1)) (j_inner k) := by rfl

end RestartedAcgDefs

/-! ### 2. Outer FLOrA embedding and convergence rate -/

section RestartedAcgFlora

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma acgStep_isFloraStep_of_params {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (x₀ : H) (j : ℕ) :
    IsFloraStep (TauCeti.erealCompositeObj g h) μ (1 / 2) (2 * L)⁻¹ j
      (acgX g grad_g h L μ x₀ j) (acgY g grad_g h L μ x₀ j)
      (acgTildeX g grad_g h L μ x₀ j) (acgTildeY g grad_g h L μ x₀ (j + 1))
      (acgTildeY g grad_g h L μ x₀ (j + 1)) (acgY g grad_g h L μ x₀ (j + 1))
      (acgX g grad_g h L μ x₀ (j + 1)) (acgGamma g grad_g h L μ x₀ j) ⊤ 0 := by
  rw [isFloraStep_iff]
  have hcoeff_L : (2 * (2 * L)⁻¹)⁻¹ = L := by field_simp [hL.ne']
  have hcoeff_2L : 2 * (2 * L)⁻¹ = L⁻¹ := by field_simp [hL.ne']
  have hty_dom : h (acgTildeY g grad_g h L μ x₀ (j + 1)) ≠ ⊤ :=
    acgTildeY_succ_dom hh hL hμ x₀ j
  refine ⟨acgTildeX_eq_floraTildeX g grad_g h hL μ x₀ j, by simp,
    TauCeti.erealCompositeObj_eq_top_iff.not.2 hty_dom, ?_, ?_, ⟨?_, ?_⟩, ?_,
    acgY_succ_le_acgTildeY g grad_g h L μ x₀ j,
    acgX_succ_eq_floraNextX g grad_g h hL hμ x₀ j⟩
  · simpa only [inv_inv] using acgGamma_strongConvex hh hL hμ x₀ j
  · intro v; rw [hcoeff_L]; exact acgGamma_le hg_sc hg_lip x₀ j v
  · rw [acgGamma_apply]; exact EReal.add_ne_top (EReal.coe_ne_top _) hty_dom
  · intro v
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_div, zero_mul, EReal.coe_zero, add_zero]
    exact acgTildeY_isMin_acgGamma hh hL hμ x₀ j v
  · simp only [floraHatU_top, smul_zero, norm_zero, sq, mul_zero, zero_add, add_zero]
    rw [hcoeff_L, hcoeff_2L]
    simpa only [sq] using acg_alam_ineq hh hL hμ hg_lip x₀ j

private lemma acgTheta_succ_le_of_params {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (x₀ : H) (j : ℕ) {u : H} (hu : h u ≠ ⊤) :
    acgTheta g grad_g h L μ x₀ (j + 1) u ≤ TauCeti.compositeObj g h u := by
  have hlam : (0 : ℝ) < (2 * L)⁻¹ := by positivity
  have hle : ∀ k : ℕ, acgTheta g grad_g h L μ x₀ (k + 1) u ≤ TauCeti.compositeObj g h u := by
    intro k
    induction k with
    | zero =>
      have hθ := floraStepTheta_le_toReal_of_step hμ hlam
        (acgStep_isFloraStep_of_params hh hL hμ hg_sc hg_lip x₀ 0)
        (TauCeti.erealCompositeObj_eq_top_iff.not.2 hu)
      rw [← acgThetaStep_eq_floraStepTheta g grad_g h hL,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot u) hu, EReal.toReal_coe] at hθ
      rw [acgTheta_succ_apply, acgTheta_zero_apply, acgACum_zero, zero_mul, zero_add,
        acgACum_succ, acgACum_zero, zero_add, mul_div_cancel_left₀ _ (acgA_pos hL hμ 0).ne']
      exact hθ
    | succ k ih =>
      have hθ := floraStepTheta_le_toReal_of_step hμ hlam
        (acgStep_isFloraStep_of_params hh hL hμ hg_sc hg_lip x₀ (k + 1))
        (TauCeti.erealCompositeObj_eq_top_iff.not.2 hu)
      rw [← acgThetaStep_eq_floraStepTheta g grad_g h hL,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot u) hu, EReal.toReal_coe] at hθ
      have hA1 : 0 ≤ acgACum L μ (k + 1) := acgACum_nonneg hL hμ (k + 1)
      have ha1 : 0 ≤ acgA L μ (k + 1) := (acgA_pos hL hμ (k + 1)).le
      have hA2 : 0 < acgACum L μ (k + 2) := acgACum_succ_pos hL hμ (k + 1)
      have hsum : acgACum L μ (k + 1) + acgA L μ (k + 1) = acgACum L μ (k + 2) :=
        (acgACum_succ L μ (k + 1)).symm
      have hdiv := div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left ih hA1) (mul_le_mul_of_nonneg_left hθ ha1)) hA2.le
      have hratio : (acgACum L μ (k + 1) + acgA L μ (k + 1)) / acgACum L μ (k + 2) = 1 := by
        rw [hsum, div_self hA2.ne']
      rw [acgTheta_succ_apply]
      linear_combination hdiv + TauCeti.compositeObj g h u * hratio
  exact hle j

omit [CompleteSpace H] in
private lemma acgX_isMin_agg_quad_of_params {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) (u : H) :
    acgACum L μ j * acgTheta g grad_g h L μ x₀ j (acgX g grad_g h L μ x₀ j) +
        ‖acgX g grad_g h L μ x₀ j - x₀‖ ^ 2 / 2 ≤
      acgACum L μ j * acgTheta g grad_g h L μ x₀ j u + ‖u - x₀‖ ^ 2 / 2 := by
  have hlam : (0 : ℝ) < (2 * L)⁻¹ := by positivity
  have hquad : ∀ k (v : H),
      acgACum L μ k * acgTheta g grad_g h L μ x₀ k v + ‖v - x₀‖ ^ 2 / 2 =
        acgACum L μ k * acgTheta g grad_g h L μ x₀ k (acgX g grad_g h L μ x₀ k) +
          ‖acgX g grad_g h L μ x₀ k - x₀‖ ^ 2 / 2 + acgTau L μ k / 2 *
          ‖v - acgX g grad_g h L μ x₀ k‖ ^ 2 := by
    intro k
    induction k with
    | zero => intro v; simp; ring
    | succ k ih =>
      intro v
      set x := acgX g grad_g h L μ x₀
      set tx := acgTildeX g grad_g h L μ x₀
      set ty := acgTildeY g grad_g h L μ x₀
      set A_k := acgACum L μ k
      set a_k := acgA L μ k
      set A_n := acgACum L μ (k + 1)
      set τ_k := acgTau L μ k
      set τ_n := acgTau L μ (k + 1)
      set u_n := acgU g grad_g h L μ x₀ (k + 1)
      set C₀ := (acgGamma g grad_g h L μ x₀ k (ty (k + 1))).toReal -
        L * ‖ty (k + 1) - tx k‖ ^ 2
      have hAn : A_n ≠ 0 := (acgACum_succ_pos hL hμ k).ne'
      have hτn : τ_n ≠ 0 := (acgTau_pos hL hμ (k + 1)).ne'
      have hsplit (w : H) :
          A_n * acgTheta g grad_g h L μ x₀ (k + 1) w + ‖w - x₀‖ ^ 2 / 2 =
            (A_k * acgTheta g grad_g h L μ x₀ k (x k) + ‖x k - x₀‖ ^ 2 / 2 + a_k * C₀) +
            (τ_k / 2 * ‖w - x k‖ ^ 2 + a_k * ⟪u_n, w - ty (k + 1)⟫ +
              (μ * a_k) / 2 * ‖w - ty (k + 1)‖ ^ 2) := by
        have hih := ih w
        rw [acgTheta_succ_apply, mul_div_cancel₀ _ hAn, acgThetaStep_apply]
        dsimp only [A_k, a_k, A_n, τ_k, u_n, C₀, x, tx, ty] at hih ⊢; linarith
      have hstat : τ_k • (x (k + 1) - x k) + a_k • u_n + (μ * a_k) • (x (k + 1) - ty (k + 1)) =
          0 := by
        have hnext := congrArg (τ_n • ·) (acgX_succ_eq g grad_g h hL hμ x₀ k)
        rw [smul_inv_smul₀ hτn] at hnext
        calc τ_k • (x (k + 1) - x k) + a_k • u_n + (μ * a_k) • (x (k + 1) - ty (k + 1))
            = (τ_k + μ * a_k) • x (k + 1) - (τ_k • x k - a_k • u_n + (μ * a_k) • ty (k + 1)) :=
                by module
          _ = 0 := by rw [← acgTau_succ L μ k, ← hnext, sub_self]
      have hnorm_id (p : H) :
          ‖v - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2 =
            ‖v - x (k + 1)‖ ^ 2 + 2 * ⟪x (k + 1) - p, v - x (k + 1)⟫ := by
        rw [show v - p = (x (k + 1) - p) + (v - x (k + 1)) by abel, norm_add_sq_real]; ring
      have hlin_zero :
          τ_k * ⟪x (k + 1) - x k, v - x (k + 1)⟫ + a_k * ⟪u_n, v - x (k + 1)⟫ +
            (μ * a_k) * ⟪x (k + 1) - ty (k + 1), v - x (k + 1)⟫ = 0 := by
        simpa only [inner_zero_left, inner_add_left, real_inner_smul_left] using
          congrArg (fun z : H ↦ ⟪z, v - x (k + 1)⟫) hstat
      have hdiff :
          (τ_k / 2 * ‖v - x k‖ ^ 2 + a_k * ⟪u_n, v - ty (k + 1)⟫ +
            (μ * a_k) / 2 * ‖v - ty (k + 1)‖ ^ 2) -
          (τ_k / 2 * ‖x (k + 1) - x k‖ ^ 2 + a_k * ⟪u_n, x (k + 1) - ty (k + 1)⟫ +
            (μ * a_k) / 2 * ‖x (k + 1) - ty (k + 1)‖ ^ 2) =
          τ_n / 2 * ‖v - x (k + 1)‖ ^ 2 := by
        have hid2 : ⟪u_n, v - ty (k + 1)⟫ - ⟪u_n, x (k + 1) - ty (k + 1)⟫ =
            ⟪u_n, v - x (k + 1)⟫ := by
          rw [← inner_sub_right,
            show (v - ty (k + 1)) - (x (k + 1) - ty (k + 1)) = v - x (k + 1) by abel]
        calc _ = τ_k / 2 * (‖v - x k‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2) +
                a_k * (⟪u_n, v - ty (k + 1)⟫ - ⟪u_n, x (k + 1) - ty (k + 1)⟫) +
                (μ * a_k) / 2 * (‖v - ty (k + 1)‖ ^ 2 - ‖x (k + 1) - ty (k + 1)‖ ^ 2) := by ring
          _ = (τ_k + μ * a_k) / 2 * ‖v - x (k + 1)‖ ^ 2 +
                (τ_k * ⟪x (k + 1) - x k, v - x (k + 1)⟫ + a_k * ⟪u_n, v - x (k + 1)⟫ +
                  (μ * a_k) * ⟪x (k + 1) - ty (k + 1), v - x (k + 1)⟫) := by
                rw [hnorm_id (x k), hnorm_id (ty (k + 1)), hid2]; ring
          _ = τ_n / 2 * ‖v - x (k + 1)‖ ^ 2 := by
                rw [hlin_zero, add_zero, ← acgTau_succ L μ k]
      linarith [hsplit v, hsplit (x (k + 1)), hdiff]
  have hrem : 0 ≤ acgTau L μ j / 2 * ‖u - acgX g grad_g h L μ x₀ j‖ ^ 2 :=
    mul_nonneg (div_nonneg (acgTau_pos hL hμ j).le (by norm_num)) (sq_nonneg _)
  linarith [hquad j u]

/-- Every outer step of Algorithm `\ref{alg:restart}` implements a FLOrA step
(`\label{lem:restart_Gamma_eq}`, `\eqref{def:restart_corresp}`). -/
theorem isFloraStep_of_restartedAcgStep {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f μ_f lam σ : ℝ} {k : ℕ} {v_k w_k tv_k v_next w_next : H} {j : ℕ}
    (hh : IsClosedProperConvex h) (hf_sc : StrongConvexOn univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hLf_pos : 0 < L_f) (hμ_f : 0 ≤ μ_f) (hLf_ge : 2 * μ_f ≤ L_f) (hlam : 0 < lam)
    (hstep : IsRestartedAcgStep f grad_f h L_f μ_f lam σ k v_k w_k tv_k v_next w_next j) :
    let g := restartedAcgSubSmooth f lam tv_k
    let grad_g := restartedAcgSubGrad grad_f lam tv_k
    let L := L_f - μ_f
    let μ := μ_f + lam⁻¹
    IsFloraStep (TauCeti.erealCompositeObj f h) μ_f σ lam k v_k w_k tv_k
      (acgY g grad_g h L μ tv_k j) (acgX g grad_g h L μ tv_k j) w_next v_next
      (fun u ↦ (acgTheta g grad_g h L μ tv_k j u : EReal))
      (ENNReal.ofReal (acgACum L μ j)) 0 := by
  dsimp only
  obtain ⟨htv, ⟨hj, hstop⟩, hw_next, hv_next⟩ := hstep
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hL : 0 < L_f - μ_f := by linarith
  have hμ : 0 ≤ μ_f + lam⁻¹ := add_nonneg hμ_f (inv_nonneg.2 hlam.le)
  set g := restartedAcgSubSmooth f lam tv_k
  set grad_g := restartedAcgSubGrad grad_f lam tv_k
  set L := L_f - μ_f
  set μ := μ_f + lam⁻¹
  set A_j := acgACum L μ (m + 1)
  have hg_sc : StrongConvexOn univ μ g := strongConvexOn_restartedAcgSubSmooth tv_k hf_sc
  have hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g :=
    hasLipschitzGrad_restartedAcgSubSmooth tv_k hf_lip hlam.le
  have hA_pos : 0 < A_j := acgACum_succ_pos hL hμ m
  have hy_dom : h (acgY g grad_g h L μ tv_k (m + 1)) ≠ ⊤ := acgY_succ_dom hh hL hμ tv_k m
  rw [isFloraStep_iff]
  refine ⟨htv, ENNReal.ofReal_pos.2 hA_pos, TauCeti.erealCompositeObj_eq_top_iff.not.2 hy_dom,
    acgTheta_succ_isClosedProperStrongConvex g grad_g h hL hμ tv_k m, fun v ↦ ?_,
    ⟨EReal.coe_ne_top _, fun v ↦ ?_⟩, ?_, ?_, ?_⟩
  · rcases eq_or_ne (h v) ⊤ with hvt | hvt
    · rw [TauCeti.erealCompositeObj_def, hvt, EReal.coe_add_top,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · have hle := acgTheta_succ_le_of_params hh hL hμ hg_sc hg_lip tv_k m hvt
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot v) hvt,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hcomp_eq : TauCeti.compositeObj g h v =
          TauCeti.compositeObj f h v + (2 * lam)⁻¹ * ‖v - tv_k‖ ^ 2 := by
        simp only [TauCeti.compositeObj_def, g, restartedAcgSubSmooth_apply]; ring
      linarith
  · rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hA_pos.le, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hdiv := div_le_div_of_nonneg_right
      (acgX_isMin_agg_quad_of_params (g := g) (grad_g := grad_g) (h := h) hL hμ tv_k (m + 1) v)
      hA_pos.le
    have hA_ne : A_j ≠ 0 := hA_pos.ne'
    calc acgTheta g grad_g h L μ tv_k (m + 1) (acgX g grad_g h L μ tv_k (m + 1)) +
          A_j⁻¹ / 2 * ‖acgX g grad_g h L μ tv_k (m + 1) - tv_k‖ ^ 2
        = (A_j * acgTheta g grad_g h L μ tv_k (m + 1) (acgX g grad_g h L μ tv_k (m + 1)) +
            ‖acgX g grad_g h L μ tv_k (m + 1) - tv_k‖ ^ 2 / 2) / A_j := by
            field_simp [hA_ne]
      _ ≤ (A_j * acgTheta g grad_g h L μ tv_k (m + 1) v + ‖v - tv_k‖ ^ 2 / 2) / A_j := hdiv
      _ = acgTheta g grad_g h L μ tv_k (m + 1) v + A_j⁻¹ / 2 * ‖v - tv_k‖ ^ 2 := by
            field_simp [hA_ne]
  · rw [floraHatU_ofReal hA_pos, ← acgS_def, EReal.toReal_coe, mul_zero, add_zero,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _) hy_dom, EReal.toReal_coe]
    have hcomp_eq : TauCeti.compositeObj f h (acgY g grad_g h L μ tv_k (m + 1)) +
        (2 * lam)⁻¹ * ‖acgY g grad_g h L μ tv_k (m + 1) - tv_k‖ ^ 2 =
        TauCeti.compositeObj g h (acgY g grad_g h L μ tv_k (m + 1)) := by
      simp only [TauCeti.compositeObj_def, g, restartedAcgSubSmooth_apply]; ring
    rwa [hcomp_eq]
  · rw [hw_next]; exact erealCompositeObj_restartedAcgNextW_le_right f h w_k _
  · rw [hv_next, restartedAcgNextV_def, floraNextX_def, floraU_def, floraHatU_ofReal hA_pos,
      ← acgS_def]
    have hdiff : tv_k - acgX g grad_g h L μ tv_k (m + 1) =
        A_j • acgS g grad_g h L μ tv_k (m + 1) := by
      rw [acgS_def, smul_inv_smul₀ hA_pos.ne']
    have hu_eq : acgS g grad_g h L μ tv_k (m + 1) +
        lam⁻¹ • (tv_k - acgX g grad_g h L μ tv_k (m + 1)) =
        ((A_j + lam) / lam) • acgS g grad_g h L μ tv_k (m + 1) := by
      rw [hdiff, smul_smul]
      nth_rw 1 [← one_smul ℝ (acgS g grad_g h L μ tv_k (m + 1))]
      calc (1 : ℝ) • acgS g grad_g h L μ tv_k (m + 1) +
            (lam⁻¹ * A_j) • acgS g grad_g h L μ tv_k (m + 1)
          = (1 + lam⁻¹ * A_j) • acgS g grad_g h L μ tv_k (m + 1) := (add_smul _ _ _).symm
        _ = ((A_j + lam) / lam) • acgS g grad_g h L μ tv_k (m + 1) := by
            congr 1; field_simp [hlam.ne']; ring
    rw [hu_eq, smul_smul]

/-- Every finite `K`-step prefix of Algorithm `\ref{alg:restart}` implements a `K`-step FLOrA
prefix. -/
theorem isFloraPrefix_of_restartedAcgPrefix {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f μ_f lam σ : ℝ} {v w tv : ℕ → H} {j_inner : ℕ → ℕ} {K : ℕ}
    (hpref : IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv j_inner K) :
    let g := fun k ↦ restartedAcgSubSmooth f lam (tv k)
    let grad_g := fun k ↦ restartedAcgSubGrad grad_f lam (tv k)
    let L := L_f - μ_f
    let μ := μ_f + lam⁻¹
    IsFloraPrefix (TauCeti.erealCompositeObj f h) μ_f σ lam 0 0 v w tv
      (fun k ↦ match k with
        | 0 => w 0
        | m + 1 => acgY (g m) (grad_g m) h L μ (tv m) (j_inner m))
      (fun k ↦ match k with
        | 0 => v 0
        | m + 1 => acgX (g m) (grad_g m) h L μ (tv m) (j_inner m))
      (fun k u ↦ (acgTheta (g k) (grad_g k) h L μ (tv k) (j_inner k) u : EReal))
      (fun k ↦ ENNReal.ofReal (acgACum L μ (j_inner k))) K := by
  obtain ⟨hh, hf_sc, hf_lip, hLf_pos, hμ_f, hLf_ge, hlam, hσ_pos, hσ_lt, hw0, hv0, hsteps⟩ :=
    hpref
  rw [isFloraPrefix_iff]
  refine ⟨IsClosedProperStrongConvex.erealCompositeObj hμ_f hf_sc hf_lip.continuous hh,
    hσ_pos.le, hσ_lt.le, hlam, le_rfl, le_rfl, ?_, ?_, hv0.symm, fun k hk ↦ ?_⟩
  · have hpos : 0 < 1 + Real.sqrt (lam * μ_f) := by positivity
    positivity
  · rw [hv0]; exact TauCeti.erealCompositeObj_eq_top_iff.not.2 hw0
  · have h0 : (0 : ℝ) = 0 * (0 : ℝ) ^ k := by simp
    rw [← h0]
    exact isFloraStep_of_restartedAcgStep hh hf_sc hf_lip hLf_pos hμ_f hLf_ge hlam (hsteps k hk)

/-- Outer convergence rate of Restarted ACG: for every `1 ≤ k ≤ K` along a
`K`-step prefix, `φ(w_k) - φ(xStar) ≤ min (2 * ‖w_0 - xStar‖ ^ 2 / (lam * k ^ 2))
((‖w_0 - xStar‖ ^ 2 / (2 * lam)) * (1 + √(lam * μ_f) / 2) ^ (-2 * (k - 1)))`. -/
theorem restartedAcg_obj_gap_le_of_prefix {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f μ_f lam σ : ℝ} {v w tv : ℕ → H} {j_inner : ℕ → ℕ} {K k : ℕ}
    (hpref : IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv j_inner K)
    {xStar : H} (hxStar : ∀ u : H, TauCeti.erealCompositeObj f h xStar ≤
      TauCeti.erealCompositeObj f h u)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    TauCeti.compositeObj f h (w k) - TauCeti.compositeObj f h xStar ≤
      min (2 * ‖w 0 - xStar‖ ^ 2 / (lam * (k : ℝ) ^ 2))
        (‖w 0 - xStar‖ ^ 2 / (2 * lam) *
          ((1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * (k - 1)))⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfp := isFloraPrefix_of_restartedAcgPrefix hpref
  have hm_lt : m < K := Nat.lt_of_succ_le hkK
  have hgap := flora_obj_gap_le_of_prefix hfp hxStar hm_lt
  have hμ := hpref.2.2.2.2.1
  have hlam := hpref.2.2.2.2.2.2.1
  have hw0 := hpref.2.2.2.2.2.2.2.2.2.1
  have hv0 := hpref.2.2.2.2.2.2.2.2.2.2.1
  have hwk_top : h (w (m + 1)) ≠ ⊤ :=
    TauCeti.erealCompositeObj_eq_top_iff.not.1 (hfp.apply_y_ne_top hkK)
  have hxStar_top : h xStar ≠ ⊤ :=
    TauCeti.erealCompositeObj_eq_top_iff.not.1
      (ne_top_of_le_ne_top (TauCeti.erealCompositeObj_eq_top_iff.not.2 hw0) (hxStar (w 0)))
  have hreal_gap : (TauCeti.erealCompositeObj f h (w (m + 1))).toReal -
      (TauCeti.erealCompositeObj f h xStar).toReal =
      TauCeti.compositeObj f h (w (m + 1)) - TauCeti.compositeObj f h xStar := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hpref.1.ne_bot _) hwk_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hpref.1.ne_bot _) hxStar_top,
      EReal.toReal_coe, EReal.toReal_coe]
  rw [hreal_gap, hv0, zero_mul, zero_div, add_zero] at hgap
  have hquad : ‖w 0 - xStar‖ ^ 2 / (2 * floraBCum μ_f lam (m + 1)) ≤
      2 * ‖w 0 - xStar‖ ^ 2 / (lam * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have hq := floraBCum_ge_quad hμ hlam m
    have h2q : lam * ((m + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ 2 * floraBCum μ_f lam (m + 1) := by
      push_cast; linarith
    have hpos : 0 < lam * ((m + 1 : ℕ) : ℝ) ^ 2 / 2 := by positivity
    calc ‖w 0 - xStar‖ ^ 2 / (2 * floraBCum μ_f lam (m + 1))
        ≤ ‖w 0 - xStar‖ ^ 2 / (lam * ((m + 1 : ℕ) : ℝ) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hpos h2q
      _ = 2 * ‖w 0 - xStar‖ ^ 2 / (lam * ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hexp : ‖w 0 - xStar‖ ^ 2 / (2 * floraBCum μ_f lam (m + 1)) ≤
      ‖w 0 - xStar‖ ^ 2 / (2 * lam) *
        ((1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * m))⁻¹ := by
    have he := floraBCum_ge_exp hμ hlam m
    have hpow_pos : 0 < (1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * m) := by positivity
    have hpos : 0 < 2 * (lam * (1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * m)) := by positivity
    calc ‖w 0 - xStar‖ ^ 2 / (2 * floraBCum μ_f lam (m + 1))
        ≤ ‖w 0 - xStar‖ ^ 2 / (2 * (lam * (1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * m))) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hpos (by linarith)
      _ = ‖w 0 - xStar‖ ^ 2 / (2 * lam) *
            ((1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * m))⁻¹ := by ring
  rw [Nat.succ_sub_one]
  exact le_min (hgap.trans hquad) (hgap.trans hexp)

end RestartedAcgFlora

/-! ### 3. Inner complexity bound (`\label{prop:inner_to_outer}`, `\eqref{eq:bound}`) -/

section RestartedAcgInnerComplexity

/-- Printed (unrepaired) inner iteration bound from `\eqref{eq:bound}` containing the spurious
`1 / 2` factor in front of the radical in the logarithmic term. -/
def restartedAcgPrintedBound (L_f μ_f lam σ : ℝ) : ℕ :=
  1 + Nat.ceil (min (2 * Real.sqrt (10 * σ⁻¹ * lam * (L_f - μ_f)))
    ((1 / 4 + (1 / 2) * Real.sqrt (2 * lam * (L_f - μ_f) / (1 + lam * μ_f))) *
      Real.log (10 * σ⁻¹ * lam * (L_f - μ_f))))

/-- Definitional formula for `restartedAcgPrintedBound`. -/
theorem restartedAcgPrintedBound_def (L_f μ_f lam σ : ℝ) :
    restartedAcgPrintedBound L_f μ_f lam σ =
      1 + Nat.ceil (min (2 * Real.sqrt (10 * σ⁻¹ * lam * (L_f - μ_f)))
        ((1 / 4 + (1 / 2) * Real.sqrt (2 * lam * (L_f - μ_f) / (1 + lam * μ_f))) *
          Real.log (10 * σ⁻¹ * lam * (L_f - μ_f)))) := by rfl

/-- Repaired sharp inner iteration bound guaranteeing `restartedAcgInnerStop` whenever
`lam ≥ (L_f - μ_f)⁻¹`. -/
def restartedAcgInnerBound (L_f μ_f lam σ : ℝ) : ℕ :=
  1 + Nat.ceil (min (2 * Real.sqrt (10 * σ⁻¹ * lam * (L_f - μ_f)))
    ((1 / 4 + Real.sqrt (2 * lam * (L_f - μ_f) / (1 + lam * μ_f))) *
      Real.log (10 * σ⁻¹ * lam * (L_f - μ_f))))

/-- Definitional formula for `restartedAcgInnerBound`. -/
theorem restartedAcgInnerBound_def (L_f μ_f lam σ : ℝ) :
    restartedAcgInnerBound L_f μ_f lam σ =
      1 + Nat.ceil (min (2 * Real.sqrt (10 * σ⁻¹ * lam * (L_f - μ_f)))
        ((1 / 4 + Real.sqrt (2 * lam * (L_f - μ_f) / (1 + lam * μ_f))) *
          Real.log (10 * σ⁻¹ * lam * (L_f - μ_f)))) := by rfl

private lemma two_mul_div_two_add_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) := by
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 2 * x / (2 + x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt φ (x ^ 2 / ((1 + x) * (2 + x) ^ 2)) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h2 : 2 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa only [one_div] using ((hasDerivAt_id' x).const_add 1).log h1
    have hd2 : HasDerivAt (fun t ↦ 2 * t / (2 + t))
        ((2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x := by
      have hid := (hasDerivAt_id' x).const_mul 2
      rw [mul_one] at hid
      exact hid.div ((hasDerivAt_id' x).const_add 2) h2
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1, h2]; ring
  have hcont : ContinuousOn φ (Ici (0 : ℝ)) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Ici (0 : ℝ))) := fun x hx ↦
    (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Ici (0 : ℝ)), 0 ≤ deriv φ x := fun x hx ↦ by
    rw [(hderiv x (interior_subset hx)).deriv]
    have hx_nn : 0 ≤ x := interior_subset hx
    positivity
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hcont hdiff hnonneg
  have h0 : φ 0 ≤ φ u := hmono (mem_Ici.2 le_rfl) hu hu
  dsimp only [φ] at h0
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at h0
  linarith

private lemma five_mul_div_le_acgACum_of_ge_innerBound {L_f μ_f lam σ : ℝ}
    (hLf_pos : 0 < L_f) (hμ_f : 0 ≤ μ_f) (hLf_ge : 2 * μ_f ≤ L_f)
    (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1)
    {j : ℕ} (hj : restartedAcgInnerBound L_f μ_f lam σ ≤ j) :
    5 * lam / σ ≤ acgACum (L_f - μ_f) (μ_f + lam⁻¹) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
    rw [restartedAcgInnerBound_def] at hj
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) ((Nat.le_add_right 1 _).trans hj)))
  set L := L_f - μ_f
  set μ := μ_f + lam⁻¹
  have hL : 0 < L := by dsimp only [L]; linarith
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hL) hlam_ge
  have hμ : 0 < μ := add_pos_of_nonneg_of_pos hμ_f (inv_pos.2 hlam)
  have hlamL : 1 ≤ lam * L := by
    calc (1 : ℝ) = L⁻¹ * L := (inv_mul_cancel₀ hL.ne').symm
      _ ≤ lam * L := mul_le_mul_of_nonneg_right hlam_ge hL.le
  have hM_gt_one : 1 < 10 * σ⁻¹ * lam * L := by
    have hσinv : 1 < σ⁻¹ := one_lt_inv₀ hσ_pos |>.2 hσ_lt
    nlinarith
  have hm_ge : min (2 * Real.sqrt (10 * σ⁻¹ * lam * L))
      ((1 / 4 + Real.sqrt (2 * lam * L / (1 + lam * μ_f))) *
        Real.log (10 * σ⁻¹ * lam * L)) ≤ (m : ℝ) := by
    rw [restartedAcgInnerBound_def] at hj
    have hj' : 1 + ⌈min (2 * Real.sqrt (10 * σ⁻¹ * lam * L))
        ((1 / 4 + Real.sqrt (2 * lam * L / (1 + lam * μ_f))) *
          Real.log (10 * σ⁻¹ * lam * L))⌉₊ ≤ 1 + m := by
      dsimp only [L] at hj ⊢; rw [Nat.succ_eq_add_one, add_comm m 1] at hj; exact hj
    exact Nat.ceil_le.1 (Nat.le_of_add_le_add_left hj')
  have h5_le_pow_or :
      5 * lam / σ ≤
        (2 * L)⁻¹ * max (((m : ℝ) + 1) ^ 2 / 4) ((1 + Real.sqrt (μ / (2 * L)) / 2) ^ (2 * m)) := by
    rcases min_le_iff.1 hm_ge with hq | he
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      have hsq : 4 * (10 * σ⁻¹ * lam * L) ≤ (m : ℝ) ^ 2 := by
        have h1 : (2 * Real.sqrt (10 * σ⁻¹ * lam * L)) ^ 2 ≤ (m : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
        linarith
      have hm1 : 40 * σ⁻¹ * lam * L ≤ ((m : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ m by positivity]
      calc 5 * lam / σ = (2 * L)⁻¹ * ((40 * σ⁻¹ * lam * L) / 4) := by
            field_simp [hL.ne', hσ_pos.ne']; ring
        _ ≤ (2 * L)⁻¹ * (((m : ℝ) + 1) ^ 2 / 4) := by
            gcongr
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      set u := Real.sqrt (μ / (2 * L)) / 2
      have hu_pos : 0 < u := div_pos (Real.sqrt_pos.2 (div_pos hμ (by positivity))) (by norm_num)
      have h2u_eq : (2 * u)⁻¹ = Real.sqrt (2 * lam * L / (1 + lam * μ_f)) := by
        have hsq : ((2 * u)⁻¹) ^ 2 = 2 * lam * L / (1 + lam * μ_f) := by
          dsimp only [u]
          rw [mul_div_cancel₀ _ (by norm_num), inv_pow, Real.sq_sqrt (by positivity)]
          dsimp only [μ]; field_simp [hlam.ne', hL.ne']; ring
        rw [← Real.sqrt_sq (inv_nonneg.2 (by positivity : 0 ≤ 2 * u)), hsq]
      have hcoeff_eq : (2 + u) / (4 * u) = 1 / 4 + Real.sqrt (2 * lam * L / (1 + lam * μ_f)) := by
        rw [← h2u_eq]; field_simp [hu_pos.ne']; ring
      have hlog_le : Real.log (10 * σ⁻¹ * lam * L) ≤ Real.log ((1 + u) ^ (2 * m)) := by
        have hc_pos : 0 < (2 + u) / (4 * u) := by positivity
        have h1 : Real.log (10 * σ⁻¹ * lam * L) ≤ 2 * (m : ℝ) * (2 * u / (2 + u)) := by
          rw [← hcoeff_eq] at he
          calc Real.log (10 * σ⁻¹ * lam * L)
              ≤ (m : ℝ) * (4 * u / (2 + u)) := by
                have hm' := mul_le_mul_of_nonneg_right he (show 0 ≤ 4 * u / (2 + u) by positivity)
                calc Real.log (10 * σ⁻¹ * lam * L)
                    = ((2 + u) / (4 * u) * Real.log (10 * σ⁻¹ * lam * L)) * (4 * u / (2 + u)) := by
                      field_simp [hu_pos.ne', (by positivity : 2 + u ≠ 0)]
                  _ ≤ (m : ℝ) * (4 * u / (2 + u)) := hm'
            _ = 2 * (m : ℝ) * (2 * u / (2 + u)) := by ring
        calc Real.log (10 * σ⁻¹ * lam * L)
            ≤ 2 * (m : ℝ) * (2 * u / (2 + u)) := h1
          _ ≤ 2 * (m : ℝ) * Real.log (1 + u) :=
              mul_le_mul_of_nonneg_left (two_mul_div_two_add_le_log_one_add hu_pos.le)
                (by positivity)
          _ = Real.log ((1 + u) ^ (2 * m)) := by
              rw [Real.log_pow, Nat.cast_mul]; ring_nf
      have hM_le : 10 * σ⁻¹ * lam * L ≤ (1 + u) ^ (2 * m) :=
        (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog_le
      calc 5 * lam / σ = (2 * L)⁻¹ * (10 * σ⁻¹ * lam * L) := by
            field_simp [hL.ne', hσ_pos.ne']; ring
        _ ≤ (2 * L)⁻¹ * (1 + u) ^ (2 * m) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
  exact h5_le_pow_or.trans (acgACum_ge_max hL hμ.le m)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sharp inner complexity theorem (`\label{prop:inner_to_outer}`, repaired): when
`lam ≥ (L_f - μ_f)⁻¹` and `0 < σ < 1`, running `j ≥ restartedAcgInnerBound L_f μ_f lam σ`
iterations of Algorithm `\ref{alg:ACG}` on `\eqref{eq:setup}` guarantees the inner stopping
criterion `\eqref{ineq:lora_restart_acg}`. -/
theorem restartedAcg_innerStop_of_ge_innerBound {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f μ_f lam σ : ℝ} {tv : H} {j : ℕ}
    (hh : IsClosedProperConvex h) (hLf_pos : 0 < L_f) (hμ_f : 0 ≤ μ_f)
    (hLf_ge : 2 * μ_f ≤ L_f) (hf_sc : StrongConvexOn univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam)
    (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (htv : h tv ≠ ⊤)
    (hj : restartedAcgInnerBound L_f μ_f lam σ ≤ j) :
    restartedAcgInnerStop f grad_f h L_f μ_f lam σ tv j := by
  set L := L_f - μ_f
  set μ := μ_f + lam⁻¹
  have hL : 0 < L := by dsimp only [L]; linarith
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hL) hlam_ge
  have hμ : 0 < μ := add_pos_of_nonneg_of_pos hμ_f (inv_pos.2 hlam)
  have hj1 : 1 ≤ j := le_trans (by rw [restartedAcgInnerBound]; omega) hj
  have h5_le : 5 * lam / σ ≤ acgACum L μ j :=
    five_mul_div_le_acgACum_of_ge_innerBound hLf_pos hμ_f hLf_ge hlam_ge hσ_pos hσ_lt hj
  have h3_le : 3 / μ ≤ acgACum L μ j := by
    have hlam_le_μ : lam⁻¹ ≤ μ := by dsimp only [μ]; linarith
    have h3_lam : 3 / μ ≤ 3 * lam := by
      calc 3 / μ ≤ 3 / lam⁻¹ := div_le_div_of_nonneg_left (by norm_num) (inv_pos.2 hlam) hlam_le_μ
        _ = 3 * lam := by rw [div_inv_eq_mul]
    have h3_5 : 3 * lam ≤ 5 * lam / σ := by
      calc 3 * lam ≤ 5 * lam := by linarith
        _ ≤ 5 * lam / σ := (le_div_iff₀ hσ_pos).2 (by nlinarith)
    exact h3_lam.trans (h3_5.trans h5_le)
  set g := restartedAcgSubSmooth f lam tv
  set grad_g := restartedAcgSubGrad grad_f lam tv
  have hg_sc : StrongConvexOn univ μ g := strongConvexOn_restartedAcgSubSmooth tv hf_sc
  have hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g :=
    hasLipschitzGrad_restartedAcgSubSmooth tv hf_lip hlam.le
  have hs_bound := acgS_norm_le hh hL hμ hg_sc hg_lip htv hj1 h3_le
  have hgap_bound := acg_psi_sub_aggTheta_at_x_le hh hL hμ hg_sc hg_lip htv hj1 h3_le
  set A_j := acgACum L μ j
  set y_j := acgY g grad_g h L μ tv j
  set x_j := acgX g grad_g h L μ tv j
  set s_j := acgS g grad_g h L μ tv j
  have hA_pos : 0 < A_j := acgACum_pos_of_pos hL hμ.le hj1
  have h5_inv : 5 / σ ≤ A_j * lam⁻¹ := by
    have h := mul_le_mul_of_nonneg_right h5_le (inv_pos.2 hlam).le
    rwa [div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ hlam.ne', mul_one] at h
  have hA_lam_sub_pos : 0 < A_j * lam⁻¹ - 2 := by
    have : 5 < 5 / σ := lt_div_iff₀ hσ_pos |>.2 (by nlinarith)
    linarith
  have hs_sq_le : ‖lam • s_j‖ ^ 2 ≤ (9 / 100) * σ ^ 2 * ‖y_j - tv‖ ^ 2 := by
    have hnorm : ‖lam • s_j‖ ≤ (3 / 10) * σ * ‖y_j - tv‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      have hlam_div_A : lam / A_j ≤ σ / 5 := by
        rw [div_le_div_iff₀ hA_pos (by norm_num)]
        have h1 := mul_le_mul_of_nonneg_right h5_le hσ_pos.le
        rw [div_mul_cancel₀ _ hσ_pos.ne'] at h1
        linarith
      calc lam * ‖s_j‖ ≤ lam * (3 * ‖y_j - tv‖ / (2 * A_j)) :=
            mul_le_mul_of_nonneg_left hs_bound hlam.le
        _ = (3 / 2) * (lam / A_j) * ‖y_j - tv‖ := by ring
        _ ≤ (3 / 2) * (σ / 5) * ‖y_j - tv‖ := by gcongr
        _ = (3 / 10) * σ * ‖y_j - tv‖ := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith [show ((3 / 10 : ℝ) * σ * ‖y_j - tv‖) ^ 2 = (9 / 100) * σ ^ 2 * ‖y_j - tv‖ ^ 2 by
      ring]
  have hgap_coeff : 2 * lam * (μ / (μ * A_j - 2)) ≤ (2 / 3) * σ := by
    have hμA_pos : 0 < μ * A_j - 2 := by
      have hlam_le_μ : lam⁻¹ ≤ μ := by dsimp only [μ]; linarith
      nlinarith [mul_le_mul_of_nonneg_right hlam_le_μ hA_pos.le]
    have hmono_mu : μ / (μ * A_j - 2) ≤ lam⁻¹ / (A_j * lam⁻¹ - 2) := by
      rw [div_le_div_iff₀ hμA_pos hA_lam_sub_pos]
      have hlam_le_μ : lam⁻¹ ≤ μ := by dsimp only [μ]; linarith
      nlinarith
    have h3_sig : 3 / σ ≤ A_j * lam⁻¹ - 2 := by
      have h2_sig : 2 ≤ 2 / σ := (le_div_iff₀ hσ_pos).2 (by nlinarith)
      linarith [show (5 : ℝ) / σ - 2 / σ = 3 / σ by ring]
    calc 2 * lam * (μ / (μ * A_j - 2))
        ≤ 2 * lam * (lam⁻¹ / (A_j * lam⁻¹ - 2)) :=
          mul_le_mul_of_nonneg_left hmono_mu (by positivity)
      _ = 2 / (A_j * lam⁻¹ - 2) := by field_simp [hlam.ne']
      _ ≤ 2 / (3 / σ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h3_sig
      _ = (2 / 3) * σ := by field_simp [hσ_pos.ne']
  have h2_gap_le : 2 * lam * (TauCeti.compositeObj g h y_j - acgTheta g grad_g h L μ tv j x_j) ≤
      (2 / 3) * σ * ‖y_j - tv‖ ^ 2 := by
    calc 2 * lam * (TauCeti.compositeObj g h y_j - acgTheta g grad_g h L μ tv j x_j)
        ≤ 2 * lam * (μ / (μ * A_j - 2) * ‖y_j - tv‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgap_bound (by positivity)
      _ = (2 * lam * (μ / (μ * A_j - 2))) * ‖y_j - tv‖ ^ 2 := by ring
      _ ≤ (2 / 3) * σ * ‖y_j - tv‖ ^ 2 := by gcongr
  have hσ_sq : σ ^ 2 ≤ σ := by nlinarith
  refine ⟨hj1, ?_⟩
  calc ‖lam • s_j‖ ^ 2 +
        2 * lam * (TauCeti.compositeObj g h y_j - acgTheta g grad_g h L μ tv j x_j)
      ≤ (9 / 100) * σ ^ 2 * ‖y_j - tv‖ ^ 2 + (2 / 3) * σ * ‖y_j - tv‖ ^ 2 :=
        add_le_add hs_sq_le h2_gap_le
    _ ≤ ((9 / 100) * σ + (2 / 3) * σ) * ‖y_j - tv‖ ^ 2 := by
        nlinarith [sq_nonneg ‖y_j - tv‖]
    _ ≤ σ * ‖y_j - tv‖ ^ 2 := by nlinarith [sq_nonneg ‖y_j - tv‖]

end RestartedAcgInnerComplexity

end Papers.arxiv_2602_17878

end
