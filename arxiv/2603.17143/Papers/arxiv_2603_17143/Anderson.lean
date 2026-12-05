module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Irina Tezaur, "On the
   role of relaxation and acceleration in the non-overlapping Schwarz alternating method for
   coupling", arXiv:2603.17143 (v1), https://arxiv.org/abs/2603.17143. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.DifferenceCoordinates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2603_17143.Aitken

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Anderson Acceleration, Type-II Multi-Secant Operators, and Memory Adaptation

This module formalizes Anderson-accelerated Schwarz fixed-point iterations, their scalar
coincidence and multidimensional divergence relative to Aitken acceleration, the unconstrained
residual-difference reformulation and Type-II Broyden multi-secant inverse-Jacobian operator, and
on-the-fly relative-error memory adaptation in Giulia Sambataro and Irina Tezaur, *On the role of
relaxation and acceleration in the non-overlapping Schwarz alternating method for coupling*
(`arXiv:2603.17143v1`), proved under standard Lean axioms.

## Main declarations

- **Section 2.4.3**: `Papers.«arxiv-2603.17143».chronologicalWindow`,
  `Papers.«arxiv-2603.17143».formNorm_euclidCoordForm_chronologicalResidual_sq`,
  `Papers.«arxiv-2603.17143».chronological_anderson_update_eq_andersonStep`,
  `Papers.«arxiv-2603.17143».alg4_chronological_iff_isAndersonTrajectory`.
- **Section 2.4.4**: `Papers.«arxiv-2603.17143».andersonStep_real_fin_two_eq_aitkenStep`,
  `Papers.«arxiv-2603.17143».exists_andersonStep_fin_two_ne_aitkenStep_plane`,
  `Papers.«arxiv-2603.17143».isAndersonDiffMinimizer_andersonResidual_iff`,
  `Papers.«arxiv-2603.17143».andersonDiffGram`, `Papers.«arxiv-2603.17143».posDef_andersonDiffGram`,
  `Papers.«arxiv-2603.17143».andersonMultiSecantOp`,
  `Papers.«arxiv-2603.17143».andersonMultiSecantOp_apply_diff`,
  `Papers.«arxiv-2603.17143».sub_andersonMultiSecantOp_eq_andersonStep`.
- **Section 2.4.6**: `Papers.«arxiv-2603.17143».andersonAdaptiveMemory`,
  `Papers.«arxiv-2603.17143».andersonAdaptiveMemory_mAnd_one`,
  `Papers.«arxiv-2603.17143».IsAdaptiveAndersonTrajectory`,
  `Papers.«arxiv-2603.17143».exists_isAdaptiveAndersonTrajectory`.

## Source correspondence

- Section 2.4.3 (`\label{sec:anderson}`, `Algorithm 4` `\label{alg:DN_anderson}`,
  `\eqref{eq:anderson_constrained}`, `\eqref{eq:anderson_update}`): `chronologicalWindow`,
  `chronologicalWindow_eq_andersonWindow_rev`, `andersonWindow_eq_chronologicalWindow_rev`,
  `formNorm_euclidCoordForm_chronologicalResidual_sq`,
  `chronological_anderson_update_eq_andersonStep`, `alg4_chronological_iff_isAndersonTrajectory`.
- Section 2.4.4 (`\label{sec:aitken_anderson_compare}`, `\eqref{eq:fake_fixed_point_anderson}`,
  `\eqref{eq:anderson_unconstrained}`, `\eqref{eq:multi-secant}`):
  `andersonStep_chronological_fin_two_one`, `andersonStep_real_fin_two_eq_aitkenStep`,
  `andersonStep_real_fin_two_rev_eq_aitkenStep`, `exists_andersonStep_fin_two_ne_aitkenStep_plane`,
  `affineComb_andersonResidual_diffToWeight`, `isAndersonDiffMinimizer_andersonResidual_iff`,
  `isAndersonMinimizer_andersonResidual_iff_exists_diff`, `andersonDiffGram`,
  `posDef_andersonDiffGram`, `andersonMultiSecantOp`, `andersonMultiSecantOp_apply_diff`,
  `sub_andersonMultiSecantOp_eq_andersonStep`, `andersonMultiSecantOp_zero`,
  `sub_andersonMultiSecantOp_zero_eq_krasnoselskiiAvg`, `aitkenStep_eq_sub_scalar_id`.
- Section 2.4.6 & 3.1.3 (`\label{sec:anderson_memory}`,
  `\eqref{eq:anderson_with_memory_criterion}`): `andersonAdaptiveMemory`,
  `andersonAdaptiveMemory_le_mAnd`, `andersonAdaptiveMemory_of_le_two`,
  `andersonAdaptiveMemory_of_trigger`, `andersonAdaptiveMemory_eq_min_of_mAnd_le_mBar`,
  `andersonAdaptiveMemory_mAnd_one`, `IsAdaptiveAndersonTrajectory`,
  `exists_isAdaptiveAndersonTrajectory`.
-/

public section

namespace Papers.arxiv_2603_17143

/-! ### Chronological history windows, coordinate least squares, and Algorithm 4 -/

section Algorithm4Chronological

/-- Chronological sliding history window $(u_{k - \min(k, m)}, \dots, u_k)$ at iteration $k$. -/
def chronologicalWindow {X : Type*} (u : ℕ → X) (m k : ℕ) (j : Fin (min k m + 1)) : X :=
  u (k - min k m + j.1)
theorem chronologicalWindow_def {X : Type*} (u : ℕ → X) (m k : ℕ) :
    chronologicalWindow u m k = fun j : Fin (min k m + 1) ↦ u (k - min k m + j.1) := by rfl
@[simp, grind =] theorem chronologicalWindow_apply {X : Type*} (u : ℕ → X) (m k : ℕ)
    (j : Fin (min k m + 1)) : chronologicalWindow u m k j = u (k - min k m + j.1) := by rfl

/-- Order-reversal bridge from `chronologicalWindow` to `andersonWindow`. -/
theorem chronologicalWindow_eq_andersonWindow_rev {X : Type*} (u : ℕ → X) (m k : ℕ)
    (j : Fin (min k m + 1)) : chronologicalWindow u m k j = andersonWindow u m k j.rev := by
  rw [chronologicalWindow_apply, andersonWindow_apply]
  have hj := Fin.add_rev_cast j; have hmin := Nat.min_le_left k m; exact congrArg u (by omega)

/-- Order-reversal bridge from `andersonWindow` to `chronologicalWindow`. -/
theorem andersonWindow_eq_chronologicalWindow_rev {X : Type*} (u : ℕ → X) (m k : ℕ)
    (j : Fin (min k m + 1)) : andersonWindow u m k j = chronologicalWindow u m k j.rev := by
  rw [chronologicalWindow_eq_andersonWindow_rev, Fin.rev_rev]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem isAffineWeight_comp_rev {n : ℕ} (α : Fin (n + 1) → ℝ) :
    IsAffineWeight (fun j ↦ α j.rev) ↔ IsAffineWeight α := by
  rw [isAffineWeight_iff, isAffineWeight_iff,
    show (∑ j : Fin (n + 1), α j.rev) = ∑ j : Fin (n + 1), α j by
      simpa only [Fin.revPerm_apply] using Equiv.sum_comp Fin.revPerm α]

private theorem affineComb_comp_rev {n : ℕ} (w : Fin (n + 1) → E) (α : Fin (n + 1) → ℝ) :
    affineComb (fun j ↦ w j.rev) (fun j ↦ α j.rev) = affineComb w α := by
  simpa only [affineComb_def, Fin.revPerm_apply] using
    Equiv.sum_comp Fin.revPerm (fun j ↦ α j • w j)

private theorem isAndersonMinimizer_of_comp_rev (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {n : ℕ}
    {w : Fin (n + 1) → E} {α : Fin (n + 1) → ℝ}
    (h : IsAndersonMinimizer B (fun j ↦ w j.rev) (fun j ↦ α j.rev)) :
    IsAndersonMinimizer B w α := by
  rw [isAndersonMinimizer_iff] at h ⊢; refine ⟨(isAffineWeight_comp_rev α).mp h.1, fun α' hα' ↦ ?_⟩
  have hle := h.2 (fun j ↦ α' j.rev) ((isAffineWeight_comp_rev α').mpr hα')
  rwa [affineComb_comp_rev, affineComb_comp_rev] at hle

private theorem isAndersonMinimizer_comp_rev (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {n : ℕ}
    (w : Fin (n + 1) → E) (α : Fin (n + 1) → ℝ) :
    IsAndersonMinimizer B (fun j ↦ w j.rev) (fun j ↦ α j.rev) ↔ IsAndersonMinimizer B w α := by
  refine ⟨isAndersonMinimizer_of_comp_rev B, fun h ↦ isAndersonMinimizer_of_comp_rev B ?_⟩
  have hw : (fun j : Fin (n + 1) ↦ w j.rev.rev) = w := funext fun j ↦ congrArg w (Fin.rev_rev j)
  have hα : (fun j : Fin (n + 1) ↦ α j.rev.rev) = α := funext fun j ↦ congrArg α (Fin.rev_rev j)
  rwa [hw, hα]

/-- Squared Euclidean norm of the chronological residual combination equals
$\sum_i (\mathbf{F}_k \boldsymbol{\alpha})_i^2$. -/
theorem formNorm_euclidCoordForm_chronologicalResidual_sq {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (T : E → E) (g : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) :
    formNorm (euclidCoordForm b)
        (affineComb (fun j ↦ andersonResidual T (chronologicalWindow g m k j)) α) ^ 2 =
      ∑ i : ι, ((residualCoordMatrix b
        (fun j ↦ andersonResidual T (chronologicalWindow g m k j))).mulVec α i) ^ 2 := by
  rw [formNorm_euclidCoordForm_sq, equivFun_affineComb_eq_mulVec]

/-- The chronological relaxed Anderson update equals `andersonStep` on `andersonWindow` with
reversed weights `fun j ↦ αChrono j.rev`. -/
theorem chronological_anderson_update_eq_andersonStep (T : E → E) (g : ℕ → E) (m k : ℕ)
    (αChrono : Fin (min k m + 1) → ℝ) (ρ : ℝ) :
    (1 - ρ) • (∑ j : Fin (min k m + 1), αChrono j • g (k - min k m + j.1)) +
        ρ • (∑ j : Fin (min k m + 1), αChrono j • T (g (k - min k m + j.1))) =
      andersonStep T (andersonWindow g m k) (fun j ↦ αChrono j.rev) ρ := by
  rw [andersonStep_def, add_comm]
  have hsum (F : E → E) : (∑ j : Fin (min k m + 1), αChrono j • F (g (k - min k m + j.1))) =
      ∑ j : Fin (min k m + 1), αChrono j.rev • F (andersonWindow g m k j) := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.revPerm_apply, ← chronologicalWindow_apply g m k j.rev,
      ← andersonWindow_eq_chronologicalWindow_rev]
  rw [hsum T, hsum (fun x ↦ x)]

/-- Trajectory equivalence between the chronological Anderson-accelerated Schwarz recurrence and
`IsAndersonTrajectory` with reversed step weights. -/
theorem alg4_chronological_iff_isAndersonTrajectory (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E → E) (m : ℕ)
    (ρ : ℝ) (g : ℕ → E) (αChrono : ∀ k : ℕ, Fin (min k m + 1) → ℝ) :
    (g 1 = T (g 0) ∧ ∀ k : ℕ, 1 ≤ k →
      IsAndersonMinimizer B
        (fun j ↦ andersonResidual T (chronologicalWindow g m k j)) (αChrono k) ∧
      g (k + 1) = (1 - ρ) • (∑ j : Fin (min k m + 1), αChrono k j • g (k - min k m + j.1)) +
        ρ • (∑ j : Fin (min k m + 1), αChrono k j • T (g (k - min k m + j.1)))) ↔
      IsAndersonTrajectory B T m (fun _ ↦ ρ) g (fun k j ↦ αChrono k j.rev) := by
  rw [isAndersonTrajectory_iff]
  refine and_congr_right' (forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
  have hw : (fun j ↦ andersonResidual T (andersonWindow g m k j)) =
      (fun j ↦ andersonResidual T (chronologicalWindow g m k j.rev)) :=
    funext fun j ↦ congrArg (andersonResidual T) (andersonWindow_eq_chronologicalWindow_rev g m k j)
  rw [hw, isAndersonMinimizer_comp_rev B
    (fun j ↦ andersonResidual T (chronologicalWindow g m k j)) (αChrono k),
    chronological_anderson_update_eq_andersonStep]

end Algorithm4Chronological

/-! ### Scalar coincidence and planar divergence between Anderson and Aitken acceleration -/

section AitkenComparison

/-- Unrelaxed ($\rho = 1$) depth-$1$ chronological Anderson update $\alpha_0 T(g_{\mathrm{prev}}) +
\alpha_1 T(g_{\mathrm{curr}})$. -/
theorem andersonStep_chronological_fin_two_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (gPrev gCurr : E) (α₀ α₁ : ℝ) :
    andersonStep T ![gPrev, gCurr] ![α₀, α₁] 1 = α₀ • T gPrev + α₁ • T gCurr := by
  rw [andersonStep_one, Fin.sum_univ_two]; rfl

private theorem eq_of_isAndersonMinimizer_real_fin_two {fPrev fCurr : ℝ} (hres : fCurr ≠ fPrev)
    {α : Fin 2 → ℝ} (hα : IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![fPrev, fCurr] α) :
    α = ![fCurr / (fCurr - fPrev), -fPrev / (fCurr - fPrev)] := by
  have hd : fCurr - fPrev ≠ 0 := sub_ne_zero.mpr hres
  set αStar : Fin 2 → ℝ := ![fCurr / (fCurr - fPrev), -fPrev / (fCurr - fPrev)]
  have hStar_wt : IsAffineWeight αStar := by
    rw [isAffineWeight_iff, Fin.sum_univ_two]
    dsimp only [αStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hd]; ring
  have hStar_comb : affineComb ![fPrev, fCurr] αStar = 0 := by
    rw [affineComb_def, Fin.sum_univ_two]
    dsimp only [αStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [smul_eq_mul]; field_simp [hd]; ring
  have hle := hα.formNorm_le hStar_wt; rw [hStar_comb, formNorm_zero] at hle
  have hcomb0 : affineComb ![fPrev, fCurr] α = 0 :=
    (formNorm_eq_zero_iff isInnerProductForm_mul_real).mp (le_antisymm hle (formNorm_nonneg _ _))
  have hsum : α 0 + α 1 = 1 := by simpa [isAffineWeight_iff, Fin.sum_univ_two] using hα.1
  rw [affineComb_def, Fin.sum_univ_two] at hcomb0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul] at hcomb0
  have h1_eq : α 1 = -fPrev / (fCurr - fPrev) := (eq_div_iff hd).mpr <| by
    calc α 1 * (fCurr - fPrev) = (α 0 * fPrev + α 1 * fCurr) - (α 0 + α 1) * fPrev := by ring
      _ = -fPrev := by rw [hcomb0, hsum]; ring
  have h0_eq : α 0 = fCurr / (fCurr - fPrev) := by
    rw [show α 0 = 1 - α 1 by linarith, h1_eq]; field_simp [hd]; ring
  ext j; fin_cases j; exacts [h0_eq, h1_eq]

/-- On $\mathbb{R}$, whenever consecutive fixed-point residuals differ, depth-$1$ chronological
Anderson acceleration coincides with `aitkenStep` for every damping $\rho \in \mathbb{R}$. -/
theorem andersonStep_real_fin_two_eq_aitkenStep (T : ℝ → ℝ) {gPrev gCurr : ℝ} (ρ : ℝ)
    {α : Fin 2 → ℝ} (hres : andersonResidual T gCurr ≠ andersonResidual T gPrev)
    (hα : IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      ![andersonResidual T gPrev, andersonResidual T gCurr] α) :
    andersonStep T ![gPrev, gCurr] α ρ = aitkenStep T gPrev gCurr := by
  have hd : andersonResidual T gCurr - andersonResidual T gPrev ≠ 0 := sub_ne_zero.mpr hres
  rw [eq_of_isAndersonMinimizer_real_fin_two hres hα, andersonStep_eq_add_smul_residual,
    aitkenStep_real_eq_secant T hres, affineComb_def, affineComb_def, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  field_simp [hd]; ring

/-- Reverse-chronological (`andersonWindow`) scalar equivalence: on $(g_{\mathrm{curr}},
g_{\mathrm{prev}})$, depth-$1$ `andersonStep` equals `aitkenStep T gPrev gCurr` for all $\rho$. -/
theorem andersonStep_real_fin_two_rev_eq_aitkenStep (T : ℝ → ℝ) {gPrev gCurr : ℝ} (ρ : ℝ)
    {α : Fin 2 → ℝ} (hres : andersonResidual T gCurr ≠ andersonResidual T gPrev)
    (hα : IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      ![andersonResidual T gCurr, andersonResidual T gPrev] α) :
    andersonStep T ![gCurr, gPrev] α ρ = aitkenStep T gPrev gCurr := by
  have hw : (![andersonResidual T gCurr, andersonResidual T gPrev] : Fin 2 → ℝ) =
      fun j ↦ ![andersonResidual T gPrev, andersonResidual T gCurr] j.rev := by
    ext j; fin_cases j <;> rfl
  have hα_id : (fun j : Fin 2 ↦ α j.rev.rev) = α := funext fun j ↦ congrArg α (Fin.rev_rev j)
  have hα_rev : IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      ![andersonResidual T gPrev, andersonResidual T gCurr] (fun j ↦ α j.rev) := by
    refine isAndersonMinimizer_of_comp_rev (LinearMap.mul ℝ ℝ) ?_; rwa [← hw, hα_id]
  have hstep : andersonStep T ![gCurr, gPrev] α ρ =
      andersonStep T ![gPrev, gCurr] (fun j ↦ α j.rev) ρ := by
    rw [andersonStep_def, andersonStep_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 : (0 : Fin 2).rev = 1 := rfl; have h1 : (1 : Fin 2).rev = 0 := rfl
    rw [h0, h1, add_comm (α 1 • T gPrev), add_comm (α 1 • gPrev)]
  rw [hstep]; exact andersonStep_real_fin_two_eq_aitkenStep T ρ hres hα_rev

/-- Genuine planar divergence witness on `EuclideanSpace ℝ (Fin 2)`: there exist a contractive
continuous linear operator $T$, iterates $g_{\mathrm{prev}}, g_{\mathrm{curr}}$ with distinct
residuals, and a unique depth-$1$ `IsAndersonMinimizer` $\alpha$ under `innerₗ` such that
unrelaxed depth-$1$ `andersonStep` differs from `aitkenStep`. -/
theorem exists_andersonStep_fin_two_ne_aitkenStep_plane :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (gPrev gCurr : EuclideanSpace ℝ (Fin 2)) (α : Fin 2 → ℝ),
      andersonResidual T gCurr ≠ andersonResidual T gPrev ∧
      IsAndersonMinimizer (innerₗ (EuclideanSpace ℝ (Fin 2)))
        ![andersonResidual T gPrev, andersonResidual T gCurr] α ∧
      (∀ α' : Fin 2 → ℝ, IsAndersonMinimizer (innerₗ (EuclideanSpace ℝ (Fin 2)))
        ![andersonResidual T gPrev, andersonResidual T gCurr] α' → α' = α) ∧
      andersonStep T ![gPrev, gCurr] α 1 ≠ aitkenStep T gPrev gCurr := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let T := (1 / 2 : ℝ) • p₀.smulRight e₀ - (1 / 2 : ℝ) • p₁.smulRight e₁
  let gPrev := (2 : ℝ) • e₀; let gCurr := (2 : ℝ) • e₁; let α : Fin 2 → ℝ := ![9 / 10, 1 / 10]
  have hp₀e₀ : p₀ e₀ = 1 := by simp [p₀, e₀]
  have hp₀e₁ : p₀ e₁ = 0 := by simp [p₀, e₁]
  have hp₁e₀ : p₁ e₀ = 0 := by simp [p₁, e₀]
  have hp₁e₁ : p₁ e₁ = 1 := by simp [p₁, e₁]
  have hTgPrev : T gPrev = e₀ := by simp [T, gPrev, hp₀e₀, hp₁e₀, smul_smul]
  have hTgCurr : T gCurr = -e₁ := by simp [T, gCurr, hp₀e₁, hp₁e₁, smul_smul]
  have hfPrev : andersonResidual T gPrev = (-1 : ℝ) • e₀ := by
    rw [andersonResidual_apply, hTgPrev, show e₀ - gPrev = (1 - 2 : ℝ) • e₀ by
      dsimp only [gPrev]; rw [sub_smul, one_smul]]; norm_num
  have hfCurr : andersonResidual T gCurr = (-3 : ℝ) • e₁ := by
    rw [andersonResidual_apply, hTgCurr, show -e₁ - gCurr = (-1 - 2 : ℝ) • e₁ by
      dsimp only [gCurr]; rw [← neg_one_smul ℝ e₁, ← sub_smul]]; norm_num
  have hres : andersonResidual T gCurr ≠ andersonResidual T gPrev := fun heq ↦ by
    have h0 : p₀ (andersonResidual T gCurr - andersonResidual T gPrev) = 0 := by
      rw [sub_eq_zero.mpr heq, map_zero]
    rw [map_sub, hfCurr, hfPrev, map_smul, map_smul, hp₀e₁, hp₀e₀] at h0; norm_num at h0
  have he₀₀ : inner ℝ e₀ e₀ = 1 := by simp [e₀]
  have he₁₁ : inner ℝ e₁ e₁ = 1 := by simp [e₁]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; exact mul_eq_zero_of_right _ hp₀e₁
  have he₁₀ : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm, he₀₁]
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![andersonResidual T gPrev, andersonResidual T gCurr]
  have hw0 : w 0 = (-1 : ℝ) • e₀ := hfPrev; have hw1 : w 1 = (-3 : ℝ) • e₁ := hfCurr
  have hB := isInnerProductForm_innerₗ (EuclideanSpace ℝ (Fin 2))
  have hα_min : IsAndersonMinimizer (innerₗ (EuclideanSpace ℝ (Fin 2))) w α := by
    rw [isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB]
    refine ⟨by simp [α, isAffineWeight_iff, Fin.sum_univ_two]; norm_num, fun i ↦ ?_⟩; fin_cases i
    change (innerₗ (EuclideanSpace ℝ (Fin 2))) (affineComb w α) (w 0 - w 1) = 0
    rw [affineComb_def, Fin.sum_univ_two, hw0, hw1, innerₗ_apply_apply]
    dsimp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [smul_smul, smul_smul, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      he₀₀, he₁₁, he₀₁, he₁₀]; norm_num
  have hli : LinearIndependent ℝ (fun i : Fin 1 ↦ w 0 - w i.succ) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    rw [Fin.sum_univ_one] at hc; have hp := congrArg p₀ hc
    change p₀ (c 0 • (w 0 - w 1)) = p₀ 0 at hp
    rw [hw0, hw1, map_smul, map_sub, map_smul, map_smul, hp₀e₀, hp₀e₁, map_zero] at hp
    simp only [smul_eq_mul] at hp; norm_num at hp; exact hp
  have hne_step : andersonStep T ![gPrev, gCurr] α 1 ≠ aitkenStep T gPrev gCurr := fun heq ↦ by
    have hp := congrArg p₀ heq
    have hlhs : p₀ (andersonStep T ![gPrev, gCurr] α 1) = 9 / 10 := by
      dsimp only [α]; rw [andersonStep_chronological_fin_two_one, hTgPrev, hTgCurr, map_add,
        map_smul, map_smul, map_neg, hp₀e₀, hp₀e₁]; norm_num
    have hrhs : p₀ (aitkenStep T gPrev gCurr) = 0 := by
      rw [aitkenStep_apply, map_add, map_smul, hfCurr]; dsimp only [gCurr]
      rw [map_smul, map_smul, hp₀e₁]; norm_num
    linarith
  exact ⟨T, gPrev, gCurr, α, hres, hα_min,
    fun α' hα' ↦ hα'.eq_of_linearIndependent hB hli hα_min, hne_step⟩

end AitkenComparison

/-! ### Unconstrained residual differences and Type-II Broyden multi-secant operator -/

section UnconstrainedResidualDifferences

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Unconstrained residual-difference expansion of `affineComb` on fixed-point residuals. -/
theorem affineComb_andersonResidual_diffToWeight (T : E → E) {m : ℕ} (u : Fin (m + 1) → E)
    (γ : Fin m → ℝ) :
    affineComb (fun j ↦ andersonResidual T (u j)) (andersonDiffToWeight γ) =
      andersonResidual T (u (Fin.last m)) -
        ∑ j : Fin m, γ j • (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc)) :=
  affineComb_andersonDiffToWeight (fun j ↦ andersonResidual T (u j)) γ

/-- Equivalence between unconstrained residual-difference minimization and `IsAndersonMinimizer`
via `andersonDiffWeightEquiv`. -/
theorem isAndersonDiffMinimizer_andersonResidual_iff (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E → E) {m : ℕ}
    (u : Fin (m + 1) → E) (γ : Fin m → ℝ) :
    IsAndersonDiffMinimizer B (fun j ↦ andersonResidual T (u j)) γ ↔
      IsAndersonMinimizer B (fun j ↦ andersonResidual T (u j)) (andersonDiffWeightEquiv m γ) := by
  rw [coe_andersonDiffWeightEquiv_apply]
  exact isAndersonDiffMinimizer_iff_isAndersonMinimizer B (fun j ↦ andersonResidual T (u j)) γ

/-- Bijective parameterization of constrained Anderson minimizers $\alpha$ via unconstrained
residual-difference minimizers $\gamma$. -/
theorem isAndersonMinimizer_andersonResidual_iff_exists_diff (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E → E)
    {m : ℕ} (u : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) :
    IsAndersonMinimizer B (fun j ↦ andersonResidual T (u j)) α ↔
      ∃ γ : Fin m → ℝ, α = andersonDiffWeightEquiv m γ ∧
        IsAndersonDiffMinimizer B (fun j ↦ andersonResidual T (u j)) γ := by
  refine ⟨fun hα ↦ ⟨(andersonDiffWeightEquiv m).symm ⟨α, hα.isAffineWeight⟩, ?_, ?_⟩, ?_⟩
  · rw [coe_andersonDiffWeightEquiv_apply, andersonDiffWeightEquiv_symm_apply]
    exact (andersonDiffToWeight_andersonWeightToDiff hα.isAffineWeight).symm
  · rw [isAndersonDiffMinimizer_andersonResidual_iff, Equiv.apply_symm_apply]; exact hα
  · rintro ⟨γ, rfl, hγ⟩; exact (isAndersonDiffMinimizer_andersonResidual_iff B T u γ).mp hγ

end UnconstrainedResidualDifferences

section BroydenMultiSecant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Gram matrix $M_{i,j} = \langle \Delta f_i, \Delta f_j \rangle$ of consecutive residual
differences $\Delta f_i = f(u_{i+1}) - f(u_i)$ on a real inner-product space $H$. -/
noncomputable def andersonDiffGram (T : H → H) {m : ℕ} (u : Fin (m + 1) → H) :
    Matrix (Fin m) (Fin m) ℝ := fun i j ↦
  inner ℝ (andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc))
    (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc))
theorem andersonDiffGram_def (T : H → H) {m : ℕ} (u : Fin (m + 1) → H) :
    andersonDiffGram T u = fun i j ↦
      inner ℝ (andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc))
        (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc)) := by rfl
@[simp, grind =] theorem andersonDiffGram_apply (T : H → H) {m : ℕ} (u : Fin (m + 1) → H)
    (i j : Fin m) : andersonDiffGram T u i j =
      inner ℝ (andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc))
        (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc)) := by rfl

/-- Positive-definiteness of `andersonDiffGram T u` under linearly independent residual
differences. -/
theorem posDef_andersonDiffGram (T : H → H) {m : ℕ} (u : Fin (m + 1) → H)
    (hli : LinearIndependent ℝ
      (fun i : Fin m ↦ andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc))) :
    (andersonDiffGram T u).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, andersonDiffGram_apply]
    exact real_inner_comm _ _
  · set Δf : Fin m → H := fun i ↦ andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc)
    have hquad : dotProduct (star x) ((andersonDiffGram T u).mulVec x) =
        ‖∑ i : Fin m, x i • Δf i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [star_trivial, dotProduct, Matrix.mulVec, andersonDiffGram_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_smul_left, inner_sum]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, mul_comm (x j)]
    rw [hquad]; exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
      hx (funext (Fintype.linearIndependent_iff.mp hli x h0)))

private theorem nonsing_inv_mul_andersonDiffGram (T : H → H) {m : ℕ} (u : Fin (m + 1) → H)
    (hli : LinearIndependent ℝ
      (fun i : Fin m ↦ andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc))) :
    (andersonDiffGram T u)⁻¹ * andersonDiffGram T u = 1 := by
  have hu := (posDef_andersonDiffGram T u hli).isUnit; rw [Matrix.isUnit_iff_isUnit_det] at hu
  exact Matrix.nonsing_inv_mul (andersonDiffGram T u) hu

/-- Continuous linear Type-II Broyden multi-secant inverse-Jacobian approximation
$\mathbf{G}^{(k)} : H \to_L H$. -/
noncomputable def andersonMultiSecantOp (T : H → H) {m : ℕ} (u : Fin (m + 1) → H) (ρ : ℝ) :
    H →L[ℝ] H :=
  -ρ • ContinuousLinearMap.id ℝ H + ∑ i : Fin m, ∑ j : Fin m, (andersonDiffGram T u)⁻¹ i j •
    (innerSL ℝ (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc))).smulRight
      ((u i.succ - u i.castSucc) +
        ρ • (andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc)))
theorem andersonMultiSecantOp_def (T : H → H) {m : ℕ} (u : Fin (m + 1) → H) (ρ : ℝ) :
    andersonMultiSecantOp T u ρ = -ρ • ContinuousLinearMap.id ℝ H +
      ∑ i : Fin m, ∑ j : Fin m, (andersonDiffGram T u)⁻¹ i j •
        (innerSL ℝ (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc))).smulRight
          ((u i.succ - u i.castSucc) +
            ρ • (andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc))) := by rfl
@[simp, grind =] theorem andersonMultiSecantOp_apply (T : H → H) {m : ℕ} (u : Fin (m + 1) → H)
    (ρ : ℝ) (x : H) : andersonMultiSecantOp T u ρ x = -ρ • x + ∑ i : Fin m,
      (∑ j : Fin m, (andersonDiffGram T u)⁻¹ i j *
        inner ℝ (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc)) x) •
        ((u i.succ - u i.castSucc) +
          ρ • (andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc))) := by
  rw [andersonMultiSecantOp_def, add_apply, smul_apply, ContinuousLinearMap.id_apply]; congr 1
  rw [sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_apply, Finset.sum_smul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- Multi-secant equation $\mathbf{G}^{(k)} \Delta \mathbf{f}_r = \Delta \mathbf{u}_r$ under
linearly independent consecutive residual differences. -/
theorem andersonMultiSecantOp_apply_diff (T : H → H) {m : ℕ} (u : Fin (m + 1) → H) (ρ : ℝ)
    (hli : LinearIndependent ℝ
      (fun i : Fin m ↦ andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc)))
    (r : Fin m) : andersonMultiSecantOp T u ρ
      (andersonResidual T (u r.succ) - andersonResidual T (u r.castSucc)) =
        u r.succ - u r.castSucc := by
  have hinv := nonsing_inv_mul_andersonDiffGram T u hli; rw [andersonMultiSecantOp_apply]
  have hcoeff : ∀ i : Fin m, (∑ j : Fin m, (andersonDiffGram T u)⁻¹ i j *
      inner ℝ (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc))
        (andersonResidual T (u r.succ) - andersonResidual T (u r.castSucc))) =
      if i = r then 1 else 0 := fun i ↦ by
    simpa [Matrix.mul_apply, andersonDiffGram_apply, Matrix.one_apply] using
      congrFun (congrFun hinv i) r
  simp_rw [hcoeff]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    neg_smul]; abel

/-- Quasi-Newton representation of relaxed Anderson acceleration: under linearly independent
consecutive residual differences and `IsAndersonDiffMinimizer`, $u_m - \mathbf{G}^{(k)} f(u_m)$
equals `andersonStep T u (andersonDiffToWeight γ) ρ`. -/
theorem sub_andersonMultiSecantOp_eq_andersonStep (T : H → H) {m : ℕ} (u : Fin (m + 1) → H)
    (ρ : ℝ) {γ : Fin m → ℝ}
    (hli : LinearIndependent ℝ
      (fun i : Fin m ↦ andersonResidual T (u i.succ) - andersonResidual T (u i.castSucc)))
    (hγ : IsAndersonDiffMinimizer (innerₗ H) (fun j ↦ andersonResidual T (u j)) γ) :
    u (Fin.last m) - andersonMultiSecantOp T u ρ (andersonResidual T (u (Fin.last m))) =
      andersonStep T u (andersonDiffToWeight γ) ρ := by
  have hinv := nonsing_inv_mul_andersonDiffGram T u hli
  have horth := (isAndersonDiffMinimizer_iff_forall_apply_sub_eq_zero
    (isInnerProductForm_innerₗ H)).mp hγ
  have hnorm_eq : ∀ j : Fin m,
      inner ℝ (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc))
        (andersonResidual T (u (Fin.last m))) = (andersonDiffGram T u).mulVec γ j := fun j ↦ by
    have hj := horth j; rw [innerₗ_apply_apply, inner_sub_left, sum_inner, sub_eq_zero] at hj
    rw [real_inner_comm, hj]; simp only [Matrix.mulVec, dotProduct, andersonDiffGram_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_comm, mul_comm]
  have hcoeff : ∀ i : Fin m, (∑ j : Fin m, (andersonDiffGram T u)⁻¹ i j *
      inner ℝ (andersonResidual T (u j.succ) - andersonResidual T (u j.castSucc))
        (andersonResidual T (u (Fin.last m)))) = γ i := fun i ↦ by
    simp_rw [hnorm_eq]
    change ((andersonDiffGram T u)⁻¹.mulVec ((andersonDiffGram T u).mulVec γ)) i = γ i
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [andersonMultiSecantOp_apply, andersonStep_andersonDiffToWeight]
  simp_rw [hcoeff, smul_add, Finset.sum_add_distrib, ← smul_comm ρ, ← Finset.smul_sum, smul_sub,
    neg_smul]; abel

/-- At depth $m = 0$, `andersonMultiSecantOp` reduces to $-\rho I$. -/
theorem andersonMultiSecantOp_zero (T : H → H) (u : Fin 1 → H) (ρ : ℝ) :
    andersonMultiSecantOp T u ρ = -ρ • ContinuousLinearMap.id ℝ H := by
  rw [andersonMultiSecantOp_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- At depth $m = 0$, $u_0 - \mathbf{G}^{(k)} f(u_0)$ reduces to `krasnoselskiiAvg ρ T (u 0)`. -/
theorem sub_andersonMultiSecantOp_zero_eq_krasnoselskiiAvg (T : H → H) (u : Fin 1 → H) (ρ : ℝ) :
    u 0 - andersonMultiSecantOp T u ρ (andersonResidual T (u 0)) = krasnoselskiiAvg ρ T (u 0) := by
  rw [andersonMultiSecantOp_zero, smul_apply, ContinuousLinearMap.id_apply, neg_smul,
    sub_neg_eq_add, andersonResidual_apply, krasnoselskiiAvg_apply, smul_sub, sub_smul, one_smul]
  abel

/-- Single-secant quasi-Newton representation of `aitkenStep` via $-\rho I$. -/
theorem aitkenStep_eq_sub_scalar_id (T : H → H) (gPrev gCurr : H) :
    gCurr - (-aitkenParam T gPrev gCurr • ContinuousLinearMap.id ℝ H)
      (andersonResidual T gCurr) = aitkenStep T gPrev gCurr := by
  rw [smul_apply, ContinuousLinearMap.id_apply, neg_smul, sub_neg_eq_add, aitkenStep_apply]

end BroydenMultiSecant

/-! ### Anderson acceleration with relative-error memory adaptation -/

section MemoryAdaptation

/-- On-the-fly adaptive memory rule shrinking history depth to $\min(\bar{m}, m_{\mathrm{and}})$
once consecutive relative interface errors differ by less than $\varepsilon_{\mathrm{and}}$ for
$k > 2$. -/
noncomputable def andersonAdaptiveMemory (mBar mAnd : ℕ) (εAnd eRelPrev eRelCurr : ℝ) (k : ℕ) :
    ℕ := if |eRelCurr - eRelPrev| < εAnd ∧ 2 < k then min mBar mAnd else min k mAnd
theorem andersonAdaptiveMemory_def (mBar mAnd : ℕ) (εAnd : ℝ) :
    andersonAdaptiveMemory mBar mAnd εAnd = fun eRelPrev eRelCurr k ↦
      if |eRelCurr - eRelPrev| < εAnd ∧ 2 < k then min mBar mAnd else min k mAnd := by rfl
@[simp, grind =] theorem andersonAdaptiveMemory_apply (mBar mAnd : ℕ)
    (εAnd eRelPrev eRelCurr : ℝ) (k : ℕ) :
    andersonAdaptiveMemory mBar mAnd εAnd eRelPrev eRelCurr k =
      if |eRelCurr - eRelPrev| < εAnd ∧ 2 < k then min mBar mAnd else min k mAnd := by rfl

/-- `andersonAdaptiveMemory` never exceeds the maximum history cap $m_{\mathrm{and}}$. -/
theorem andersonAdaptiveMemory_le_mAnd (mBar mAnd : ℕ) (εAnd eRelPrev eRelCurr : ℝ) (k : ℕ) :
    andersonAdaptiveMemory mBar mAnd εAnd eRelPrev eRelCurr k ≤ mAnd := by
  rw [andersonAdaptiveMemory_apply]; split_ifs <;> exact Nat.min_le_right _ mAnd

/-- On startup steps $k \le 2$, `andersonAdaptiveMemory` equals $\min(k, m_{\mathrm{and}})$. -/
theorem andersonAdaptiveMemory_of_le_two (mBar mAnd : ℕ) (εAnd eRelPrev eRelCurr : ℝ) {k : ℕ}
    (hk : k ≤ 2) : andersonAdaptiveMemory mBar mAnd εAnd eRelPrev eRelCurr k = min k mAnd := by
  rw [andersonAdaptiveMemory_apply, ite_eq_right_iff]; rintro ⟨_, hlt⟩; omega

/-- When $|e_{\mathrm{rel}}^{(k)} - e_{\mathrm{rel}}^{(k-1)}| < \epsilon_{\mathrm{and}}$ and
$2 < k$, `andersonAdaptiveMemory` truncates the history cap to $\min(\bar{m}, m_{\mathrm{and}})$. -/
theorem andersonAdaptiveMemory_of_trigger (mBar mAnd : ℕ) {εAnd eRelPrev eRelCurr : ℝ} {k : ℕ}
    (herr : |eRelCurr - eRelPrev| < εAnd) (hk : 2 < k) :
    andersonAdaptiveMemory mBar mAnd εAnd eRelPrev eRelCurr k = min mBar mAnd := by
  rw [andersonAdaptiveMemory_apply, ite_eq_left_iff]; exact fun h ↦ absurd ⟨herr, hk⟩ h

/-- Whenever $m_{\mathrm{and}} \le \bar{m}$ and $m_{\mathrm{and}} \le k$, memory adaptation leaves
$\min(k, m_{\mathrm{and}})$ unchanged. -/
theorem andersonAdaptiveMemory_eq_min_of_mAnd_le_mBar {mBar mAnd : ℕ}
    (hm : mAnd ≤ mBar) (εAnd eRelPrev eRelCurr : ℝ) {k : ℕ} (hk : mAnd ≤ k) :
    andersonAdaptiveMemory mBar mAnd εAnd eRelPrev eRelCurr k = min k mAnd := by
  rw [andersonAdaptiveMemory_apply]; split_ifs
  · rw [Nat.min_eq_right hm, Nat.min_eq_right hk]
  · rfl

/-- At depth $m_{\mathrm{and}} = 1$ with $\bar{m} \ge 1$, memory adaptation is inactive for all
$k \in \mathbb{N}$. -/
theorem andersonAdaptiveMemory_mAnd_one {mBar : ℕ} (hm : 1 ≤ mBar)
    (εAnd eRelPrev eRelCurr : ℝ) (k : ℕ) :
    andersonAdaptiveMemory mBar 1 εAnd eRelPrev eRelCurr k = min k 1 := by
  rcases le_or_gt k 2 with hk | hk
  · exact andersonAdaptiveMemory_of_le_two mBar 1 εAnd eRelPrev eRelCurr hk
  · exact andersonAdaptiveMemory_eq_min_of_mAnd_le_mBar hm εAnd eRelPrev eRelCurr (by omega)

/-- Adaptive-memory Anderson trajectory predicate using active history depth $m_k$ at $k \ge 1$. -/
def IsAdaptiveAndersonTrajectory {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E → E) (mBar mAnd : ℕ) (εAnd : ℝ) (eRel : ℕ → ℝ)
    (β : ℕ → ℝ) (g : ℕ → E)
    (α : ∀ k : ℕ,
      Fin (min k (andersonAdaptiveMemory mBar mAnd εAnd (eRel (k - 1)) (eRel k) k) + 1) → ℝ) :
    Prop :=
  g 1 = T (g 0) ∧ ∀ k : ℕ, 1 ≤ k →
    let m_k := andersonAdaptiveMemory mBar mAnd εAnd (eRel (k - 1)) (eRel k) k
    IsAndersonMinimizer B (fun j ↦ andersonResidual T (andersonWindow g m_k k j)) (α k) ∧
      g (k + 1) = andersonStep T (andersonWindow g m_k k) (α k) (β k)

@[simp, grind =] theorem isAdaptiveAndersonTrajectory_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {T : E → E} {mBar mAnd : ℕ} {εAnd : ℝ} {eRel : ℕ → ℝ}
    {β : ℕ → ℝ} {g : ℕ → E}
    {α : ∀ k : ℕ,
      Fin (min k (andersonAdaptiveMemory mBar mAnd εAnd (eRel (k - 1)) (eRel k) k) + 1) → ℝ} :
    IsAdaptiveAndersonTrajectory B T mBar mAnd εAnd eRel β g α ↔
      g 1 = T (g 0) ∧ ∀ k : ℕ, 1 ≤ k →
        let m_k := andersonAdaptiveMemory mBar mAnd εAnd (eRel (k - 1)) (eRel k) k
        IsAndersonMinimizer B (fun j ↦ andersonResidual T (andersonWindow g m_k k j)) (α k) ∧
          g (k + 1) = andersonStep T (andersonWindow g m_k k) (α k) (β k) := by rfl

private def adaptiveWitnessSeq : ℕ → ℝ | 0 => 4 | 1 => 3 | _ + 2 => 2

/-- Non-vacuity witness for `IsAdaptiveAndersonTrajectory` driven by `interfaceRelError`: on
$T(x) = x / 2 + 1$ with nonzero traces throughout, the adaptive criterion fires at $k = 3 > 2$ and
strictly shrinks the active memory window $m_3 < \min(3, m_{\mathrm{and}})$. -/
theorem exists_isAdaptiveAndersonTrajectory :
    ∃ (T : ℝ → ℝ) (mBar mAnd : ℕ) (εAnd : ℝ) (eRel : ℕ → ℝ) (g : ℕ → ℝ)
      (α : ∀ k : ℕ,
        Fin (min k (andersonAdaptiveMemory mBar mAnd εAnd (eRel (k - 1)) (eRel k) k) + 1) → ℝ)
      (k : ℕ),
      (∀ n : ℕ, g n ≠ 0 ∧ T (g n) ≠ 0) ∧
      (∀ n ≥ 1, eRel n = interfaceRelError (g (n - 1)) (g n) (T (g (n - 1))) (T (g n))) ∧
      IsAdaptiveAndersonTrajectory (LinearMap.mul ℝ ℝ) T mBar mAnd εAnd eRel (fun _ ↦ 1) g α ∧
      2 < k ∧ 0 < |eRel k - eRel (k - 1)| ∧ |eRel k - eRel (k - 1)| < εAnd ∧
      andersonAdaptiveMemory mBar mAnd εAnd (eRel (k - 1)) (eRel k) k < min k mAnd := by
  let T : ℝ → ℝ := fun x ↦ x / 2 + 1; let g : ℕ → ℝ := adaptiveWitnessSeq
  let eRel : ℕ → ℝ := fun n ↦ interfaceRelError (g (n - 1)) (g n) (T (g (n - 1))) (T (g n))
  let α : ∀ k : ℕ,
      Fin (min k (andersonAdaptiveMemory 1 3 1 (eRel (k - 1)) (eRel k) k) + 1) → ℝ := fun
    | 1 => fun j ↦ if j.1 = 0 then 2 else -1
    | 0 | _ + 2 => Pi.single 0 1
  have hnz : ∀ n : ℕ, g n ≠ 0 ∧ T (g n) ≠ 0 := fun n ↦ by
    match n with | 0 | 1 | _ + 2 => norm_num [g, adaptiveWitnessSeq, T]
  have heRel2 : eRel 2 = Real.sqrt (5 / 16) := by
    dsimp only [eRel]; rw [interfaceRelError_apply]; norm_num [g, adaptiveWitnessSeq, T]
  have heRel3 : eRel 3 = 0 := by
    dsimp only [eRel]; rw [interfaceRelError_apply]; norm_num [g, adaptiveWitnessSeq, T]
  have hsqrt_pos : 0 < Real.sqrt (5 / 16 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt (5 / 16 : ℝ) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
  have hdiff3 : |eRel 3 - eRel 2| = Real.sqrt (5 / 16) := by
    rw [heRel3, heRel2, zero_sub, abs_neg, abs_of_pos hsqrt_pos]
  have htraj : IsAdaptiveAndersonTrajectory (LinearMap.mul ℝ ℝ) T 1 3 1 eRel (fun _ ↦ 1) g α := by
    refine ⟨by norm_num [g, adaptiveWitnessSeq, T], fun k hk ↦ ?_⟩
    match k with
    | 1 =>
      have hfin : 2 = min 1 (andersonAdaptiveMemory 1 3 1 (eRel 0) (eRel 1) 1) + 1 := by
        rw [andersonAdaptiveMemory_of_le_two 1 3 1 (eRel 0) (eRel 1) (by omega)]; decide
      have hv0 : (finCongr hfin 0).1 = 0 := rfl; have hv1 : (finCongr hfin 1).1 = 1 := rfl
      refine ⟨⟨?_, fun α' _ ↦ ?_⟩, ?_⟩
      · rw [isAffineWeight_iff, ← (finCongr hfin).sum_comp, Fin.sum_univ_two]
        dsimp only [α]; rw [hv0, hv1]; norm_num
      · have h0 : affineComb (fun j ↦ andersonResidual T
            (andersonWindow g (andersonAdaptiveMemory 1 3 1 (eRel 0) (eRel 1) 1) 1 j)) (α 1) =
              0 := by
          rw [affineComb_def, ← (finCongr hfin).sum_comp, Fin.sum_univ_two]; dsimp only [α]
          rw [andersonWindow_apply, andersonWindow_apply, andersonResidual_apply,
            andersonResidual_apply, hv0, hv1]; norm_num [g, adaptiveWitnessSeq, T]
        rw [h0, formNorm_zero]; exact formNorm_nonneg _ _
      · rw [andersonStep_one, ← (finCongr hfin).sum_comp, Fin.sum_univ_two]; dsimp only [α]
        rw [andersonWindow_apply, andersonWindow_apply, hv0, hv1]
        norm_num [g, adaptiveWitnessSeq, T]
    | n + 2 =>
      refine ⟨⟨isAffineWeight_single_zero _, fun α' _ ↦ ?_⟩, ?_⟩
      · have h0 : affineComb (fun j ↦ andersonResidual T (andersonWindow g
            (andersonAdaptiveMemory 1 3 1 (eRel (n + 2 - 1)) (eRel (n + 2)) (n + 2)) (n + 2) j))
            (α (n + 2)) = 0 := by
          dsimp only [α]; rw [affineComb_single_zero, andersonWindow_apply, Fin.val_zero,
            Nat.sub_zero, andersonResidual_apply]; norm_num [g, adaptiveWitnessSeq, T]
        rw [h0, formNorm_zero]; exact formNorm_nonneg _ _
      · dsimp only [α]; rw [andersonStep_single_zero_one, andersonWindow_apply, Fin.val_zero,
          Nat.sub_zero]; norm_num [g, adaptiveWitnessSeq, T]
  refine ⟨T, 1, 3, 1, eRel, g, α, 3, hnz, fun n _ ↦ rfl, htraj, by omega, ?_, ?_, ?_⟩
  · rw [show (3 - 1 : ℕ) = 2 by omega, hdiff3]; exact hsqrt_pos
  · rw [show (3 - 1 : ℕ) = 2 by omega, hdiff3]; exact hsqrt_lt
  · rw [show (3 - 1 : ℕ) = 2 by omega,
      andersonAdaptiveMemory_of_trigger 1 3 (by rw [hdiff3]; exact hsqrt_lt) (by omega)]; decide

end MemoryAdaptation

end Papers.arxiv_2603_17143
