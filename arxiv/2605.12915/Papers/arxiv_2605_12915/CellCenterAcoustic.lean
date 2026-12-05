module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.PoissonDisk2D
public import Papers.arxiv_2605_12915.EulerInfra
public import Papers.arxiv_2605_12915.OperatorSplitting

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Moving-Frame Acoustic Equivalence and Full-Disk Cell-Center Acoustic Stencil

Formalization of the moving-frame material-derivative equivalence, convective footpoint geometry,
frozen acoustic thermodynamic invariant, and the exact full-disk cell-center acoustic point update
from Sections 3.1 and 4 (Figure 2 `\label{fig:transported_increment_schematic_2d_clean}`) of
Duraisamy (`arXiv:2605.12915v2`):

1. **Frozen acoustic & linearized Euler PDEs, moving-frame equivalence, and thermodynamic
   invariant** (Secs. 3.1, 3.2, and 4):
   `IsFrozenAcousticSol`, `IsFrozenLinEulerSol`, `isFrozenLinEulerSol_movingFrame_iff`,
   `downstreamMaterialPoint`, `convectiveFootConst`, Eulerian recovery from the convective foot,
   invariance of $\rho c_0^2 - p$ (`frozenAcoustic_thermoInvariant_eq`), and exact density recovery
   `frozenAcoustic_rho_eq`.
2. **Exact full-disk cell-center acoustic operator and 9-point polynomial stencil** (Sec. 4):
   `isFrozenAcousticSol_poissonAcoustic_q2Eval`, `q2NodalToCoeffs`, `cellCenterAcousticUpdate`,
   closed-form 9-point stencil `cellCenterAcousticUpdate_stencil`, uniform-state preservation
   `cellCenterAcousticUpdate_const`, exact 2D Poisson PDE consistency on $Q_2$ data
   `cellCenterAcousticUpdate_eq_q2Eval`, thermodynamic increment relation, and non-triviality
   witness `cellCenterAcousticUpdate_nontrivial`.

## Main declarations

* `Papers.arxiv_2605_12915.IsFrozenAcousticSol`, `Papers.arxiv_2605_12915.IsFrozenLinEulerSol`,
  `Papers.arxiv_2605_12915.isFrozenLinEulerSol_movingFrame_iff`
* `Papers.arxiv_2605_12915.downstreamMaterialPoint`,
  `Papers.arxiv_2605_12915.convectiveFootConst`,
  `Papers.arxiv_2605_12915.movingFrame_eval_downstreamMaterialPoint`,
  `Papers.arxiv_2605_12915.movingFrame_eval_eq_convectiveFootConst`
* `Papers.arxiv_2605_12915.frozenAcoustic_thermoInvariant_eq`,
  `Papers.arxiv_2605_12915.frozenAcoustic_rho_eq`
* `Papers.arxiv_2605_12915.isFrozenAcousticSol_poissonAcoustic_q2Eval`,
  `Papers.arxiv_2605_12915.q2NodalToCoeffs`,
  `Papers.arxiv_2605_12915.cellCenterAcousticUpdate`,
  `Papers.arxiv_2605_12915.cellCenterAcousticUpdate_stencil`,
  `Papers.arxiv_2605_12915.cellCenterAcousticUpdate_const`,
  `Papers.arxiv_2605_12915.cellCenterAcousticUpdate_eq_q2Eval`,
  `Papers.arxiv_2605_12915.cellCenterAcousticUpdate_nontrivial`

## Source correspondence

* `main_unmarked.tex` (`arXiv:2605.12915v2`):
  - Section 3.1
  - Section 3.2 (`\label{eq:lin-rho}`--`\label{eq:lin-p}`)
  - Section 4 (`\label{sec:transported}`, Figure 2
    `\label{fig:transported_increment_schematic_2d_clean}`)
-/

public section
noncomputable section

namespace Papers.arxiv_2605_12915

open AcousticWave FiniteElement NumericalAnalysis
open scoped Matrix

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> decide

/-! ### 1. Frozen Acoustic & Linearized Euler PDEs, Moving Frame, and Thermodynamic Invariant -/

section MovingFrameAndInvariant

/-- Classical PDE predicate for the frozen 2D linearized acoustic system
$\partial_t \bm W + M_x^{\mathrm{ac}} \partial_x \bm W + M_y^{\mathrm{ac}} \partial_y \bm W = 0$
in primitive variables $(\rho, u, v, p)^T$
(Sec. 3.1, `\label{eq:ac-rho}`--`\label{eq:lin-ac-pi}`). -/
def IsFrozenAcousticSol (ρ₀ c₀ : ℝ) (W : ℝ → ℝ → ℝ → Fin 4 → ℝ) : Prop :=
  ∀ x y t : ℝ, ∃ wx wy wt : Fin 4 → ℝ,
    HasDerivAt (fun s ↦ W s y t) wx x ∧ HasDerivAt (fun s ↦ W x s t) wy y ∧
    HasDerivAt (fun s ↦ W x y s) wt t ∧
    wt + linAcousticMatX ρ₀ c₀ *ᵥ wx + linAcousticMatY ρ₀ c₀ *ᵥ wy = 0

/-- Definitional equation for `IsFrozenAcousticSol`. -/
theorem isFrozenAcousticSol_def (ρ₀ c₀ : ℝ) (W : ℝ → ℝ → ℝ → Fin 4 → ℝ) :
    IsFrozenAcousticSol ρ₀ c₀ W = (∀ x y t : ℝ, ∃ wx wy wt : Fin 4 → ℝ,
      HasDerivAt (fun s ↦ W s y t) wx x ∧ HasDerivAt (fun s ↦ W x s t) wy y ∧
      HasDerivAt (fun s ↦ W x y s) wt t ∧
      wt + linAcousticMatX ρ₀ c₀ *ᵥ wx + linAcousticMatY ρ₀ c₀ *ᵥ wy = 0) := by rfl

/-- Classical PDE predicate for the frozen 2D linearized primitive Euler system
$\partial_t \bm W + A_x \partial_x \bm W + A_y \partial_y \bm W = 0$ about background
$(\rho_0, u_0, v_0, c_0)$ (Sec. 3.2, `\label{eq:lin-rho}`--`\label{eq:lin-p}`). -/
def IsFrozenLinEulerSol (ρ₀ u₀ v₀ c₀ : ℝ) (W : ℝ → ℝ → ℝ → Fin 4 → ℝ) : Prop :=
  ∀ x y t : ℝ, ∃ wx wy wt : Fin 4 → ℝ,
    HasDerivAt (fun s ↦ W s y t) wx x ∧ HasDerivAt (fun s ↦ W x s t) wy y ∧
    HasDerivAt (fun s ↦ W x y s) wt t ∧
    wt + linEulerMatX ρ₀ u₀ c₀ *ᵥ wx + linEulerMatY ρ₀ v₀ c₀ *ᵥ wy = 0

/-- Definitional equation for `IsFrozenLinEulerSol`. -/
theorem isFrozenLinEulerSol_def (ρ₀ u₀ v₀ c₀ : ℝ) (W : ℝ → ℝ → ℝ → Fin 4 → ℝ) :
    IsFrozenLinEulerSol ρ₀ u₀ v₀ c₀ W = (∀ x y t : ℝ, ∃ wx wy wt : Fin 4 → ℝ,
      HasDerivAt (fun s ↦ W s y t) wx x ∧ HasDerivAt (fun s ↦ W x s t) wy y ∧
      HasDerivAt (fun s ↦ W x y s) wt t ∧
      wt + linEulerMatX ρ₀ u₀ c₀ *ᵥ wx + linEulerMatY ρ₀ v₀ c₀ *ᵥ wy = 0) := by rfl

/-- Constant states satisfy `IsFrozenAcousticSol`. -/
theorem isFrozenAcousticSol_const (ρ₀ c₀ : ℝ) (W₀ : Fin 4 → ℝ) :
    IsFrozenAcousticSol ρ₀ c₀ (fun _ _ _ ↦ W₀) := fun x y t ↦
  ⟨0, 0, 0, hasDerivAt_const x W₀, hasDerivAt_const y W₀, hasDerivAt_const t W₀, by
    simp only [Matrix.mulVec_zero, add_zero]⟩

/-- Constant states satisfy `IsFrozenLinEulerSol`. -/
theorem isFrozenLinEulerSol_const (ρ₀ u₀ v₀ c₀ : ℝ) (W₀ : Fin 4 → ℝ) :
    IsFrozenLinEulerSol ρ₀ u₀ v₀ c₀ (fun _ _ _ ↦ W₀) := fun x y t ↦
  ⟨0, 0, 0, hasDerivAt_const x W₀, hasDerivAt_const y W₀, hasDerivAt_const t W₀, by
    simp only [Matrix.mulVec_zero, add_zero]⟩

/-- At zero background velocity `(0, 0)`, `IsFrozenLinEulerSol` reduces to `IsFrozenAcousticSol`. -/
@[simp] theorem isFrozenLinEulerSol_zero_vel_iff (ρ₀ c₀ : ℝ) (W : ℝ → ℝ → ℝ → Fin 4 → ℝ) :
    IsFrozenLinEulerSol ρ₀ 0 0 c₀ W ↔ IsFrozenAcousticSol ρ₀ c₀ W := by
  have hx : linEulerMatX ρ₀ 0 c₀ = linAcousticMatX ρ₀ c₀ := by
    rw [linEulerMatX_def, zero_smul, zero_add]
  have hy : linEulerMatY ρ₀ 0 c₀ = linAcousticMatY ρ₀ c₀ := by
    rw [linEulerMatY_def, zero_smul, zero_add]
  rw [isFrozenLinEulerSol_def, isFrozenAcousticSol_def, hx, hy]

/-- Superposition (addition) of solutions to `IsFrozenAcousticSol`. -/
theorem isFrozenAcousticSol_add {ρ₀ c₀ : ℝ} {W₁ W₂ : ℝ → ℝ → ℝ → Fin 4 → ℝ}
    (h₁ : IsFrozenAcousticSol ρ₀ c₀ W₁) (h₂ : IsFrozenAcousticSol ρ₀ c₀ W₂) :
    IsFrozenAcousticSol ρ₀ c₀ (fun x y t ↦ W₁ x y t + W₂ x y t) := fun x y t ↦ by
  rcases h₁ x y t with ⟨wx₁, wy₁, wt₁, hx₁, hy₁, ht₁, hpde₁⟩
  rcases h₂ x y t with ⟨wx₂, wy₂, wt₂, hx₂, hy₂, ht₂, hpde₂⟩
  refine ⟨wx₁ + wx₂, wy₁ + wy₂, wt₁ + wt₂, hx₁.add hx₂, hy₁.add hy₂, ht₁.add ht₂, ?_⟩
  simp only [Matrix.mulVec_add]; have hsum := congr_arg₂ (· + ·) hpde₁ hpde₂
  rw [add_zero] at hsum; ext i
  have hi := congr_fun hsum i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith

/-- Superposition (addition) of solutions to `IsFrozenLinEulerSol`. -/
theorem isFrozenLinEulerSol_add {ρ₀ u₀ v₀ c₀ : ℝ} {W₁ W₂ : ℝ → ℝ → ℝ → Fin 4 → ℝ}
    (h₁ : IsFrozenLinEulerSol ρ₀ u₀ v₀ c₀ W₁) (h₂ : IsFrozenLinEulerSol ρ₀ u₀ v₀ c₀ W₂) :
    IsFrozenLinEulerSol ρ₀ u₀ v₀ c₀ (fun x y t ↦ W₁ x y t + W₂ x y t) := fun x y t ↦ by
  rcases h₁ x y t with ⟨wx₁, wy₁, wt₁, hx₁, hy₁, ht₁, hpde₁⟩
  rcases h₂ x y t with ⟨wx₂, wy₂, wt₂, hx₂, hy₂, ht₂, hpde₂⟩
  refine ⟨wx₁ + wx₂, wy₁ + wy₂, wt₁ + wt₂, hx₁.add hx₂, hy₁.add hy₂, ht₁.add ht₂, ?_⟩
  simp only [Matrix.mulVec_add]; have hsum := congr_arg₂ (· + ·) hpde₁ hpde₂
  rw [add_zero] at hsum; ext i
  have hi := congr_fun hsum i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith

/-- Scalar homogeneity of `IsFrozenLinEulerSol`. -/
theorem isFrozenLinEulerSol_smul {ρ₀ u₀ v₀ c₀ : ℝ} (a : ℝ) {W : ℝ → ℝ → ℝ → Fin 4 → ℝ}
    (hW : IsFrozenLinEulerSol ρ₀ u₀ v₀ c₀ W) :
    IsFrozenLinEulerSol ρ₀ u₀ v₀ c₀ (fun x y t ↦ a • W x y t) := fun x y t ↦ by
  rcases hW x y t with ⟨wx, wy, wt, hx, hy, ht, hpde⟩
  refine ⟨a • wx, a • wy, a • wt, hx.const_smul a, hy.const_smul a, ht.const_smul a, ?_⟩
  simp only [Matrix.mulVec_smul]; have hsm := congr_arg (a • ·) hpde
  rw [smul_zero] at hsm; ext i
  have hi := congr_fun hsm i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    at hi ⊢; linarith

private lemma movingFrame_derivs {u₀ v₀ : ℝ} {Wtilde : ℝ → ℝ → ℝ → Fin 4 → ℝ}
    (hDiff : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ Wtilde p.1 p.2.1 p.2.2)) (x y t : ℝ) :
    ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasDerivAt (fun s ↦ Wtilde (s - u₀ * t) (y - v₀ * t) t) (L (1, 0, 0)) x ∧
      HasDerivAt (fun s ↦ Wtilde (x - u₀ * t) (s - v₀ * t) t) (L (0, 1, 0)) y ∧
      HasDerivAt (fun s ↦ Wtilde (x - u₀ * s) (y - v₀ * s) s)
        (L (0, 0, 1) - u₀ • L (1, 0, 0) - v₀ • L (0, 1, 0)) t ∧
      HasDerivAt (fun s ↦ Wtilde s (y - v₀ * t) t) (L (1, 0, 0)) (x - u₀ * t) ∧
      HasDerivAt (fun s ↦ Wtilde (x - u₀ * t) s t) (L (0, 1, 0)) (y - v₀ * t) ∧
      HasDerivAt (fun s ↦ Wtilde (x - u₀ * t) (y - v₀ * t) s) (L (0, 0, 1)) t := by
  let F : ℝ × ℝ × ℝ → Fin 4 → ℝ := fun p ↦ Wtilde p.1 p.2.1 p.2.2
  let L := fderiv ℝ F (x - u₀ * t, y - v₀ * t, t)
  have hL : HasFDerivAt F L (x - u₀ * t, y - v₀ * t, t) :=
    (hDiff (x - u₀ * t, y - v₀ * t, t)).hasFDerivAt
  have hx1 : HasDerivAt (fun s : ℝ ↦ (s - u₀ * t, y - v₀ * t, t)) (1, 0, 0) x :=
    ((hasDerivAt_id x).sub_const (u₀ * t)).prodMk
      ((hasDerivAt_const x (y - v₀ * t)).prodMk (hasDerivAt_const x t))
  have hy1 : HasDerivAt (fun s : ℝ ↦ (x - u₀ * t, s - v₀ * t, t)) (0, 1, 0) y :=
    (hasDerivAt_const y (x - u₀ * t)).prodMk
      (((hasDerivAt_id y).sub_const (v₀ * t)).prodMk (hasDerivAt_const y t))
  have ht1 : HasDerivAt (fun s : ℝ ↦ (x - u₀ * s, y - v₀ * s, s)) (-u₀, -v₀, 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x - u₀ * s) (-u₀) t := by
      simpa using ((hasDerivAt_id t).const_mul u₀).const_sub x
    have h2 : HasDerivAt (fun s : ℝ ↦ y - v₀ * s) (-v₀) t := by
      simpa using ((hasDerivAt_id t).const_mul v₀).const_sub y
    exact h1.prodMk (h2.prodMk (hasDerivAt_id t))
  have hx2 : HasDerivAt (fun s : ℝ ↦ (s, y - v₀ * t, t)) (1, 0, 0) (x - u₀ * t) :=
    (hasDerivAt_id (x - u₀ * t)).prodMk
      ((hasDerivAt_const _ (y - v₀ * t)).prodMk (hasDerivAt_const _ t))
  have hy2 : HasDerivAt (fun s : ℝ ↦ (x - u₀ * t, s, t)) (0, 1, 0) (y - v₀ * t) :=
    (hasDerivAt_const _ (x - u₀ * t)).prodMk
      ((hasDerivAt_id (y - v₀ * t)).prodMk (hasDerivAt_const _ t))
  have ht2 : HasDerivAt (fun s : ℝ ↦ (x - u₀ * t, y - v₀ * t, s)) (0, 0, 1) t :=
    (hasDerivAt_const _ (x - u₀ * t)).prodMk
      ((hasDerivAt_const _ (y - v₀ * t)).prodMk (hasDerivAt_id t))
  have hvec : (-u₀, -v₀, (1 : ℝ)) = (0, 0, 1) - u₀ • (1, 0, 0) - v₀ • (0, 1, 0) := by
    ext <;> simp
  have c1 := hL.comp_hasDerivAt x hx1; have c2 := hL.comp_hasDerivAt y hy1
  have c4 := hL.comp_hasDerivAt _ hx2; have c5 := hL.comp_hasDerivAt _ hy2
  have c6 := hL.comp_hasDerivAt t ht2; have hcomp := hL.comp_hasDerivAt t ht1
  rw [hvec, map_sub, map_sub, map_smul, map_smul] at hcomp
  exact ⟨L, c1, c2, hcomp, c4, c5, c6⟩

/-- **Moving-frame reduction** (`main_unmarked.tex` Sec. 4): for any jointly differentiable
moving-coordinate field $\widetilde{\bm W}(\xi, \eta, t)$, the Eulerian field
$\bm W(x, y, t) = \widetilde{\bm W}(x - u_0 t, y - v_0 t, t)$ satisfies `IsFrozenLinEulerSol`
if and only if $\widetilde{\bm W}$ satisfies `IsFrozenAcousticSol`. -/
theorem isFrozenLinEulerSol_movingFrame_iff {ρ₀ u₀ v₀ c₀ : ℝ}
    {Wtilde : ℝ → ℝ → ℝ → Fin 4 → ℝ}
    (hDiff : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ Wtilde p.1 p.2.1 p.2.2)) :
    IsFrozenLinEulerSol ρ₀ u₀ v₀ c₀ (fun x y t ↦ Wtilde (x - u₀ * t) (y - v₀ * t) t) ↔
      IsFrozenAcousticSol ρ₀ c₀ Wtilde := by
  have hAlg : ∀ wx wy wt : Fin 4 → ℝ,
      (wt - u₀ • wx - v₀ • wy) + linEulerMatX ρ₀ u₀ c₀ *ᵥ wx + linEulerMatY ρ₀ v₀ c₀ *ᵥ wy =
        wt + linAcousticMatX ρ₀ c₀ *ᵥ wx + linAcousticMatY ρ₀ c₀ *ᵥ wy := fun wx wy wt ↦ by
    rw [linEulerMatX_def, linEulerMatY_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]; abel
  constructor
  · intro hE ξ η t
    obtain ⟨L, hx, hy, ht, hx', hy', ht'⟩ := movingFrame_derivs (u₀ := u₀) (v₀ := v₀) hDiff
      (ξ + u₀ * t) (η + v₀ * t) t
    rcases hE (ξ + u₀ * t) (η + v₀ * t) t with ⟨wx, wy, wt, hxE, hyE, htE, hpde⟩
    have hwx := hxE.unique hx; have hwy := hyE.unique hy; have hwt := htE.unique ht
    refine ⟨L (1, 0, 0), L (0, 1, 0), L (0, 0, 1),
      by simpa only [add_sub_cancel_right] using hx',
      by simpa only [add_sub_cancel_right] using hy',
      by simpa only [add_sub_cancel_right] using ht', ?_⟩
    rw [hwx, hwy, hwt, hAlg] at hpde; exact hpde
  · intro hA x y t
    obtain ⟨L, hx, hy, ht, hx', hy', ht'⟩ := movingFrame_derivs (u₀ := u₀) (v₀ := v₀) hDiff x y t
    rcases hA (x - u₀ * t) (y - v₀ * t) t with ⟨wx, wy, wt, hxA, hyA, htA, hpde⟩
    refine ⟨L (1, 0, 0), L (0, 1, 0), L (0, 0, 1) - u₀ • L (1, 0, 0) - v₀ • L (0, 1, 0),
      hx, hy, ht, ?_⟩
    rw [hAlg, ← hxA.unique hx', ← hyA.unique hy', ← htA.unique ht']; exact hpde

/-- Downstream material location $P + \tau \bm u_0$ at time $\tau$ of the material label starting
at $P$ (Sec. 4, Fig. 2 `\label{fig:transported_increment_schematic_2d_clean}`). -/
def downstreamMaterialPoint (u₀ : Fin 2 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ) : Fin 2 → ℝ := P + τ • u₀
/-- Definitional equation for `downstreamMaterialPoint`. -/
theorem downstreamMaterialPoint_def (u₀ : Fin 2 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ) :
    downstreamMaterialPoint u₀ τ P = P + τ • u₀ := by rfl
@[simp, grind =] theorem downstreamMaterialPoint_apply (u₀ : Fin 2 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ)
    (k : Fin 2) : downstreamMaterialPoint u₀ τ P k = P k + τ * u₀ k := by rfl
@[simp, grind =] theorem downstreamMaterialPoint_zero (u₀ : Fin 2 → ℝ) (P : Fin 2 → ℝ) :
    downstreamMaterialPoint u₀ 0 P = P := by rw [downstreamMaterialPoint_def, zero_smul, add_zero]

/-- Constant-velocity convective footpoint $P_f = P - \tau \bm u_0$ reaching $P$ at time $\tau$
(Sec. 4, Fig. 2). -/
def convectiveFootConst (u₀ : Fin 2 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ) : Fin 2 → ℝ := P - τ • u₀
/-- Definitional equation for `convectiveFootConst`. -/
theorem convectiveFootConst_def (u₀ : Fin 2 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ) :
    convectiveFootConst u₀ τ P = P - τ • u₀ := by rfl
@[simp, grind =] theorem convectiveFootConst_apply (u₀ : Fin 2 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ)
    (k : Fin 2) : convectiveFootConst u₀ τ P k = P k - τ * u₀ k := by rfl
@[simp, grind =] theorem convectiveFootConst_zero (u₀ : Fin 2 → ℝ) (P : Fin 2 → ℝ) :
    convectiveFootConst u₀ 0 P = P := by rw [convectiveFootConst_def, zero_smul, sub_zero]

/-- **Material-label inversion**: advecting `convectiveFootConst u₀ τ P` downstream by `τ • u₀`
lands at the Eulerian target node `P` (Sec. 4, Fig. 2). -/
@[simp, grind =]
theorem downstreamMaterialPoint_convectiveFootConst (u₀ : Fin 2 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ) :
    downstreamMaterialPoint u₀ τ (convectiveFootConst u₀ τ P) = P := by
  rw [downstreamMaterialPoint_def, convectiveFootConst_def, sub_add_cancel]

/-- Left-inverse counterpart: tracing back from `downstreamMaterialPoint u₀ τ P` recovers `P`. -/
@[simp, grind =]
theorem convectiveFootConst_downstreamMaterialPoint (u₀ : Fin 2 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ) :
    convectiveFootConst u₀ τ (downstreamMaterialPoint u₀ τ P) = P := by
  rw [convectiveFootConst_def, downstreamMaterialPoint_def, add_sub_cancel_right]

/-- Agreement of `eulerConvectiveFoot2D` with `convectiveFootConst` on any uniform-velocity field.
-/
theorem eulerConvectiveFoot2D_eq_convectiveFootConst {Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ)}
    {u₀ : Fin 2 → ℝ} (hu : ∀ Q, primVelocity2D (Wfield Q) = u₀) (τ : ℝ) (P : Fin 2 → ℝ) :
    eulerConvectiveFoot2D Wfield τ P = convectiveFootConst u₀ τ P := by
  rw [eulerConvectiveFoot2D_eq, hu, convectiveFootConst_def]

/-- **Downstream material-label interpretation** (Sec. 4): for $\bm W(x, y, t) =
\widetilde{\bm W}(x - u_0 t, y - v_0 t, t)$, the pure acoustic solution $\widetilde{\bm W}$ at $P$
equals $\bm W$ at `downstreamMaterialPoint ![u₀, v₀] τ P`. -/
theorem movingFrame_eval_downstreamMaterialPoint (Wtilde : ℝ → ℝ → ℝ → Fin 4 → ℝ)
    (u₀ v₀ τ : ℝ) (P : Fin 2 → ℝ) :
    let W := fun x y t ↦ Wtilde (x - u₀ * t) (y - v₀ * t) t
    let Pd := downstreamMaterialPoint ![u₀, v₀] τ P
    W (Pd 0) (Pd 1) τ = Wtilde (P 0) (P 1) τ := by
  dsimp only
  simp only [downstreamMaterialPoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_comm τ u₀, mul_comm τ v₀, add_sub_cancel_right]

/-- **Exact Eulerian recovery from the convective foot** (Sec. 4): for
$\bm W(x, y, t) = \widetilde{\bm W}(x - u_0 t, y - v_0 t, t)$, $\bm W(P_0, P_1, \tau)$ equals
$\widetilde{\bm W}$ evaluated at `convectiveFootConst ![u₀, v₀] τ P`. -/
theorem movingFrame_eval_eq_convectiveFootConst (Wtilde : ℝ → ℝ → ℝ → Fin 4 → ℝ)
    (u₀ v₀ τ : ℝ) (P : Fin 2 → ℝ) :
    let W := fun x y t ↦ Wtilde (x - u₀ * t) (y - v₀ * t) t
    let Pf := convectiveFootConst ![u₀, v₀] τ P
    W (P 0) (P 1) τ = Wtilde (Pf 0) (Pf 1) τ := by
  dsimp only
  simp only [convectiveFootConst_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_comm τ u₀, mul_comm τ v₀]

/-- **Frozen acoustic thermodynamic invariant** (`main_unmarked.tex` Sec. 3.1): for every
solution `W` of
`IsFrozenAcousticSol ρ₀ c₀`, $\partial_t (\rho c_0^2 - p) = 0$ identically. -/
theorem hasDerivAt_frozenAcoustic_thermoInvariant {ρ₀ c₀ : ℝ} {W : ℝ → ℝ → ℝ → Fin 4 → ℝ}
    (hW : IsFrozenAcousticSol ρ₀ c₀ W) (x y t : ℝ) :
    HasDerivAt (fun s ↦ W x y s 0 * c₀ ^ 2 - W x y s 3) 0 t := by
  rcases hW x y t with ⟨wx, wy, wt, _, _, ht, hpde⟩
  have ht' := hasDerivAt_pi.mp ht
  have hcomp : HasDerivAt (fun s ↦ W x y s 0 * c₀ ^ 2 - W x y s 3) (wt 0 * c₀ ^ 2 - wt 3) t :=
    ((ht' 0).mul_const (c₀ ^ 2)).sub (ht' 3)
  have h0 := congr_fun hpde 0
  have h3 := congr_fun hpde 3
  simp only [Pi.add_apply, Pi.zero_apply, linAcousticMatX_mulVec, linAcousticMatY_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h3
  have hzero : wt 0 * c₀ ^ 2 - wt 3 = 0 := by
    have h0' : wt 0 + ρ₀ * wx 1 + ρ₀ * wy 2 = 0 := h0
    have h3' : wt 3 + ρ₀ * c₀ ^ 2 * wx 1 + ρ₀ * c₀ ^ 2 * wy 2 = 0 := by simpa using h3
    linear_combination c₀ ^ 2 * h0' - h3'
  rwa [hzero] at hcomp

/-- Time-constancy of $\rho c_0^2 - p$ along any frozen acoustic solution. -/
theorem frozenAcoustic_thermoInvariant_eq {ρ₀ c₀ : ℝ} {W : ℝ → ℝ → ℝ → Fin 4 → ℝ}
    (hW : IsFrozenAcousticSol ρ₀ c₀ W) (x y t : ℝ) :
    W x y t 0 * c₀ ^ 2 - W x y t 3 = W x y 0 0 * c₀ ^ 2 - W x y 0 3 :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_frozenAcoustic_thermoInvariant hW x y s).differentiableAt)
    (fun s ↦ (hasDerivAt_frozenAcoustic_thermoInvariant hW x y s).deriv) t 0

/-- **Exact frozen-acoustic density recovery** (`main_unmarked.tex` Secs. 3.1 and 4):
$\rho(x, y, t) = \rho(x, y, 0) + (p(x, y, t) - p(x, y, 0)) / c_0^2$ for `c₀ ≠ 0`. -/
theorem frozenAcoustic_rho_eq {ρ₀ c₀ : ℝ} (hc : c₀ ≠ 0) {W : ℝ → ℝ → ℝ → Fin 4 → ℝ}
    (hW : IsFrozenAcousticSol ρ₀ c₀ W) (x y t : ℝ) :
    W x y t 0 = W x y 0 0 + (W x y t 3 - W x y 0 3) / c₀ ^ 2 := by
  have hconst := frozenAcoustic_thermoInvariant_eq hW x y t
  have hc2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]; linarith

end MovingFrameAndInvariant

/-! ### 2. Exact Full-Disk Cell-Center Acoustic Operator and 9-Point Stencil -/

section CellCenterAcoustic

private lemma hasDerivAt_quartic_x_local (c₀ c₁ c₂ c₃ c₄ : Fin 3 → Fin 3 → ℝ)
    (k₁ k₂ k₃ k₄ x y : ℝ) :
    HasDerivAt
      (fun s ↦ q2Eval c₀ s y - (q2Eval c₁ s y * k₁ + (1 / 6) * q2Eval c₂ s y * k₃) +
        ((1 / 2) * q2Eval c₃ s y * k₂ + (1 / 24) * q2Eval c₄ s y * k₄))
      (q2Eval (q2Dx c₀) x y -
        (q2Eval (q2Dx c₁) x y * k₁ + (1 / 6) * q2Eval (q2Dx c₂) x y * k₃) +
        ((1 / 2) * q2Eval (q2Dx c₃) x y * k₂ + (1 / 24) * q2Eval (q2Dx c₄) x y * k₄)) x :=
  (((hasDerivAt_q2Eval_x c₀ x y).sub
    (((hasDerivAt_q2Eval_x c₁ x y).mul_const k₁).add
      (((hasDerivAt_q2Eval_x c₂ x y).const_mul (1 / 6)).mul_const k₃))).add
    ((((hasDerivAt_q2Eval_x c₃ x y).const_mul (1 / 2)).mul_const k₂).add
      (((hasDerivAt_q2Eval_x c₄ x y).const_mul (1 / 24)).mul_const k₄))).congr_deriv (by ring)

private lemma hasDerivAt_quartic_y_local (c₀ c₁ c₂ c₃ c₄ : Fin 3 → Fin 3 → ℝ)
    (k₁ k₂ k₃ k₄ x y : ℝ) :
    HasDerivAt
      (fun s ↦ q2Eval c₀ x s - (q2Eval c₁ x s * k₁ + (1 / 6) * q2Eval c₂ x s * k₃) +
        ((1 / 2) * q2Eval c₃ x s * k₂ + (1 / 24) * q2Eval c₄ x s * k₄))
      (q2Eval (q2Dy c₀) x y -
        (q2Eval (q2Dy c₁) x y * k₁ + (1 / 6) * q2Eval (q2Dy c₂) x y * k₃) +
        ((1 / 2) * q2Eval (q2Dy c₃) x y * k₂ + (1 / 24) * q2Eval (q2Dy c₄) x y * k₄)) y :=
  (((hasDerivAt_q2Eval_y c₀ x y).sub
    (((hasDerivAt_q2Eval_y c₁ x y).mul_const k₁).add
      (((hasDerivAt_q2Eval_y c₂ x y).const_mul (1 / 6)).mul_const k₃))).add
    ((((hasDerivAt_q2Eval_y c₃ x y).const_mul (1 / 2)).mul_const k₂).add
      (((hasDerivAt_q2Eval_y c₄ x y).const_mul (1 / 24)).mul_const k₄))).congr_deriv (by ring)

/-- **Exact 2D Poisson acoustic solution on global $Q_2$ primitive data**: for `ρ₀ ≠ 0` and
`c₀ ≠ 0`, evolving `(u, v, π)` via `poissonAcoustic{U,V,Pi}` and recovering density from the
frozen thermodynamic invariant yields a classical solution of `IsFrozenAcousticSol ρ₀ c₀`. -/
theorem isFrozenAcousticSol_poissonAcoustic_q2Eval {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0)
    (crho cu cv cp : Fin 3 → Fin 3 → ℝ) :
    let cpi : Fin 3 → Fin 3 → ℝ := fun a b ↦ (1 / (ρ₀ * c₀)) * cp a b
    let u := poissonAcousticU (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀
    let v := poissonAcousticV (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀
    let π := poissonAcousticPi (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀
    let W : ℝ → ℝ → ℝ → Fin 4 → ℝ := fun x y t ↦
      ![q2Eval crho x y + (ρ₀ * c₀ * π x y t - q2Eval cp x y) / c₀ ^ 2,
        u x y t, v x y t, ρ₀ * c₀ * π x y t]
    (∀ x y, W x y 0 = ![q2Eval crho x y, q2Eval cu x y, q2Eval cv x y, q2Eval cp x y]) ∧
      IsFrozenAcousticSol ρ₀ c₀ W := by
  intro cpi u v π W
  obtain ⟨h0, hpde⟩ := poissonAcoustic_pde_q2Eval cu cv cpi c₀
  have hcpi_eval : ∀ x y, ρ₀ * c₀ * q2Eval cpi x y = q2Eval cp x y := fun x y ↦ by
    simp only [cpi, q2Eval_smul]; field_simp [hρ, hc]
  refine ⟨fun x y ↦ ?_, fun x y t ↦ ?_⟩
  · rcases h0 x y with ⟨hu0, hv0, hpi0⟩
    ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl
    · dsimp [W]; rw [show π x y 0 = q2Eval cpi x y from hpi0, hcpi_eval x y]; simp
    · exact hu0
    · exact hv0
    · dsimp [W]; rw [show π x y 0 = q2Eval cpi x y from hpi0, hcpi_eval x y]
  · rcases hpde x y t with ⟨ux, vy, πx, πy, ut, vt, πt, hux, hvy, hπx, hπy, hut, hvt, hπt,
      heq1, heq2, heq3⟩
    have hρx := hasDerivAt_q2Eval_x crho x y
    have hρy := hasDerivAt_q2Eval_y crho x y
    have hpx := hasDerivAt_q2Eval_x cp x y
    have hpy := hasDerivAt_q2Eval_y cp x y
    let d : Fin 3 → Fin 3 → ℝ := fun a b ↦ q2Dx cu a b + q2Dy cv a b
    let uy := q2Eval (q2Dy cu) x y -
      (q2Eval (q2Dy (q2Dx cpi)) x y * (c₀ * t) +
        (1 / 6) * q2Eval (q2Dy (q2Lap (q2Dx cpi))) x y * (c₀ * t) ^ 3) +
      ((1 / 2) * q2Eval (q2Dy (q2Dx d)) x y * (c₀ * t) ^ 2 +
        (1 / 24) * q2Eval (q2Dy (q2Lap (q2Dx d))) x y * (c₀ * t) ^ 4)
    let vx := q2Eval (q2Dx cv) x y -
      (q2Eval (q2Dx (q2Dy cpi)) x y * (c₀ * t) +
        (1 / 6) * q2Eval (q2Dx (q2Lap (q2Dy cpi))) x y * (c₀ * t) ^ 3) +
      ((1 / 2) * q2Eval (q2Dx (q2Dy d)) x y * (c₀ * t) ^ 2 +
        (1 / 24) * q2Eval (q2Dx (q2Lap (q2Dy d))) x y * (c₀ * t) ^ 4)
    have huy : HasDerivAt (fun s ↦ u x s t) uy y := by
      dsimp only [u]; simp_rw [poissonAcousticU_q2Eval]
      exact hasDerivAt_quartic_y_local cu (q2Dx cpi) (q2Lap (q2Dx cpi)) (q2Dx d)
        (q2Lap (q2Dx d)) (c₀ * t) ((c₀ * t) ^ 2) ((c₀ * t) ^ 3) ((c₀ * t) ^ 4) x y
    have hvx : HasDerivAt (fun s ↦ v s y t) vx x := by
      dsimp only [v]; simp_rw [poissonAcousticV_q2Eval]
      exact hasDerivAt_quartic_x_local cv (q2Dy cpi) (q2Lap (q2Dy cpi)) (q2Dy d)
        (q2Lap (q2Dy d)) (c₀ * t) ((c₀ * t) ^ 2) ((c₀ * t) ^ 3) ((c₀ * t) ^ 4) x y
    let wx : Fin 4 → ℝ :=
      ![q2Eval (q2Dx crho) x y + (ρ₀ * c₀ * πx - q2Eval (q2Dx cp) x y) / c₀ ^ 2,
        ux, vx, ρ₀ * c₀ * πx]
    let wy : Fin 4 → ℝ :=
      ![q2Eval (q2Dy crho) x y + (ρ₀ * c₀ * πy - q2Eval (q2Dy cp) x y) / c₀ ^ 2,
        uy, vy, ρ₀ * c₀ * πy]
    let wt : Fin 4 → ℝ := ![ρ₀ * c₀ * πt / c₀ ^ 2, ut, vt, ρ₀ * c₀ * πt]
    refine ⟨wx, wy, wt, ?_, ?_, ?_, ?_⟩
    · refine hasDerivAt_pi.mpr fun i ↦ ?_; rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact hρx.add ((((hπx.const_mul (ρ₀ * c₀)).sub hpx).div_const (c₀ ^ 2)))
      · exact hux
      · exact hvx
      · exact hπx.const_mul (ρ₀ * c₀)
    · refine hasDerivAt_pi.mpr fun i ↦ ?_; rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact hρy.add ((((hπy.const_mul (ρ₀ * c₀)).sub hpy).div_const (c₀ ^ 2)))
      · exact huy
      · exact hvy
      · exact hπy.const_mul (ρ₀ * c₀)
    · refine hasDerivAt_pi.mpr fun i ↦ ?_; rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact (((hπt.const_mul (ρ₀ * c₀)).sub_const (q2Eval cp x y)).div_const
          (c₀ ^ 2)).const_add (q2Eval crho x y)
      · exact hut
      · exact hvt
      · exact hπt.const_mul (ρ₀ * c₀)
    · ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp only [Pi.add_apply, Pi.zero_apply, linAcousticMatX_mulVec, linAcousticMatY_mulVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, wx, wy, wt]
      · have h1 : ρ₀ * c₀ * πt / c₀ ^ 2 + ρ₀ * ux + ρ₀ * vy =
            (ρ₀ / c₀) * (πt + c₀ * (ux + vy)) := by field_simp [hc]; ring
        rw [h1, heq3, mul_zero]
      · have h1 : ut + (ρ₀ * c₀ * πx) / ρ₀ + 0 = ut + c₀ * πx := by field_simp [hρ]; ring
        simpa using h1.trans heq1
      · have h1 : vt + 0 + (ρ₀ * c₀ * πy) / ρ₀ = vt + c₀ * πy := by field_simp [hρ]; ring
        simpa using h1.trans heq2
      · have h1 : ρ₀ * c₀ * πt + ρ₀ * c₀ ^ 2 * ux + ρ₀ * c₀ ^ 2 * vy =
            ρ₀ * c₀ * (πt + c₀ * (ux + vy)) := by ring
        rw [h1, heq3, mul_zero]

/-- Conversion from 9 scalar nodal values on $[-h/2, h/2]^2$ to monomial coefficients for
`AcousticWave.q2Eval`. -/
def q2NodalToCoeffs (h : ℝ) (nodal : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  (match a, b with
    | 0, 0 => nodal 1 1 | 1, 0 => (nodal 2 1 - nodal 0 1) / 2
    | 0, 1 => (nodal 1 2 - nodal 1 0) / 2 | 2, 0 => (nodal 2 1 - 2 * nodal 1 1 + nodal 0 1) / 2
    | 0, 2 => (nodal 1 2 - 2 * nodal 1 1 + nodal 1 0) / 2
    | 1, 1 => (nodal 2 2 - nodal 2 0 - nodal 0 2 + nodal 0 0) / 4
    | 2, 1 => ((nodal 2 2 - 2 * nodal 1 2 + nodal 0 2) -
        (nodal 2 0 - 2 * nodal 1 0 + nodal 0 0)) / 4
    | 1, 2 => ((nodal 2 2 - 2 * nodal 2 1 + nodal 2 0) -
        (nodal 0 2 - 2 * nodal 0 1 + nodal 0 0)) / 4
    | 2, 2 => ((nodal 2 2 + nodal 2 0 + nodal 0 2 + nodal 0 0) -
        2 * (nodal 2 1 + nodal 0 1 + nodal 1 2 + nodal 1 0) + 4 * nodal 1 1) / 4) *
    (2 / h) ^ ((a : ℕ) + (b : ℕ))

/-- Exact polynomial bridge `q2Reconstruct nodal (2 * x / h) (2 * y / h) =
q2Eval (q2NodalToCoeffs h nodal) x y` for `h ≠ 0`. -/
theorem q2Reconstruct_scaled_eq_q2Eval {h : ℝ} (hh : h ≠ 0) (nodal : Fin 3 → Fin 3 → ℝ)
    (x y : ℝ) :
    q2Reconstruct nodal (2 * x / h) (2 * y / h) = q2Eval (q2NodalToCoeffs h nodal) x y := by
  simp only [q2Reconstruct_def, q2Eval_def, q2NodalToCoeffs, Fin.sum_univ_three,
    lagrangeQuadBasis_zero, lagrangeQuadBasis_one, lagrangeQuadBasis_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, div_pow, smul_eq_mul]
  field_simp [hh]; ring

/-- Exact cell-center full-disk acoustic point update $\bm W_{c,\mathrm{ac}}^{n+\tau}$ on
$[-h/2, h/2]^2$ for a 9-node primitive cell array `Wnodal` at acoustic Courant number
$\nu = c_0 \tau / h$ (`main_unmarked.tex` Sec. 4). -/
def cellCenterAcousticUpdate (ρ₀ c₀ h ν : ℝ)
    (Wnodal : Fin 3 → Fin 3 → (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  let u₀ : ℝ → ℝ → ℝ := fun x y ↦ q2Reconstruct (fun a b ↦ Wnodal a b 1) (2 * x / h) (2 * y / h)
  let v₀ : ℝ → ℝ → ℝ := fun x y ↦ q2Reconstruct (fun a b ↦ Wnodal a b 2) (2 * x / h) (2 * y / h)
  let π₀ : ℝ → ℝ → ℝ := fun x y ↦
    q2Reconstruct (fun a b ↦ Wnodal a b 3) (2 * x / h) (2 * y / h) / (ρ₀ * c₀)
  let t := ν * h / c₀
  let pAc := ρ₀ * c₀ * poissonAcousticPi u₀ v₀ π₀ c₀ 0 0 t
  ![Wnodal 1 1 0 + (pAc - Wnodal 1 1 3) / c₀ ^ 2, poissonAcousticU u₀ v₀ π₀ c₀ 0 0 t,
    poissonAcousticV u₀ v₀ π₀ c₀ 0 0 t, pAc]

/-- Definitional equation for `cellCenterAcousticUpdate`. -/
theorem cellCenterAcousticUpdate_def (ρ₀ c₀ h ν : ℝ)
    (Wnodal : Fin 3 → Fin 3 → (Fin 4 → ℝ)) :
    cellCenterAcousticUpdate ρ₀ c₀ h ν Wnodal =
      let u₀ : ℝ → ℝ → ℝ :=
        fun x y ↦ q2Reconstruct (fun a b ↦ Wnodal a b 1) (2 * x / h) (2 * y / h)
      let v₀ : ℝ → ℝ → ℝ :=
        fun x y ↦ q2Reconstruct (fun a b ↦ Wnodal a b 2) (2 * x / h) (2 * y / h)
      let π₀ : ℝ → ℝ → ℝ := fun x y ↦
        q2Reconstruct (fun a b ↦ Wnodal a b 3) (2 * x / h) (2 * y / h) / (ρ₀ * c₀)
      let t := ν * h / c₀
      let pAc := ρ₀ * c₀ * poissonAcousticPi u₀ v₀ π₀ c₀ 0 0 t
      ![Wnodal 1 1 0 + (pAc - Wnodal 1 1 3) / c₀ ^ 2, poissonAcousticU u₀ v₀ π₀ c₀ 0 0 t,
        poissonAcousticV u₀ v₀ π₀ c₀ 0 0 t, pAc] := by rfl

private abbrev nDx (f : Fin 3 → Fin 3 → ℝ) : ℝ := f 2 1 - f 0 1
private abbrev nDy (f : Fin 3 → Fin 3 → ℝ) : ℝ := f 1 2 - f 1 0
private abbrev nDxx (f : Fin 3 → Fin 3 → ℝ) : ℝ := f 2 1 - 2 * f 1 1 + f 0 1
private abbrev nDyy (f : Fin 3 → Fin 3 → ℝ) : ℝ := f 1 2 - 2 * f 1 1 + f 1 0
private abbrev nDxy (f : Fin 3 → Fin 3 → ℝ) : ℝ := f 2 2 - f 2 0 - f 0 2 + f 0 0
private abbrev nDxxy (f : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (f 2 2 - 2 * f 1 2 + f 0 2) - (f 2 0 - 2 * f 1 0 + f 0 0)
private abbrev nDxyy (f : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (f 2 2 - 2 * f 2 1 + f 2 0) - (f 0 2 - 2 * f 0 1 + f 0 0)
private abbrev nDxxyy (f : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (f 2 2 + f 2 0 + f 0 2 + f 0 0) - 2 * (f 2 1 + f 0 1 + f 1 2 + f 1 0) + 4 * f 1 1

/-- **Explicit closed-form 9-point full-disk acoustic stencil** for `cellCenterAcousticUpdate`
in terms of the cell's 9 primitive nodal values and acoustic Courant number $\nu = c_0 \tau / h$
(`ρ₀ ≠ 0`, `c₀ ≠ 0`, `h ≠ 0`, Sec. 4). -/
theorem cellCenterAcousticUpdate_stencil {ρ₀ c₀ h ν : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0)
    (hh : h ≠ 0) (Wnodal : Fin 3 → Fin 3 → (Fin 4 → ℝ)) :
    let uN : Fin 3 → Fin 3 → ℝ := fun a b ↦ Wnodal a b 1
    let vN : Fin 3 → Fin 3 → ℝ := fun a b ↦ Wnodal a b 2
    let pN : Fin 3 → Fin 3 → ℝ := fun a b ↦ Wnodal a b 3
    let Z₀ := ρ₀ * c₀
    let uAc := uN 1 1 -
      (1 / Z₀) * (ν * (pN 2 1 - pN 0 1) +
        (2 / 3) * ν ^ 3 * ((pN 2 2 - 2 * pN 2 1 + pN 2 0) -
          (pN 0 2 - 2 * pN 0 1 + pN 0 0))) +
      2 * ν ^ 2 * (uN 2 1 - 2 * uN 1 1 + uN 0 1) +
      (2 / 3) * ν ^ 4 * ((uN 2 2 + uN 2 0 + uN 0 2 + uN 0 0) -
        2 * (uN 2 1 + uN 0 1 + uN 1 2 + uN 1 0) + 4 * uN 1 1) +
      (1 / 2) * ν ^ 2 * (vN 2 2 - vN 2 0 - vN 0 2 + vN 0 0)
    let vAc := vN 1 1 -
      (1 / Z₀) * (ν * (pN 1 2 - pN 1 0) +
        (2 / 3) * ν ^ 3 * ((pN 2 2 - 2 * pN 1 2 + pN 0 2) -
          (pN 2 0 - 2 * pN 1 0 + pN 0 0))) +
      2 * ν ^ 2 * (vN 1 2 - 2 * vN 1 1 + vN 1 0) +
      (2 / 3) * ν ^ 4 * ((vN 2 2 + vN 2 0 + vN 0 2 + vN 0 0) -
        2 * (vN 2 1 + vN 0 1 + vN 1 2 + vN 1 0) + 4 * vN 1 1) +
      (1 / 2) * ν ^ 2 * (uN 2 2 - uN 2 0 - uN 0 2 + uN 0 0)
    let pAc := pN 1 1 +
      2 * ν ^ 2 * ((pN 2 1 - 2 * pN 1 1 + pN 0 1) + (pN 1 2 - 2 * pN 1 1 + pN 1 0)) +
      (4 / 3) * ν ^ 4 * ((pN 2 2 + pN 2 0 + pN 0 2 + pN 0 0) -
        2 * (pN 2 1 + pN 0 1 + pN 1 2 + pN 1 0) + 4 * pN 1 1) -
      Z₀ * (ν * ((uN 2 1 - uN 0 1) + (vN 1 2 - vN 1 0)) +
        (2 / 3) * ν ^ 3 * (((uN 2 2 - 2 * uN 2 1 + uN 2 0) -
          (uN 0 2 - 2 * uN 0 1 + uN 0 0)) +
          ((vN 2 2 - 2 * vN 1 2 + vN 0 2) - (vN 2 0 - 2 * vN 1 0 + vN 0 0))))
    cellCenterAcousticUpdate ρ₀ c₀ h ν Wnodal =
      ![Wnodal 1 1 0 + (pAc - pN 1 1) / c₀ ^ 2, uAc, vAc, pAc] := by
  intro uN vN pN
  let cu := q2NodalToCoeffs h uN
  let cv := q2NodalToCoeffs h vN
  let cp := q2NodalToCoeffs h pN
  let cpi : Fin 3 → Fin 3 → ℝ := fun a b ↦ (1 / (ρ₀ * c₀)) * cp a b
  have hu : (fun x y ↦ q2Reconstruct uN (2 * x / h) (2 * y / h)) = q2Eval cu :=
    funext fun x ↦ funext fun y ↦ q2Reconstruct_scaled_eq_q2Eval hh uN x y
  have hv : (fun x y ↦ q2Reconstruct vN (2 * x / h) (2 * y / h)) = q2Eval cv :=
    funext fun x ↦ funext fun y ↦ q2Reconstruct_scaled_eq_q2Eval hh vN x y
  have hpi : (fun x y ↦ q2Reconstruct pN (2 * x / h) (2 * y / h) / (ρ₀ * c₀)) = q2Eval cpi := by
    ext x y
    rw [q2Reconstruct_scaled_eq_q2Eval hh pN x y,
      show cpi = fun a b ↦ (1 / (ρ₀ * c₀)) * cp a b from rfl, q2Eval_smul]; ring
  have hc₀t : c₀ * (ν * h / c₀) = ν * h := mul_div_cancel₀ _ hc
  have hu0 : poissonAcousticU (fun x y ↦ q2Reconstruct uN (2 * x / h) (2 * y / h))
      (fun x y ↦ q2Reconstruct vN (2 * x / h) (2 * y / h))
      (fun x y ↦ q2Reconstruct pN (2 * x / h) (2 * y / h) / (ρ₀ * c₀)) c₀ 0 0 (ν * h / c₀) =
      uN 1 1 - (1 / (ρ₀ * c₀)) * (ν * nDx pN + (2 / 3) * ν ^ 3 * nDxyy pN) +
        2 * ν ^ 2 * nDxx uN + (2 / 3) * ν ^ 4 * nDxxyy uN +
        (1 / 2) * ν ^ 2 * nDxy vN := by
    rw [hu, hv, hpi, poissonAcousticU_q2Eval, hc₀t]
    simp only [cu, cv, cp, cpi, q2NodalToCoeffs, q2Eval_def, q2Lap_def, q2Dx_def, q2Dy_def,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, div_pow, mul_pow]
    field_simp [hρ, hc, hh]; ring
  have hv0 : poissonAcousticV (fun x y ↦ q2Reconstruct uN (2 * x / h) (2 * y / h))
      (fun x y ↦ q2Reconstruct vN (2 * x / h) (2 * y / h))
      (fun x y ↦ q2Reconstruct pN (2 * x / h) (2 * y / h) / (ρ₀ * c₀)) c₀ 0 0 (ν * h / c₀) =
      vN 1 1 - (1 / (ρ₀ * c₀)) * (ν * nDy pN + (2 / 3) * ν ^ 3 * nDxxy pN) +
        2 * ν ^ 2 * nDyy vN + (2 / 3) * ν ^ 4 * nDxxyy vN +
        (1 / 2) * ν ^ 2 * nDxy uN := by
    rw [hu, hv, hpi, poissonAcousticV_q2Eval, hc₀t]
    simp only [cu, cv, cp, cpi, q2NodalToCoeffs, q2Eval_def, q2Lap_def, q2Dx_def, q2Dy_def,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, div_pow, mul_pow]
    field_simp [hρ, hc, hh]; ring
  have hp0 : ρ₀ * c₀ * poissonAcousticPi (fun x y ↦ q2Reconstruct uN (2 * x / h) (2 * y / h))
      (fun x y ↦ q2Reconstruct vN (2 * x / h) (2 * y / h))
      (fun x y ↦ q2Reconstruct pN (2 * x / h) (2 * y / h) / (ρ₀ * c₀)) c₀ 0 0 (ν * h / c₀) =
      pN 1 1 + 2 * ν ^ 2 * (nDxx pN + nDyy pN) + (4 / 3) * ν ^ 4 * nDxxyy pN -
        (ρ₀ * c₀) * (ν * (nDx uN + nDy vN) + (2 / 3) * ν ^ 3 * (nDxyy uN + nDxxy vN)) := by
    rw [hu, hv, hpi, poissonAcousticPi_q2Eval, hc₀t]
    simp only [cu, cv, cp, cpi, q2NodalToCoeffs, q2Eval_def, q2Lap_def, q2Dx_def, q2Dy_def,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, div_pow, mul_pow]
    field_simp [hρ, hc, hh]; ring
  simp only [cellCenterAcousticUpdate, uN, vN, pN, hu0, hv0, hp0]

/-- **Exact constant-state preservation** of `cellCenterAcousticUpdate` (`ρ₀ ≠ 0`, `c₀ ≠ 0`):
on any uniform 9-node cell array `(a, b) ↦ W₀`, the full-disk cell-center acoustic operator
returns `W₀` identically for all `h` and `ν` (Sec. 4). -/
@[simp]
theorem cellCenterAcousticUpdate_const {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0)
    (h ν : ℝ) (W₀ : Fin 4 → ℝ) :
    cellCenterAcousticUpdate ρ₀ c₀ h ν (fun _ _ ↦ W₀) = W₀ := by
  have hZ : ρ₀ * c₀ ≠ 0 := mul_ne_zero hρ hc
  rw [cellCenterAcousticUpdate_def]
  simp only [q2Reconstruct_const, poissonAcousticU_const, poissonAcousticV_const,
    poissonAcousticPi_const, mul_div_cancel₀ _ hZ, sub_self, zero_div, add_zero]
  ext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> rfl

/-- **Exact agreement of `cellCenterAcousticUpdate` with 2D Poisson acoustic evolution on global
$Q_2$ initial data**: sampling `(q2Eval crho, q2Eval cu, q2Eval cv, q2Eval cp)` at the 9 cell nodes
`(nodeRef a * (h / 2), nodeRef b * (h / 2))` of $[-h/2, h/2]^2$ reproduces the exact PDE solution of
`isFrozenAcousticSol_poissonAcoustic_q2Eval` at `(0, 0, ν * h / c₀)`. -/
theorem cellCenterAcousticUpdate_eq_q2Eval {ρ₀ c₀ h ν : ℝ} (_hρ : ρ₀ ≠ 0) (_hc : c₀ ≠ 0)
    (hh : h ≠ 0) (crho cu cv cp : Fin 3 → Fin 3 → ℝ) :
    let cpi : Fin 3 → Fin 3 → ℝ := fun a b ↦ (1 / (ρ₀ * c₀)) * cp a b
    let u := poissonAcousticU (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀
    let v := poissonAcousticV (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀
    let π := poissonAcousticPi (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀
    let W : ℝ → ℝ → ℝ → Fin 4 → ℝ := fun x y t ↦
      ![q2Eval crho x y + (ρ₀ * c₀ * π x y t - q2Eval cp x y) / c₀ ^ 2,
        u x y t, v x y t, ρ₀ * c₀ * π x y t]
    let Wnodal : Fin 3 → Fin 3 → (Fin 4 → ℝ) := fun a b ↦
      ![q2Eval crho (nodeRef a * (h / 2)) (nodeRef b * (h / 2)),
        q2Eval cu (nodeRef a * (h / 2)) (nodeRef b * (h / 2)),
        q2Eval cv (nodeRef a * (h / 2)) (nodeRef b * (h / 2)),
        q2Eval cp (nodeRef a * (h / 2)) (nodeRef b * (h / 2))]
    cellCenterAcousticUpdate ρ₀ c₀ h ν Wnodal = W 0 0 (ν * h / c₀) := by
  intro cpi u v π W Wnodal
  have hrec : ∀ c : Fin 3 → Fin 3 → ℝ,
      (fun x y ↦ q2Reconstruct (fun a b ↦ q2Eval c (nodeRef a * (h / 2)) (nodeRef b * (h / 2)))
        (2 * x / h) (2 * y / h)) = q2Eval c := fun c ↦ by
    ext x y
    simp only [q2Reconstruct_def, q2Eval_def, nodeRef_zero, nodeRef_one, nodeRef_two,
      lagrangeQuadBasis_zero, lagrangeQuadBasis_one, lagrangeQuadBasis_two,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul]
    field_simp [hh]; ring
  have hpi : (fun x y ↦
      q2Reconstruct (fun a b ↦ q2Eval cp (nodeRef a * (h / 2)) (nodeRef b * (h / 2)))
        (2 * x / h) (2 * y / h) / (ρ₀ * c₀)) = q2Eval cpi := by
    ext x y
    rw [congr_fun (congr_fun (hrec cp) x) y,
      show cpi = fun a b ↦ (1 / (ρ₀ * c₀)) * cp a b from rfl, q2Eval_smul]; ring
  simp only [cellCenterAcousticUpdate, Wnodal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    hrec cu, hrec cv, hpi, nodeRef_one, zero_mul, W, u, v, π]

/-- Thermodynamic density-pressure relation of the cell-center acoustic increment. -/
theorem cellCenterAcousticUpdate_sub_zero (ρ₀ c₀ h ν : ℝ)
    (Wnodal : Fin 3 → Fin 3 → (Fin 4 → ℝ)) :
    (cellCenterAcousticUpdate ρ₀ c₀ h ν Wnodal - Wnodal 1 1) 0 =
      (cellCenterAcousticUpdate ρ₀ c₀ h ν Wnodal - Wnodal 1 1) 3 / c₀ ^ 2 := by
  simp only [cellCenterAcousticUpdate_def, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_sub_cancel_left]

/-- Non-triviality on a linear velocity gradient: `cellCenterAcousticUpdate` produces a strictly
nonzero acoustic compression increment on `Wnodal a b = ![1, a, 0, 1]` at `ν = 1 / 4`. -/
theorem cellCenterAcousticUpdate_nontrivial :
    let Wnodal : Fin 3 → Fin 3 → (Fin 4 → ℝ) := fun a _ ↦ ![1, (a : ℝ), 0, 1]
    cellCenterAcousticUpdate 1 1 1 (1 / 4) Wnodal = ![1 / 2, 1, 0, 1 / 2] ∧
    cellCenterAcousticUpdate 1 1 1 (1 / 4) Wnodal - Wnodal 1 1 ≠ 0 := by
  intro Wnodal
  have heq : cellCenterAcousticUpdate 1 1 1 (1 / 4) Wnodal = ![1 / 2, 1, 0, 1 / 2] := by
    rw [cellCenterAcousticUpdate_stencil one_ne_zero one_ne_zero one_ne_zero]
    ext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [Wnodal] <;> norm_num
  refine ⟨heq, fun hsub ↦ ?_⟩
  have h0 := congr_fun hsub 0
  rw [heq] at h0
  simp only [Wnodal, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero] at h0
  norm_num at h0

end CellCenterAcoustic

end Papers.arxiv_2605_12915

end
