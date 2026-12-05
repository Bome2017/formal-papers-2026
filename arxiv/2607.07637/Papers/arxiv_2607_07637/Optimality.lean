module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C G Krishnanunni, Thomas Scott, Tan
   Bui-Thanh, "An optimal control approach for neural network architecture adaptation with a
   posteriori error estimation", arXiv:2607.07637 (v1), https://arxiv.org/abs/2607.07637v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07637.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order Optimality Conditions, Integration by Parts, and Calculus of Variations

Rigorous variational calculus for the continuous-depth ResNet optimal control Lagrangian on
`[t₁, t_T]`, establishing the directional derivative formula, 1D integration by parts, a smooth
bump-function Fundamental Lemma of Calculus of Variations, and the equivalence between weak
first-order stationarity and the forward/adjoint ODE optimality systems.

## Main declarations

* Continuity of adjoint Jacobians: `continuousOn_dSigmaDxTranspose`,
  `continuousOn_dSigmaDWTranspose`, `continuousOn_dSigmaDbTranspose`.
* Line differentiation & continuity of the DWR Lagrangian: `hasDerivAt_lagrangian_line`,
  `continuous_lagrangianDeriv_line`.
* Integration by parts & Fundamental Lemma: `integral_inner_deriv_eq_sub`,
  `fundamental_lemma_cal_var_Icc`.
* Weak/strong optimality equivalences: `weak_forward_iff_forward_ode`,
  `lagrangianDeriv_x_eq_weak_form_x`, `weak_form_x_iff_adjoint_ode`,
  `IsFirstOrderOptimal`, `IsFirstOrderOptimalTrue`, `IsFirstOrderOptimalFem`,
  `first_order_true_iff_opt_system`, `first_order_fem_iff_opt_system`.

## Source correspondence

* `main.tex`:
  `\label{first_order_discrete}`, `\label{adjoint_fem}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07637

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Interval

/-! ### 1. Continuity of Adjoint Jacobian Actions and State-Control Compositions -/

section ContinuityHelpers

private lemma continuousOn_sum {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {t : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_matMulVec {X : Type*} [TopologicalSpace X] {m n : ℕ} {s : Set X}
    {W : X → Matrix (Fin m) (Fin n) ℝ} {x : X → EuclideanSpace ℝ (Fin n)}
    (hW : ContinuousOn W s) (hx : ContinuousOn x s) :
    ContinuousOn (fun r ↦ Matrix.toEuclideanLin (W r) (x r)) s := by
  let e : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap
  have heq : (fun r ↦ Matrix.toEuclideanLin (W r) (x r)) =
      fun r ↦ e (fun i ↦ ∑ j : Fin n, W r i j * x r j) := by
    ext r i
    simp [e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine e.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  refine continuousOn_sum Finset.univ fun j _ ↦ ?_
  have hmat : ContinuousOn (fun r ↦ W r i j) s :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hW)
  have hvec : ContinuousOn (fun r ↦ x r j) s :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn hx
  exact hmat.mul hvec

private lemma continuousOn_adjoint_apply {X : Type*} [TopologicalSpace X] {n₁ : ℕ} {s : Set X}
    {L : X → (EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin n₁))}
    {z : X → EuclideanSpace ℝ (Fin n₁)}
    (hL : ContinuousOn L s) (hz : ContinuousOn z s) :
    ContinuousOn (fun r ↦ (L r).adjoint (z r)) s := by
  have hadj : ContinuousOn (fun r ↦ (L r).adjoint) s :=
    (ContinuousLinearMap.adjoint :
      (EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin n₁)) ≃ₗᵢ⋆[ℝ]
        (EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin n₁))).continuous.comp_continuousOn
      hL
  exact hadj.clm_apply hz

/-- `r ↦ dSigmaDxTranspose σVec (W r) (x r) (b r) (z r)` is continuous on `s` when `σVec` is `C¹`
and `W, x, b, z` are continuous on `s`. -/
theorem continuousOn_dSigmaDxTranspose {n₁ : ℕ} {s : Set ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {x b z : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hσ : ContDiff ℝ 1 σVec) (hW : ContinuousOn W s)
    (hx : ContinuousOn x s) (hb : ContinuousOn b s) (hz : ContinuousOn z s) :
    ContinuousOn (fun r ↦ dSigmaDxTranspose σVec (W r) (x r) (b r) (z r)) s := by
  have heq : (fun r ↦ dSigmaDxTranspose σVec (W r) (x r) (b r) (z r)) =
      fun r ↦ Matrix.toEuclideanLin (W r)ᵀ
        ((fderiv ℝ σVec (Matrix.toEuclideanLin (W r) (x r) + b r)).adjoint (z r)) :=
    funext fun r ↦ dSigmaDxTranspose_def _ _ _ _ _
  rw [heq]
  have hWT : ContinuousOn (fun r ↦ (W r)ᵀ) s := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    exact (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hW)
  have harg : ContinuousOn (fun r ↦ Matrix.toEuclideanLin (W r) (x r) + b r) s :=
    (continuousOn_matMulVec hW hx).add hb
  have hL : ContinuousOn (fun r ↦ fderiv ℝ σVec (Matrix.toEuclideanLin (W r) (x r) + b r)) s :=
    (hσ.continuous_fderiv (by simp)).comp_continuousOn harg
  exact continuousOn_matMulVec hWT (continuousOn_adjoint_apply hL hz)

/-- `r ↦ dSigmaDWTranspose σVec (W r) (x r) (b r) (z r)` is continuous on `s` when `σVec` is `C¹`
and `W, x, b, z` are continuous on `s`. -/
theorem continuousOn_dSigmaDWTranspose {n₁ : ℕ} {s : Set ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {x b z : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hσ : ContDiff ℝ 1 σVec) (hW : ContinuousOn W s)
    (hx : ContinuousOn x s) (hb : ContinuousOn b s) (hz : ContinuousOn z s) :
    ContinuousOn (fun r ↦ dSigmaDWTranspose σVec (W r) (x r) (b r) (z r)) s := by
  have heq : (fun r ↦ dSigmaDWTranspose σVec (W r) (x r) (b r) (z r)) =
      fun r ↦ Matrix.vecMulVec
        ((fderiv ℝ σVec (Matrix.toEuclideanLin (W r) (x r) + b r)).adjoint (z r)) (x r) :=
    funext fun r ↦ dSigmaDWTranspose_def _ _ _ _ _
  rw [heq]
  have harg : ContinuousOn (fun r ↦ Matrix.toEuclideanLin (W r) (x r) + b r) s :=
    (continuousOn_matMulVec hW hx).add hb
  have hL : ContinuousOn (fun r ↦ fderiv ℝ σVec (Matrix.toEuclideanLin (W r) (x r) + b r)) s :=
    (hσ.continuous_fderiv (by simp)).comp_continuousOn harg
  have hadj := continuousOn_adjoint_apply hL hz
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hi : ContinuousOn (fun r ↦
      ((fderiv ℝ σVec (Matrix.toEuclideanLin (W r) (x r) + b r)).adjoint (z r)) i) s :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n₁) →L[ℝ] ℝ).continuous.comp_continuousOn hadj
  have hj : ContinuousOn (fun r ↦ x r j) s :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n₁) →L[ℝ] ℝ).continuous.comp_continuousOn hx
  simp only [Matrix.vecMulVec_apply]
  exact ContinuousOn.mul hi hj

/-- `r ↦ dSigmaDbTranspose σVec (W r) (x r) (b r) (z r)` is continuous on `s` when `σVec` is `C¹`
and `W, x, b, z` are continuous on `s`. -/
theorem continuousOn_dSigmaDbTranspose {n₁ : ℕ} {s : Set ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {x b z : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hσ : ContDiff ℝ 1 σVec) (hW : ContinuousOn W s)
    (hx : ContinuousOn x s) (hb : ContinuousOn b s) (hz : ContinuousOn z s) :
    ContinuousOn (fun r ↦ dSigmaDbTranspose σVec (W r) (x r) (b r) (z r)) s := by
  have heq : (fun r ↦ dSigmaDbTranspose σVec (W r) (x r) (b r) (z r)) =
      fun r ↦ (fderiv ℝ σVec (Matrix.toEuclideanLin (W r) (x r) + b r)).adjoint (z r) :=
    funext fun r ↦ dSigmaDbTranspose_def _ _ _ _ _
  rw [heq]
  have harg : ContinuousOn (fun r ↦ Matrix.toEuclideanLin (W r) (x r) + b r) s :=
    (continuousOn_matMulVec hW hx).add hb
  have hL : ContinuousOn (fun r ↦ fderiv ℝ σVec (Matrix.toEuclideanLin (W r) (x r) + b r)) s :=
    (hσ.continuous_fderiv (by simp)).comp_continuousOn harg
  exact continuousOn_adjoint_apply hL hz

end ContinuityHelpers

/-! ### 2. Directional Derivative and Continuity of the DWR Lagrangian Along Lines -/

section LagrangianVariation

private lemma hasDerivAt_matVec_line {n₁ : ℕ}
    (W₀ δW : Matrix (Fin n₁) (Fin n₁) ℝ) (x₀ δx b₀ δb : EuclideanSpace ℝ (Fin n₁)) (τ : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Matrix.toEuclideanLin (W₀ + u • δW) (x₀ + u • δx) + (b₀ + u • δb))
      (Matrix.toEuclideanLin (W₀ + τ • δW) δx + Matrix.toEuclideanLin δW (x₀ + τ • δx) + δb) τ := by
  let v₀ := Matrix.toEuclideanLin W₀ x₀ + b₀
  let v₁ := Matrix.toEuclideanLin W₀ δx + Matrix.toEuclideanLin δW x₀ + δb
  let v₂ := Matrix.toEuclideanLin δW δx
  have hMadd : ∀ (A B : Matrix (Fin n₁) (Fin n₁) ℝ) (v : EuclideanSpace ℝ (Fin n₁)),
      Matrix.toEuclideanLin (A + B) v =
        Matrix.toEuclideanLin A v + Matrix.toEuclideanLin B v := fun A B v ↦ by
    ext i; simp [Matrix.toLpLin_apply]
  have hMsmul : ∀ (c : ℝ) (A : Matrix (Fin n₁) (Fin n₁) ℝ) (v : EuclideanSpace ℝ (Fin n₁)),
      Matrix.toEuclideanLin (c • A) v = c • Matrix.toEuclideanLin A v := fun c A v ↦ by
    ext i; simp [Matrix.toLpLin_apply]
  have heq : (fun u : ℝ ↦ Matrix.toEuclideanLin (W₀ + u • δW) (x₀ + u • δx) + (b₀ + u • δb)) =
      fun u : ℝ ↦ v₀ + u • v₁ + (u ^ 2) • v₂ := by
    ext u i
    rw [hMadd, hMsmul, map_add, map_add, map_smul, map_smul]
    simp only [v₀, v₁, v₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hd : HasDerivAt (fun u : ℝ ↦ v₀ + u • v₁ + (u ^ 2) • v₂)
      (v₁ + (2 * τ) • v₂) τ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ v₀ + u • v₁) v₁ τ := by
      simpa using ((hasDerivAt_id τ).smul_const v₁).const_add v₀
    have h2 : HasDerivAt (fun u : ℝ ↦ (u ^ 2) • v₂) ((2 * τ) • v₂) τ := by
      simpa using (hasDerivAt_pow 2 τ).smul_const v₂
    exact h1.add h2
  rw [heq]
  convert hd using 1
  ext i
  rw [hMadd, hMsmul, map_add, map_smul]
  simp only [v₁, v₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private def lagIntegrand {N n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x₀ δx b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁))
    (W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) (τ r : ℝ) : ℝ :=
  ⟪stateDeriv t x₀ r + τ • stateDeriv t δx r -
      σVec (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) + (b₀ r + τ • δb r)),
    z₀ r + τ • δz r⟫_ℝ

private def lagDerivIntegrand {N n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x₀ δx b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁))
    (W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) (τ r : ℝ) : ℝ :=
  ⟪stateDeriv t δx r, z₀ r + τ • δz r⟫_ℝ -
    ⟪δx r, dSigmaDxTranspose σVec (W₀ r + τ • δW r) (x₀ r + τ • δx r)
      (b₀ r + τ • δb r) (z₀ r + τ • δz r)⟫_ℝ -
    ⟪δW r, dSigmaDWTranspose σVec (W₀ r + τ • δW r) (x₀ r + τ • δx r)
      (b₀ r + τ • δb r) (z₀ r + τ • δz r)⟫_ℝ -
    ⟪δb r, dSigmaDbTranspose σVec (W₀ r + τ • δW r) (x₀ r + τ • δx r)
      (b₀ r + τ • δb r) (z₀ r + τ • δz r)⟫_ℝ +
    ⟪stateDeriv t x₀ r + τ • stateDeriv t δx r -
        σVec (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) + (b₀ r + τ • δb r)),
      δz r⟫_ℝ

private lemma lagDerivIntegrand_eq_pointwise {N n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x₀ δx b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁))
    (W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) (τ r : ℝ) :
    ⟪stateDeriv t δx r -
        (fderiv ℝ σVec (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) +
          (b₀ r + τ • δb r)))
          (Matrix.toEuclideanLin (W₀ r + τ • δW r) (δx r) +
            Matrix.toEuclideanLin (δW r) (x₀ r + τ • δx r) + δb r),
      z₀ r + τ • δz r⟫_ℝ +
      ⟪stateDeriv t x₀ r + τ • stateDeriv t δx r -
          σVec (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) + (b₀ r + τ • δb r)),
        δz r⟫_ℝ =
      lagDerivIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW τ r := by
  set L := fderiv ℝ σVec
    (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) + (b₀ r + τ • δb r))
  set w := z₀ r + τ • δz r
  have h1 : ⟪L (Matrix.toEuclideanLin (W₀ r + τ • δW r) (δx r)), w⟫_ℝ =
      ⟪δx r, dSigmaDxTranspose σVec (W₀ r + τ • δW r) (x₀ r + τ • δx r)
        (b₀ r + τ • δb r) w⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, inner_matToLin_left, dSigmaDxTranspose_def]
  have h2 : ⟪L (Matrix.toEuclideanLin (δW r) (x₀ r + τ • δx r)), w⟫_ℝ =
      ⟪δW r, dSigmaDWTranspose σVec (W₀ r + τ • δW r) (x₀ r + τ • δx r)
        (b₀ r + τ • δb r) w⟫_ℝ := by
    rw [dSigmaDWTranspose_def]
    exact inner_fderiv_matVec_eq_inner L (x₀ r + τ • δx r) w (δW r)
  have h3 : ⟪L (δb r), w⟫_ℝ =
      ⟪δb r, dSigmaDbTranspose σVec (W₀ r + τ • δW r) (x₀ r + τ • δx r)
        (b₀ r + τ • δb r) w⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, dSigmaDbTranspose_def]
  rw [map_add, map_add, inner_sub_left, inner_add_left, inner_add_left, h1, h2, h3]
  simp only [lagDerivIntegrand]
  ring

private lemma continuousOn_lagIntegrand {N n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    {x₀ δx b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    (hσ : ContDiff ℝ 1 σVec)
    (hx₀ : ContinuousOn x₀ (Icc (tFirst t) (tLast t)))
    (hx₀' : ContinuousOn (stateDeriv t x₀) (Icc (tFirst t) (tLast t)))
    (hδx : ContinuousOn δx (Icc (tFirst t) (tLast t)))
    (hδx' : ContinuousOn (stateDeriv t δx) (Icc (tFirst t) (tLast t)))
    (hW₀ : ContinuousOn W₀ (Icc (tFirst t) (tLast t)))
    (hδW : ContinuousOn δW (Icc (tFirst t) (tLast t)))
    (hb₀ : ContinuousOn b₀ (Icc (tFirst t) (tLast t)))
    (hδb : ContinuousOn δb (Icc (tFirst t) (tLast t)))
    (hz₀ : ContinuousOn z₀ (Icc (tFirst t) (tLast t)))
    (hδz : ContinuousOn δz (Icc (tFirst t) (tLast t))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lagIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW p.1 p.2)
      (univ ×ˢ Icc (tFirst t) (tLast t)) := by
  let S := (univ : Set ℝ) ×ˢ Icc (tFirst t) (tLast t)
  have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) S := continuous_fst.continuousOn
  have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) S := continuous_snd.continuousOn
  have hsub : MapsTo (fun p : ℝ × ℝ ↦ p.2) S (Icc (tFirst t) (tLast t)) := fun _ hp ↦ hp.2
  have hWτ : ContinuousOn (fun p : ℝ × ℝ ↦ W₀ p.2 + p.1 • δW p.2) S :=
    (hW₀.comp hp2 hsub).add (hp1.smul (hδW.comp hp2 hsub))
  have hxτ : ContinuousOn (fun p : ℝ × ℝ ↦ x₀ p.2 + p.1 • δx p.2) S :=
    (hx₀.comp hp2 hsub).add (hp1.smul (hδx.comp hp2 hsub))
  have hbτ : ContinuousOn (fun p : ℝ × ℝ ↦ b₀ p.2 + p.1 • δb p.2) S :=
    (hb₀.comp hp2 hsub).add (hp1.smul (hδb.comp hp2 hsub))
  have hzτ : ContinuousOn (fun p : ℝ × ℝ ↦ z₀ p.2 + p.1 • δz p.2) S :=
    (hz₀.comp hp2 hsub).add (hp1.smul (hδz.comp hp2 hsub))
  have hx'τ : ContinuousOn (fun p : ℝ × ℝ ↦ stateDeriv t x₀ p.2 + p.1 • stateDeriv t δx p.2) S :=
    (hx₀'.comp hp2 hsub).add (hp1.smul (hδx'.comp hp2 hsub))
  have harg : ContinuousOn
      (fun p : ℝ × ℝ ↦ Matrix.toEuclideanLin (W₀ p.2 + p.1 • δW p.2) (x₀ p.2 + p.1 • δx p.2) +
        (b₀ p.2 + p.1 • δb p.2)) S :=
    (continuousOn_matMulVec hWτ hxτ).add hbτ
  have hσa : ContinuousOn
      (fun p : ℝ × ℝ ↦ σVec (Matrix.toEuclideanLin (W₀ p.2 + p.1 • δW p.2) (x₀ p.2 + p.1 • δx p.2) +
        (b₀ p.2 + p.1 • δb p.2))) S :=
    (hσ.continuous).comp_continuousOn harg
  exact ContinuousOn.inner (𝕜 := ℝ) (hx'τ.sub hσa) hzτ

private lemma continuousOn_lagDerivIntegrand {N n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    {x₀ δx b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    (hσ : ContDiff ℝ 1 σVec)
    (hx₀ : ContinuousOn x₀ (Icc (tFirst t) (tLast t)))
    (hx₀' : ContinuousOn (stateDeriv t x₀) (Icc (tFirst t) (tLast t)))
    (hδx : ContinuousOn δx (Icc (tFirst t) (tLast t)))
    (hδx' : ContinuousOn (stateDeriv t δx) (Icc (tFirst t) (tLast t)))
    (hW₀ : ContinuousOn W₀ (Icc (tFirst t) (tLast t)))
    (hδW : ContinuousOn δW (Icc (tFirst t) (tLast t)))
    (hb₀ : ContinuousOn b₀ (Icc (tFirst t) (tLast t)))
    (hδb : ContinuousOn δb (Icc (tFirst t) (tLast t)))
    (hz₀ : ContinuousOn z₀ (Icc (tFirst t) (tLast t)))
    (hδz : ContinuousOn δz (Icc (tFirst t) (tLast t))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lagDerivIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW p.1 p.2)
      (univ ×ˢ Icc (tFirst t) (tLast t)) := by
  let S := (univ : Set ℝ) ×ˢ Icc (tFirst t) (tLast t)
  have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) S := continuous_fst.continuousOn
  have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) S := continuous_snd.continuousOn
  have hsub : MapsTo (fun p : ℝ × ℝ ↦ p.2) S (Icc (tFirst t) (tLast t)) := fun _ hp ↦ hp.2
  have hWτ : ContinuousOn (fun p : ℝ × ℝ ↦ W₀ p.2 + p.1 • δW p.2) S :=
    (hW₀.comp hp2 hsub).add (hp1.smul (hδW.comp hp2 hsub))
  have hxτ : ContinuousOn (fun p : ℝ × ℝ ↦ x₀ p.2 + p.1 • δx p.2) S :=
    (hx₀.comp hp2 hsub).add (hp1.smul (hδx.comp hp2 hsub))
  have hbτ : ContinuousOn (fun p : ℝ × ℝ ↦ b₀ p.2 + p.1 • δb p.2) S :=
    (hb₀.comp hp2 hsub).add (hp1.smul (hδb.comp hp2 hsub))
  have hzτ : ContinuousOn (fun p : ℝ × ℝ ↦ z₀ p.2 + p.1 • δz p.2) S :=
    (hz₀.comp hp2 hsub).add (hp1.smul (hδz.comp hp2 hsub))
  have hx'τ : ContinuousOn (fun p : ℝ × ℝ ↦ stateDeriv t x₀ p.2 + p.1 • stateDeriv t δx p.2) S :=
    (hx₀'.comp hp2 hsub).add (hp1.smul (hδx'.comp hp2 hsub))
  have harg : ContinuousOn
      (fun p : ℝ × ℝ ↦ Matrix.toEuclideanLin (W₀ p.2 + p.1 • δW p.2) (x₀ p.2 + p.1 • δx p.2) +
        (b₀ p.2 + p.1 • δb p.2)) S :=
    (continuousOn_matMulVec hWτ hxτ).add hbτ
  have hL : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ σVec (Matrix.toEuclideanLin (W₀ p.2 + p.1 • δW p.2)
        (x₀ p.2 + p.1 • δx p.2) + (b₀ p.2 + p.1 • δb p.2))) S :=
    (hσ.continuous_fderiv (by simp)).comp_continuousOn harg
  have hadj : ContinuousOn
      (fun p : ℝ × ℝ ↦ (fderiv ℝ σVec (Matrix.toEuclideanLin (W₀ p.2 + p.1 • δW p.2)
        (x₀ p.2 + p.1 • δx p.2) + (b₀ p.2 + p.1 • δb p.2))).adjoint (z₀ p.2 + p.1 • δz p.2)) S :=
    continuousOn_adjoint_apply hL hzτ
  have hdW : ContinuousOn
      (fun p : ℝ × ℝ ↦ dSigmaDWTranspose σVec (W₀ p.2 + p.1 • δW p.2)
        (x₀ p.2 + p.1 • δx p.2) (b₀ p.2 + p.1 • δb p.2) (z₀ p.2 + p.1 • δz p.2)) S := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hi : ContinuousOn (fun p : ℝ × ℝ ↦
        ((fderiv ℝ σVec (Matrix.toEuclideanLin (W₀ p.2 + p.1 • δW p.2) (x₀ p.2 + p.1 • δx p.2) +
          (b₀ p.2 + p.1 • δb p.2))).adjoint (z₀ p.2 + p.1 • δz p.2)) i) S :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n₁) →L[ℝ] ℝ).continuous.comp_continuousOn hadj
    have hj : ContinuousOn (fun p : ℝ × ℝ ↦ (x₀ p.2 + p.1 • δx p.2) j) S :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n₁) →L[ℝ] ℝ).continuous.comp_continuousOn hxτ
    simp only [dSigmaDWTranspose_def, Matrix.vecMulVec_apply]
    exact ContinuousOn.mul hi hj
  have hWTτ : ContinuousOn (fun p : ℝ × ℝ ↦ (W₀ p.2 + p.1 • δW p.2)ᵀ) S := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    exact (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hWτ)
  have hdx : ContinuousOn
      (fun p : ℝ × ℝ ↦ dSigmaDxTranspose σVec (W₀ p.2 + p.1 • δW p.2)
        (x₀ p.2 + p.1 • δx p.2) (b₀ p.2 + p.1 • δb p.2) (z₀ p.2 + p.1 • δz p.2)) S := by
    simp only [dSigmaDxTranspose_def]
    exact continuousOn_matMulVec hWTτ hadj
  have hdb : ContinuousOn
      (fun p : ℝ × ℝ ↦ dSigmaDbTranspose σVec (W₀ p.2 + p.1 • δW p.2)
        (x₀ p.2 + p.1 • δx p.2) (b₀ p.2 + p.1 • δb p.2) (z₀ p.2 + p.1 • δz p.2)) S := by
    simpa only [dSigmaDbTranspose_def] using hadj
  have hfrob : ContinuousOn
      (fun p : ℝ × ℝ ↦ ⟪δW p.2,
        dSigmaDWTranspose σVec (W₀ p.2 + p.1 • δW p.2) (x₀ p.2 + p.1 • δx p.2)
          (b₀ p.2 + p.1 • δb p.2) (z₀ p.2 + p.1 • δz p.2)⟫_ℝ) S :=
    (hδW.comp hp2 hsub).inner hdW
  have ht1 : ContinuousOn (fun p : ℝ × ℝ ↦ ⟪stateDeriv t δx p.2, z₀ p.2 + p.1 • δz p.2⟫_ℝ) S :=
    (hδx'.comp hp2 hsub).inner hzτ
  have ht2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ ⟪δx p.2, dSigmaDxTranspose σVec (W₀ p.2 + p.1 • δW p.2)
        (x₀ p.2 + p.1 • δx p.2) (b₀ p.2 + p.1 • δb p.2) (z₀ p.2 + p.1 • δz p.2)⟫_ℝ) S :=
    (hδx.comp hp2 hsub).inner hdx
  have ht4 : ContinuousOn
      (fun p : ℝ × ℝ ↦ ⟪δb p.2, dSigmaDbTranspose σVec (W₀ p.2 + p.1 • δW p.2)
        (x₀ p.2 + p.1 • δx p.2) (b₀ p.2 + p.1 • δb p.2) (z₀ p.2 + p.1 • δz p.2)⟫_ℝ) S :=
    (hδb.comp hp2 hsub).inner hdb
  have ht5 : ContinuousOn
      (fun p : ℝ × ℝ ↦ ⟪stateDeriv t x₀ p.2 + p.1 • stateDeriv t δx p.2 -
        σVec (Matrix.toEuclideanLin (W₀ p.2 + p.1 • δW p.2) (x₀ p.2 + p.1 • δx p.2) +
          (b₀ p.2 + p.1 • δb p.2)), δz p.2⟫_ℝ) S :=
    (hx'τ.sub ((hσ.continuous).comp_continuousOn harg)).inner (hδz.comp hp2 hsub)
  exact (((ht1.sub ht2).sub hfrob).sub ht4).add ht5

private lemma hasDerivAt_lagIntegrand_pt {N n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : ContDiff ℝ 1 σVec)
    (x₀ δx b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁))
    (W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) (r τ : ℝ) :
    HasDerivAt (fun u ↦ lagIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW u r)
      (lagDerivIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW τ r) τ := by
  have harg : HasDerivAt
      (fun u ↦ Matrix.toEuclideanLin (W₀ r + u • δW r) (x₀ r + u • δx r) + (b₀ r + u • δb r))
      (Matrix.toEuclideanLin (W₀ r + τ • δW r) (δx r) +
        Matrix.toEuclideanLin (δW r) (x₀ r + τ • δx r) + δb r) τ :=
    hasDerivAt_matVec_line (W₀ r) (δW r) (x₀ r) (δx r) (b₀ r) (δb r) τ
  have hσd : HasDerivAt
      (fun u ↦ σVec (Matrix.toEuclideanLin (W₀ r + u • δW r) (x₀ r + u • δx r) +
        (b₀ r + u • δb r)))
      ((fderiv ℝ σVec (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) +
        (b₀ r + τ • δb r)))
        (Matrix.toEuclideanLin (W₀ r + τ • δW r) (δx r) +
          Matrix.toEuclideanLin (δW r) (x₀ r + τ • δx r) + δb r)) τ :=
    (hσ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ harg
  have hxd : HasDerivAt (fun u : ℝ ↦ stateDeriv t x₀ r + u • stateDeriv t δx r)
      (stateDeriv t δx r) τ := by
    simpa using ((hasDerivAt_id τ).smul_const (stateDeriv t δx r)).const_add (stateDeriv t x₀ r)
  have hzd : HasDerivAt (fun u : ℝ ↦ z₀ r + u • δz r) (δz r) τ := by
    simpa using ((hasDerivAt_id τ).smul_const (δz r)).const_add (z₀ r)
  have hind := (hxd.fun_sub hσd).inner ℝ hzd
  change HasDerivAt (fun u ↦ lagIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW u r)
    (⟪stateDeriv t x₀ r + τ • stateDeriv t δx r -
        σVec (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) + (b₀ r + τ • δb r)),
      δz r⟫_ℝ +
      ⟪stateDeriv t δx r -
        (fderiv ℝ σVec (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) +
          (b₀ r + τ • δb r)))
          (Matrix.toEuclideanLin (W₀ r + τ • δW r) (δx r) +
            Matrix.toEuclideanLin (δW r) (x₀ r + τ • δx r) + δb r),
        z₀ r + τ • δz r⟫_ℝ) τ at hind
  rwa [add_comm, lagDerivIntegrand_eq_pointwise] at hind

private lemma continuousOn_slice_snd {α : Type*} (G : ℝ → ℝ → α) [TopologicalSpace α]
    {s : Set ℝ} (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (univ ×ˢ s)) (τ : ℝ) :
    ContinuousOn (fun r ↦ G τ r) s :=
  hG.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hr ↦ ⟨trivial, hr⟩

private lemma continuous_slice_fst {α : Type*} (G : ℝ → ℝ → α) [TopologicalSpace α]
    {s : Set ℝ} (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (univ ×ˢ s)) {r : ℝ}
    (hr : r ∈ s) : Continuous (fun τ ↦ G τ r) :=
  continuousOn_univ.mp <|
    hG.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hr⟩

private lemma integral_lagIntegrand_eq {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {x₀ δx : ℝ → EuclideanSpace ℝ (Fin n₁)} (b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁))
    (W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (hx₀ : x₀ ∈ StateSpace t n₁) (hδx : δx ∈ StateSpace t n₁) (τ : ℝ) :
    (∫ r in tFirst t..tLast t,
      ⟪stateDeriv t (fun u ↦ x₀ u + τ • δx u) r -
          σVec (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) + (b₀ r + τ • δb r)),
        z₀ r + τ • δz r⟫_ℝ) =
      ∫ r in tFirst t..tLast t, lagIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW τ r := by
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  have hr' : r ∈ Icc (tFirst t) (tLast t) := by
    simpa [uIcc_of_le (tFirst_lt_tLast ht).le] using hr
  have hlin : stateDeriv t (fun u ↦ x₀ u + τ • δx u) r =
      stateDeriv t x₀ r + τ • stateDeriv t δx r := by
    have h1 : (fun u ↦ x₀ u + τ • δx u) = x₀ + τ • δx := rfl
    rw [h1, stateDeriv_add ht hx₀ ((StateSpace t n₁).smul_mem τ hδx) hr',
      stateDeriv_smul ht τ hδx hr']
  simp only [lagIntegrand, hlin]

private lemma integral_lagDerivIntegrand_eq {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {x₀ δx : ℝ → EuclideanSpace ℝ (Fin n₁)} (b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁))
    (W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (hx₀ : x₀ ∈ StateSpace t n₁) (hδx : δx ∈ StateSpace t n₁) (τ : ℝ) :
    (∫ r in tFirst t..tLast t, lagDerivIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW τ r) =
      ∫ r in tFirst t..tLast t,
        (⟪stateDeriv t δx r, z₀ r + τ • δz r⟫_ℝ -
          ⟪δx r, dSigmaDxTranspose σVec (W₀ r + τ • δW r) (x₀ r + τ • δx r)
            (b₀ r + τ • δb r) (z₀ r + τ • δz r)⟫_ℝ -
          ⟪δW r, dSigmaDWTranspose σVec (W₀ r + τ • δW r) (x₀ r + τ • δx r)
            (b₀ r + τ • δb r) (z₀ r + τ • δz r)⟫_ℝ -
          ⟪δb r, dSigmaDbTranspose σVec (W₀ r + τ • δW r) (x₀ r + τ • δx r)
            (b₀ r + τ • δb r) (z₀ r + τ • δz r)⟫_ℝ +
          ⟪stateDeriv t (fun u ↦ x₀ u + τ • δx u) r -
              σVec (Matrix.toEuclideanLin (W₀ r + τ • δW r) (x₀ r + τ • δx r) +
                (b₀ r + τ • δb r)),
            δz r⟫_ℝ) := by
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  have hr' : r ∈ Icc (tFirst t) (tLast t) := by
    simpa [uIcc_of_le (tFirst_lt_tLast ht).le] using hr
  have hlin : stateDeriv t (fun u ↦ x₀ u + τ • δx u) r =
      stateDeriv t x₀ r + τ • stateDeriv t δx r := by
    have h1 : (fun u ↦ x₀ u + τ • δx u) = x₀ + τ • δx := rfl
    rw [h1, stateDeriv_add ht hx₀ ((StateSpace t n₁).smul_mem τ hδx) hr',
      stateDeriv_smul ht τ hδx hr']
  simp only [lagDerivIntegrand, hlin]

private lemma hasDerivAt_integral_of_continuousOn_pair {a b : ℝ} (hab : a ≤ b)
    (F G : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (univ ×ˢ Icc a b))
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (univ ×ˢ Icc a b))
    (hderiv : ∀ r ∈ Icc a b, ∀ τ : ℝ, HasDerivAt (fun u ↦ F u r) (G τ r) τ) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ r in a..b, F τ r) (∫ r in a..b, G τ₀ r) τ₀ := by
  let K : Set (ℝ × ℝ) := Icc (τ₀ - 1) (τ₀ + 1) ×ˢ Icc a b
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(τ₀, a), ⟨⟨by linarith, by linarith⟩, left_mem_Icc.mpr hab⟩⟩
  obtain ⟨pmax, -, hpmax⟩ := hK_cpt.exists_isMaxOn hK_ne
    (hG.mono fun (p : ℝ × ℝ) (hp : p ∈ K) ↦ ⟨trivial, hp.2⟩).norm
  set C : ℝ := ‖G pmax.1 pmax.2‖
  have hIoc_sub : Ι a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ ↦ C)
    (Ioo_mem_nhds (by linarith : τ₀ - 1 < τ₀) (by linarith : τ₀ < τ₀ + 1))
    (Eventually.of_forall fun τ ↦
      ((continuousOn_slice_snd F hF τ).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    ((continuousOn_slice_snd F hF τ₀).intervalIntegrable_of_Icc hab)
    (((continuousOn_slice_snd G hG τ₀).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun r hr τ hτ ↦
      hpmax (a := (τ, r)) ⟨⟨hτ.1.le, hτ.2.le⟩, hIoc_sub hr⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun r hr τ _ ↦ hderiv r (hIoc_sub hr) τ)).2

private lemma continuous_integral_of_continuousOn_pair {a b : ℝ} (hab : a ≤ b) (G : ℝ → ℝ → ℝ)
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (univ ×ˢ Icc a b)) :
    Continuous (fun τ : ℝ ↦ ∫ r in a..b, G τ r) := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  let K : Set (ℝ × ℝ) := Icc (τ₀ - 1) (τ₀ + 1) ×ˢ Icc a b
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(τ₀, a), ⟨⟨by linarith, by linarith⟩, left_mem_Icc.mpr hab⟩⟩
  obtain ⟨pmax, -, hpmax⟩ := hK_cpt.exists_isMaxOn hK_ne
    (hG.mono fun (p : ℝ × ℝ) (hp : p ∈ K) ↦ ⟨trivial, hp.2⟩).norm
  set C : ℝ := ‖G pmax.1 pmax.2‖
  have hIoc_sub : Ι a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards with τ
    exact ((continuousOn_slice_snd G hG τ).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [Ioo_mem_nhds (by linarith : τ₀ - 1 < τ₀) (by linarith : τ₀ < τ₀ + 1)]
      with τ hτ
    filter_upwards with r hr
    exact hpmax (a := (τ, r)) ⟨⟨hτ.1.le, hτ.2.le⟩, hIoc_sub hr⟩
  · filter_upwards with r hr
    exact (continuous_slice_fst G hG (hIoc_sub hr)).continuousAt

private lemma hasDerivAt_lagIntegrand_integral {N n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    (hσ : ContDiff ℝ 1 σVec)
    {x₀ δx b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    (hx₀ : x₀ ∈ StateSpace t n₁) (hδx : δx ∈ StateSpace t n₁)
    (hz₀ : z₀ ∈ StateSpace t n₁) (hδz : δz ∈ StateSpace t n₁)
    (hW₀ : ContinuousOn W₀ (Icc (tFirst t) (tLast t)))
    (hδW : ContinuousOn δW (Icc (tFirst t) (tLast t)))
    (hb₀ : ContinuousOn b₀ (Icc (tFirst t) (tLast t)))
    (hδb : ContinuousOn δb (Icc (tFirst t) (tLast t))) (τ₀ : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ r in tFirst t..tLast t,
        lagIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW τ r)
      (∫ r in tFirst t..tLast t, lagDerivIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW τ₀ r) τ₀ := by
  have hx₀C := (mem_stateSpace_iff.mp hx₀).continuousOn
  have hδxC := (mem_stateSpace_iff.mp hδx).continuousOn
  have hz₀C := (mem_stateSpace_iff.mp hz₀).continuousOn
  have hδzC := (mem_stateSpace_iff.mp hδz).continuousOn
  have hF_cont := continuousOn_lagIntegrand hσ hx₀C (continuousOn_stateDeriv ht hx₀)
    hδxC (continuousOn_stateDeriv ht hδx) hW₀ hδW hb₀ hδb hz₀C hδzC
  have hG_cont := continuousOn_lagDerivIntegrand hσ hx₀C (continuousOn_stateDeriv ht hx₀)
    hδxC (continuousOn_stateDeriv ht hδx) hW₀ hδW hb₀ hδb hz₀C hδzC
  exact hasDerivAt_integral_of_continuousOn_pair (tFirst_lt_tLast ht).le
    (lagIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW)
    (lagDerivIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW)
    hF_cont hG_cont
    (fun r _ τ ↦ hasDerivAt_lagIntegrand_pt t hσ x₀ δx b₀ δb z₀ δz W₀ δW r τ) τ₀

private lemma continuous_lagDerivIntegrand_integral {N n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    (hσ : ContDiff ℝ 1 σVec)
    {x₀ δx b₀ δb z₀ δz : ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W₀ δW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    (hx₀ : x₀ ∈ StateSpace t n₁) (hδx : δx ∈ StateSpace t n₁)
    (hz₀ : z₀ ∈ StateSpace t n₁) (hδz : δz ∈ StateSpace t n₁)
    (hW₀ : ContinuousOn W₀ (Icc (tFirst t) (tLast t)))
    (hδW : ContinuousOn δW (Icc (tFirst t) (tLast t)))
    (hb₀ : ContinuousOn b₀ (Icc (tFirst t) (tLast t)))
    (hδb : ContinuousOn δb (Icc (tFirst t) (tLast t))) :
    Continuous (fun τ : ℝ ↦
      ∫ r in tFirst t..tLast t, lagDerivIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW τ r) := by
  have hx₀C := (mem_stateSpace_iff.mp hx₀).continuousOn
  have hδxC := (mem_stateSpace_iff.mp hδx).continuousOn
  have hz₀C := (mem_stateSpace_iff.mp hz₀).continuousOn
  have hδzC := (mem_stateSpace_iff.mp hδz).continuousOn
  have hG := continuousOn_lagDerivIntegrand hσ hx₀C (continuousOn_stateDeriv ht hx₀)
    hδxC (continuousOn_stateDeriv ht hδx) hW₀ hδW hb₀ hδb hz₀C hδzC
  exact continuous_integral_of_continuousOn_pair (tFirst_lt_tLast ht).le
    (lagDerivIntegrand t σVec x₀ δx b₀ δb z₀ δz W₀ δW) hG

/-- Directional derivative of `lagrangian` along any affine line
`τ ↦ (x + τ • ex, W + τ • eW, b + τ • eb, z + τ • ez)` equals `lagrangianDeriv` at every
`τ : ℝ`. -/
theorem hasDerivAt_lagrangian_line {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    (hJ : ContDiff ℝ 1 Jtilde) (hσ : ContDiff ℝ 1 σVec)
    {x ex z ez : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W eW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b eb : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hx : ∀ s, x s ∈ StateSpace t n₁) (hex : ∀ s, ex s ∈ StateSpace t n₁)
    (hz : ∀ s, z s ∈ StateSpace t n₁) (hez : ∀ s, ez s ∈ StateSpace t n₁)
    (hW : ContinuousOn W (Icc (tFirst t) (tLast t)))
    (heW : ContinuousOn eW (Icc (tFirst t) (tLast t)))
    (hb : ContinuousOn b (Icc (tFirst t) (tLast t)))
    (heb : ContinuousOn eb (Icc (tFirst t) (tLast t))) (τ₀ : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦
        lagrangian t Jtilde σVec
          (fun s r ↦ x s r + τ • ex s r)
          (fun r ↦ W r + τ • eW r)
          (fun r ↦ b r + τ • eb r)
          (fun s r ↦ z s r + τ • ez s r))
      (lagrangianDeriv t Jtilde σVec
        (fun s r ↦ x s r + τ₀ • ex s r)
        (fun r ↦ W r + τ₀ • eW r)
        (fun r ↦ b r + τ₀ • eb r)
        (fun s r ↦ z s r + τ₀ • ez s r)
        ex eW eb ez)
      τ₀ := by
  have hJline : HasDerivAt
      (fun τ : ℝ ↦ Jtilde (fun s ↦ x s (tLast t) + τ • ex s (tLast t)))
      (∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t) + τ₀ • ex s' (tLast t)),
        ex s (tLast t)⟫_ℝ) τ₀ := by
    have hline : HasDerivAt
        (fun τ : ℝ ↦ (fun s ↦ x s (tLast t)) + τ • (fun s ↦ ex s (tLast t)))
        (fun s ↦ ex s (tLast t)) τ₀ := by
      simpa using ((hasDerivAt_id τ₀).smul_const (fun s ↦ ex s (tLast t))).const_add
        (fun s ↦ x s (tLast t))
    have hJ' := ((hJ.differentiable (by simp)
      ((fun s ↦ x s (tLast t)) + τ₀ • (fun s ↦ ex s (tLast t)))).hasFDerivAt.comp_hasDerivAt
      τ₀ hline)
    change HasDerivAt (fun τ : ℝ ↦ Jtilde (fun s ↦ x s (tLast t) + τ • ex s (tLast t)))
      (fderiv ℝ Jtilde (fun s' ↦ x s' (tLast t) + τ₀ • ex s' (tLast t)) (fun s ↦ ex s (tLast t)))
      τ₀ at hJ'
    rwa [← sum_inner_gradAtSlot_eq_fderiv] at hJ'
  have hsum_int : HasDerivAt
      (fun τ : ℝ ↦ ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        lagIntegrand t σVec (x s) (ex s) b eb (z s) (ez s) W eW τ r)
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        lagDerivIntegrand t σVec (x s) (ex s) b eb (z s) (ez s) W eW τ₀ r) τ₀ := by
    have hfin : ∀ A : Finset (Fin S), HasDerivAt
        (fun τ : ℝ ↦ ∑ s ∈ A, ∫ r in tFirst t..tLast t,
          lagIntegrand t σVec (x s) (ex s) b eb (z s) (ez s) W eW τ r)
        (∑ s ∈ A, ∫ r in tFirst t..tLast t,
          lagDerivIntegrand t σVec (x s) (ex s) b eb (z s) (ez s) W eW τ₀ r) τ₀ := by
      intro A
      classical
      induction A using Finset.induction_on with
      | empty => simpa using hasDerivAt_const τ₀ (0 : ℝ)
      | insert a A ha ih =>
        have ha_d := hasDerivAt_lagIntegrand_integral ht hσ (hx a) (hex a) (hz a) (hez a)
          hW heW hb heb τ₀
        simpa only [Finset.sum_insert ha] using ha_d.fun_add ih
    exact hfin Finset.univ
  have hsum := hJline.fun_add hsum_int
  have hL_eq : (fun τ : ℝ ↦ lagrangian t Jtilde σVec (fun s r ↦ x s r + τ • ex s r)
      (fun r ↦ W r + τ • eW r) (fun r ↦ b r + τ • eb r) (fun s r ↦ z s r + τ • ez s r)) =
      fun τ ↦ Jtilde (fun s ↦ x s (tLast t) + τ • ex s (tLast t)) +
        ∑ s : Fin S, ∫ r in tFirst t..tLast t,
          lagIntegrand t σVec (x s) (ex s) b eb (z s) (ez s) W eW τ r := by
    ext τ
    rw [lagrangian_def]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦
      integral_lagIntegrand_eq ht σVec b eb (z s) (ez s) W eW (hx s) (hex s) τ
  have hD_eq : (∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t) + τ₀ • ex s' (tLast t)),
      ex s (tLast t)⟫_ℝ) +
      ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        lagDerivIntegrand t σVec (x s) (ex s) b eb (z s) (ez s) W eW τ₀ r =
      lagrangianDeriv t Jtilde σVec
        (fun s r ↦ x s r + τ₀ • ex s r)
        (fun r ↦ W r + τ₀ • eW r)
        (fun r ↦ b r + τ₀ • eb r)
        (fun s r ↦ z s r + τ₀ • ez s r)
        ex eW eb ez := by
    rw [lagrangianDeriv_def]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦
      integral_lagDerivIntegrand_eq ht σVec b eb (z s) (ez s) W eW (hx s) (hex s) τ₀
  rw [← hL_eq, hD_eq] at hsum
  exact hsum

/-- Continuity of `τ ↦ lagrangianDeriv` along any affine line `(x + τ • ex, ...)`. -/
theorem continuous_lagrangianDeriv_line {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    (hJ : ContDiff ℝ 1 Jtilde) (hσ : ContDiff ℝ 1 σVec)
    {x ex z ez : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W eW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b eb : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hx : ∀ s, x s ∈ StateSpace t n₁) (hex : ∀ s, ex s ∈ StateSpace t n₁)
    (hz : ∀ s, z s ∈ StateSpace t n₁) (hez : ∀ s, ez s ∈ StateSpace t n₁)
    (hW : ContinuousOn W (Icc (tFirst t) (tLast t)))
    (heW : ContinuousOn eW (Icc (tFirst t) (tLast t)))
    (hb : ContinuousOn b (Icc (tFirst t) (tLast t)))
    (heb : ContinuousOn eb (Icc (tFirst t) (tLast t))) :
    Continuous (fun τ : ℝ ↦
      lagrangianDeriv t Jtilde σVec
        (fun s r ↦ x s r + τ • ex s r)
        (fun r ↦ W r + τ • eW r)
        (fun r ↦ b r + τ • eb r)
        (fun s r ↦ z s r + τ • ez s r)
        ex eW eb ez) := by
  have hJcont : Continuous (fun τ : ℝ ↦
      ∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t) + τ • ex s' (tLast t)),
        ex s (tLast t)⟫_ℝ) := by
    refine continuousOn_univ.mp (continuousOn_sum Finset.univ fun s _ ↦ ?_)
    refine (Continuous.inner ?_ continuous_const).continuousOn
    refine (continuous_gradAtSlot s hJ).comp ?_
    exact continuous_pi fun s' ↦ continuous_const.add (continuous_id.smul continuous_const)
  have hIcont : ∀ s : Fin S, Continuous (fun τ : ℝ ↦
      ∫ r in tFirst t..tLast t,
        lagDerivIntegrand t σVec (x s) (ex s) b eb (z s) (ez s) W eW τ r) := fun s ↦
    continuous_lagDerivIntegrand_integral ht hσ (hx s) (hex s) (hz s) (hez s) hW heW hb heb
  have hsum : Continuous (fun τ : ℝ ↦
      (∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t) + τ • ex s' (tLast t)),
        ex s (tLast t)⟫_ℝ) +
      ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        lagDerivIntegrand t σVec (x s) (ex s) b eb (z s) (ez s) W eW τ r) :=
    hJcont.add (continuousOn_univ.mp (continuousOn_sum Finset.univ
      fun s _ ↦ (hIcont s).continuousOn))
  refine hsum.congr fun τ ↦ ?_
  rw [lagrangianDeriv_def]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦
    integral_lagDerivIntegrand_eq ht σVec b eb (z s) (ez s) W eW (hx s) (hex s) τ

end LagrangianVariation

/-! ### 3. Integration by Parts and 1D Fundamental Lemma of Calculus of Variations -/

section CalcVar

/-- 1D integration by parts for `C¹([t₁, t_T])` vector trajectories in `EuclideanSpace ℝ (Fin n₁)`.
-/
theorem integral_inner_deriv_eq_sub {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {u v : ℝ → EuclideanSpace ℝ (Fin n₁)} (hu : u ∈ StateSpace t n₁) (hv : v ∈ StateSpace t n₁) :
    ∫ r in tFirst t..tLast t, ⟪stateDeriv t u r, v r⟫_ℝ =
      ⟪u (tLast t), v (tLast t)⟫_ℝ - ⟪u (tFirst t), v (tFirst t)⟫_ℝ -
        ∫ r in tFirst t..tLast t, ⟪u r, stateDeriv t v r⟫_ℝ := by
  have huC : ContinuousOn u (Icc (tFirst t) (tLast t)) :=
    (mem_stateSpace_iff.mp hu).continuousOn
  have hvC : ContinuousOn v (Icc (tFirst t) (tLast t)) :=
    (mem_stateSpace_iff.mp hv).continuousOn
  have hu'C := continuousOn_stateDeriv ht hu
  have hv'C := continuousOn_stateDeriv ht hv
  have hint1 : IntervalIntegrable (fun r ↦ ⟪stateDeriv t u r, v r⟫_ℝ) volume
      (tFirst t) (tLast t) :=
    (hu'C.inner hvC).intervalIntegrable_of_Icc (tFirst_lt_tLast ht).le
  have hint2 : IntervalIntegrable (fun r ↦ ⟪u r, stateDeriv t v r⟫_ℝ) volume
      (tFirst t) (tLast t) :=
    (huC.inner hv'C).intervalIntegrable_of_Icc (tFirst_lt_tLast ht).le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (tFirst_lt_tLast ht).le
    (huC.inner hvC)
    (fun r hr ↦ by
      have hdr := (hasDerivAt_stateDeriv hu hr).inner ℝ (hasDerivAt_stateDeriv hv hr)
      rwa [add_comm] at hdr)
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- Smooth bump-function Fundamental Lemma of the Calculus of Variations on `[t₁, t_T]`:
if `f` is continuous on `[t₁, t_T]` and `∫ t₁..t_T ⟨f r, η r⟩ dr = 0` for all variations
`η ∈ StateVarSpace t n₁` that also vanish at `tLast t`, then `f = 0` on `[t₁, t_T]`. -/
theorem fundamental_lemma_cal_var_Icc {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {f : ℝ → EuclideanSpace ℝ (Fin n₁)} (hf : ContinuousOn f (Icc (tFirst t) (tLast t)))
    (horth : ∀ η ∈ StateVarSpace t n₁, η (tLast t) = 0 →
      ∫ r in tFirst t..tLast t, ⟪f r, η r⟫_ℝ = 0) :
    ∀ r ∈ Icc (tFirst t) (tLast t), f r = 0 := by
  have hioo : ∀ r₀ ∈ Ioo (tFirst t) (tLast t), f r₀ = 0 := by
    intro r₀ hr₀
    by_contra hne
    set c : ℝ := ‖f r₀‖ ^ 2 / 2
    have hcpos : 0 < c := by positivity [norm_ne_zero_iff.mpr hne]
    have hcont_in : ContinuousAt (fun r ↦ ⟪f r, f r₀⟫_ℝ) r₀ :=
      ((hf.inner continuousOn_const).continuousAt (Icc_mem_nhds hr₀.1 hr₀.2))
    have hnhds : { r : ℝ | c < ⟪f r, f r₀⟫_ℝ } ∈ 𝓝 r₀ := by
      refine hcont_in.eventually (lt_mem_nhds ?_)
      have hsq : 0 < ‖f r₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      change c < ⟪f r₀, f r₀⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      dsimp only [c]
      linarith
    set U : Set ℝ := Ioo (tFirst t) (tLast t) ∩ { r : ℝ | c < ⟪f r, f r₀⟫_ℝ }
    have hU_nhds : U ∈ 𝓝 r₀ := inter_mem (Ioo_mem_nhds hr₀.1 hr₀.2) hnhds
    obtain ⟨φ, hφ_supp, -, hφ_cd, hφ_rng, hφ_one⟩ :=
      exists_contDiff_tsupport_subset (n := 1) hU_nhds
    let η : ℝ → EuclideanSpace ℝ (Fin n₁) := fun r ↦ φ r • f r₀
    have hη_var : η ∈ StateVarSpace t n₁ := by
      refine mem_stateVarSpace_iff.mpr ⟨(hφ_cd.smul contDiff_const).contDiffOn, ?_⟩
      have hnot : tFirst t ∉ tsupport φ := fun hmem ↦ (lt_irrefl _ (hφ_supp hmem).1.1)
      simp [η, image_eq_zero_of_notMem_tsupport hnot]
    have hη_last : η (tLast t) = 0 := by
      have hnot : tLast t ∉ tsupport φ := fun hmem ↦ (lt_irrefl _ (hφ_supp hmem).1.2)
      simp [η, image_eq_zero_of_notMem_tsupport hnot]
    have hint_zero := horth η hη_var hη_last
    have hnonneg : ∀ r ∈ Icc (tFirst t) (tLast t), 0 ≤ ⟪f r, η r⟫_ℝ := by
      intro r _
      by_cases hrU : r ∈ U
      · have hφ_nn : 0 ≤ φ r := (hφ_rng ⟨r, rfl⟩).1
        have hlin : ⟪f r, η r⟫_ℝ = φ r * ⟪f r, f r₀⟫_ℝ := by
          simp [η, real_inner_smul_right]
        rw [hlin]
        exact mul_nonneg hφ_nn (le_trans hcpos.le hrU.2.le)
      · have hnot : r ∉ tsupport φ := fun hm ↦ hrU (hφ_supp hm)
        simp [η, image_eq_zero_of_notMem_tsupport hnot]
    have hg_cont : ContinuousOn (fun r ↦ ⟪f r, η r⟫_ℝ) (Icc (tFirst t) (tLast t)) :=
      hf.inner ((hφ_cd.smul contDiff_const).continuous.continuousOn)
    have hg_pos : 0 < ⟪f r₀, η r₀⟫_ℝ := by
      simp only [η, hφ_one, one_smul, real_inner_self_eq_norm_sq]
      positivity [norm_ne_zero_iff.mpr hne]
    have hpos := intervalIntegral.integral_pos (tFirst_lt_tLast ht) hg_cont
      (fun r hr ↦ hnonneg r (Ioc_subset_Icc_self hr)) ⟨r₀, Ioo_subset_Icc_self hr₀, hg_pos⟩
    linarith
  have hcl : Icc (tFirst t) (tLast t) ⊆ closure (Ioo (tFirst t) (tLast t)) := by
    rw [closure_Ioo (tFirst_lt_tLast ht).ne]
  have hioo_eq : EqOn f (0 : ℝ → EuclideanSpace ℝ (Fin n₁)) (Ioo (tFirst t) (tLast t)) :=
    fun r hr ↦ hioo r hr
  exact hioo_eq.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self hcl

end CalcVar

/-! ### 4. Weak vs Strong Forward, Adjoint, and First-Order Optimality Systems -/

section OptimalityEquiv

/-- Equivalence between the weak forward equation (`weak_forward`) and the strong forward
propagation ODE (`forward_prop_cont` / `forward_prop_fem`) for a fixed sample `s`. -/
theorem weak_forward_iff_forward_ode {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : Continuous σVec)
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b x_s : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hW : ContinuousOn W (Icc (tFirst t) (tLast t)))
    (hb : ContinuousOn b (Icc (tFirst t) (tLast t))) (hx : x_s ∈ StateSpace t n₁) :
    (∀ ez ∈ StateSpace t n₁,
      ∫ r in tFirst t..tLast t,
        ⟪stateDeriv t x_s r - σVec (Matrix.toEuclideanLin (W r) (x_s r) + b r), ez r⟫_ℝ = 0) ↔
      IsForwardSol t σVec W b x_s := by
  constructor
  · intro h
    rw [isForwardSol_iff]
    intro r hr
    have hxC : ContinuousOn x_s (Icc (tFirst t) (tLast t)) :=
      (mem_stateSpace_iff.mp hx).continuousOn
    have hres_cont : ContinuousOn
        (fun r ↦ stateDeriv t x_s r - σVec (Matrix.toEuclideanLin (W r) (x_s r) + b r))
        (Icc (tFirst t) (tLast t)) :=
      (continuousOn_stateDeriv ht hx).sub
        (hσ.comp_continuousOn ((continuousOn_matMulVec hW hxC).add hb))
    have hzero := fundamental_lemma_cal_var_Icc ht hres_cont
      (fun η hη _ ↦ h η (mem_stateSpace_iff.mpr (mem_stateVarSpace_iff.mp hη).1)) r hr
    exact sub_eq_zero.mp hzero
  · intro h ez _
    refine (intervalIntegral.integral_congr fun r hr ↦ ?_).trans intervalIntegral.integral_zero
    have hr' : r ∈ Icc (tFirst t) (tLast t) := by
      simpa [uIcc_of_le (tFirst_lt_tLast ht).le] using hr
    simp [isForwardSol_iff.mp h r hr']

/-- Integration by parts transforms the state-variation component of `lagrangianDeriv` into the
weak adjoint equation (`weak_form_x`). -/
theorem lagrangianDeriv_x_eq_weak_form_x {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : ContDiff ℝ 1 σVec)
    {x z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n₁)}
    {ex : ℝ → EuclideanSpace ℝ (Fin n₁)} (s : Fin S)
    (hx : x s ∈ StateSpace t n₁) (hz : z s ∈ StateSpace t n₁)
    (hW : ContinuousOn W (Icc (tFirst t) (tLast t)))
    (hb : ContinuousOn b (Icc (tFirst t) (tLast t))) (hex : ex ∈ StateVarSpace t n₁) :
    ⟪gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t)), ex (tLast t)⟫_ℝ +
      ∫ r in tFirst t..tLast t,
        (⟪stateDeriv t ex r, z s r⟫_ℝ -
          ⟪ex r, dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ) =
      ⟪ex (tLast t), z s (tLast t) + gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t))⟫_ℝ -
        ∫ r in tFirst t..tLast t,
          ⟪ex r, stateDeriv t (z s) r +
            dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ := by
  have hex1 : ex ∈ StateSpace t n₁ := mem_stateSpace_iff.mpr (mem_stateVarSpace_iff.mp hex).1
  have hex2 := (mem_stateVarSpace_iff.mp hex).2
  have hibp := integral_inner_deriv_eq_sub ht hex1 hz
  rw [hex2, inner_zero_left, sub_zero] at hibp
  have hxC : ContinuousOn (x s) (Icc (tFirst t) (tLast t)) :=
    (mem_stateSpace_iff.mp hx).continuousOn
  have hzC : ContinuousOn (z s) (Icc (tFirst t) (tLast t)) :=
    (mem_stateSpace_iff.mp hz).continuousOn
  have hexC : ContinuousOn ex (Icc (tFirst t) (tLast t)) :=
    (mem_stateSpace_iff.mp hex1).continuousOn
  have hint1 : IntervalIntegrable (fun r ↦ ⟪stateDeriv t ex r, z s r⟫_ℝ) volume
      (tFirst t) (tLast t) :=
    ((continuousOn_stateDeriv ht hex1).inner hzC).intervalIntegrable_of_Icc
      (tFirst_lt_tLast ht).le
  have hdC := continuousOn_dSigmaDxTranspose hσ hW hxC hb hzC
  have hint2 : IntervalIntegrable
      (fun r ↦ ⟪ex r, dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ) volume
      (tFirst t) (tLast t) :=
    (hexC.inner hdC).intervalIntegrable_of_Icc (tFirst_lt_tLast ht).le
  have hint3 : IntervalIntegrable (fun r ↦ ⟪ex r, stateDeriv t (z s) r⟫_ℝ) volume
      (tFirst t) (tLast t) :=
    (hexC.inner (continuousOn_stateDeriv ht hz)).intervalIntegrable_of_Icc
      (tFirst_lt_tLast ht).le
  have hsum_eq : (∫ r in tFirst t..tLast t,
      ⟪ex r, stateDeriv t (z s) r +
        dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ) =
      (∫ r in tFirst t..tLast t, ⟪ex r, stateDeriv t (z s) r⟫_ℝ) +
        ∫ r in tFirst t..tLast t,
          ⟪ex r, dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ := by
    simp_rw [inner_add_right]
    exact intervalIntegral.integral_add hint3 hint2
  have hcomm : ⟪gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t)), ex (tLast t)⟫_ℝ =
      ⟪ex (tLast t), gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t))⟫_ℝ :=
    real_inner_comm _ _
  rw [intervalIntegral.integral_sub hint1 hint2, hibp, hsum_eq, hcomm, inner_add_right]
  ring

/-- Equivalence between the weak state-variation equation (`weak_form_x`) and the strong backward
adjoint ODE plus terminal condition (`adjoint_cont` / `adjoint_fem`) for sample `s`. -/
theorem weak_form_x_iff_adjoint_ode {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : ContDiff ℝ 1 σVec)
    {x z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n₁)} (s : Fin S)
    (hx : x s ∈ StateSpace t n₁) (hz : z s ∈ StateSpace t n₁)
    (hW : ContinuousOn W (Icc (tFirst t) (tLast t)))
    (hb : ContinuousOn b (Icc (tFirst t) (tLast t))) :
    (∀ ex ∈ StateVarSpace t n₁,
      ⟪ex (tLast t), z s (tLast t) + gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t))⟫_ℝ -
        ∫ r in tFirst t..tLast t,
          ⟪ex r, stateDeriv t (z s) r +
            dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ = 0) ↔
      IsAdjointSol t Jtilde σVec x W b z s := by
  constructor
  · intro h
    set f : ℝ → EuclideanSpace ℝ (Fin n₁) :=
      fun r ↦ stateDeriv t (z s) r + dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)
    have hxC : ContinuousOn (x s) (Icc (tFirst t) (tLast t)) :=
      (mem_stateSpace_iff.mp hx).continuousOn
    have hzC : ContinuousOn (z s) (Icc (tFirst t) (tLast t)) :=
      (mem_stateSpace_iff.mp hz).continuousOn
    have hfC : ContinuousOn f (Icc (tFirst t) (tLast t)) :=
      (continuousOn_stateDeriv ht hz).add (continuousOn_dSigmaDxTranspose hσ hW hxC hb hzC)
    have hode : ∀ r ∈ Icc (tFirst t) (tLast t), f r = 0 := by
      refine fundamental_lemma_cal_var_Icc ht hfC fun η hη hlast ↦ ?_
      have hη0 := h η hη
      rw [hlast, inner_zero_left, zero_sub, neg_eq_zero] at hη0
      simpa only [real_inner_comm] using hη0
    rw [isAdjointSol_iff]
    refine ⟨hode, ?_⟩
    set v : EuclideanSpace ℝ (Fin n₁) :=
      z s (tLast t) + gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t))
    have hne : tLast t - tFirst t ≠ 0 := sub_ne_zero.mpr (tFirst_lt_tLast ht).ne'
    let η : ℝ → EuclideanSpace ℝ (Fin n₁) :=
      fun r ↦ ((r - tFirst t) / (tLast t - tFirst t)) • v
    have hη_mem : η ∈ StateVarSpace t n₁ := by
      refine mem_stateVarSpace_iff.mpr
        ⟨(((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const).contDiffOn, ?_⟩
      simp [η]
    have hη0 := h η hη_mem
    have hint0 : ∫ r in tFirst t..tLast t, ⟪η r, f r⟫_ℝ = 0 := by
      refine (intervalIntegral.integral_congr fun r hr ↦ ?_).trans intervalIntegral.integral_zero
      have hr' : r ∈ Icc (tFirst t) (tLast t) := by
        simpa [uIcc_of_le (tFirst_lt_tLast ht).le] using hr
      simp [hode r hr']
    have hlast_η : η (tLast t) = v := by
      simp [η, div_self hne]
    rw [hint0, sub_zero, hlast_η, inner_self_eq_zero] at hη0
    exact add_eq_zero_iff_eq_neg.mp hη0
  · intro hadj ex _
    rw [isAdjointSol_iff] at hadj
    rw [hadj.2, neg_add_cancel, inner_zero_right, zero_sub, neg_eq_zero]
    refine (intervalIntegral.integral_congr fun r hr ↦ ?_).trans intervalIntegral.integral_zero
    have hr' : r ∈ Icc (tFirst t) (tLast t) := by
      simpa [uIcc_of_le (tFirst_lt_tLast ht).le] using hr
    simp [hadj.1 r hr']

/-- First-order optimality condition for arbitrary parameter variation submodules `UW`, `Ub`
(`first_order` when `UW = ParamTrueSpace`, `first_order_discrete` when `UW = ParamFemSpace`). -/
def IsFirstOrderOptimal {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (UW : Submodule ℝ (ℝ → Matrix (Fin n₁) (Fin n₁) ℝ))
    (Ub : Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin n₁)))
    (x : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) : Prop :=
  ∀ (ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) (eW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (eb : ℝ → EuclideanSpace ℝ (Fin n₁)) (ez : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)),
    (∀ s, ex s ∈ StateVarSpace t n₁) → eW ∈ UW → eb ∈ Ub → (∀ s, ez s ∈ StateSpace t n₁) →
    lagrangianDeriv t Jtilde σVec x W b z ex eW eb ez = 0

lemma isFirstOrderOptimal_iff {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (UW : Submodule ℝ (ℝ → Matrix (Fin n₁) (Fin n₁) ℝ))
    (Ub : Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin n₁)))
    (x : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) :
    IsFirstOrderOptimal t Jtilde σVec UW Ub x W b z ↔
      ∀ ex eW eb ez,
        (∀ s, ex s ∈ StateVarSpace t n₁) → eW ∈ UW → eb ∈ Ub → (∀ s, ez s ∈ StateSpace t n₁) →
        lagrangianDeriv t Jtilde σVec x W b z ex eW eb ez = 0 := by rfl

/-- First-order optimality condition on the true continuous-parameter space (`first_order`). -/
abbrev IsFirstOrderOptimalTrue {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)) :=
  IsFirstOrderOptimal t Jtilde σVec
    (ParamTrueSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (ParamTrueSpace t (EuclideanSpace ℝ (Fin n₁)))

/-- First-order optimality condition on the piecewise-linear finite element space
(`first_order_discrete`). -/
abbrev IsFirstOrderOptimalFem {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)) :=
  IsFirstOrderOptimal t Jtilde σVec
    (ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)))

/-- Equivalence between `IsFirstOrderOptimal` and the decoupled optimality system:
strong forward ODE, strong backward adjoint ODE + terminal condition, and weak stationarity
with respect to `W` and `b`. -/
theorem first_order_iff_opt_system {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : ContDiff ℝ 1 σVec)
    {UW : Submodule ℝ (ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)}
    {Ub : Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin n₁))}
    (hUW : ∀ δW ∈ UW, ContinuousOn δW (Icc (tFirst t) (tLast t)))
    (hUb : ∀ δb ∈ Ub, ContinuousOn δb (Icc (tFirst t) (tLast t)))
    {x z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hx : ∀ s, x s ∈ StateSpace t n₁) (hz : ∀ s, z s ∈ StateSpace t n₁)
    (hW : ContinuousOn W (Icc (tFirst t) (tLast t)))
    (hb : ContinuousOn b (Icc (tFirst t) (tLast t))) :
    IsFirstOrderOptimal t Jtilde σVec UW Ub x W b z ↔
      (∀ s, IsForwardSol t σVec W b (x s)) ∧
      (∀ s, IsAdjointSol t Jtilde σVec x W b z s) ∧
      (∀ δW ∈ UW, ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪δW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ = 0) ∧
      (∀ δb ∈ Ub, ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪δb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ = 0) := by
  classical
  constructor
  · intro h
    have hfwd : ∀ s, IsForwardSol t σVec W b (x s) := by
      intro s
      refine (weak_forward_iff_forward_ode ht hσ.continuous hW hb (hx s)).mp fun ez hez ↦ ?_
      have hz_all : ∀ s', (Pi.single s ez : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) s' ∈
          StateSpace t n₁ := fun s' ↦ by
        by_cases hss : s' = s <;> simp [hss, hez, (StateSpace t n₁).zero_mem]
      have h0 := h 0 0 0 (Pi.single s ez) (fun _ ↦ (StateVarSpace t n₁).zero_mem) UW.zero_mem
        Ub.zero_mem hz_all
      simp only [lagrangianDeriv_def, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero,
        zero_add, inner_zero_left, sub_zero, stateDeriv_def] at h0
      have hint_collapse : ∀ s' : Fin S,
          (∫ r in tFirst t..tLast t,
            ⟪derivWithin (0 : ℝ → EuclideanSpace ℝ (Fin n₁)) (Icc (tFirst t) (tLast t)) r,
              z s' r⟫_ℝ +
              ⟪derivWithin (x s') (Icc (tFirst t) (tLast t)) r -
                σVec (Matrix.toEuclideanLin (W r) (x s' r) + b r),
                (Pi.single s ez : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) s' r⟫_ℝ) =
            if s' = s then ∫ r in tFirst t..tLast t,
              ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r), ez r⟫_ℝ
            else 0 := fun s' ↦ by
        by_cases hss : s' = s
        · subst hss
          simp only [↓reduceIte]
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          simp [stateDeriv_def]
        · simp only [hss, ↓reduceIte]
          refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans
            intervalIntegral.integral_zero
          simp [Pi.single_eq_of_ne hss]
      simp_rw [hint_collapse] at h0
      rw [Finset.sum_ite_eq'] at h0
      simpa using h0
    have hadj : ∀ s, IsAdjointSol t Jtilde σVec x W b z s := by
      intro s
      refine (weak_form_x_iff_adjoint_ode ht Jtilde hσ s (hx s) (hz s) hW hb).mp fun ex hex ↦ ?_
      have hx_all : ∀ s', (Pi.single s ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) s' ∈
          StateVarSpace t n₁ := fun s' ↦ by
        by_cases hss : s' = s <;> simp [hss, hex, (StateVarSpace t n₁).zero_mem]
      have h0 := h (Pi.single s ex) 0 0 0 hx_all UW.zero_mem Ub.zero_mem
        (fun _ ↦ (StateSpace t n₁).zero_mem)
      simp only [lagrangianDeriv_def, Pi.zero_apply, sub_zero, inner_zero_left, inner_zero_right,
        add_zero] at h0
      have hsum1 : (∑ s' : Fin S, ⟪gradAtSlot s' Jtilde (fun s'' ↦ x s'' (tLast t)),
          (Pi.single s ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) s' (tLast t)⟫_ℝ) =
          ⟪gradAtSlot s Jtilde (fun s'' ↦ x s'' (tLast t)), ex (tLast t)⟫_ℝ := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      have hsum2 : (∑ s' : Fin S, ∫ r in tFirst t..tLast t,
          (⟪stateDeriv t ((Pi.single s ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) s') r,
            z s' r⟫_ℝ -
            ⟪(Pi.single s ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) s' r,
              dSigmaDxTranspose σVec (W r) (x s' r) (b r) (z s' r)⟫_ℝ)) =
          ∫ r in tFirst t..tLast t,
            (⟪stateDeriv t ex r, z s r⟫_ℝ -
              ⟪ex r, dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ) := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hne
          refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans
            intervalIntegral.integral_zero
          have hzero_fn : (Pi.single s ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) s' = 0 :=
            funext fun u ↦ by simp [Pi.single_eq_of_ne hne]
          simp [hzero_fn, stateDeriv_def]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      rw [hsum1, hsum2, lagrangianDeriv_x_eq_weak_form_x ht Jtilde hσ s (hx s) (hz s) hW hb hex]
        at h0
      exact h0
    have hstatW : ∀ δW ∈ UW, ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪δW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ = 0 := by
      intro δW hδW
      have h0 := h 0 δW 0 0 (fun _ ↦ (StateVarSpace t n₁).zero_mem) hδW Ub.zero_mem
        (fun _ ↦ (StateSpace t n₁).zero_mem)
      simp only [lagrangianDeriv_def, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero,
        zero_add, inner_zero_left, sub_zero, add_zero] at h0
      have hclean : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
          (⟪stateDeriv t (0 : ℝ → EuclideanSpace ℝ (Fin n₁)) r, z s r⟫_ℝ -
            ⟪δW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ)) =
          -∑ s : Fin S, ∫ r in tFirst t..tLast t,
            ⟪δW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        have : stateDeriv t (0 : ℝ → EuclideanSpace ℝ (Fin n₁)) r = 0 := by simp [stateDeriv_def]
        simp [this]
      rw [hclean, neg_eq_zero] at h0
      exact h0
    have hstatb : ∀ δb ∈ Ub, ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪δb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ = 0 := by
      intro δb hδb
      have h0 := h 0 0 δb 0 (fun _ ↦ (StateVarSpace t n₁).zero_mem) UW.zero_mem hδb
        (fun _ ↦ (StateSpace t n₁).zero_mem)
      simp only [lagrangianDeriv_def, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero,
        zero_add, inner_zero_left, sub_zero, add_zero] at h0
      have hclean : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
          (⟪stateDeriv t (0 : ℝ → EuclideanSpace ℝ (Fin n₁)) r, z s r⟫_ℝ -
            ⟪δb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ)) =
          -∑ s : Fin S, ∫ r in tFirst t..tLast t,
            ⟪δb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        have : stateDeriv t (0 : ℝ → EuclideanSpace ℝ (Fin n₁)) r = 0 := by simp [stateDeriv_def]
        simp [this]
      rw [hclean, neg_eq_zero] at h0
      exact h0
    exact ⟨hfwd, hadj, hstatW, hstatb⟩
  · rintro ⟨hfwd, hadj, hstatW, hstatb⟩ ex eW eb ez hex heW heb hez
    rw [lagrangianDeriv_def]
    have hle := (tFirst_lt_tLast ht).le
    have hsum_split : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        (⟪stateDeriv t (ex s) r, z s r⟫_ℝ -
          ⟪ex s r, dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ -
          ⟪eW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ -
          ⟪eb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ +
          ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r), ez s r⟫_ℝ)) =
        (∑ s : Fin S, ∫ r in tFirst t..tLast t,
          (⟪stateDeriv t (ex s) r, z s r⟫_ℝ -
            ⟪ex s r, dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ)) -
        (∑ s : Fin S, ∫ r in tFirst t..tLast t,
          ⟪eW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ) -
        (∑ s : Fin S, ∫ r in tFirst t..tLast t,
          ⟪eb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ) +
        (∑ s : Fin S, ∫ r in tFirst t..tLast t,
          ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r), ez s r⟫_ℝ) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hxC := (mem_stateSpace_iff.mp (hx s)).continuousOn
      have hzC := (mem_stateSpace_iff.mp (hz s)).continuousOn
      have hex1 : ex s ∈ StateSpace t n₁ :=
        mem_stateSpace_iff.mpr (mem_stateVarSpace_iff.mp (hex s)).1
      have hexC := (mem_stateSpace_iff.mp hex1).continuousOn
      have hezC := (mem_stateSpace_iff.mp (hez s)).continuousOn
      have hi1 : IntervalIntegrable
          (fun r ↦ ⟪stateDeriv t (ex s) r, z s r⟫_ℝ -
            ⟪ex s r, dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ) volume
          (tFirst t) (tLast t) :=
        (((continuousOn_stateDeriv ht hex1).inner hzC).sub
          (hexC.inner (continuousOn_dSigmaDxTranspose hσ hW hxC hb hzC))).intervalIntegrable_of_Icc
          hle
      have hiW : IntervalIntegrable
          (fun r ↦ ⟪eW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ)
          volume (tFirst t) (tLast t) :=
        ((hUW eW heW).inner
          (continuousOn_dSigmaDWTranspose hσ hW hxC hb hzC)).intervalIntegrable_of_Icc hle
      have hib : IntervalIntegrable
          (fun r ↦ ⟪eb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ) volume
          (tFirst t) (tLast t) :=
        ((hUb eb heb).inner
          (continuousOn_dSigmaDbTranspose hσ hW hxC hb hzC)).intervalIntegrable_of_Icc hle
      have hiz : IntervalIntegrable
          (fun r ↦ ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r),
            ez s r⟫_ℝ) volume (tFirst t) (tLast t) :=
        (((continuousOn_stateDeriv ht (hx s)).sub
          (hσ.continuous.comp_continuousOn ((continuousOn_matMulVec hW hxC).add hb))).inner
            hezC).intervalIntegrable_of_Icc hle
      rw [← intervalIntegral.integral_sub hi1 hiW,
        ← intervalIntegral.integral_sub (hi1.sub hiW) hib,
        ← intervalIntegral.integral_add ((hi1.sub hiW).sub hib) hiz]
    rw [hsum_split, hstatW eW heW, hstatb eb heb, sub_zero, sub_zero]
    have hz_term : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r), ez s r⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun s _ ↦
        (weak_forward_iff_forward_ode ht hσ.continuous hW hb (hx s)).mpr (hfwd s) (ez s) (hez s)
    rw [hz_term, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [lagrangianDeriv_x_eq_weak_form_x ht Jtilde hσ s (hx s) (hz s) hW hb (hex s)]
    exact (weak_form_x_iff_adjoint_ode ht Jtilde hσ s (hx s) (hz s) hW hb).mpr (hadj s)
      (ex s) (hex s)

/-- Equivalence between `IsFirstOrderOptimalTrue` and the true-space optimality system
(`first_order` ↔ `forward_prop_cont` + `adjoint_cont` + control stationarity). -/
theorem first_order_true_iff_opt_system {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : ContDiff ℝ 1 σVec)
    {x z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hx : ∀ s, x s ∈ StateSpace t n₁) (hz : ∀ s, z s ∈ StateSpace t n₁)
    (hW : W ∈ ParamTrueSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hb : b ∈ ParamTrueSpace t (EuclideanSpace ℝ (Fin n₁))) :
    IsFirstOrderOptimalTrue t Jtilde σVec x W b z ↔
      (∀ s, IsForwardSol t σVec W b (x s)) ∧
      (∀ s, IsAdjointSol t Jtilde σVec x W b z s) ∧
      (∀ δW ∈ ParamTrueSpace t (Matrix (Fin n₁) (Fin n₁) ℝ), ∑ s : Fin S,
        ∫ r in tFirst t..tLast t,
          ⟪δW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ = 0) ∧
      (∀ δb ∈ ParamTrueSpace t (EuclideanSpace ℝ (Fin n₁)), ∑ s : Fin S,
        ∫ r in tFirst t..tLast t,
          ⟪δb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ = 0) :=
  first_order_iff_opt_system ht Jtilde hσ
    (fun _ h ↦ (mem_paramTrueSpace_iff.mp h).1)
    (fun _ h ↦ (mem_paramTrueSpace_iff.mp h).1) hx hz
    (mem_paramTrueSpace_iff.mp hW).1 (mem_paramTrueSpace_iff.mp hb).1

/-- Equivalence between `IsFirstOrderOptimalFem` and the discrete FEM-space optimality system
(`first_order_discrete` ↔ `forward_prop_fem` + `adjoint_fem` + control stationarity). -/
theorem first_order_fem_iff_opt_system {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : ContDiff ℝ 1 σVec)
    {x z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hx : ∀ s, x s ∈ StateSpace t n₁) (hz : ∀ s, z s ∈ StateSpace t n₁)
    (hW : W ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hb : b ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁))) :
    IsFirstOrderOptimalFem t Jtilde σVec x W b z ↔
      (∀ s, IsForwardSol t σVec W b (x s)) ∧
      (∀ s, IsAdjointSol t Jtilde σVec x W b z s) ∧
      (∀ δW ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ), ∑ s : Fin S,
        ∫ r in tFirst t..tLast t,
          ⟪δW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ = 0) ∧
      (∀ δb ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)), ∑ s : Fin S,
        ∫ r in tFirst t..tLast t,
          ⟪δb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ = 0) :=
  first_order_iff_opt_system ht Jtilde hσ
    (fun _ h ↦ (mem_paramFemSpace_iff.mp h).1)
    (fun _ h ↦ (mem_paramFemSpace_iff.mp h).1) hx hz
    (mem_paramFemSpace_iff.mp hW).1 (mem_paramFemSpace_iff.mp hb).1

end OptimalityEquiv

end Papers.arxiv_2607_07637

end

end
