module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chen Li, Jeffrey Fang, Sasanka
   Polisetti, Yuexi Song, Glen Chou, "Robustness without Wrinkles: Parallel Simulation and
   Robust MPC for Certified Deformable Manipulation", arXiv:2606.14188 (v1),
   https://arxiv.org/abs/2606.14188v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14188.Simulator

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Implicit Differentiation, Contact Smoothing, and Analytical Policy Gradients

Formalization of the implicit differentiation backward pass, contact smoothing, and model-based
RL analytical policy gradient (APG) chain rule in Sections 3.1 & 3.3 (`contents/method.tex`) of
`arXiv:2606.14188v1`:

1. **Implicit differentiation and adjoint VJP backward pass**: `implicit_fderiv_firstStage`,
   `implicit_fderiv_secondStage`, `adjoint_vjp_simulator`, and `hasFDerivAt_loss_simulator_chain`.
2. **Analytical policy gradients (APG)**: `apgState`, `apgControl`, `apgStateDeriv`,
   `apgControlDeriv`, `apgRolloutCost`, and `hasFDerivAt_apg_rollout_cost`.
3. **Contact smoothing**: `smoothedStiffness`, `smoothedStiffness_zero_center`,
   `tendsto_smoothedStiffness_zero`, `hasFDerivAt_smoothedExp`, and
   `IsRelaxedContactComplementarity` recovering `IsContactComplementarity` at `κ = 0`.
4. **Non-degenerate witness**: coupled `Fin 3` instance with `μ = 1 / 2`, `nh = 1`, `nc = 1`,
   active boundary friction (`‖λ_t‖ = (1 / 2) * λ_n > 0`), KKT global optimality, and invertible
   first-stage Jacobian `witnessFirstStageEquiv`.

## Main declarations

- `implicit_fderiv_firstStage`, `implicit_fderiv_secondStage`, `adjoint_vjp_simulator`,
  `hasFDerivAt_loss_simulator_chain`.
- `apgState`, `apgControl`, `apgStateDeriv`, `apgControlDeriv`, `apgRolloutCost`,
  `hasFDerivAt_apg_rollout_cost`.
- `smoothedStiffness`, `smoothedStiffness_zero_center`, `tendsto_smoothedStiffness_zero`,
  `hasFDerivAt_smoothedExp`, `IsRelaxedContactComplementarity`,
  `isRelaxedContactComplementarity_zero_iff`, `IsRelaxedContactComplementarity.nonneg`,
  `IsRelaxedContactComplementarity.iff_isContactComplementarity`.
- `witnessOpP`, `witnessFirstStageEquiv`, `witnessContactJac`, `witnessLambda`, `witnessSlack`,
  `witness_firstStage_zero_and_fderiv`, `witness_secondStage_active_boundary_kkt`.

## Source correspondence

- `contents/method.tex` Section 3.1 (`\eqref{eq:diff-sim}`, contact smoothing): Sections 1 & 3.
- `contents/method.tex` Section 3.3 (APG rollout gradients): Section 2.

## Formalization Notes

None.
-/

@[expose] public section

open Filter PaperLib
open scoped Matrix Topology

namespace Papers.arxiv_2606_14188

private lemma prodLp_ext' {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-! ### 1. Implicit differentiation, adjoint VJP backward pass, and APG chain rule -/

section ImplicitDiffAndAPG

/-- Implicit Fréchet derivative of the first-stage solution `q*(θ)` solving `F(q*(θ), θ) = 0`:
`Dq* = -((∂F/∂q*)⁻¹ ∘ ∂F/∂θ)`. -/
theorem implicit_fderiv_firstStage {Q Θ R : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (F : Q → Θ → R) (qStar : Θ → Q) (θ₀ : Θ)
    (dFq : Q ≃L[ℝ] R) (dFθ : Θ →L[ℝ] R) (DqStar : Θ →L[ℝ] Q)
    (hzero : ∀ᶠ θ in 𝓝 θ₀, F (qStar θ) θ = 0)
    (hF : HasFDerivAt (fun p : Q × Θ ↦ F p.1 p.2)
      ((dFq : Q →L[ℝ] R).coprod dFθ) (qStar θ₀, θ₀))
    (hq : HasFDerivAt qStar DqStar θ₀) :
    DqStar = -(dFq.symm.toContinuousLinearMap.comp dFθ) := by
  have hpair : HasFDerivAt (fun θ ↦ (qStar θ, θ))
      (DqStar.prod (ContinuousLinearMap.id ℝ Θ)) θ₀ :=
    hq.prodMk (hasFDerivAt_id (𝕜 := ℝ) θ₀)
  have hcomp : HasFDerivAt (fun θ ↦ F (qStar θ) θ)
      (((dFq : Q →L[ℝ] R).coprod dFθ).comp (DqStar.prod (ContinuousLinearMap.id ℝ Θ))) θ₀ :=
    HasFDerivAt.comp (g := fun p : Q × Θ ↦ F p.1 p.2) (f := fun θ ↦ (qStar θ, θ)) θ₀ hF hpair
  have hconst : HasFDerivAt (fun _ : Θ ↦ (0 : R)) (0 : Θ →L[ℝ] R) θ₀ :=
    hasFDerivAt_const (0 : R) θ₀
  have heq : ((dFq : Q →L[ℝ] R).coprod dFθ).comp (DqStar.prod (ContinuousLinearMap.id ℝ Θ)) = 0 :=
    hcomp.unique (hconst.congr_of_eventuallyEq hzero)
  ext δθ
  have hpt : dFq (DqStar δθ) + dFθ δθ = 0 := by
    have h0 := DFunLike.congr_fun heq δθ
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearEquiv.coe_coe, zero_apply] using h0
  have hinv := congrArg dFq.symm (eq_neg_of_add_eq_zero_left hpt)
  rw [dFq.symm_apply_apply, map_neg] at hinv
  simpa only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hinv

/-- Implicit Fréchet derivative of the second-stage conic KKT map `G((q⁺, λ), q*) = 0`:
`(Dq⁺, Dλ) = -(K⁻¹ ∘ ∂G/∂q*)` and `Dq⁺ = -([I, 0] ∘ K⁻¹ ∘ ∂G/∂q*)`. -/
theorem implicit_fderiv_secondStage {Eq Λ Gout : Type*}
    [NormedAddCommGroup Eq] [NormedSpace ℝ Eq]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Gout] [NormedSpace ℝ Gout]
    (G : WithLp 2 (Eq × Λ) → Eq → Gout)
    (qPlus : Eq → Eq) (lam : Eq → Λ) (q₀ : Eq)
    (K : WithLp 2 (Eq × Λ) ≃L[ℝ] Gout) (dGq : Eq →L[ℝ] Gout)
    (DqPlus : Eq →L[ℝ] Eq) (Dlam : Eq →L[ℝ] Λ)
    (hzero : ∀ᶠ qStar in 𝓝 q₀, G (WithLp.toLp 2 (qPlus qStar, lam qStar)) qStar = 0)
    (hG : HasFDerivAt (fun p : WithLp 2 (Eq × Λ) × Eq ↦ G p.1 p.2)
      ((K : WithLp 2 (Eq × Λ) →L[ℝ] Gout).coprod dGq)
      (WithLp.toLp 2 (qPlus q₀, lam q₀), q₀))
    (hqPlus : HasFDerivAt qPlus DqPlus q₀) (hlam : HasFDerivAt lam Dlam q₀) :
    DqPlus = -((WithLp.fstL 2 ℝ Eq Λ).comp (K.symm.toContinuousLinearMap.comp dGq)) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ Eq Λ).symm
  let Dpair : Eq →L[ℝ] WithLp 2 (Eq × Λ) :=
    (e : Eq × Λ →L[ℝ] WithLp 2 (Eq × Λ)).comp (DqPlus.prod Dlam)
  have hpair : HasFDerivAt (fun qStar ↦ WithLp.toLp 2 (qPlus qStar, lam qStar)) Dpair q₀ :=
    e.hasFDerivAt.comp q₀ (hqPlus.prodMk hlam)
  have hDpair : Dpair = -(K.symm.toContinuousLinearMap.comp dGq) :=
    implicit_fderiv_firstStage G (fun qStar ↦ WithLp.toLp 2 (qPlus qStar, lam qStar))
      q₀ K dGq Dpair hzero hG hpair
  have hfst : (WithLp.fstL 2 ℝ Eq Λ).comp Dpair = DqPlus := by
    ext δq
    simp only [Dpair, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      WithLp.fstL_apply]
    rfl
  rw [← hfst, hDpair, ContinuousLinearMap.comp_neg]

/-- Adjoint vector-Jacobian product (VJP) backward pass for the differentiable two-stage
simulator: `(dL ∘ Dq⁺ ∘ Dq*).adjoint v` equals
`(∂F/∂θ)† ∘ (∂F/∂q*)⁻† ∘ (∂G/∂q*)† ∘ K⁻† (dL† v, 0)`. -/
theorem adjoint_vjp_simulator {Eθ Eq Λ W : Type*}
    [NormedAddCommGroup Eθ] [InnerProductSpace ℝ Eθ] [CompleteSpace Eθ]
    [NormedAddCommGroup Eq] [InnerProductSpace ℝ Eq] [CompleteSpace Eq]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (dL : Eq →L[ℝ] W) (K : WithLp 2 (Eq × Λ) ≃L[ℝ] WithLp 2 (Eq × Λ))
    (dGq : Eq →L[ℝ] WithLp 2 (Eq × Λ)) (dFq : Eq ≃L[ℝ] Eq) (dFθ : Eθ →L[ℝ] Eq)
    {DqPlus : Eq →L[ℝ] Eq} {DqStar : Eθ →L[ℝ] Eq}
    (hDqPlus : DqPlus = -((WithLp.fstL 2 ℝ Eq Λ).comp (K.symm.toContinuousLinearMap.comp dGq)))
    (hDqStar : DqStar = -(dFq.symm.toContinuousLinearMap.comp dFθ)) (v : W) :
    (dL.comp (DqPlus.comp DqStar)).adjoint v =
      dFθ.adjoint (dFq.symm.toContinuousLinearMap.adjoint
        (dGq.adjoint (K.symm.toContinuousLinearMap.adjoint
          (WithLp.toLp 2 (dL.adjoint v, (0 : Λ)))))) := by
  have hfst_adj : (WithLp.fstL 2 ℝ Eq Λ).adjoint (dL.adjoint v) =
      WithLp.toLp 2 (dL.adjoint v, (0 : Λ)) := by
    have hadj : (WithLp.fstL 2 ℝ Eq Λ).adjoint =
        { toFun := fun x ↦ WithLp.toLp 2 (x, (0 : Λ))
          map_add' := fun x y ↦ prodLp_ext' rfl (add_zero 0).symm
          map_smul' := fun r x ↦ prodLp_ext' rfl (smul_zero r).symm
          cont := by fun_prop } := by
      symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x z; rw [WithLp.prod_inner_apply]
      simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, inner_zero_left, add_zero, WithLp.fstL_apply]
      rfl
    rw [hadj]; rfl
  have hcomp : dL.comp (DqPlus.comp DqStar) =
      dL.comp ((WithLp.fstL 2 ℝ Eq Λ).comp (K.symm.toContinuousLinearMap.comp
        (dGq.comp (dFq.symm.toContinuousLinearMap.comp dFθ)))) := by
    ext δ; simp only [hDqPlus, hDqStar, ContinuousLinearMap.comp_apply, neg_apply, map_neg, neg_neg]
  rw [hcomp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.comp_apply, hfst_adj]

/-- End-to-end scalar-objective chain rule and VJP backward-pass identity when
`L(q⁺(q*(θ)))` is differentiated at `θ₀`. -/
theorem hasFDerivAt_loss_simulator_chain {Eθ Eq Λ W : Type*}
    [NormedAddCommGroup Eθ] [InnerProductSpace ℝ Eθ] [CompleteSpace Eθ]
    [NormedAddCommGroup Eq] [InnerProductSpace ℝ Eq] [CompleteSpace Eq]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {L : Eq → W} {qPlus : Eq → Eq} {qStar : Eθ → Eq} {θ₀ : Eθ} {dL : Eq →L[ℝ] W}
    (K : WithLp 2 (Eq × Λ) ≃L[ℝ] WithLp 2 (Eq × Λ))
    (dGq : Eq →L[ℝ] WithLp 2 (Eq × Λ)) (dFq : Eq ≃L[ℝ] Eq) (dFθ : Eθ →L[ℝ] Eq)
    {DqPlus : Eq →L[ℝ] Eq} {DqStar : Eθ →L[ℝ] Eq}
    (hL : HasFDerivAt L dL (qPlus (qStar θ₀))) (hqPlus : HasFDerivAt qPlus DqPlus (qStar θ₀))
    (hqStar : HasFDerivAt qStar DqStar θ₀)
    (hDqPlus : DqPlus = -((WithLp.fstL 2 ℝ Eq Λ).comp (K.symm.toContinuousLinearMap.comp dGq)))
    (hDqStar : DqStar = -(dFq.symm.toContinuousLinearMap.comp dFθ)) (v : W) :
    HasFDerivAt (fun θ ↦ L (qPlus (qStar θ))) (dL.comp (DqPlus.comp DqStar)) θ₀ ∧
      (dL.comp (DqPlus.comp DqStar)).adjoint v =
        dFθ.adjoint (dFq.symm.toContinuousLinearMap.adjoint
          (dGq.adjoint (K.symm.toContinuousLinearMap.adjoint
            (WithLp.toLp 2 (dL.adjoint v, (0 : Λ)))))) :=
  ⟨hL.comp θ₀ (hqPlus.comp θ₀ hqStar),
    adjoint_vjp_simulator dL K dGq dFq dFθ hDqPlus hDqStar v⟩

section APGDefs
variable {nq nu : ℕ} {Θ : Type*}
  (f : ℕ → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
  (π : ℕ → Θ → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu))
  (q₀ : EuclideanSpace ℝ (Fin nq))

/-- Closed-loop state trajectory along a parameterized policy `π k θ q` via
`Dynamics.stateRollout`. -/
def apgState (θ : Θ) : ℕ → EuclideanSpace ℝ (Fin nq) :=
  Dynamics.stateRollout (fun k q p ↦ f k q (π k p q)) q₀ (fun _ ↦ θ)

/-- Definitional equality for `apgState`. -/
lemma apgState_def (θ : Θ) :
    apgState f π q₀ θ =
      Dynamics.stateRollout (fun k q p ↦ f k q (π k p q)) q₀ (fun _ ↦ θ) := rfl

/-- Initial state of `apgState`. -/
@[simp, grind =] lemma apgState_zero (θ : Θ) : apgState f π q₀ θ 0 = q₀ :=
  Dynamics.stateRollout_zero _ _ _

/-- One-step transition of `apgState`. -/
@[simp, grind =] lemma apgState_succ (θ : Θ) (k : ℕ) :
    apgState f π q₀ θ (k + 1) = f k (apgState f π q₀ θ k) (π k θ (apgState f π q₀ θ k)) :=
  Dynamics.stateRollout_succ _ _ _ k

/-- Closed-loop control evaluation `u_k(θ) = π_k(θ, q_k(θ))` along `apgState`. -/
def apgControl (θ : Θ) (k : ℕ) : EuclideanSpace ℝ (Fin nu) :=
  π k θ (apgState f π q₀ θ k)

/-- Definitional equality for `apgControl`. -/
lemma apgControl_def (θ : Θ) (k : ℕ) :
    apgControl f π q₀ θ k = π k θ (apgState f π q₀ θ k) := rfl

/-- Evaluation formula for `apgControl`. -/
@[simp, grind =] lemma apgControl_apply (θ : Θ) (k : ℕ) :
    apgControl f π q₀ θ k = π k θ (apgState f π q₀ θ k) := rfl

/-- Finite-horizon rollout cost `J(θ) = ∑_{k < T} ℓ_k(q_k(θ), u_k(θ)) + ℓ_T(q_T(θ))`. -/
def apgRolloutCost (T : ℕ)
    (ℓ : Fin T → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin nq) → ℝ) (θ : Θ) : ℝ :=
  (∑ k : Fin T, ℓ k (apgState f π q₀ θ k.val) (apgControl f π q₀ θ k.val)) +
    ℓT (apgState f π q₀ θ T)

/-- Definitional equality for `apgRolloutCost`. -/
lemma apgRolloutCost_def (T : ℕ)
    (ℓ : Fin T → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin nq) → ℝ) (θ : Θ) :
    apgRolloutCost f π q₀ T ℓ ℓT θ =
      (∑ k : Fin T, ℓ k (apgState f π q₀ θ k.val) (apgControl f π q₀ θ k.val)) +
        ℓT (apgState f π q₀ θ T) := rfl

/-- Evaluation formula for `apgRolloutCost`. -/
@[simp, grind =] lemma apgRolloutCost_apply (T : ℕ)
    (ℓ : Fin T → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin nq) → ℝ) (θ : Θ) :
    apgRolloutCost f π q₀ T ℓ ℓT θ =
      (∑ k : Fin T, ℓ k (apgState f π q₀ θ k.val) (apgControl f π q₀ θ k.val)) +
        ℓT (apgState f π q₀ θ T) := rfl

end APGDefs

section APGDerivDefs
variable {nq nu : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  (A : ℕ → EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
  (B : ℕ → EuclideanSpace ℝ (Fin nu) →L[ℝ] EuclideanSpace ℝ (Fin nq))
  (Dπθ : ℕ → Θ →L[ℝ] EuclideanSpace ℝ (Fin nu))
  (Kπ : ℕ → EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nu))

/-- Recursive closed-loop state Jacobian `dq_k / dθ` for APG. -/
def apgStateDeriv : ℕ → Θ →L[ℝ] EuclideanSpace ℝ (Fin nq)
  | 0 => 0
  | k + 1 => (A k + (B k).comp (Kπ k)).comp (apgStateDeriv k) + (B k).comp (Dπθ k)

/-- Initial step of `apgStateDeriv`. -/
@[simp, grind =] lemma apgStateDeriv_zero : apgStateDeriv A B Dπθ Kπ 0 = 0 := rfl

/-- Recursive step of `apgStateDeriv`. -/
@[simp, grind =] lemma apgStateDeriv_succ (k : ℕ) :
    apgStateDeriv A B Dπθ Kπ (k + 1) =
      (A k + (B k).comp (Kπ k)).comp (apgStateDeriv A B Dπθ Kπ k) + (B k).comp (Dπθ k) := rfl

/-- Closed-loop control Jacobian `du_k / dθ = ∂π_k/∂θ + K_{π,k} (dq_k / dθ)` for APG. -/
def apgControlDeriv (k : ℕ) : Θ →L[ℝ] EuclideanSpace ℝ (Fin nu) :=
  Dπθ k + (Kπ k).comp (apgStateDeriv A B Dπθ Kπ k)

/-- Definitional equality for `apgControlDeriv`. -/
lemma apgControlDeriv_def (k : ℕ) :
    apgControlDeriv A B Dπθ Kπ k = Dπθ k + (Kπ k).comp (apgStateDeriv A B Dπθ Kπ k) := rfl

/-- Evaluation formula for `apgControlDeriv`. -/
@[simp, grind =] lemma apgControlDeriv_apply (k : ℕ) (δ : Θ) :
    apgControlDeriv A B Dπθ Kπ k δ = Dπθ k δ + Kπ k (apgStateDeriv A B Dπθ Kπ k δ) := rfl

end APGDerivDefs

private lemma hasFDerivAt_apgState_and_apgControl {nq nu : ℕ} {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (f : ℕ → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (π : ℕ → Θ → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu))
    (q₀ : EuclideanSpace ℝ (Fin nq)) (θ₀ : Θ)
    (A : ℕ → EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (B : ℕ → EuclideanSpace ℝ (Fin nu) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (Dπθ : ℕ → Θ →L[ℝ] EuclideanSpace ℝ (Fin nu))
    (Kπ : ℕ → EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nu)) (T : ℕ)
    (hf : ∀ k < T,
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin nq) × EuclideanSpace ℝ (Fin nu) ↦ f k p.1 p.2)
        ((A k).coprod (B k)) (apgState f π q₀ θ₀ k, apgControl f π q₀ θ₀ k))
    (hπ : ∀ k < T,
      HasFDerivAt (fun p : Θ × EuclideanSpace ℝ (Fin nq) ↦ π k p.1 p.2)
        ((Dπθ k).coprod (Kπ k)) (θ₀, apgState f π q₀ θ₀ k)) :
    ∀ k ≤ T,
      HasFDerivAt (fun θ ↦ apgState f π q₀ θ k) (apgStateDeriv A B Dπθ Kπ k) θ₀ ∧
      (k < T →
        HasFDerivAt (fun θ ↦ apgControl f π q₀ θ k) (apgControlDeriv A B Dπθ Kπ k) θ₀) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, fun h0 ↦ ?_⟩
    · simpa only [apgState_zero, apgStateDeriv_zero] using hasFDerivAt_const q₀ θ₀
    · have hπ0 := hπ 0 h0
      rw [apgState_zero] at hπ0
      have hpair0 : HasFDerivAt (fun θ ↦ (θ, apgState f π q₀ θ 0))
          ((ContinuousLinearMap.id ℝ Θ).prod 0) θ₀ :=
        (hasFDerivAt_id (𝕜 := ℝ) θ₀).prodMk (hasFDerivAt_const q₀ θ₀)
      have hc0 := HasFDerivAt.comp (g := fun p : Θ × EuclideanSpace ℝ (Fin nq) ↦ π 0 p.1 p.2)
        (f := fun θ ↦ (θ, apgState f π q₀ θ 0)) θ₀ hπ0 hpair0
      exact hc0.congr_fderiv (by ext δ; rfl)
  | succ k ih =>
    have hprev := ih (Nat.le_of_lt hk)
    have hsucc : HasFDerivAt (fun θ ↦ apgState f π q₀ θ (k + 1))
        (apgStateDeriv A B Dπθ Kπ (k + 1)) θ₀ := by
      have hpairk := hprev.1.prodMk (hprev.2 hk)
      have hc := HasFDerivAt.comp
        (g := fun p : EuclideanSpace ℝ (Fin nq) × EuclideanSpace ℝ (Fin nu) ↦ f k p.1 p.2)
        (f := fun θ ↦ (apgState f π q₀ θ k, apgControl f π q₀ θ k)) θ₀ (hf k hk) hpairk
      refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦
        (apgState_succ f π q₀ θ k).symm)).congr_fderiv ?_
      ext δ
      simp only [apgStateDeriv_succ, add_apply, ContinuousLinearMap.comp_apply,
        apgControlDeriv_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
        map_add]
      abel_nf
    refine ⟨hsucc, fun hlt ↦ ?_⟩
    have hpair1 := (hasFDerivAt_id (𝕜 := ℝ) θ₀).prodMk hsucc
    have hc1 := HasFDerivAt.comp (g := fun p : Θ × EuclideanSpace ℝ (Fin nq) ↦ π (k + 1) p.1 p.2)
      (f := fun θ ↦ (θ, apgState f π q₀ θ (k + 1))) θ₀ (hπ (k + 1) hlt) hpair1
    exact hc1.congr_fderiv (by ext δ; rfl)

/-- Finite-horizon analytical policy gradient (APG) chain rule along `Dynamics.stateRollout`. -/
theorem hasFDerivAt_apg_rollout_cost {nq nu : ℕ} {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (f : ℕ → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (π : ℕ → Θ → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu))
    (q₀ : EuclideanSpace ℝ (Fin nq)) (θ₀ : Θ) (T : ℕ)
    (ℓ : Fin T → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin nq) → ℝ)
    (A : ℕ → EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (B : ℕ → EuclideanSpace ℝ (Fin nu) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (Dπθ : ℕ → Θ →L[ℝ] EuclideanSpace ℝ (Fin nu))
    (Kπ : ℕ → EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nu))
    (dℓq : Fin T → EuclideanSpace ℝ (Fin nq) →L[ℝ] ℝ)
    (dℓu : Fin T → EuclideanSpace ℝ (Fin nu) →L[ℝ] ℝ)
    (dℓT : EuclideanSpace ℝ (Fin nq) →L[ℝ] ℝ)
    (hf : ∀ k < T,
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin nq) × EuclideanSpace ℝ (Fin nu) ↦ f k p.1 p.2)
        ((A k).coprod (B k)) (apgState f π q₀ θ₀ k, apgControl f π q₀ θ₀ k))
    (hπ : ∀ k < T,
      HasFDerivAt (fun p : Θ × EuclideanSpace ℝ (Fin nq) ↦ π k p.1 p.2)
        ((Dπθ k).coprod (Kπ k)) (θ₀, apgState f π q₀ θ₀ k))
    (hℓ : ∀ k : Fin T,
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin nq) × EuclideanSpace ℝ (Fin nu) ↦ ℓ k p.1 p.2)
        ((dℓq k).coprod (dℓu k)) (apgState f π q₀ θ₀ k.val, apgControl f π q₀ θ₀ k.val))
    (hℓT : HasFDerivAt ℓT dℓT (apgState f π q₀ θ₀ T)) :
    HasFDerivAt (apgRolloutCost f π q₀ T ℓ ℓT)
      ((∑ k : Fin T,
          ((dℓq k).comp (apgStateDeriv A B Dπθ Kπ k.val) +
            (dℓu k).comp (apgControlDeriv A B Dπθ Kπ k.val))) +
        dℓT.comp (apgStateDeriv A B Dπθ Kπ T)) θ₀ := by
  have htraj := hasFDerivAt_apgState_and_apgControl f π q₀ θ₀ A B Dπθ Kπ T hf hπ
  have hsum : HasFDerivAt
      (fun θ ↦ ∑ k : Fin T, ℓ k (apgState f π q₀ θ k.val) (apgControl f π q₀ θ k.val))
      (∑ k : Fin T,
        ((dℓq k).comp (apgStateDeriv A B Dπθ Kπ k.val) +
          (dℓu k).comp (apgControlDeriv A B Dπθ Kπ k.val))) θ₀ := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hpairk := (htraj k.val k.isLt.le).1.prodMk ((htraj k.val k.isLt.le).2 k.isLt)
    have hcomp := HasFDerivAt.comp
      (g := fun p : EuclideanSpace ℝ (Fin nq) × EuclideanSpace ℝ (Fin nu) ↦ ℓ k p.1 p.2)
      (f := fun θ ↦ (apgState f π q₀ θ k.val, apgControl f π q₀ θ k.val)) θ₀ (hℓ k) hpairk
    exact hcomp.congr_fderiv (by ext δ; rfl)
  exact hsum.fun_add (hℓT.comp θ₀ (htraj T le_rfl).1)

end ImplicitDiffAndAPG

/-! ### 2. Contact smoothing -/

section ContactSmoothing

/-- Exponentially smoothed holonomic stiffness operator `exp(-‖c‖ / κ) • D_max`. -/
noncomputable def smoothedStiffness (D_max : ContactVec →L[ℝ] ContactVec)
    (c : ContactVec) (κ : ℝ) : ContactVec →L[ℝ] ContactVec :=
  Real.exp (-‖c‖ / κ) • D_max

/-- Definitional equality for `smoothedStiffness`. -/
lemma smoothedStiffness_def (D_max : ContactVec →L[ℝ] ContactVec) (c : ContactVec) (κ : ℝ) :
    smoothedStiffness D_max c κ = Real.exp (-‖c‖ / κ) • D_max := rfl

/-- Evaluation formula for `smoothedStiffness`. -/
@[simp, grind =] lemma smoothedStiffness_apply (D_max : ContactVec →L[ℝ] ContactVec)
    (c v : ContactVec) (κ : ℝ) :
    smoothedStiffness D_max c κ v = Real.exp (-‖c‖ / κ) • D_max v := rfl

/-- When the constraint residual vanishes (`c = 0`), `smoothedStiffness` equals `D_max`. -/
theorem smoothedStiffness_zero_center (D_max : ContactVec →L[ℝ] ContactVec) {κ : ℝ}
    (_ : κ ≠ 0) : smoothedStiffness D_max 0 κ = D_max := by
  simp only [smoothedStiffness_def, norm_zero, neg_zero, zero_div, Real.exp_zero, one_smul]

/-- For any nonzero constraint residual `c ≠ 0`, `smoothedStiffness D_max c κ → 0` as `κ → 0⁺`. -/
theorem tendsto_smoothedStiffness_zero (D_max : ContactVec →L[ℝ] ContactVec) {c : ContactVec}
    (hc : c ≠ 0) :
    Tendsto (fun κ ↦ smoothedStiffness D_max c κ) (𝓝[>] 0) (𝓝 0) := by
  have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have harg : Tendsto (fun κ : ℝ ↦ -‖c‖ / κ) (𝓝[>] 0) atBot := by
    refine (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hnorm)).congr
      fun κ ↦ ?_
    dsimp [Function.comp]
    rw [div_eq_mul_inv, neg_mul]
  have hexp : Tendsto (fun κ ↦ Real.exp (-‖c‖ / κ)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  simpa only [smoothedStiffness_def, zero_smul] using hexp.smul_const D_max

/-- Exact Fréchet derivative of `q ↦ exp(-‖c(q)‖ / κ)` at `q` when `c(q) ≠ 0` and `κ > 0`. -/
theorem hasFDerivAt_smoothedExp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {c : E → F} {dc : E →L[ℝ] F} {q : E} {κ : ℝ}
    (hc : HasFDerivAt c dc q) (hc0 : c q ≠ 0) (_ : 0 < κ) :
    HasFDerivAt (fun x ↦ Real.exp (-‖c x‖ / κ))
      ((-(Real.exp (-‖c q‖ / κ) / (κ * ‖c q‖))) • (innerSL ℝ (c q)).comp dc) q := by
  have hnorm_pos : 0 < ‖c q‖ := norm_pos_iff.mpr hc0
  have hsqrt : HasFDerivAt (fun x ↦ ‖c x‖) (‖c q‖⁻¹ • (innerSL ℝ (c q)).comp dc) q := by
    have hraw := hc.norm_sq.sqrt (pow_ne_zero 2 hnorm_pos.ne')
    convert hraw using 1
    · funext x; rw [Real.sqrt_sq (norm_nonneg (c x))]
    · ext δ; simp only [smul_apply, ContinuousLinearMap.comp_apply, Real.sqrt_sq hnorm_pos.le,
        smul_eq_mul, two_smul, add_apply]
      field_simp [hnorm_pos.ne']; ring
  have harg : HasFDerivAt (fun x ↦ -‖c x‖ / κ)
      ((-(κ * ‖c q‖)⁻¹) • (innerSL ℝ (c q)).comp dc) q := by
    have hmul := (hsqrt.fun_neg).const_smul κ⁻¹
    convert hmul using 1
    · funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · ext δ; simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      rw [mul_inv]; ring
  have hexp := harg.exp
  convert hexp using 1
  ext δ; simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [div_eq_mul_inv]; ring

/-- Relaxed contact complementarity `(J(q)(q⁺ - q) + [φ(q), 0, 0]ᵀ)ᵀ λ = κ` used for contact
smoothing (`κ ≥ 0`). -/
def IsRelaxedContactComplementarity {nq : ℕ} (μ : ℝ) (hμ : 0 ≤ μ) (κ : ℝ)
    (J : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec))
    (phi : EuclideanSpace ℝ (Fin nq) → ℝ)
    (q qPlus : EuclideanSpace ℝ (Fin nq)) (lam : ContactVec) : Prop :=
  let s := J q (qPlus - q) + normalContactVec (phi q)
  s ∈ dualFrictionCone μ hμ ∧ lam ∈ frictionCone μ hμ ∧ inner ℝ s lam = κ

/-- Definitional equality for `IsRelaxedContactComplementarity`. -/
lemma isRelaxedContactComplementarity_def {nq : ℕ} (μ : ℝ) (hμ : 0 ≤ μ) (κ : ℝ)
    (J : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec))
    (phi : EuclideanSpace ℝ (Fin nq) → ℝ)
    (q qPlus : EuclideanSpace ℝ (Fin nq)) (lam : ContactVec) :
    IsRelaxedContactComplementarity μ hμ κ J phi q qPlus lam =
      (J q (qPlus - q) + normalContactVec (phi q) ∈ dualFrictionCone μ hμ ∧
        lam ∈ frictionCone μ hμ ∧
        inner ℝ (J q (qPlus - q) + normalContactVec (phi q)) lam = κ) := rfl

/-- Characterization of `IsRelaxedContactComplementarity`. -/
@[simp, grind =] lemma isRelaxedContactComplementarity_iff {nq : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) {κ : ℝ}
    {J : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : EuclideanSpace ℝ (Fin nq) → ℝ}
    {q qPlus : EuclideanSpace ℝ (Fin nq)} {lam : ContactVec} :
    IsRelaxedContactComplementarity μ hμ κ J phi q qPlus lam ↔
      J q (qPlus - q) + normalContactVec (phi q) ∈ dualFrictionCone μ hμ ∧
        lam ∈ frictionCone μ hμ ∧
        inner ℝ (J q (qPlus - q) + normalContactVec (phi q)) lam = κ := .rfl

/-- At `κ = 0`, `IsRelaxedContactComplementarity` equals `IsContactComplementarity`. -/
theorem isRelaxedContactComplementarity_zero_iff {nq : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {J : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : EuclideanSpace ℝ (Fin nq) → ℝ}
    {q qPlus : EuclideanSpace ℝ (Fin nq)} {lam : ContactVec} :
    IsRelaxedContactComplementarity μ hμ 0 J phi q qPlus lam ↔
      IsContactComplementarity J phi μ hμ q qPlus lam := .rfl

/-- Any solution of `IsRelaxedContactComplementarity` satisfies `0 ≤ κ`. -/
theorem IsRelaxedContactComplementarity.nonneg {nq : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) {κ : ℝ}
    {J : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : EuclideanSpace ℝ (Fin nq) → ℝ}
    {q qPlus : EuclideanSpace ℝ (Fin nq)} {lam : ContactVec}
    (hrel : IsRelaxedContactComplementarity μ hμ κ J phi q qPlus lam) : 0 ≤ κ := by
  rw [← hrel.2.2]
  exact inner_nonneg_of_mem_dualFrictionCone_of_mem_frictionCone hμ hrel.1 hrel.2.1

/-- A solution of `IsRelaxedContactComplementarity` satisfies `IsContactComplementarity` if and
only if `κ = 0`. -/
theorem IsRelaxedContactComplementarity.iff_isContactComplementarity {nq : ℕ} {μ : ℝ}
    (hμ : 0 ≤ μ) {κ : ℝ}
    {J : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : EuclideanSpace ℝ (Fin nq) → ℝ}
    {q qPlus : EuclideanSpace ℝ (Fin nq)} {lam : ContactVec}
    (hrel : IsRelaxedContactComplementarity μ hμ κ J phi q qPlus lam) :
    IsContactComplementarity J phi μ hμ q qPlus lam ↔ κ = 0 := by
  refine ⟨fun hc ↦ hrel.2.2.symm.trans hc.2.2, fun h0 ↦ ?_⟩; subst h0; exact hrel

end ContactSmoothing

/-! ### 3. Non-degenerate coupled witness (`μ = 1/2`, `nq = 3`, `nh = 1`, `nc = 1`) -/

section NonDegenerateWitness

private lemma fin3_ext_of_cases {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) (h2 : x.ofLp 2 = y.ofLp 2) :
    x = y := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i <;> assumption

/-- Symmetric positive definite off-diagonal-coupled operator `P` on `EuclideanSpace ℝ (Fin 3)`
mapping `(x₀, x₁, x₂) ↦ (4 x₀ + 5 x₁, 5 x₀ + 7 x₁, x₂)`. -/
noncomputable def witnessOpP : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[4 * x.ofLp 0 + 5 * x.ofLp 1, 5 * x.ofLp 0 + 7 * x.ofLp 1, x.ofLp 2]
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' := fun (r : ℝ) x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring }

/-- Coordinate evaluation formula for `witnessOpP`. -/
@[simp, grind =] lemma witnessOpP_apply (x : EuclideanSpace ℝ (Fin 3)) :
    witnessOpP x = !₂[4 * x.ofLp 0 + 5 * x.ofLp 1, 5 * x.ofLp 0 + 7 * x.ofLp 1, x.ofLp 2] := rfl

private lemma witnessOpP_isSelfAdjoint : IsSelfAdjoint witnessOpP := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real,
    witnessOpP_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma witnessOpP_posDef :
    ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 < inner ℝ x (witnessOpP x) := by
  intro x hx
  have hinner : 4 * inner ℝ x (witnessOpP x) =
      (4 * x.ofLp 0 + 5 * x.ofLp 1) ^ 2 + 3 * (x.ofLp 1) ^ 2 + 4 * (x.ofLp 2) ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real,
      witnessOpP_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hnz : (4 * x.ofLp 0 + 5 * x.ofLp 1) ^ 2 + 3 * (x.ofLp 1) ^ 2 + 4 * (x.ofLp 2) ^ 2 > 0 := by
    by_contra hle; push Not at hle
    have h0 : (4 * x.ofLp 0 + 5 * x.ofLp 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
    have h1 : (x.ofLp 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x.ofLp 0 + 5 * x.ofLp 1), sq_nonneg (x.ofLp 2)]
    have h2 : (x.ofLp 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x.ofLp 0 + 5 * x.ofLp 1), sq_nonneg (x.ofLp 1)]
    have hx1 : x.ofLp 1 = 0 := sq_eq_zero_iff.mp h1
    have hx2 : x.ofLp 2 = 0 := sq_eq_zero_iff.mp h2
    have hx0 : x.ofLp 0 = 0 := by have hm := sq_eq_zero_iff.mp h0; linarith
    exact hx (fin3_ext_of_cases hx0 hx1 hx2)
  linarith

/-- Nonzero off-diagonal coupling of `witnessOpP` between coordinates `0` and `1`. -/
theorem witnessOpP_offDiagonal_ne_zero :
    inner ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) (witnessOpP !₂[0, 1, 0]) = 5 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real,
    witnessOpP_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Invertible first-stage Jacobian `witnessOpP + id` packaged as a `ContinuousLinearEquiv`. -/
noncomputable def witnessFirstStageEquiv :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ witnessOpP x + x
      invFun := fun y ↦
        !₂[(8 * y.ofLp 0 - 5 * y.ofLp 1) / 15, (-5 * y.ofLp 0 + 5 * y.ofLp 1) / 15, y.ofLp 2 / 2]
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by fin_cases i <;> (simp; ring)
      map_smul' := fun (r : ℝ) x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
      left_inv := fun x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring
      right_inv := fun y ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring }

/-- Coercion equality for `witnessFirstStageEquiv`. -/
@[simp, grind =] lemma witnessFirstStageEquiv_coe :
    (witnessFirstStageEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      witnessOpP + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext x i; rfl

/-- Canonical isometric embedding `ℝ³ →L[ℝ] ContactVec` used in the coupled witness. -/
noncomputable def witnessContactJac :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ContactVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp 0, (!₂[x.ofLp 1, x.ofLp 2] : EuclideanSpace ℝ (Fin 2)))
      map_add' := fun x y ↦ congrArg (WithLp.toLp 2)
        (Prod.ext rfl (PiLp.ext fun i ↦ by fin_cases i <;> rfl))
      map_smul' := fun r x ↦ congrArg (WithLp.toLp 2)
        (Prod.ext rfl (PiLp.ext fun i ↦ by fin_cases i <;> rfl)) }

/-- Evaluation formula for `witnessContactJac`. -/
@[simp, grind =] lemma witnessContactJac_apply (x : EuclideanSpace ℝ (Fin 3)) :
    witnessContactJac x =
      WithLp.toLp 2 (x.ofLp 0, (!₂[x.ofLp 1, x.ofLp 2] : EuclideanSpace ℝ (Fin 2))) := rfl

private lemma witnessContactJac_adjoint (w : ContactVec) :
    witnessContactJac.adjoint w = !₂[w.fst, w.snd.ofLp 0, w.snd.ofLp 1] := by
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, WithLp.prod_inner_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    RCLike.inner_apply, RCLike.conj_to_real, witnessContactJac_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_fst, WithLp.ofLp_snd]
  ring

/-- Non-degenerate boundary friction force `λ = (2, !₂[1, 0])` on the boundary of
`frictionCone (1 / 2)`. -/
def witnessLambda : ContactVec :=
  WithLp.toLp 2 ((2 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))

/-- Non-degenerate sliding velocity slack `s = (1, !₂[-2, 0])` on the boundary of
`dualFrictionCone (1 / 2)`. -/
def witnessSlack : ContactVec :=
  WithLp.toLp 2 ((1 : ℝ), (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)))

/-- First-stage witness state `q* = !₂[1, 0, 0]` solving `firstStageResidual = 0` at `q = 0`,
`u = !₂[5, 5, 0]` with invertible Jacobian `witnessFirstStageEquiv`. -/
theorem witness_firstStage_zero_and_fderiv :
    let qStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let q : EuclideanSpace ℝ (Fin 3) := 0
    let u : EuclideanSpace ℝ (Fin 3) := !₂[5, 5, 0]
    let J : Fin 1 → EuclideanSpace ℝ (Fin 3) →
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      fun _ _ ↦ ContinuousLinearMap.id ℝ _
    let D : Fin 1 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ ContinuousLinearMap.id ℝ _
    let c : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
    firstStageResidual witnessOpP (fun _ ↦ 0) (fun v ↦ v) 1 J D c qStar q u = 0 ∧
      HasFDerivAt (fun x ↦ firstStageResidual witnessOpP (fun _ ↦ 0) (fun v ↦ v) 1 J D c x q u)
        (witnessFirstStageEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        qStar := by
  intro qStar q u J D c
  refine ⟨?_, ?_⟩
  · refine fin3_ext_of_cases ?_ ?_ ?_ <;>
      · simp only [firstStageResidual_def, one_pow, div_one, one_smul, add_zero, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, ContinuousLinearMap.adjoint_id,
          witnessOpP_apply, PiLp.zero_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
          Pi.sub_apply, J, D, c, qStar, q, u]
        norm_num
  · have hfd := hasFDerivAt_firstStageResidual witnessOpP (fun _ ↦ 0) (fun v ↦ v) 1 J D c 0
      qStar q u (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) qStar)
    convert hfd using 1
    ext x i
    simp only [witnessFirstStageEquiv_coe, firstStageJacobian_apply, one_pow, div_one, one_smul,
      add_apply, ContinuousLinearMap.id_apply, zero_apply, add_zero, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, ContinuousLinearMap.adjoint_id, J, D]

/-- Non-degenerate second-stage KKT, active cone-boundary friction (`‖λ_t‖ = (1 / 2) * λ_n > 0`),
and strict global optimality witness for `μ = 1 / 2`, `nq = 3`, `nc = 1`. -/
theorem witness_secondStage_active_boundary_kkt :
    let hμ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let qStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let qPlus : EuclideanSpace ℝ (Fin 3) := !₂[4, -2, 0]
    let Jc : Fin 1 → EuclideanSpace ℝ (Fin 3) →
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] ContactVec) := fun _ _ ↦ witnessContactJac
    let phi : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ -2
    let lam : Fin 1 → ContactVec := fun _ ↦ witnessLambda
    witnessLambda ∈ frictionCone (1 / 2) hμ ∧
      ‖witnessLambda.snd‖ = (1 / 2 : ℝ) * witnessLambda.fst ∧
      0 < witnessLambda.fst ∧
      witnessSlack ∈ dualFrictionCone (1 / 2) hμ ∧
      witnessSlack ≠ 0 ∧
      inner ℝ witnessSlack witnessLambda = 0 ∧
      IsSecondStageKKT (1 / 2) hμ Jc phi witnessOpP qStar qPlus lam ∧
      (∀ q', secondStageFeasible (1 / 2) hμ Jc phi qStar q' →
        secondStageObj witnessOpP qStar qPlus ≤ secondStageObj witnessOpP qStar q') ∧
      (∀ q', secondStageFeasible (1 / 2) hμ Jc phi qStar q' →
        secondStageObj witnessOpP qStar q' ≤ secondStageObj witnessOpP qStar qPlus →
        q' = qPlus) := by
  intro hμ qStar qPlus Jc phi lam
  have hnorm_lam : ‖witnessLambda.snd‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp only [witnessLambda, WithLp.toLp_snd, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_one]
  have hnorm_slack : ‖witnessSlack.snd‖ = 2 := by
    rw [PiLp.norm_eq_of_L2]
    simp only [witnessSlack, WithLp.toLp_snd, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, abs_neg, abs_two, abs_zero]
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlam_mem : witnessLambda ∈ frictionCone (1 / 2) hμ := by
    rw [mem_frictionCone_iff, hnorm_lam]; norm_num [witnessLambda]
  have hslack_mem : witnessSlack ∈ dualFrictionCone (1 / 2) hμ := by
    rw [mem_dualFrictionCone_iff, hnorm_slack]; norm_num [witnessSlack]
  have hslack_ne : witnessSlack ≠ 0 := by
    intro h0; have hfst := congrArg (fun z : ContactVec ↦ z.fst) h0; norm_num [witnessSlack] at hfst
  have hinner0 : inner ℝ witnessSlack witnessLambda = 0 := by
    rw [WithLp.prod_inner_apply]
    simp only [witnessSlack, witnessLambda, WithLp.ofLp_toLp, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hs_eq : Jc 0 qStar (qPlus - qStar) + normalContactVec (phi 0 qStar) = witnessSlack := by
    refine prodLp_ext' ?_ (PiLp.ext fun i ↦ ?_)
    · simp only [Jc, phi, witnessContactJac_apply, WithLp.add_fst, WithLp.toLp_fst,
        normalContactVec_fst, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, witnessSlack,
        qPlus, qStar]
      norm_num
    · fin_cases i <;>
        · simp only [Jc, witnessContactJac_apply, WithLp.add_snd, WithLp.toLp_snd,
            normalContactVec_snd, add_zero, WithLp.ofLp_sub, Pi.sub_apply, witnessSlack, qPlus,
            qStar]
          norm_num
  have hstat : witnessOpP (qPlus - qStar) = ∑ i : Fin 1, (Jc i qStar).adjoint (lam i) := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [Jc, lam]; rw [witnessContactJac_adjoint]
    refine fin3_ext_of_cases ?_ ?_ ?_ <;>
      · simp only [witnessLambda, WithLp.toLp_fst, WithLp.toLp_snd, qPlus, qStar]
        norm_num
  have hkkt : IsSecondStageKKT (1 / 2) hμ Jc phi witnessOpP qStar qPlus lam := by
    refine ⟨witnessOpP_isSelfAdjoint, hstat, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Fin.eq_zero i, hs_eq]; exact hslack_mem
    · rw [Fin.eq_zero i]; exact hlam_mem
    · rw [Fin.eq_zero i, hs_eq]; exact hinner0
  refine ⟨hlam_mem, ?_, ?_, hslack_mem, hslack_ne, hinner0, hkkt, ?_, ?_⟩
  · rw [hnorm_lam]; norm_num [witnessLambda]
  · norm_num [witnessLambda]
  · exact fun q' hq' ↦
      secondStage_globalMin_of_kkt hμ (fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · simp only [inner_zero_left, le_refl]
        · exact (witnessOpP_posDef x hx).le) hkkt hq'
  · exact fun q' hq' hle ↦
      secondStage_unique_globalMin_of_kkt hμ witnessOpP_posDef hkkt hq' hle

end NonDegenerateWitness

end Papers.arxiv_2606_14188
