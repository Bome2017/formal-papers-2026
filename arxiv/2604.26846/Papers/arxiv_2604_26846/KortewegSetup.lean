module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zagorka Matić, Srboljub Simić, and Peter Ván, "Constitutive Modelling of Korteweg Fluids Using
Liu's Method", arXiv:2604.26846 (v1), https://arxiv.org/abs/2604.26846. Original paper
copyright (c) 2026 Zagorka Matić, Srboljub Simić, and Peter Ván, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_26846.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Korteweg Fluids: State-Space Chain Rules and Process-Direction Coefficients

Formalizes Sections 4.1–4.3 setup of *Constitutive Modelling of Korteweg Fluids Using Liu's
Method* (`arXiv:2604.26846v1`), proving spacetime regularity and chain rules on the constitutive
state space $\mathcal{C} = \{\rho, \rho_{,k}, \rho_{,kl}, \theta, \theta_{,k}, D_{kl}\}$ and
defining the process-direction coefficients and basic residual form for
`\eqref{rezidualna nejednakost Kortevegovi fluidi}`.

## Main declarations

- `Papers.arxiv_2604_26846.KortewegFieldsSmoothAt`,
  `Papers.arxiv_2604_26846.KortewegConstitDiffAt`: joint spacetime field regularity and
  state-space differentiability predicates.
- `Papers.arxiv_2604_26846.contDiffAt_dx`, `Papers.arxiv_2604_26846.dt_kState_comp`,
  `Papers.arxiv_2604_26846.dx_kState_comp`: spatial-derivative regularity transfer and spacetime
  chain rules along `kState F`.
- `Papers.arxiv_2604_26846.dt_kSField`, `Papers.arxiv_2604_26846.dx_kSField`,
  `Papers.arxiv_2604_26846.dx_kPhiField`, `Papers.arxiv_2604_26846.dx_kQField`,
  `Papers.arxiv_2604_26846.dx_kTField`: spacetime derivatives of Korteweg constitutive fields.
- `Papers.arxiv_2604_26846.kCoeffDtRho`, ..., `Papers.arxiv_2604_26846.kCoeffVorticity`:
  exact coefficients in `\eqref{rezidualna nejednakost Kortevegovi fluidi}` and
  `\eqref{Trho Kortevegovi fluidi}`–`\eqref{Wij Kortevegovi fluidi}`.
- `Papers.arxiv_2604_26846.kBasicResidualForm`,
  `Papers.arxiv_2604_26846.kProcessDirectionForm`,
  `Papers.arxiv_2604_26846.kExtendedProcessForm`: process-direction and basic residual forms.

## Source correspondence

Corresponds to Sections 4.1–4.3 of
`MSV_Korteweg_Fluids.tex` (`arXiv:2604.26846v1`):
- `\eqref{zakon održanja mase Kortevegovi fluidi}`–`\eqref{gradijent odrzanja mase}`:
  `massBalanceLHS`, `momentumBalanceLHS`, `energyBalanceLHS`, `gradMassBalanceLHS`.
- `\eqref{CSS_Korteweg}`–`\eqref{totalni izvod}`: `KortewegState`, `ksD*_sTotalFn`.
- `\eqref{rezidualna nejednakost Kortevegovi fluidi}`–
  `\eqref{osnovna rezidualna nejednakost Kortevegovi fluidi}`: `kCoeff*`, `kBasicResidualForm`,
  `kProcessDirectionForm`, `kExtendedProcessForm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2604_26846

/-! ### Joint spacetime regularity and constitutive state-space chain rules -/

/-- Joint spacetime $C^3$/$C^2$ regularity for Korteweg fluid fields at `(t, x)`: $\rho$ is
jointly $C^3$ while $\mathbf{v}$ and $\theta$ are jointly $C^2$. -/
def KortewegFieldsSmoothAt (F : ThermoFluidFields) (t : ℝ) (x : Vec3) : Prop :=
  ContDiffAt ℝ 3 (fun p : ℝ × Vec3 ↦ F.rho p.1 p.2) (t, x) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ F.v p.1 p.2) (t, x) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ F.theta p.1 p.2) (t, x)

/-- Iff unfolding of `KortewegFieldsSmoothAt`. -/
@[simp, grind =]
theorem kortewegFieldsSmoothAt_iff (F : ThermoFluidFields) (t : ℝ) (x : Vec3) :
    KortewegFieldsSmoothAt F t x ↔
      ContDiffAt ℝ 3 (fun p : ℝ × Vec3 ↦ F.rho p.1 p.2) (t, x) ∧
        ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ F.v p.1 p.2) (t, x) ∧
        ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ F.theta p.1 p.2) (t, x) :=
  Iff.rfl

/-- State-space differentiability assumptions for a Korteweg constitutive closure at `st`. -/
def KortewegConstitDiffAt (C : KortewegConstitutive) (st : KortewegState) : Prop :=
  DifferentiableAt ℝ C.eFn st ∧
    DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn st, kortewegSubStateOf st) ∧
    (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ C.tFn s i j) st) ∧
    (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ C.qFn s j) st) ∧
    (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ C.phiFn s j) st)

/-- Iff unfolding of `KortewegConstitDiffAt`. -/
@[simp, grind =]
theorem kortewegConstitDiffAt_iff (C : KortewegConstitutive) (st : KortewegState) :
    KortewegConstitDiffAt C st ↔
      DifferentiableAt ℝ C.eFn st ∧
        DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
          (C.eFn st, kortewegSubStateOf st) ∧
        (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ C.tFn s i j) st) ∧
        (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ C.qFn s j) st) ∧
        (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ C.phiFn s j) st) :=
  Iff.rfl

/-- Taking a spatial partial derivative `dx i` reduces joint spacetime $C^{m+1}$ regularity to
joint spacetime $C^m$ regularity. -/
theorem contDiffAt_dx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) {f : ℝ → Vec3 → F} {t : ℝ} {x : Vec3} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) (fun p : ℝ × Vec3 ↦ f p.1 p.2) (t, x)) :
    ContDiffAt ℝ m (fun p : ℝ × Vec3 ↦ dx i f p.1 p.2) (t, x) := by
  let g : ℝ × Vec3 → F := fun p ↦ f p.1 p.2
  have hg_ev : ∀ᶠ p : ℝ × Vec3 in nhds (t, x), DifferentiableAt ℝ g p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_cast)
  have heq : (fun p : ℝ × Vec3 ↦ dx i f p.1 p.2) =ᶠ[nhds (t, x)]
      fun p : ℝ × Vec3 ↦ fderiv ℝ g p (0, vecBasis i) := by
    filter_upwards [hg_ev] with p hp
    have hcomp : HasFDerivAt (fun y : Vec3 ↦ g (p.1, y))
        ((fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 := by
      simpa only [Function.comp_def] using
        hp.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    rw [dx_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hfd : ContDiffAt ℝ m (fderiv ℝ g) (t, x) :=
    hf.fderiv_right (m := m) (by norm_cast)
  have happ : ContDiffAt ℝ m (fun p : ℝ × Vec3 ↦ fderiv ℝ g p (0, vecBasis i)) (t, x) :=
    (ContinuousLinearMap.apply ℝ F ((0, vecBasis i) : ℝ × Vec3)).contDiff.comp_contDiffAt
      (t, x) hfd
  exact happ.congr_of_eventuallyEq heq

/-- Joint $C^m$ spacetime regularity at `(t, x)` implies spatial $C^m$ regularity at `x`. -/
theorem contDiffAt_spatial_of_joint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Vec3 → F} {t : ℝ} {x : Vec3} {m : ℕ}
    (hf : ContDiffAt ℝ m (fun p : ℝ × Vec3 ↦ f p.1 p.2) (t, x)) :
    ContDiffAt ℝ m (f t) x :=
  hf.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- Joint $C^1$ spacetime regularity at `(t, x)` implies time differentiability at `t`. -/
theorem differentiableAt_time_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Vec3 → F} {t : ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ f p.1 p.2) (t, x)) :
    DifferentiableAt ℝ (fun τ ↦ f τ x) t := by
  have hd : HasDerivAt (fun τ ↦ f τ x)
      (fderiv ℝ (fun p : ℝ × Vec3 ↦ f p.1 p.2) (t, x) (1, 0)) t := by
    simpa only [Function.comp_def, id_eq] using
      (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact hd.differentiableAt

/-- Joint $C^1$ spacetime regularity at `(t, x)` implies spatial differentiability at `x`. -/
theorem differentiableAt_space_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Vec3 → F} {t : ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ f p.1 p.2) (t, x)) :
    DifferentiableAt ℝ (f t) x := by
  simpa only [Function.comp_def] using
    (hf.differentiableAt one_ne_zero).comp x
      ((differentiableAt_const t).prodMk (differentiableAt_id (𝕜 := ℝ)))

theorem strainRate_contDiffAt {v : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hv : ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ v p.1 p.2) (t, x)) (k l : Fin 3) :
    ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ strainRate v p.1 p.2 k l) (t, x) := by
  have hvk : ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ v p.1 p.2 k) (t, x) := by
    simpa only [Function.comp_def, vecCoordCLM_apply] using
      (vecCoordCLM k).contDiff.comp_contDiffAt (t, x) hv
  have hvl : ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ v p.1 p.2 l) (t, x) := by
    simpa only [Function.comp_def, vecCoordCLM_apply] using
      (vecCoordCLM l).contDiff.comp_contDiffAt (t, x) hv
  have h1 := contDiffAt_dx (f := fun τ y ↦ v τ y k) (m := 1) l hvk
  have h2 := contDiffAt_dx (f := fun τ y ↦ v τ y l) (m := 1) k hvl
  have heq : (fun p : ℝ × Vec3 ↦ strainRate v p.1 p.2 k l) =
      fun p : ℝ × Vec3 ↦ (1 / 2 : ℝ) *
        (dx l (fun τ y ↦ v τ y k) p.1 p.2 + dx k (fun τ y ↦ v τ y l) p.1 p.2) := by
    ext p; exact strainRate_apply v p.1 p.2 k l
  rw [heq]
  exact contDiffAt_const.mul (h1.add h2)

/-- Joint `KortewegFieldsSmoothAt` implies differentiability in time of `fun τ ↦ kState F τ x`
and provides its explicit time-derivative tangent vector. -/
theorem hasDerivAt_kState_time {F : ThermoFluidFields} {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x) :
    HasDerivAt (fun τ ↦ kState F τ x)
      ⟨dt F.rho t x,
        WithLp.toLp 2 (fun k ↦ dt (dx k F.rho) t x),
        (fun k l ↦ dt (fun τ y ↦ spatialHess F.rho τ y k l) t x),
        dt F.theta t x,
        WithLp.toLp 2 (fun k ↦ dt (dx k F.theta) t x),
        (fun k l ↦ dt (fun τ y ↦ strainRate F.v τ y k l) t x)⟩ t := by
  rcases (kortewegFieldsSmoothAt_iff F t x).mp hsmooth with ⟨hrho3, hv2, hth2⟩
  have hrho1 : ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ F.rho p.1 p.2) (t, x) := hrho3.of_le (by norm_num)
  have hth1 : ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ F.theta p.1 p.2) (t, x) := hth2.of_le (by norm_num)
  have hgr_cd : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ dx k F.rho p.1 p.2) (t, x) :=
    fun k ↦ contDiffAt_dx k hrho3
  have hhr_cd : ∀ k l : Fin 3,
      ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ dx l (dx k F.rho) p.1 p.2) (t, x) :=
    fun k l ↦ contDiffAt_dx l (hgr_cd k)
  have hgt_cd : ∀ k : Fin 3, ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ dx k F.theta p.1 p.2) (t, x) :=
    fun k ↦ contDiffAt_dx k hth2
  have h_rho : HasDerivAt (fun τ ↦ F.rho τ x) (dt F.rho t x) t :=
    (differentiableAt_time_of_contDiffAt hrho1).hasDerivAt
  have h_gr : HasDerivAt (fun τ ↦ spatialGrad F.rho τ x)
      (WithLp.toLp 2 (fun k ↦ dt (dx k F.rho) t x)) t := by
    have hpi : HasDerivAt (fun τ k ↦ dx k F.rho τ x) (fun k ↦ dt (dx k F.rho) t x) t :=
      hasDerivAt_pi.mpr fun k ↦
        (differentiableAt_time_of_contDiffAt ((hgr_cd k).of_le (by norm_num))).hasDerivAt
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      t hpi
  have h_hr : HasDerivAt (fun τ ↦ spatialHess F.rho τ x)
      (fun k l ↦ dt (fun τ y ↦ spatialHess F.rho τ y k l) t x) t :=
    hasDerivAt_pi.mpr fun k ↦ hasDerivAt_pi.mpr fun l ↦
      (differentiableAt_time_of_contDiffAt (hhr_cd k l)).hasDerivAt
  have h_th : HasDerivAt (fun τ ↦ F.theta τ x) (dt F.theta t x) t :=
    (differentiableAt_time_of_contDiffAt hth1).hasDerivAt
  have h_gt : HasDerivAt (fun τ ↦ spatialGrad F.theta τ x)
      (WithLp.toLp 2 (fun k ↦ dt (dx k F.theta) t x)) t := by
    have hpi : HasDerivAt (fun τ k ↦ dx k F.theta τ x) (fun k ↦ dt (dx k F.theta) t x) t :=
      hasDerivAt_pi.mpr fun k ↦ (differentiableAt_time_of_contDiffAt (hgt_cd k)).hasDerivAt
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      t hpi
  have h_D : HasDerivAt (fun τ ↦ strainRate F.v τ x)
      (fun k l ↦ dt (fun τ y ↦ strainRate F.v τ y k l) t x) t :=
    hasDerivAt_pi.mpr fun k ↦ hasDerivAt_pi.mpr fun l ↦
      (differentiableAt_time_of_contDiffAt (f := fun τ y ↦ strainRate F.v τ y k l)
        (strainRate_contDiffAt hv2 k l)).hasDerivAt
  have hprod := HasDerivAt.prodMk h_rho
    (HasDerivAt.prodMk h_gr (HasDerivAt.prodMk h_hr
      (HasDerivAt.prodMk h_th (HasDerivAt.prodMk h_gt h_D))))
  exact kortewegStateEquiv.symm.hasFDerivAt.comp_hasDerivAt t hprod

/-- Joint `KortewegFieldsSmoothAt` implies spatial differentiability of `kState F t` at `x`
and gives its explicit directional derivative along `vecBasis j`. -/
theorem hasFDerivAt_kState_space (j : Fin 3) {F : ThermoFluidFields} {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x) :
    DifferentiableAt ℝ (kState F t) x ∧
      fderiv ℝ (kState F t) x (vecBasis j) =
        ⟨dx j F.rho t x,
          WithLp.toLp 2 (fun k ↦ dx j (dx k F.rho) t x),
          (fun k l ↦ dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x),
          dx j F.theta t x,
          WithLp.toLp 2 (fun k ↦ dx j (dx k F.theta) t x),
          (fun k l ↦ dx j (fun τ y ↦ strainRate F.v τ y k l) t x)⟩ := by
  rcases (kortewegFieldsSmoothAt_iff F t x).mp hsmooth with ⟨hrho3, hv2, hth2⟩
  have hrho1 : ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ F.rho p.1 p.2) (t, x) := hrho3.of_le (by norm_num)
  have hth1 : ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ F.theta p.1 p.2) (t, x) := hth2.of_le (by norm_num)
  have hgr_cd : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ dx k F.rho p.1 p.2) (t, x) :=
    fun k ↦ contDiffAt_dx k hrho3
  have hhr_cd : ∀ k l : Fin 3,
      ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ dx l (dx k F.rho) p.1 p.2) (t, x) :=
    fun k l ↦ contDiffAt_dx l (hgr_cd k)
  have hgt_cd : ∀ k : Fin 3, ContDiffAt ℝ 1 (fun p : ℝ × Vec3 ↦ dx k F.theta p.1 p.2) (t, x) :=
    fun k ↦ contDiffAt_dx k hth2
  have h_rho := (differentiableAt_space_of_contDiffAt hrho1).hasFDerivAt
  have h_gr : HasFDerivAt (fun y ↦ spatialGrad F.rho t y)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (dx k F.rho t) x)) x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp x
      (hasFDerivAt_pi.mpr fun k ↦
        (differentiableAt_space_of_contDiffAt ((hgr_cd k).of_le (by norm_num))).hasFDerivAt)
  have h_hr : HasFDerivAt (fun y ↦ spatialHess F.rho t y)
      (ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.pi fun l ↦
        fderiv ℝ (fun y ↦ spatialHess F.rho t y k l) x) x :=
    hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_pi.mpr fun l ↦
      (differentiableAt_space_of_contDiffAt (hhr_cd k l)).hasFDerivAt
  have h_th := (differentiableAt_space_of_contDiffAt hth1).hasFDerivAt
  have h_gt : HasFDerivAt (fun y ↦ spatialGrad F.theta t y)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (dx k F.theta t) x)) x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp x
      (hasFDerivAt_pi.mpr fun k ↦ (differentiableAt_space_of_contDiffAt (hgt_cd k)).hasFDerivAt)
  have h_D : HasFDerivAt (fun y ↦ strainRate F.v t y)
      (ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.pi fun l ↦
        fderiv ℝ (fun y ↦ strainRate F.v t y k l) x) x :=
    hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_pi.mpr fun l ↦
      (differentiableAt_space_of_contDiffAt (f := fun τ y ↦ strainRate F.v τ y k l)
        (strainRate_contDiffAt hv2 k l)).hasFDerivAt
  have hprod := h_rho.prodMk (h_gr.prodMk (h_hr.prodMk (h_th.prodMk (h_gt.prodMk h_D))))
  have hks := kortewegStateEquiv.symm.hasFDerivAt.comp x hprod
  refine ⟨hks.differentiableAt, ?_⟩
  have heq : (⇑kortewegStateEquiv.symm ∘ fun y ↦
      (F.rho t y, spatialGrad F.rho t y, spatialHess F.rho t y,
        F.theta t y, spatialGrad F.theta t y, strainRate F.v t y)) = kState F t := rfl
  have hfd := hks.fderiv
  rw [heq] at hfd
  rw [hfd]
  refine KortewegState.ext ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Time derivative chain rule for `g (kState F τ x)`. -/
theorem dt_kState_comp {F : ThermoFluidFields} {g : KortewegState → ℝ} {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x)
    (hg : DifferentiableAt ℝ g (kState F t x)) :
    dt (fun τ y ↦ g (kState F τ y)) t x =
      ksDRho g (kState F t x) * dt F.rho t x +
        (∑ k : Fin 3, ksDGradRho k g (kState F t x) * dt (dx k F.rho) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDHessRho k l g (kState F t x) * dt (fun τ y ↦ spatialHess F.rho τ y k l) t x) +
        ksDTheta g (kState F t x) * dt F.theta t x +
        (∑ k : Fin 3, ksDGradTheta k g (kState F t x) * dt (dx k F.theta) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDStrain k l g (kState F t x) * dt (fun τ y ↦ strainRate F.v τ y k l) t x) := by
  have hcomp : HasDerivAt (fun τ ↦ g (kState F τ x))
      (fderiv ℝ g (kState F t x)
        (⟨dt F.rho t x,
          WithLp.toLp 2 (fun k ↦ dt (dx k F.rho) t x),
          (fun k l ↦ dt (fun τ y ↦ spatialHess F.rho τ y k l) t x),
          dt F.theta t x,
          WithLp.toLp 2 (fun k ↦ dt (dx k F.theta) t x),
          (fun k l ↦ dt (fun τ y ↦ strainRate F.v τ y k l) t x)⟩ : KortewegState)) t := by
    simpa only [Function.comp_def] using
      hg.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_kState_time hsmooth)
  rw [dt_def, hcomp.deriv, clm_kState_apply]
  simp only [ksDRho_def, ksDGradRho_def, ksDHessRho_def, ksDTheta_def, ksDGradTheta_def,
    ksDStrain_def, ksDirDeriv_def, smul_eq_mul, mul_comm]

/-- Spatial derivative chain rule for `g (kState F t y)` along `vecBasis j`. -/
theorem dx_kState_comp (j : Fin 3) {F : ThermoFluidFields} {g : KortewegState → ℝ}
    {t : ℝ} {x : Vec3} (hsmooth : KortewegFieldsSmoothAt F t x)
    (hg : DifferentiableAt ℝ g (kState F t x)) :
    dx j (fun τ y ↦ g (kState F τ y)) t x =
      ksDRho g (kState F t x) * dx j F.rho t x +
        (∑ k : Fin 3, ksDGradRho k g (kState F t x) * dx j (dx k F.rho) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDHessRho k l g (kState F t x) * dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x) +
        ksDTheta g (kState F t x) * dx j F.theta t x +
        (∑ k : Fin 3, ksDGradTheta k g (kState F t x) * dx j (dx k F.theta) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDStrain k l g (kState F t x) * dx j (fun τ y ↦ strainRate F.v τ y k l) t x) := by
  obtain ⟨hk_diff, hk_fd⟩ := hasFDerivAt_kState_space j hsmooth
  have hcomp : HasFDerivAt (fun y ↦ g (kState F t y))
      ((fderiv ℝ g (kState F t x)).comp (fderiv ℝ (kState F t) x)) x := by
    simpa only [Function.comp_def] using hg.hasFDerivAt.comp x hk_diff.hasFDerivAt
  rw [dx_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, hk_fd, clm_kState_apply]
  simp only [ksDRho_def, ksDGradRho_def, ksDHessRho_def, ksDTheta_def, ksDGradTheta_def,
    ksDStrain_def, ksDirDeriv_def, smul_eq_mul, mul_comm]

theorem k_sTotalFn_diffAt {C : KortewegConstitutive} {st : KortewegState}
    (he : DifferentiableAt ℝ C.eFn st)
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn st, kortewegSubStateOf st)) :
    DifferentiableAt ℝ C.sTotalFn st := by
  have hs' : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      ((fun s : KortewegState ↦ (C.eFn s, kortewegSubStateOf s)) st) := hs
  have hcomp : HasFDerivAt (fun s ↦ C.sTotalFn s)
      ((fderiv ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
        (C.eFn st, kortewegSubStateOf st)).comp
          ((fderiv ℝ C.eFn st).prod kortewegSubStateOfCLM)) st := by
    simpa only [Function.comp_def, kortewegSTotalFn_def, kortewegSubStateOfCLM_apply] using
      hs'.hasFDerivAt.comp st (he.hasFDerivAt.prodMk kortewegSubStateOfCLM.hasFDerivAt)
  exact hcomp.differentiableAt

/-- Time derivative of Korteweg specific entropy `kSField F C` via total derivatives
`\eqref{totalni izvod}`. -/
theorem dt_kSField {F : ThermoFluidFields} {C : KortewegConstitutive} {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x)
    (he : DifferentiableAt ℝ C.eFn (kState F t x))
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn (kState F t x), kortewegSubStateOf (kState F t x))) :
    dt (kSField F C) t x =
      C.totalRho (kState F t x) * dt F.rho t x +
        (∑ k : Fin 3, C.totalGradRho k (kState F t x) * dt (dx k F.rho) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          C.totalHessRho k l (kState F t x) * dt (fun τ y ↦ spatialHess F.rho τ y k l) t x) +
        C.totalTheta (kState F t x) * dt F.theta t x +
        (∑ k : Fin 3, C.totalGradTheta k (kState F t x) * dt (dx k F.theta) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          C.totalStrain k l (kState F t x) * dt (fun τ y ↦ strainRate F.v τ y k l) t x) := by
  have hcomp := dt_kState_comp hsmooth (k_sTotalFn_diffAt he hs)
  rw [ksDRho_sTotalFn C he hs, ksDTheta_sTotalFn C he hs] at hcomp
  simp_rw [ksDGradRho_sTotalFn C _ he hs, ksDHessRho_sTotalFn C _ _ he hs,
    ksDGradTheta_sTotalFn C _ he hs, ksDStrain_sTotalFn C _ _ he hs] at hcomp
  have heq : kSField F C = fun τ y ↦ C.sTotalFn (kState F τ y) :=
    funext fun τ ↦ funext fun y ↦ kSField_def F C τ y
  rw [heq]
  exact hcomp

/-- Spatial derivative of Korteweg specific entropy `kSField F C` via total derivatives
`\eqref{totalni izvod}`. -/
theorem dx_kSField (j : Fin 3) {F : ThermoFluidFields} {C : KortewegConstitutive}
    {t : ℝ} {x : Vec3} (hsmooth : KortewegFieldsSmoothAt F t x)
    (he : DifferentiableAt ℝ C.eFn (kState F t x))
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn (kState F t x), kortewegSubStateOf (kState F t x))) :
    dx j (kSField F C) t x =
      C.totalRho (kState F t x) * dx j F.rho t x +
        (∑ k : Fin 3, C.totalGradRho k (kState F t x) * dx j (dx k F.rho) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          C.totalHessRho k l (kState F t x) *
            dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x) +
        C.totalTheta (kState F t x) * dx j F.theta t x +
        (∑ k : Fin 3, C.totalGradTheta k (kState F t x) * dx j (dx k F.theta) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          C.totalStrain k l (kState F t x) *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) := by
  have hcomp := dx_kState_comp j hsmooth (k_sTotalFn_diffAt he hs)
  rw [ksDRho_sTotalFn C he hs, ksDTheta_sTotalFn C he hs] at hcomp
  simp_rw [ksDGradRho_sTotalFn C _ he hs, ksDHessRho_sTotalFn C _ _ he hs,
    ksDGradTheta_sTotalFn C _ he hs, ksDStrain_sTotalFn C _ _ he hs] at hcomp
  have heq : kSField F C = fun τ y ↦ C.sTotalFn (kState F τ y) :=
    funext fun τ ↦ funext fun y ↦ kSField_def F C τ y
  rw [heq]
  exact hcomp

/-- Spatial derivative of Korteweg entropy flux component `kPhiField F C _ _ j`. -/
theorem dx_kPhiField (j : Fin 3) {F : ThermoFluidFields} {C : KortewegConstitutive}
    {t : ℝ} {x : Vec3} (hsmooth : KortewegFieldsSmoothAt F t x)
    (hphi : DifferentiableAt ℝ (fun s ↦ C.phiFn s j) (kState F t x)) :
    dx j (fun τ y ↦ kPhiField F C τ y j) t x =
      ksDRho (fun s ↦ C.phiFn s j) (kState F t x) * dx j F.rho t x +
        (∑ k : Fin 3,
          ksDGradRho k (fun s ↦ C.phiFn s j) (kState F t x) * dx j (dx k F.rho) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDHessRho k l (fun s ↦ C.phiFn s j) (kState F t x) *
            dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x) +
        ksDTheta (fun s ↦ C.phiFn s j) (kState F t x) * dx j F.theta t x +
        (∑ k : Fin 3,
          ksDGradTheta k (fun s ↦ C.phiFn s j) (kState F t x) * dx j (dx k F.theta) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDStrain k l (fun s ↦ C.phiFn s j) (kState F t x) *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) := by
  have heq : (fun τ y ↦ kPhiField F C τ y j) = fun τ y ↦ C.phiFn (kState F τ y) j := by
    ext τ y; exact congrArg (fun v : Vec3 ↦ v j) (kPhiField_def F C τ y)
  rw [heq]
  exact dx_kState_comp j hsmooth hphi

/-- Spatial derivative of Korteweg heat flux component `kQField F C _ _ j`. -/
theorem dx_kQField (j : Fin 3) {F : ThermoFluidFields} {C : KortewegConstitutive}
    {t : ℝ} {x : Vec3} (hsmooth : KortewegFieldsSmoothAt F t x)
    (hq : DifferentiableAt ℝ (fun s ↦ C.qFn s j) (kState F t x)) :
    dx j (fun τ y ↦ kQField F C τ y j) t x =
      ksDRho (fun s ↦ C.qFn s j) (kState F t x) * dx j F.rho t x +
        (∑ k : Fin 3,
          ksDGradRho k (fun s ↦ C.qFn s j) (kState F t x) * dx j (dx k F.rho) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDHessRho k l (fun s ↦ C.qFn s j) (kState F t x) *
            dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x) +
        ksDTheta (fun s ↦ C.qFn s j) (kState F t x) * dx j F.theta t x +
        (∑ k : Fin 3,
          ksDGradTheta k (fun s ↦ C.qFn s j) (kState F t x) * dx j (dx k F.theta) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDStrain k l (fun s ↦ C.qFn s j) (kState F t x) *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) := by
  have heq : (fun τ y ↦ kQField F C τ y j) = fun τ y ↦ C.qFn (kState F τ y) j := by
    ext τ y; exact congrArg (fun v : Vec3 ↦ v j) (kQField_def F C τ y)
  rw [heq]
  exact dx_kState_comp j hsmooth hq

/-- Spatial derivative of Korteweg stress tensor component `kTField F C _ _ i j`. -/
theorem dx_kTField (i j : Fin 3) {F : ThermoFluidFields} {C : KortewegConstitutive}
    {t : ℝ} {x : Vec3} (hsmooth : KortewegFieldsSmoothAt F t x)
    (ht : DifferentiableAt ℝ (fun s ↦ C.tFn s i j) (kState F t x)) :
    dx j (fun τ y ↦ kTField F C τ y i j) t x =
      ksDRho (fun s ↦ C.tFn s i j) (kState F t x) * dx j F.rho t x +
        (∑ k : Fin 3,
          ksDGradRho k (fun s ↦ C.tFn s i j) (kState F t x) * dx j (dx k F.rho) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDHessRho k l (fun s ↦ C.tFn s i j) (kState F t x) *
            dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x) +
        ksDTheta (fun s ↦ C.tFn s i j) (kState F t x) * dx j F.theta t x +
        (∑ k : Fin 3,
          ksDGradTheta k (fun s ↦ C.tFn s i j) (kState F t x) * dx j (dx k F.theta) t x) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDStrain k l (fun s ↦ C.tFn s i j) (kState F t x) *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) := by
  have heq : (fun τ y ↦ kTField F C τ y i j) = fun τ y ↦ C.tFn (kState F τ y) i j := by
    ext τ y; exact congrFun (congrFun (kTField_def F C τ y) i) j
  rw [heq]
  exact dx_kState_comp j hsmooth ht

/-! ### Korteweg extended entropy decomposition
(`\eqref{rezidualna nejednakost Kortevegovi fluidi}`) -/

/-- Coefficient of $\partial_t \rho$ (`\eqref{Trho Kortevegovi fluidi}`). -/
def kCoeffDtRho (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) : ℝ :=
  C.sTotalFn st + st.rho * C.totalRho st - L.lamRho - (∑ i : Fin 3, L.lamV i * v i) -
    (1 / 2 : ℝ) * L.lamE * ‖v‖ ^ 2 - L.lamE * C.eFn st -
    L.lamE * st.rho * ksDRho C.eFn st

/-- Coefficient of $\partial_t \rho_{,k}$ (`\eqref{Trho_,k Kortevegovi fluidi}`). -/
def kCoeffDtGradRho (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (k : Fin 3) : ℝ :=
  st.rho * C.totalGradRho k st - L.lamE * st.rho * ksDGradRho k C.eFn st - L.lamGradRho k

/-- Coefficient of $\partial_t \rho_{,kl}$ (`\eqref{Trho_,kl Kortevegovi fluidi}`). -/
def kCoeffDtHessRho (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (k l : Fin 3) : ℝ :=
  st.rho * C.totalHessRho k l st - L.lamE * st.rho * ksDHessRho k l C.eFn st

/-- Coefficient of $\partial_t v_i$ (`\eqref{Tv_i Kortevegovi fluidi}`). -/
def kCoeffDtV (st : KortewegState) (v : Vec3) (L : KortewegMultipliers) (i : Fin 3) : ℝ :=
  -(L.lamV i) * st.rho - L.lamE * st.rho * v i

/-- Coefficient of $\partial_t \theta$ (`\eqref{Ttheta Kortevegovi fluidi}`). -/
def kCoeffDtTheta (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) : ℝ :=
  st.rho * C.totalTheta st - L.lamE * st.rho * ksDTheta C.eFn st

/-- Coefficient of $\partial_t \theta_{,k}$ (`\eqref{Ttheta_,k Kortevegovi fluidi}`). -/
def kCoeffDtGradTheta (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (k : Fin 3) : ℝ :=
  st.rho * C.totalGradTheta k st - L.lamE * st.rho * ksDGradTheta k C.eFn st

/-- Coefficient of $\partial_t D_{kl}$ (`\eqref{TD_kl Kortevegovi fluidi}`). -/
def kCoeffDtStrain (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (k l : Fin 3) : ℝ :=
  st.rho * C.totalStrain k l st - L.lamE * st.rho * ksDStrain k l C.eFn st

/-- Coefficient of $\partial_{x_j} \rho$ in `\eqref{osnovna rezidualna nejednakost
Kortevegovi fluidi}`. -/
def kCoeffDxRho (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j : Fin 3) : ℝ :=
  C.sTotalFn st * v j + st.rho * C.totalRho st * v j + ksDRho (fun s ↦ C.phiFn s j) st -
    L.lamRho * v j - (∑ i : Fin 3, L.lamV i * v i) * v j +
    (∑ i : Fin 3, L.lamV i * ksDRho (fun s ↦ C.tFn s i j) st) -
    (1 / 2 : ℝ) * L.lamE * ‖v‖ ^ 2 * v j - L.lamE * C.eFn st * v j -
    L.lamE * st.rho * ksDRho C.eFn st * v j +
    (∑ i : Fin 3, L.lamE * ksDRho (fun s ↦ C.tFn s i j) st * v i) -
    L.lamE * ksDRho (fun s ↦ C.qFn s j) st

/-- Coefficient of $\partial_{x_j} \rho_{,k}$ in `\eqref{osnovna rezidualna nejednakost
Kortevegovi fluidi}`. -/
def kCoeffDxGradRho (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j k : Fin 3) : ℝ :=
  st.rho * C.totalGradRho k st * v j + ksDGradRho k (fun s ↦ C.phiFn s j) st +
    (∑ i : Fin 3, L.lamV i * ksDGradRho k (fun s ↦ C.tFn s i j) st) -
    L.lamE * st.rho * ksDGradRho k C.eFn st * v j +
    (∑ i : Fin 3, L.lamE * ksDGradRho k (fun s ↦ C.tFn s i j) st * v i) -
    L.lamE * ksDGradRho k (fun s ↦ C.qFn s j) st - L.lamGradRho k * v j

/-- Coefficient of $\partial_{x_j} \rho_{,kl}$ (`\eqref{X_jrho_,kl Kortevegovi fluidi}`). -/
def kCoeffDxHessRho (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j k l : Fin 3) : ℝ :=
  st.rho * C.totalHessRho k l st * v j + ksDHessRho k l (fun s ↦ C.phiFn s j) st +
    (∑ i : Fin 3, L.lamV i * ksDHessRho k l (fun s ↦ C.tFn s i j) st) -
    L.lamE * st.rho * ksDHessRho k l C.eFn st * v j +
    (∑ i : Fin 3, L.lamE * ksDHessRho k l (fun s ↦ C.tFn s i j) st * v i) -
    L.lamE * ksDHessRho k l (fun s ↦ C.qFn s j) st

/-- Coefficient of $\partial_{x_j} \theta$ in `\eqref{osnovna rezidualna nejednakost
Kortevegovi fluidi}`. -/
def kCoeffDxTheta (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j : Fin 3) : ℝ :=
  st.rho * C.totalTheta st * v j + ksDTheta (fun s ↦ C.phiFn s j) st +
    (∑ i : Fin 3, L.lamV i * ksDTheta (fun s ↦ C.tFn s i j) st) -
    L.lamE * st.rho * ksDTheta C.eFn st * v j +
    (∑ i : Fin 3, L.lamE * ksDTheta (fun s ↦ C.tFn s i j) st * v i) -
    L.lamE * ksDTheta (fun s ↦ C.qFn s j) st

/-- Coefficient of $\partial_{x_j} \theta_{,k}$ (`\eqref{X_jtheta_,k Kortevegovi fluidi}`). -/
def kCoeffDxGradTheta (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j k : Fin 3) : ℝ :=
  st.rho * C.totalGradTheta k st * v j + ksDGradTheta k (fun s ↦ C.phiFn s j) st +
    (∑ i : Fin 3, L.lamV i * ksDGradTheta k (fun s ↦ C.tFn s i j) st) -
    L.lamE * st.rho * ksDGradTheta k C.eFn st * v j +
    (∑ i : Fin 3, L.lamE * ksDGradTheta k (fun s ↦ C.tFn s i j) st * v i) -
    L.lamE * ksDGradTheta k (fun s ↦ C.qFn s j) st

/-- Coefficient of $\partial_{x_j} D_{kl}$ (`\eqref{X_jD_kl Kortevegovi fluidi}`). -/
def kCoeffDxStrain (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j k l : Fin 3) : ℝ :=
  st.rho * C.totalStrain k l st * v j + ksDStrain k l (fun s ↦ C.phiFn s j) st +
    (∑ i : Fin 3, L.lamV i * ksDStrain k l (fun s ↦ C.tFn s i j) st) -
    L.lamE * st.rho * ksDStrain k l C.eFn st * v j +
    (∑ i : Fin 3, L.lamE * ksDStrain k l (fun s ↦ C.tFn s i j) st * v i) -
    L.lamE * ksDStrain k l (fun s ↦ C.qFn s j) st - L.lamGradRho j * st.rho * kronecker k l

/-- Coefficient of $D_{ij}$ in `\eqref{osnovna rezidualna nejednakost Kortevegovi fluidi}`. -/
def kCoeffStrain (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (i j : Fin 3) : ℝ :=
  st.rho * C.sTotalFn st * kronecker i j - L.lamRho * st.rho * kronecker i j -
    L.lamV i * st.rho * v j - (∑ k : Fin 3, L.lamV k * st.rho * v k) * kronecker i j -
    L.lamE * st.rho * v i * v j -
    (1 / 2 : ℝ) * st.rho * ‖v‖ ^ 2 * L.lamE * kronecker i j -
    L.lamE * st.rho * C.eFn st * kronecker i j + L.lamE * C.tFn st i j -
    (∑ k : Fin 3, L.lamGradRho k * st.gradRho k) * kronecker i j -
    L.lamGradRho j * st.gradRho i

/-- Coefficient of $W_{ij}$ (`\eqref{Wij Kortevegovi fluidi}`). -/
def kCoeffVorticity (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (i j : Fin 3) : ℝ :=
  -(L.lamV i) * st.rho * v j - L.lamE * st.rho * v i * v j + L.lamE * C.tFn st i j -
    L.lamGradRho j * st.gradRho i

/-- Definitional unfolding of `kCoeffDtRho`. -/
theorem kCoeffDtRho_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) :
    kCoeffDtRho st v C L =
      C.sTotalFn st + st.rho * C.totalRho st - L.lamRho - (∑ i : Fin 3, L.lamV i * v i) -
        (1 / 2 : ℝ) * L.lamE * ‖v‖ ^ 2 - L.lamE * C.eFn st -
        L.lamE * st.rho * ksDRho C.eFn st := rfl

/-- Definitional unfolding of `kCoeffDtGradRho`. -/
theorem kCoeffDtGradRho_def (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (k : Fin 3) :
    kCoeffDtGradRho st C L k =
      st.rho * C.totalGradRho k st - L.lamE * st.rho * ksDGradRho k C.eFn st -
        L.lamGradRho k := rfl

/-- Definitional unfolding of `kCoeffDtHessRho`. -/
theorem kCoeffDtHessRho_def (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (k l : Fin 3) :
    kCoeffDtHessRho st C L k l =
      st.rho * C.totalHessRho k l st - L.lamE * st.rho * ksDHessRho k l C.eFn st := rfl

/-- Definitional unfolding of `kCoeffDtV`. -/
theorem kCoeffDtV_def (st : KortewegState) (v : Vec3) (L : KortewegMultipliers) (i : Fin 3) :
    kCoeffDtV st v L i = -(L.lamV i) * st.rho - L.lamE * st.rho * v i := rfl

/-- Definitional unfolding of `kCoeffDtTheta`. -/
theorem kCoeffDtTheta_def (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) :
    kCoeffDtTheta st C L = st.rho * C.totalTheta st - L.lamE * st.rho * ksDTheta C.eFn st := rfl

/-- Definitional unfolding of `kCoeffDtGradTheta`. -/
theorem kCoeffDtGradTheta_def (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (k : Fin 3) :
    kCoeffDtGradTheta st C L k =
      st.rho * C.totalGradTheta k st - L.lamE * st.rho * ksDGradTheta k C.eFn st := rfl

/-- Definitional unfolding of `kCoeffDtStrain`. -/
theorem kCoeffDtStrain_def (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (k l : Fin 3) :
    kCoeffDtStrain st C L k l =
      st.rho * C.totalStrain k l st - L.lamE * st.rho * ksDStrain k l C.eFn st := rfl

/-- Definitional unfolding of `kCoeffDxRho`. -/
theorem kCoeffDxRho_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j : Fin 3) :
    kCoeffDxRho st v C L j =
      C.sTotalFn st * v j + st.rho * C.totalRho st * v j + ksDRho (fun s ↦ C.phiFn s j) st -
        L.lamRho * v j - (∑ i : Fin 3, L.lamV i * v i) * v j +
        (∑ i : Fin 3, L.lamV i * ksDRho (fun s ↦ C.tFn s i j) st) -
        (1 / 2 : ℝ) * L.lamE * ‖v‖ ^ 2 * v j - L.lamE * C.eFn st * v j -
        L.lamE * st.rho * ksDRho C.eFn st * v j +
        (∑ i : Fin 3, L.lamE * ksDRho (fun s ↦ C.tFn s i j) st * v i) -
        L.lamE * ksDRho (fun s ↦ C.qFn s j) st := rfl

/-- Definitional unfolding of `kCoeffDxGradRho`. -/
theorem kCoeffDxGradRho_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j k : Fin 3) :
    kCoeffDxGradRho st v C L j k =
      st.rho * C.totalGradRho k st * v j + ksDGradRho k (fun s ↦ C.phiFn s j) st +
        (∑ i : Fin 3, L.lamV i * ksDGradRho k (fun s ↦ C.tFn s i j) st) -
        L.lamE * st.rho * ksDGradRho k C.eFn st * v j +
        (∑ i : Fin 3, L.lamE * ksDGradRho k (fun s ↦ C.tFn s i j) st * v i) -
        L.lamE * ksDGradRho k (fun s ↦ C.qFn s j) st - L.lamGradRho k * v j := rfl

/-- Definitional unfolding of `kCoeffDxHessRho`. -/
theorem kCoeffDxHessRho_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j k l : Fin 3) :
    kCoeffDxHessRho st v C L j k l =
      st.rho * C.totalHessRho k l st * v j + ksDHessRho k l (fun s ↦ C.phiFn s j) st +
        (∑ i : Fin 3, L.lamV i * ksDHessRho k l (fun s ↦ C.tFn s i j) st) -
        L.lamE * st.rho * ksDHessRho k l C.eFn st * v j +
        (∑ i : Fin 3, L.lamE * ksDHessRho k l (fun s ↦ C.tFn s i j) st * v i) -
        L.lamE * ksDHessRho k l (fun s ↦ C.qFn s j) st := rfl

/-- Definitional unfolding of `kCoeffDxTheta`. -/
theorem kCoeffDxTheta_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j : Fin 3) :
    kCoeffDxTheta st v C L j =
      st.rho * C.totalTheta st * v j + ksDTheta (fun s ↦ C.phiFn s j) st +
        (∑ i : Fin 3, L.lamV i * ksDTheta (fun s ↦ C.tFn s i j) st) -
        L.lamE * st.rho * ksDTheta C.eFn st * v j +
        (∑ i : Fin 3, L.lamE * ksDTheta (fun s ↦ C.tFn s i j) st * v i) -
        L.lamE * ksDTheta (fun s ↦ C.qFn s j) st := rfl

/-- Definitional unfolding of `kCoeffDxGradTheta`. -/
theorem kCoeffDxGradTheta_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j k : Fin 3) :
    kCoeffDxGradTheta st v C L j k =
      st.rho * C.totalGradTheta k st * v j + ksDGradTheta k (fun s ↦ C.phiFn s j) st +
        (∑ i : Fin 3, L.lamV i * ksDGradTheta k (fun s ↦ C.tFn s i j) st) -
        L.lamE * st.rho * ksDGradTheta k C.eFn st * v j +
        (∑ i : Fin 3, L.lamE * ksDGradTheta k (fun s ↦ C.tFn s i j) st * v i) -
        L.lamE * ksDGradTheta k (fun s ↦ C.qFn s j) st := rfl

/-- Definitional unfolding of `kCoeffDxStrain`. -/
theorem kCoeffDxStrain_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j k l : Fin 3) :
    kCoeffDxStrain st v C L j k l =
      st.rho * C.totalStrain k l st * v j + ksDStrain k l (fun s ↦ C.phiFn s j) st +
        (∑ i : Fin 3, L.lamV i * ksDStrain k l (fun s ↦ C.tFn s i j) st) -
        L.lamE * st.rho * ksDStrain k l C.eFn st * v j +
        (∑ i : Fin 3, L.lamE * ksDStrain k l (fun s ↦ C.tFn s i j) st * v i) -
        L.lamE * ksDStrain k l (fun s ↦ C.qFn s j) st -
        L.lamGradRho j * st.rho * kronecker k l := rfl

/-- Definitional unfolding of `kCoeffStrain`. -/
theorem kCoeffStrain_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (i j : Fin 3) :
    kCoeffStrain st v C L i j =
      st.rho * C.sTotalFn st * kronecker i j - L.lamRho * st.rho * kronecker i j -
        L.lamV i * st.rho * v j - (∑ k : Fin 3, L.lamV k * st.rho * v k) * kronecker i j -
        L.lamE * st.rho * v i * v j -
        (1 / 2 : ℝ) * st.rho * ‖v‖ ^ 2 * L.lamE * kronecker i j -
        L.lamE * st.rho * C.eFn st * kronecker i j + L.lamE * C.tFn st i j -
        (∑ k : Fin 3, L.lamGradRho k * st.gradRho k) * kronecker i j -
        L.lamGradRho j * st.gradRho i := rfl

/-- Definitional unfolding of `kCoeffVorticity`. -/
theorem kCoeffVorticity_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (i j : Fin 3) :
    kCoeffVorticity st v C L i j =
      -(L.lamV i) * st.rho * v j - L.lamE * st.rho * v i * v j + L.lamE * C.tFn st i j -
        L.lamGradRho j * st.gradRho i := rfl

/-- Basic residual left-hand side `\eqref{osnovna rezidualna nejednakost Kortevegovi fluidi}`
evaluated on `st : KortewegState` and `v : Vec3`. -/
def kBasicResidualForm (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) : ℝ :=
  (∑ j : Fin 3, st.gradRho j * kCoeffDxRho st v C L j) +
    (∑ j : Fin 3, ∑ k : Fin 3, st.hessRho k j * kCoeffDxGradRho st v C L j k) +
    (∑ j : Fin 3, st.gradTheta j * kCoeffDxTheta st v C L j) +
    (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j * kCoeffStrain st v C L i j)

/-- Definitional unfolding of `kBasicResidualForm`. -/
theorem kBasicResidualForm_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) :
    kBasicResidualForm st v C L =
      (∑ j : Fin 3, st.gradRho j * kCoeffDxRho st v C L j) +
        (∑ j : Fin 3, ∑ k : Fin 3, st.hessRho k j * kCoeffDxGradRho st v C L j k) +
        (∑ j : Fin 3, st.gradTheta j * kCoeffDxTheta st v C L j) +
        (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j * kCoeffStrain st v C L i j) := rfl

/-- Linear form in the Korteweg process-direction vector
`\eqref{ProcessDirectionVector-Korteweg}`. -/
def kProcessDirectionForm (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers)
    (dtRho : ℝ) (dtGradRho : Fin 3 → ℝ) (dtHessRho : Mat3) (dtV : Fin 3 → ℝ)
    (dtTheta : ℝ) (dtGradTheta : Fin 3 → ℝ) (dtStrain : Mat3)
    (dxHessRho : Fin 3 → Mat3) (dxGradTheta : Mat3) (dxStrain : Fin 3 → Mat3) : ℝ :=
  dtRho * kCoeffDtRho st v C L +
    (∑ k : Fin 3, dtGradRho k * kCoeffDtGradRho st C L k) +
    (∑ k : Fin 3, ∑ l : Fin 3, dtHessRho k l * kCoeffDtHessRho st C L k l) +
    (∑ i : Fin 3, dtV i * kCoeffDtV st v L i) +
    dtTheta * kCoeffDtTheta st C L +
    (∑ k : Fin 3, dtGradTheta k * kCoeffDtGradTheta st C L k) +
    (∑ k : Fin 3, ∑ l : Fin 3, dtStrain k l * kCoeffDtStrain st C L k l) +
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      dxHessRho j k l * kCoeffDxHessRho st v C L j k l) +
    (∑ j : Fin 3, ∑ k : Fin 3, dxGradTheta j k * kCoeffDxGradTheta st v C L j k) +
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      dxStrain j k l * kCoeffDxStrain st v C L j k l)

/-- Definitional unfolding of `kProcessDirectionForm`. -/
theorem kProcessDirectionForm_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers)
    (dtRho : ℝ) (dtGradRho : Fin 3 → ℝ) (dtHessRho : Mat3) (dtV : Fin 3 → ℝ)
    (dtTheta : ℝ) (dtGradTheta : Fin 3 → ℝ) (dtStrain : Mat3)
    (dxHessRho : Fin 3 → Mat3) (dxGradTheta : Mat3) (dxStrain : Fin 3 → Mat3) :
    kProcessDirectionForm st v C L dtRho dtGradRho dtHessRho dtV dtTheta dtGradTheta dtStrain
        dxHessRho dxGradTheta dxStrain =
      dtRho * kCoeffDtRho st v C L +
        (∑ k : Fin 3, dtGradRho k * kCoeffDtGradRho st C L k) +
        (∑ k : Fin 3, ∑ l : Fin 3, dtHessRho k l * kCoeffDtHessRho st C L k l) +
        (∑ i : Fin 3, dtV i * kCoeffDtV st v L i) +
        dtTheta * kCoeffDtTheta st C L +
        (∑ k : Fin 3, dtGradTheta k * kCoeffDtGradTheta st C L k) +
        (∑ k : Fin 3, ∑ l : Fin 3, dtStrain k l * kCoeffDtStrain st C L k l) +
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          dxHessRho j k l * kCoeffDxHessRho st v C L j k l) +
        (∑ j : Fin 3, ∑ k : Fin 3, dxGradTheta j k * kCoeffDxGradTheta st v C L j k) +
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          dxStrain j k l * kCoeffDxStrain st v C L j k l) := rfl

/-- Full right-hand side of `\eqref{rezidualna nejednakost Kortevegovi fluidi}` combining
`kProcessDirectionForm`, `kBasicResidualForm`, and the vorticity contraction. -/
def kExtendedProcessForm (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers)
    (dtRho : ℝ) (dtGradRho : Fin 3 → ℝ) (dtHessRho : Mat3) (dtV : Fin 3 → ℝ)
    (dtTheta : ℝ) (dtGradTheta : Fin 3 → ℝ) (dtStrain : Mat3)
    (dxHessRho : Fin 3 → Mat3) (dxGradTheta : Mat3) (dxStrain : Fin 3 → Mat3)
    (W : Mat3) : ℝ :=
  kProcessDirectionForm st v C L dtRho dtGradRho dtHessRho dtV dtTheta dtGradTheta dtStrain
      dxHessRho dxGradTheta dxStrain +
    kBasicResidualForm st v C L +
    (∑ i : Fin 3, ∑ j : Fin 3, W i j * kCoeffVorticity st v C L i j)

/-- Definitional unfolding of `kExtendedProcessForm`. -/
theorem kExtendedProcessForm_def (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers)
    (dtRho : ℝ) (dtGradRho : Fin 3 → ℝ) (dtHessRho : Mat3) (dtV : Fin 3 → ℝ)
    (dtTheta : ℝ) (dtGradTheta : Fin 3 → ℝ) (dtStrain : Mat3)
    (dxHessRho : Fin 3 → Mat3) (dxGradTheta : Mat3) (dxStrain : Fin 3 → Mat3)
    (W : Mat3) :
    kExtendedProcessForm st v C L dtRho dtGradRho dtHessRho dtV dtTheta dtGradTheta dtStrain
        dxHessRho dxGradTheta dxStrain W =
      kProcessDirectionForm st v C L dtRho dtGradRho dtHessRho dtV dtTheta dtGradTheta dtStrain
          dxHessRho dxGradTheta dxStrain +
        kBasicResidualForm st v C L +
        (∑ i : Fin 3, ∑ j : Fin 3, W i j * kCoeffVorticity st v C L i j) := rfl

end Papers.arxiv_2604_26846
