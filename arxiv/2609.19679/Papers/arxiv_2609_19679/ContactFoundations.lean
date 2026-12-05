module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 D. Y. Zhong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.Defs
public import TauCeti.Analysis.Calculus.DifferentialForm.Exact
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Geometry.Contact.Volume

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-! # Contact Geometry Foundations and Hamilton–Jacobi Theory
Formalization of contact geometry, least constraint, Hamilton–Jacobi theory, and phase-space
volume identities for `arXiv:2609.19679v1` on canonical `Mathlib` and `TauCeti` carriers. -/

public section
noncomputable section
namespace Papers.arxiv_2609_19679
open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped Manifold Gradient Interval

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private abbrev ev3 (H : ℝ → E → E → ℝ) (q : ℝ × E × E) : ℝ := H q.1 q.2.1 q.2.2
private def inlS : E →L[ℝ] ℝ × E × E := (0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod 0)
private def inrF : E →L[ℝ] ℝ × E × E :=
  (0 : E →L[ℝ] ℝ).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))
private def fstSndCLM : ℝ × E × E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))
private def sndSndCLM : ℝ × E × E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))
private def dualPrecomp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace E]
    (g : E →L[ℝ] A) : (A →L[ℝ] ℝ) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (toDual ℝ E).symm (f.comp g)
      map_add' := fun _ _ ↦ by simp [ContinuousLinearMap.add_comp]
      map_smul' := fun _ _ ↦ by simp [ContinuousLinearMap.smul_comp] }
    ‖g‖ fun f ↦ by
      dsimp; rw [LinearIsometryEquiv.norm_map, mul_comm]; exact f.opNorm_comp_le g
private lemma toDual_dualPrecomp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace E] (g : E →L[ℝ] A) (f : A →L[ℝ] ℝ) (u : E) :
    toDual ℝ E (dualPrecomp g f) u = f (g u) := by simp [dualPrecomp]
private lemma vec1_fun_eq {P : Type*} (v : Fin 1 → P) : v = ![v 0] :=
  funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
private lemma vec1_const {P : Type*} (x : P) : (fun _ : Fin 1 ↦ x) = ![x] :=
  funext fun i ↦ by fin_cases i; rfl
private lemma vec1_update {P : Type*} (u x : P) : Function.update ![u] 0 x = ![x] := by
  ext i; fin_cases i; rfl
private lemma cam_fin1_smul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ω : P [⋀^Fin 1]→L[ℝ] ℝ) (c : ℝ) (v : P) : ω ![c • v] = c * ω ![v] := by
  rw [← vec1_update v (c • v), ω.map_update_smul, vec1_update, smul_eq_mul]
private lemma cam_fin1_sub {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ω : P [⋀^Fin 1]→L[ℝ] ℝ) (u v : P) : ω ![u - v] = ω ![u] - ω ![v] := by
  rw [← vec1_update u (u - v), ω.map_update_sub, vec1_update, vec1_update]
private lemma fderiv_time_eq_deriv {S : ℝ → E → ℝ} {q : ℝ × E}
    (hS : DifferentiableAt ℝ (Function.uncurry S) q) :
    fderiv ℝ (Function.uncurry S) q (1, 0) = deriv (fun s ↦ S s q.2) q.1 := by
  have hc : HasDerivAt (fun s ↦ (s, q.2)) (1, (0 : E)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hS.hasFDerivAt.comp_hasDerivAt q.1 hc).deriv.symm
variable [CompleteSpace E]
private lemma gradient_comp_eq_dualPrecomp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : A → ℝ} {a : A} (hf : DifferentiableAt ℝ f a) {g : E → A} {dg : E →L[ℝ] A} {x : E}
    (hga : g x = a) (hg : HasFDerivAt g dg x) :
    gradient (fun u ↦ f (g u)) x = dualPrecomp dg (fderiv ℝ f a) := by
  subst hga; apply (toDual ℝ E).injective; ext u
  have hfg : HasFDerivAt (fun u ↦ f (g u)) (fderiv ℝ f (g x) ∘L dg) x := hf.hasFDerivAt.comp x hg
  rw [toDual_apply_apply, inner_gradient_left, toDual_dualPrecomp, hfg.fderiv]; rfl
private lemma gradient_y_eq_dualPrecomp {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : DifferentiableAt ℝ (ev3 H) p) : gradient (fun y' ↦ H p.1 y' p.2.2) p.2.1 =
      dualPrecomp (inlS (E := E)) (fderiv ℝ (ev3 H) p) :=
  gradient_comp_eq_dualPrecomp hH rfl ((hasFDerivAt_const p.1 p.2.1).prodMk
    ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1)))
private lemma gradient_phi_eq_dualPrecomp {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : DifferentiableAt ℝ (ev3 H) p) : gradient (fun φ' ↦ H p.1 p.2.1 φ') p.2.2 =
      dualPrecomp (inrF (E := E)) (fderiv ℝ (ev3 H) p) :=
  gradient_comp_eq_dualPrecomp hH rfl ((hasFDerivAt_const p.1 p.2.2).prodMk
    ((hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2)))
private lemma fderiv_phase_apply_eq {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : DifferentiableAt ℝ (ev3 H) p) (v : ℝ × E × E) : fderiv ℝ (ev3 H) p v =
      deriv (fun s ↦ H s p.2.1 p.2.2) p.1 * v.1 + ⟪gradient (fun y' ↦ H p.1 y' p.2.2)
        p.2.1, v.2.1⟫_ℝ + ⟪gradient (fun φ' ↦ H p.1 p.2.1 φ') p.2.2, v.2.2⟫_ℝ := by
  let dH := fderiv ℝ (ev3 H) p
  have hc : HasDerivAt (fun s ↦ (s, p.2.1, p.2.2)) (1, (0 : E), (0 : E)) p.1 :=
    (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
  have hy := toDual_dualPrecomp (inlS (E := E)) dH v.2.1
  have hp := toDual_dualPrecomp (inrF (E := E)) dH v.2.2
  rw [← gradient_y_eq_dualPrecomp hH, toDual_apply_apply] at hy
  rw [← gradient_phi_eq_dualPrecomp hH, toDual_apply_apply] at hp
  conv_lhs => rw [show v = v.1 • (1, (0 : E), (0 : E)) + inlS v.2.1 + inrF v.2.2
    by ext <;> simp [inlS, inrF] ]
  simp only [dH, map_add, map_smul, smul_eq_mul, ← (hH.hasFDerivAt.comp_hasDerivAt p.1 hc).deriv,
    Function.comp_def, ← hy, ← hp]; ring
private lemma fderiv_space_eq_gradient {S : ℝ → E → ℝ} {q : ℝ × E}
    (hS : DifferentiableAt ℝ (Function.uncurry S) q) (v : E) :
    fderiv ℝ (Function.uncurry S) q (0, v) = ⟪gradient (S q.1) q.2, v⟫_ℝ := by
  have hg := gradient_comp_eq_dualPrecomp hS (g := fun x ↦ (q.1, x))
    (dg := ContinuousLinearMap.inr ℝ ℝ E) rfl
    ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
  have hd := toDual_dualPrecomp (ContinuousLinearMap.inr ℝ ℝ E)
    (fderiv ℝ (Function.uncurry S) q) v
  rw [← hg, toDual_apply_apply] at hd; exact hd.symm
end Helpers

section ContactGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Evaluating $\Theta$ on $(1, \dot y(t), w)$ gives $-\varepsilon(t, y(t), \phi(t), \dot y(t))$. -/
theorem contactOneForm_apply_velocity (H : ℝ → E → E → ℝ) (y φ : ℝ → E) (t : ℝ) (w : E) :
    contactOneForm H (t, y t, φ t) ![(1, deriv y t, w)] =
      -constraintLagrangian H t (y t) (φ t) (deriv y t) := by simp [mul_one, neg_sub]
/-- Pullback of `contactOneForm H` along $(t, y(t), \phi(t))$ recovers $-\varepsilon\,dt$. -/
theorem pullback_contactOneForm_curve (H : ℝ → E → E → ℝ) {y φ : ℝ → E} {t : ℝ}
    (hy : DifferentiableAt ℝ y t) (hφ : DifferentiableAt ℝ φ t) :
    (contactOneForm H (t, y t, φ t)).compContinuousLinearMap
      (fderiv ℝ (fun s ↦ (s, y s, φ s)) t) ![1] =
      -constraintLagrangian H t (y t) (φ t) (deriv y t) := by
  have hc : HasDerivAt (fun s ↦ (s, y s, φ s)) (1, deriv y t, deriv φ t) t :=
    (hasDerivAt_id t).prodMk (hy.hasDerivAt.prodMk hφ.hasDerivAt)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp [hc.hasFDerivAt.fderiv, mul_one, neg_sub]
private lemma contactOneForm_eq_ofSubsingletonLIE (H : ℝ → E → E → ℝ) :
    contactOneForm H = fun q : ℝ × E × E ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := ℝ × E × E) (F := ℝ) 0 (H q.1 q.2.1 q.2.2 • ContinuousLinearMap.fst ℝ ℝ (E × E) -
        (innerSL ℝ q.2.2).comp fstSndCLM) := funext fun _ ↦ by rw [contactOneForm_def]; rfl
theorem contDiffAt_contactOneForm {H : ℝ → E → E → ℝ} {p : ℝ × E × E} {n : WithTop ℕ∞}
    (hH : ContDiffAt ℝ n (fun q ↦ H q.1 q.2.1 q.2.2) p) : ContDiffAt ℝ n (contactOneForm H) p := by
  rw [contactOneForm_eq_ofSubsingletonLIE]
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × E × E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp p
    ((hH.smul (contDiffAt_const (c := ContinuousLinearMap.fst ℝ ℝ (E × E)))).sub
      (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.contDiffAt.comp p
        (contDiffAt_snd.comp p contDiffAt_snd)).clm_comp (contDiffAt_const (c := fstSndCLM))))
theorem differentiableAt_contactOneForm {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    DifferentiableAt ℝ (contactOneForm H) p := by
  rw [contactOneForm_eq_ofSubsingletonLIE]
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × E × E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp p
    ((hH.smul (differentiableAt_const (ContinuousLinearMap.fst ℝ ℝ (E × E)))).sub
      (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).differentiableAt.comp p
        (differentiableAt_snd.comp p differentiableAt_snd)).clm_comp
        (differentiableAt_const fstSndCLM)))
variable [CompleteSpace E]
/-- **Interior contraction** (Eq. (2.11)): $\iota_{X_H}\Theta = -\varepsilon$. -/
theorem contactOneForm_contactVectorField (H : ℝ → E → E → ℝ) (p : ℝ × E × E) :
    contactOneForm H p ![contactVectorField H p] = -constraintOp H p.1 p.2.1 p.2.2 := by
  simp [contactVectorField_fst, contactVectorField_snd_fst, eulerOp_def]
/-- Explicit formula for $d\Theta = dH \wedge dt - d\phi \wedge dy$. -/
theorem extDeriv_contactOneForm_apply {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) (v w : ℝ × E × E) :
    extDeriv (contactOneForm H) p ![v, w] = (⟪gradient (fun y' ↦ H p.1 y' p.2.2) p.2.1,
        v.2.1⟫_ℝ + ⟪gradient (fun φ' ↦ H p.1 p.2.1 φ') p.2.2, v.2.2⟫_ℝ) * w.1 -
      (⟪gradient (fun y' ↦ H p.1 y' p.2.2) p.2.1, w.2.1⟫_ℝ + ⟪gradient (fun φ' ↦ H p.1 p.2.1 φ')
        p.2.2, w.2.2⟫_ℝ) * v.1 - (⟪v.2.2, w.2.1⟫_ℝ - ⟪w.2.2, v.2.1⟫_ℝ) := by
  have hd (u : ℝ × E × E) : HasFDerivAt (fun q ↦ contactOneForm H q (fun _ ↦ u))
      (u.1 • fderiv ℝ (ev3 H) p - ((innerSL ℝ u.2.1).comp sndSndCLM)) p := by
    rw [show (fun q ↦ contactOneForm H q (fun _ ↦ u)) = fun q ↦ u.1 * ev3 H q - ⟪u.2.1, q.2.2⟫_ℝ
      from funext fun q ↦ by rw [vec1_const, contactOneForm_apply, mul_comm, real_inner_comm]; rfl]
    exact (hH.hasFDerivAt.const_mul u.1).sub
      ((innerSL ℝ u.2.1).hasFDerivAt.comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd))
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt (differentiableAt_contactOneForm hH),
    (hd w).fderiv, (hd v).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, sndSndCLM,
    ContinuousLinearMap.coe_snd', innerSL_apply_apply]
  rw [fderiv_phase_apply_eq hH v, fderiv_phase_apply_eq hH w,
    real_inner_comm w.2.1 v.2.2, real_inner_comm v.2.1 w.2.2]; ring
/-- **Null condition for $X_H$** (Eq. (2.11)): $\iota_{X_H}d\Theta = 0$. -/
@[simp] theorem extDeriv_contactOneForm_contactVectorField {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) (w : ℝ × E × E) :
    extDeriv (contactOneForm H) p ![contactVectorField H p, w] = 0 := by
  rw [extDeriv_contactOneForm_apply hH, contactVectorField_fst, contactVectorField_snd_fst,
    contactVectorField_snd_snd, inner_neg_right, inner_neg_left,
    real_inner_comm (gradient (fun φ' ↦ H p.1 p.2.1 φ') p.2.2),
    real_inner_comm (gradient (fun φ' ↦ H p.1 p.2.1 φ') p.2.2) w.2.2]; ring
@[simp] theorem curryLeft_extDeriv_contactOneForm_contactVectorField {H : ℝ → E → E → ℝ}
    {p : ℝ × E × E} (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    (extDeriv (contactOneForm H) p).curryLeft (contactVectorField H p) = 0 := by
  ext w; rw [ContinuousAlternatingMap.curryLeft_apply_apply, show Matrix.vecCons
    (contactVectorField H p) w = ![contactVectorField H p, w 0] from funext fun i ↦ by
      fin_cases i <;> rfl, extDeriv_contactOneForm_contactVectorField hH]; rfl
theorem eq_smul_contactVectorField_of_extDeriv_eq_zero {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) {V : ℝ × E × E}
    (hV : ∀ w, extDeriv (contactOneForm H) p ![V, w] = 0) : V = V.1 • contactVectorField H p := by
  have hy : V.2.2 = -V.1 • gradient (fun y' ↦ H p.1 y' p.2.2) p.2.1 := ext_inner_right ℝ fun u ↦ by
    have h0 := hV (0, u, 0); rw [extDeriv_contactOneForm_apply hH] at h0
    simp only [inner_zero_right, inner_zero_left, mul_zero, zero_sub, sub_zero, add_zero] at h0
    rw [neg_smul, inner_neg_left, real_inner_smul_left]; linarith
  have hphi : V.2.1 = V.1 • gradient (fun φ' ↦ H p.1 p.2.1 φ') p.2.2 := ext_inner_right ℝ fun z ↦ by
    have h0 := hV (0, 0, z); rw [extDeriv_contactOneForm_apply hH] at h0
    simp only [inner_zero_right, mul_zero, zero_add] at h0
    rw [real_inner_smul_left, real_inner_comm z V.2.1]; linarith
  ext <;> simp [hy, hphi, neg_smul]
/-- **Uniqueness of $X_H$** (Eq. (2.11)) when $\varepsilon(p) \neq 0$. -/
theorem eq_contactVectorField_of_contractions {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p)
    (hε : constraintOp H p.1 p.2.1 p.2.2 ≠ 0) {V : ℝ × E × E}
    (h1 : contactOneForm H p ![V] = -constraintOp H p.1 p.2.1 p.2.2)
    (h2 : ∀ w, extDeriv (contactOneForm H) p ![V, w] = 0) : V = contactVectorField H p := by
  have hsmul := eq_smul_contactVectorField_of_extDeriv_eq_zero hH h2
  have h1' : V.1 * (-constraintOp H p.1 p.2.1 p.2.2) = -constraintOp H p.1 p.2.1 p.2.2 := by
    conv_lhs => rw [← contactOneForm_contactVectorField H p, ← cam_fin1_smul, ← hsmul, h1]
  rw [hsmul, mul_right_cancel₀ (neg_ne_zero.mpr hε) (h1'.trans (one_mul _).symm), one_smul]
/-- **Whitney sum decomposition** (Eq. (2.3)). -/
theorem tangent_decomposition_contact {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hε : constraintOp H p.1 p.2.1 p.2.2 ≠ 0) (v : ℝ × E × E) :
    ∃! c : ℝ, contactOneForm H p ![v - c • contactVectorField H p] = 0 := by
  refine ⟨-contactOneForm H p ![v] / constraintOp H p.1 p.2.1 p.2.2, ?_, fun c hc ↦ ?_⟩
  · dsimp only; rw [cam_fin1_sub, cam_fin1_smul, contactOneForm_contactVectorField]
    field_simp [hε]; ring
  · dsimp only at hc; rw [cam_fin1_sub, cam_fin1_smul, contactOneForm_contactVectorField] at hc
    field_simp [hε]; linarith
/-- Pointwise contact non-degeneracy: `contactOneForm H` is contact iff $\varepsilon(p) \neq 0$. -/
theorem isContactFormAt_contactOneForm_iff {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    TauCeti.IsContactFormAt (I := 𝓘(ℝ, ℝ × E × E)) (contactOneForm H) p ↔
      constraintOp H p.1 p.2.1 p.2.2 ≠ 0 := by
  let α : TauCeti.RoughForm 𝓘(ℝ, ℝ × E × E) (ℝ × E × E) ℝ 1 := contactOneForm H
  let X := contactVectorField H p; let dΘ := extDeriv (contactOneForm H) p
  change TauCeti.IsContactFormAt α p ↔ _; constructor
  · intro h hε0; refine one_ne_zero <| (contactVectorField_fst H p).symm.trans <| congrArg Prod.fst
      <| h.nondegenerate X (TauCeti.RoughForm.mem_ker.mpr <| by
        change contactOneForm H p ![X] = 0; rw [contactOneForm_contactVectorField, hε0, neg_zero])
      fun w _ ↦ by
        rw [TauCeti.mextDeriv_eq_extDeriv α p]
        exact extDeriv_contactOneForm_contactVectorField hH w
  · intro hε; refine ⟨fun hz ↦ hε ?_, fun v hv hvw ↦ ?_⟩
    · have h1 : contactOneForm H p ![X] = 0 := by change α p ![X] = 0; rw [hz]; rfl
      rwa [contactOneForm_contactVectorField, neg_eq_zero] at h1
    · rw [TauCeti.RoughForm.mem_ker] at hv; let v' : ℝ × E × E := v
      have hall : ∀ w, dΘ ![v', w] = 0 := fun w ↦ by
        obtain ⟨c, hc, _⟩ := tangent_decomposition_contact hε w
        have hker : dΘ ![v', w - c • X] = 0 := by
          have := hvw (w - c • X) (TauCeti.RoughForm.mem_ker.mpr hc)
          rwa [TauCeti.mextDeriv_eq_extDeriv α p] at this
        have hX : dΘ ![v', X] = 0 := by
          have hs := dΘ.map_swap ![v', X] (i := 0) (j := 1) Fin.zero_ne_one
          change dΘ (![v', X] ∘ Equiv.swap 0 1) = -dΘ ![v', X] at hs
          rw [show ![v', X] ∘ Equiv.swap (0 : Fin 2) 1 = ![X, v'] from funext fun i ↦ by
            fin_cases i <;> rfl, extDeriv_contactOneForm_contactVectorField hH] at hs; linarith
        have hupd (u : ℝ × E × E) : Function.update ![v', w] 1 u = ![v', u] :=
          funext fun i ↦ by fin_cases i <;> rfl
        conv_lhs => rw [show w = (w - c • X) + c • X by abel, ← hupd]
        rw [dΘ.map_update_add, dΘ.map_update_smul, hupd, hupd, hker, hX, smul_zero, add_zero]
      have hsmul := eq_smul_contactVectorField_of_extDeriv_eq_zero hH hall
      have hv' : contactOneForm H p ![v'] = 0 := hv
      rw [hsmul, cam_fin1_smul, contactOneForm_contactVectorField] at hv'
      change v' = 0; rw [hsmul, (mul_eq_zero.mp hv').resolve_right (neg_ne_zero.mpr hε), zero_smul]
theorem contDiffAt_contactVectorField {H : ℝ → E → E → ℝ} {p : ℝ × E × E} {n : WithTop ℕ∞}
    (hH : ContDiffAt ℝ (n + 1) (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    ContDiffAt ℝ n (contactVectorField H) p := by
  have hev : contactVectorField H =ᶠ[𝓝 p] fun q : ℝ × E × E ↦ ((1 : ℝ),
      dualPrecomp (inrF (E := E)) (fderiv ℝ (ev3 H) q),
      -dualPrecomp (inlS (E := E)) (fderiv ℝ (ev3 H) q)) := by
    filter_upwards [(hH.of_le (le_add_of_nonneg_left bot_le)).eventually (by simp)] with q hq
    have hqd := hq.differentiableAt one_ne_zero
    rw [contactVectorField_def, gradient_phi_eq_dualPrecomp hqd, gradient_y_eq_dualPrecomp hqd]
  have hfd := hH.fderiv_right (m := n) le_rfl
  exact ((contDiffAt_const (c := (1 : ℝ))).prodMk
    (((dualPrecomp (inrF (E := E))).contDiff.contDiffAt.comp p hfd).prodMk
      (((dualPrecomp (inlS (E := E))).contDiff.contDiffAt.comp p hfd).neg))).congr_of_eventuallyEq
    hev
/-- **Cartan's magic formula** (Eq. (2.7)):
$\mathcal{L}_{X_H}\Theta = -d\varepsilon$. -/
theorem lieDerivForm_contactOneForm {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : ContDiffAt ℝ 2 (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    TauCeti.lieDerivForm (contactVectorField H) (contactOneForm H) p =
      -TauCeti.differentialOneForm ℝ (fun q ↦ constraintOp H q.1 q.2.1 q.2.2) p := by
  have hHd := (hH.of_le (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add (differentiableAt_contactOneForm hHd)
    ((contDiffAt_contactVectorField (n := 1) hH).differentiableAt one_ne_zero),
    curryLeft_extDeriv_contactOneForm_contactVectorField hHd, zero_add]
  have hcur : (fun q ↦ (contactOneForm H q).curryLeft (contactVectorField H q)) =
      (-1 : ℝ) • fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × E × E) (Fin 0)
        (constraintOp H q.1 q.2.1 q.2.2) := by
    funext q; ext v; rw [ContinuousAlternatingMap.curryLeft_apply_apply, show Matrix.vecCons
      (contactVectorField H q) v = ![contactVectorField H q] from funext fun i ↦ by
        fin_cases i; rfl, contactOneForm_contactVectorField]; simp [Pi.smul_apply]
  rw [hcur, extDeriv_smul, ← TauCeti.differentialOneForm_eq_extDeriv, neg_one_smul]
/-- **Invariance of $d\Theta$** (Eq. (2.7)): $\mathcal{L}_{X_H}d\Theta = 0$. -/
theorem lieDerivForm_extDeriv_contactOneForm {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : ContDiffAt ℝ 2 (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    TauCeti.lieDerivForm (contactVectorField H) (extDeriv (contactOneForm H)) p = 0 := by
  have hcur0 : (fun q ↦ (extDeriv (contactOneForm H) q).curryLeft (contactVectorField H q))
      =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)] with q hq
    exact curryLeft_extDeriv_contactOneForm_contactVectorField (hq.differentiableAt one_ne_zero)
  rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add
    ((TauCeti.contDiffAt_extDeriv (contDiffAt_contactOneForm hH) (by norm_num)).differentiableAt
      one_ne_zero) ((contDiffAt_contactVectorField (n := 1) hH).differentiableAt one_ne_zero),
    extDeriv_extDeriv_apply (contDiffAt_contactOneForm hH) (by norm_num),
    ContinuousAlternatingMap.curryLeft_zero, zero_apply, zero_add, hcur0.extDeriv_eq,
    ContinuousAlternatingMap.extDeriv_const]; rfl
/-- **Constraint evolution** (Eqs. (2.7), (2.10)). -/
theorem lieDerivForm_contactOneForm_apply_contactVectorField {H : ℝ → E → E → ℝ} {p : ℝ × E × E}
    (hH : ContDiffAt ℝ 2 (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    TauCeti.lieDerivForm (contactVectorField H) (contactOneForm H) p ![contactVectorField H p] =
      -(deriv (fun s ↦ constraintOp H s p.2.1 p.2.2) p.1 +
        contactPoissonBracket (constraintOp H) H p.1 p.2.1 p.2.2) := by
  have hε_eq : (fun q : ℝ × E × E ↦ constraintOp H q.1 q.2.1 q.2.2) =ᶠ[𝓝 p] fun q : ℝ × E × E ↦
      fderiv ℝ (ev3 H) q (0, 0, q.2.2) - ev3 H q := by
    filter_upwards [(hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)] with q hq
    have hqp := toDual_dualPrecomp (inrF (E := E)) (fderiv ℝ (ev3 H) q) q.2.2
    rw [← gradient_phi_eq_dualPrecomp (hq.differentiableAt one_ne_zero), toDual_apply_apply] at hqp
    rw [constraintOp_def, real_inner_comm, hqp]; rfl
  have hε_diff : DifferentiableAt ℝ (fun q : ℝ × E × E ↦ constraintOp H q.1 q.2.1 q.2.2) p :=
    ((((hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      ((differentiableAt_const (0 : ℝ)).prodMk ((differentiableAt_const (0 : E)).prodMk
        (differentiableAt_snd.comp p differentiableAt_snd)))) |>.sub
      ((hH.of_le (by norm_num)).differentiableAt one_ne_zero)).congr_of_eventuallyEq hε_eq
  rw [lieDerivForm_contactOneForm hH, ContinuousAlternatingMap.neg_apply, ← vec1_const,
    TauCeti.differentialOneForm_apply, fderiv_phase_apply_eq hε_diff, contactVectorField_fst,
    contactVectorField_snd_fst, contactVectorField_snd_snd, contactPoissonBracket_def,
    inner_neg_right, real_inner_comm (gradient (fun φ' ↦ H p.1 p.2.1 φ') p.2.2)]; ring
/-- Along any solution of the contact ODEs, $dH/dt = \partial_t H$ (Eq. (2.4)). -/
theorem deriv_hamiltonian_along_contactODE {H : ℝ → E → E → ℝ} {y φ : ℝ → E} {t : ℝ}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) (t, y t, φ t))
    (hy : HasDerivAt y (gradient (fun φ' ↦ H t (y t) φ') (φ t)) t)
    (hφ : HasDerivAt φ (-gradient (fun y' ↦ H t y' (φ t)) (y t)) t) :
    deriv (fun s ↦ H s (y s) (φ s)) t = deriv (fun s ↦ H s (y t) (φ t)) t := by
  have hc : HasDerivAt (fun s ↦ (s, y s, φ s)) (1, gradient (fun φ' ↦ H t (y t) φ') (φ t),
      -gradient (fun y' ↦ H t y' (φ t)) (y t)) t := (hasDerivAt_id t).prodMk (hy.prodMk hφ)
  rw [show (fun s ↦ H s (y s) (φ s)) = ev3 H ∘ fun s ↦ (s, y s, φ s) from rfl,
    (hH.hasFDerivAt.comp_hasDerivAt t hc).deriv, fderiv_phase_apply_eq hH, inner_neg_right,
    real_inner_comm (gradient (fun y' ↦ H t y' (φ t)) (y t))]; ring
/-- Poisson-bracket form of contact ODEs (Eq. (2.6)). -/
theorem contactPoissonBracket_linear_eval (H : ℝ → E → E → ℝ) (t : ℝ) (y φ v : E) :
    contactPoissonBracket (fun _ y' _ ↦ ⟪v, y'⟫_ℝ) H t y φ = ⟪v, gradient (fun φ' ↦ H t y φ') φ⟫_ℝ ∧
      contactPoissonBracket (fun _ _ φ' ↦ ⟪v, φ'⟫_ℝ) H t y φ =
        -⟪v, gradient (fun y' ↦ H t y' φ) y⟫_ℝ := by
  have hlin (z : E) : gradient (fun x ↦ ⟪v, x⟫_ℝ) z = v := (toDual ℝ E).injective (by
    rw [toDual_gradient, show (fun x ↦ ⟪v, x⟫_ℝ) = innerSL ℝ v from rfl,
      (innerSL ℝ v).hasFDerivAt.fderiv]; ext u; simp [toDual_apply_apply])
  simp [contactPoissonBracket_def, hlin]
end ContactGeometry

section LeastConstraint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma eq_zero_on_Icc_of_integral_inner_eq_zero {t₁ t₂ : ℝ} (ht : t₁ < t₂) {g : ℝ → E}
    (hg : Continuous g) (hint : ∀ δ : ℝ → E, ContDiff ℝ 1 δ → δ t₁ = 0 → δ t₂ = 0 →
      ∫ t in t₁..t₂, ⟪g t, δ t⟫_ℝ = 0) : ∀ t ∈ Set.Icc t₁ t₂, g t = 0 := by
  have hIoo : ∀ t₀ ∈ Set.Ioo t₁ t₂, g t₀ = 0 := fun t₀ ht₀ ↦ by
    by_contra hg0
    have hpos : 0 < ⟪g t₀, g t₀⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; positivity
    obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp (hg.continuousAt.inner (𝕜 := ℝ)
      (continuousAt_const (y := g t₀))) (⟪g t₀, g t₀⟫_ℝ / 2) (by linarith)
    let R := min r (min (t₀ - t₁) (t₂ - t₀))
    have hR0 : 0 < R := lt_min hr0 (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    let b : ContDiffBump t₀ := ⟨R / 2, R, half_pos hR0, half_lt_self hR0⟩
    have hb {t : ℝ} (htb : t ∈ Metric.ball t₀ R) : t ∈ Set.Ioo t₁ t₂ ∧ 0 < ⟪g t, g t₀⟫_ℝ := by
      have habs : |t - t₀| < R := by simpa [Metric.mem_ball, Real.dist_eq] using htb
      have hgt := hr ((Metric.mem_ball.mp htb).trans_le (min_le_left _ _)); rw [Real.dist_eq] at hgt
      have h1 : R ≤ t₀ - t₁ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : R ≤ t₂ - t₀ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩,
        by linarith [(abs_lt.mp hgt).1]⟩
    have hnot (a : ℝ) (ha : R ≤ |a - t₀|) : b a = 0 := Function.notMem_support.mp
      (by rw [b.support_eq, Metric.mem_ball, Real.dist_eq, not_lt]; exact ha)
    have hzero := hint (fun t ↦ b t • g t₀) (b.contDiff.smul contDiff_const)
      (by rw [hnot t₁ ((min_le_right _ _).trans (min_le_left _ _) |>.trans
        (by linarith [neg_le_abs (t₁ - t₀)])), zero_smul])
      (by rw [hnot t₂ ((min_le_right _ _).trans (min_le_right _ _) |>.trans
        (by linarith [le_abs_self (t₂ - t₀)])), zero_smul])
    simp_rw [inner_smul_right] at hzero
    have hnonneg : 0 ≤ᵐ[volume] fun t ↦ b t * ⟪g t, g t₀⟫_ℝ := .of_forall fun t ↦ by
      by_cases htb : t ∈ Metric.ball t₀ R
      · exact mul_nonneg b.nonneg (hb htb).2.le
      · simp [hnot t (by rwa [Metric.mem_ball, Real.dist_eq, not_lt] at htb)]
    have hint_pos : 0 < ∫ t in t₁..t₂, b t * ⟪g t, g t₀⟫_ℝ := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae hnonneg
        ((b.continuous.mul (hg.inner continuous_const)).intervalIntegrable _ _)]
      have hball : 0 < volume (Metric.ball t₀ R) := by
        rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith)
      refine ⟨ht, hball.trans_le (measure_mono fun t htb ↦ ⟨Function.mem_support.mpr
        (mul_pos (b.pos_of_mem_ball (by simpa [b] using htb)) (hb htb).2).ne',
        ⟨(hb htb).1.1, (hb htb).1.2.le⟩⟩)⟩
    linarith
  exact fun t hm ↦ (isClosed_singleton.preimage hg).closure_subset_iff.mpr hIoo
    (by simpa [closure_Ioo ht.ne] using hm)
variable [CompleteSpace E]
private lemma cont_grad_phase {H : ℝ → E → E → ℝ} {y φ : ℝ → E}
    (hH : ContDiff ℝ 1 (fun q : ℝ × E × E ↦ H q.1 q.2.1 q.2.2))
    (hy : ContDiff ℝ 1 y) (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun t ↦ gradient (fun φ' ↦ H t (y t) φ') (φ t)) ∧
      Continuous (fun t ↦ gradient (fun y' ↦ H t y' (φ t)) (y t)) := by
  have hfd := (hH.continuous_fderiv one_ne_zero).comp
    (continuous_id.prodMk (hy.continuous.prodMk hφ.continuous))
  have hHd := hH.differentiable (by simp)
  exact ⟨((dualPrecomp (inrF (E := E))).continuous.comp hfd).congr
      fun t ↦ (gradient_phi_eq_dualPrecomp (hHd _)).symm,
    ((dualPrecomp (inlS (E := E))).continuous.comp hfd).congr
      fun t ↦ (gradient_y_eq_dualPrecomp (hHd _)).symm⟩
/-- **First variation formula** for `constraintAction` (Theorem 2.2). -/
theorem hasDerivAt_constraintAction {H : ℝ → E → E → ℝ}
    (hH : ContDiff ℝ 1 (fun q : ℝ × E × E ↦ H q.1 q.2.1 q.2.2)) {y φ δy δφ : ℝ → E}
    (hy : ContDiff ℝ 1 y) (hφ : ContDiff ℝ 1 φ) (hδy : ContDiff ℝ 1 δy) (hδφ : ContDiff ℝ 1 δφ)
    (t₁ t₂ : ℝ) : HasDerivAt
      (fun s : ℝ ↦ constraintAction H t₁ t₂ (fun t ↦ y t + s • δy t) (fun t ↦ φ t + s • δφ t))
      ((⟪φ t₂, δy t₂⟫_ℝ - ⟪φ t₁, δy t₁⟫_ℝ) + ∫ t in t₁..t₂,
        (⟪deriv y t - gradient (fun φ' ↦ H t (y t) φ') (φ t), δφ t⟫_ℝ -
          ⟪deriv φ t + gradient (fun y' ↦ H t y' (φ t)) (y t), δy t⟫_ℝ)) (0 : ℝ) := by
  have hy_d := hy.differentiable (by simp); have hδy_d := hδy.differentiable (by simp)
  have hφ_d := hφ.differentiable (by simp); have hH_d := hH.differentiable (by simp)
  have hdy := hy.continuous_deriv le_rfl; have hdδy := hδy.continuous_deriv le_rfl
  have hdφ := hφ.continuous_deriv le_rfl; have hfd := hH.continuous_fderiv one_ne_zero
  let F : ℝ → ℝ → ℝ := fun s t ↦
    ⟪φ t + s • δφ t, deriv y t + s • deriv δy t⟫_ℝ - H t (y t + s • δy t) (φ t + s • δφ t)
  let F' : ℝ → ℝ → ℝ := fun s t ↦ ⟪φ t + s • δφ t, deriv δy t⟫_ℝ +
    ⟪δφ t, deriv y t + s • deriv δy t⟫_ℝ -
    fderiv ℝ (ev3 H) (t, y t + s • δy t, φ t + s • δφ t) (0, δy t, δφ t)
  have hact : (fun s : ℝ ↦ constraintAction H t₁ t₂ (fun t ↦ y t + s • δy t)
      (fun t ↦ φ t + s • δφ t)) = fun s ↦ ∫ t in t₁..t₂, F s t := funext fun s ↦ by
    rw [constraintAction_def]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd : deriv (fun τ ↦ y τ + s • δy τ) t = deriv y t + s • deriv δy t :=
      ((hy_d t).hasDerivAt.add ((hδy_d t).hasDerivAt.const_smul s)).deriv
    simp [F, hd]
  have hF_cont : Continuous (Function.uncurry F) := by
    have _ := hy.continuous; have _ := hφ.continuous; have _ := hδy.continuous
    have _ := hδφ.continuous; have _ := hH.continuous; fun_prop
  have hF'_cont : Continuous (Function.uncurry F') := by
    have _ := hφ.continuous; have _ := hδy.continuous; have _ := hδφ.continuous; fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_uIcc).bddAbove_image
    (continuous_norm.comp hF'_cont).continuousOn
  have hdiff (t s : ℝ) : HasDerivAt (fun x ↦ F x t) (F' s t) s := by
    have hadd (a b : E) : HasDerivAt (fun x : ℝ ↦ a + x • b) b s :=
      ((hasDerivAt_const s a).add ((hasDerivAt_id s).smul_const b)).congr_deriv (by simp)
    have h3 : HasDerivAt (fun x : ℝ ↦ (t, y t + x • δy t, φ t + x • δφ t)) (0, δy t, δφ t) s :=
      (hasDerivAt_const s t).prodMk ((hadd (y t) (δy t)).prodMk (hadd (φ t) (δφ t)))
    exact ((hadd (φ t) (δφ t)).inner ℝ (hadd (deriv y t) (deriv δy t))).sub (by
      simpa [Function.comp_def] using
        (hH_d (t, y t + s • δy t, φ t + s • δφ t)).hasFDerivAt.comp_hasDerivAt s h3)
  have hibp_int : IntervalIntegrable (fun t ↦ ⟪φ t, deriv δy t⟫_ℝ + ⟪deriv φ t, δy t⟫_ℝ)
      volume t₁ t₂ :=
    ((hφ.continuous.inner hdδy).add (hdφ.inner hδy.continuous)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hφ_d t).hasDerivAt.inner ℝ (hδy_d t).hasDerivAt) hibp_int
  obtain ⟨hgp, hgy⟩ := cont_grad_phase hH hy hφ
  have hEL_cont : Continuous (fun t ↦ ⟪deriv y t - gradient (fun φ' ↦ H t (y t) φ') (φ t),
      δφ t⟫_ℝ - ⟪deriv φ t + gradient (fun y' ↦ H t y' (φ t)) (y t), δy t⟫_ℝ) :=
    ((hdy.sub hgp).inner hδφ.continuous).sub ((hdφ.add hgy).inner hδy.continuous)
  rw [hact]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ M)
    (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one) (.of_forall fun x ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun t ht s hs ↦ hM ⟨(s, t), ⟨hs, Set.uIoc_subset_uIcc ht⟩, rfl⟩)
    intervalIntegrable_const (.of_forall fun t _ s _ ↦ hdiff t s)).2.congr_deriv ?_
  rw [← hibp, ← intervalIntegral.integral_add hibp_int (hEL_cont.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_; simp only [F', zero_smul, add_zero]
  rw [fderiv_phase_apply_eq (hH_d _) (0, δy t, δφ t), mul_zero, zero_add,
    inner_sub_left, inner_add_left, real_inner_comm (δφ t) (deriv y t)]; ring
/-- **Least constraint theorem** (Theorem 2.2). -/
theorem leastConstraint_eulerLagrange_iff {H : ℝ → E → E → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hH : ContDiff ℝ 1 (fun q : ℝ × E × E ↦ H q.1 q.2.1 q.2.2)) {y φ : ℝ → E}
    (hy : ContDiff ℝ 1 y) (hφ : ContDiff ℝ 1 φ) :
    (∀ δy δφ : ℝ → E, ContDiff ℝ 1 δy → ContDiff ℝ 1 δφ → δy t₁ = 0 → δy t₂ = 0 →
        deriv (fun s : ℝ ↦ constraintAction H t₁ t₂ (fun t ↦ y t + s • δy t)
          (fun t ↦ φ t + s • δφ t)) (0 : ℝ) = 0) ↔
      (∀ t ∈ Set.Icc t₁ t₂, deriv y t = gradient (fun φ' ↦ H t (y t) φ') (φ t) ∧
        deriv φ t = -gradient (fun y' ↦ H t y' (φ t)) (y t)) := by
  constructor
  · intro hext
    have hvar (δy δφ : ℝ → E) (hy' : ContDiff ℝ 1 δy) (hφ' : ContDiff ℝ 1 δφ) (h1 : δy t₁ = 0)
        (h2 : δy t₂ = 0) := by
      have hd := (hasDerivAt_constraintAction hH hy hφ hy' hφ' t₁ t₂).deriv
      simp only [hext δy δφ hy' hφ' h1 h2, h1, h2, inner_zero_right, sub_self, zero_add] at hd
      exact hd.symm
    obtain ⟨hgp, hgy⟩ := cont_grad_phase hH hy hφ
    have hy_eq := eq_zero_on_Icc_of_integral_inner_eq_zero ht ((hy.continuous_deriv le_rfl).sub hgp)
      fun δφ hδφ _ _ ↦ by simpa using hvar 0 δφ contDiff_const hδφ rfl rfl
    have hφ_eq := eq_zero_on_Icc_of_integral_inner_eq_zero ht ((hφ.continuous_deriv le_rfl).add hgy)
      fun δy hδy h1 h2 ↦ by
        simpa using neg_eq_zero.mp (by simpa using hvar δy 0 hδy contDiff_const h1 h2)
    exact fun t ht_m ↦ ⟨sub_eq_zero.mp (hy_eq t ht_m), eq_neg_of_add_eq_zero_left (hφ_eq t ht_m)⟩
  · intro hode δy δφ hδy hδφ h1 h2
    simp only [(hasDerivAt_constraintAction hH hy hφ hδy hδφ t₁ t₂).deriv, h1, h2, inner_zero_right,
      sub_self, zero_add]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht_m ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht.le] at ht_m; obtain ⟨hy_t, hφ_t⟩ := hode t ht_m; simp [hy_t, hφ_t]
end LeastConstraint

section HamiltonJacobi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Pullback of `contactOneForm H` along `legendrianSection S` (Eq. (2.15)). -/
def hjPullbackForm (H : ℝ → E → E → ℝ) (S : ℝ → E → ℝ) (q : ℝ × E) :
    (ℝ × E) [⋀^Fin 1]→L[ℝ] ℝ :=
  (contactOneForm H (legendrianSection S q)).compContinuousLinearMap
    (fderiv ℝ (legendrianSection S) q)
theorem hjPullbackForm_def (H : ℝ → E → E → ℝ) (S : ℝ → E → ℝ) (q : ℝ × E) : hjPullbackForm H S q =
    (contactOneForm H (legendrianSection S q)).compContinuousLinearMap
      (fderiv ℝ (legendrianSection S) q) := by rfl
@[simp] theorem hjPullbackForm_apply (H : ℝ → E → E → ℝ) (S : ℝ → E → ℝ) (q : ℝ × E)
    (v : Fin 1 → ℝ × E) : hjPullbackForm H S q v = contactOneForm H (legendrianSection S q)
      (fun i ↦ fderiv ℝ (legendrianSection S) q (v i)) := by rfl
private lemma differentiableAt_legendrianSection {S : ℝ → E → ℝ} {q : ℝ × E}
    (hS : ContDiffAt ℝ 2 (Function.uncurry S) q) : DifferentiableAt ℝ (legendrianSection S) q := by
  let L := dualPrecomp (ContinuousLinearMap.inr ℝ ℝ E)
  have hev : legendrianSection S =ᶠ[𝓝 q]
      fun r : ℝ × E ↦ (r.1, r.2, L (fderiv ℝ (Function.uncurry S) r)) := by
    filter_upwards [(hS.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)] with r hr
    have hgrad : gradient (S r.1) r.2 = L (fderiv ℝ (Function.uncurry S) r) :=
      gradient_comp_eq_dualPrecomp (hr.differentiableAt one_ne_zero) (g := fun x ↦ (r.1, x))
        (dg := ContinuousLinearMap.inr ℝ ℝ E) rfl
        ((hasFDerivAt_const r.1 r.2).prodMk (hasFDerivAt_id r.2))
    rw [legendrianSection_apply, hgrad]
  exact (differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (L.differentiableAt.comp q
    ((hS.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)))).congr_of_eventuallyEq hev
/-- **Pullback decomposition** (Eq. (2.16)). -/
theorem hjPullbackForm_eq (H : ℝ → E → E → ℝ) {S : ℝ → E → ℝ} {q : ℝ × E}
    (hS : ContDiffAt ℝ 2 (Function.uncurry S) q) :
    hjPullbackForm H S q = (deriv (fun s ↦ S s q.2) q.1 + H q.1 q.2 (gradient (S q.1) q.2)) •
      TauCeti.differentialOneForm ℝ (Prod.fst : ℝ × E → ℝ) q -
        TauCeti.differentialOneForm ℝ (Function.uncurry S) q := by
  have hS_d := (hS.of_le (by norm_num)).differentiableAt one_ne_zero
  have hleg := differentiableAt_legendrianSection hS; ext v; rw [vec1_fun_eq v]
  have h1 := (hasFDerivAt_fst.comp q hleg.hasFDerivAt).fderiv
  have h2 := ((hasFDerivAt_fst.comp (legendrianSection S q) hasFDerivAt_snd).comp q
    hleg.hasFDerivAt).fderiv
  rw [show Prod.fst ∘ legendrianSection S = (Prod.fst : ℝ × E → ℝ) from funext fun r ↦ by
    rw [Function.comp_apply, ← Prod.eta r, legendrianSection_apply], fderiv_fst] at h1
  rw [show (Prod.fst ∘ Prod.snd) ∘ legendrianSection S = (Prod.snd : ℝ × E → E) from funext fun r ↦
    by rw [Function.comp_apply, Function.comp_apply, ← Prod.eta r, legendrianSection_apply],
    fderiv_snd] at h2
  have hfd1 := congrArg (fun L : (ℝ × E) →L[ℝ] ℝ ↦ L (v 0)) h1.symm
  have hfd2 := congrArg (fun L : (ℝ × E) →L[ℝ] E ↦ L (v 0)) h2.symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hfd1 hfd2
  have hfS : fderiv ℝ (Function.uncurry S) q (v 0) =
      deriv (fun s ↦ S s q.2) q.1 * (v 0).1 + ⟪gradient (S q.1) q.2, (v 0).2⟫_ℝ := by
    conv_lhs => rw [show v 0 = (v 0).1 • (1, (0 : E)) + (0, (v 0).2) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, fderiv_time_eq_deriv hS_d,
      fderiv_space_eq_gradient hS_d]; ring
  simp only [hjPullbackForm_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← vec1_const,
    TauCeti.differentialOneForm_apply]
  rw [vec1_const, contactOneForm_apply, Matrix.cons_val_zero, legendrianSection_apply]
  change _ * (fderiv ℝ (legendrianSection S) q (v 0)).1 - _ = _
  rw [hfd1, hfd2, hfS, fderiv_fst]; simp; ring
/-- **Sharp repair of Theorem 2.3**: $\partial_t S + H = 0 \iff \Theta_{\mathcal{L}} = -dS$. -/
theorem hjPullbackForm_eq_neg_differentialOneForm_iff (H : ℝ → E → E → ℝ) {S : ℝ → E → ℝ}
    {q : ℝ × E} (hS : ContDiffAt ℝ 2 (Function.uncurry S) q) :
    hjPullbackForm H S q = -TauCeti.differentialOneForm ℝ (Function.uncurry S) q ↔
      deriv (fun s ↦ S s q.2) q.1 + H q.1 q.2 (gradient (S q.1) q.2) = 0 := by
  rw [hjPullbackForm_eq H hS, sub_eq_neg_self, smul_eq_zero]; refine or_iff_left fun hz ↦ ?_
  have h1 := congrArg (fun ω : (ℝ × E) [⋀^Fin 1]→L[ℝ] ℝ ↦ ω (fun _ ↦ (1, 0))) hz
  simp [TauCeti.differentialOneForm_apply, fderiv_fst] at h1
/-- **Counterexample to bare exactness in Theorem 2.3** (`EuclideanSpace ℝ (Fin 2)`). -/
theorem hj_bare_exactness_counterexample :
    ∃ (H : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (S : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ q, TauCeti.IsContactFormAt (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2))) (contactOneForm H) (legendrianSection S q)) ∧
      (∃ f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 f ∧
        hjPullbackForm H S = TauCeti.differentialOneForm ℝ f) ∧
      (∀ q, extDeriv (hjPullbackForm H S) q = 0) ∧
      (∀ t y, deriv (fun s ↦ S s y) t + H t y (gradient (S t) y) = -(1 / 2 : ℝ) ∧
        -(1 / 2 : ℝ) ≠ 0) := by
  let E2 := EuclideanSpace ℝ (Fin 2); let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let H : ℝ → E2 → E2 → ℝ := fun _ _ φ ↦ (1 / 2 : ℝ) * ‖φ‖ ^ 2
  let S : ℝ → E2 → ℝ := fun t y ↦ ⟪v₀, y⟫_ℝ - t
  let f : ℝ × E2 → ℝ := fun q ↦ (1 / 2 : ℝ) * q.1 - ⟪v₀, q.2⟫_ℝ
  have hS_cd : ContDiff ℝ 2 (Function.uncurry S) :=
    (contDiff_const.inner ℝ contDiff_snd).sub contDiff_fst
  have hf_cd : ContDiff ℝ 2 f :=
    (contDiff_const.mul contDiff_fst).sub (contDiff_const.inner ℝ contDiff_snd)
  have hgradS : ∀ t y, gradient (S t) y = v₀ := fun t y ↦ (toDual ℝ _).injective (by
    rw [toDual_gradient, (by simpa [S] using (innerSL ℝ v₀).hasFDerivAt.sub_const t :
      HasFDerivAt (S t) (innerSL ℝ v₀) y).fderiv]; ext u; simp [toDual_apply_apply])
  have hgradH : ∀ φ : E2, gradient (fun φ' ↦ (1 / 2 : ℝ) * ‖φ'‖ ^ 2) φ = φ := fun φ ↦ by
    simpa [one_smul] using TauCeti.gradient_mul_norm_sq_add (E := E2) 1 0 φ
  have hderivS : ∀ t y, deriv (fun s ↦ S s y) t = -1 := fun t y ↦
    (((hasDerivAt_const t _).sub (hasDerivAt_id t)).congr_deriv (by ring)).deriv
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
  have hpull : hjPullbackForm H S = TauCeti.differentialOneForm ℝ f := funext fun q ↦ by
    ext v; rw [vec1_fun_eq v, ← vec1_const (v 0)]
    have hfdS : HasFDerivAt (Function.uncurry S)
        ((innerSL ℝ v₀).comp (ContinuousLinearMap.snd ℝ ℝ _) - ContinuousLinearMap.fst ℝ ℝ _) q :=
      ((innerSL ℝ v₀).hasFDerivAt.comp q hasFDerivAt_snd).sub hasFDerivAt_fst
    have hfdF : HasFDerivAt f ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ _ -
        (innerSL ℝ v₀).comp (ContinuousLinearMap.snd ℝ ℝ _)) q :=
      (hasFDerivAt_fst.const_mul (1 / 2 : ℝ)).sub
        ((innerSL ℝ v₀).hasFDerivAt.comp q hasFDerivAt_snd)
    rw [hjPullbackForm_eq H hS_cd.contDiffAt, hgradS, hderivS]
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      TauCeti.differentialOneForm_apply, fderiv_fst, hfdS.fderiv, hfdF.fderiv, sub_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', innerSL_apply_apply]; simp [H, hv₀_norm]; ring
  have hHd : Differentiable ℝ (fun q : ℝ × E2 × E2 ↦ H q.1 q.2.1 q.2.2) :=
    (differentiable_const _).mul ((differentiable_snd.comp differentiable_snd).norm_sq ℝ)
  refine ⟨H, S, fun q ↦ ?_, ⟨f, hf_cd, hpull⟩, fun q ↦ ?_, fun t y ↦ ⟨?_, by norm_num⟩⟩
  · have hq : legendrianSection S q = (q.1, q.2, v₀) := by
      rw [← Prod.eta q, legendrianSection_apply, hgradS]
    rw [isContactFormAt_contactOneForm_iff (hHd (legendrianSection S q)), hq, constraintOp_def]
    simp only [H, hgradH]; simp [hv₀_norm]; norm_num
  · rw [hpull]; exact congrFun (TauCeti.extDeriv_differentialOneForm_eq_zero hf_cd (by simp)) q
  · rw [hderivS, hgradS]; simp [H, hv₀_norm]; norm_num
private lemma deriv_eq_and_gradient_eq_of_touchesEvo {I : Set ℝ} {Ω : Set E}
    {S φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hS : ContDiffAt ℝ 1 (Function.uncurry S) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromAboveOn I Ω S φ t₀ x₀) :
    deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ S t x₀) t₀ ∧
      gradient (φ t₀) x₀ = gradient (S t₀) x₀ := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht; rcases ht with ⟨ht₀, hx₀, _, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, hx₀⟩)] at hle
  have hSd := hS.differentiableAt one_ne_zero; have hφd := hφ.differentiableAt one_ne_zero
  have hlt : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hlx : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hmax_t : IsLocalMax (fun t ↦ S t x₀ - φ t x₀) t₀ := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hle]
      with t h; simp only [id_eq] at h; linarith
  have hmax_x : IsLocalMax (fun x ↦ S t₀ x - φ t₀ x) x₀ := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hle]
      with x h; simp only [id_eq] at h; linarith
  have h0 := hmax_t.deriv_eq_zero
  have hsub : deriv (fun t ↦ S t x₀ - φ t x₀) t₀ =
      deriv (fun t ↦ S t x₀) t₀ - deriv (fun t ↦ φ t x₀) t₀ :=
    ((hSd.comp t₀ hlt).hasDerivAt.sub (hφd.comp t₀ hlt).hasDerivAt).deriv
  have hf_eq : fderiv ℝ (fun x ↦ φ t₀ x) x₀ = fderiv ℝ (fun x ↦ S t₀ x) x₀ :=
    (sub_eq_zero.mp ((fderiv_sub (hSd.comp x₀ hlx)
      (hφd.comp x₀ hlx)).symm.trans hmax_x.fderiv_eq_zero)).symm
  exact ⟨by linarith, (toDual ℝ E).injective (by rw [toDual_gradient, toDual_gradient, hf_eq])⟩
/-- **Viscosity equivalence for $C^1$ Hamilton–Jacobi solutions** (Remark 2.4). -/
theorem isTimeDepHJSolutionOn_iff_classical {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {S : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω)) (hS : ContDiffOn ℝ 1 (Function.uncurry S) (I ×ˢ Ω)) :
    IsTimeDepHJSolutionOn H I Ω S ↔
      ∀ t ∈ I, ∀ y ∈ Ω, deriv (fun s ↦ S s y) t + H t y (gradient (S t) y) = 0 := by
  have hsub : IsTimeDepHJSubsolutionOn H I Ω S ↔
      ∀ t ∈ I, ∀ y ∈ Ω, deriv (fun s ↦ S s y) t + H t y (gradient (S t) y) ≤ 0 := by
    rw [isTimeDepHJSubsolutionOn_iff]
    refine ⟨fun h t ht y hy ↦ h t y S (hS.contDiffAt (hIΩ.mem_nhds ⟨ht, hy⟩))
        (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr ⟨ht, hy, rfl, .of_forall fun _ ↦ le_rfl⟩),
      fun h t y φ hφ ht ↦ ?_⟩
    have hm := TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht
    obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvo hIΩ
      (hS.contDiffAt (hIΩ.mem_nhds ⟨hm.1, hm.2.1⟩)) hφ ht
    rw [hd, hg]; exact h t hm.1 y hm.2.1
  have hsup : IsTimeDepHJSupersolutionOn H I Ω S ↔
      ∀ t ∈ I, ∀ y ∈ Ω, 0 ≤ deriv (fun s ↦ S s y) t + H t y (gradient (S t) y) := by
    rw [isTimeDepHJSupersolutionOn_iff]
    refine ⟨fun h t ht y hy ↦ h t y S (hS.contDiffAt (hIΩ.mem_nhds ⟨ht, hy⟩))
        (TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr ⟨ht, hy, rfl, .of_forall fun _ ↦ le_rfl⟩),
      fun h t y φ hφ ht ↦ ?_⟩
    have hm := TauCeti.PDE.touchesEvoFromBelowOn_iff.mp ht
    have hSneg : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -S t x) (t, y) :=
      (hS.contDiffAt (hIΩ.mem_nhds ⟨hm.1, hm.2.1⟩)).neg
    have hφneg : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -φ t x) (t, y) := hφ.neg
    obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvo hIΩ hSneg hφneg
      (TauCeti.PDE.touchesEvoFromBelowOn_iff_neg.mp ht)
    have hd1 : deriv (fun s ↦ -φ s y) t = -deriv (fun s ↦ φ s y) t := deriv.neg
    have hd2 : deriv (fun s ↦ -S s y) t = -deriv (fun s ↦ S s y) t := deriv.neg
    have hg' : gradient (φ t) y = gradient (S t) y :=
      neg_inj.mp (TauCeti.gradient_neg.symm.trans (hg.trans TauCeti.gradient_neg))
    rw [show deriv (fun s ↦ φ s y) t = deriv (fun s ↦ S s y) t by linarith, hg']
    exact h t hm.1 y hm.2.1
  rw [isTimeDepHJSolutionOn_iff, hsub, hsup]
  exact ⟨fun ⟨h1, h2⟩ t ht y hy ↦ le_antisymm (h1 t ht y hy) (h2 t ht y hy),
    fun h ↦ ⟨fun t ht y hy ↦ (h t ht y hy).le, fun t ht y hy ↦ (h t ht y hy).ge⟩⟩
/-- **Characteristic accumulation of constraint** along characteristics of $S$. -/
theorem deriv_along_characteristic_eq_constraintOp {H : ℝ → E → E → ℝ} {S : ℝ → E → ℝ}
    {y : ℝ → E} {s : ℝ} (hS : ContDiffAt ℝ 1 (Function.uncurry S) (s, y s))
    (hy : HasDerivAt y (gradient (fun φ' ↦ H s (y s) φ') (gradient (S s) (y s))) s)
    (hHJ : deriv (fun τ ↦ S τ (y s)) s + H s (y s) (gradient (S s) (y s)) = 0) :
    deriv (fun τ ↦ S τ (y τ)) s = constraintOp H s (y s) (gradient (S s) (y s)) := by
  have hSd := hS.differentiableAt one_ne_zero; let φ := gradient (S s) (y s)
  have hc : HasDerivAt (fun τ : ℝ ↦ (τ, y τ)) (1, gradient (fun φ' ↦ H s (y s) φ') φ) s :=
    (hasDerivAt_id s).prodMk hy
  have hd : deriv (fun τ ↦ S τ (y τ)) s =
      fderiv ℝ (Function.uncurry S) (s, y s) (1, gradient (fun φ' ↦ H s (y s) φ') φ) := by
    simpa [Function.comp_def] using (hSd.hasFDerivAt.comp_hasDerivAt s hc).deriv
  have hadd := (fderiv ℝ (Function.uncurry S) (s, y s)).map_add ((1 : ℝ), (0 : E))
    (0, gradient (fun φ' ↦ H s (y s) φ') φ)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at hadd
  rw [hd, hadd, fderiv_time_eq_deriv hSd, fderiv_space_eq_gradient hSd, constraintOp_def]; linarith
end HamiltonJacobi

section ContactVolumeAndLiouville
open ContinuousAlternatingMap (wedgePow_zero_apply wedge_def pairedWedge_apply_zero_right
  pairedWedge_apply_zero_left pairedWedge_zero_right curryLeft_apply_apply curryLeft_pairedWedge
  curryLeft_eq_curryLeftTopological curryLeftTopological_wedgePow_succ_eq_zero
  wedgePow_apply_finProdFinEquiv pairedWedge_wedgePow_ne_zero_iff)
/-- **Contact volume form** $\Omega_C = \Theta \wedge (d\Theta)^{\wedge n}$. -/
def contactVolumeForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (n : ℕ) (p : ℝ × E × E) : (ℝ × E × E) [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ :=
  (contactOneForm H p).wedge ((extDeriv (contactOneForm H) p).wedgePow n)
theorem contactVolumeForm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (n : ℕ) (p : ℝ × E × E) : contactVolumeForm H n p =
      (contactOneForm H p).wedge ((extDeriv (contactOneForm H) p).wedgePow n) := by rfl
@[simp] theorem contactVolumeForm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (n : ℕ) (p : ℝ × E × E) (v : Fin (1 + 2 * n) → ℝ × E × E) :
    contactVolumeForm H n p v =
      (contactOneForm H p).wedge ((extDeriv (contactOneForm H) p).wedgePow n) v := by rfl
private abbrev Ph (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
private def eTime (n : ℕ) : Ph n := (1, 0, 0)
private def eY {n : ℕ} (i : Fin n) : Ph n := (0, EuclideanSpace.single i 1, 0)
private def ePhi {n : ℕ} (i : Fin n) : Ph n := (0, 0, EuclideanSpace.single i 1)
private def darbouxTail (n : ℕ) (r : Fin (2 * n)) : Ph n :=
  let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
  if p.2 = 0 then eY p.1 else ePhi p.1
/-- Interleaved Darboux basis tuple $(e_t, e_{y,0}, e_{\phi,0}, \dots)$. -/
def contactDarbouxTuple (n : ℕ) :
    Fin (1 + 2 * n) → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  Matrix.vecCons (eTime n) (darbouxTail n) ∘ Fin.cast (Nat.add_comm 1 (2 * n))
/-- Standard coordinate tuple $(e_t, e_{y,0}, \dots, e_{\phi,0}, \dots)$. -/
def contactCoordTuple (n : ℕ) :
    Fin (1 + 2 * n) → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  Matrix.vecCons (eTime n) (fun r : Fin (2 * n) ↦ Sum.elim eY ePhi (finSumFinEquiv.symm
    (Fin.cast (by ring) r))) ∘ Fin.cast (Nat.add_comm 1 (2 * n))
private lemma vecCons_cast_eq_update {α : Type*} {m : ℕ} (u v : α) (t : Fin m → α) :
    Matrix.vecCons u t ∘ Fin.cast (Nat.add_comm 1 m) =
      Function.update (Matrix.vecCons v t ∘ Fin.cast (Nat.add_comm 1 m)) 0 u := by
  ext ⟨_ | k', hk'⟩
  · rfl
  · simp [Function.update_of_ne, Fin.ext_iff]
/-- **Darboux-order volume identity** (Eq. (4.9)). -/
theorem contactVolumeForm_darbouxTuple {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    contactVolumeForm H n p (contactDarbouxTuple n) =
      -(n.factorial : ℝ) * constraintOp H p.1 p.2.1 p.2.2 := by
  let Ω := contactVolumeForm H n p; let Θ := contactOneForm H p
  let dΘ := extDeriv (contactOneForm H) p; let X := contactVectorField H p
  let mk (u : Ph n) : Fin (1 + 2 * n) → Ph n :=
    Matrix.vecCons u (darbouxTail n) ∘ Fin.cast (Nat.add_comm 1 (2 * n))
  have hX : Ω (mk X) = (-constraintOp H p.1 p.2.1 p.2.2) * (dΘ.wedgePow n) (darbouxTail n) := by
    cases n with
    | zero =>
      dsimp only [Ω]; rw [wedgePow_zero_apply dΘ, mul_one, contactVolumeForm_def, wedge_def,
        pairedWedge_apply_zero_right, ContinuousLinearMap.mul_apply', wedgePow_zero_apply dΘ,
        mul_one, show mk X = ![X] from funext fun i ↦ by fin_cases i; rfl]
      exact contactOneForm_contactVectorField H p
    | succ m =>
      let tc : Fin (0 + 1 + (2 * m + 1)) → _ := darbouxTail (m + 1) ∘ Fin.cast (by omega)
      have hcast : mk X = Matrix.vecCons X tc :=
        funext fun k ↦ by rcases k with ⟨_ | k', hk'⟩ <;> rfl
      dsimp only [Ω]; rw [contactVolumeForm_def, hcast, ← curryLeft_apply_apply, wedge_def,
        curryLeft_pairedWedge (k := 0) (l := 2 * m + 1) (ContinuousLinearMap.mul ℝ ℝ)
          Θ (dΘ.wedgePow (m + 1)) X tc,
        show (dΘ.wedgePow (m + 1)).curryLeft X = 0 from by
          rw [curryLeft_eq_curryLeftTopological]
          exact curryLeftTopological_wedgePow_succ_eq_zero dΘ m
            (fun w ↦ extDeriv_contactOneForm_contactVectorField hH w), pairedWedge_zero_right]
      simp only [pairedWedge_apply_zero_left, ContinuousLinearMap.mul_apply', curryLeft_apply_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero, add_zero]
      rw [show Matrix.vecCons X (0 : Fin 0 → _) = ![X] from funext fun i ↦ by fin_cases i; rfl,
        show Θ ![X] = -constraintOp H p.1 p.2.1 p.2.2 from contactOneForm_contactVectorField H p]
      congr 2
  have hdΘ_pow : (dΘ.wedgePow n) (darbouxTail n) = n.factorial :=
    wedgePow_apply_finProdFinEquiv dΘ (fun q ↦ if q.2 = 0 then eY q.1 else ePhi q.1)
      (fun _ _ ↦ by rw [extDeriv_contactOneForm_apply hH]; simp [eY]) fun i j ↦ by
        rw [extDeriv_contactOneForm_apply hH]
        simp [eY, ePhi, PiLp.inner_apply, PiLp.single_apply, eq_comm]
  have hX_split :
      X = eTime n + (∑ i : Fin n, X.2.1 i • eY i) + (∑ i : Fin n, X.2.2 i • ePhi i) := by
    have hb (v : EuclideanSpace ℝ (Fin n)) :
        ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) = v := by
      simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    refine Prod.ext (by simp [X, eTime, eY, ePhi, Prod.fst_sum]) (Prod.ext ?_ ?_)
    · simpa [X, eTime, eY, ePhi, Prod.snd_sum, Prod.fst_sum] using (hb X.2.1).symm
    · simpa [X, eTime, eY, ePhi, Prod.snd_sum] using (hb X.2.2).symm
  have hkill (i : Fin n) (b : Fin 2) : Ω (mk (if b = 0 then eY i else ePhi i)) = 0 := by
    let r : Fin (2 * n) := Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (i, b))
    refine Ω.map_eq_zero_of_eq _ (i := 0) (j := Fin.cast (Nat.add_comm (2 * n) 1) r.succ) ?_
      (fun h ↦ by simpa using congrArg Fin.val h)
    change (if b = 0 then eY i else ePhi i) = darbouxTail n r; simp [darbouxTail, r]
  let φ : Ph n →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ Ω (mk u)
      map_add' := fun u₁ u₂ ↦ by
        rw [show mk (u₁ + u₂) = Function.update (mk u₁) 0 (u₁ + u₂) from
            vecCons_cast_eq_update _ _ _, Ω.map_update_add,
          ← vecCons_cast_eq_update u₁ u₁, ← vecCons_cast_eq_update u₂ u₁]
      map_smul' := fun c u ↦ by
        rw [show mk (c • u) = Function.update (mk u) 0 (c • u) from
            vecCons_cast_eq_update _ _ _, Ω.map_update_smul, ← vecCons_cast_eq_update u u]
        simp only [RingHom.id_apply, smul_eq_mul]; rfl }
  have hreplace : φ X = Ω (contactDarbouxTuple n) := by
    rw [hX_split, map_add, map_add, map_sum, map_sum]
    have hY0 : ∀ i : Fin n, φ (eY i) = 0 := fun i ↦ by simpa [φ] using hkill i 0
    have hP0 : ∀ i : Fin n, φ (ePhi i) = 0 := fun i ↦ by simpa [φ] using hkill i 1
    simp only [map_smul, smul_eq_mul, hY0, hP0, mul_zero, Finset.sum_const_zero, add_zero]; rfl
  rw [← hreplace]; change Ω (mk X) = _; rw [hX, hdΘ_pow]; ring
/-- **Coordinate-order volume identity** (Eq. (4.9)). -/
theorem contactVolumeForm_coord {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    contactVolumeForm H n p (contactCoordTuple n) =
      (-1 : ℝ) ^ (n * (n - 1) / 2 + 1) * (n.factorial : ℝ) * constraintOp H p.1 p.2.1 p.2.2 := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun a ↦ Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (a, 0)))
        (fun b ↦ Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (b, 1)))
      invFun := fun r ↦ let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
        if q.2 = 0 then Sum.inl q.1 else Sum.inr q.1
      left_inv := fun s ↦ by rcases s with a | b <;> simp
      right_inv := fun r ↦ by
        let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
        have hq : (q.2 : ℕ) + 2 * (q.1 : ℕ) = (r : ℕ) := by
          simpa [q, finProdFinEquiv] using congrArg Fin.val
            (finProdFinEquiv.apply_symm_apply (Fin.cast (Nat.mul_comm 2 n) r))
        dsimp only; split_ifs with h0
        · have : (q.2 : ℕ) = 0 := congrArg Fin.val h0; apply Fin.ext; simp [finProdFinEquiv]; omega
        · have := q.2.isLt; have : (q.2 : ℕ) ≠ 0 := fun hz ↦ h0 (Fin.ext hz)
          apply Fin.ext; simp [finProdFinEquiv]; omega }
  have hl : StrictMono (e ∘ Sum.inl) := fun a b hab ↦ by
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Sum.elim_inl, Fin.lt_def, Fin.val_cast,
      finProdFinEquiv]; omega
  have hr : StrictMono (e ∘ Sum.inr) := fun a b hab ↦ by
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Sum.elim_inr, Fin.lt_def, Fin.val_cast,
      finProdFinEquiv]; omega
  let τ : Equiv.Perm (Fin (2 * n)) :=
    (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm.trans e
  let σ : Equiv.Perm (Fin (1 + 2 * n)) :=
    (finCongr (Nat.add_comm (2 * n) 1)).permCongr (Equiv.Perm.decomposeFin.symm (0, τ))
  have hcomp : contactDarbouxTuple n ∘ σ = contactCoordTuple n := funext fun k ↦ by
    rcases k with ⟨_ | k', hk'⟩
    · simp [σ, contactDarbouxTuple, contactCoordTuple, Equiv.Perm.decomposeFin_symm_apply_zero]
    · simp only [Function.comp_apply, σ, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
        contactDarbouxTuple, show Fin.cast (Nat.add_comm 1 (2 * n)) ⟨k' + 1, hk'⟩ =
          Fin.succ ⟨k', by omega⟩ from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
        Fin.cast_cast, Fin.cast_eq_self]
      change darbouxTail n (τ ⟨k', by omega⟩) =
        Sum.elim eY ePhi (finSumFinEquiv.symm (Fin.cast (by ring) ⟨k', by omega⟩))
      simp only [τ, Equiv.trans_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
      rcases finSumFinEquiv.symm (Fin.cast (two_mul n) ⟨k', by omega⟩) with a | b <;>
        simp [e, darbouxTail]
  have hsignτ : Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
    rw [TauCeti.sign_shuffle (two_mul n).symm e hl hr]
    have h2 : ∑ a : Fin n, (e (.inl a) : ℕ) = 2 * ∑ a : Fin n, (a : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp [e, finProdFinEquiv]
    have h1 : ∑ a : Fin n, (a : ℕ) = n * (n - 1) / 2 := by
      simpa [Finset.sum_range_id] using Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n
    rw [show ∑ a : Fin n, (e (.inl a) : ℕ) + ∑ a : Fin n, (a : ℕ) =
      2 * (∑ a : Fin n, (a : ℕ)) + n * (n - 1) / 2 by rw [h2, h1], pow_add, pow_mul]; simp
  have hperm := (contactVolumeForm H n p).toAlternatingMap.map_perm (contactDarbouxTuple n) σ
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap, hcomp] at hperm
  rw [hperm, show Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (n * (n - 1) / 2) by
      simp [σ, Equiv.Perm.decomposeFin.symm_sign, hsignτ], Units.smul_def, zsmul_eq_mul,
    Units.val_pow_eq_pow_val, Units.coe_neg_one, Int.cast_pow, Int.cast_neg, Int.cast_one,
    contactVolumeForm_darbouxTuple hH, pow_succ]; ring
/-- For $n = 1$, $\Omega_C(e_t, e_y, e_\phi) = -\varepsilon$. -/
theorem contactVolumeForm_coord_one
    {H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    contactVolumeForm H 1 p (contactCoordTuple 1) = -constraintOp H p.1 p.2.1 p.2.2 := by
  simpa using contactVolumeForm_coord (n := 1) hH
/-- **Contact volume criterion**: $\Omega_C(p) \neq 0 \iff \varepsilon(p) \neq 0$. -/
theorem contactVolumeForm_ne_zero_iff {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    contactVolumeForm H n p ≠ 0 ↔ constraintOp H p.1 p.2.1 p.2.2 ≠ 0 := by
  have hrank : Module.finrank ℝ (Ph n) = 2 * n + 1 := by simp [Module.finrank_prod]; ring
  constructor
  · intro hne; rw [contactVolumeForm_def, wedge_def] at hne
    have hc := (pairedWedge_wedgePow_ne_zero_iff hrank
      (contactOneForm H p) (extDeriv (contactOneForm H) p)).mp hne
    let α : TauCeti.RoughForm 𝓘(ℝ, Ph n) (Ph n) ℝ 1 := contactOneForm H
    refine (isContactFormAt_contactOneForm_iff hH).mp ⟨hc.1, fun v hv hvw ↦ hc.2 v
      (TauCeti.RoughForm.mem_ker.mp hv) fun w hw ↦ ?_⟩
    have h1 := hvw w (TauCeti.RoughForm.mem_ker.mpr hw)
    rwa [TauCeti.mextDeriv_eq_extDeriv α p] at h1
  · intro hε heq
    have hval : contactVolumeForm H n p (contactDarbouxTuple n) = 0 := by rw [heq]; rfl
    rw [contactVolumeForm_darbouxTuple hH, mul_eq_zero, neg_eq_zero, Nat.cast_eq_zero] at hval
    exact hval.elim (Nat.factorial_ne_zero n) hε
/-- **Pointwise contactness**: `IsContactFormAt (contactOneForm H) p ↔ Ω_C(p) ≠ 0`. -/
theorem isContactFormAt_iff_contactVolumeForm_ne_zero {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hH : DifferentiableAt ℝ (fun q ↦ H q.1 q.2.1 q.2.2) p) :
    TauCeti.IsContactFormAt (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (contactOneForm H) p ↔ contactVolumeForm H n p ≠ 0 :=
  (isContactFormAt_contactOneForm_iff hH).trans (contactVolumeForm_ne_zero_iff hH).symm
/-- The $(y, \phi)$-slice **Hamiltonian contact field** $(\nabla_\phi H, -\nabla_y H)$. -/
def phaseContactField {ι : Type*} [Fintype ι]
    (H : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) : EuclideanSpace ℝ (ι ⊕ ι) :=
  EuclideanSpace.sumEquivProd.symm
    (gradient (fun φ' ↦ H t (EuclideanSpace.sumEquivProd z).1 φ') (EuclideanSpace.sumEquivProd z).2,
      -gradient (fun y' ↦ H t y' (EuclideanSpace.sumEquivProd z).2)
        (EuclideanSpace.sumEquivProd z).1)
theorem phaseContactField_def {ι : Type*} [Fintype ι]
    (H : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    phaseContactField H t z = EuclideanSpace.sumEquivProd.symm
      (gradient (fun φ' ↦ H t (EuclideanSpace.sumEquivProd z).1 φ')
        (EuclideanSpace.sumEquivProd z).2, -gradient (fun y' ↦ H t y'
          (EuclideanSpace.sumEquivProd z).2) (EuclideanSpace.sumEquivProd z).1) := by rfl
/-- **Liouville identity** (Eq. (4.11)):
$\nabla \cdot (\nabla_\phi H, -\nabla_y H) = 0$. -/
theorem spatialDivergence_phaseContactField {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} {t : ℝ} {z : EuclideanSpace ℝ (ι ⊕ ι)}
    (hH : ContDiffAt ℝ 2 (Function.uncurry (H t)) (EuclideanSpace.sumEquivProd z)) :
    spatialDivergence (phaseContactField H t) z = 0 := by
  let Eι := EuclideanSpace ℝ ι; let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
  let Ht := Function.uncurry (H t); let inl2 := ContinuousLinearMap.inl ℝ Eι Eι
  let inr2 := ContinuousLinearMap.inr ℝ Eι Eι; let Lphi := dualPrecomp inr2
  let Ly := dualPrecomp inl2; let H2 := fderiv ℝ (fderiv ℝ Ht) (e z)
  let G : Eι × Eι → Eι × Eι := fun q ↦ (Lphi (fderiv ℝ Ht q), -Ly (fderiv ℝ Ht q))
  have hev : phaseContactField H t =ᶠ[𝓝 z] fun x ↦ e.symm (G (e x)) := by
    filter_upwards [e.continuousAt.tendsto.eventually
      ((hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp))] with x hx
    have hxd := hx.differentiableAt one_ne_zero
    have hgp : gradient (fun φ' ↦ H t (e x).1 φ') (e x).2 = Lphi (fderiv ℝ Ht (e x)) :=
      gradient_comp_eq_dualPrecomp hxd (g := fun φ' ↦ ((e x).1, φ')) (dg := inr2)
        Prod.mk.eta.symm ((hasFDerivAt_const (e x).1 (e x).2).prodMk (hasFDerivAt_id (e x).2))
    have hgy : gradient (fun y' ↦ H t y' (e x).2) (e x).1 = Ly (fderiv ℝ Ht (e x)) :=
      gradient_comp_eq_dualPrecomp hxd (g := fun y' ↦ (y', (e x).2)) (dg := inl2)
        Prod.mk.eta.symm ((hasFDerivAt_id (e x).1).prodMk (hasFDerivAt_const (e x).2 (e x).1))
    rw [phaseContactField_def, hgp, hgy]
  have hfd_d := ((hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hfield : HasFDerivAt (phaseContactField H t) (e.symm.toContinuousLinearMap.comp
      (((Lphi.comp H2).prod (-(Ly.comp H2))).comp e.toContinuousLinearMap)) z :=
    (HasFDerivAt.comp z (e.symm.hasFDerivAt (x := G (e z))) (((Lphi.hasFDerivAt.comp (e z)
      hfd_d).prodMk (Ly.hasFDerivAt.comp (e z) hfd_d).neg).comp z
      e.hasFDerivAt)).congr_of_eventuallyEq hev
  rw [spatialDivergence_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; let u := EuclideanSpace.single i (1 : ℝ)
  have he_inl : e (EuclideanSpace.single (.inl i) (1 : ℝ)) = (u, 0) := by
    ext j <;> simp [e, u, PiLp.single_apply]
  have he_inr : e (EuclideanSpace.single (.inr i) (1 : ℝ)) = (0, u) := by
    ext j <;> simp [e, u, PiLp.single_apply]
  have hsym : (H2 (u, 0)) (0, u) = (H2 (0, u)) (u, 0) := (hH.isSymmSndFDerivAt (by simp)).eq _ _
  have hp1 := toDual_dualPrecomp inr2 (H2 (u, 0)) u
  have hp2 := toDual_dualPrecomp inl2 (H2 (0, u)) u
  rw [toDual_apply_apply, real_inner_comm, EuclideanSpace.inner_single_left] at hp1 hp2
  simp only [map_one, one_mul] at hp1 hp2; rw [hfield.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he_inl, he_inr,
    ContinuousLinearMap.prod_apply, neg_apply]
  have hL1 (a b : Eι) : (e.symm (a, b)) (.inl i) = a i := by simp [e]
  have hL2 (a b : Eι) : (e.symm (a, b)) (.inr i) = b i := by simp [e]
  rw [hL1, hL2, PiLp.neg_apply]; dsimp only [Lphi, Ly]; rw [hp1, hp2]
  dsimp only [inl2, inr2]; simp only [ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply]
  rw [hsym, add_neg_cancel]
end ContactVolumeAndLiouville
end Papers.arxiv_2609_19679
end
