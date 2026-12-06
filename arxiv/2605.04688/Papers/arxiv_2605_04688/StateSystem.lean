module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04688.InterfaceTransport

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Coupled Interface State System $(X, a)$, Uniqueness, and Sharp Grönwall Bounds

Spatial velocity Jacobian $J\nabla_x^2 \psi$, sharp $B^{(2)}$/$B^{(3)}$ bounds on
$\overline{\Omega}$, global second-order Taylor remainder bound for the extended velocity field,
construction and uniqueness of the Carathéodory state pair $(X, a)$ solving (`eq:state`), and the
sharp tangent bounds $M_a(u)$ (`eq:Ma_u`) and $M_a$ (`eq:Ma`).

## Main declarations

* `Papers.arxiv_2605_04688.velJacobian`, `Papers.arxiv_2605_04688.norm_velJacobian_le`,
  `Papers.arxiv_2605_04688.norm_fderiv_velJacobian_le`: velocity Jacobian $J\nabla_x^2 \psi$ and
  its sharp $B^{(2)}$/$B^{(3)}$ bounds on $\overline{\Omega}$.
* `Papers.arxiv_2605_04688.exists_extVelocityField_taylor_bound`: global second-order Taylor
  remainder estimate for `extVelocityField`.
* `Papers.arxiv_2605_04688.statePos`, `Papers.arxiv_2605_04688.stateTan`,
  `Papers.arxiv_2605_04688.state_unique`: unique Carathéodory solution $(X, a)$ of (`eq:state`).
* `Papers.arxiv_2605_04688.tangentBoundU`, `Papers.arxiv_2605_04688.tangentBound`,
  `Papers.arxiv_2605_04688.norm_stateTan_le`,
  `Papers.arxiv_2605_04688.norm_stateTan_le_of_admissible`: sharp Grönwall bounds (`eq:Ma_u`)
  and (`eq:Ma`).

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 2: `statePos`, `stateTan`.
  - Section 3.1 (Theorem 3.3 (`prop:H3`)(i) Step 3, Theorem 3.3 (`prop:H3`)(ii) Step 1):
    `state_unique`, `norm_stateTan_le`,
    `norm_stateTan_le_of_admissible`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

/-! ### Velocity Jacobian $J\nabla_x^2 \psi$ and sharp $B^{(2)}$/$B^{(3)}$ bounds -/

section VelJacobian

/-- Spatial Jacobian of the Hamiltonian velocity field $\mathbf{v} = \sum_k v_k J\nabla h_k$:
$(J\nabla_x^2 \psi)(x) = \sum_{k=1}^N v_k\, J \circ D(\nabla h_k)(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def velJacobian {N : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ∑ k : Fin N, v k • (symplecticJ.comp (fderiv ℝ (gradient (h k)) x))

/-- Definitional unfolding of `velJacobian`. -/
lemma velJacobian_def {N : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin 2)) :
    velJacobian h v x =
      ∑ k : Fin N, v k • (symplecticJ.comp (fderiv ℝ (gradient (h k)) x)) := by
  rw [velJacobian]

/-- `velJacobian h v x` equals `J ∘ D(∇(∑ k, v_k h_k))(x)` at any point where each $h_k$ is
$C^2$. -/
theorem velJacobian_eq_comp_fderiv_gradient {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin N)} {x : EuclideanSpace ℝ (Fin 2)}
    (hh : ∀ k : Fin N, ContDiffAt ℝ 2 (h k) x) :
    velJacobian h v x =
      symplecticJ.comp (fderiv ℝ (gradient (fun y ↦ ∑ k : Fin N, v k * h k y)) x) := by
  have hgrad_sum :
      gradient (fun y ↦ ∑ k : Fin N, v k * h k y) =ᶠ[𝓝 x]
        fun y ↦ ∑ k : Fin N, v k • gradient (h k) y := by
    have hall : ∀ k : Fin N, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h k) y := fun k ↦
      ((hh k).eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [Filter.eventually_all.mpr hall] with y hy
    have hfd : HasFDerivAt (fun z ↦ ∑ k : Fin N, v k * h k z)
        (InnerProductSpace.toDual ℝ _ (∑ k : Fin N, v k • gradient (h k) y)) y := by
      rw [map_sum]
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      rw [map_smul]
      exact (hy k).hasGradientAt.hasFDerivAt.const_mul (v k)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient
  have hgrad_diff : ∀ k : Fin N, DifferentiableAt ℝ (gradient (h k)) x := fun k ↦
    (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.contDiffAt).comp x
      ((hh k).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hfd_sum :
      HasFDerivAt (fun y ↦ ∑ k : Fin N, v k • gradient (h k) y)
        (∑ k : Fin N, v k • fderiv ℝ (gradient (h k)) x) x :=
    HasFDerivAt.fun_sum fun k _ ↦ (hgrad_diff k).hasFDerivAt.const_smul (v k)
  rw [velJacobian_def, hgrad_sum.fderiv_eq, hfd_sum.fderiv]
  ext w
  simp [map_sum, map_smul]

/-- Sharp operator-norm bound $\|J\nabla_x^2 \psi(x)\|_{\mathrm{op}} \le \sqrt{N}\,B^{(2)}\,|v|$
for $x \in \overline{\Omega}$. -/
theorem norm_velJacobian_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ‖velJacobian h v x‖ ≤ Real.sqrt N * basisConst Ω h 2 * ‖v‖ := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hh : ∀ k : Fin N, ContDiffAt ℝ 2 (h k) x := fun k ↦
    ((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).of_le (by simp)
  rw [velJacobian_eq_comp_fderiv_gradient hh]
  calc ‖symplecticJ.comp (fderiv ℝ (gradient (fun y ↦ ∑ k : Fin N, v k * h k y)) x)‖
    _ ≤ ‖symplecticJ‖ * ‖fderiv ℝ (gradient (fun y ↦ ∑ k : Fin N, v k * h k y)) x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (gradient (fun y ↦ ∑ k : Fin N, v k * h k y)) x‖ := by
        rw [opNorm_symplecticJ, one_mul]
    _ ≤ Real.sqrt N * basisConst Ω h 2 * ‖v‖ :=
        norm_fderiv_gradient_streamFun_le hΩ hb v hx

/-- Sharp third-derivative bound $\|D(J\nabla_x^2 \psi)(x)\|_{\mathrm{op}} \le
\sqrt{N}\,B^{(3)}\,|v|$ for $x \in \overline{\Omega}$. -/
theorem norm_fderiv_velJacobian_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ‖fderiv ℝ (velJacobian h v) x‖ ≤ Real.sqrt N * basisConst Ω h 3 * ‖v‖ := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∑ k : Fin N, v k * h k y
  have hψ : ContDiffAt ℝ 3 ψ x :=
    ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul
      (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).of_le (by simp))
  have hvel_ev : velJacobian h v =ᶠ[𝓝 x] fun y ↦ symplecticJ.comp (fderiv ℝ (gradient ψ) y) := by
    filter_upwards [hb'.1.mem_nhds (hb'.2.1 hx)] with y hy
    exact velJacobian_eq_comp_fderiv_gradient fun k ↦
      ((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds hy)).of_le (by simp)
  let L_J : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.compL ℝ _ _ _ symplecticJ
  have hL_J_norm : ∀ A, ‖L_J A‖ ≤ ‖A‖ := fun A ↦ by
    calc ‖symplecticJ.comp A‖
      _ ≤ ‖symplecticJ‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖A‖ := by rw [opNorm_symplecticJ, one_mul]
  let toD : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap
  have htoD_norm : ∀ φ, ‖toD φ‖ = ‖φ‖ := fun φ ↦
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ _).symm φ
  have hgrad_ev : fderiv ℝ (gradient ψ) =ᶠ[𝓝 x] fun y ↦ toD.comp (fderiv ℝ (fderiv ℝ ψ) y) := by
    filter_upwards [(hψ.eventually (by norm_num))] with y hy
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) y :=
      (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (toD.hasFDerivAt.comp y hfd_diff.hasFDerivAt).fderiv
  let L_D : (EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.compL ℝ _ _ _ toD
  have hL_D_norm : ∀ B, ‖L_D B‖ ≤ ‖B‖ := fun B ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      dsimp only [L_D]
      rw [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, htoD_norm]
      exact B.le_opNorm w
  have hff_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ψ)) x := by
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ ψ) x := hψ.fderiv_right (m := 2) (by norm_num)
    exact (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp_eq : fderiv ℝ (velJacobian h v) x =
      (L_J.comp L_D).comp (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x) := by
    rw [hvel_ev.fderiv_eq]
    have h1 : (fun y ↦ symplecticJ.comp (fderiv ℝ (gradient ψ) y)) =ᶠ[𝓝 x]
        fun y ↦ (L_J.comp L_D) (fderiv ℝ (fderiv ℝ ψ) y) := by
      filter_upwards [hgrad_ev] with y hy
      simp [L_J, L_D, hy]
    rw [h1.fderiv_eq]
    exact ((L_J.comp L_D).hasFDerivAt.comp x hff_diff.hasFDerivAt).fderiv
  have hnorm_three : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x‖ = ‖iteratedFDeriv ℝ 3 ψ x‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ ψ)) (x := x),
      norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  have hle_three : ‖fderiv ℝ (velJacobian h v) x‖ ≤ ‖iteratedFDeriv ℝ 3 ψ x‖ := by
    rw [hcomp_eq, ← hnorm_three]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact (hL_J_norm _).trans ((hL_D_norm _).trans
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x).le_opNorm w))
  exact hle_three.trans (norm_iteratedFDeriv_streamFun_le hΩ hb v le_rfl hx)

/-- On $\overline{\Omega}$, the extended velocity Jacobian agrees with `velJacobian h`. -/
theorem velJacobian_extBasis_eq_on_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    velJacobian (extBasis hΩ hb) v x = velJacobian h v x := by
  obtain ⟨U, hU_open, hU_sub, hU_eq⟩ := extBasis_eqOn_nhds_closure hΩ hb
  rw [velJacobian_def, velJacobian_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hev : gradient (extBasis hΩ hb k) =ᶠ[𝓝 x] gradient (h k) := by
    filter_upwards [hU_open.mem_nhds (hU_sub hx)] with y hy
    have hev_y : extBasis hΩ hb k =ᶠ[𝓝 y] h k :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hy) (hU_eq k)
    simp only [gradient, hev_y.fderiv_eq]
  rw [hev.fderiv_eq]

/-- `velJacobian (extBasis hΩ hb) (u t) x` equals the spatial Fréchet derivative of
`extVelocityField hΩ hb u t` at `x`. -/
theorem fderiv_extVelocityField_eq_velJacobian {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (u : ControlSpace N T) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (extVelocityField hΩ hb u t) x = velJacobian (extBasis hΩ hb) (u t) x := by
  have hfun : extVelocityField hΩ hb u t =
      fun y ↦ ∑ k : Fin N, u t k • streamVelocity (extBasis hΩ hb k) y :=
    funext fun y ↦ extVelocityField_def hΩ hb u t y
  rw [hfun, velJacobian_def]
  have hterm : ∀ k : Fin N,
      HasFDerivAt (fun y ↦ u t k • streamVelocity (extBasis hΩ hb k) y)
        (u t k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x))) x := fun k ↦ by
    have hg_diff : DifferentiableAt ℝ (gradient (extBasis hΩ hb k)) x :=
      (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.contDiffAt).comp x
        (((contDiff_extBasis hΩ hb k).contDiffAt).fderiv_right (m := 1) (by simp))).differentiableAt
        one_ne_zero
    have hv_eq : streamVelocity (extBasis hΩ hb k) =
        fun y ↦ symplecticJ (gradient (extBasis hΩ hb k) y) :=
      funext fun y ↦ streamVelocity_def _ y
    have hv_fd : HasFDerivAt (streamVelocity (extBasis hΩ hb k))
        (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)) x := by
      rw [hv_eq]
      exact symplecticJ.hasFDerivAt.comp x hg_diff.hasFDerivAt
    exact hv_fd.const_smul (u t k)
  exact (HasFDerivAt.fun_sum fun k _ ↦ hterm k).fderiv

/-- Global second-derivative Taylor remainder bound for `extVelocityField`:
$\|\tilde{\mathbf{v}}(t, y) - \tilde{\mathbf{v}}(t, x) - D_x \tilde{\mathbf{v}}(t, x)(y - x)\|
\le C_2 |u(t)| \|y - x\|^2$ for all $t \in \mathbb{R}$ and $x, y \in \mathbb{R}^2$. -/
theorem exists_extVelocityField_taylor_bound {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {T : ℝ} (u : ControlSpace N T) (t : ℝ)
      (x y : EuclideanSpace ℝ (Fin 2)),
      ‖extVelocityField hΩ hb u t y - extVelocityField hΩ hb u t x -
        velJacobian (extBasis hΩ hb) (u t) x (y - x)‖ ≤ C₂ * ‖u t‖ * ‖y - x‖ ^ 2 := by
  have hk_bound : ∀ k : Fin N, ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖streamVelocity (extBasis hΩ hb k) y - streamVelocity (extBasis hΩ hb k) x -
        (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)) (y - x)‖ ≤
        L * ‖y - x‖ ^ 2 := fun k ↦ by
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      streamVelocity (extBasis hΩ hb k)
    have hv_eq : v = fun z ↦ symplecticJ (gradient (extBasis hΩ hb k) z) :=
      funext fun z ↦ streamVelocity_def _ z
    have hv_smooth : ContDiff ℝ 2 v := by
      rw [hv_eq]
      exact symplecticJ.contDiff.comp
        (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff).comp
          ((contDiff_extBasis hΩ hb k).fderiv_right (m := 2) (by simp)))
    have hv_supp : HasCompactSupport v := by
      refine (hasCompactSupport_extBasis hΩ hb k).of_isClosed_subset isClosed_closure ?_
      refine (isClosed_tsupport _).closure_subset_iff.mpr fun z hz ↦ ?_
      by_contra hnot
      have hev : extBasis hΩ hb k =ᶠ[𝓝 z] 0 :=
        Filter.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
          fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
      have h0 : v z = 0 := by rw [hv_eq]; simp [gradient, hev.fderiv_eq]
      exact hz h0
    have hfd_smooth : ContDiff ℝ 1 (fderiv ℝ v) := hv_smooth.fderiv_right (m := 1) (by norm_num)
    have hfd2_supp : HasCompactSupport (fderiv ℝ (fderiv ℝ v)) := (hv_supp.fderiv ℝ).fderiv ℝ
    obtain ⟨L₀, hL₀⟩ :=
      (hfd_smooth.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
        (hfd2_supp.comp_left norm_zero)
    let L := max L₀ 0
    have hL_nn : 0 ≤ L := le_max_right _ _
    have hfd_lip := lipschitzWith_of_nnNorm_fderiv_le (hfd_smooth.differentiable one_ne_zero)
      (C := Real.toNNReal L) fun z ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL_nn]
        exact (hL₀ (mem_range_self z)).trans (le_max_left _ _)
    refine ⟨L, hL_nn, fun x y ↦ ?_⟩
    have hv_fd_eq : fderiv ℝ v x = symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x) := by
      have hg_diff : DifferentiableAt ℝ (gradient (extBasis hΩ hb k)) x :=
        (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.contDiffAt).comp x
          (((contDiff_extBasis hΩ hb k).contDiffAt).fderiv_right (m := 1)
            (by simp))).differentiableAt one_ne_zero
      rw [hv_eq]
      exact (symplecticJ.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
    rw [← hv_fd_eq]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ v z - fderiv ℝ v x z
    have hg_diff : ∀ z, HasFDerivAt g (fderiv ℝ v z - fderiv ℝ v x) z := fun z ↦
      ((hv_smooth.differentiable (by norm_num) z).hasFDerivAt).sub (fderiv ℝ v x).hasFDerivAt
    have hseg : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z‖ ≤ L * ‖y - x‖ := fun z hz ↦ by
      rw [(hg_diff z).fderiv]
      have h1 : ‖fderiv ℝ v z - fderiv ℝ v x‖ ≤ L * ‖z - x‖ := by
        simpa only [dist_eq_norm, Real.coe_toNNReal L hL_nn] using hfd_lip.dist_le_mul z x
      obtain ⟨a, b, ha, hb', hab, rfl⟩ := hz
      have hzx : ‖a • x + b • y - x‖ ≤ ‖y - x‖ := by
        have hsub : a • x + b • y - x = b • (y - x) := by
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq, sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb']
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hzx hL_nn)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hg_diff z).differentiableAt) hseg (convex_segment x y)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    have hg_sub : g y - g x = v y - v x - fderiv ℝ v x (y - x) := by
      simp only [g, map_sub]; abel
    rw [hg_sub] at hmvt
    simpa only [sq, mul_assoc] using hmvt
  choose L hL_nn hL_le using hk_bound
  refine ⟨∑ k : Fin N, L k, Finset.sum_nonneg fun k _ ↦ hL_nn k, fun u t x y ↦ ?_⟩
  rw [extVelocityField_def, extVelocityField_def, velJacobian_def, sum_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin N, (u t k • streamVelocity (extBasis hΩ hb k) y -
          u t k • streamVelocity (extBasis hΩ hb k) x -
          (u t k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x))) (y - x))‖
    _ ≤ ∑ k : Fin N, ‖u t k • (streamVelocity (extBasis hΩ hb k) y -
          streamVelocity (extBasis hΩ hb k) x -
          (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)) (y - x))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
        simp only [smul_apply, smul_sub]
    _ ≤ ∑ k : Fin N, ‖u t‖ * (L k * ‖y - x‖ ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (PiLp.norm_apply_le (u t) k) (hL_le k x y) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ k : Fin N, L k) * ‖u t‖ * ‖y - x‖ ^ 2 := by
        simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

end VelJacobian

/-! ### Coupled state $(X, a)$, uniqueness, and sharp Grönwall bounds -/

section StateDefinitions

/-- Position trajectory $X(t, s) = \Phi_\psi(t; \gamma_0(s))$ of the advected interface. -/
@[nolint defsWithUnderscore]
noncomputable def statePos {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  hamiltonianFlow hΩ hb hT u t (γ₀ s)

/-- Definitional unfolding of `statePos`. -/
lemma statePos_def {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    statePos hΩ hb hT u γ₀ t s = hamiltonianFlow hΩ hb hT u t (γ₀ s) := by
  rw [statePos]

/-- The extended tangent ODE vector field along `statePos` is globally $L^1$-Carathéodory-Lipschitz
on $[0, T]$. -/
theorem isCaratheodoryLipschitzOn_tangentODE {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t a ↦ velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s) a + 0)
      0 T (fun t ↦ ‖velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)‖) := by
  have hM : ∀ k : Fin N, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)‖ ≤ M := fun k ↦ by
    have hgrad_smooth : ContDiff ℝ 1 (gradient (extBasis hΩ hb k)) :=
      ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff).comp
        ((contDiff_extBasis hΩ hb k).fderiv_right (m := 1) (by simp))
    have hgrad_supp : HasCompactSupport (gradient (extBasis hΩ hb k)) := by
      refine (hasCompactSupport_extBasis hΩ hb k).of_isClosed_subset isClosed_closure ?_
      refine (isClosed_tsupport _).closure_subset_iff.mpr fun x hx ↦ ?_
      by_contra hnot
      have hev : extBasis hΩ hb k =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      exact hx (by simp [gradient, hev.fderiv_eq])
    have hcont : Continuous
        (fun x ↦ ‖fderiv ℝ (gradient (extBasis hΩ hb k)) x‖) :=
      (hgrad_smooth.continuous_fderiv one_ne_zero).norm
    have hsupp : HasCompactSupport
        (fun x ↦ ‖fderiv ℝ (gradient (extBasis hΩ hb k)) x‖) :=
      (hgrad_supp.fderiv ℝ).comp_left norm_zero
    obtain ⟨M₀, hM₀⟩ := hcont.bddAbove_range_of_hasCompactSupport hsupp
    refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
    calc ‖symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)‖
      _ ≤ ‖symplecticJ‖ * ‖fderiv ℝ (gradient (extBasis hΩ hb k)) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖fderiv ℝ (gradient (extBasis hΩ hb k)) x‖ := by rw [opNorm_symplecticJ, one_mul]
      _ ≤ max M₀ 0 := (hM₀ (mem_range_self x)).trans (le_max_left _ _)
  choose M hM_nn hM_le using hM
  have hmeas : AEStronglyMeasurable
      (fun t ↦ velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s))
      (volume.restrict (Icc 0 T)) := by
    have hfun : (fun t ↦ velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)) =
        fun t ↦ ∑ k : Fin N, u t k • (symplecticJ.comp
          (fderiv ℝ (gradient (extBasis hΩ hb k)) (statePos hΩ hb hT u γ₀ t s))) :=
      funext fun t ↦ velJacobian_def _ _ _
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    have hcoord : AEStronglyMeasurable (fun t ↦ u t k) (volume.restrict (Icc 0 T)) :=
      (EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hgrad_smooth : ContDiff ℝ 1 (gradient (extBasis hΩ hb k)) :=
      ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff).comp
        ((contDiff_extBasis hΩ hb k).fderiv_right (m := 1) (by simp))
    have hcompL_cont : Continuous
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
          symplecticJ.comp L) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) symplecticJ).continuous
    have hop_cont : ContinuousOn
        (fun t ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k))
          (statePos hΩ hb hT u γ₀ t s))) (Icc 0 T) :=
      (hcompL_cont.comp (hgrad_smooth.continuous_fderiv one_ne_zero)).comp_continuousOn
        (continuousOn_hamiltonianFlow hΩ hb hT u (γ₀ s))
    exact hcoord.smul (hop_cont.aestronglyMeasurable measurableSet_Icc)
  have hA_int : IntegrableOn
      (fun t ↦ velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)) (Icc 0 T) := by
    refine Integrable.mono' ((integrableOn_norm_control u).const_mul (∑ k : Fin N, M k)) hmeas ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [velJacobian_def]
    calc ‖∑ k : Fin N, u t k •
            (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k))
              (statePos hΩ hb hT u γ₀ t s)))‖
      _ ≤ ∑ k : Fin N, ‖u t k •
            (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k))
              (statePos hΩ hb hT u γ₀ t s)))‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin N, ‖u t‖ * M k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (PiLp.norm_apply_le (u t) k) (hM_le k _) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ k : Fin N, M k) * ‖u t‖ := by rw [← Finset.mul_sum, mul_comm]
  exact ODE.isCaratheodoryLipschitzOn_linear hT hmeas hA_int.norm integrableOn_zero

/-- Tangent vector $a(t, s)$ solving the linear Carathéodory variational ODE
$\partial_t a(t, s) = J\nabla_x^2 \psi(t, X(t, s))\,a(t, s)$ with $a(0, s) = \gamma_0'(s)$. -/
@[nolint defsWithUnderscore]
noncomputable def stateTan {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s).forwardSol (curveDeriv γ₀ s) t

@[simp]
theorem statePos_zero {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    statePos hΩ hb hT u γ₀ 0 s = γ₀ s :=
  hamiltonianFlow_zero hΩ hb hT u (γ₀ s)

@[simp]
theorem stateTan_zero {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    stateTan hΩ hb hT u γ₀ 0 s = curveDeriv γ₀ s :=
  (isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s).forwardSol_initial (curveDeriv γ₀ s)

/-- Position invariance: $X(t, s) \in \overline{\Omega}$ for all
$(t, s) \in [0, T] \times [0, 1]$. -/
theorem statePos_mem_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    statePos hΩ hb hT u γ₀ t s ∈ closure Ω :=
  hamiltonianFlow_mem_closure hΩ hb hT u ((isW2InfCurve_def Ω γ₀ ▸ hγ).1 s hs) ht

/-- Time continuity of $t \mapsto X(t, s)$ on $[0, T]$. -/
theorem continuousOn_statePos_time {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ContinuousOn (fun t ↦ statePos hΩ hb hT u γ₀ t s) (Icc 0 T) :=
  continuousOn_hamiltonianFlow hΩ hb hT u (γ₀ s)

/-- Time continuity of $t \mapsto a(t, s)$ on $[0, T]$. -/
theorem continuousOn_stateTan_time {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ContinuousOn (fun t ↦ stateTan hΩ hb hT u γ₀ t s) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s).continuousOn_forwardSol (curveDeriv γ₀ s)

/-- Absolute continuity of $t \mapsto a(t, s)$ on $[0, T]$. -/
theorem absolutelyContinuousOnInterval_stateTan {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ stateTan hΩ hb hT u γ₀ t s) 0 T :=
  (isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s).absolutelyContinuousOnInterval_forwardSol
    (curveDeriv γ₀ s)

/-- Extended integral equation for `stateTan` on $[0, T]$. -/
theorem stateTan_eq_add_intervalIntegral_ext {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    stateTan hΩ hb hT u γ₀ t s =
      curveDeriv γ₀ s + ∫ τ in (0 : ℝ)..t,
        velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s) := by
  simpa only [stateTan, add_zero] using
    (isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s).forwardSol_eq_add_intervalIntegral
      (curveDeriv γ₀ s) t ht

/-- Integral equation for `statePos` on $[0, T] \times [0, 1]$ (`eq:state_X`). -/
theorem statePos_eq_add_intervalIntegral {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    statePos hΩ hb hT u γ₀ t s =
      γ₀ s + ∫ τ in (0 : ℝ)..t,
        ∑ k : Fin N, u τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s) :=
  hamiltonianFlow_eq_add_intervalIntegral hΩ hb hT u ((isW2InfCurve_def Ω γ₀ ▸ hγ).1 s hs) ht

/-- Integral equation for `stateTan` on $[0, T] \times [0, 1]$ (`eq:state_a`). -/
theorem stateTan_eq_add_intervalIntegral {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    stateTan hΩ hb hT u γ₀ t s =
      curveDeriv γ₀ s + ∫ τ in (0 : ℝ)..t,
        velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s) := by
  rw [stateTan_eq_add_intervalIntegral_ext hΩ hb hT u γ₀ s ht]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ)
    (statePos_mem_closure hΩ hb hT u hγ ⟨hτ.1, hτ.2.trans ht.2⟩ hs)]

/-- Almost-everywhere differential equation for `stateTan` (`eq:state_a`). -/
theorem ae_hasDerivAt_stateTan {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun τ ↦ stateTan hΩ hb hT u γ₀ τ s)
        (velJacobian h (u t) (statePos hΩ hb hT u γ₀ t s) (stateTan hΩ hb hT u γ₀ t s)) t := by
  have hderiv := (isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s).ae_hasDerivAt_forwardSol
    (curveDeriv γ₀ s)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with t ht hmem
  have heq := velJacobian_extBasis_eq_on_closure hΩ hb (u t)
    (statePos_mem_closure hΩ hb hT u hγ hmem hs)
  have ht' := ht hmem
  rw [add_zero, heq] at ht'
  exact ht'

/-- Uniqueness of the coupled state system (`eq:state`): any continuous solution $(X, a)$ on
$[0, T]$ with $X(t) \in \overline{\Omega}$ coincides with `(statePos · s, stateTan · s)`. -/
theorem state_unique {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1)
    {X a : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX_cont : ContinuousOn X (Icc 0 T)) (ha_cont : ContinuousOn a (Icc 0 T))
    (hX_cl : ∀ t ∈ Icc 0 T, X t ∈ closure Ω)
    (hX_sol : ∀ t ∈ Icc 0 T,
      X t = γ₀ s + ∫ τ in (0 : ℝ)..t, ∑ k : Fin N, u τ k • streamVelocity (h k) (X τ))
    (ha_sol : ∀ t ∈ Icc 0 T,
      a t = curveDeriv γ₀ s + ∫ τ in (0 : ℝ)..t, velJacobian h (u τ) (X τ) (a τ)) :
    EqOn X (fun t ↦ statePos hΩ hb hT u γ₀ t s) (Icc 0 T) ∧
      EqOn a (fun t ↦ stateTan hΩ hb hT u γ₀ t s) (Icc 0 T) := by
  have hX_eq : EqOn X (fun t ↦ statePos hΩ hb hT u γ₀ t s) (Icc 0 T) :=
    hamiltonianFlow_unique hΩ hb hT u hX_cont hX_cl hX_sol
  refine ⟨hX_eq, ?_⟩
  have hf := isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s
  refine hf.eqOn_forwardSol_of_eq_add_intervalIntegral ha_cont fun t ht ↦ ?_
  rw [ha_sol t ht]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [add_zero, hX_eq hτT,
    velJacobian_extBasis_eq_on_closure hΩ hb (u τ) (statePos_mem_closure hΩ hb hT u hγ hτT hs)]

/-- Sharp $u$-dependent tangent bound (`eq:Ma_u`):
$M_a(u) = \|\gamma_0'\|_{L^\infty([0, 1])}\,
\exp\bigl(\sqrt{N}\,B^{(2)}\int_0^T |u(\tau)|\,d\tau\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def tangentBoundU (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (u : ControlSpace N T) : ℝ :=
  curveDerivNorm γ₀ * Real.exp (Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖)

/-- Definitional unfolding of `tangentBoundU`. -/
lemma tangentBoundU_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (u : ControlSpace N T) :
    tangentBoundU Ω h γ₀ u =
      curveDerivNorm γ₀ * Real.exp (Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖) := by
  rw [tangentBoundU]

/-- Uniform admissible tangent bound (`eq:Ma`):
$M_a = \|\gamma_0'\|_{L^\infty([0, 1])}\,\exp\bigl(\sqrt{N}\,B^{(2)}\,\sqrt{T}\,R_u\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def tangentBound (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (T R_u : ℝ) : ℝ :=
  curveDerivNorm γ₀ * Real.exp (Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R_u)

/-- Definitional unfolding of `tangentBound`. -/
lemma tangentBound_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (T R_u : ℝ) :
    tangentBound Ω h γ₀ T R_u =
      curveDerivNorm γ₀ * Real.exp (Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R_u) := by
  rw [tangentBound]

/-- **Sharp $u$-dependent tangent bound** (`eq:Ma_u`):
$|a(t, s)| \le M_a(u)$ uniformly on $[0, T] \times [0, 1]$. -/
theorem norm_stateTan_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖stateTan hΩ hb hT u γ₀ t s‖ ≤ tangentBoundU Ω h γ₀ u := by
  have hγ_lip := hγ.exists_deriv_lipschitz
  let k : ℝ → ℝ := fun τ ↦ Real.sqrt N * basisConst Ω h 2 * ‖u τ‖
  have hk_nn : ∀ᵐ τ ∂volume.restrict (Icc 0 T), 0 ≤ k τ :=
    Eventually.of_forall fun τ ↦ mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _)
  have hk_int : IntegrableOn k (Icc 0 T) := (integrableOn_norm_control u).const_mul _
  have hcont : ContinuousOn (fun τ ↦ ‖stateTan hΩ hb hT u γ₀ τ s‖) (Icc 0 T) :=
    (continuousOn_stateTan_time hΩ hb hT u γ₀ s).norm
  have hka_int : IntegrableOn (fun τ ↦ k τ * ‖stateTan hΩ hb hT u γ₀ τ s‖) (Icc 0 T) := by
    obtain ⟨Ma, hMa⟩ := isCompact_Icc.bddAbove_image hcont
    refine Integrable.mono' (hk_int.const_mul (max Ma 0))
      (hk_int.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Icc)) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun τ hτ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
        (norm_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hMa ⟨τ, hτ, rfl⟩).trans (le_max_left _ _))
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _))
  have hgr : ∀ r ∈ Icc 0 T,
      ‖stateTan hΩ hb hT u γ₀ r s‖ ≤
        curveDerivNorm γ₀ + ∫ τ in (0 : ℝ)..r, k τ * ‖stateTan hΩ hb hT u γ₀ τ s‖ := by
    intro r hr
    rw [stateTan_eq_add_intervalIntegral hΩ hb hT u hγ hr hs]
    calc ‖curveDeriv γ₀ s + ∫ τ in (0 : ℝ)..r,
            velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)‖
      _ ≤ ‖curveDeriv γ₀ s‖ +
            ‖∫ τ in (0 : ℝ)..r,
              velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)‖ :=
          norm_add_le _ _
      _ ≤ curveDerivNorm γ₀ + ∫ τ in (0 : ℝ)..r, k τ * ‖stateTan hΩ hb hT u γ₀ τ s‖ := by
          refine add_le_add (hγ_lip.2.2.2.1 s hs) ?_
          refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
              (hka_int.mono_set (Icc_subset_Icc_right hr.2)))
          refine Eventually.of_forall fun τ hτ ↦ ?_
          have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans hr.2⟩
          exact ((velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right
              (norm_velJacobian_le hΩ hb (u τ) (statePos_mem_closure hΩ hb hT u hγ hτT hs))
              (norm_nonneg _))
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hcont hk_int hk_nn hgr t ht
  rw [tangentBoundU_def]
  have hint_le :
      ∫ τ in (0 : ℝ)..t, k τ ≤ Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖ := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u))
  exact hres.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hγ_lip.2.2.1)

/-- **Uniform admissible tangent bound** (`eq:Ma`): for every
$u \in \mathcal{U}_{\mathrm{ad}}^{R_u}$, $|a(t, s)| \le M_a$ uniformly on $[0, T] \times [0, 1]$. -/
theorem norm_stateTan_le_of_admissible {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T R_u : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {u : ControlSpace N T} (hu : u ∈ admissibleControls N T R_u) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖stateTan hΩ hb hT u γ₀ t s‖ ≤ tangentBound Ω h γ₀ T R_u := by
  have h1 := norm_stateTan_le hΩ hb hT u hγ ht hs
  rw [tangentBoundU_def] at h1
  rw [tangentBound_def]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    hγ.exists_deriv_lipschitz.2.2.1)
  have hcs : ∫ τ in (0 : ℝ)..T, ‖u τ‖ ≤ Real.sqrt T * R_u :=
    (integral_norm_control_le hT u).trans
      (mul_le_mul_of_nonneg_left (mem_admissibleControls_iff.mp hu) (Real.sqrt_nonneg _))
  calc Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖
    _ ≤ Real.sqrt N * basisConst Ω h 2 * (Real.sqrt T * R_u) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
    _ = Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R_u := by ring

end StateDefinitions

end Papers.arxiv_2605_04688
