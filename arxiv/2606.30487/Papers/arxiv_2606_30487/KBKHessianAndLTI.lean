module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2606_30487.KBKFilter
public import Papers.arxiv_2606_30487.NonlinearFiltering

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Explicit KBK Hessian, Filter Box Theorem, Posterior MAP Coincidence, and LTI Reduction

Formalization of the remaining parts of Section III of Umesh Vaidya, *"Discovering the
Kalman-Bucy-Koopman Filter"* (`arXiv:2606.30487v1`):

* Explicit KBK value-function Hessian `kbkHessian` stated on the canonical coordinate Hessian
  `TauCeti.PDE.hessianMatrix`, symmetry (`isSymm_kbkHessian`), linear specialization
  (`kbkHessian_linear`), and identification with the second spatial Fréchet derivative
  (`kbkHessian_eq_sndFDeriv`);
* KBK filter state-estimate ODE (`hasDerivAt_kbkFilter_of_exact`) and invariant-subdomain
  localization of Theorem 2 (`\label{theorem1}`, Remark 1) (`IsClassicalHJSolOn`,
  `quadValueFunction_isClassicalHJSolOn`);
* Subsection III-C: unnormalized and normalized posterior densities (`kbkUnnormalizedDensity`,
  `kbkPosteriorDensity`), MAP coincidence (`isMAPEstimate_kbkUnnormalizedDensity_iff`,
  `isMAPEstimate_kbkPosteriorDensity_of_pos_iff`), critical-point characterization
  (`gradient_quadValueFunction_eq_zero_iff`), and exact LTI Kalman–Bucy reduction in both
  transformed eigenfunction coordinates (`ltiKBK_to_kalmanBucy_transformed`) and original state
  coordinates (`ltiKBK_to_kalmanBucy_state`).

## Main declarations

* `kbkHessian`, `isSymm_kbkHessian`, `kbkHessian_linear`, `kbkHessian_eq_sndFDeriv`: explicit
  Hessian formula (Eq. (47) and lines 852–855) and second-derivative identity.
* `hasDerivAt_kbkFilter_of_exact`, `IsClassicalHJSolOn`, `quadValueFunction_isClassicalHJSolOn`:
  KBK filter box ODE (Eq. (29) / box) and invariant-subdomain HJ theorem (Remark 1).
* `kbkUnnormalizedDensity`, `kbkPosteriorDensity`, `isMAPEstimate_kbkUnnormalizedDensity_iff`,
  `isMAPEstimate_kbkPosteriorDensity_of_pos_iff`, `gradient_quadValueFunction_eq_zero_iff`:
  posterior density and MAP characterization.
* `ltiKBK_to_kalmanBucy_transformed`, `ltiKBK_to_kalmanBucy_state`: LTI reduction to the
  classical Kalman–Bucy filter.

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Section III:
Remark 1 invariant-subdomain localization (lines 687–692), explicit Hessian and KBK filter box
(lines 845–897), and Subsection III-C (lines 1297–1335).

## Formalization Notes

* Line 887 (KBK filter box, mirroring Eq. (29) `\label{diffeqn_maximalestimate}`): prints
  $\partial h / \partial x$ without transpose (disproved in `erratum_eq29_missing_transpose`;
  `hasDerivAt_kbkFilter_of_exact` uses `(jacobianMatrix h (xHat t))ᵀ`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

private lemma matCLM_sum {m n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℝ) :
    matCLM (∑ i ∈ s, f i) = ∑ i ∈ s, matCLM (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [matCLM_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, matCLM_add, ih]

section ExplicitHessian

private def coordProjCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap

private lemma coordProjCLM_apply {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    coordProjCLM d i v = v.ofLp i := rfl

private lemma vector_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]

private lemma hessianMatrix_continuousLinearMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.hessianMatrix L x = 0 := by
  ext i j
  have hconst : fderiv ℝ L = fun _ ↦ L := funext fun y ↦ L.fderiv
  rw [TauCeti.PDE.hessianMatrix_apply, hconst, fderiv_const_apply]
  simp

/-- Explicit Hessian matrix `Π_Φ(x, t)` of the quadratic Koopman value function `V_Φ(x, t)`,
stated using the canonical coordinate Hessian `TauCeti.PDE.hessianMatrix`. -/
noncomputable def kbkHessian {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (jacobianMatrix Φ x)ᵀ * P t * jacobianMatrix Φ x +
    ∑ i : Fin d, ((matCLM (P t) (Φ x) + s t).ofLp i) •
      TauCeti.PDE.hessianMatrix (fun y ↦ (Φ y).ofLp i) x

/-- Definitional unfolding of `kbkHessian`. -/
theorem kbkHessian_def {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kbkHessian Φ P s x t =
      (jacobianMatrix Φ x)ᵀ * P t * jacobianMatrix Φ x +
        ∑ i : Fin d, ((matCLM (P t) (Φ x) + s t).ofLp i) •
          TauCeti.PDE.hessianMatrix (fun y ↦ (Φ y).ofLp i) x := rfl

/-- Symmetry of `kbkHessian Φ P s x t` when `P t` is symmetric and `Φ` is `C²` at `x`. -/
theorem isSymm_kbkHessian {n d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hPt : (P t).IsSymm) (hΦ : ContDiffAt ℝ 2 Φ x) :
    (kbkHessian Φ P s x t).IsSymm := by
  have h1 : ((jacobianMatrix Φ x)ᵀ * P t * jacobianMatrix Φ x).IsSymm := by
    rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPt.eq, ← Matrix.mul_assoc]
  have h2 : (∑ i : Fin d, ((matCLM (P t) (Φ x) + s t).ofLp i) •
      TauCeti.PDE.hessianMatrix (fun y ↦ (Φ y).ofLp i) x).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_c2 : ContDiffAt ℝ 2 (fun y ↦ (Φ y).ofLp i) x :=
      (coordProjCLM d i).contDiff.contDiffAt.comp x hΦ
    rw [Matrix.transpose_smul, (TauCeti.PDE.hessianMatrix_isSymm hi_c2).eq]
  rw [kbkHessian_def, Matrix.IsSymm, Matrix.transpose_add, h1.eq, h2.eq]

/-- Linear specialization of `kbkHessian`: when `Φ(y) = matCLM Wᵀ y`, the component Hessians
vanish and `kbkHessian = W * P t * Wᵀ`. -/
@[simp]
theorem kbkHessian_linear {n d : ℕ}
    (W : Matrix (Fin n) (Fin d) ℝ)
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kbkHessian (fun y ↦ matCLM Wᵀ y) P s x t = W * P t * Wᵀ := by
  have hcomp : ∀ i : Fin d,
      TauCeti.PDE.hessianMatrix (fun y ↦ (matCLM Wᵀ y).ofLp i) x = 0 := fun i ↦ by
    change TauCeti.PDE.hessianMatrix ((coordProjCLM d i).comp (matCLM Wᵀ)) x = 0
    exact hessianMatrix_continuousLinearMap _ x
  rw [kbkHessian_def, jacobianMatrix_matCLM, Matrix.transpose_transpose]
  simp only [hcomp, smul_zero, Finset.sum_const_zero, add_zero]

/-- Exact identification of `kbkHessian Φ P s x t` with the spatial second Fréchet derivative of
`quadValueFunction Φ P s r` at `(x, t)`. -/
theorem kbkHessian_eq_sndFDeriv {n d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin d)}
    {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hPt : (P t).IsSymm)
    (hV : ContDiffAt ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ quadValueFunction Φ P s r q.1 q.2) (x, t))
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪matCLM (kbkHessian Φ P s x t) v, w⟫_ℝ =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ (fun z ↦ quadValueFunction Φ P s r z.1 z.2) q (w, 0)) (x, t) (v, 0) := by
  let V' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦ quadValueFunction Φ P s r q.1 q.2
  let inlCLM := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hV_ev_diff : ∀ᶠ q in 𝓝 (x, t), DifferentiableAt ℝ V' q :=
    (hV.eventually (by decide)).mono fun _ hq ↦ hq.differentiableAt (by decide)
  have hV_diff1 : DifferentiableAt ℝ (fderiv ℝ V') (x, t) :=
    (hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hV_apply_diff : HasFDerivAt (fun q ↦ fderiv ℝ V' q (w, 0))
      ((ContinuousLinearMap.apply ℝ ℝ (w, 0)).comp (fderiv ℝ (fderiv ℝ V') (x, t))) (x, t) := by
    change HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ (w, 0)) ∘ fderiv ℝ V') _ (x, t)
    exact (ContinuousLinearMap.apply ℝ ℝ (w, 0)).hasFDerivAt.comp (x, t) hV_diff1.hasFDerivAt
  have hΦ_ev_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
  have hΦ_diff0 : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by decide)
  have hΦ_diff1 : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (hΦ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hΦ_apply_diff : HasFDerivAt (fun y ↦ fderiv ℝ Φ y w)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).comp
        (fderiv ℝ (fderiv ℝ Φ) x)) x :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).hasFDerivAt.comp x
      hΦ_diff1.hasFDerivAt
  have hpair : ∀ y : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, t)) inlCLM y := fun y ↦ by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y)
    have hclm : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0 = inlCLM :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    exact hclm ▸ h1
  have hcont_y : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hev_slice : ∀ᶠ y in 𝓝 x,
      fderiv ℝ V' (y, t) (w, 0) = ⟪matCLM (P t) (Φ y) + s t, fderiv ℝ Φ y w⟫_ℝ := by
    filter_upwards [hcont_y.eventually hV_ev_diff, hΦ_ev_diff] with y hVy hΦy
    have hinl : HasFDerivAt (fun z ↦ quadValueFunction Φ P s r z t)
        ((fderiv ℝ V' (y, t)).comp inlCLM) y := by
      change HasFDerivAt (fun z ↦ V' (z, t)) _ _
      exact hVy.hasFDerivAt.comp y (hpair y)
    have hg := hasGradientAt_quadValueFunction (s := s) r hPt hΦy
    have hfv : fderiv ℝ V' (y, t) (w, 0) =
        fderiv ℝ (fun z ↦ quadValueFunction Φ P s r z t) y w := by
      rw [hinl.fderiv]
      rfl
    rw [hfv, hg.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply, ← matCLM_adjoint,
      ContinuousLinearMap.adjoint_inner_left, matCLM_jacobianMatrix]
  have hLHS_comp : HasFDerivAt (fun y ↦ fderiv ℝ V' (y, t) (w, 0))
      (((ContinuousLinearMap.apply ℝ ℝ (w, 0)).comp
        (fderiv ℝ (fderiv ℝ V') (x, t))).comp inlCLM) x := by
    change HasFDerivAt ((fun q ↦ fderiv ℝ V' q (w, 0)) ∘ (fun z ↦ (z, t))) _ x
    exact hV_apply_diff.comp x (hpair x)
  have hRHS_diff : HasFDerivAt (fun y ↦ ⟪matCLM (P t) (Φ y) + s t, fderiv ℝ Φ y w⟫_ℝ)
      ((InnerProductSpace.toDual ℝ _ (matCLM (P t) (Φ x) + s t)).comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).comp
          (fderiv ℝ (fderiv ℝ Φ) x)) +
        (InnerProductSpace.toDual ℝ _ (fderiv ℝ Φ x w)).comp
          ((matCLM (P t)).comp (fderiv ℝ Φ x))) x := by
    have hleft : HasFDerivAt (fun y ↦ matCLM (P t) (Φ y) + s t)
        ((matCLM (P t)).comp (fderiv ℝ Φ x)) x := by
      have h0 : HasFDerivAt (fun y ↦ matCLM (P t) (Φ y))
          ((matCLM (P t)).comp (fderiv ℝ Φ x)) x :=
        (matCLM (P t)).hasFDerivAt.comp x hΦ_diff0.hasFDerivAt
      simpa only [add_zero] using h0.fun_add (hasFDerivAt_const (s t) x)
    have hinner := hleft.inner ℝ hΦ_apply_diff
    refine hinner.congr_fderiv ?_
    ext u
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply]
    rw [real_inner_comm (fderiv ℝ Φ x w)]
  have hfd_eq := (hLHS_comp.congr_of_eventuallyEq (EventuallyEq.symm hev_slice)).unique hRHS_diff
  have hderiv_val :
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ (fun z ↦ quadValueFunction Φ P s r z.1 z.2) q (w, 0)) (x, t) (v, 0) =
      ⟪matCLM (P t) (Φ x) + s t, fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x v⟫_ℝ +
        ⟪matCLM (P t) (fderiv ℝ Φ x v), fderiv ℝ Φ x w⟫_ℝ := by
    have hv := DFunLike.congr_fun hfd_eq v
    have hinl_v : inlCLM v = (v, (0 : ℝ)) := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      InnerProductSpace.toDual_apply_apply, hinl_v] at hv
    rw [hV_apply_diff.fderiv, hΦ_apply_diff.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hv]
    congr 1
    exact real_inner_comm _ _
  have hterm1 : ⟪matCLM (P t) (fderiv ℝ Φ x v), fderiv ℝ Φ x w⟫_ℝ =
      ⟪matCLM ((jacobianMatrix Φ x)ᵀ * P t * jacobianMatrix Φ x) v, w⟫_ℝ := by
    rw [← matCLM_jacobianMatrix Φ x, matCLM_mul, matCLM_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hterm2 : ⟪matCLM (P t) (Φ x) + s t, fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x v⟫_ℝ =
      ⟪matCLM (∑ i : Fin d, ((matCLM (P t) (Φ x) + s t).ofLp i) •
        TauCeti.PDE.hessianMatrix (fun y ↦ (Φ y).ofLp i) x) v, w⟫_ℝ := by
    set c : EuclideanSpace ℝ (Fin d) := matCLM (P t) (Φ x) + s t
    have hcoord : ∀ i : Fin d,
        (fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x v).ofLp i =
          ⟪matCLM (TauCeti.PDE.hessianMatrix (fun y ↦ (Φ y).ofLp i) x) v, w⟫_ℝ := by
      intro i
      let gi : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (Φ y).ofLp i
      have hgi_c2 : ContDiffAt ℝ 2 gi x :=
        (coordProjCLM d i).contDiff.contDiffAt.comp x hΦ
      have hgi_diff1 : DifferentiableAt ℝ (fderiv ℝ gi) x :=
        (hgi_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hgi_apply : ∀ u : EuclideanSpace ℝ (Fin n),
          HasFDerivAt (fun y ↦ fderiv ℝ gi y u)
            ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ gi) x)) x := fun u ↦
        (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hgi_diff1.hasFDerivAt
      have hproj_lhs : HasFDerivAt (fun y ↦ (fderiv ℝ Φ y w).ofLp i)
          ((coordProjCLM d i).comp (fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x)) x :=
        (coordProjCLM d i).hasFDerivAt.comp x hΦ_apply_diff.differentiableAt.hasFDerivAt
      have hev_i : ∀ᶠ y in 𝓝 x, (fderiv ℝ Φ y w).ofLp i = fderiv ℝ gi y w := by
        filter_upwards [hΦ_ev_diff] with y hΦy
        have hc : HasFDerivAt gi ((coordProjCLM d i).comp (fderiv ℝ Φ y)) y :=
          (coordProjCLM d i).hasFDerivAt.comp y hΦy.hasFDerivAt
        rw [hc.fderiv]
        rfl
      have hfd_i :=
        DFunLike.congr_fun
          ((hproj_lhs.congr_of_eventuallyEq (EventuallyEq.symm hev_i)).unique (hgi_apply w)) v
      have hfderiv_i : (fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x v).ofLp i =
          fderiv ℝ (fun y ↦ fderiv ℝ gi y w) x v := by
        simpa only [ContinuousLinearMap.comp_apply, coordProjCLM_apply,
          (hgi_apply w).fderiv] using hfd_i
      have hlin_w : (fun y ↦ fderiv ℝ gi y w) =
          fun y ↦ ∑ a : Fin n, w.ofLp a • fderiv ℝ gi y (EuclideanSpace.single a 1) := by
        funext y
        conv_lhs => rw [vector_eq_sum_single w, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      have hsum_fderiv : HasFDerivAt (fun y ↦ fderiv ℝ gi y w)
          (∑ a : Fin n, w.ofLp a • fderiv ℝ (fun y ↦ fderiv ℝ gi y
            (EuclideanSpace.single a 1)) x) x := by
        rw [hlin_w]
        exact HasFDerivAt.fun_sum fun a _ ↦
          (hgi_apply (EuclideanSpace.single a 1)).differentiableAt.hasFDerivAt.const_smul
            (w.ofLp a)
      have hinner_exp :
          fderiv ℝ (fun y ↦ fderiv ℝ gi y w) x v =
            ∑ a : Fin n, ∑ b : Fin n,
              w.ofLp a * v.ofLp b * TauCeti.PDE.hessianMatrix gi x a b := by
        rw [hsum_fderiv.fderiv, sum_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_apply, smul_eq_mul]
        conv_lhs =>
          arg 2
          rw [vector_eq_sum_single v, map_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        have hsym := (TauCeti.PDE.hessianMatrix_isSymm hgi_c2).eq
        have hba : fderiv ℝ (fun y ↦ fderiv ℝ gi y (EuclideanSpace.single a 1)) x
            (EuclideanSpace.single b 1) = TauCeti.PDE.hessianMatrix gi x b a := by
          rw [(hgi_apply (EuclideanSpace.single a 1)).fderiv, TauCeti.PDE.hessianMatrix_apply]
          rfl
        have hab : TauCeti.PDE.hessianMatrix gi x b a = TauCeti.PDE.hessianMatrix gi x a b := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsym a) b
        rw [hba, hab]
        ring
      have hmat_exp : ⟪matCLM (TauCeti.PDE.hessianMatrix gi x) v, w⟫_ℝ =
          ∑ a : Fin n, ∑ b : Fin n,
            w.ofLp a * v.ofLp b * TauCeti.PDE.hessianMatrix gi x a b := by
        rw [inner_matCLM_left]
        simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hfderiv_i, hinner_exp, hmat_exp]
    have hlhs_sum : ⟪c, fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x v⟫_ℝ =
        ∑ i : Fin d, c.ofLp i * (fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x v).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct]
    have hrhs_sum : ⟪matCLM (∑ i : Fin d, c.ofLp i •
        TauCeti.PDE.hessianMatrix (fun y ↦ (Φ y).ofLp i) x) v, w⟫_ℝ =
        ∑ i : Fin d, c.ofLp i *
          ⟪matCLM (TauCeti.PDE.hessianMatrix (fun y ↦ (Φ y).ofLp i) x) v, w⟫_ℝ := by
      have hclm_sum : matCLM (∑ i : Fin d, c.ofLp i •
          TauCeti.PDE.hessianMatrix (fun y ↦ (Φ y).ofLp i) x) =
          ∑ i : Fin d, c.ofLp i •
            matCLM (TauCeti.PDE.hessianMatrix (fun y ↦ (Φ y).ofLp i) x) := by
        rw [matCLM_sum]
        simp only [matCLM_smul]
      rw [hclm_sum, sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, real_inner_smul_left]
    rw [hlhs_sum, hrhs_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
  rw [hderiv_val, add_comm, hterm1, hterm2, kbkHessian_def, matCLM_add,
    add_apply, inner_add_left]

end ExplicitHessian

private lemma tendsto_sum_finset {α ι : Type*} {L : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) L (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) L (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section KBKBoxAndLocalization

/-- **KBK Filter Box Theorem**: combining `quadValueFunction_isClassicalHJSol`,
`kbkHessian_eq_sndFDeriv`, and `hasDerivAt_mortensenEstimate_of_classicalHJ` gives the explicit
maximum-likelihood state-estimate ODE
`x̂'(t) = f(x̂ t) + Π_Φ(x̂ t, t)⁻¹ (J_h(x̂ t))ᵀ Q⁻¹ (y(t) - h(x̂ t))`. -/
theorem hasDerivAt_kbkFilter_of_exact {n p : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Lam R : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ}
    {xHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {dxHat : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ Ioo 0 T)
    (hspan : IsInEigenfunctionSpanOn Φ h Set.univ C)
    (heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ)
    (hΦ_unit : ∀ x : EuclideanSpace ℝ (Fin n), IsUnit (jacobianMatrix Φ x))
    (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    (hQ_symm : Q.IsSymm) (hQ_unit : IsUnit Q)
    (hP_symm : ∀ τ ∈ Icc 0 T, (P τ).IsSymm)
    (hsys : IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 T))
    (hxHat_deriv : HasDerivAt xHat dxHat t)
    (hΦ_c2 : ContDiffAt ℝ 2 Φ (xHat t))
    (hV_c2 : ContDiffAt ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ quadValueFunction Φ P s r q.1 q.2) (xHat t, t))
    (hf_diff : DifferentiableAt ℝ f (xHat t))
    (hcrit_nhds : ∀ᶠ τ in 𝓝 t, ∇ (fun z ↦ quadValueFunction Φ P s r z τ) (xHat τ) = 0)
    (hHMat_unit : IsUnit (kbkHessian Φ P s (xHat t) t)) :
    dxHat = f (xHat t) +
      matCLM (kbkHessian Φ P s (xHat t) t)⁻¹
        (matCLM (jacobianMatrix h (xHat t))ᵀ (matCLM Q⁻¹ (y t - h (xHat t)))) := by
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun z ↦ (heig z (mem_univ z)).1.continuousAt
  have hcl := quadValueFunction_isClassicalHJSol hspan heig hΦ_cont hΦ_unit
    hR_symm hR_unit hQ_symm hQ_unit hP_symm hsys
  have hh_eq : h = fun z ↦ matCLM C (Φ z) := funext fun z ↦ hspan z (mem_univ z)
  have hh_diff : DifferentiableAt ℝ h (xHat t) :=
    hh_eq ▸ (matCLM C).differentiableAt.comp (xHat t) (hΦ_c2.differentiableAt (by decide))
  have hM_cont : ContinuousAt (fun z ↦ (koopmanMetricR1 R Φ z)⁻¹) (xHat t) := by
    have hfd_cont : ContinuousAt (fderiv ℝ Φ) (xHat t) :=
      ((hΦ_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).continuousAt
    have hJ_entry : ∀ i j : Fin n,
        ContinuousAt (fun z ↦ jacobianMatrix Φ z i j) (xHat t) := fun i j ↦ by
      have happly : ContinuousAt (fun z ↦ (fderiv ℝ Φ z) (EuclideanSpace.single j 1)) (xHat t) :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace.single j 1)).continuous.continuousAt.comp hfd_cont
      exact (coordProjCLM n i).continuous.continuousAt.comp happly
    have hR1_fn : koopmanMetricR1 R Φ =
        fun z i j ↦ ∑ k : Fin n, (∑ l : Fin n, jacobianMatrix Φ z l i * R⁻¹ l k) *
          jacobianMatrix Φ z k j :=
      funext fun z ↦ by ext i j; simp [koopmanMetricR1_def, Matrix.mul_apply]
    have hR1_cont : ContinuousAt (koopmanMetricR1 R Φ) (xHat t) := by
      rw [hR1_fn]
      change ContinuousAt (fun z (i j : Fin n) ↦
          ∑ k : Fin n, (∑ l : Fin n, jacobianMatrix Φ z l i * R⁻¹ l k) *
            jacobianMatrix Φ z k j) (xHat t)
      rw [continuousAt_pi]
      intro i
      rw [continuousAt_pi]
      intro j
      exact tendsto_sum_finset Finset.univ fun k _ ↦
        (tendsto_sum_finset Finset.univ fun l _ ↦
          (hJ_entry l i).mul continuousAt_const).mul (hJ_entry k j)
    have hR1_unit : IsUnit (koopmanMetricR1 R Φ (xHat t)) := by
      have hJ := hΦ_unit (xHat t)
      have hJT : IsUnit (jacobianMatrix Φ (xHat t))ᵀ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
      rw [koopmanMetricR1_def]
      exact (hJT.mul (Matrix.isUnit_nonsing_inv_iff.mpr hR_unit)).mul hJ
    have hdet_ne : (koopmanMetricR1 R Φ (xHat t)).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hR1_unit).ne_zero
    have hdet_inv : ContinuousAt Ring.inverse (koopmanMetricR1 R Φ (xHat t)).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet_ne
    have hinv_at : ContinuousAt (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
        (koopmanMetricR1 R Φ (xHat t)) :=
      continuousAt_matrix_inv _ hdet_inv
    exact hinv_at.comp hR1_cont
  have hHJ_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 (xHat t, t),
      fderiv ℝ (quadValueFunction Φ P s r q.1) q.2 1 +
        hjHamiltonian f h (fun z ↦ (koopmanMetricR1 R Φ z)⁻¹) Q y q.1
          (∇ (fun z ↦ quadValueFunction Φ P s r z q.2) q.1) q.2 = 0 := by
    have hmem : (univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioo 0 T ∈ 𝓝 (xHat t, t) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩
    filter_upwards [hmem] with q hq
    have hq_Ioo : q.2 ∈ Ioo 0 T := hq.2
    obtain ⟨vt, gx, hvt, hgx, heq⟩ := hcl.2 q.1 q.2 ⟨hq_Ioo.1, hq_Ioo.2.le⟩
    have hvt' : HasDerivAt (quadValueFunction Φ P s r q.1) vt q.2 :=
      hvt.hasDerivAt (Icc_mem_nhds hq_Ioo.1 hq_Ioo.2)
    have hdt : fderiv ℝ (quadValueFunction Φ P s r q.1) q.2 1 = vt := hvt'.deriv
    have hdx : ∇ (fun z ↦ quadValueFunction Φ P s r z q.2) q.1 = gx := hgx.gradient
    rw [hdt, hdx, heq]
  exact hasDerivAt_mortensenEstimate_of_classicalHJ hQ_symm hQ_unit hxHat_deriv hV_c2
    hf_diff hh_diff hM_cont hHJ_nhds hcrit_nhds
    (fun v w ↦ kbkHessian_eq_sndFDeriv hΦ_c2 (hP_symm t (Ioo_subset_Icc_self ht)) hV_c2 v w)
    hHMat_unit

/-- Localized classical Hamilton–Jacobi solution predicate on an arbitrary spatial subdomain `Ω`
and time horizon `[0, T]`. -/
def IsClassicalHJSolOn {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ V q.1 q.2) (Ω ×ˢ Icc 0 T) ∧
  ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
    ∃ (vt : ℝ) (gx : EuclideanSpace ℝ (Fin n)),
      HasDerivWithinAt (V x) vt (Icc 0 T) t ∧
      HasGradientAt (fun y ↦ V y t) gx x ∧
      vt + H x gx t = 0

/-- Definitional unfolding of `IsClassicalHJSolOn`. -/
theorem isClassicalHJSolOn_def {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsClassicalHJSolOn H Ω T V =
      (ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ V q.1 q.2) (Ω ×ˢ Icc 0 T) ∧
       ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
         ∃ (vt : ℝ) (gx : EuclideanSpace ℝ (Fin n)),
           HasDerivWithinAt (V x) vt (Icc 0 T) t ∧
           HasGradientAt (fun y ↦ V y t) gx x ∧
           vt + H x gx t = 0) := rfl

/-- Characterization of `IsClassicalHJSolOn`. -/
@[simp, grind =]
theorem isClassicalHJSolOn_iff {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsClassicalHJSolOn H Ω T V ↔
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ V q.1 q.2) (Ω ×ˢ Icc 0 T) ∧
      ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
        ∃ (vt : ℝ) (gx : EuclideanSpace ℝ (Fin n)),
          HasDerivWithinAt (V x) vt (Icc 0 T) t ∧
          HasGradientAt (fun y ↦ V y t) gx x ∧
          vt + H x gx t = 0 := Iff.rfl

/-- Compatibility with the global predicate `IsClassicalHJSol` when `Ω = Set.univ`. -/
theorem isClassicalHJSolOn_univ_iff {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T : ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsClassicalHJSolOn H Set.univ T V ↔ IsClassicalHJSol H T V :=
  ⟨fun h ↦ ⟨h.1, fun x t ht ↦ h.2 x (mem_univ x) t ht⟩,
   fun h ↦ ⟨h.1, fun x _ t ht ↦ h.2 x t ht⟩⟩

/-- **Invariant-subdomain localization of Theorem 2 (`\label{theorem1}`, Remark 1)**: on any
subset `Ω ⊆ ℝⁿ` where `Φ` satisfies `IsInEigenfunctionSpanOn Φ h Ω C`,
`IsKoopmanPrincipalEigOn f Ω Lam Φ`, and `J_Φ(x)` is invertible on `Ω`, any solution `(P, s, r)`
of `IsKBKRiccatiSystemOn` makes `quadValueFunction Φ P s r` a localized classical HJ solution on
`Ω × [0, T]`. -/
theorem quadValueFunction_isClassicalHJSolOn {n p : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Lam R : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ}
    (hspan : IsInEigenfunctionSpanOn Φ h Ω C)
    (heig : IsKoopmanPrincipalEigOn f Ω Lam Φ)
    (hΦ_unit : ∀ x ∈ Ω, IsUnit (jacobianMatrix Φ x))
    (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    (hQ_symm : Q.IsSymm) (hQ_unit : IsUnit Q)
    (hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm)
    (hsys : IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 T)) :
    IsClassicalHJSolOn (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) Ω T
      (quadValueFunction Φ P s r) := by
  have hQinv_symm : Q⁻¹.IsSymm := by
    have _ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hQ_symm.eq]
  have hP_cont : ContinuousOn P (Icc 0 T) := hsys.1.continuousOn
  have hs_cont : ContinuousOn s (Icc 0 T) := fun t ht ↦ (hsys.2.1 t ht).continuousWithinAt
  have hr_cont : ContinuousOn r (Icc 0 T) := fun t ht ↦ (hsys.2.2 t ht).continuousWithinAt
  have hΦ_contOn : ContinuousOn Φ Ω := fun x hx ↦ (heig x hx).1.continuousAt.continuousWithinAt
  refine ⟨?_, fun x hx t ht ↦ ?_⟩
  · have hΦ1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ Φ q.1) (Ω ×ˢ Icc 0 T) :=
      hΦ_contOn.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)
    have hP2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ P q.2) (Ω ×ˢ Icc 0 T) :=
      hP_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
    have hs2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ s q.2) (Ω ×ˢ Icc 0 T) :=
      hs_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
    have hr2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ r q.2) (Ω ×ˢ Icc 0 T) :=
      hr_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
    have hq1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (1 / 2 : ℝ) * ⟪Φ q.1, matCLM (P q.2) (Φ q.1)⟫_ℝ) (Ω ×ˢ Icc 0 T) :=
      continuousOn_const.mul (hΦ1.inner ((continuous_matCLM.comp_continuousOn hP2).clm_apply hΦ1))
    have heq : (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ quadValueFunction Φ P s r q.1 q.2) =
        fun q ↦ (1 / 2 : ℝ) * ⟪Φ q.1, matCLM (P q.2) (Φ q.1)⟫_ℝ +
          ⟪s q.2, Φ q.1⟫_ℝ + r q.2 :=
      funext fun q ↦ quadValueFunction_def Φ P s r q.1 q.2
    rw [heq]
    exact (hq1.fun_add (hs2.inner hΦ1)).fun_add hr2
  · have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hPt := hP_symm t ht_Icc
    obtain ⟨hΦ_diff, heig_x⟩ := heig x hx
    have hPop := hsys.operator_hasDerivWithinAt_P ht_Icc
    have hsd := hsys.2.1 t ht_Icc
    have hrd := hsys.2.2 t ht_Icc
    let dtP : Matrix (Fin n) (Fin n) ℝ :=
      -Lamᵀ * P t - P t * Lam - P t * R * P t + Cᵀ * Q⁻¹ * C
    let dts : EuclideanSpace ℝ (Fin n) :=
      -(matCLM (Lamᵀ + P t * R) (s t)) - matCLM (Cᵀ * Q⁻¹) (y t)
    let dtr : ℝ :=
      -(1 / 2 : ℝ) * ⟪s t, matCLM R (s t)⟫_ℝ + (1 / 2 : ℝ) * ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ
    let vt : ℝ := (1 / 2 : ℝ) * ⟪Φ x, matCLM dtP (Φ x)⟫_ℝ + ⟪dts, Φ x⟫_ℝ + dtr
    let gx : EuclideanSpace ℝ (Fin n) :=
      matCLM (jacobianMatrix Φ x)ᵀ (matCLM (P t) (Φ x) + s t)
    refine ⟨vt, gx, ?_, hasGradientAt_quadValueFunction r hPt hΦ_diff, ?_⟩
    · have hclmP : HasDerivWithinAt (fun τ ↦ matCLM (P τ) (Φ x)) (matCLM dtP (Φ x))
          (Icc 0 T) t := by
        simpa only [map_zero, add_zero] using
          hPop.clm_apply (hasDerivWithinAt_const t (Icc 0 T) (Φ x))
      have hquad : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ⟪Φ x, matCLM (P τ) (Φ x)⟫_ℝ)
          ((1 / 2 : ℝ) * ⟪Φ x, matCLM dtP (Φ x)⟫_ℝ) (Icc 0 T) t := by
        simpa only [inner_zero_left, add_zero] using
          (HasDerivWithinAt.inner ℝ (hasDerivWithinAt_const t (Icc 0 T) (Φ x)) hclmP).const_mul
            (1 / 2 : ℝ)
      have hlin : HasDerivWithinAt (fun τ ↦ ⟪s τ, Φ x⟫_ℝ) ⟪dts, Φ x⟫_ℝ (Icc 0 T) t := by
        simpa only [inner_zero_right, zero_add] using
          HasDerivWithinAt.inner ℝ hsd (hasDerivWithinAt_const t (Icc 0 T) (Φ x))
      have heq : quadValueFunction Φ P s r x =
          fun τ ↦ (1 / 2 : ℝ) * ⟪Φ x, matCLM (P τ) (Φ x)⟫_ℝ + ⟪s τ, Φ x⟫_ℝ + r τ :=
        funext fun τ ↦ quadValueFunction_def Φ P s r x τ
      rw [heq]
      exact (hquad.fun_add hlin).fun_add hrd
    · set z := Φ x
      set Pz := matCLM (P t) z
      set w := Pz + s t
      have hP_adj : (matCLM (P t)).adjoint = matCLM (P t) := by
        rw [matCLM_adjoint, hPt.eq]
      have hR_adj : (matCLM R).adjoint = matCLM R := by
        rw [matCLM_adjoint, hR_symm.eq]
      have hQinv_adj : (matCLM Q⁻¹).adjoint = matCLM Q⁻¹ := by
        rw [matCLM_adjoint, hQinv_symm.eq]
      have hdrift : ⟪gx, f x⟫_ℝ = ⟪w, matCLM Lam z⟫_ℝ := by
        dsimp only [gx]
        rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_jacobianMatrix,
          heig_x]
      have hquad_term : ⟪gx, matCLM (koopmanMetricR1 R Φ x)⁻¹ gx⟫_ℝ = ⟪w, matCLM R w⟫_ℝ := by
        have hM : jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ * (jacobianMatrix Φ x)ᵀ = R :=
          jacobian_mul_koopmanMetricR1_inv_mul_transpose hR_unit (hΦ_unit x hx)
        calc ⟪gx, matCLM (koopmanMetricR1 R Φ x)⁻¹ gx⟫_ℝ
            = ⟪w, matCLM (jacobianMatrix Φ x)
                (matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix Φ x)ᵀ w))⟫_ℝ := by
                dsimp only [gx]
                rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint]
          _ = ⟪w, matCLM (jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ *
                (jacobianMatrix Φ x)ᵀ) w⟫_ℝ := by
                simp only [matCLM_mul, ContinuousLinearMap.comp_apply]
          _ = ⟪w, matCLM R w⟫_ℝ := by rw [hM]
      have hobs : h x = matCLM C z := hspan x hx
      have hsymm_Lam : ⟪z, matCLM (-Lamᵀ * P t - P t * Lam) z⟫_ℝ =
          -2 * ⟪Pz, matCLM Lam z⟫_ℝ := by
        have h1 : ⟪z, matCLM (-Lamᵀ * P t) z⟫_ℝ = -⟪Pz, matCLM Lam z⟫_ℝ := by
          rw [matCLM_mul, ContinuousLinearMap.comp_apply, matCLM_neg, neg_apply,
            inner_neg_right, ← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_right,
            real_inner_comm]
        have h2 : ⟪z, matCLM (P t * Lam) z⟫_ℝ = ⟪Pz, matCLM Lam z⟫_ℝ := by
          rw [matCLM_mul, ContinuousLinearMap.comp_apply, ← hP_adj,
            ContinuousLinearMap.adjoint_inner_right]
        rw [matCLM_sub, sub_apply, inner_sub_right, h1, h2]
        ring
      have hsymm_PRP : ⟪z, matCLM (P t * R * P t) z⟫_ℝ = ⟪Pz, matCLM R Pz⟫_ℝ := by
        rw [matCLM_mul, matCLM_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ← hP_adj, ContinuousLinearMap.adjoint_inner_right,
          hP_adj]
      have hsymm_R : ⟪s t, matCLM R Pz⟫_ℝ = ⟪Pz, matCLM R (s t)⟫_ℝ := by
        rw [real_inner_comm, ← hR_adj, ContinuousLinearMap.adjoint_inner_left, hR_adj]
      have hPRs : ⟪matCLM (P t * R) (s t), z⟫_ℝ = ⟪Pz, matCLM R (s t)⟫_ℝ := by
        rw [matCLM_mul, ContinuousLinearMap.comp_apply, ← hP_adj,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hLam_s : ⟪matCLM Lamᵀ (s t), z⟫_ℝ = ⟪s t, matCLM Lam z⟫_ℝ := by
        rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left]
      have hCQC : ⟪z, matCLM (Cᵀ * Q⁻¹ * C) z⟫_ℝ = ⟪matCLM C z, matCLM Q⁻¹ (matCLM C z)⟫_ℝ := by
        simp only [matCLM_mul, ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      have hCy : ⟪matCLM (Cᵀ * Q⁻¹) (y t), z⟫_ℝ = ⟪matCLM C z, matCLM Q⁻¹ (y t)⟫_ℝ := by
        rw [matCLM_mul, ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hyC : ⟪y t, matCLM Q⁻¹ (matCLM C z)⟫_ℝ = ⟪matCLM C z, matCLM Q⁻¹ (y t)⟫_ℝ := by
        rw [← hQinv_adj, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, hQinv_adj]
      have hdtP_val : ⟪z, matCLM dtP z⟫_ℝ =
          -2 * ⟪Pz, matCLM Lam z⟫_ℝ - ⟪Pz, matCLM R Pz⟫_ℝ +
            ⟪matCLM C z, matCLM Q⁻¹ (matCLM C z)⟫_ℝ := by
        have h1 : matCLM dtP = matCLM (-Lamᵀ * P t - P t * Lam) - matCLM (P t * R * P t) +
            matCLM (Cᵀ * Q⁻¹ * C) := by
          simp only [dtP, matCLM_add, matCLM_sub]
        rw [h1, add_apply, sub_apply, inner_add_right, inner_sub_right, hsymm_Lam, hsymm_PRP,
          hCQC]
      have hdts_val : ⟪dts, z⟫_ℝ =
          -⟪s t, matCLM Lam z⟫_ℝ - ⟪Pz, matCLM R (s t)⟫_ℝ - ⟪matCLM C z, matCLM Q⁻¹ (y t)⟫_ℝ := by
        simp only [dts, matCLM_add, add_apply, inner_sub_left, inner_neg_left, inner_add_left,
          hLam_s, hPRs, hCy]
        ring
      have hquad_exp : ⟪w, matCLM R w⟫_ℝ =
          ⟪Pz, matCLM R Pz⟫_ℝ + 2 * ⟪Pz, matCLM R (s t)⟫_ℝ + ⟪s t, matCLM R (s t)⟫_ℝ := by
        simp only [w, map_add, inner_add_left, inner_add_right, hsymm_R]
        ring
      have hobs_exp : ⟪y t - matCLM C z, matCLM Q⁻¹ (y t - matCLM C z)⟫_ℝ =
          ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ - 2 * ⟪matCLM C z, matCLM Q⁻¹ (y t)⟫_ℝ +
            ⟪matCLM C z, matCLM Q⁻¹ (matCLM C z)⟫_ℝ := by
        simp only [map_sub, inner_sub_left, inner_sub_right, hyC]
        ring
      have hdrift_exp : ⟪w, matCLM Lam z⟫_ℝ = ⟪Pz, matCLM Lam z⟫_ℝ + ⟪s t, matCLM Lam z⟫_ℝ := by
        simp only [w, inner_add_left]
      rw [hjHamiltonian_def, hdrift, hquad_term, hobs, hdrift_exp, hquad_exp, hobs_exp]
      dsimp only [vt]
      rw [hdtP_val, hdts_val]
      dsimp only [dtr]
      ring

end KBKBoxAndLocalization

section PosteriorAndLTIReduction

/-- Unnormalized KBK posterior density `pBar(x, t) = exp(-V_Φ(x, t))`. -/
noncomputable def kbkUnnormalizedDensity {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Real.exp (-quadValueFunction Φ P s r x t)

/-- Definitional unfolding of `kbkUnnormalizedDensity`. -/
theorem kbkUnnormalizedDensity_def {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ) :
    kbkUnnormalizedDensity Φ P s r =
      fun x t ↦ Real.exp (-quadValueFunction Φ P s r x t) := rfl

/-- Evaluation lemma for `kbkUnnormalizedDensity`. -/
@[simp, grind =]
theorem kbkUnnormalizedDensity_apply {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kbkUnnormalizedDensity Φ P s r x t = Real.exp (-quadValueFunction Φ P s r x t) := rfl

/-- Normalized KBK posterior density `p(x, t) = pBar(x, t) / ∫ z, pBar(z, t)`. -/
noncomputable def kbkPosteriorDensity {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  kbkUnnormalizedDensity Φ P s r x t /
    ∫ z : EuclideanSpace ℝ (Fin n), kbkUnnormalizedDensity Φ P s r z t

/-- Definitional unfolding of `kbkPosteriorDensity`. -/
theorem kbkPosteriorDensity_def {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ) :
    kbkPosteriorDensity Φ P s r =
      fun x t ↦ kbkUnnormalizedDensity Φ P s r x t /
        ∫ z : EuclideanSpace ℝ (Fin n), kbkUnnormalizedDensity Φ P s r z t := rfl

/-- Evaluation lemma for `kbkPosteriorDensity`. -/
@[simp, grind =]
theorem kbkPosteriorDensity_apply {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kbkPosteriorDensity Φ P s r x t =
      kbkUnnormalizedDensity Φ P s r x t /
        ∫ z : EuclideanSpace ℝ (Fin n), kbkUnnormalizedDensity Φ P s r z t := rfl

/-- Total mass of `kbkPosteriorDensity` equals `1` whenever the normalizing integral `Z` is
nonzero. -/
theorem integral_kbkPosteriorDensity_eq_one {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ) (t : ℝ)
    (hZ : ∫ z : EuclideanSpace ℝ (Fin n), kbkUnnormalizedDensity Φ P s r z t ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin n), kbkPosteriorDensity Φ P s r x t = 1 := by
  simp only [kbkPosteriorDensity_apply, MeasureTheory.integral_div]
  exact div_self hZ

/-- Maximizing `kbkUnnormalizedDensity Φ P s r · t` is equivalent to globally minimizing
`quadValueFunction Φ P s r · t`. -/
theorem isMAPEstimate_kbkUnnormalizedDensity_iff {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ) (t : ℝ) (xHat : EuclideanSpace ℝ (Fin n)) :
    IsMAPEstimate (fun x ↦ kbkUnnormalizedDensity Φ P s r x t) xHat ↔
      IsMinOn (fun x ↦ quadValueFunction Φ P s r x t) Set.univ xHat :=
  isMAPEstimate_exp_neg_iff (fun x ↦ quadValueFunction Φ P s r x t) xHat

/-- For any positive normalizing constant `0 < Z := ∫ z, kbkUnnormalizedDensity Φ P s r z t`,
maximizing `kbkPosteriorDensity Φ P s r · t` is equivalent to globally minimizing
`quadValueFunction Φ P s r · t`. -/
theorem isMAPEstimate_kbkPosteriorDensity_of_pos_iff {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ) (t : ℝ)
    (hZ : 0 < ∫ z : EuclideanSpace ℝ (Fin n), kbkUnnormalizedDensity Φ P s r z t)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsMAPEstimate (fun x ↦ kbkPosteriorDensity Φ P s r x t) xHat ↔
      IsMinOn (fun x ↦ quadValueFunction Φ P s r x t) Set.univ xHat := by
  rw [← isMAPEstimate_kbkUnnormalizedDensity_iff Φ P s r t xHat, isMAPEstimate_iff,
    isMAPEstimate_iff]
  refine forall_congr' fun x ↦ ?_
  simpa only [kbkPosteriorDensity_apply] using div_le_div_iff_of_pos_right hZ

/-- First-order criticality characterization for `quadValueFunction`: when `P t` is symmetric and
invertible, `Φ` is differentiable at `x`, and `matCLM (J_Φ x)ᵀ` is injective,
`∇_x V_Φ(x, t) = 0` iff `Φ(x) = -(P(t)⁻¹ s(t))`. -/
theorem gradient_quadValueFunction_eq_zero_iff {n d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin d)}
    (r : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hPt_symm : (P t).IsSymm) (hPt_unit : IsUnit (P t))
    (hΦ : DifferentiableAt ℝ Φ x)
    (hJ_inj : Function.Injective (matCLM (jacobianMatrix Φ x)ᵀ)) :
    ∇ (fun z ↦ quadValueFunction Φ P s r z t) x = 0 ↔
      Φ x = -(matCLM (P t)⁻¹ (s t)) := by
  rw [(hasGradientAt_quadValueFunction r hPt_symm hΦ).gradient]
  have hzero : matCLM (jacobianMatrix Φ x)ᵀ (matCLM (P t) (Φ x) + s t) = 0 ↔
      matCLM (P t) (Φ x) + s t = 0 := by
    constructor
    · intro h
      exact hJ_inj (by simpa only [map_zero] using h)
    · intro h
      rw [h, map_zero]
  rw [hzero, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    calc Φ x = matCLM (P t)⁻¹ (matCLM (P t) (Φ x)) := (matCLM_inv_apply_self hPt_unit (Φ x)).symm
      _ = matCLM (P t)⁻¹ (-s t) := congrArg (matCLM (P t)⁻¹) h
      _ = -(matCLM (P t)⁻¹ (s t)) := map_neg _ _
  · intro h
    calc matCLM (P t) (Φ x) = matCLM (P t) (-(matCLM (P t)⁻¹ (s t))) := congrArg (matCLM (P t)) h
      _ = -(matCLM (P t) (matCLM (P t)⁻¹ (s t))) := map_neg _ _
      _ = -s t := by rw [matCLM_apply_inv_self hPt_unit (s t)]

/-- Square specialization of `gradient_quadValueFunction_eq_zero_iff` using
`IsUnit (jacobianMatrix Φ x)`. -/
theorem gradient_quadValueFunction_eq_zero_iff_of_isUnit {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin n)}
    (r : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hPt_symm : (P t).IsSymm) (hPt_unit : IsUnit (P t))
    (hΦ : DifferentiableAt ℝ Φ x) (hJ : IsUnit (jacobianMatrix Φ x)) :
    ∇ (fun z ↦ quadValueFunction Φ P s r z t) x = 0 ↔
      Φ x = -(matCLM (P t)⁻¹ (s t)) := by
  have hJT : IsUnit (jacobianMatrix Φ x)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hinj : Function.Injective (matCLM (jacobianMatrix Φ x)ᵀ) := fun u v huv ↦ by
    have h := congrArg (matCLM ((jacobianMatrix Φ x)ᵀ)⁻¹) huv
    simpa only [matCLM_inv_apply_self hJT] using h
  exact gradient_quadValueFunction_eq_zero_iff r hPt_symm hPt_unit hΦ hinj

/-- When `(P t).PosDef`, any point with `Φ xHat = -(P(t)⁻¹ s(t))` is a global minimizer of
`quadValueFunction Φ P s r · t`. -/
theorem isMinOn_quadValueFunction_of_posDef {n d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin d)}
    (r : ℝ → ℝ) {t : ℝ} (hPt : (P t).PosDef)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : Φ xHat = -(matCLM (P t)⁻¹ (s t))) :
    IsMinOn (fun z ↦ quadValueFunction Φ P s r z t) Set.univ xHat := by
  have hPt_symm : (P t).IsSymm := Matrix.isHermitian_iff_isSymm.mp hPt.isHermitian
  have hadj : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪u, matCLM (P t) v⟫_ℝ = ⟪v, matCLM (P t) u⟫_ℝ := fun u v ↦ by
    conv_lhs => rw [← hPt_symm.eq, ← matCLM_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hadj_left : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪matCLM (P t) u, v⟫_ℝ = ⟪u, matCLM (P t) v⟫_ℝ := fun u v ↦ by
    rw [real_inner_comm, hadj v u]
  let zStar : EuclideanSpace ℝ (Fin d) := -(matCLM (P t)⁻¹ (s t))
  have hs_eq : s t = -(matCLM (P t) zStar) := by
    dsimp only [zStar]
    rw [map_neg, neg_neg, matCLM_apply_inv_self hPt.isUnit]
  have hident : ∀ z : EuclideanSpace ℝ (Fin n),
      quadValueFunction Φ P s r z t =
        (1 / 2 : ℝ) * ⟪Φ z - zStar, matCLM (P t) (Φ z - zStar)⟫_ℝ +
          (r t - (1 / 2 : ℝ) * ⟪zStar, matCLM (P t) zStar⟫_ℝ) := fun z ↦ by
    rw [quadValueFunction_def, hs_eq]
    simp only [map_sub, inner_sub_left, inner_sub_right, inner_neg_left, hadj (Φ z) zStar,
      hadj_left zStar (Φ z)]
    ring
  rw [isMinOn_univ_iff]
  intro z
  rw [hident z, hident xHat, hxHat, sub_self, map_zero, inner_zero_right, mul_zero, zero_add]
  have hnn : 0 ≤ ⟪Φ z - zStar, matCLM (P t) (Φ z - zStar)⟫_ℝ := by
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real, ContinuousLinearMap.reApplyInnerSelf_apply] using
      (posSemidef_iff_isPositive_matCLM.mp hPt.posSemidef).re_inner_nonneg_left (Φ z - zStar)
  linarith

private lemma hasDerivWithinAt_pi_fn {ι : Type*} {E' : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    {φ : ℝ → ∀ i, E' i} {φ' : ∀ i, E' i} {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt φ φ' s x ↔ ∀ i, HasDerivWithinAt (fun t ↦ φ t i) (φ' i) s x :=
  hasFDerivAtFilter_pi'

private lemma hasDerivWithinAt_matrix_iff {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {dA : Matrix (Fin m) (Fin n) ℝ}
    {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt A dA I t ↔
      ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (dA i j) I t := by
  change HasDerivWithinAt (fun τ (i : Fin m) (j : Fin n) ↦ A τ i j)
      (fun i j ↦ dA i j) I t ↔ _
  simp only [hasDerivWithinAt_pi_fn]

private lemma hasDerivWithinAt_matrix_congr {m n : ℕ}
    {f : ℝ → Matrix (Fin m) (Fin n) ℝ} {f'₁ f'₂ : Matrix (Fin m) (Fin n) ℝ}
    {I : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f'₁ I t) (heq : f'₁ = f'₂) :
    HasDerivWithinAt f f'₂ I t :=
  heq ▸ hf

private lemma hasDerivWithinAt_matrix_inv {d : ℕ}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} {I : Set ℝ} {t : ℝ} {dP : Matrix (Fin d) (Fin d) ℝ}
    (hP : HasDerivWithinAt P dP I t)
    (hunit : ∀ τ ∈ I, IsUnit (P τ)) (ht : t ∈ I) :
    HasDerivWithinAt (fun τ ↦ (P τ)⁻¹) (-(P t)⁻¹ * dP * (P t)⁻¹) I t := by
  have hP_entry : ∀ i j : Fin d, HasDerivWithinAt (fun τ ↦ P τ i j) (dP i j) I t :=
    hasDerivWithinAt_matrix_iff.mp hP
  have hP_cont : ContinuousWithinAt P I t := by
    change ContinuousWithinAt (fun τ (i j : Fin d) ↦ P τ i j) I t
    rw [continuousWithinAt_pi]
    intro i
    rw [continuousWithinAt_pi]
    intro j
    exact (hP_entry i j).continuousWithinAt
  have hdet_ne : (P t).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (hunit t ht)).ne_zero
  have hdet_inv : ContinuousAt Ring.inverse (P t).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet_ne
  have hinv_cont : ContinuousWithinAt (fun τ ↦ (P τ)⁻¹) I t :=
    (continuousAt_matrix_inv _ hdet_inv).continuousWithinAt.comp hP_cont (Set.mapsTo_univ _ _)
  have hinv_entry : ∀ i j : Fin d, ContinuousWithinAt (fun τ ↦ (P τ)⁻¹ i j) I t := by
    change ContinuousWithinAt (fun τ (i j : Fin d) ↦ (P τ)⁻¹ i j) I t at hinv_cont
    intro i j
    exact (continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hinv_cont i) j)
  rw [hasDerivWithinAt_matrix_iff]
  intro i j
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have htend_sum : Tendsto
      (fun τ ↦ ∑ a : Fin d, ∑ b : Fin d,
        -((P τ)⁻¹ i a) * slope (fun u ↦ P u a b) t τ * (P t)⁻¹ b j)
      (𝓝[I \ {t}] t)
      (𝓝 (∑ a : Fin d, ∑ b : Fin d, -((P t)⁻¹ i a) * dP a b * (P t)⁻¹ b j)) := by
    refine tendsto_sum_finset Finset.univ fun a _ ↦
      tendsto_sum_finset Finset.univ fun b _ ↦ ?_
    have ha : Tendsto (fun τ ↦ -((P τ)⁻¹ i a)) (𝓝[I \ {t}] t) (𝓝 (-((P t)⁻¹ i a))) :=
      ((hinv_entry i a).mono Set.sdiff_subset).tendsto.neg
    have hb : Tendsto (slope (fun u ↦ P u a b) t) (𝓝[I \ {t}] t) (𝓝 (dP a b)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp (hP_entry a b)
    exact (ha.mul hb).mul_const ((P t)⁻¹ b j)
  have hsum_eq :
      (∑ a : Fin d, ∑ b : Fin d, -((P t)⁻¹ i a) * dP a b * (P t)⁻¹ b j) =
        (-(P t)⁻¹ * dP * (P t)⁻¹) i j := by
    simp only [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum_eq] at htend_sum
  refine htend_sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ ⟨hτI, _⟩
  have hdτ : IsUnit (P τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit τ hτI)
  have hdt : IsUnit (P t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit t ht)
  have halg : (P τ)⁻¹ - (P t)⁻¹ = -((P τ)⁻¹ * (P τ - P t) * (P t)⁻¹) := by
    calc (P τ)⁻¹ - (P t)⁻¹
        = (P τ)⁻¹ * (P t) * (P t)⁻¹ - (P τ)⁻¹ * (P τ) * (P t)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdt, Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hdτ, Matrix.one_mul]
      _ = -((P τ)⁻¹ * (P τ - P t) * (P t)⁻¹) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
            abel
  have hentry : (P τ)⁻¹ i j - (P t)⁻¹ i j =
      ∑ a : Fin d, ∑ b : Fin d, -((P τ)⁻¹ i a) * (P τ a b - P t a b) * (P t)⁻¹ b j := by
    have h0 : (P τ)⁻¹ i j - (P t)⁻¹ i j = (-((P τ)⁻¹ * (P τ - P t) * (P t)⁻¹)) i j := by
      simpa only [Matrix.sub_apply] using congrFun (congrFun halg i) j
    rw [h0]
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [neg_mul, Finset.sum_neg_distrib]
  simp only [slope_def_field, hentry, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma hasDerivWithinAt_matCLM {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {dA : Matrix (Fin m) (Fin n) ℝ}
    {I : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A dA I t) :
    HasDerivWithinAt (fun τ ↦ matCLM (A τ)) (matCLM dA) I t := by
  have hA_entry : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (dA i j) I t :=
    hasDerivWithinAt_matrix_iff.mp hA
  have hdecomp : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      matCLM M = ∑ i : Fin m, ∑ j : Fin n, M i j • matCLM (Matrix.single i j (1 : ℝ)) := by
    intro M
    have hM : M = ∑ i : Fin m, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hb
          exact absurd (Finset.mem_univ b) hb
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hi]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    conv_lhs => rw [hM]
    simp only [matCLM_sum, matCLM_smul]
  have heq : (fun τ ↦ matCLM (A τ)) =
      fun τ ↦ ∑ i : Fin m, ∑ j : Fin n, A τ i j • matCLM (Matrix.single i j (1 : ℝ)) :=
    funext fun τ ↦ hdecomp (A τ)
  rw [heq, hdecomp dA]
  exact HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
    (hA_entry i j).smul_const (matCLM (Matrix.single i j (1 : ℝ)))

/-- **LTI KBK reduction in transformed coordinates (`Φ`)**: if `(P, s, r)` solves the KBK Riccati
system `IsKBKRiccatiSystemOn Lam RPhi Q CPhi y P s r (Icc 0 T)` and `P(t)` is invertible on
`[0, T]`, then `SPhi(t) := P(t)⁻¹` and `zHat(t) := -P(t)⁻¹ s(t)` solve the Kalman–Bucy filter
equations `IsKalmanBucyFilterOn Lam CPhi RPhi Q y SPhi zHat (Icc 0 T)`. -/
theorem ltiKBK_to_kalmanBucy_transformed {d p : ℕ} {T : ℝ}
    {Lam RPhi : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {CPhi : Matrix (Fin p) (Fin d) ℝ} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} {s : ℝ → EuclideanSpace ℝ (Fin d)} {r : ℝ → ℝ}
    (hsys : IsKBKRiccatiSystemOn Lam RPhi Q CPhi y P s r (Icc 0 T))
    (hP_unit : ∀ t ∈ Icc 0 T, IsUnit (P t)) :
    IsKalmanBucyFilterOn Lam CPhi RPhi Q y
      (fun t ↦ (P t)⁻¹) (fun t ↦ -(matCLM (P t)⁻¹ (s t))) (Icc 0 T) := by
  have hS_ric : IsMatrixRiccatiSolOn (fun _ ↦ Lam) (fun _ ↦ RPhi)
      (fun _ ↦ CPhiᵀ * Q⁻¹ * CPhi) (fun t ↦ (P t)⁻¹) (Icc 0 T) := by
    rw [isMatrixRiccatiSolOn_iff]
    intro t ht
    have hPt_deriv := hsys.1 t ht
    have hinv_deriv := hasDerivWithinAt_matrix_inv hPt_deriv hP_unit ht
    have hdt : IsUnit (P t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hP_unit t ht)
    refine hasDerivWithinAt_matrix_congr hinv_deriv ?_
    have hnegT : (-Lamᵀ)ᵀ = -Lam := by ext i j; simp
    have h1 : (P t)⁻¹ * (-Lamᵀ * P t) * (P t)⁻¹ = -((P t)⁻¹ * Lamᵀ) := by
      calc (P t)⁻¹ * (-Lamᵀ * P t) * (P t)⁻¹
          = -((P t)⁻¹ * Lamᵀ * (P t * (P t)⁻¹)) := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = -((P t)⁻¹ * Lamᵀ) := by rw [Matrix.mul_nonsing_inv _ hdt, Matrix.mul_one]
    have h2 : (P t)⁻¹ * (P t * (-Lamᵀ)ᵀ) * (P t)⁻¹ = -(Lam * (P t)⁻¹) := by
      rw [hnegT]
      calc (P t)⁻¹ * (P t * (-Lam)) * (P t)⁻¹
          = -(((P t)⁻¹ * P t) * Lam * (P t)⁻¹) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Lam * (P t)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdt, Matrix.one_mul]
    have h3 : (P t)⁻¹ * (P t * RPhi * P t) * (P t)⁻¹ = RPhi := by
      calc (P t)⁻¹ * (P t * RPhi * P t) * (P t)⁻¹
          = ((P t)⁻¹ * P t) * RPhi * (P t * (P t)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = RPhi := by
            rw [Matrix.nonsing_inv_mul _ hdt, Matrix.mul_nonsing_inv _ hdt,
              Matrix.one_mul, Matrix.mul_one]
    calc -(P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi + -Lamᵀ * P t + P t * (-Lamᵀ)ᵀ - P t * RPhi * P t) *
          (P t)⁻¹
        = -((P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹) -
            (P t)⁻¹ * (-Lamᵀ * P t) * (P t)⁻¹ -
            (P t)⁻¹ * (P t * (-Lamᵀ)ᵀ) * (P t)⁻¹ +
            (P t)⁻¹ * (P t * RPhi * P t) * (P t)⁻¹ := by
            simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
              Matrix.sub_mul]
            abel
      _ = RPhi + Lam * (P t)⁻¹ + (P t)⁻¹ * Lamᵀ -
            (P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹ := by
            rw [h1, h2, h3]
            abel
  refine isKalmanBucyFilterOn_iff.mpr ⟨hS_ric, fun t ht ↦ ?_⟩
  have hS_deriv : HasDerivWithinAt (fun τ ↦ matCLM (P τ)⁻¹)
      (matCLM (RPhi + Lam * (P t)⁻¹ + (P t)⁻¹ * Lamᵀ -
        (P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹)) (Icc 0 T) t :=
    hasDerivWithinAt_matCLM (hS_ric t ht)
  have hs_deriv := hsys.2.1 t ht
  have hprod : HasDerivWithinAt (fun τ ↦ matCLM (P τ)⁻¹ (s τ))
      (matCLM (RPhi + Lam * (P t)⁻¹ + (P t)⁻¹ * Lamᵀ -
        (P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹) (s t) +
        matCLM (P t)⁻¹ (-(matCLM (Lamᵀ + P t * RPhi) (s t)) -
          matCLM (CPhiᵀ * Q⁻¹) (y t))) (Icc 0 T) t :=
    hS_deriv.clm_apply hs_deriv
  refine hprod.neg.congr_deriv ?_
  rw [kalmanBucyGain_def]
  simp only [matCLM_add, matCLM_sub, matCLM_mul, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_neg]
  rw [matCLM_inv_apply_self (hP_unit t ht)]
  abel

/-- Positive-definite variant of `ltiKBK_to_kalmanBucy_transformed`, also returning strict
positive definiteness of `SPhi(t) = P(t)⁻¹` on `[0, T]`. -/
theorem ltiKBK_to_kalmanBucy_transformed_of_posDef {d p : ℕ} {T : ℝ}
    {Lam RPhi : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {CPhi : Matrix (Fin p) (Fin d) ℝ} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} {s : ℝ → EuclideanSpace ℝ (Fin d)} {r : ℝ → ℝ}
    (hsys : IsKBKRiccatiSystemOn Lam RPhi Q CPhi y P s r (Icc 0 T))
    (hP_pd : ∀ t ∈ Icc 0 T, (P t).PosDef) :
    IsKalmanBucyFilterOn Lam CPhi RPhi Q y
      (fun t ↦ (P t)⁻¹) (fun t ↦ -(matCLM (P t)⁻¹ (s t))) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ((P t)⁻¹).PosDef) :=
  ⟨ltiKBK_to_kalmanBucy_transformed hsys fun t ht ↦ (hP_pd t ht).isUnit,
   fun t ht ↦ (hP_pd t ht).inv⟩

/-- **LTI KBK reduction to original state coordinates**: under the eigenfunction change of
coordinates `Φ(x) = Wᵀ x` with `IsUnit W`, `Wᵀ * A = Lam * Wᵀ`, `C = CPhi * Wᵀ`, and
`RPhi = Wᵀ * R * W`, `S(t) := (Wᵀ)⁻¹ P(t)⁻¹ W⁻¹` and `xHat(t) := (Wᵀ)⁻¹ (-P(t)⁻¹ s(t))` solve
the original-state Kalman–Bucy filter `IsKalmanBucyFilterOn A C R Q y S xHat (Icc 0 T)`. -/
theorem ltiKBK_to_kalmanBucy_state {n p : ℕ} {T : ℝ}
    {A R : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {W Lam RPhi : Matrix (Fin n) (Fin n) ℝ}
    {CPhi : Matrix (Fin p) (Fin n) ℝ} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (hsys : IsKBKRiccatiSystemOn Lam RPhi Q CPhi y P s r (Icc 0 T))
    (hP_unit : ∀ t ∈ Icc 0 T, IsUnit (P t))
    (hW : IsUnit W) (hWA : Wᵀ * A = Lam * Wᵀ)
    (hC : C = CPhi * Wᵀ) (hR : RPhi = Wᵀ * R * W) :
    IsKalmanBucyFilterOn A C R Q y
      (fun t ↦ (Wᵀ)⁻¹ * (P t)⁻¹ * W⁻¹)
      (fun t ↦ matCLM (Wᵀ)⁻¹ (-(matCLM (P t)⁻¹ (s t)))) (Icc 0 T) := by
  have hkb := ltiKBK_to_kalmanBucy_transformed hsys hP_unit
  set U : Matrix (Fin n) (Fin n) ℝ := (Wᵀ)⁻¹
  have hdW : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hdWT : IsUnit Wᵀ.det := by simpa [Matrix.det_transpose] using hdW
  have hAU : A * U = U * Lam := by
    calc A * U = (U * Wᵀ) * A * U := by rw [Matrix.nonsing_inv_mul _ hdWT, Matrix.one_mul]
      _ = U * (Wᵀ * A) * U := by simp only [Matrix.mul_assoc]
      _ = U * (Lam * Wᵀ) * U := by rw [hWA]
      _ = U * Lam * (Wᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = U * Lam := by rw [Matrix.mul_nonsing_inv _ hdWT, Matrix.mul_one]
  have hAT : Lamᵀ * W⁻¹ = W⁻¹ * Aᵀ := by
    have ht := congrArg Matrix.transpose hAU
    simp only [Matrix.transpose_mul, U, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose] at ht
    exact ht.symm
  have hR_eq : U * RPhi * W⁻¹ = R := by
    rw [hR]
    calc U * (Wᵀ * R * W) * W⁻¹
        = (U * Wᵀ) * R * (W * W⁻¹) := by simp only [Matrix.mul_assoc]
      _ = R := by
          rw [Matrix.nonsing_inv_mul _ hdWT, Matrix.mul_nonsing_inv _ hdW,
            Matrix.one_mul, Matrix.mul_one]
  have hCT : CPhiᵀ = W⁻¹ * Cᵀ := by
    have ht := congrArg Matrix.transpose hC
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at ht
    calc CPhiᵀ = (W⁻¹ * W) * CPhiᵀ := by rw [Matrix.nonsing_inv_mul _ hdW, Matrix.one_mul]
      _ = W⁻¹ * (W * CPhiᵀ) := by rw [Matrix.mul_assoc]
      _ = W⁻¹ * Cᵀ := by rw [← ht]
  have hCU : CPhi = C * U := by
    rw [hC, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdWT, Matrix.mul_one]
  have hS_ric : IsMatrixRiccatiSolOn (fun _ ↦ A) (fun _ ↦ R) (fun _ ↦ Cᵀ * Q⁻¹ * C)
      (fun t ↦ U * (P t)⁻¹ * W⁻¹) (Icc 0 T) := by
    rw [isMatrixRiccatiSolOn_iff]
    intro t ht
    have hSPhi_deriv := hkb.1 t ht
    have hSPhi_entry : ∀ a b : Fin n,
        HasDerivWithinAt (fun τ ↦ (P τ)⁻¹ a b)
          ((RPhi + Lam * (P t)⁻¹ + (P t)⁻¹ * Lamᵀ -
            (P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹) a b) (Icc 0 T) t :=
      hasDerivWithinAt_matrix_iff.mp hSPhi_deriv
    have hS_conj : HasDerivWithinAt (fun τ ↦ U * (P τ)⁻¹ * W⁻¹)
        (U * (RPhi + Lam * (P t)⁻¹ + (P t)⁻¹ * Lamᵀ -
          (P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹) * W⁻¹) (Icc 0 T) t := by
      rw [hasDerivWithinAt_matrix_iff]
      intro i j
      have hlhs : (fun τ ↦ (U * (P τ)⁻¹ * W⁻¹) i j) =
          fun τ ↦ ∑ a : Fin n, ∑ b : Fin n, U i a * (P τ)⁻¹ a b * W⁻¹ b j := by
        funext τ
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hrhs : (U * (RPhi + Lam * (P t)⁻¹ + (P t)⁻¹ * Lamᵀ -
          (P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹) * W⁻¹) i j =
          ∑ a : Fin n, ∑ b : Fin n,
            U i a * (RPhi + Lam * (P t)⁻¹ + (P t)⁻¹ * Lamᵀ -
              (P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹) a b * W⁻¹ b j := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hlhs, hrhs]
      exact HasDerivWithinAt.fun_sum fun a _ ↦ HasDerivWithinAt.fun_sum fun b _ ↦
        ((hSPhi_entry a b).const_mul (U i a)).mul_const (W⁻¹ b j)
    refine hasDerivWithinAt_matrix_congr hS_conj ?_
    calc U * (RPhi + Lam * (P t)⁻¹ + (P t)⁻¹ * Lamᵀ -
          (P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹) * W⁻¹
        = (U * RPhi * W⁻¹) + (U * Lam) * (P t)⁻¹ * W⁻¹ +
            U * (P t)⁻¹ * (Lamᵀ * W⁻¹) -
            (U * (P t)⁻¹ * (CPhiᵀ * Q⁻¹ * CPhi) * (P t)⁻¹ * W⁻¹) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc]
      _ = R + (A * U) * (P t)⁻¹ * W⁻¹ + U * (P t)⁻¹ * (W⁻¹ * Aᵀ) -
            (U * (P t)⁻¹ * (W⁻¹ * Cᵀ * Q⁻¹ * (C * U)) * (P t)⁻¹ * W⁻¹) := by
            rw [hR_eq, hAU, hAT, hCT, hCU]
      _ = R + A * (U * (P t)⁻¹ * W⁻¹) + (U * (P t)⁻¹ * W⁻¹) * Aᵀ -
            (U * (P t)⁻¹ * W⁻¹) * (Cᵀ * Q⁻¹ * C) * (U * (P t)⁻¹ * W⁻¹) := by
            simp only [Matrix.mul_assoc]
  refine isKalmanBucyFilterOn_iff.mpr ⟨hS_ric, fun t ht ↦ ?_⟩
  have hzx := (matCLM U).hasFDerivAt.comp_hasDerivWithinAt t (hkb.2 t ht)
  refine hzx.congr_deriv ?_
  dsimp only
  rw [kalmanBucyGain_def, kalmanBucyGain_def]
  have h1 : matCLM (U * Lam) (-(matCLM (P t)⁻¹ (s t))) =
      matCLM A (matCLM U (-(matCLM (P t)⁻¹ (s t)))) := by
    rw [← hAU, matCLM_mul, ContinuousLinearMap.comp_apply]
  have h2 : matCLM U (matCLM ((P t)⁻¹ * CPhiᵀ * Q⁻¹)
      (y t - matCLM CPhi (-(matCLM (P t)⁻¹ (s t))))) =
      matCLM (U * (P t)⁻¹ * W⁻¹ * Cᵀ * Q⁻¹)
        (y t - matCLM C (matCLM U (-(matCLM (P t)⁻¹ (s t))))) := by
    have hobs : matCLM CPhi (-(matCLM (P t)⁻¹ (s t))) =
        matCLM C (matCLM U (-(matCLM (P t)⁻¹ (s t)))) := by
      rw [hCU, matCLM_mul, ContinuousLinearMap.comp_apply]
    rw [hobs, ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hCT]
    simp only [Matrix.mul_assoc]
  calc matCLM U (matCLM Lam (-(matCLM (P t)⁻¹ (s t))) +
        matCLM ((P t)⁻¹ * CPhiᵀ * Q⁻¹) (y t - matCLM CPhi (-(matCLM (P t)⁻¹ (s t)))))
      = matCLM (U * Lam) (-(matCLM (P t)⁻¹ (s t))) +
        matCLM U (matCLM ((P t)⁻¹ * CPhiᵀ * Q⁻¹)
          (y t - matCLM CPhi (-(matCLM (P t)⁻¹ (s t))))) := by
          rw [map_add, ← ContinuousLinearMap.comp_apply, ← matCLM_mul]
    _ = matCLM A (matCLM U (-(matCLM (P t)⁻¹ (s t)))) +
        matCLM (U * (P t)⁻¹ * W⁻¹ * Cᵀ * Q⁻¹)
          (y t - matCLM C (matCLM U (-(matCLM (P t)⁻¹ (s t))))) := by
          rw [h1, h2]

end PosteriorAndLTIReduction

end Papers.arxiv_2606_30487
