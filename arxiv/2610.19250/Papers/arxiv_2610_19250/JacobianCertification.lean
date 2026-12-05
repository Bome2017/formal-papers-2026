module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19250.ErrorCertificate

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Offline Block-Jacobian Certification, Spectral Logarithmic Norms, and Covering Envelopes

Formalizes the offline block-Jacobian / logarithmic-norm construction and covering-margin
envelopes of Section III-B (`lines 172--200`, `lines 259--273`, Footnote `\label{fn:cover}`) of
Luis Pabon, Johannes Köhler, Revant Kasichainula, and Marco Pavone, *Full-Order Safety for
Nonlinear Reduced-Order MPC* (`arXiv:2610.19250v1`):

1. **Offline Block-Jacobian and Kernel-Restricted Bounds** (lines 259–272): exact error-drift
   block Jacobians `fderiv_tangentialDrift_ePar`, `fderiv_tangentialDrift_ePerp`,
   `fderiv_tangentialDrift_ePerp_ker`, `fderiv_transverseDrift_ePerp`,
   `fderiv_transverseDrift_ePar`, `fderiv_transverseDrift_ePar_of_contDiffAt`,
   `fderiv_transverseDrift_ePar_of_linear`, oblique kernel restriction `obliqueProjToKer`,
   `transverseDriftOnKer`, and `fderiv_transverseDriftOnKer_ePerp`, plus certification of
   `SatisfiesErrorBoundsAt` directly from the four block Jacobians on $\ker P$
   (`satisfiesErrorBoundsAt_of_blockJacobian_ker_logNorm`), from general kernel derivatives
   (`satisfiesErrorBoundsAt_of_fderiv_ker_logNorm`), on ambient space
   (`satisfiesErrorBoundsAt_of_fderiv_logNorm`), and smooth/compact bound existence on $\ker P$
   (`exists_errorBoundsOn_of_smooth`).
2. **Euclidean Spectral Logarithmic Norm Formula** (line 271): linear-isometry invariance
   `logNorm_conj_linearIsometryEquiv` and spectral equivalence $\mu_2(A) = \lambda_{\max}((A +
   A^\top)/2)$ on `EuclideanSpace ℝ n` (`logNorm_euclidean_eq_half_maxEigenvalue`) and via any
   finite orthonormal basis (`logNorm_orthonormalBasis_eq_half_maxEigenvalue`).
3. **Sampled Covering-Margin Envelopes** (Footnote 2 `\label{fn:cover}`):
   `covering_envelope_of_lipschitz` and `covering_const_envelope_of_lipschitz`.

## Main declarations

* `Papers.arxiv_2610_19250.fderiv_tangentialDrift_ePar`,
  `Papers.arxiv_2610_19250.fderiv_tangentialDrift_ePerp`,
  `Papers.arxiv_2610_19250.fderiv_tangentialDrift_ePerp_ker`,
  `Papers.arxiv_2610_19250.fderiv_transverseDrift_ePerp`,
  `Papers.arxiv_2610_19250.fderiv_transverseDrift_ePar`,
  `Papers.arxiv_2610_19250.fderiv_transverseDrift_ePar_of_contDiffAt`,
  `Papers.arxiv_2610_19250.fderiv_transverseDrift_ePar_of_linear`,
  `Papers.arxiv_2610_19250.obliqueProjToKer`,
  `Papers.arxiv_2610_19250.transverseDriftOnKer`,
  `Papers.arxiv_2610_19250.fderiv_transverseDriftOnKer_ePerp`,
  `Papers.arxiv_2610_19250.satisfiesErrorBoundsAt_of_blockJacobian_ker_logNorm`,
  `Papers.arxiv_2610_19250.satisfiesErrorBoundsAt_of_fderiv_ker_logNorm`,
  `Papers.arxiv_2610_19250.satisfiesErrorBoundsAt_of_fderiv_logNorm`,
  `Papers.arxiv_2610_19250.exists_errorBoundsOn_of_smooth`.
* `Papers.arxiv_2610_19250.logNorm_conj_linearIsometryEquiv`,
  `Papers.arxiv_2610_19250.logNorm_euclidean_eq_half_maxEigenvalue`,
  `Papers.arxiv_2610_19250.logNorm_orthonormalBasis_eq_half_maxEigenvalue`.
* `Papers.arxiv_2610_19250.covering_envelope_of_lipschitz`,
  `Papers.arxiv_2610_19250.covering_const_envelope_of_lipschitz`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section III-B
  `\label{sec:core_cert}` (lines 172--200, lines 259--273, Footnote 2 `\label{fn:cover}`).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_19250
open Matrix Set
open scoped InnerProductSpace

/-! ### 4. Offline Construction via Block Jacobians and Logarithmic Norms (lines 259–272) -/
section OfflineConstruction

variable {X Z U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma hasFDerivAt_const_add_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c x : E) : HasFDerivAt (fun x' ↦ c + x') (ContinuousLinearMap.id ℝ E) x := by
  rw [← zero_add (ContinuousLinearMap.id ℝ E)]
  exact (hasFDerivAt_const c x).add (hasFDerivAt_id x)

omit [NormedSpace ℝ Z] in
private lemma hasFDerivAt_F_add_ePerp (Φ : Z → X) (F : X → U → X) (z : Z) (u : U)
    (ePar : Z) (ePerp : X) (hF : DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)) :
    HasFDerivAt (fun ePerp' ↦ F (Φ (z + ePar) + ePerp') u)
      (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)) ePerp := by
  rw [← (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)).comp_id]
  exact HasFDerivAt.comp (g := fun x ↦ F x u) ePerp hF.hasFDerivAt
    (hasFDerivAt_const_add_id (Φ (z + ePar)) ePerp)
/-- Exact $(1, 1)$ block Jacobian $D_{e_\parallel} g_\parallel(z, u, e_\parallel, e_\perp) = P
\circ D_x F(\Phi(z + e_\parallel) + e_\perp, u) \circ D\Phi(z + e_\parallel)$. -/
theorem fderiv_tangentialDrift_ePar (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (z : Z) (u : U) (ePar : Z) (ePerp : X) (hΦ : DifferentiableAt ℝ Φ (z + ePar))
    (hF : DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)) :
    fderiv ℝ (fun ePar' ↦ tangentialDrift P Φ F R z u ePar' ePerp) ePar =
      (P.comp (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp))).comp
        (fderiv ℝ Φ (z + ePar)) := by
  have h2 : HasFDerivAt (fun ePar' ↦ Φ (z + ePar') + ePerp) (fderiv ℝ Φ (z + ePar)) ePar := by
    rw [← add_zero (fderiv ℝ Φ (z + ePar)), ← (fderiv ℝ Φ (z + ePar)).comp_id]
    exact (HasFDerivAt.comp (g := Φ) ePar hΦ.hasFDerivAt
      (hasFDerivAt_const_add_id z ePar)).add (hasFDerivAt_const ePerp ePar)
  have h4 := HasFDerivAt.comp (g := fun x ↦ F x u) ePar hF.hasFDerivAt h2
  refine HasFDerivAt.fderiv ?_
  rw [ContinuousLinearMap.comp_assoc, ← sub_zero (P.comp _)]
  exact (HasFDerivAt.comp (g := P) ePar P.hasFDerivAt h4).sub (hasFDerivAt_const (R z u) ePar)
/-- Exact $(1, 2)$ block Jacobian $D_{e_\perp} g_\parallel(z, u, e_\parallel, e_\perp) = P \circ
D_x F(\Phi(z + e_\parallel) + e_\perp, u)$. -/
theorem fderiv_tangentialDrift_ePerp (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (z : Z) (u : U) (ePar : Z) (ePerp : X)
    (hF : DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)) :
    fderiv ℝ (fun ePerp' ↦ tangentialDrift P Φ F R z u ePar ePerp') ePerp =
      P.comp (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)) := by
  refine HasFDerivAt.fderiv ?_
  rw [← sub_zero (P.comp _)]
  exact (HasFDerivAt.comp (g := P) ePerp P.hasFDerivAt
    (hasFDerivAt_F_add_ePerp Φ F z u ePar ePerp hF)).sub (hasFDerivAt_const (R z u) ePerp)
/-- Exact $(2, 2)$ block Jacobian $D_{e_\perp} g_\perp(z, u, e_\parallel, e_\perp) = Q(z +
e_\parallel) \circ D_x F(\Phi(z + e_\parallel) + e_\perp, u)$. -/
theorem fderiv_transverseDrift_ePerp (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X)
    (z : Z) (u : U) (ePar : Z) (ePerp : X)
    (hF : DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)) :
    fderiv ℝ (fun ePerp' ↦ transverseDrift P Φ F z u ePar ePerp') ePerp =
      (obliqueProj P Φ (z + ePar)).comp (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)) :=
  (HasFDerivAt.comp (g := obliqueProj P Φ (z + ePar)) ePerp
    (obliqueProj P Φ (z + ePar)).hasFDerivAt (hasFDerivAt_F_add_ePerp Φ F z u ePar ePerp hF)).fderiv
/-- Exact $(2, 1)$ block Jacobian for a general twice-differentiable lifting $\Phi$:
$D_{e_\parallel} g_\perp(z, u, e_\parallel, e_\perp) = Q(\zeta) \circ D_x F(\Phi(\zeta) +
e_\perp, u) \circ D\Phi(\zeta) - D^2\Phi(\zeta)[P F(\Phi(\zeta) + e_\perp, u)]$ with
$\zeta := z + e_\parallel$. -/
theorem fderiv_transverseDrift_ePar (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X)
    (z : Z) (u : U) (ePar : Z) (ePerp : X) (hΦ : DifferentiableAt ℝ Φ (z + ePar))
    (hDΦ : DifferentiableAt ℝ (fderiv ℝ Φ) (z + ePar))
    (hF : DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)) :
    fderiv ℝ (fun ePar' ↦ transverseDrift P Φ F z u ePar' ePerp) ePar =
      ((obliqueProj P Φ (z + ePar)).comp
          (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp))).comp (fderiv ℝ Φ (z + ePar)) -
      (fderiv ℝ (fderiv ℝ Φ) (z + ePar)).flip (P (F (Φ (z + ePar) + ePerp) u)) := by
  have h2 : HasFDerivAt (fun ePar' ↦ Φ (z + ePar') + ePerp) (fderiv ℝ Φ (z + ePar)) ePar := by
    rw [← add_zero (fderiv ℝ Φ (z + ePar)), ← (fderiv ℝ Φ (z + ePar)).comp_id]
    exact (HasFDerivAt.comp (g := Φ) ePar hΦ.hasFDerivAt
      (hasFDerivAt_const_add_id z ePar)).add (hasFDerivAt_const ePerp ePar)
  have hF_ePar : HasFDerivAt (fun ePar' ↦ F (Φ (z + ePar') + ePerp) u)
      ((fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)).comp (fderiv ℝ Φ (z + ePar))) ePar :=
    HasFDerivAt.comp (g := fun x ↦ F x u) ePar hF.hasFDerivAt h2
  have hDΦ_ePar : HasFDerivAt (fun ePar' ↦ fderiv ℝ Φ (z + ePar'))
      (fderiv ℝ (fderiv ℝ Φ) (z + ePar)) ePar := by
    rw [← (fderiv ℝ (fderiv ℝ Φ) (z + ePar)).comp_id]
    exact HasFDerivAt.comp (g := fderiv ℝ Φ) ePar hDΦ.hasFDerivAt (hasFDerivAt_const_add_id z ePar)
  have hP_ePar : HasFDerivAt (fun ePar' ↦ P (F (Φ (z + ePar') + ePerp) u))
      (P.comp ((fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)).comp
        (fderiv ℝ Φ (z + ePar)))) ePar := HasFDerivAt.comp (g := P) ePar P.hasFDerivAt hF_ePar
  refine HasFDerivAt.fderiv ?_
  convert hF_ePar.sub (hDΦ_ePar.clm_apply hP_ePar) using 1
  · ext ePar'; simp [obliqueProj_apply]
  · ext w; simp [obliqueProj_apply, ContinuousLinearMap.flip_apply]; abel

/-- Exact $(2, 1)$ block Jacobian for a $C^2$ lifting $\Phi$ (symmetry of $D^2\Phi$ eliminates
`.flip`): $D_{e_\parallel} g_\perp(z, u, e_\parallel, e_\perp) = Q(\zeta) \circ D_x F(\Phi(\zeta)
+ e_\perp, u) \circ D\Phi(\zeta) - D^2\Phi(\zeta)[P F(\Phi(\zeta) + e_\perp, u)]$. -/
theorem fderiv_transverseDrift_ePar_of_contDiffAt (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X)
    (z : Z) (u : U) (ePar : Z) (ePerp : X) (hΦ : ContDiffAt ℝ 2 Φ (z + ePar))
    (hF : DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp)) :
    fderiv ℝ (fun ePar' ↦ transverseDrift P Φ F z u ePar' ePerp) ePar =
      ((obliqueProj P Φ (z + ePar)).comp
          (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp))).comp (fderiv ℝ Φ (z + ePar)) -
      fderiv ℝ (fderiv ℝ Φ) (z + ePar) (P (F (Φ (z + ePar) + ePerp) u)) := by
  have hΦ_d : DifferentiableAt ℝ Φ (z + ePar) := hΦ.differentiableAt (by norm_num)
  have hDΦ_d : DifferentiableAt ℝ (fderiv ℝ Φ) (z + ePar) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym := hΦ.isSymmSndFDerivAt (by simp)
  rw [fderiv_transverseDrift_ePar P Φ F z u ePar ePerp hΦ_d hDΦ_d hF]
  congr 1; ext v; exact hsym.eq v (P (F (Φ (z + ePar) + ePerp) u))
/-- Exact $(2, 1)$ block Jacobian for a continuous linear lifting $\Phi = V$: $D_{e_\parallel}
g_\perp(z, u, e_\parallel, e_\perp) = (I - V \circ P) \circ D_x F(V(z + e_\parallel) + e_\perp, u)
\circ V$. -/
theorem fderiv_transverseDrift_ePar_of_linear (P : X →L[ℝ] Z) (V : Z →L[ℝ] X) (F : X → U → X)
    (z : Z) (u : U) (ePar : Z) (ePerp : X)
    (hF : DifferentiableAt ℝ (fun x ↦ F x u) (V (z + ePar) + ePerp)) :
    fderiv ℝ (fun ePar' ↦ transverseDrift P V F z u ePar' ePerp) ePar =
      ((ContinuousLinearMap.id ℝ X - V.comp P).comp
        (fderiv ℝ (fun x ↦ F x u) (V (z + ePar) + ePerp))).comp V := by
  have h1V := HasFDerivAt.comp (g := V) ePar V.hasFDerivAt (hasFDerivAt_const_add_id z ePar)
  have h2 : HasFDerivAt (fun ePar' ↦ V (z + ePar') + ePerp)
      (V.comp (ContinuousLinearMap.id ℝ Z) + 0) ePar := h1V.add (hasFDerivAt_const ePerp ePar)
  rw [add_zero, V.comp_id] at h2
  have h3 := HasFDerivAt.comp (g := fun x ↦ F x u) ePar hF.hasFDerivAt h2
  refine HasFDerivAt.fderiv ?_
  rw [ContinuousLinearMap.comp_assoc]
  exact (HasFDerivAt.comp (g := ContinuousLinearMap.id ℝ X - V.comp P) ePar
    (ContinuousLinearMap.id ℝ X - V.comp P).hasFDerivAt h3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [obliqueProj_of_linear])
end OfflineConstruction

private lemma inner_eq_norm_mul_normTangentPos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) :
    ⟪v, w⟫_ℝ = ‖v‖ * NormedSpace.normTangentPos v w := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [ODE.normTangentPos_eq_inner_div_norm hv, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
/-- Restriction of the transverse error drift $e_\perp \mapsto g_\perp(z, u, e_\parallel, e_\perp)$
to an operator on the subspace $\ker P \subseteq X$ under $P \circ \Phi = \mathrm{id}_Z$. -/
noncomputable def transverseDriftOnKer {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (hPΦ : IsLeftInverseLifting P Φ)
    (z : Z) (u : U) (ePar : Z) (hΦ : DifferentiableAt ℝ Φ (z + ePar))
    (ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z)) : LinearMap.ker (P : X →ₗ[ℝ] Z) :=
  ⟨transverseDrift P Φ F z u ePar ePerp.1,
    LinearMap.mem_ker.mpr (hPΦ.proj_obliqueProj_apply hΦ _)⟩
/-- Definitional unfolding of the ambient coercion of `transverseDriftOnKer`. -/
theorem coe_transverseDriftOnKer {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (hPΦ : IsLeftInverseLifting P Φ)
    (z : Z) (u : U) (ePar : Z) (hΦ : DifferentiableAt ℝ Φ (z + ePar))
    (ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z)) :
    (transverseDriftOnKer P Φ F hPΦ z u ePar hΦ ePerp : X) =
      transverseDrift P Φ F z u ePar ePerp.1 := rfl
@[simp, grind =]
theorem coe_transverseDriftOnKer_apply {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (hPΦ : IsLeftInverseLifting P Φ)
    (z : Z) (u : U) (ePar : Z) (hΦ : DifferentiableAt ℝ Φ (z + ePar))
    (ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z)) :
    (transverseDriftOnKer P Φ F hPΦ z u ePar hΦ ePerp).1 =
      transverseDrift P Φ F z u ePar ePerp.1 := rfl

/-- Codomain restriction of the oblique projection `obliqueProj P Φ ζ` to `LinearMap.ker P`
under `P ∘ Φ = id`. -/
noncomputable def obliqueProjToKer {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P : X →L[ℝ] Z) (Φ : Z → X)
    (hPΦ : IsLeftInverseLifting P Φ) (ζ : Z) (hΦ : DifferentiableAt ℝ Φ ζ) :
    X →L[ℝ] LinearMap.ker (P : X →ₗ[ℝ] Z) :=
  (obliqueProj P Φ ζ).codRestrict (LinearMap.ker (P : X →ₗ[ℝ] Z))
    (fun v ↦ LinearMap.mem_ker.mpr (hPΦ.proj_obliqueProj_apply hΦ v))

/-- Definitional unfolding of `obliqueProjToKer`. -/
theorem obliqueProjToKer_def {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P : X →L[ℝ] Z) (Φ : Z → X)
    (hPΦ : IsLeftInverseLifting P Φ) (ζ : Z) (hΦ : DifferentiableAt ℝ Φ ζ) :
    obliqueProjToKer P Φ hPΦ ζ hΦ =
      (obliqueProj P Φ ζ).codRestrict (LinearMap.ker (P : X →ₗ[ℝ] Z))
        (fun v ↦ LinearMap.mem_ker.mpr (hPΦ.proj_obliqueProj_apply hΦ v)) := rfl

@[simp, grind =]
theorem coe_obliqueProjToKer_apply {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P : X →L[ℝ] Z) (Φ : Z → X)
    (hPΦ : IsLeftInverseLifting P Φ) (ζ : Z) (hΦ : DifferentiableAt ℝ Φ ζ) (v : X) :
    (obliqueProjToKer P Φ hPΦ ζ hΦ v : X) = obliqueProj P Φ ζ v := rfl

/-- Exact $(1, 2)$ block Jacobian restricted to $\ker P$:
$D_{e_\perp}(g_\parallel|_{\ker P})(z, u, e_\parallel, e_\perp) = P \circ D_x F(\Phi(z +
e_\parallel) + e_\perp, u) \circ \iota_{\ker P}$. -/
theorem fderiv_tangentialDrift_ePerp_ker {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (z : Z) (u : U) (ePar : Z) (ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z))
    (hF : DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp.1)) :
    fderiv ℝ
        (fun ePerp' : LinearMap.ker (P : X →ₗ[ℝ] Z) ↦
          tangentialDrift P Φ F R z u ePar ePerp'.1)
        ePerp =
      (P.comp (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp.1))).comp
        (LinearMap.ker (P : X →ₗ[ℝ] Z)).subtypeL := by
  let kerP := LinearMap.ker (P : X →ₗ[ℝ] Z)
  have h1 : HasFDerivAt (fun ePerp' : kerP ↦ Φ (z + ePar) + ePerp'.1) kerP.subtypeL ePerp := by
    rw [← zero_add kerP.subtypeL]
    exact (hasFDerivAt_const (Φ (z + ePar)) ePerp).add kerP.subtypeL.hasFDerivAt
  have h2 := HasFDerivAt.comp (g := fun x ↦ F x u) ePerp hF.hasFDerivAt h1
  have h3 := (HasFDerivAt.comp (g := P) ePerp P.hasFDerivAt h2).sub
    (hasFDerivAt_const (R z u) ePerp)
  exact (h3.congr_fderiv (by simp [kerP, ContinuousLinearMap.comp_assoc])).fderiv

/-- Exact $(2, 2)$ block Jacobian restricted to $\ker P$:
$D_{e_\perp}(g_\perp|_{\ker P})(z, u, e_\parallel, e_\perp) = Q_{\ker P}(z + e_\parallel) \circ
D_x F(\Phi(z + e_\parallel) + e_\perp, u) \circ \iota_{\ker P}$. -/
theorem fderiv_transverseDriftOnKer_ePerp {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (hPΦ : IsLeftInverseLifting P Φ)
    (z : Z) (u : U) (ePar : Z) (hΦ : DifferentiableAt ℝ Φ (z + ePar))
    (ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z))
    (hF : DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp.1)) :
    fderiv ℝ (transverseDriftOnKer P Φ F hPΦ z u ePar hΦ) ePerp =
      ((obliqueProjToKer P Φ hPΦ (z + ePar) hΦ).comp
        (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp.1))).comp
          (LinearMap.ker (P : X →ₗ[ℝ] Z)).subtypeL := by
  let kerP := LinearMap.ker (P : X →ₗ[ℝ] Z)
  have h1 : HasFDerivAt (fun ePerp' : kerP ↦ Φ (z + ePar) + ePerp'.1) kerP.subtypeL ePerp := by
    rw [← zero_add kerP.subtypeL]
    exact (hasFDerivAt_const (Φ (z + ePar)) ePerp).add kerP.subtypeL.hasFDerivAt
  have h2 := HasFDerivAt.comp (g := fun x ↦ F x u) ePerp hF.hasFDerivAt h1
  have h3 := HasFDerivAt.comp (g := obliqueProjToKer P Φ hPΦ (z + ePar) hΦ) ePerp
    (obliqueProjToKer P Φ hPΦ (z + ePar) hΦ).hasFDerivAt h2
  rw [ContinuousLinearMap.comp_assoc]
  exact (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ Subtype.ext rfl)).fderiv

/-- **Offline block-Jacobian / logarithmic-norm certification restricted to $\ker P$**: bounding
the logarithmic norms of $D_{e_\parallel} g_\parallel(z, u, \cdot, 0)$ on $Z$ and
$D_{e_\perp}(g_\perp|_{\ker P})(z, u, e_\parallel, \cdot)$ on $\ker P$ by $\mu_\parallel, \mu_\perp$
and the operator norms of $D_{e_\parallel} g_\perp(z, u, \cdot, 0)$ and
$D_{e_\perp}(g_\parallel|_{\ker P})(z, u, e_\parallel, \cdot)$ on $\ker P$ by
$\gamma_{\perp\parallel}, \gamma_{\parallel\perp}$ implies `SatisfiesErrorBoundsAt`. -/
theorem satisfiesErrorBoundsAt_of_fderiv_ker_logNorm {X Z U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : X →L[ℝ] Z} {Φ : Z → X} (F : X → U → X) (R : Z → U → Z) (hPΦ : IsLeftInverseLifting P Φ)
    {dBar : ℝ} {ρBar : Fin 2 → ℝ} {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    {z : Z} {u : U} (hρ0 : 0 ≤ ρBar 0) (hρ1 : 0 ≤ ρBar 1) (hγParPerp : 0 ≤ γParPerp z u)
    (hγPerpPar : 0 ≤ γPerpPar z u) (hbPar_nn : 0 ≤ bPar z u) (hbPerp_nn : 0 ≤ bPerp z u)
    (hΦ_diff : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 → DifferentiableAt ℝ Φ (z + ePar))
    (hgPar_diff_Par : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      DifferentiableAt ℝ (fun ePar' ↦ tangentialDrift P Φ F R z u ePar' 0) ePar)
    (hgPar_logNorm : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      (fderiv ℝ (fun ePar' ↦ tangentialDrift P Φ F R z u ePar' 0) ePar).logNorm ≤ μPar z u)
    (hgPerp_diff_Par : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      DifferentiableAt ℝ (fun ePar' ↦ transverseDrift P Φ F z u ePar' 0) ePar)
    (hgPerp_norm : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ‖fderiv ℝ (fun ePar' ↦ transverseDrift P Φ F z u ePar' 0) ePar‖ ≤ γPerpPar z u)
    (hgPar_diff_Perp : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ∀ ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z), ‖ePerp‖ ≤ ρBar 1 →
        DifferentiableAt ℝ
          (fun ePerp' : LinearMap.ker (P : X →ₗ[ℝ] Z) ↦ tangentialDrift P Φ F R z u ePar ePerp'.1)
          ePerp)
    (hgPar_norm : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ∀ ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z), ‖ePerp‖ ≤ ρBar 1 →
        ‖fderiv ℝ
          (fun ePerp' : LinearMap.ker (P : X →ₗ[ℝ] Z) ↦ tangentialDrift P Φ F R z u ePar ePerp'.1)
          ePerp‖ ≤ γParPerp z u)
    (hgPerp_diff_Perp : ∀ ePar : Z, (hePar : ‖ePar‖ ≤ ρBar 0) →
      ∀ ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z), ‖ePerp‖ ≤ ρBar 1 →
        DifferentiableAt ℝ (transverseDriftOnKer P Φ F hPΦ z u ePar (hΦ_diff ePar hePar)) ePerp)
    (hgPerp_logNorm : ∀ ePar : Z, (hePar : ‖ePar‖ ≤ ρBar 0) →
      ∀ ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z), ‖ePerp‖ ≤ ρBar 1 →
        (fderiv ℝ (transverseDriftOnKer P Φ F hPΦ z u ePar (hΦ_diff ePar hePar)) ePerp).logNorm ≤
          μPerp z u)
    (hb : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ‖tangentialDrift P Φ F R z u 0 0‖ + ‖P‖ * dBar ≤ bPar z u ∧
      ‖transverseDrift P Φ F z u 0 0‖ + ‖obliqueProj P Φ (z + ePar)‖ * dBar ≤ bPerp z u) :
    SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u := by
  let kerP := LinearMap.ker (P : X →ₗ[ℝ] Z)
  have hB0_conv : Convex ℝ {ePar : Z | ‖ePar‖ ≤ ρBar 0} := by
    simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : Z) (ρBar 0)
  have hB1_conv : Convex ℝ {ePerp : kerP | ‖ePerp‖ ≤ ρBar 1} := by
    simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : kerP) (ρBar 1)
  have h0_mem0 : (0 : Z) ∈ {ePar : Z | ‖ePar‖ ≤ ρBar 0} := by simpa using hρ0
  have h0_mem1 : (0 : kerP) ∈ {ePerp : kerP | ‖ePerp‖ ≤ ρBar 1} := by simpa using hρ1
  refine ⟨hγParPerp, hγPerpPar, hbPar_nn, hbPerp_nn, ?_, hb⟩
  rintro ⟨ePar, ePerp⟩ ⟨hPe, hePar, hePerp⟩
  let ePerpK : kerP := ⟨ePerp, LinearMap.mem_ker.mpr hPe⟩
  have hePerpK : ePerpK ∈ {v : kerP | ‖v‖ ≤ ρBar 1} := hePerp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htan := ODE.normTangentPos_sub_le_of_fderiv_logNorm_le hB0_conv hgPar_diff_Par
      hgPar_logNorm hePar h0_mem0
    rw [sub_zero] at htan; rw [inner_eq_norm_mul_normTangentPos]
    exact (mul_le_mul_of_nonneg_left htan (norm_nonneg ePar)).trans_eq (by ring)
  · simpa only [sub_zero] using hB0_conv.norm_image_sub_le_of_norm_fderiv_le
      hgPerp_diff_Par hgPerp_norm h0_mem0 hePar
  · have h := hB1_conv.norm_image_sub_le_of_norm_fderiv_le
      (hgPar_diff_Perp ePar hePar) (hgPar_norm ePar hePar) h0_mem1 hePerpK
    rw [sub_zero, Submodule.coe_zero] at h; exact h
  · have htan := ODE.normTangentPos_sub_le_of_fderiv_logNorm_le hB1_conv
      (hgPerp_diff_Perp ePar hePar) (hgPerp_logNorm ePar hePar) hePerpK h0_mem1
    rw [sub_zero] at htan
    have hinner : ⟪ePerpK,
        transverseDriftOnKer P Φ F hPΦ z u ePar (hΦ_diff ePar hePar) ePerpK -
          transverseDriftOnKer P Φ F hPΦ z u ePar (hΦ_diff ePar hePar) 0⟫_ℝ =
        ⟪ePerp, transverseDrift P Φ F z u ePar ePerp - transverseDrift P Φ F z u ePar 0⟫_ℝ := rfl
    rw [← hinner, inner_eq_norm_mul_normTangentPos]
    exact (mul_le_mul_of_nonneg_left htan (norm_nonneg ePerpK)).trans_eq
      (show ‖ePerpK‖ * (μPerp z u * ‖ePerpK‖) = μPerp z u * ‖ePerp‖ ^ 2 by
        change ‖ePerp‖ * (μPerp z u * ‖ePerp‖) = μPerp z u * ‖ePerp‖ ^ 2; ring)

/-- **Direct certification of `SatisfiesErrorBoundsAt` from the four explicit block Jacobians**
(Section III-B, lines 259--272): logarithmic norms of $P F_x(\Phi(\zeta), u) D\Phi(\zeta)$ and
$(Q_{\ker P}(\zeta) F_x(\Phi(\zeta) + e_\perp, u))|_{\ker P}$, and operator norms of
$Q(\zeta) F_x(\Phi(\zeta), u) D\Phi(\zeta) - D^2\Phi(\zeta)[P F(\Phi(\zeta), u)]$ and
$(P F_x(\Phi(\zeta) + e_\perp, u))|_{\ker P}$. -/
theorem satisfiesErrorBoundsAt_of_blockJacobian_ker_logNorm {X Z U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : X →L[ℝ] Z} {Φ : Z → X} (F : X → U → X) (R : Z → U → Z) (hPΦ : IsLeftInverseLifting P Φ)
    {dBar : ℝ} {ρBar : Fin 2 → ℝ} {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    {z : Z} {u : U} (hρ0 : 0 ≤ ρBar 0) (hρ1 : 0 ≤ ρBar 1) (hγParPerp : 0 ≤ γParPerp z u)
    (hγPerpPar : 0 ≤ γPerpPar z u) (hbPar_nn : 0 ≤ bPar z u) (hbPerp_nn : 0 ≤ bPerp z u)
    (hΦ_contDiff : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 → ContDiffAt ℝ 2 Φ (z + ePar))
    (hF_diff : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 → ∀ ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z),
      ‖ePerp‖ ≤ ρBar 1 → DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp.1))
    (hμPar_bd : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ((P.comp (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar)))).comp
        (fderiv ℝ Φ (z + ePar))).logNorm ≤ μPar z u)
    (hγPerpPar_bd : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ‖((obliqueProj P Φ (z + ePar)).comp (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar)))).comp
          (fderiv ℝ Φ (z + ePar)) -
        fderiv ℝ (fderiv ℝ Φ) (z + ePar) (P (F (Φ (z + ePar)) u))‖ ≤ γPerpPar z u)
    (hγParPerp_bd : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ∀ ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z), ‖ePerp‖ ≤ ρBar 1 →
        ‖(P.comp (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp.1))).comp
          (LinearMap.ker (P : X →ₗ[ℝ] Z)).subtypeL‖ ≤ γParPerp z u)
    (hμPerp_bd : ∀ ePar : Z, (hePar : ‖ePar‖ ≤ ρBar 0) →
      ∀ ePerp : LinearMap.ker (P : X →ₗ[ℝ] Z), ‖ePerp‖ ≤ ρBar 1 →
        (((obliqueProjToKer P Φ hPΦ (z + ePar)
              ((hΦ_contDiff ePar hePar).differentiableAt (by norm_num))).comp
            (fderiv ℝ (fun x ↦ F x u) (Φ (z + ePar) + ePerp.1))).comp
          (LinearMap.ker (P : X →ₗ[ℝ] Z)).subtypeL).logNorm ≤ μPerp z u)
    (hb : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ‖tangentialDrift P Φ F R z u 0 0‖ + ‖P‖ * dBar ≤ bPar z u ∧
      ‖transverseDrift P Φ F z u 0 0‖ + ‖obliqueProj P Φ (z + ePar)‖ * dBar ≤ bPerp z u) :
    SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u := by
  let kerP := LinearMap.ker (P : X →ₗ[ℝ] Z)
  have hΦ_diff : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 → DifferentiableAt ℝ Φ (z + ePar) :=
    fun ePar hePar ↦ (hΦ_contDiff ePar hePar).differentiableAt (by norm_num)
  have h01 : ‖(0 : kerP)‖ ≤ ρBar 1 := by simpa using hρ1
  have hF0 : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      DifferentiableAt ℝ (fun x ↦ F x u) (Φ (z + ePar) + 0) :=
    fun ePar hePar ↦ by simpa using hF_diff ePar hePar 0 h01
  refine satisfiesErrorBoundsAt_of_fderiv_ker_logNorm F R hPΦ hρ0 hρ1 hγParPerp hγPerpPar
    hbPar_nn hbPerp_nn hΦ_diff
    (fun ePar hePar ↦ by
      have harg : DifferentiableAt ℝ (fun ePar' ↦ Φ (z + ePar') + 0) ePar :=
        ((hΦ_diff ePar hePar).comp ePar
          ((differentiableAt_const z).add differentiableAt_id)).add (differentiableAt_const 0)
      exact (P.differentiableAt.comp ePar ((hF0 ePar hePar).comp ePar harg)).sub
        (differentiableAt_const _))
    (fun ePar hePar ↦ by
      rw [fderiv_tangentialDrift_ePar P Φ F R z u ePar 0 (hΦ_diff ePar hePar) (hF0 ePar hePar),
        add_zero]
      exact hμPar_bd ePar hePar)
    (fun ePar hePar ↦ by
      have hDΦ_at : DifferentiableAt ℝ (fun ePar' ↦ fderiv ℝ Φ (z + ePar')) ePar :=
        (((hΦ_contDiff ePar hePar).fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).comp ePar ((differentiableAt_const z).add differentiableAt_id)
      have hQ_at : DifferentiableAt ℝ (fun ePar' ↦ obliqueProj P Φ (z + ePar')) ePar :=
        (differentiableAt_const (ContinuousLinearMap.id ℝ X)).fun_sub
          (hDΦ_at.clm_comp (differentiableAt_const P))
      have harg : DifferentiableAt ℝ (fun ePar' ↦ Φ (z + ePar') + 0) ePar :=
        ((hΦ_diff ePar hePar).comp ePar
          ((differentiableAt_const z).add differentiableAt_id)).add (differentiableAt_const 0)
      exact hQ_at.clm_apply ((hF0 ePar hePar).comp (g := fun x ↦ F x u) ePar harg))
    (fun ePar hePar ↦ by
      rw [fderiv_transverseDrift_ePar_of_contDiffAt P Φ F z u ePar 0 (hΦ_contDiff ePar hePar)
        (hF0 ePar hePar), add_zero]
      exact hγPerpPar_bd ePar hePar)
    (fun ePar hePar ePerp hePerp ↦ by
      have harg : DifferentiableAt ℝ (fun ePerp' : kerP ↦ Φ (z + ePar) + ePerp'.1) ePerp :=
        (differentiableAt_const _).add kerP.subtypeL.differentiableAt
      exact (P.differentiableAt.comp ePerp ((hF_diff ePar hePar ePerp hePerp).comp ePerp harg)).sub
        (differentiableAt_const _))
    (fun ePar hePar ePerp hePerp ↦ by
      rw [fderiv_tangentialDrift_ePerp_ker P Φ F R z u ePar ePerp (hF_diff ePar hePar ePerp hePerp)]
      exact hγParPerp_bd ePar hePar ePerp hePerp)
    (fun ePar hePar ePerp hePerp ↦ by
      have harg : DifferentiableAt ℝ (fun ePerp' : kerP ↦ Φ (z + ePar) + ePerp'.1) ePerp :=
        (differentiableAt_const _).add kerP.subtypeL.differentiableAt
      have hcomp := (obliqueProjToKer P Φ hPΦ (z + ePar) (hΦ_diff ePar hePar)).differentiableAt.comp
        ePerp ((hF_diff ePar hePar ePerp hePerp).comp ePerp harg)
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ Subtype.ext rfl))
    (fun ePar hePar ePerp hePerp ↦ by
      rw [fderiv_transverseDriftOnKer_ePerp P Φ F hPΦ z u ePar (hΦ_diff ePar hePar) ePerp
        (hF_diff ePar hePar ePerp hePerp)]
      exact hμPerp_bd ePar hePar ePerp hePerp)
    hb

/-- **Ambient-space offline block-Jacobian / logarithmic-norm certification of
`SatisfiesErrorBoundsAt`**: bounding the logarithmic norms of $D_{e_\parallel} g_\parallel(z, u,
\cdot, 0)$ and $D_{e_\perp} g_\perp(z, u, e_\parallel, \cdot)$ by $\mu_\parallel, \mu_\perp$ and
the operator norms of $D_{e_\parallel} g_\perp(z, u, \cdot, 0)$ and $D_{e_\perp} g_\parallel(z, u,
e_\parallel, \cdot)$ by $\gamma_{\perp\parallel}, \gamma_{\parallel\perp}$ implies
`SatisfiesErrorBoundsAt`. -/
theorem satisfiesErrorBoundsAt_of_fderiv_logNorm {X Z U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z) {dBar : ℝ} {ρBar : Fin 2 → ℝ}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ} {z : Z} {u : U}
    (hρ0 : 0 ≤ ρBar 0) (hρ1 : 0 ≤ ρBar 1) (hγParPerp : 0 ≤ γParPerp z u)
    (hγPerpPar : 0 ≤ γPerpPar z u) (hbPar_nn : 0 ≤ bPar z u) (hbPerp_nn : 0 ≤ bPerp z u)
    (hgPar_diff_Par : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      DifferentiableAt ℝ (fun ePar' ↦ tangentialDrift P Φ F R z u ePar' 0) ePar)
    (hgPar_logNorm : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      (fderiv ℝ (fun ePar' ↦ tangentialDrift P Φ F R z u ePar' 0) ePar).logNorm ≤ μPar z u)
    (hgPerp_diff_Par : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      DifferentiableAt ℝ (fun ePar' ↦ transverseDrift P Φ F z u ePar' 0) ePar)
    (hgPerp_norm : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ‖fderiv ℝ (fun ePar' ↦ transverseDrift P Φ F z u ePar' 0) ePar‖ ≤ γPerpPar z u)
    (hgPar_diff_Perp : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 → ∀ ePerp : X, ‖ePerp‖ ≤ ρBar 1 →
      DifferentiableAt ℝ (fun ePerp' ↦ tangentialDrift P Φ F R z u ePar ePerp') ePerp)
    (hgPar_norm : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 → ∀ ePerp : X, ‖ePerp‖ ≤ ρBar 1 →
      ‖fderiv ℝ (fun ePerp' ↦ tangentialDrift P Φ F R z u ePar ePerp') ePerp‖ ≤ γParPerp z u)
    (hgPerp_diff_Perp : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 → ∀ ePerp : X, ‖ePerp‖ ≤ ρBar 1 →
      DifferentiableAt ℝ (fun ePerp' ↦ transverseDrift P Φ F z u ePar ePerp') ePerp)
    (hgPerp_logNorm : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 → ∀ ePerp : X, ‖ePerp‖ ≤ ρBar 1 →
      (fderiv ℝ (fun ePerp' ↦ transverseDrift P Φ F z u ePar ePerp') ePerp).logNorm ≤ μPerp z u)
    (hb : ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ‖tangentialDrift P Φ F R z u 0 0‖ + ‖P‖ * dBar ≤ bPar z u ∧
      ‖transverseDrift P Φ F z u 0 0‖ + ‖obliqueProj P Φ (z + ePar)‖ * dBar ≤ bPerp z u) :
    SatisfiesErrorBoundsAt P Φ F R dBar ρBar μPar γParPerp γPerpPar μPerp bPar bPerp z u := by
  have hB0_conv : Convex ℝ {ePar : Z | ‖ePar‖ ≤ ρBar 0} := by
    simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : Z) (ρBar 0)
  have hB1_conv : Convex ℝ {ePerp : X | ‖ePerp‖ ≤ ρBar 1} := by
    simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : X) (ρBar 1)
  have h0_mem0 : (0 : Z) ∈ {ePar : Z | ‖ePar‖ ≤ ρBar 0} := by simpa using hρ0
  have h0_mem1 : (0 : X) ∈ {ePerp : X | ‖ePerp‖ ≤ ρBar 1} := by simpa using hρ1
  refine ⟨hγParPerp, hγPerpPar, hbPar_nn, hbPerp_nn, ?_, hb⟩
  rintro ⟨ePar, ePerp⟩ ⟨_, hePar, hePerp⟩; refine ⟨?_, ?_, ?_, ?_⟩
  · have htan := ODE.normTangentPos_sub_le_of_fderiv_logNorm_le hB0_conv hgPar_diff_Par
      hgPar_logNorm hePar h0_mem0
    rw [sub_zero] at htan; rw [inner_eq_norm_mul_normTangentPos]
    exact (mul_le_mul_of_nonneg_left htan (norm_nonneg ePar)).trans_eq (by ring)
  · simpa only [sub_zero] using hB0_conv.norm_image_sub_le_of_norm_fderiv_le
      hgPerp_diff_Par hgPerp_norm h0_mem0 hePar
  · simpa only [sub_zero] using hB1_conv.norm_image_sub_le_of_norm_fderiv_le
      (hgPar_diff_Perp ePar hePar) (hgPar_norm ePar hePar) h0_mem1 hePerp
  · have htan := ODE.normTangentPos_sub_le_of_fderiv_logNorm_le hB1_conv
      (hgPerp_diff_Perp ePar hePar) (hgPerp_logNorm ePar hePar) hePerp h0_mem1
    rw [sub_zero] at htan; rw [inner_eq_norm_mul_normTangentPos]
    exact (mul_le_mul_of_nonneg_left htan (norm_nonneg ePerp)).trans_eq (by ring)

/-- **Existence of continuous error bounds from smoothness and compactness** (lines 172–200):
for $(P, \Phi)$ with $P \circ \Phi = \mathrm{id}$, $\Phi \in C^2$, $F$ differentiable in $x$ with
$F$ and $D_x F$ continuous on $X \times \mathcal{U}$, continuous $R$ on $\mathcal{Z} \times
\mathcal{U}$, compact $\mathcal{Z} \subset Z$ and $\mathcal{U} \subset U$ in proper
inner-product spaces $X, Z$, and radii $\bar{\rho} \ge 0$, there exist continuous bounds
$\mu_\parallel, \gamma_{\parallel\perp}, \gamma_{\perp\parallel}, \mu_\perp, b_\parallel,
b_\perp$ satisfying `SatisfiesErrorBoundsOn` on $\mathcal{Z} \times \mathcal{U}$. -/
theorem exists_errorBoundsOn_of_smooth {X Z U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [ProperSpace Z] [TopologicalSpace U]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (hPΦ : IsLeftInverseLifting P Φ) {ZSet : Set Z} {USet : Set U} (dBar : ℝ)
    {ρBar : Fin 2 → ℝ} (hZ : IsCompact ZSet) (hU : IsCompact USet) (hρ0 : 0 ≤ ρBar 0)
    (hρ1 : 0 ≤ ρBar 1) (hΦ : ContDiff ℝ 2 Φ)
    (hF_diff : ∀ u ∈ USet, Differentiable ℝ (fun x ↦ F x u))
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ USet))
    (hFx_cont : ContinuousOn (fun p : X × U ↦ fderiv ℝ (fun x ↦ F x p.2) p.1) (Set.univ ×ˢ USet))
    (hR_cont : ContinuousOn (Function.uncurry R) (ZSet ×ˢ USet)) :
    ∃ μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ,
      Continuous (Function.uncurry μPar) ∧ Continuous (Function.uncurry γParPerp) ∧
      Continuous (Function.uncurry γPerpPar) ∧ Continuous (Function.uncurry μPerp) ∧
      Continuous (Function.uncurry bPar) ∧ Continuous (Function.uncurry bPerp) ∧
      SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar
        μPar γParPerp γPerpPar μPerp bPar bPerp := by
  let kerP := LinearMap.ker (P : X →ₗ[ℝ] Z)
  have hΦ_c2 : ∀ ζ : Z, ContDiffAt ℝ 2 Φ ζ := fun _ ↦ hΦ.contDiffAt
  have hΦ_d : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hΦ1 := hΦ.fderiv_right (m := 1) (by norm_num)
  have hΦ_c : Continuous Φ := hΦ_d.continuous
  have hDΦ_c : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by norm_num)
  have hD2Φ_c : Continuous (fderiv ℝ (fderiv ℝ Φ)) := hΦ1.continuous_fderiv (by norm_num)
  have hQ_c : Continuous (obliqueProj P Φ) :=
    continuous_const.sub (hDΦ_c.clm_comp continuous_const)
  let Qker : Z → (X →L[ℝ] kerP) := fun ζ ↦ obliqueProjToKer P Φ hPΦ ζ (hΦ_d ζ)
  have hQker_c : Continuous Qker := by
    rw [Metric.continuous_iff]
    intro ζ ε hε
    obtain ⟨δ, hδ, hBall⟩ := (Metric.continuous_iff.mp hQ_c) ζ ε hε
    refine ⟨δ, hδ, fun ζ' hζ' ↦ ?_⟩
    have hnorm : ‖Qker ζ' - Qker ζ‖ ≤ ‖obliqueProj P Φ ζ' - obliqueProj P Φ ζ‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have heq : (((Qker ζ' - Qker ζ) v : X)) = (obliqueProj P Φ ζ' - obliqueProj P Φ ζ) v := rfl
      change ‖((Qker ζ' - Qker ζ) v : X)‖ ≤ _
      rw [heq]; exact (obliqueProj P Φ ζ' - obliqueProj P Φ ζ).le_opNorm v
    exact (dist_eq_norm _ _).trans_lt (hnorm.trans_lt
      ((dist_eq_norm _ _).symm.trans_lt (hBall ζ' hζ')))
  have hker_closed : IsClosed (kerP : Set X) := isClosed_eq P.continuous continuous_const
  have hker_ball_compact : IsCompact (Metric.closedBall (0 : kerP) (ρBar 1)) := by
    have hpre : (Subtype.val : kerP → X) ⁻¹' Metric.closedBall (0 : X) (ρBar 1) =
        Metric.closedBall (0 : kerP) (ρBar 1) := by
      ext v; simp [Metric.mem_closedBall, dist_zero_right]
    rw [← hpre]
    exact hker_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall (0 : X) (ρBar 1))
  let K0 : Set (Z × U) := ZSet ×ˢ USet
  let K1 : Set (Z × U × Z) := ZSet ×ˢ USet ×ˢ Metric.closedBall (0 : Z) (ρBar 0)
  let K2 : Set (Z × U × Z × kerP) :=
    ZSet ×ˢ USet ×ˢ Metric.closedBall (0 : Z) (ρBar 0) ×ˢ Metric.closedBall (0 : kerP) (ρBar 1)
  have hK0 : IsCompact K0 := hZ.prod hU
  have hK1 : IsCompact K1 := hZ.prod (hU.prod (isCompact_closedBall (0 : Z) (ρBar 0)))
  have hK2 : IsCompact K2 :=
    hZ.prod (hU.prod ((isCompact_closedBall (0 : Z) (ρBar 0)).prod hker_ball_compact))
  have hζ1 : Continuous (fun p : Z × U × Z ↦ p.1 + p.2.2) := continuous_fst.add continuous_snd.snd
  have hζ2 : Continuous (fun q : Z × U × Z × kerP ↦ q.1 + q.2.2.1) :=
    continuous_fst.add (continuous_fst.comp continuous_snd.snd)
  have harg0 : Continuous (fun p : Z × U ↦ (Φ p.1, p.2)) :=
    (hΦ_c.comp continuous_fst).prodMk continuous_snd
  have harg1 : Continuous (fun p : Z × U × Z ↦ (Φ (p.1 + p.2.2), p.2.1)) :=
    (hΦ_c.comp hζ1).prodMk (continuous_fst.comp continuous_snd)
  have harg2 : Continuous (fun q : Z × U × Z × kerP ↦ (Φ (q.1 + q.2.2.1) + q.2.2.2.1, q.2.1)) :=
    ((hΦ_c.comp hζ2).add
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd.snd))).prodMk
      (continuous_fst.comp continuous_snd)
  have hF0_c : ContinuousOn (fun p : Z × U ↦ F (Φ p.1) p.2) K0 :=
    hF_cont.comp harg0.continuousOn fun _ hp ↦ ⟨trivial, hp.2⟩
  have hF1_c : ContinuousOn (fun p : Z × U × Z ↦ F (Φ (p.1 + p.2.2)) p.2.1) K1 :=
    hF_cont.comp harg1.continuousOn fun _ hp ↦ ⟨trivial, hp.2.1⟩
  have hFx1_c : ContinuousOn
      (fun p : Z × U × Z ↦ fderiv ℝ (fun x ↦ F x p.2.1) (Φ (p.1 + p.2.2))) K1 :=
    hFx_cont.comp harg1.continuousOn fun _ hp ↦ ⟨trivial, hp.2.1⟩
  have hFx2_c : ContinuousOn (fun q : Z × U × Z × kerP ↦
      fderiv ℝ (fun x ↦ F x q.2.1) (Φ (q.1 + q.2.2.1) + q.2.2.2.1)) K2 :=
    hFx_cont.comp harg2.continuousOn fun _ hq ↦ ⟨trivial, hq.2.1⟩
  obtain ⟨cμPar, hcμPar⟩ := hK1.exists_bound_of_continuousOn
    (ContinuousLinearMap.continuous_logNorm.comp_continuousOn
      ((continuousOn_const (c := P).clm_comp hFx1_c).clm_comp (hDΦ_c.comp hζ1).continuousOn))
  obtain ⟨cγPerpPar, hcγPerpPar⟩ := hK1.exists_bound_of_continuousOn
    ((((hQ_c.comp hζ1).continuousOn.clm_comp hFx1_c).clm_comp (hDΦ_c.comp hζ1).continuousOn).sub
      ((hD2Φ_c.comp hζ1).continuousOn.clm_apply (P.continuous.comp_continuousOn hF1_c)))
  obtain ⟨cγParPerp, hcγParPerp⟩ := hK2.exists_bound_of_continuousOn
    ((continuousOn_const (c := P).clm_comp hFx2_c).clm_comp
      (continuousOn_const (c := kerP.subtypeL)))
  obtain ⟨cμPerp, hcμPerp⟩ := hK2.exists_bound_of_continuousOn
    (ContinuousLinearMap.continuous_logNorm.comp_continuousOn
      (((hQker_c.comp hζ2).continuousOn.clm_comp hFx2_c).clm_comp
        (continuousOn_const (c := kerP.subtypeL))))
  obtain ⟨cbPar0, hcbPar0⟩ := hK0.exists_bound_of_continuousOn
    ((P.continuous.comp_continuousOn hF0_c).sub hR_cont)
  obtain ⟨cbPerp0, hcbPerp0⟩ := hK0.exists_bound_of_continuousOn
    ((hQ_c.comp continuous_fst).continuousOn.clm_apply hF0_c)
  obtain ⟨cQ, hcQ⟩ := hK1.exists_bound_of_continuousOn (hQ_c.comp hζ1).continuousOn
  refine ⟨fun _ _ ↦ cμPar, fun _ _ ↦ max cγParPerp 0, fun _ _ ↦ max cγPerpPar 0,
    fun _ _ ↦ cμPerp, fun _ _ ↦ max cbPar0 0 + ‖P‖ * max 0 dBar,
    fun _ _ ↦ max cbPerp0 0 + max cQ 0 * max 0 dBar, continuous_const, continuous_const,
    continuous_const, continuous_const, continuous_const, continuous_const, fun z hz u hu ↦ ?_⟩
  refine satisfiesErrorBoundsAt_of_blockJacobian_ker_logNorm F R hPΦ hρ0 hρ1
    (le_max_right _ _) (le_max_right _ _)
    (add_nonneg (le_max_right _ _) (mul_nonneg (norm_nonneg P) (le_max_left 0 dBar)))
    (add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (le_max_left 0 dBar)))
    (fun ePar _ ↦ hΦ_c2 (z + ePar)) (fun ePar _ ePerp _ ↦ hF_diff u hu _)
    (fun ePar hePar ↦ (le_abs_self _).trans (by
      simpa only [Function.comp_def, Real.norm_eq_abs] using
        hcμPar (z, u, ePar) ⟨hz, hu, by simpa [Metric.mem_closedBall] using hePar⟩))
    (fun ePar hePar ↦
      (hcγPerpPar (z, u, ePar) ⟨hz, hu, by simpa [Metric.mem_closedBall] using hePar⟩).trans
        (le_max_left _ _))
    (fun ePar hePar ePerp hePerp ↦
      (hcγParPerp (z, u, ePar, ePerp) ⟨hz, hu, by simpa [Metric.mem_closedBall] using hePar,
        by simpa [Metric.mem_closedBall] using hePerp⟩).trans (le_max_left _ _))
    (fun ePar hePar ePerp hePerp ↦ (le_abs_self _).trans (by
      simpa only [Function.comp_def, Real.norm_eq_abs, Qker] using
        hcμPerp (z, u, ePar, ePerp) ⟨hz, hu, by simpa [Metric.mem_closedBall] using hePar,
          by simpa [Metric.mem_closedBall] using hePerp⟩))
    (fun ePar hePar ↦ by
      have h0_bd : ‖tangentialDrift P Φ F R z u 0 0‖ ≤ cbPar0 := by
        simpa only [tangentialDrift_def, add_zero, Function.comp_def, Pi.sub_apply,
          Function.uncurry_apply_pair] using hcbPar0 (z, u) ⟨hz, hu⟩
      have h1_bd : ‖transverseDrift P Φ F z u 0 0‖ ≤ cbPerp0 := by
        simpa only [transverseDrift_def, add_zero, Function.comp_def] using hcbPerp0 (z, u) ⟨hz, hu⟩
      have hQ_bd : ‖obliqueProj P Φ (z + ePar)‖ ≤ cQ := by
        simpa only [Function.comp_def] using hcQ (z, u, ePar)
          ⟨hz, hu, by simpa [Metric.mem_closedBall] using hePar⟩
      have hQ_d : ‖obliqueProj P Φ (z + ePar)‖ * dBar ≤ max cQ 0 * max 0 dBar := by
        by_cases hd : 0 ≤ dBar
        · rw [max_eq_right hd]
          exact mul_le_mul_of_nonneg_right (hQ_bd.trans (le_max_left _ _)) hd
        · rw [max_eq_left (le_of_not_ge hd), mul_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (le_of_not_ge hd)
      exact ⟨add_le_add (h0_bd.trans (le_max_left _ _))
          (mul_le_mul_of_nonneg_left (le_max_right 0 dBar) (norm_nonneg P)),
        add_le_add (h1_bd.trans (le_max_left _ _)) hQ_d⟩)

/-! ### 5. Spectral Logarithmic Norm Formula and Sampled Covering Envelopes -/
section SpectralAndCovering

/-- Linear-isometric invariance of `ContinuousLinearMap.logNorm`: for any linear isometry
equivalence `e : E ≃ₗᵢ[ℝ] F` and `T : E →L[ℝ] E`, conjugating `T` by `e` preserves `logNorm`. -/
theorem logNorm_conj_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) :
    (((e.toContinuousLinearEquiv : E →L[ℝ] F).comp T).comp
      (e.symm.toContinuousLinearEquiv : F →L[ℝ] E)).logNorm = T.logNorm := by
  let eL : E →L[ℝ] F := e.toContinuousLinearEquiv
  let eR : F →L[ℝ] E := e.symm.toContinuousLinearEquiv
  have hop_norm (A : E →L[ℝ] E) : ‖(eL.comp A).comp eR‖ = ‖A‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
      change ‖e (A (e.symm y))‖ ≤ ‖A‖ * ‖y‖
      rw [e.norm_map]
      exact (A.le_opNorm (e.symm y)).trans_eq (by rw [e.symm.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ((eL.comp A).comp eR)) fun x ↦ ?_
      have hx : A x = e.symm (((eL.comp A).comp eR) (e x)) := by simp [eL, eR]
      rw [hx, e.symm.norm_map]
      exact (((eL.comp A).comp eR).le_opNorm (e x)).trans_eq (by rw [e.norm_map])
  have hid_eq : (1 : F →L[ℝ] F) = (eL.comp (1 : E →L[ℝ] E)).comp eR := by
    ext y; simp [eL, eR]
  have hshift (h : ℝ) : (1 : F →L[ℝ] F) + h • ((eL.comp T).comp eR) =
      (eL.comp ((1 : E →L[ℝ] E) + h • T)).comp eR := by
    ext y; simp [eL, eR]
  rw [ContinuousLinearMap.logNorm_eq_sInf, ContinuousLinearMap.logNorm_eq_sInf]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_Ioi]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  rw [hshift h, hop_norm ((1 : E →L[ℝ] E) + h • T), hid_eq, hop_norm (1 : E →L[ℝ] E)]

/-- Euclidean spectral logarithmic norm formula for `Matrix.toEuclideanCLM`:
$\mu_2(A) = \tfrac{1}{2}\lambda_{\max}(A + A^\top)$ (line 271). -/
theorem logNorm_toEuclideanCLM_eq_half_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).logNorm =
      (1 / 2 : ℝ) * (Matrix.isHermitian_add_transpose A).maxEigenvalue := by
  rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A = Matrix.toLpCLM 2 A by
      ext x i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.toLpCLM_apply],
    ← Matrix.lpLogNorm_def]
  exact Matrix.lpLogNorm_two_eq_half_maxEigenvalue A

/-- Euclidean spectral logarithmic norm formula for `Matrix.toEuclideanLin` (line 271):
$\mu_2(A) = \tfrac{1}{2}\lambda_{\max}(A + A^\top)$. -/
theorem logNorm_euclidean_eq_half_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n ℝ) :
    A.toEuclideanLin.toContinuousLinearMap.logNorm =
      (1 / 2 : ℝ) * (Matrix.isHermitian_add_transpose A).maxEigenvalue := by
  have heq : A.toEuclideanLin.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    ext x i; rfl
  rw [heq]
  exact logNorm_toEuclideanCLM_eq_half_maxEigenvalue A

/-- Spectral logarithmic norm formula on any finite-dimensional real inner-product space $H$ via
an orthonormal basis $b$: $\mu_2(T) = \tfrac{1}{2}\lambda_{\max}(A + A^\top)$ where
$A = \mathrm{toMatrix}_{b, b}(T)$. -/
theorem logNorm_orthonormalBasis_eq_half_maxEigenvalue {n H : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : OrthonormalBasis n ℝ H)
    (T : H →L[ℝ] H) :
    T.logNorm = (1 / 2 : ℝ) *
      (Matrix.isHermitian_add_transpose
        (LinearMap.toMatrix b.toBasis b.toBasis (T : H →ₗ[ℝ] H))).maxEigenvalue := by
  let A := LinearMap.toMatrix b.toBasis b.toBasis (T : H →ₗ[ℝ] H)
  have hconj : (((b.repr.toContinuousLinearEquiv : H →L[ℝ] EuclideanSpace ℝ n).comp T).comp
      (b.repr.symm.toContinuousLinearEquiv : EuclideanSpace ℝ n →L[ℝ] H)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    have hrepr : ∀ (v : H) (i : n), (b.toBasis.repr v) i = ⟪b i, v⟫_ℝ := fun v i ↦ by
      have hsum : v = ∑ k, (b.toBasis.repr v k) • b k := by
        simpa only [OrthonormalBasis.coe_toBasis, Module.Basis.equivFun_apply] using
          (b.toBasis.sum_equivFun v).symm
      conv_rhs => rw [hsum]
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      · intro k _ hki
        rw [real_inner_smul_right, b.orthonormal.2 hki.symm, mul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    ext x i
    have hxs : b.repr.symm x = ∑ j, x.ofLp j • b j := by
      rw [← b.sum_repr' (b.repr.symm x)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← b.repr_apply_apply (b.repr.symm x) j, b.repr.apply_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, b.repr_apply_apply]
    rw [hxs, map_sum, inner_sum]
    simp only [map_smul, real_inner_smul_right]
    change ∑ j, x.ofLp j * ⟪b i, T (b j)⟫_ℝ = (A *ᵥ x.ofLp) i
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hA : A i j = ⟪b i, T (b j)⟫_ℝ := by
      dsimp only [A]; rw [LinearMap.toMatrix_apply]
      simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
      exact hrepr (T (b j)) i
    rw [hA, mul_comm]
  rw [← logNorm_conj_linearIsometryEquiv b.repr T, hconj]
  exact logNorm_toEuclideanCLM_eq_half_maxEigenvalue A

/-- **Sampled Lipschitz covering-margin envelope** (Footnote 2 `\label{fn:cover}`): if $f$ and $g$
are $L$- and $L_g$-Lipschitz on $S$, $\{s_i\}_{i \in I} \subseteq S$ is an $r$-net covering $S$,
and $f(s_i) + (L + L_g) r \le g(s_i)$ at every sample $i \in I$, then $f(x) \le g(x)$ everywhere
on $S$. -/
theorem covering_envelope_of_lipschitz {α I : Type*} [PseudoMetricSpace α] {S : Set α}
    {s : I → α} {r : ℝ} {L Lg : NNReal} {f g : α → ℝ} (hf : LipschitzOnWith L f S)
    (hg : LipschitzOnWith Lg g S) (hs : ∀ i, s i ∈ S)
    (hcov : ∀ x ∈ S, ∃ i, dist x (s i) ≤ r)
    (hsample : ∀ i, f (s i) + ((L : ℝ) + (Lg : ℝ)) * r ≤ g (s i)) :
    ∀ x ∈ S, f x ≤ g x := by
  intro x hx
  obtain ⟨i, hdist⟩ := hcov x hx
  have hfx : f x - f (s i) ≤ (L : ℝ) * r := by
    have hd := hf.dist_le_mul x hx (s i) (hs i)
    rw [Real.dist_eq] at hd
    exact (le_abs_self _).trans
      (hd.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg L)))
  have hgx : g (s i) - g x ≤ (Lg : ℝ) * r := by
    have hd := hg.dist_le_mul (s i) (hs i) x hx
    rw [Real.dist_eq, dist_comm (s i) x] at hd
    exact (le_abs_self _).trans
      (hd.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg Lg)))
  linarith [hsample i]

/-- **Sampled constant Lipschitz covering-margin bound** (Footnote 2 `\label{fn:cover}`): if $f$
is $L$-Lipschitz on $S$, $\{s_i\}_{i \in I} \subseteq S$ is an $r$-net covering $S$, and
$f(s_i) + L r \le c$ at every sample $i \in I$, then $f(x) \le c$ everywhere on $S$. -/
theorem covering_const_envelope_of_lipschitz {α I : Type*} [PseudoMetricSpace α] {S : Set α}
    {s : I → α} {r c : ℝ} {L : NNReal} {f : α → ℝ} (hf : LipschitzOnWith L f S)
    (hs : ∀ i, s i ∈ S) (hcov : ∀ x ∈ S, ∃ i, dist x (s i) ≤ r)
    (hsample : ∀ i, f (s i) + (L : ℝ) * r ≤ c) :
    ∀ x ∈ S, f x ≤ c :=
  covering_envelope_of_lipschitz (Lg := 0) hf
    (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp) hs hcov fun i ↦ by
      simpa only [NNReal.coe_zero, add_zero] using hsample i

end SpectralAndCovering

end Papers.arxiv_2610_19250
