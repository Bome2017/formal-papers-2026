module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2604_22055.Defs
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Tubular Geometry, Normal Coordinates, and Second-Order Taylor Remainder

Formalizes Section 4.1 and the second-order Taylor remainder
`\xi(q + \nabla\xi(q) v) = G(q) v + R(q, v)` of `arXiv:2604.22055v1` on canonical
`Metric` (`unpSet`, `metricProjSet`, `nearestPointProj`, `federerReachEdist`,
`federerNormalCone`) and `TauCeti` (`IsSliceChart`) carriers.

## Main declarations

- `Papers.arxiv_2604_22055.tubularProj`,
  `Papers.arxiv_2604_22055.tubularNormalCoord`: nearest-point manifold projection `P(x)`
  and normal bundle coordinate `v(x) = G(P(x))⁻¹ Dξ(P(x))(x - P(x))`.
- `Papers.arxiv_2604_22055.norm_fderiv_fderiv_le_of_hessian_bound`,
  `Papers.arxiv_2604_22055.norm_sub_fderiv_le_of_ball_hessian_bound`,
  `Papers.arxiv_2604_22055.norm_constraint_normalBundleInv_sub_gramOp_le`: second-order
  derivative bound and Taylor remainder `‖ξ(q + ∇ξ(q)v) - G(q)v‖ ≤ C (√m + 1) ‖∇ξ(q)v‖²`.
- `Papers.arxiv_2604_22055.isBilateralTangentSubspace_implicitManifold`,
  `Papers.arxiv_2604_22055.federerNormalCone_implicitManifold`: bilateral tangent subspace
  `T_q^* M` and Federer normal cone `N_q M = Range(∇ξ(q))` at every regular point `q ∈ M`.
- `Papers.arxiv_2604_22055.local_tubular_neighborhood`: Theorem 4.1,
  local uniqueness, smoothness, and diffeomorphic normal bundle coordinates.
- `uniform_global_tubular_domain`: repaired Proposition 4.1, positive Federer reach and global
  `C^∞` tubular diffeomorphism.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), and Section 4.2 Taylor expansion of `ξ`.

## Formalization Notes

Proposition 4.1 additionally assumes `AmbientHessianAssumptions ξ`
on noncompact manifolds, characterizes the tubular image via `‖∇ξ(q) v‖ < τ` rather than
`‖v‖ < τ` unless `‖Dξ‖` is uniformly bounded on `M`, and uses `√m + 1` in curvature bounds so
denominators remain nonzero when `m = 0`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

section TubularMaps

variable {n m : ℕ}

/-- Nearest-point projection `P(x) = π_M(x)` onto the implicit manifold `M = {q | ξ q = 0}`. -/
noncomputable def tubularProj (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  nearestPointProj (implicitManifold ξ) x

lemma tubularProj_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tubularProj ξ x = nearestPointProj (implicitManifold ξ) x := by
  rfl

/-- Normal bundle coordinate `v(x) = G(P(x))⁻¹ Dξ(P(x)) (x - P(x))` associated with the
nearest-point projection `P(x)`. -/
noncomputable def tubularNormalCoord (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  gramOpInv ξ (nearestPointProj (implicitManifold ξ) x)
    (fderiv ℝ ξ (nearestPointProj (implicitManifold ξ) x)
      (x - nearestPointProj (implicitManifold ξ) x))

lemma tubularNormalCoord_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tubularNormalCoord ξ x =
      gramOpInv ξ (nearestPointProj (implicitManifold ξ) x)
        (fderiv ℝ ξ (nearestPointProj (implicitManifold ξ) x)
          (x - nearestPointProj (implicitManifold ξ) x)) := by
  rfl

lemma tubularNormalCoord_eq_tubularProj
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tubularNormalCoord ξ x =
      gramOpInv ξ (tubularProj ξ x) (fderiv ℝ ξ (tubularProj ξ x) (x - tubularProj ξ x)) := by
  rw [tubularNormalCoord_def, tubularProj_def]

lemma tubularProj_mem_of_mem_unpSet
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unpSet (implicitManifold ξ)) :
    tubularProj ξ x ∈ implicitManifold ξ := by
  rw [tubularProj_def]
  exact nearestPointProj_mem_of_mem_unpSet hx

@[simp]
lemma tubularProj_of_mem {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ implicitManifold ξ) :
    tubularProj ξ q = q := by
  rw [tubularProj_def]
  exact nearestPointProj_of_mem hq

@[simp]
lemma tubularNormalCoord_of_mem {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ implicitManifold ξ) :
    tubularNormalCoord ξ q = 0 := by
  rw [tubularNormalCoord_eq_tubularProj, tubularProj_of_mem hq, sub_self, map_zero, map_zero]

lemma normalGrad_tubularNormalCoord_eq
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unpSet (implicitManifold ξ))
    (hnorm : x - tubularProj ξ x ∈ normalSpace ξ (tubularProj ξ x)) :
    normalGrad ξ (tubularProj ξ x) (tubularNormalCoord ξ x) = x - tubularProj ξ x := by
  have hq : tubularProj ξ x ∈ implicitManifold ξ := tubularProj_mem_of_mem_unpSet hx
  obtain ⟨v, hv⟩ := mem_normalSpace_iff.mp hnorm
  rw [tubularNormalCoord_eq_tubularProj, ← hv, ← gramOp_apply, gramOpInv_gramOp_apply hξ hq]

lemma normalBundleInv_tubularProj_tubularNormalCoord
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unpSet (implicitManifold ξ))
    (hnorm : x - tubularProj ξ x ∈ normalSpace ξ (tubularProj ξ x)) :
    normalBundleInv ξ (tubularProj ξ x, tubularNormalCoord ξ x) = x := by
  rw [normalBundleInv_def, normalGrad_tubularNormalCoord_eq hξ hx hnorm, add_sub_cancel]

lemma tubularNormalCoord_normalBundleInv_eq
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) {v : EuclideanSpace ℝ (Fin m)}
    (hproj : tubularProj ξ (normalBundleInv ξ (q, v)) = q) :
    tubularNormalCoord ξ (normalBundleInv ξ (q, v)) = v := by
  rw [tubularNormalCoord_eq_tubularProj, hproj, normalBundleInv_def, add_sub_cancel_left,
    ← gramOp_apply, gramOpInv_gramOp_apply hξ hq]

lemma norm_lt_div_sqrt_of_norm_normalGrad_lt
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    {q : EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin m)}
    (hlb : c * ‖v‖ ^ 2 ≤ ‖normalGrad ξ q v‖ ^ 2) (hv : ‖normalGrad ξ q v‖ < τ) :
    ‖v‖ < τ / Real.sqrt c := by
  have hsq : (Real.sqrt c * ‖v‖) ^ 2 < τ ^ 2 := by
    calc (Real.sqrt c * ‖v‖) ^ 2
      _ = c * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]
      _ ≤ ‖normalGrad ξ q v‖ ^ 2 := hlb
      _ < τ ^ 2 := by gcongr
  have hmul : Real.sqrt c * ‖v‖ < τ := by nlinarith [norm_nonneg v, Real.sqrt_nonneg c]
  exact (lt_div_iff₀' (Real.sqrt_pos.mpr hc)).mpr hmul

end TubularMaps

section TaylorAndHessian

variable {n m : ℕ}

private noncomputable def adjointCLM {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) where
  toFun A := A.adjoint
  map_add' A B := map_add ContinuousLinearMap.adjoint A B
  map_smul' r A := by
    simp only [RingHom.id_apply]
    exact (map_smulₛₗ ContinuousLinearMap.adjoint r A).trans (by simp)
  cont := ContinuousLinearMap.adjoint.continuous

private noncomputable def postcompProjCLM (i : Fin m) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ℝ
    (EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma coordConstraint_eq_comp
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    coordConstraint ξ i = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ ξ :=
  funext fun x ↦ coordConstraint_apply ξ i x

private lemma contDiff_normalGrad
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) :
    ContDiff ℝ (⊤ : ℕ∞) (normalGrad ξ) := by
  have hfun : normalGrad ξ = fun q ↦ adjointCLM (fderiv ℝ ξ q) :=
    funext fun q ↦ normalGrad_def ξ q
  rw [hfun]
  exact adjointCLM.contDiff.comp (hξ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by norm_num))

private lemma hasFDerivAt_normalGrad
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ x) :
    HasFDerivAt (normalGrad ξ) (adjointCLM.comp (fderiv ℝ (fderiv ℝ ξ) x)) x := by
  have hfun : normalGrad ξ = fun q ↦ adjointCLM (fderiv ℝ ξ q) :=
    funext fun q ↦ normalGrad_def ξ q
  rw [hfun]
  have hdf : DifferentiableAt ℝ (fderiv ℝ ξ) x :=
    (hξ.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
  exact adjointCLM.hasFDerivAt.comp x hdf.hasFDerivAt

private lemma norm_fderiv_normalGrad_apply_le
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ x)
    (h : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (normalGrad ξ) x h u‖ ≤ ‖fderiv ℝ (fderiv ℝ ξ) x‖ * ‖h‖ * ‖u‖ := by
  rw [(hasFDerivAt_normalGrad hξ).fderiv]
  calc ‖((adjointCLM (fderiv ℝ (fderiv ℝ ξ) x h)) u)‖
    _ ≤ ‖adjointCLM (fderiv ℝ (fderiv ℝ ξ) x h)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fderiv ℝ ξ) x h‖ * ‖u‖ := by
        rw [show ‖adjointCLM (fderiv ℝ (fderiv ℝ ξ) x h)‖ = ‖fderiv ℝ (fderiv ℝ ξ) x h‖ from
          LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _]
    _ ≤ (‖fderiv ℝ (fderiv ℝ ξ) x‖ * ‖h‖) * ‖u‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _

private lemma fderiv_fderiv_coordConstraint_eq
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hξ : ContDiffAt ℝ 2 ξ x) (i : Fin m)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fderiv ℝ ξ) x u v) i =
      ⟪fderiv ℝ (gradient (coordConstraint ξ i)) x u, v⟫_ℝ := by
  have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ξ y := by
    have hc1 := (hξ.of_le (m := (1 : WithTop ℕ∞)) (by norm_num)).eventually (by norm_num)
    filter_upwards [hc1] with y hy
    exact hy.differentiableAt one_ne_zero
  have hdf : DifferentiableAt ℝ (fderiv ℝ ξ) x :=
    (hξ.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
  have hcomp_ev : fderiv ℝ (coordConstraint ξ i) =ᶠ[𝓝 x]
      fun y ↦ postcompProjCLM i (fderiv ℝ ξ y) := by
    filter_upwards [hdiff_ev] with y hy
    have hfd : HasFDerivAt (coordConstraint ξ i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ ξ y)) y := by
      rw [coordConstraint_eq_comp]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hy.hasFDerivAt
    rw [hfd.fderiv, postcompProjCLM, ContinuousLinearMap.compL_apply]
  have hsnd_eq : fderiv ℝ (fderiv ℝ (coordConstraint ξ i)) x =
      (postcompProjCLM i).comp (fderiv ℝ (fderiv ℝ ξ) x) :=
    (hcomp_ev.fderiv_eq).trans ((postcompProjCLM i).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_eq : fderiv ℝ (gradient (coordConstraint ξ i)) x =
      L.comp (fderiv ℝ (fderiv ℝ (coordConstraint ξ i)) x) := by
    have hgf : gradient (coordConstraint ξ i) = L ∘ fderiv ℝ (coordConstraint ξ i) := rfl
    have hc2 : ContDiffAt ℝ 2 (coordConstraint ξ i) x := by
      rw [coordConstraint_eq_comp]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hξ
    have hdf_coord : DifferentiableAt ℝ (fderiv ℝ (coordConstraint ξ i)) x :=
      (hc2.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
    rw [hgf, (L.hasFDerivAt.comp x hdf_coord.hasFDerivAt).fderiv]
  have hdual : ⟪fderiv ℝ (gradient (coordConstraint ξ i)) x u, v⟫_ℝ =
      fderiv ℝ (fderiv ℝ (coordConstraint ξ i)) x u v := by
    rw [hgrad_eq, ContinuousLinearMap.comp_apply]
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fderiv ℝ (coordConstraint ξ i)) x u), v⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]
  rw [hdual, hsnd_eq, ContinuousLinearMap.comp_apply, postcompProjCLM,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- Second-order Fréchet derivative operator-norm bound from coordinate Hessian bounds:
`‖D²ξ(x)‖ ≤ C * √m`. -/
theorem norm_fderiv_fderiv_le_sqrt_mul
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 ≤ C)
    (hξ : ContDiffAt ℝ 2 ξ x)
    (hH : ∀ i : Fin m, ‖fderiv ℝ (gradient (coordConstraint ξ i)) x‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ξ) x‖ ≤ C * Real.sqrt m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (Real.sqrt_nonneg m)) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg m)) (norm_nonneg u)) fun v ↦ ?_
  have hsq : ‖fderiv ℝ (fderiv ℝ ξ) x u v‖ ^ 2 ≤ (C * Real.sqrt m * ‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin m, (fderiv ℝ (fderiv ℝ ξ) x u v i) ^ 2
      _ ≤ ∑ _i : Fin m, (C * ‖u‖ * ‖v‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcoord : |fderiv ℝ (fderiv ℝ ξ) x u v i| ≤ C * ‖u‖ * ‖v‖ := by
            rw [fderiv_fderiv_coordConstraint_eq hξ i u v]
            calc |⟪fderiv ℝ (gradient (coordConstraint ξ i)) x u, v⟫_ℝ|
              _ ≤ ‖fderiv ℝ (gradient (coordConstraint ξ i)) x u‖ * ‖v‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ ‖fderiv ℝ (gradient (coordConstraint ξ i)) x‖ * ‖u‖ * ‖v‖ := by
                  gcongr
                  exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ C * ‖u‖ * ‖v‖ := by
                  gcongr
                  exact hH i
          rw [← sq_abs (fderiv ℝ (fderiv ℝ ξ) x u v i)]
          exact sq_le_sq' (by linarith [abs_nonneg (fderiv ℝ (fderiv ℝ ξ) x u v i)]) hcoord
      _ = (m : ℝ) * (C * ‖u‖ * ‖v‖) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (C * Real.sqrt m * ‖u‖ * ‖v‖) ^ 2 := by
          have hm : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
          nlinarith
  have hnonneg : 0 ≤ C * Real.sqrt m * ‖u‖ * ‖v‖ := by positivity
  nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ ξ) x u v)]

/-- Positive-denominator second-order derivative bound `‖D²ξ(x)‖ ≤ C * (√m + 1)`. -/
theorem norm_fderiv_fderiv_le_of_hessian_bound
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 ≤ C)
    (hξ : ContDiffAt ℝ 2 ξ x)
    (hH : ∀ i : Fin m, ‖fderiv ℝ (gradient (coordConstraint ξ i)) x‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ξ) x‖ ≤ C * (Real.sqrt m + 1) :=
  (norm_fderiv_fderiv_le_sqrt_mul hC hξ hH).trans (by nlinarith)

/-- Second-order Taylor remainder bound on an open ball where coordinate Hessians are bounded
by `C`: `‖ξ(y) - ξ(q) - Dξ(q)(y - q)‖ ≤ C * (√m + 1) * ‖y - q‖²`. -/
theorem norm_sub_fderiv_le_of_ball_hessian_bound
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q y : EuclideanSpace ℝ (Fin n)} {R C : ℝ} (hC : 0 ≤ C)
    (hξ : ∀ z ∈ ball q R, ContDiffAt ℝ 2 ξ z)
    (hH : ∀ z ∈ ball q R, ∀ i : Fin m, ‖fderiv ℝ (gradient (coordConstraint ξ i)) z‖ ≤ C)
    (hy : y ∈ ball q R) :
    ‖ξ y - ξ q - fderiv ℝ ξ q (y - q)‖ ≤ C * (Real.sqrt m + 1) * ‖y - q‖ ^ 2 := by
  have hR : 0 < R := (dist_nonneg (x := y) (y := q)).trans_lt (mem_ball.mp hy)
  have hqB : q ∈ ball q R := mem_ball_self hR
  have hseg : segment ℝ q y ⊆ ball q R := (convex_ball q R).segment_subset hqB hy
  have hdiff_ξ : ∀ z ∈ segment ℝ q y, DifferentiableAt ℝ ξ z := fun z hz ↦
    (hξ z (hseg hz)).differentiableAt (by norm_num)
  have hbound_df : ∀ z ∈ segment ℝ q y,
      ‖fderiv ℝ ξ z - fderiv ℝ ξ q‖ ≤ C * (Real.sqrt m + 1) * ‖y - q‖ := by
    intro z hz
    have hdiff_df : ∀ w ∈ ball q R, DifferentiableAt ℝ (fderiv ℝ ξ) w := fun w hw ↦
      ((hξ w hw).fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
    have hnorm_d2 : ∀ w ∈ ball q R, ‖fderiv ℝ (fderiv ℝ ξ) w‖ ≤ C * (Real.sqrt m + 1) :=
      fun w hw ↦ norm_fderiv_fderiv_le_of_hessian_bound hC (hξ w hw) (hH w hw)
    have hmv := (convex_ball q R).norm_image_sub_le_of_norm_fderiv_le hdiff_df hnorm_d2 hqB
      (hseg hz)
    have hzq : ‖z - q‖ ≤ ‖y - q‖ := by
      rcases (segment_eq_image ℝ q y).subset hz with ⟨t, ht, rfl⟩
      have heq : (fun s ↦ (1 - s) • q + s • y) t - q = t • (y - q) := by module
      rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact hmv.trans (mul_le_mul_of_nonneg_left hzq (by positivity))
  have htay := (convex_segment q y).norm_image_sub_le_of_norm_fderiv_le' hdiff_ξ hbound_df
    (left_mem_segment ℝ q y) (right_mem_segment ℝ q y)
  simpa only [mul_assoc, sq] using htay

/-- Second-order Taylor expansion along normal rays `q + ∇ξ(q)v`:
`‖ξ(q + ∇ξ(q)v) - G(q)v‖ ≤ C * (√m + 1) * ‖∇ξ(q)v‖²`. -/
theorem norm_constraint_normalBundleInv_sub_gramOp_le
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin m)}
    {R C : ℝ} (hC : 0 ≤ C) (hq : q ∈ implicitManifold ξ)
    (hξ : ∀ z ∈ ball q R, ContDiffAt ℝ 2 ξ z)
    (hH : ∀ z ∈ ball q R, ∀ i : Fin m, ‖fderiv ℝ (gradient (coordConstraint ξ i)) z‖ ≤ C)
    (hv : ‖normalGrad ξ q v‖ < R) :
    ‖ξ (normalBundleInv ξ (q, v)) - gramOp ξ q v‖ ≤
      C * (Real.sqrt m + 1) * ‖normalGrad ξ q v‖ ^ 2 := by
  have hy : normalBundleInv ξ (q, v) ∈ ball q R := by
    rw [mem_ball, dist_eq_norm, normalBundleInv_def, add_sub_cancel_left]
    exact hv
  have h := norm_sub_fderiv_le_of_ball_hessian_bound hC hξ hH hy
  have hq0 : ξ q = 0 := (mem_implicitManifold_iff).mp hq
  rw [hq0, sub_zero, normalBundleInv_def] at h
  dsimp only at h
  rw [add_sub_cancel_left, ← gramOp_apply] at h
  rw [normalBundleInv_def]
  exact h

/-- Second-order Taylor remainder bound in terms of `‖v‖²` when `‖Dξ(q)‖ ≤ B`. -/
theorem norm_constraint_normalBundleInv_sub_gramOp_le_of_norm_fderiv_le
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin m)}
    {R C B : ℝ} (hC : 0 ≤ C) (hq : q ∈ implicitManifold ξ)
    (hξ : ∀ z ∈ ball q R, ContDiffAt ℝ 2 ξ z)
    (hH : ∀ z ∈ ball q R, ∀ i : Fin m, ‖fderiv ℝ (gradient (coordConstraint ξ i)) z‖ ≤ C)
    (hgrad : ‖fderiv ℝ ξ q‖ ≤ B) (hv : ‖normalGrad ξ q v‖ < R) :
    ‖ξ (normalBundleInv ξ (q, v)) - gramOp ξ q v‖ ≤
      C * (Real.sqrt m + 1) * B ^ 2 * ‖v‖ ^ 2 := by
  have h := norm_constraint_normalBundleInv_sub_gramOp_le hC hq hξ hH hv
  have hng : ‖normalGrad ξ q v‖ ≤ B * ‖v‖ := by
    calc ‖normalGrad ξ q v‖
      _ ≤ ‖normalGrad ξ q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ ξ q‖ * ‖v‖ := by
          rw [normalGrad_def, LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
      _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right hgrad (norm_nonneg v)
  have hsq : ‖normalGrad ξ q v‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by gcongr
  calc ‖ξ (normalBundleInv ξ (q, v)) - gramOp ξ q v‖
    _ ≤ C * (Real.sqrt m + 1) * ‖normalGrad ξ q v‖ ^ 2 := h
    _ ≤ C * (Real.sqrt m + 1) * (B * ‖v‖) ^ 2 := by gcongr
    _ = C * (Real.sqrt m + 1) * B ^ 2 * ‖v‖ ^ 2 := by ring

/-- Global ambient version of the second-order Taylor remainder bound under
`ConstraintAssumptions` and `AmbientHessianAssumptions`. -/
theorem norm_constraint_normalBundleInv_sub_gramOp_le_of_ambient
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ) :
    ∃ R₀ > 0, ∃ C₁ > 0, ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < R₀ →
      ‖ξ (normalBundleInv ξ (q, v)) - gramOp ξ q v‖ ≤
        C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q v‖ ^ 2 := by
  obtain ⟨R₀, hR₀, C₁, hC₁, hH⟩ := hamb.exists_tube_hessian_bound
  refine ⟨R₀, hR₀, C₁, hC₁, fun q hq v hv ↦ ?_⟩
  refine norm_constraint_normalBundleInv_sub_gramOp_le hC₁.le hq
    (fun z _ ↦ (hξ.smooth.contDiffAt).of_le (by simp))
    (fun z hz i ↦ hH z ?_ i) hv
  rw [mem_tubularDomain_iff]
  exact (infDist_le_dist_of_mem hq).trans_lt (mem_ball.mp hz)

end TaylorAndHessian

section TangentAndNormalCone

variable {n m : ℕ}

lemma cotangentSpace_eq_ker (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    cotangentSpace ξ q = (fderiv ℝ ξ q).ker := by
  ext w
  rw [mem_cotangentSpace_iff]
  exact LinearMap.mem_ker.symm

lemma surjective_fderiv_of_mem {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    Function.Surjective (fderiv ℝ ξ q) := by
  intro w
  refine ⟨normalGrad ξ q (gramOpInv ξ q w), ?_⟩
  rw [← gramOp_apply, gramOp_gramOpInv_apply hξ hq w]

lemma range_fderiv_eq_top_of_mem {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    (fderiv ℝ ξ q).range = ⊤ :=
  LinearMap.range_eq_top.mpr (surjective_fderiv_of_mem hξ hq)

/-- Existence of a `C^∞` ambient slice chart flattening `implicitManifold ξ` onto
`cotangentSpace ξ q` near any `q ∈ implicitManifold ξ`. -/
theorem exists_isSliceChart_implicitManifold
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      q ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt ℝ (⊤ : ℕ∞) e z) ∧
      (∀ z ∈ e.target, ContDiffAt ℝ (⊤ : ℕ∞) e.symm z) ∧
      TauCeti.IsSliceChart e (cotangentSpace ξ q : Set (EuclideanSpace ℝ (Fin n)))
        (implicitManifold ξ) := by
  have hf : HasStrictFDerivAt ξ (fderiv ℝ ξ q) q :=
    (hξ.smooth.contDiffAt (x := q)).hasStrictFDerivAt_fderiv (by simp)
  have hker : (fderiv ℝ ξ q).ker.ClosedComplemented :=
    ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _
  obtain ⟨e, hq_src, _, he_smooth, he_symm, hslice⟩ :=
    hf.exists_isSliceChart_preimage_zero (range_fderiv_eq_top_of_mem hξ hq) hker isOpen_univ
      (mem_univ q) (fun z _ ↦ hξ.smooth.contDiffAt)
  have hpre : ξ ⁻¹' {0} = implicitManifold ξ := by
    ext x
    simp [mem_implicitManifold_iff]
  rw [← cotangentSpace_eq_ker, hpre] at hslice
  exact ⟨e, hq_src, he_smooth, he_symm, hslice⟩

/-- At every point `q ∈ M` under `ConstraintAssumptions`, `cotangentSpace ξ q` is a bilateral
tangent subspace to `M`. -/
theorem isBilateralTangentSubspace_implicitManifold
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    IsBilateralTangentSubspace (implicitManifold ξ) q (cotangentSpace ξ q) := by
  obtain ⟨e, hq_src, he_smooth, he_symm, hslice⟩ := exists_isSliceChart_implicitManifold hξ hq
  let K := cotangentSpace ξ q
  let u₀ : K := ⟨e q, (hslice.mem_iff hq_src).mp hq⟩
  let g : K → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u : EuclideanSpace ℝ (Fin n))
  let ψ : EuclideanSpace ℝ (Fin n) → K := fun y ↦ K.orthogonalProjectionOnto (e y)
  have hmem_ev : ∀ᶠ u : K in 𝓝 u₀, (u : EuclideanSpace ℝ (Fin n)) ∈ e.target :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (e.map_source hq_src))
  have hg_mem : ∀ᶠ u : K in 𝓝 u₀, g u ∈ implicitManifold ξ := by
    filter_upwards [hmem_ev] with u hu
    rw [hslice.mem_iff (e.map_target hu)]
    change e (e.symm (u : EuclideanSpace ℝ (Fin n))) ∈ (K : Set _)
    rw [e.right_inv hu]
    exact u.2
  have hg0 : g u₀ = q := e.left_inv hq_src
  let L : K →L[ℝ] EuclideanSpace ℝ (Fin n) := (fderiv ℝ e.symm (e q)).comp K.subtypeL
  let Lψ : EuclideanSpace ℝ (Fin n) →L[ℝ] K := K.orthogonalProjectionOnto.comp (fderiv ℝ e q)
  have hg_fderiv : HasFDerivAt g L u₀ :=
    ((he_symm (e q) (e.map_source hq_src)).differentiableAt (by simp)).hasFDerivAt.comp u₀
      K.subtypeL.hasFDerivAt
  have hψ_fderiv : HasFDerivAt ψ Lψ q :=
    K.orthogonalProjectionOnto.hasFDerivAt.comp q
      ((he_smooth q hq_src).differentiableAt (by simp)).hasFDerivAt
  have hret : ∀ y ∈ implicitManifold ξ ∩ e.source, g (ψ y) = y := by
    intro y ⟨hyM, hys⟩
    have hproj : (K.orthogonalProjectionOnto (e y) : EuclideanSpace ℝ (Fin n)) = e y :=
      congrArg Subtype.val
        (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e y, (hslice.mem_iff hys).mp hyM⟩)
    change e.symm (K.orthogonalProjectionOnto (e y) : EuclideanSpace ℝ (Fin n)) = y
    rw [hproj, e.left_inv hys]
  have hψq : ψ q = u₀ :=
    Subtype.ext (congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self u₀))
  have hcomp_id : Lψ.comp L = ContinuousLinearMap.id ℝ K := by
    have hψg_ev : ψ ∘ g =ᶠ[𝓝 u₀] id := by
      filter_upwards [hmem_ev] with u hu
      refine Subtype.ext ?_
      change (K.orthogonalProjectionOnto (e (e.symm (u : EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n)) = u
      rw [e.right_inv hu]
      exact congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self u)
    have hfd_comp : HasFDerivAt (ψ ∘ g) (Lψ.comp L) u₀ :=
      (hg0.symm ▸ hψ_fderiv).comp u₀ hg_fderiv
    exact (hfd_comp.congr_of_eventuallyEq hψg_ev.symm).unique (hasFDerivAt_id u₀)
  have hrange_le : LinearMap.range L.toLinearMap ≤ K := by
    have hξg_ev : ξ ∘ g =ᶠ[𝓝 u₀] fun _ ↦ (0 : EuclideanSpace ℝ (Fin m)) := by
      filter_upwards [hg_mem] with u hu
      exact (mem_implicitManifold_iff).mp hu
    have hξ_at : HasFDerivAt ξ (fderiv ℝ ξ q) (g u₀) :=
      hg0.symm ▸ ((hξ.smooth.contDiffAt (x := q)).differentiableAt (by simp)).hasFDerivAt
    have hzero : (fderiv ℝ ξ q).comp L = 0 :=
      ((hξ_at.comp u₀ hg_fderiv).congr_of_eventuallyEq hξg_ev.symm).unique
        (hasFDerivAt_const _ u₀)
    rintro _ ⟨w, rfl⟩
    rw [mem_cotangentSpace_iff]
    exact DFunLike.congr_fun hzero w
  have hLinj : Function.Injective L := fun w₁ w₂ hw ↦ by
    have := congrArg (fun z ↦ Lψ z) hw
    simpa [← ContinuousLinearMap.comp_apply, hcomp_id] using this
  have hrange_eq : LinearMap.range L.toLinearMap = K := by
    let L_in : K →ₗ[ℝ] K := L.toLinearMap.codRestrict K fun w ↦ hrange_le ⟨w, rfl⟩
    have hL_in_surj : Function.Surjective L_in :=
      LinearMap.surjective_of_injective fun w₁ w₂ hw ↦ hLinj (congrArg Subtype.val hw)
    refine le_antisymm hrange_le fun w hw ↦ ?_
    obtain ⟨u, hu⟩ := hL_in_surj ⟨w, hw⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  have hbil := isBilateralTangentSubspace_of_hasFDerivAt_retraction hg_fderiv hg0 hg_mem
    hψ_fderiv hψq (e.open_source.mem_nhds hq_src) hret
  rwa [hrange_eq] at hbil

/-- At every regular point `q ∈ M` under `ConstraintAssumptions`, Federer's normal cone equals
the linear normal space `normalSpace ξ q = Range(∇ξ(q))`. -/
theorem federerNormalCone_implicitManifold
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    federerNormalCone (implicitManifold ξ) q =
      (normalSpace ξ q : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [(isBilateralTangentSubspace_implicitManifold hξ hq).federerNormalCone_eq,
    orthogonal_cotangentSpace]

end TangentAndNormalCone

section TubularCharts

variable {n m : ℕ}

private lemma slice_normalBundleInv_chart
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q₀ : EuclideanSpace ℝ (Fin n)}
    (hq₀ : q₀ ∈ implicitManifold ξ)
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hq₀_src : q₀ ∈ e.source)
    (he_smooth : ∀ z ∈ e.source, ContDiffAt ℝ (⊤ : ℕ∞) e z)
    (he_symm : ∀ z ∈ e.target, ContDiffAt ℝ (⊤ : ℕ∞) e.symm z)
    (hslice : TauCeti.IsSliceChart e (cotangentSpace ξ q₀ : Set (EuclideanSpace ℝ (Fin n)))
      (implicitManifold ξ))
    {v₀ : EuclideanSpace ℝ (Fin m)}
    (hv₀ : ‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖ < 1) :
    let K₀ := cotangentSpace ξ q₀
    let u₀ : K₀ := ⟨e q₀, (hslice.mem_iff hq₀_src).mp hq₀⟩
    let γ : K₀ → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u : EuclideanSpace ℝ (Fin n))
    let Ψ : K₀ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ normalBundleInv ξ (γ p.1, p.2)
    ∃ Θ : OpenPartialHomeomorph (K₀ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)),
      (Θ : K₀ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) = Ψ ∧
      (u₀, v₀) ∈ Θ.source ∧
      Θ.source ⊆ (Subtype.val ⁻¹' e.target) ×ˢ univ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Θ.symm Θ.target := by
  intro K₀ u₀ γ Ψ
  let W₀ : Set K₀ := Subtype.val ⁻¹' e.target
  have hW₀ : IsOpen W₀ := e.open_target.preimage continuous_subtype_val
  have hu₀W : u₀ ∈ W₀ := e.map_source hq₀_src
  have hγ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) γ W₀ := fun u hu ↦
    ((he_symm (u : EuclideanSpace ℝ (Fin n)) hu).contDiffWithinAt).comp u
      K₀.subtypeL.contDiff.contDiffWithinAt (fun _ hz ↦ hz)
  have hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (W₀ ×ˢ univ) := by
    have hfun : Ψ = fun p ↦ γ p.1 + normalGrad ξ (γ p.1) p.2 :=
      funext fun p ↦ normalBundleInv_def ξ (γ p.1, p.2)
    rw [hfun]
    have hγ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : K₀ × EuclideanSpace ℝ (Fin m) ↦ γ p.1)
        (W₀ ×ˢ univ) :=
      hγ_smooth.comp contDiffOn_fst (fun _ hp ↦ hp.1)
    have hng₁ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : K₀ × EuclideanSpace ℝ (Fin m) ↦ normalGrad ξ (γ p.1)) (W₀ ×ˢ univ) :=
      (contDiff_normalGrad hξ.smooth).contDiffOn.comp hγ₁ (fun _ _ ↦ mem_univ _)
    exact hγ₁.add (hng₁.clm_apply contDiffOn_snd)
  have hγ_diff : HasFDerivAt γ ((fderiv ℝ e.symm (e q₀)).comp K₀.subtypeL) u₀ :=
    ((he_symm (e q₀) (e.map_source hq₀_src)).differentiableAt (by simp)).hasFDerivAt.comp u₀
      K₀.subtypeL.hasFDerivAt
  let L : K₀ →L[ℝ] EuclideanSpace ℝ (Fin n) := (fderiv ℝ e.symm (e q₀)).comp K₀.subtypeL
  have hγu₀ : γ u₀ = q₀ := e.left_inv hq₀_src
  have hmem_ev : ∀ᶠ u : K₀ in 𝓝 u₀, (u : EuclideanSpace ℝ (Fin n)) ∈ e.target :=
    hW₀.mem_nhds hu₀W
  have hrange_le : LinearMap.range L.toLinearMap ≤ K₀ := by
    have hξγ_ev : ξ ∘ γ =ᶠ[𝓝 u₀] fun _ ↦ (0 : EuclideanSpace ℝ (Fin m)) := by
      filter_upwards [hmem_ev] with u hu
      have hmem : γ u ∈ implicitManifold ξ := by
        rw [hslice.mem_iff (e.map_target hu)]
        change e (e.symm (u : EuclideanSpace ℝ (Fin n))) ∈ (K₀ : Set _)
        rw [e.right_inv hu]
        exact u.2
      exact (mem_implicitManifold_iff).mp hmem
    have hξ_at : HasFDerivAt ξ (fderiv ℝ ξ q₀) (γ u₀) :=
      hγu₀.symm ▸ ((hξ.smooth.contDiffAt (x := q₀)).differentiableAt (by simp)).hasFDerivAt
    have hzero : (fderiv ℝ ξ q₀).comp L = 0 :=
      ((hξ_at.comp u₀ hγ_diff).congr_of_eventuallyEq hξγ_ev.symm).unique
        (hasFDerivAt_const _ u₀)
    rintro _ ⟨w, rfl⟩
    rw [mem_cotangentSpace_iff]
    exact DFunLike.congr_fun hzero w
  let Lψ : EuclideanSpace ℝ (Fin n) →L[ℝ] K₀ := K₀.orthogonalProjectionOnto.comp (fderiv ℝ e q₀)
  have hcomp_id : Lψ.comp L = ContinuousLinearMap.id ℝ K₀ := by
    let ψ : EuclideanSpace ℝ (Fin n) → K₀ := fun y ↦ K₀.orthogonalProjectionOnto (e y)
    have hψ_diff : HasFDerivAt ψ Lψ q₀ :=
      K₀.orthogonalProjectionOnto.hasFDerivAt.comp q₀
        ((he_smooth q₀ hq₀_src).differentiableAt (by simp)).hasFDerivAt
    have hψγ_ev : ψ ∘ γ =ᶠ[𝓝 u₀] id := by
      filter_upwards [hmem_ev] with u hu
      refine Subtype.ext ?_
      change (K₀.orthogonalProjectionOnto (e (e.symm (u : EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n)) = u
      rw [e.right_inv hu]
      exact congrArg Subtype.val (K₀.orthogonalProjectionOnto_mem_subspace_eq_self u)
    have hfd_comp : HasFDerivAt (ψ ∘ γ) (Lψ.comp L) u₀ :=
      (hγu₀.symm ▸ hψ_diff).comp u₀ hγ_diff
    exact (hfd_comp.congr_of_eventuallyEq hψγ_ev.symm).unique (hasFDerivAt_id u₀)
  have hLinj : Function.Injective L := fun w₁ w₂ hw ↦ by
    have := congrArg (fun z ↦ Lψ z) hw
    simpa [← ContinuousLinearMap.comp_apply, hcomp_id] using this
  let fstCLM := ContinuousLinearMap.fst ℝ K₀ (EuclideanSpace ℝ (Fin m))
  let sndCLM := ContinuousLinearMap.snd ℝ K₀ (EuclideanSpace ℝ (Fin m))
  set DΨ : (K₀ × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.comp fstCLM + (normalGrad ξ q₀).comp sndCLM +
      (((fderiv ℝ (normalGrad ξ) q₀).comp L).flip v₀).comp fstCLM
  have hΨ_at : HasFDerivAt Ψ DΨ (u₀, v₀) := by
    have hfun : Ψ = fun p ↦ γ p.1 + normalGrad ξ (γ p.1) p.2 :=
      funext fun p ↦ normalBundleInv_def ξ (γ p.1, p.2)
    rw [hfun]
    have hfst : HasFDerivAt (fun p : K₀ × EuclideanSpace ℝ (Fin m) ↦ p.1) fstCLM (u₀, v₀) :=
      fstCLM.hasFDerivAt
    have hsnd : HasFDerivAt (fun p : K₀ × EuclideanSpace ℝ (Fin m) ↦ p.2) sndCLM (u₀, v₀) :=
      sndCLM.hasFDerivAt
    have h1 : HasFDerivAt (fun p : K₀ × EuclideanSpace ℝ (Fin m) ↦ γ p.1) (L.comp fstCLM)
        (u₀, v₀) := by
      have h1' := HasFDerivAt.comp (u₀, v₀) hγ_diff hfst
      exact h1'
    have hng_at : HasFDerivAt (normalGrad ξ) (fderiv ℝ (normalGrad ξ) q₀) (γ u₀) := by
      have hc2 : ContDiffAt ℝ 2 ξ q₀ := (hξ.smooth.contDiffAt (x := q₀)).of_le (by simp)
      have hfd := hasFDerivAt_normalGrad hc2
      have hfd' : HasFDerivAt (normalGrad ξ) (fderiv ℝ (normalGrad ξ) q₀) q₀ :=
        hfd.fderiv ▸ hfd
      exact hγu₀.symm ▸ hfd'
    have h2 : HasFDerivAt (fun p : K₀ × EuclideanSpace ℝ (Fin m) ↦ normalGrad ξ (γ p.1) p.2)
        ((normalGrad ξ q₀).comp sndCLM +
          (((fderiv ℝ (normalGrad ξ) q₀).comp L).comp fstCLM).flip v₀) (u₀, v₀) := by
      have happ := ((hng_at.comp u₀ hγ_diff).comp (u₀, v₀) hfst).clm_apply hsnd
      dsimp only [Function.comp_def] at happ
      rwa [hγu₀] at happ
    have hDΨ_eq : DΨ = L.comp fstCLM + ((normalGrad ξ q₀).comp sndCLM +
        (((fderiv ℝ (normalGrad ξ) q₀).comp L).comp fstCLM).flip v₀) := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      change L p.1 + normalGrad ξ q₀ p.2 + fderiv ℝ (normalGrad ξ) q₀ (L p.1) v₀ =
        L p.1 + (normalGrad ξ q₀ p.2 + fderiv ℝ (normalGrad ξ) q₀ (L p.1) v₀)
      exact add_assoc _ _ _
    rw [hDΨ_eq]
    exact h1.add h2
  have hDΨ_inj : Function.Injective DΨ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨δu, δv⟩ hzero
    have happly : L δu + normalGrad ξ q₀ δv + fderiv ℝ (normalGrad ξ) q₀ (L δu) v₀ = 0 := by
      have h0 : DΨ (δu, δv) = 0 := hzero
      simpa [DΨ, fstCLM, sndCLM] using h0
    have hL_mem : L δu ∈ K₀ := hrange_le ⟨δu, rfl⟩
    have horth : ⟪L δu, normalGrad ξ q₀ δv⟫_ℝ = 0 :=
      inner_eq_zero_of_mem_cotangentSpace_of_mem_normalSpace hL_mem
        (mem_normalSpace_iff.mpr ⟨δv, rfl⟩)
    have hsq_sum : ‖L δu + normalGrad ξ q₀ δv‖ ^ 2 =
        ‖L δu‖ ^ 2 + ‖normalGrad ξ q₀ δv‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    have hL_le : ‖L δu‖ ≤ ‖L δu + normalGrad ξ q₀ δv‖ := by
      have h1 : ‖L δu‖ ^ 2 ≤ ‖L δu + normalGrad ξ q₀ δv‖ ^ 2 := by
        rw [hsq_sum]
        linarith [sq_nonneg ‖normalGrad ξ q₀ δv‖]
      nlinarith [norm_nonneg (L δu), norm_nonneg (L δu + normalGrad ξ q₀ δv)]
    have hpert : ‖fderiv ℝ (normalGrad ξ) q₀ (L δu) v₀‖ ≤
        (‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖) * ‖L δu‖ := by
      have hc2 : ContDiffAt ℝ 2 ξ q₀ := (hξ.smooth.contDiffAt (x := q₀)).of_le (by simp)
      calc ‖fderiv ℝ (normalGrad ξ) q₀ (L δu) v₀‖
        _ ≤ ‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖L δu‖ * ‖v₀‖ :=
            norm_fderiv_normalGrad_apply_le hc2 (L δu) v₀
        _ = (‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖) * ‖L δu‖ := by ring
    have heq_neg : L δu + normalGrad ξ q₀ δv = -(fderiv ℝ (normalGrad ξ) q₀ (L δu) v₀) :=
      eq_neg_of_add_eq_zero_left happly
    have hA₀_zero : ‖L δu + normalGrad ξ q₀ δv‖ = 0 := by
      have hle1 : ‖L δu + normalGrad ξ q₀ δv‖ ≤
          (‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖) * ‖L δu + normalGrad ξ q₀ δv‖ := by
        calc ‖L δu + normalGrad ξ q₀ δv‖
          _ = ‖fderiv ℝ (normalGrad ξ) q₀ (L δu) v₀‖ := by rw [heq_neg, norm_neg]
          _ ≤ (‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖) * ‖L δu‖ := hpert
          _ ≤ (‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖) * ‖L δu + normalGrad ξ q₀ δv‖ := by gcongr
      have hpos : 0 < 1 - ‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖ := sub_pos.mpr hv₀
      have hnonpos : (1 - ‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖) *
          ‖L δu + normalGrad ξ q₀ δv‖ ≤ 0 := by linarith
      exact le_antisymm (le_of_mul_le_mul_left (by simpa [mul_zero] using hnonpos) hpos)
        (norm_nonneg _)
    rw [hA₀_zero, zero_pow two_ne_zero] at hsq_sum
    have hLδu : L δu = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖L δu‖, sq_nonneg ‖normalGrad ξ q₀ δv‖]))
    have hngδv : normalGrad ξ q₀ δv = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖L δu‖, sq_nonneg ‖normalGrad ξ q₀ δv‖]))
    exact Prod.ext (hLinj (hLδu.trans (map_zero L).symm))
      (injective_normalGrad_of_mem hξ hq₀ (hngδv.trans (map_zero _).symm))
  have hfin : Module.finrank ℝ (K₀ × EuclideanSpace ℝ (Fin m)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Module.finrank_prod, show K₀ = (fderiv ℝ ξ q₀).ker from cotangentSpace_eq_ker ξ q₀]
    have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ ξ q₀).toLinearMap
    have hrng : (fderiv ℝ ξ q₀).toLinearMap.range = ⊤ := range_fderiv_eq_top_of_mem hξ hq₀
    rw [hrng, finrank_top] at hrk
    change Module.finrank ℝ (fderiv ℝ ξ q₀).ker +
        Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    omega
  have hDΨ_surj : Function.Surjective DΨ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hDΨ_inj
  let E : (K₀ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective DΨ.toLinearMap ⟨hDΨ_inj, hDΨ_surj⟩).toContinuousLinearEquiv
  have hE : (E : (K₀ × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      fderiv ℝ Ψ (u₀, v₀) := by
    rw [hΨ_at.fderiv]
    rfl
  exact TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_smooth (hW₀.prod isOpen_univ)
    ⟨hu₀W, mem_univ v₀⟩ (by simp) hE

end TubularCharts

section LocalAndGlobalTubular

variable {n m : ℕ}

/-- **Theorem 4.1**: For every `q₀ ∈ M` under
`ConstraintAssumptions ξ`, there is an open neighborhood `U` of `q₀` contained in `unpSet M`
on which the nearest-point projection `tubularProj ξ` and normal coordinate
`tubularNormalCoord ξ` are unique, `C^∞`, invert `normalBundleInv ξ`, and fit into a `C^∞`
slice diffeomorphism onto an open subset of `T_{q₀}^* M × ℝ^m`. -/
theorem local_tubular_neighborhood
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q₀ : EuclideanSpace ℝ (Fin n)}
    (hq₀ : q₀ ∈ implicitManifold ξ) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ q₀ ∈ U ∧
      U ⊆ unpSet (implicitManifold ξ) ∧
      (∀ x ∈ U ∩ implicitManifold ξ, tubularProj ξ x = x) ∧
      (∀ x ∈ U, metricProjSet (implicitManifold ξ) x = {tubularProj ξ x}) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularProj ξ) U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularNormalCoord ξ) U ∧
      (∀ x ∈ U, normalBundleInv ξ (tubularProj ξ x, tubularNormalCoord ξ x) = x) ∧
      ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
          (cotangentSpace ξ q₀ × EuclideanSpace ℝ (Fin m))),
        q₀ ∈ e.source ∧
        TauCeti.IsSliceChart e (cotangentSpace ξ q₀ : Set (EuclideanSpace ℝ (Fin n)))
          (implicitManifold ξ) ∧
        (∀ z ∈ e.source, ContDiffAt ℝ (⊤ : ℕ∞) e z) ∧
        (∀ z ∈ e.target, ContDiffAt ℝ (⊤ : ℕ∞) e.symm z) ∧
        φ.source = U ∧ IsOpen φ.target ∧
        ContDiffOn ℝ (⊤ : ℕ∞) φ U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) φ.symm φ.target ∧
        (∀ x ∈ U, (φ x).1.1 = e (tubularProj ξ x) ∧
          e.symm (φ x).1.1 = tubularProj ξ x ∧ (φ x).2 = tubularNormalCoord ξ x) ∧
        (∀ p ∈ φ.target, p.1.1 ∈ e.target ∧ e.symm p.1.1 ∈ implicitManifold ξ ∧
          φ.symm p = normalBundleInv ξ (e.symm p.1.1, p.2)) := by
  obtain ⟨e, hq₀_src, he_smooth, he_symm, hslice⟩ := exists_isSliceChart_implicitManifold hξ hq₀
  let K₀ := cotangentSpace ξ q₀
  let u₀ : K₀ := ⟨e q₀, (hslice.mem_iff hq₀_src).mp hq₀⟩
  let γ : K₀ → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u : EuclideanSpace ℝ (Fin n))
  let Ψ : K₀ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ normalBundleInv ξ (γ p.1, p.2)
  obtain ⟨Θ, hΘ, hu₀Θ, hΘsub, hΘ_symm⟩ := slice_normalBundleInv_chart hξ hq₀ hq₀_src he_smooth
    he_symm hslice (v₀ := 0) (by simp)
  have hΘ_src_nhds : Θ.source ∈ 𝓝 (u₀, (0 : EuclideanSpace ℝ (Fin m))) :=
    Θ.open_source.mem_nhds hu₀Θ
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hΘ_src_nhds
  obtain ⟨Nu, hNu, Nv, hNv, hNsub⟩ := hΘ_src_nhds
  obtain ⟨ε₁, hε₁, hball_Nv⟩ := Metric.mem_nhds_iff.mp hNv
  have he_cont : ContinuousAt (fun y ↦ e y) q₀ := (he_smooth q₀ hq₀_src).continuousAt
  have hnear_e : ∀ᶠ y in 𝓝 q₀, y ∈ e.source ∧ K₀.orthogonalProjectionOnto (e y) ∈ Nu := by
    have he_contK : ContinuousAt (fun y ↦ K₀.orthogonalProjectionOnto (e y)) q₀ :=
      K₀.orthogonalProjectionOnto.continuous.continuousAt.comp he_cont
    have hproj_u₀ : K₀.orthogonalProjectionOnto (e q₀) = u₀ :=
      Subtype.ext (congrArg Subtype.val (K₀.orthogonalProjectionOnto_mem_subspace_eq_self u₀))
    exact (e.open_source.eventually_mem hq₀_src).and
      (he_contK.preimage_mem_nhds (hproj_u₀ ▸ hNu))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hnear_e
  have hΘ_target : q₀ ∈ Θ.target := by
    have hq₀_eq : Θ (u₀, 0) = q₀ := by
      rw [hΘ]
      change normalBundleInv ξ (e.symm (e q₀), 0) = q₀
      rw [e.left_inv hq₀_src, normalBundleInv_zero]
    exact Set.mem_of_eq_of_mem hq₀_eq.symm (Θ.map_source hu₀Θ)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (Θ.open_target.mem_nhds hΘ_target)
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  let δ : ℝ := min (r₁ / 3) (min (ε₁ * Real.sqrt c / 2) r₂)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) hr₂)
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball q₀ δ
  have hU_open : IsOpen U := isOpen_ball
  have hq₀U : q₀ ∈ U := mem_ball_self hδ
  have hU_target : U ⊆ Θ.target := fun x hx ↦
    hr₂_sub (mem_ball.mpr ((mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hM_closed : IsClosed (implicitManifold ξ) := isClosed_implicitManifold hξ.smooth.continuous
  have hM_ne : (implicitManifold ξ).Nonempty := ⟨q₀, hq₀⟩
  have hproj_eq_Θ : ∀ x ∈ U, ∀ q' ∈ metricProjSet (implicitManifold ξ) x,
      ∃ (hq'_src : q' ∈ e.source) (hq'K : e q' ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n)))),
        (⟨e q', hq'K⟩, gramOpInv ξ q' (fderiv ℝ ξ q' (x - q'))) = Θ.symm x := by
    intro x hx q' hq'
    have hq'M : q' ∈ implicitManifold ξ := (Metric.mem_metricProjSet_iff.mp hq').1
    have hdx : dist x q₀ < δ := mem_ball.mp hx
    have hdq : dist x q' ≤ dist x q₀ := (Metric.mem_metricProjSet_iff.mp hq').2 q₀ hq₀
    have hq'_ball : q' ∈ ball q₀ r₁ := by
      rw [mem_ball]
      have htri : dist q' q₀ ≤ dist x q' + dist x q₀ := by
        simpa [dist_comm] using dist_triangle q' x q₀
      have hδr : 2 * δ < r₁ := by linarith [min_le_left (r₁ / 3) (min (ε₁ * Real.sqrt c / 2) r₂)]
      linarith
    obtain ⟨hq'_src, hq'_Nu⟩ := hr₁_sub hq'_ball
    have hq'K : e q' ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n))) := (hslice.mem_iff hq'_src).mp hq'M
    let u' : K₀ := ⟨e q', hq'K⟩
    have hu'Nu : u' ∈ Nu := by
      have hproj_eq : K₀.orthogonalProjectionOnto (e q') = u' :=
        K₀.orthogonalProjectionOnto_mem_subspace_eq_self u'
      rwa [← hproj_eq]
    have hcone : x - q' ∈ federerNormalCone (implicitManifold ξ) q' :=
      sub_mem_federerNormalCone_of_mem_metricProjSet hq'
    rw [federerNormalCone_implicitManifold hξ hq'M, SetLike.mem_coe, mem_normalSpace_iff] at hcone
    obtain ⟨v', hv'⟩ := hcone
    have hv'_eq : gramOpInv ξ q' (fderiv ℝ ξ q' (x - q')) = v' := by
      rw [← hv', ← gramOp_apply, gramOpInv_gramOp_apply hξ hq'M v']
    have hv'_norm : ‖v'‖ < ε₁ := by
      have hng : ‖normalGrad ξ q' v'‖ < δ := by
        rw [hv', ← dist_eq_norm]
        exact hdq.trans_lt hdx
      have hδe : δ ≤ ε₁ * Real.sqrt c / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hv_lt := norm_lt_div_sqrt_of_norm_normalGrad_lt hc hδ (hlb q' hq'M v') hng
      have hdiv_lt : δ / Real.sqrt c < ε₁ := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hc)]
        linarith
      exact hv_lt.trans hdiv_lt
    have huv'_src : (u', v') ∈ Θ.source :=
      hNsub ⟨hu'Nu, hball_Nv (by simpa [mem_ball, dist_zero_right] using hv'_norm)⟩
    have hΘ_eval : Θ (u', v') = x := by
      rw [hΘ]
      change normalBundleInv ξ (e.symm (e q'), v') = x
      rw [e.left_inv hq'_src, normalBundleInv_def, hv', add_sub_cancel]
    refine ⟨hq'_src, hq'K, ?_⟩
    rw [hv'_eq, ← hΘ_eval, Θ.left_inv huv'_src]
  have hU_unp : U ⊆ unpSet (implicitManifold ξ) := by
    intro x hx
    obtain ⟨q', hq'⟩ := metricProjSet_nonempty hM_ne hM_closed x
    rw [mem_unpSet_iff, hasUniqueNearestPoint_iff]
    refine ⟨q', hq', fun q'' hq'' ↦ ?_⟩
    obtain ⟨hq'_src, _, h1⟩ := hproj_eq_Θ x hx q' hq'
    obtain ⟨hq''_src, _, h2⟩ := hproj_eq_Θ x hx q'' hq''
    have hfst : e q'' = e q' :=
      congrArg (fun p ↦ (p.1 : EuclideanSpace ℝ (Fin n))) (h2.trans h1.symm)
    exact e.injOn hq''_src hq'_src hfst
  have hproj_eq_γ : ∀ x ∈ U, tubularProj ξ x = γ (Θ.symm x).1 := by
    intro x hx
    have hmem : tubularProj ξ x ∈ metricProjSet (implicitManifold ξ) x := by
      rw [tubularProj_def]
      exact nearestPointProj_mem_metricProjSet_of_mem_unpSet (hU_unp hx)
    obtain ⟨hq_src, _, heq⟩ := hproj_eq_Θ x hx (tubularProj ξ x) hmem
    have hfst : e (tubularProj ξ x) = ((Θ.symm x).1 : EuclideanSpace ℝ (Fin n)) :=
      congrArg (fun p ↦ (p.1 : EuclideanSpace ℝ (Fin n))) heq
    change tubularProj ξ x = e.symm ((Θ.symm x).1 : EuclideanSpace ℝ (Fin n))
    rw [← hfst, e.left_inv hq_src]
  have hcoord_eq_snd : ∀ x ∈ U, tubularNormalCoord ξ x = (Θ.symm x).2 := by
    intro x hx
    have hmem : tubularProj ξ x ∈ metricProjSet (implicitManifold ξ) x := by
      rw [tubularProj_def]
      exact nearestPointProj_mem_metricProjSet_of_mem_unpSet (hU_unp hx)
    obtain ⟨_, _, heq⟩ := hproj_eq_Θ x hx (tubularProj ξ x) hmem
    rw [tubularNormalCoord_eq_tubularProj]
    exact congrArg Prod.snd heq
  let φ := Θ.symm.restrOpen U hU_open
  have hφ_src : φ.source = U := by
    ext x
    simp only [φ, OpenPartialHomeomorph.restrOpen_source, mem_inter_iff]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hU_target hx, hx⟩⟩
  have hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ U := by
    intro x hx
    have hcatU : ContDiffWithinAt ℝ (⊤ : ℕ∞) Θ.symm U x :=
      ((hΘ_symm.contDiffAt (Θ.open_target.mem_nhds (hU_target hx))).contDiffWithinAt).mono
        (fun _ h ↦ h)
    exact hcatU.congr (fun _ _ ↦ rfl) rfl
  have hφ_symm_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ.symm φ.target := by
    intro p hp
    have hpx : φ.symm p ∈ U := hφ_src ▸ φ.map_target hp
    have hp_eq : Θ.symm (φ.symm p) = p := φ.right_inv hp
    have hp_src : p ∈ Θ.source := hp_eq ▸ Θ.map_target (hU_target hpx)
    have hΨ_sub : ContDiffAt ℝ (⊤ : ℕ∞) Ψ p := by
      have hpW : p ∈ (Subtype.val ⁻¹' e.target) ×ˢ univ := hΘsub hp_src
      have hγ_at : ContDiffAt ℝ (⊤ : ℕ∞) γ p.1 :=
        (he_symm (p.1 : EuclideanSpace ℝ (Fin n)) hpW.1).comp p.1
          K₀.subtypeL.contDiff.contDiffAt
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : K₀ × EuclideanSpace ℝ (Fin m) ↦ γ q.1) p :=
        hγ_at.comp p contDiffAt_fst
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun q : K₀ × EuclideanSpace ℝ (Fin m) ↦ normalGrad ξ (γ q.1) q.2) p :=
        ((contDiff_normalGrad hξ.smooth).contDiffAt.comp _ h1).clm_apply contDiffAt_snd
      have hsum : (fun q : K₀ × EuclideanSpace ℝ (Fin m) ↦ γ q.1 + normalGrad ξ (γ q.1) q.2) =
          Ψ := funext fun q ↦ (normalBundleInv_def ξ (γ q.1, q.2)).symm
      exact hsum ▸ h1.add h2
    have hcongr : φ.symm =ᶠ[𝓝 p] Ψ := by
      filter_upwards [φ.open_target.mem_nhds hp] with q hq
      change Θ q = Ψ q
      rw [hΘ]
    exact (hΨ_sub.congr_of_eventuallyEq hcongr).contDiffWithinAt
  refine ⟨U, hU_open, hq₀U, hU_unp, fun x ⟨_, hxM⟩ ↦ tubularProj_of_mem hxM,
    fun x hx ↦ ?_, ?_, ?_, fun x hx ↦ ?_, e, φ, hq₀_src, hslice, he_smooth, he_symm,
    hφ_src, φ.open_target, hφ_smooth, hφ_symm_smooth, fun x hx ↦ ?_, fun p hp ↦ ?_⟩
  · rw [tubularProj_def]
    exact metricProjSet_eq_singleton_of_mem_unpSet (hU_unp hx)
  · have hγ_cont : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ γ (φ x).1) U := fun x hx ↦ by
      have hpW : ((φ x).1 : EuclideanSpace ℝ (Fin n)) ∈ e.target :=
        (hΘsub (Θ.map_target (hU_target hx))).1
      exact (he_symm _ hpW).comp_contDiffWithinAt x
        (K₀.subtypeL.contDiff.contDiffAt.comp_contDiffWithinAt x (hφ_smooth x hx).fst)
    exact hγ_cont.congr fun x hx ↦ hproj_eq_γ x hx
  · exact (hφ_smooth.snd).congr fun x hx ↦ hcoord_eq_snd x hx
  · have hmem : tubularProj ξ x ∈ metricProjSet (implicitManifold ξ) x := by
      rw [tubularProj_def]
      exact nearestPointProj_mem_metricProjSet_of_mem_unpSet (hU_unp hx)
    have hcone := sub_mem_federerNormalCone_of_mem_metricProjSet hmem
    rw [federerNormalCone_implicitManifold hξ (tubularProj_mem_of_mem_unpSet (hU_unp hx)),
      SetLike.mem_coe] at hcone
    exact normalBundleInv_tubularProj_tubularNormalCoord hξ (hU_unp hx) hcone
  · have hpx := hproj_eq_γ x hx
    have hcx := hcoord_eq_snd x hx
    have h1 : e (tubularProj ξ x) = ((Θ.symm x).1 : EuclideanSpace ℝ (Fin n)) := by
      rw [hpx]
      exact e.right_inv (hΘsub (Θ.map_target (hU_target hx))).1
    exact ⟨h1.symm, hpx.symm, hcx.symm⟩
  · have hpx : φ.symm p ∈ U := hφ_src ▸ φ.map_target hp
    have hp_eq : Θ.symm (φ.symm p) = p := φ.right_inv hp
    have hp_src : p ∈ Θ.source := hp_eq ▸ Θ.map_target (hU_target hpx)
    have hpW : p.1.1 ∈ e.target := (hΘsub hp_src).1
    have hpM : e.symm p.1.1 ∈ implicitManifold ξ := by
      rw [hslice.mem_iff (e.map_target hpW), e.right_inv hpW]
      exact p.1.2
    refine ⟨hpW, hpM, ?_⟩
    change Θ p = normalBundleInv ξ (e.symm p.1.1, p.2)
    rw [hΘ]

/-- Positive Federer reach lower bound for an implicit manifold satisfying
`ConstraintAssumptions` and `AmbientHessianAssumptions`. -/
theorem ofReal_le_federerReachEdist_implicitManifold
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ) :
    ∃ R > 0, ENNReal.ofReal R ≤ federerReachEdist (implicitManifold ξ) := by
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  obtain ⟨R₀, hR₀, C₁, hC₁, hH⟩ := hamb.exists_tube_hessian_bound
  let R : ℝ := min (R₀ / 2) (Real.sqrt c / (2 * C₁ * (Real.sqrt m + 1)))
  have hdenom : 0 < 2 * C₁ * (Real.sqrt m + 1) := by positivity
  have hR : 0 < R := lt_min (by positivity) (div_pos (Real.sqrt_pos.mpr hc) hdenom)
  refine ⟨R, hR, (ofReal_le_federerReachEdist_iff_inner_le hR).mpr ?_⟩
  intro p hp q hq v hv
  rw [federerNormalCone_implicitManifold hξ hp, SetLike.mem_coe, mem_normalSpace_iff] at hv
  obtain ⟨u, rfl⟩ := hv
  rcases lt_or_ge ‖q - p‖ R₀ with hlt | hge
  · have hq_ball : q ∈ ball p R₀ := by rwa [mem_ball, dist_eq_norm]
    have htay := norm_sub_fderiv_le_of_ball_hessian_bound hC₁.le
      (fun z _ ↦ (hξ.smooth.contDiffAt).of_le (by simp))
      (fun z hz i ↦ hH z (by
        rw [mem_tubularDomain_iff]
        exact (infDist_le_dist_of_mem hp).trans_lt (mem_ball.mp hz)) i)
      hq_ball
    rw [(mem_implicitManifold_iff).mp hp, (mem_implicitManifold_iff).mp hq, sub_zero, zero_sub,
      norm_neg] at htay
    have hinner_le : ⟪normalGrad ξ p u, q - p⟫_ℝ ≤
        ‖u‖ * (C₁ * (Real.sqrt m + 1) * ‖q - p‖ ^ 2) := by
      rw [inner_normalGrad_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left htay (norm_nonneg u))
    have hu_le : ‖u‖ ≤ ‖normalGrad ξ p u‖ / Real.sqrt c := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hc)]
      have hsq : (‖u‖ * Real.sqrt c) ^ 2 ≤ ‖normalGrad ξ p u‖ ^ 2 := by
        calc (‖u‖ * Real.sqrt c) ^ 2
          _ = c * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]; ring
          _ ≤ ‖normalGrad ξ p u‖ ^ 2 := hlb p hp u
      nlinarith [norm_nonneg u, Real.sqrt_nonneg c, norm_nonneg (normalGrad ξ p u)]
    have hcoeff : 2 * (C₁ * (Real.sqrt m + 1)) / Real.sqrt c ≤ 1 / R := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hc) hR, one_mul]
      have hmin : R ≤ Real.sqrt c / (2 * C₁ * (Real.sqrt m + 1)) := min_le_right _ _
      have := (le_div_iff₀ hdenom).mp hmin
      linarith
    calc 2 * ⟪normalGrad ξ p u, q - p⟫_ℝ
      _ ≤ 2 * (‖u‖ * (C₁ * (Real.sqrt m + 1) * ‖q - p‖ ^ 2)) := by linarith
      _ ≤ 2 * ((‖normalGrad ξ p u‖ / Real.sqrt c) * (C₁ * (Real.sqrt m + 1) * ‖q - p‖ ^ 2)) := by
          gcongr
      _ = (2 * (C₁ * (Real.sqrt m + 1)) / Real.sqrt c) * ‖normalGrad ξ p u‖ * ‖q - p‖ ^ 2 := by
          ring
      _ ≤ (1 / R) * ‖normalGrad ξ p u‖ * ‖q - p‖ ^ 2 := by gcongr
      _ = (‖normalGrad ξ p u‖ / R) * ‖q - p‖ ^ 2 := by ring
  · have h2R : 2 * R ≤ ‖q - p‖ := by
      have hmin : R ≤ R₀ / 2 := min_le_left _ _
      linarith
    have hcs : 2 * ⟪normalGrad ξ p u, q - p⟫_ℝ ≤ 2 * (‖normalGrad ξ p u‖ * ‖q - p‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two
    have hle : 2 * (‖normalGrad ξ p u‖ * ‖q - p‖) ≤ (‖normalGrad ξ p u‖ / R) * ‖q - p‖ ^ 2 := by
      rw [show (‖normalGrad ξ p u‖ / R) * ‖q - p‖ ^ 2 =
        (‖q - p‖ / R) * (‖normalGrad ξ p u‖ * ‖q - p‖) by ring]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hR).mpr h2R)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact hcs.trans hle

/-- **Repaired Proposition 4.1**: under
`ConstraintAssumptions ξ`, `AmbientHessianAssumptions ξ`, and `M.Nonempty`, there exists
`τ > 0` bounded by Federer's reach such that `T_τ(M)` is open and measurable, admits a unique
`C^∞` nearest-point projection `P` and `C^∞` normal coordinate `v`, and `Φ⁻¹(q, v) = q + ∇ξ(q) v`
maps `{(q, v) | q ∈ M ∧ ‖∇ξ(q)v‖ < τ}` bijectively onto `T_τ(M)` with `C^∞` inverse
`(P(x), v(x))` and uniform inner-radius control when `‖Dξ‖` is bounded on `M`. -/
theorem uniform_global_tubular_domain
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) :
    ∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ) ∧
      IsOpen (tubularDomain (implicitManifold ξ) τ) ∧
      MeasurableSet (tubularDomain (implicitManifold ξ) τ) ∧
      tubularDomain (implicitManifold ξ) τ ⊆ unpSet (implicitManifold ξ) ∧
      (∀ x ∈ tubularDomain (implicitManifold ξ) τ,
        metricProjSet (implicitManifold ξ) x = {tubularProj ξ x}) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularProj ξ) (tubularDomain (implicitManifold ξ) τ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularNormalCoord ξ) (tubularDomain (implicitManifold ξ) τ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ (tubularProj ξ x, tubularNormalCoord ξ x))
        (tubularDomain (implicitManifold ξ) τ) ∧
      Set.BijOn (normalBundleInv ξ)
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
          p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 p.2‖ < τ}
        (tubularDomain (implicitManifold ξ) τ) ∧
      (∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        p.1 ∈ implicitManifold ξ → ‖normalGrad ξ p.1 p.2‖ < τ →
        tubularProj ξ (normalBundleInv ξ p) = p.1 ∧
          tubularNormalCoord ξ (normalBundleInv ξ p) = p.2) ∧
      (∀ x ∈ tubularDomain (implicitManifold ξ) τ,
        tubularProj ξ x ∈ implicitManifold ξ ∧
        ‖normalGrad ξ (tubularProj ξ x) (tubularNormalCoord ξ x)‖ < τ ∧
        normalBundleInv ξ (tubularProj ξ x, tubularNormalCoord ξ x) = x) ∧
      (∀ {c : ℝ}, 0 < c →
        (∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
          c * ‖v‖ ^ 2 ≤ ‖normalGrad ξ q v‖ ^ 2) →
        ∀ x ∈ tubularDomain (implicitManifold ξ) τ,
          ‖tubularNormalCoord ξ x‖ < τ / Real.sqrt c) ∧
      (∀ B : ℝ, (∀ q ∈ implicitManifold ξ, ‖fderiv ℝ ξ q‖ ≤ B) →
        ∃ τ_inner : ℝ, 0 < τ_inner ∧ τ_inner ≤ τ ∧
          ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
            ‖v‖ < τ_inner →
            ‖normalGrad ξ q v‖ < τ ∧
            normalBundleInv ξ (q, v) ∈ tubularDomain (implicitManifold ξ) τ) := by
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  obtain ⟨R₀, hR₀, C₁, hC₁, hH⟩ := hamb.exists_tube_hessian_bound
  obtain ⟨R, hR, hreach⟩ := ofReal_le_federerReachEdist_implicitManifold hξ hamb
  let τ : ℝ := min R (Real.sqrt c / (2 * C₁ * (Real.sqrt m + 1)))
  have hdenom : 0 < 2 * C₁ * (Real.sqrt m + 1) := by positivity
  have hτ : 0 < τ := lt_min hR (div_pos (Real.sqrt_pos.mpr hc) hdenom)
  have hreach_τ : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ) :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hreach
  have hM_closed : IsClosed (implicitManifold ξ) := isClosed_implicitManifold hξ.smooth.continuous
  have htube_unp : tubularDomain (implicitManifold ξ) τ ⊆ unpSet (implicitManifold ξ) :=
    fun x hx ↦ infDist_lt_subset_unpSet_of_le_federerReachEdist hM hM_closed hreach_τ
      ((mem_tubularDomain_iff).mp hx)
  have hright_inv : ∀ x ∈ tubularDomain (implicitManifold ξ) τ,
      tubularProj ξ x ∈ implicitManifold ξ ∧
      ‖normalGrad ξ (tubularProj ξ x) (tubularNormalCoord ξ x)‖ < τ ∧
      normalBundleInv ξ (tubularProj ξ x, tubularNormalCoord ξ x) = x := by
    intro x hx
    have hx_unp := htube_unp hx
    have hq : tubularProj ξ x ∈ implicitManifold ξ := tubularProj_mem_of_mem_unpSet hx_unp
    have hmem : tubularProj ξ x ∈ metricProjSet (implicitManifold ξ) x := by
      rw [tubularProj_def]
      exact nearestPointProj_mem_metricProjSet_of_mem_unpSet hx_unp
    have hcone := sub_mem_federerNormalCone_of_mem_metricProjSet hmem
    rw [federerNormalCone_implicitManifold hξ hq, SetLike.mem_coe] at hcone
    have hng := normalGrad_tubularNormalCoord_eq hξ hx_unp hcone
    have hnorm_lt : ‖normalGrad ξ (tubularProj ξ x) (tubularNormalCoord ξ x)‖ < τ := by
      rw [hng, ← dist_eq_norm, tubularProj_def, dist_nearestPointProj_of_mem_unpSet hx_unp]
      exact (mem_tubularDomain_iff).mp hx
    exact ⟨hq, hnorm_lt, normalBundleInv_tubularProj_tubularNormalCoord hξ hx_unp hcone⟩
  have hleft_inv : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      p.1 ∈ implicitManifold ξ → ‖normalGrad ξ p.1 p.2‖ < τ →
      normalBundleInv ξ p ∈ tubularDomain (implicitManifold ξ) τ ∧
        tubularProj ξ (normalBundleInv ξ p) = p.1 ∧
        tubularNormalCoord ξ (normalBundleInv ξ p) = p.2 := by
    rintro ⟨q, v⟩ hq hv
    have hv_cone : normalGrad ξ q v ∈ federerNormalCone (implicitManifold ξ) q := by
      rw [federerNormalCone_implicitManifold hξ hq, SetLike.mem_coe, mem_normalSpace_iff]
      exact ⟨v, rfl⟩
    have hsing : metricProjSet (implicitManifold ξ) (q + normalGrad ξ q v) = {q} :=
      metricProjSet_add_eq_singleton_of_le_federerReachEdist hτ hreach_τ hq hv_cone hv
    have hmem_nb : normalBundleInv ξ (q, v) ∈ tubularDomain (implicitManifold ξ) τ := by
      rw [mem_tubularDomain_iff, normalBundleInv_def]
      have hq_proj : q ∈ metricProjSet (implicitManifold ξ) (q + normalGrad ξ q v) := by
        rw [hsing]; exact mem_singleton q
      rw [← (mem_metricProjSet_iff_dist_eq_infDist.mp hq_proj).2, dist_eq_norm,
        add_sub_cancel_left]
      exact hv
    have hproj : tubularProj ξ (normalBundleInv ξ (q, v)) = q := by
      rw [tubularProj_def]
      have hq_proj : q ∈ metricProjSet (implicitManifold ξ) (normalBundleInv ξ (q, v)) := by
        rw [normalBundleInv_def, hsing]; exact mem_singleton q
      exact (eq_nearestPointProj_of_mem_unpSet (htube_unp hmem_nb) hq_proj).symm
    exact ⟨hmem_nb, hproj, tubularNormalCoord_normalBundleInv_eq hξ hq hproj⟩
  have hbij : Set.BijOn (normalBundleInv ξ)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
        p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 p.2‖ < τ}
      (tubularDomain (implicitManifold ξ) τ) := by
    refine ⟨fun p hp ↦ (hleft_inv p hp.1 hp.2).1, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := hleft_inv p₁ hp₁.1 hp₁.2
      have h2 := hleft_inv p₂ hp₂.1 hp₂.2
      exact Prod.ext (h1.2.1.symm.trans (congrArg (tubularProj ξ) heq |>.trans h2.2.1))
        (h1.2.2.symm.trans (congrArg (tubularNormalCoord ξ) heq |>.trans h2.2.2))
    · obtain ⟨hq, hv, hinv⟩ := hright_inv x hx
      exact ⟨(tubularProj ξ x, tubularNormalCoord ξ x), ⟨hq, hv⟩, hinv⟩
  have hsmooth_both :
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularProj ξ) (tubularDomain (implicitManifold ξ) τ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularNormalCoord ξ) (tubularDomain (implicitManifold ξ) τ) := by
    have hAt : ∀ x₀ ∈ tubularDomain (implicitManifold ξ) τ,
        ContDiffAt ℝ (⊤ : ℕ∞) (tubularProj ξ) x₀ ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (tubularNormalCoord ξ) x₀ := by
      intro x₀ hx₀
      obtain ⟨hq₀, hv₀_lt, hx₀_inv⟩ := hright_inv x₀ hx₀
      set q₀ := tubularProj ξ x₀
      set v₀ := tubularNormalCoord ξ x₀
      obtain ⟨e, hq₀_src, he_smooth, he_symm, hslice⟩ :=
        exists_isSliceChart_implicitManifold hξ hq₀
      have hq₀_tube : q₀ ∈ tubularDomain (implicitManifold ξ) R₀ := by
        rw [mem_tubularDomain_iff, infDist_zero_of_mem hq₀]; exact hR₀
      have hd2_le : ‖fderiv ℝ (fderiv ℝ ξ) q₀‖ ≤ C₁ * (Real.sqrt m + 1) :=
        norm_fderiv_fderiv_le_of_hessian_bound hC₁.le
          ((hξ.smooth.contDiffAt (x := q₀)).of_le (by simp)) (hH q₀ hq₀_tube)
      have hv₀_bound : ‖v₀‖ < τ / Real.sqrt c :=
        norm_lt_div_sqrt_of_norm_normalGrad_lt hc hτ (hlb q₀ hq₀ v₀) hv₀_lt
      have hv₀_small : ‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖ < 1 := by
        have h2 : C₁ * (Real.sqrt m + 1) * (τ / Real.sqrt c) ≤ 1 / 2 := by
          have hmin : τ ≤ Real.sqrt c / (2 * C₁ * (Real.sqrt m + 1)) := min_le_right _ _
          have := (le_div_iff₀ hdenom).mp hmin
          rw [mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr hc) zero_lt_two]
          linarith
        have h1 : C₁ * (Real.sqrt m + 1) * ‖v₀‖ < 1 / 2 :=
          (mul_lt_mul_of_pos_left hv₀_bound (by positivity)).trans_le h2
        calc ‖fderiv ℝ (fderiv ℝ ξ) q₀‖ * ‖v₀‖
          _ ≤ (C₁ * (Real.sqrt m + 1)) * ‖v₀‖ := mul_le_mul_of_nonneg_right hd2_le (norm_nonneg _)
          _ < 1 := by linarith
      obtain ⟨Θ, hΘ, hu₀v₀_src, hΘsub, hΘ_symm⟩ := slice_normalBundleInv_chart hξ hq₀ hq₀_src
        he_smooth he_symm hslice hv₀_small
      let K₀ := cotangentSpace ξ q₀
      let u₀ : K₀ := ⟨e q₀, (hslice.mem_iff hq₀_src).mp hq₀⟩
      have hx₀_eq : Θ (u₀, v₀) = x₀ := by
        rw [hΘ]
        change normalBundleInv ξ (e.symm (e q₀), v₀) = x₀
        rw [e.left_inv hq₀_src]; exact hx₀_inv
      have hx₀_target : x₀ ∈ Θ.target := hx₀_eq ▸ Θ.map_source hu₀v₀_src
      have hP_cont : ContinuousAt (tubularProj ξ) x₀ := by
        change ContinuousAt (fun x ↦ tubularProj ξ x) x₀
        simp_rw [tubularProj_def]
        exact continuousAt_nearestPointProj hM hM_closed (htube_unp hx₀)
      have hv_tend : Tendsto (tubularNormalCoord ξ) (𝓝 x₀) (𝓝 v₀) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h1 : Tendsto (fun x ↦ fderiv ℝ ξ (tubularProj ξ x) (x - tubularProj ξ x) -
            fderiv ℝ ξ (tubularProj ξ x) (normalGrad ξ (tubularProj ξ x) v₀))
            (𝓝 x₀) (𝓝 0) := by
          have hdf_cont : Continuous (fun q ↦ fderiv ℝ ξ q) :=
            hξ.smooth.continuous_fderiv (by simp)
          have hlim1 := ((hdf_cont.continuousAt.comp hP_cont).clm_apply
            (continuousAt_id.sub hP_cont)).tendsto
          have hng_cont : Continuous (fun q ↦ normalGrad ξ q v₀) :=
            (contDiff_normalGrad hξ.smooth).continuous.clm_apply continuous_const
          have hlim2 := ((hdf_cont.continuousAt.comp hP_cont).clm_apply
            (hng_cont.continuousAt.comp hP_cont)).tendsto
          have heq0 : fderiv ℝ ξ q₀ (x₀ - q₀) = fderiv ℝ ξ q₀ (normalGrad ξ q₀ v₀) := by
            have hx_unp := htube_unp hx₀
            have hmem : q₀ ∈ metricProjSet (implicitManifold ξ) x₀ := by
              change tubularProj ξ x₀ ∈ metricProjSet (implicitManifold ξ) x₀
              rw [tubularProj_def]; exact nearestPointProj_mem_metricProjSet_of_mem_unpSet hx_unp
            have hcone := sub_mem_federerNormalCone_of_mem_metricProjSet hmem
            rw [federerNormalCone_implicitManifold hξ hq₀, SetLike.mem_coe] at hcone
            rw [normalGrad_tubularNormalCoord_eq hξ hx_unp hcone]
          have h0eq : fderiv ℝ ξ (tubularProj ξ x₀) (x₀ - tubularProj ξ x₀) -
              fderiv ℝ ξ (tubularProj ξ x₀) (normalGrad ξ (tubularProj ξ x₀) v₀) = 0 := by
            change fderiv ℝ ξ q₀ (x₀ - q₀) - fderiv ℝ ξ q₀ (normalGrad ξ q₀ v₀) = 0
            rw [heq0, sub_self]
          rw [← h0eq]
          exact hlim1.sub hlim2
        filter_upwards [(Metric.tendsto_nhds.mp h1) (c * ε) (mul_pos hc hε),
          (isOpen_tubularDomain (implicitManifold ξ) τ).eventually_mem hx₀] with x hnorm hx_tube
        have hqx : tubularProj ξ x ∈ implicitManifold ξ := (hright_inv x hx_tube).1
        have hdiff_eq : gramOp ξ (tubularProj ξ x) (tubularNormalCoord ξ x - v₀) =
            fderiv ℝ ξ (tubularProj ξ x) (x - tubularProj ξ x) -
              fderiv ℝ ξ (tubularProj ξ x) (normalGrad ξ (tubularProj ξ x) v₀) := by
          rw [map_sub, gramOp_apply, gramOp_apply, tubularNormalCoord_eq_tubularProj,
            ← gramOp_apply, gramOp_gramOpInv_apply hξ hqx]
        have hcoerc : c * ‖tubularNormalCoord ξ x - v₀‖ ^ 2 ≤
            ‖tubularNormalCoord ξ x - v₀‖ *
              ‖gramOp ξ (tubularProj ξ x) (tubularNormalCoord ξ x - v₀)‖ :=
          calc c * ‖tubularNormalCoord ξ x - v₀‖ ^ 2
            _ ≤ ‖normalGrad ξ (tubularProj ξ x) (tubularNormalCoord ξ x - v₀)‖ ^ 2 :=
                hlb _ hqx _
            _ = ⟪tubularNormalCoord ξ x - v₀,
                gramOp ξ (tubularProj ξ x) (tubularNormalCoord ξ x - v₀)⟫_ℝ :=
                (inner_gramOp_self ξ _ _).symm
            _ ≤ ‖tubularNormalCoord ξ x - v₀‖ *
                ‖gramOp ξ (tubularProj ξ x) (tubularNormalCoord ξ x - v₀)‖ :=
                real_inner_le_norm _ _
        have hnorm_lt : ‖gramOp ξ (tubularProj ξ x) (tubularNormalCoord ξ x - v₀)‖ < c * ε := by
          simpa [dist_zero_right, hdiff_eq] using hnorm
        rw [dist_eq_norm]
        by_cases h0 : tubularNormalCoord ξ x - v₀ = 0
        · simpa [h0] using hε
        · have hpos : 0 < ‖tubularNormalCoord ξ x - v₀‖ := norm_pos_iff.mpr h0
          have hlin : c * ‖tubularNormalCoord ξ x - v₀‖ ≤
              ‖gramOp ξ (tubularProj ξ x) (tubularNormalCoord ξ x - v₀)‖ := by nlinarith
          nlinarith
      have he_contK : ContinuousAt (fun x ↦ K₀.orthogonalProjectionOnto (e (tubularProj ξ x)))
          x₀ :=
        K₀.orthogonalProjectionOnto.continuous.continuousAt.comp
          ((he_smooth q₀ hq₀_src).continuousAt.comp hP_cont)
      have hu_eq : K₀.orthogonalProjectionOnto (e (tubularProj ξ x₀)) = u₀ :=
        Subtype.ext (congrArg Subtype.val (K₀.orthogonalProjectionOnto_mem_subspace_eq_self u₀))
      have he_tend : Tendsto (fun x ↦ K₀.orthogonalProjectionOnto (e (tubularProj ξ x)))
          (𝓝 x₀) (𝓝 u₀) := by
        rw [← hu_eq]
        exact he_contK.tendsto
      have hpair_tend : Tendsto (fun x ↦ (K₀.orthogonalProjectionOnto (e (tubularProj ξ x)),
          tubularNormalCoord ξ x)) (𝓝 x₀) (𝓝 (u₀, v₀)) :=
        he_tend.prodMk_nhds hv_tend
      have hev_mem : ∀ᶠ x in 𝓝 x₀,
          x ∈ tubularDomain (implicitManifold ξ) τ ∧
          tubularProj ξ x ∈ e.source ∧
          (K₀.orthogonalProjectionOnto (e (tubularProj ξ x)), tubularNormalCoord ξ x) ∈
            Θ.source :=
        ((isOpen_tubularDomain (implicitManifold ξ) τ).eventually_mem hx₀).and
          ((hP_cont.eventually (e.open_source.mem_nhds hq₀_src)).and
            (hpair_tend.eventually (Θ.open_source.mem_nhds hu₀v₀_src)))
      have hev_eq : (fun x ↦ Θ.symm x) =ᶠ[𝓝 x₀]
          fun x ↦ (K₀.orthogonalProjectionOnto (e (tubularProj ξ x)), tubularNormalCoord ξ x) := by
        filter_upwards [hev_mem] with x ⟨hx_tube, hqx_src, hpair_src⟩
        obtain ⟨hqx, _, hx_inv⟩ := hright_inv x hx_tube
        have hproj_eq : (K₀.orthogonalProjectionOnto (e (tubularProj ξ x)) :
            EuclideanSpace ℝ (Fin n)) = e (tubularProj ξ x) :=
          congrArg Subtype.val (K₀.orthogonalProjectionOnto_mem_subspace_eq_self
            ⟨e (tubularProj ξ x), (hslice.mem_iff hqx_src).mp hqx⟩)
        have hΘ_eval : Θ (K₀.orthogonalProjectionOnto (e (tubularProj ξ x)),
            tubularNormalCoord ξ x) = x := by
          rw [hΘ]
          change normalBundleInv ξ
            (e.symm (K₀.orthogonalProjectionOnto (e (tubularProj ξ x)) :
              EuclideanSpace ℝ (Fin n)), tubularNormalCoord ξ x) = x
          rw [hproj_eq, e.left_inv hqx_src, hx_inv]
        nth_rw 1 [← hΘ_eval]
        exact Θ.left_inv hpair_src
      have hΘ_symm_at : ContDiffAt ℝ (⊤ : ℕ∞) Θ.symm x₀ :=
        hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hx₀_target)
      have hP_ev : tubularProj ξ =ᶠ[𝓝 x₀]
          fun x ↦ e.symm ((Θ.symm x).1 : EuclideanSpace ℝ (Fin n)) := by
        filter_upwards [hev_mem, hev_eq] with x ⟨hx_tube, hqx_src, _⟩ heq
        have hqx : tubularProj ξ x ∈ implicitManifold ξ := (hright_inv x hx_tube).1
        have heq1 : ((Θ.symm x).1 : EuclideanSpace ℝ (Fin n)) = e (tubularProj ξ x) := by
          rw [congrArg (fun p ↦ (p.1 : EuclideanSpace ℝ (Fin n))) heq]
          exact congrArg Subtype.val (K₀.orthogonalProjectionOnto_mem_subspace_eq_self
            ⟨e (tubularProj ξ x), (hslice.mem_iff hqx_src).mp hqx⟩)
        rw [heq1, e.left_inv hqx_src]
      have hP_at : ContDiffAt ℝ (⊤ : ℕ∞) (tubularProj ξ) x₀ :=
        ((he_symm _ (hΘsub (Θ.map_target hx₀_target)).1).comp x₀
          (K₀.subtypeL.contDiff.contDiffAt.comp x₀ hΘ_symm_at.fst)).congr_of_eventuallyEq hP_ev
      have hv_at : ContDiffAt ℝ (⊤ : ℕ∞) (tubularNormalCoord ξ) x₀ :=
        hΘ_symm_at.snd.congr_of_eventuallyEq (hev_eq.mono fun x heq ↦ (congrArg Prod.snd heq).symm)
      exact ⟨hP_at, hv_at⟩
    exact ⟨fun x hx ↦ (hAt x hx).1.contDiffWithinAt, fun x hx ↦ (hAt x hx).2.contDiffWithinAt⟩
  refine ⟨τ, hτ, hreach_τ, isOpen_tubularDomain _ _, measurableSet_tubularDomain _ _,
    htube_unp, fun x hx ↦ ?_, hsmooth_both.1, hsmooth_both.2, hsmooth_both.1.prodMk hsmooth_both.2,
    hbij, fun p hp hvp ↦ ⟨(hleft_inv p hp hvp).2.1, (hleft_inv p hp hvp).2.2⟩, hright_inv,
    fun {c'} hc' hlb' x hx ↦ ?_, fun B hB ↦ ?_⟩
  · rw [tubularProj_def]
    exact metricProjSet_eq_singleton_of_mem_unpSet (htube_unp hx)
  · obtain ⟨hqx, hng_lt, _⟩ := hright_inv x hx
    exact norm_lt_div_sqrt_of_norm_normalGrad_lt hc' hτ (hlb' _ hqx _) hng_lt
  · let B₁ : ℝ := max B 1
    have hB₁ : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    let τ_inner : ℝ := min τ (τ / (2 * B₁))
    refine ⟨τ_inner, lt_min hτ (by positivity), min_le_left _ _, fun q hq v hv ↦ ?_⟩
    have hng : ‖normalGrad ξ q v‖ < τ := by
      have h1 : ‖normalGrad ξ q v‖ ≤ B₁ * ‖v‖ := by
        calc ‖normalGrad ξ q v‖
          _ ≤ ‖normalGrad ξ q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ ξ q‖ * ‖v‖ := by
              rw [normalGrad_def, LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
          _ ≤ B₁ * ‖v‖ := mul_le_mul_of_nonneg_right ((hB q hq).trans (le_max_left B 1))
              (norm_nonneg v)
      have h2 : ‖v‖ < τ / (2 * B₁) := hv.trans_le (min_le_right _ _)
      have h3 : B₁ * ‖v‖ < B₁ * (τ / (2 * B₁)) := mul_lt_mul_of_pos_left h2 hB₁
      have h4 : B₁ * (τ / (2 * B₁)) = τ / 2 := by field_simp [hB₁.ne']
      linarith
    exact ⟨hng, (hleft_inv (q, v) hq hng).1⟩

/-- Every nonempty compact smooth implicit manifold automatically satisfies
`AmbientHessianAssumptions ξ`. -/
theorem ambientHessianAssumptions_of_isCompact
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) :
    AmbientHessianAssumptions ξ := by
  refine ⟨⟨1, one_pos, ?_⟩⟩
  obtain ⟨R, hR⟩ := hM_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x | infDist x (implicitManifold ξ) ≤ 1}
  have hK_closed : IsClosed K := isClosed_le (continuous_infDist_pt _) continuous_const
  have hM_closed : IsClosed (implicitManifold ξ) := isClosed_implicitManifold hξ.smooth.continuous
  have hK_sub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0 + 1) := by
    intro x hx
    obtain ⟨q, hq, hdist⟩ := hM_closed.exists_infDist_eq_dist hM x
    have hq_norm : ‖q‖ ≤ max R 0 := by
      have hqR := hR hq
      rw [mem_closedBall, dist_zero_right] at hqR
      exact hqR.trans (le_max_left R 0)
    rw [mem_closedBall, dist_zero_right]
    have hxq : ‖x - q‖ ≤ 1 := by rwa [← dist_eq_norm, ← hdist]
    calc ‖x‖
      _ = ‖(x - q) + q‖ := by abel_nf
      _ ≤ ‖x - q‖ + ‖q‖ := norm_add_le _ _
      _ ≤ 1 + max R 0 := add_le_add hxq hq_norm
      _ = max R 0 + 1 := add_comm _ _
  have hK_comp : IsCompact K := (isCompact_closedBall 0 (max R 0 + 1)).of_isClosed_subset hK_closed
    hK_sub
  have hcont_i : ∀ i : Fin m, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖fderiv ℝ (gradient (coordConstraint ξ i)) x‖ := fun i ↦ by
    have hξ2 : ContDiff ℝ 2 ξ := hξ.smooth.of_le (by simp)
    have hc2 : ContDiff ℝ 2 (coordConstraint ξ i) := by
      rw [coordConstraint_eq_comp]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hξ2
    have hgrad_c1 : ContDiff ℝ 1 (gradient (coordConstraint ξ i)) := by
      let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
      change ContDiff ℝ 1 (L ∘ fderiv ℝ (coordConstraint ξ i))
      exact L.contDiff.comp (hc2.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num))
    exact (hgrad_c1.continuous_fderiv one_ne_zero).norm
  have hK_ne : K.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hM
    exact ⟨q₀, by change infDist q₀ _ ≤ 1; rw [infDist_zero_of_mem hq₀]; norm_num⟩
  have hbdd : ∀ i : Fin m, ∃ Cᵢ : ℝ, ∀ x ∈ K,
      ‖fderiv ℝ (gradient (coordConstraint ξ i)) x‖ ≤ Cᵢ := fun i ↦ by
    obtain ⟨xᵢ, _, hxᵢ⟩ := hK_comp.exists_isMaxOn hK_ne (hcont_i i).continuousOn
    exact ⟨‖fderiv ℝ (gradient (coordConstraint ξ i)) xᵢ‖, fun x hx ↦ hxᵢ hx⟩
  choose C_fn hC_fn using hbdd
  let C₁ : ℝ := 1 + ∑ i : Fin m, max (C_fn i) 0
  have hC₁ : 0 < C₁ := by
    have hsum : 0 ≤ ∑ i : Fin m, max (C_fn i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ 0
    linarith
  refine ⟨C₁, hC₁, fun x hx i ↦ ?_⟩
  have hxK : x ∈ K := le_of_lt ((mem_tubularDomain_iff).mp hx)
  have hle_sum : max (C_fn i) 0 ≤ ∑ j : Fin m, max (C_fn j) 0 :=
    Finset.single_le_sum (fun j _ ↦ le_max_right (C_fn j) 0) (Finset.mem_univ i)
  linarith [hC_fn i x hxK, le_max_left (C_fn i) 0]

/-- Compact specialization of Proposition 4.1: when `M` is
nonempty and compact under `ConstraintAssumptions ξ`, both `τ > 0` and an inner normal
coordinate radius `0 < τ_inner ≤ τ` exist unconditionally. -/
theorem uniform_global_tubular_domain_of_isCompact
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) :
    ∃ τ τ_inner : ℝ, 0 < τ_inner ∧ τ_inner ≤ τ ∧
      ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ) ∧
      IsOpen (tubularDomain (implicitManifold ξ) τ) ∧
      MeasurableSet (tubularDomain (implicitManifold ξ) τ) ∧
      tubularDomain (implicitManifold ξ) τ ⊆ unpSet (implicitManifold ξ) ∧
      (∀ x ∈ tubularDomain (implicitManifold ξ) τ,
        metricProjSet (implicitManifold ξ) x = {tubularProj ξ x}) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularProj ξ) (tubularDomain (implicitManifold ξ) τ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularNormalCoord ξ) (tubularDomain (implicitManifold ξ) τ) ∧
      Set.BijOn (normalBundleInv ξ)
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
          p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 p.2‖ < τ}
        (tubularDomain (implicitManifold ξ) τ) ∧
      (∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
        ‖v‖ < τ_inner →
        ‖normalGrad ξ q v‖ < τ ∧
        normalBundleInv ξ (q, v) ∈ tubularDomain (implicitManifold ξ) τ) := by
  have hamb := ambientHessianAssumptions_of_isCompact hξ hM hM_comp
  obtain ⟨τ, _, hreach, hopen, hmeas, hunp, hsing, hP_smooth, hv_smooth, _, hbij, _, _, _,
    hinner⟩ := uniform_global_tubular_domain hξ hamb hM
  have hnorm_cont : Continuous fun q : EuclideanSpace ℝ (Fin n) ↦ ‖fderiv ℝ ξ q‖ :=
    (hξ.smooth.continuous_fderiv (by simp)).norm
  obtain ⟨qₘ, _, hqₘ⟩ := hM_comp.exists_isMaxOn hM hnorm_cont.continuousOn
  obtain ⟨τ_inner, hτ_inner, hτ_le, hτ_map⟩ := hinner ‖fderiv ℝ ξ qₘ‖ fun q hq ↦ hqₘ hq
  exact ⟨τ, τ_inner, hτ_inner, hτ_le, hreach, hopen, hmeas, hunp, hsing, hP_smooth, hv_smooth,
    hbij, hτ_map⟩

end LocalAndGlobalTubular

end Papers.arxiv_2604_22055
