module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Alessandro Della Pia,
Lucia Russo, and Constantinos Siettos, "RANDSMAPs: Random-Feature/multi-Scale Neural Decoders
with Mass Preservation", arXiv:2601.14794 (v1), https://arxiv.org/abs/2601.14794. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.OrderedCompactSVD
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Geometry.Manifold.Riemannian.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Preliminaries, Mass-Preserving Matrices, and Compact Orthonormal SVD

Formalizes the mathematical preliminaries, mass-preservation invariants, benchmark manifold
parametrizations, reconstruction error metrics, and compact orthonormal SVD interface for
Dimitrios G. Patsatzis, Alessandro Della Pia, Lucia Russo, and Constantinos Siettos, *RANDSMAPs:
Random-Feature/multi-Scale Neural Decoders with Mass Preservation* (`arXiv:2601.14794v1`, Sections
2–3 and Appendices D–F), in `namespace Papers.arxiv_2601_14794`:

1. **Manifolds, tangent spaces, Riemannian metrics, and the pre-image problem**: connection to
Mathlib's Euclidean and Riemannian
   manifold hierarchy, local parametrizations (`IsLocalParametrization`), embedded tangent spaces
   (`paramTangentSpace`) and partial-derivative bases (`paramTangentBasis`) of dimension `d`
   (`finrank_paramTangentSpace_eq`), ambient Riemannian positivity, pre-image minimizers
   (`IsPreImageMinimizer`), and the 3D Swiss Roll (`swissRollParam`, `swissRollDomain`,
   `isLocalParametrization_swissRollParam`) and S-curve (`sCurveParam`, `sCurveAmbientParam`)
   benchmarks.
2. **Mass-preserving matrices and error metrics**: all-ones vectors (`onesVec`,
   `onesEuclid`), sum-to-one invariants (`IsVecMassPreserving`, `IsMassPreserving`), positive-row
   necessity, `Fin 2` witnesses, and per-point `relL2Error`, `relLInfError`, and
   `massConservationError` metrics.
3. **Compact orthonormal SVD interface**:
   strictly positive ordered compact SVD (`IsCompactSVD`), recalled from
   `PaperLib.Analysis.Matrix.OrderedCompactSVD` (`Matrix.IsOrderedCompactSVD`), with
   universal existence at rank `A.rank` (`exists_isCompactSVD`), canonical witnesses
   (`compactSVDU`, `compactSVDSigma`, `compactSVDV`), and bridges to `Matrix.rank`,
   `LinearMap.singularValues`, `Matrix.pinv`, `Matrix.tikhonovMatrix`, orthogonal column-space
   projection `U * Uᵀ = A * A.pinv`, and Bessel's inequality.

## Main declarations

- Section 1 (`template.tex`, lines 121–179, Appendices E–F): `finrank_tangentSpace_model`,
  `inner_tangentSpace_self_pos_iff`, `edist_eq_riemannianEDist`, `IsLocalParametrization`,
  `isLocalParametrization_id`, `paramTangentSpace`, `finrank_paramTangentSpace_eq`,
  `paramTangentBasis`, `inner_paramTangentSpace_self_pos`, `IsPreImageMinimizer`,
  `isPreImageMinimizer_of_apply_eq`, `swissRollParam`, `swissRollDomain`, `isOpen_swissRollDomain`,
  `isLocalParametrization_swissRollParam`, `contDiff_swissRollParam`,
  `injective_fderiv_swissRollParam`, `injective_fderiv_swissRollParam_box`,
  `finrank_paramTangentSpace_swissRollParam`, `sCurveParam`, `continuous_sCurveParam`,
  `sCurveAmbientParam`, `sCurveAmbientParam_def`, `continuous_sCurveAmbientParam`,
  `norm_sCurveAmbientParam_eq`.
- Section 2 (`template.tex`, lines 181–198, Appendix D): `onesVec`, `onesEuclid`,
  `IsVecMassPreserving`, `IsMassPreserving`, `isMassPreserving_iff_col_sum`,
  `isMassPreserving_iff_transpose_mulVec`, `relL2Error`, `relLInfError`, `massConservationError`.
- Section 3 (`template.tex`, lines 388–410, 846–855, 937–961): `IsCompactSVD`,
  `isCompactSVD_def`, `isCompactSVD_iff`, `IsCompactSVD.eq_mul`, `IsCompactSVD.left_orth`,
  `IsCompactSVD.right_orth`, `IsCompactSVD.pos_sv`, `IsCompactSVD.antitone_sv`,
  `exists_isCompactSVD`, `compactSVDU`, `compactSVDSigma`, `compactSVDV`,
  `isCompactSVD_compactSVD`, `IsCompactSVD.rank_eq`, `IsCompactSVD.pinv_eq`,
  `IsCompactSVD.tikhonovMatrix_eq`, `IsCompactSVD.mul_transpose_eq_mul_pinv`,
  `IsCompactSVD.mul_transpose_mulVec_eq_self_iff`, `IsCompactSVD.col_mem_range`,
  `IsCompactSVD.sum_sq_transpose_mulVec_le`, `IsCompactSVD.sigma_eq_singularValues`.

## Formalization notes

None.
-/

public section

/-! ## Section 1: Manifolds, Tangent Spaces, Riemannian Metrics, and the Pre-Image Problem -/

namespace Papers.arxiv_2601_14794

open Filter Matrix
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

section AbstractManifoldHierarchy

/-- On a charted space `M` modeled on `EuclideanSpace ℝ (Fin d)`, `TangentSpace (𝓡 d) p` has
dimension `d` and total space equivalent to `TangentBundle (𝓡 d) M`. -/
theorem finrank_tangentSpace_model {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (p : M) :
    Module.finrank ℝ (TangentSpace (𝓡 d) p) = d ∧
      Nonempty (Bundle.TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d) : M → Type _) ≃
        TangentBundle (𝓡 d) M) := by
  refine ⟨?_, ⟨Equiv.refl _⟩⟩
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d
  rw [finrank_euclideanSpace, Fintype.card_fin]

/-- On a `RiemannianBundle`, the fiberwise Riemannian inner product is positive definite. -/
theorem inner_tangentSpace_self_pos_iff {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [Bundle.RiemannianBundle (fun p : M ↦ TangentSpace (𝓡 d) p)]
    (p : M) (v : TangentSpace (𝓡 d) p) : 0 < ⟪v, v⟫_ℝ ↔ v ≠ 0 := real_inner_self_pos

/-- On a Riemannian manifold `M`, `edist` coincides with `Manifold.riemannianEDist (𝓡 d)`. -/
theorem edist_eq_riemannianEDist {d : ℕ} {M : Type*} [PseudoEMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [Bundle.RiemannianBundle (fun p : M ↦ TangentSpace (𝓡 d) p)]
    [IsRiemannianManifold (𝓡 d) M] (p q : M) :
    edist p q = Manifold.riemannianEDist (𝓡 d) p q := IsRiemannianManifold.out p q

end AbstractManifoldHierarchy

section LocalParametrization

/-- A map `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)` is a class-`C^k` immersed
*local parametrization* from `U` onto `W` if `U` is open, `f` maps `U` bijectively and
`C^k`-smoothly onto `W` with a `C^k` local coordinate inverse `g` on `W`, and `fderiv ℝ f v` is
injective at every `v ∈ U`. -/
@[expose] def IsLocalParametrization (k : WithTop ℕ∞) {d M : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d))) (W : Set (EuclideanSpace ℝ (Fin M)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)) : Prop :=
  IsOpen U ∧ Set.BijOn f U W ∧ ContDiffOn ℝ k f U ∧
    (∃ g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin d),
      Set.InvOn g f U W ∧ ContDiffOn ℝ k g W) ∧
    ∀ v ∈ U, Function.Injective (fderiv ℝ f v)

/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsLocalParametrization`. -/
theorem isLocalParametrization_def (k : WithTop ℕ∞) {d M : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d))) (W : Set (EuclideanSpace ℝ (Fin M)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)) :
    IsLocalParametrization k U W f ↔
      IsOpen U ∧ Set.BijOn f U W ∧ ContDiffOn ℝ k f U ∧
        (∃ g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin d),
          Set.InvOn g f U W ∧ ContDiffOn ℝ k g W) ∧
        ∀ v ∈ U, Function.Injective (fderiv ℝ f v) := Iff.rfl

@[simp, grind =] theorem isLocalParametrization_iff {k : WithTop ℕ∞} {d M : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set (EuclideanSpace ℝ (Fin M))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)} :
    IsLocalParametrization k U W f ↔
      IsOpen U ∧ Set.BijOn f U W ∧ ContDiffOn ℝ k f U ∧
        (∃ g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin d),
          Set.InvOn g f U W ∧ ContDiffOn ℝ k g W) ∧
        ∀ v ∈ U, Function.Injective (fderiv ℝ f v) := Iff.rfl

/-- Projects openness of `U` from `IsLocalParametrization`. -/
theorem IsLocalParametrization.isOpen {k : WithTop ℕ∞} {d M : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set (EuclideanSpace ℝ (Fin M))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)}
    (hf : IsLocalParametrization k U W f) : IsOpen U := hf.1
/-- Projects `Set.BijOn f U W` from `IsLocalParametrization`. -/
theorem IsLocalParametrization.bijOn {k : WithTop ℕ∞} {d M : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set (EuclideanSpace ℝ (Fin M))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)}
    (hf : IsLocalParametrization k U W f) : Set.BijOn f U W := hf.2.1
/-- Projects `ContDiffOn ℝ k f U` from `IsLocalParametrization`. -/
theorem IsLocalParametrization.contDiffOn {k : WithTop ℕ∞} {d M : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set (EuclideanSpace ℝ (Fin M))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)}
    (hf : IsLocalParametrization k U W f) : ContDiffOn ℝ k f U := hf.2.2.1
/-- Projects existence of a `C^k` local inverse chart `g` on `W`. -/
theorem IsLocalParametrization.exists_invOn {k : WithTop ℕ∞} {d M : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set (EuclideanSpace ℝ (Fin M))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)}
    (hf : IsLocalParametrization k U W f) :
    ∃ g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin d),
      Set.InvOn g f U W ∧ ContDiffOn ℝ k g W := hf.2.2.2.1
/-- Projects injectivity of `fderiv ℝ f v` at `v ∈ U` from `IsLocalParametrization`. -/
theorem IsLocalParametrization.injective_fderiv {k : WithTop ℕ∞} {d M : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set (EuclideanSpace ℝ (Fin M))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)}
    (hf : IsLocalParametrization k U W f) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ U) :
    Function.Injective (fderiv ℝ f v) := hf.2.2.2.2 v hv

/-- On any open `U ⊆ ℝ^d`, the identity map is a `C^k` local parametrization onto `U`. -/
theorem isLocalParametrization_id (k : WithTop ℕ∞) {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) : IsLocalParametrization k U U id :=
  ⟨hU, Set.bijOn_id U, contDiffOn_id, ⟨id, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, contDiffOn_id⟩,
    fun v _ ↦ by rw [fderiv_id]; exact Function.injective_id⟩

/-- Embedded *tangent space* `T_p ℳ = Df_v(ℝ^d)` in `ℝ^M` at `p = f(v)`. -/
@[expose] noncomputable def paramTangentSpace {d M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M))
    (v : EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin M)) :=
  LinearMap.range (fderiv ℝ f v).toLinearMap
/-- Definitional formula for `Papers.arxiv_2601_14794.paramTangentSpace`. -/
theorem paramTangentSpace_def {d M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)) (v : EuclideanSpace ℝ (Fin d)) :
    paramTangentSpace f v = LinearMap.range (fderiv ℝ f v).toLinearMap := rfl
@[simp, grind =] theorem mem_paramTangentSpace_iff {d M : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)}
    {v : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin M)} :
    w ∈ paramTangentSpace f v ↔ ∃ u : EuclideanSpace ℝ (Fin d), fderiv ℝ f v u = w :=
  LinearMap.mem_range
/-- When `fderiv ℝ f v` is injective, `paramTangentSpace f v` has dimension `d`. -/
theorem finrank_paramTangentSpace_eq {d M : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)}
    {v : EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective (fderiv ℝ f v)) :
    Module.finrank ℝ (paramTangentSpace f v) = d := by
  rw [paramTangentSpace_def, LinearMap.finrank_range_of_inj hinj,
    finrank_euclideanSpace, Fintype.card_fin]

/-- Coordinate partial-derivative basis `{Df_v(e_1), …, Df_v(e_d)}` of `paramTangentSpace f v`. -/
@[expose] noncomputable def paramTangentBasis {d M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M))
    (v : EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective (fderiv ℝ f v)) :
    Module.Basis (Fin d) ℝ (paramTangentSpace f v) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map
    (LinearEquiv.ofInjective (fderiv ℝ f v).toLinearMap hinj)
/-- Definitional formula for `Papers.arxiv_2601_14794.paramTangentBasis`. -/
theorem paramTangentBasis_def {d M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M))
    (v : EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective (fderiv ℝ f v)) :
    paramTangentBasis f v hinj =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map
        (LinearEquiv.ofInjective (fderiv ℝ f v).toLinearMap hinj) := rfl
/-- Each `j`-th basis vector of `paramTangentBasis` equals
`fderiv ℝ f v (EuclideanSpace.single j 1)`. -/
@[simp, grind =] theorem coe_paramTangentBasis_apply {d M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M))
    (v : EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective (fderiv ℝ f v)) (j : Fin d) :
    ((paramTangentBasis f v hinj j : paramTangentSpace f v) : EuclideanSpace ℝ (Fin M)) =
      fderiv ℝ f v (EuclideanSpace.single j 1) := by
  have hmap := congrArg Subtype.val
    (Module.Basis.map_apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (LinearEquiv.ofInjective (fderiv ℝ f v).toLinearMap hinj) j)
  exact hmap.trans (by
    rw [OrthonormalBasis.coe_toBasis, LinearEquiv.ofInjective_apply,
      ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_apply])
/-- Positive-definiteness of the ambient-induced inner product on `paramTangentSpace f v`. -/
theorem inner_paramTangentSpace_self_pos {d M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M))
    (v : EuclideanSpace ℝ (Fin d)) {w : paramTangentSpace f v} (hw : w ≠ 0) :
    0 < ⟪w, w⟫_ℝ := real_inner_self_pos.mpr hw
/-- Characterization of positivity of the ambient-induced inner product on `paramTangentSpace`. -/
@[grind =] theorem inner_paramTangentSpace_self_pos_iff {d M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M))
    (v : EuclideanSpace ℝ (Fin d)) (w : paramTangentSpace f v) :
    0 < ⟪w, w⟫_ℝ ↔ w ≠ 0 := real_inner_self_pos

end LocalParametrization

section PreImageProblem

/-- A vector `xHat : EuclideanSpace ℝ (Fin M)` is a *pre-image minimizer* for an encoder
`Ψ : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin d)` and latent target `yStar` if it
minimizes `‖Ψ x - yStar‖ ^ 2` globally. -/
@[expose] def IsPreImageMinimizer {M d : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin d)) (xHat : EuclideanSpace ℝ (Fin M)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin M), ‖Ψ xHat - yStar‖ ^ 2 ≤ ‖Ψ x - yStar‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsPreImageMinimizer`. -/
theorem isPreImageMinimizer_def {M d : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin d)) (xHat : EuclideanSpace ℝ (Fin M)) :
    IsPreImageMinimizer Ψ yStar xHat ↔
      ∀ x : EuclideanSpace ℝ (Fin M), ‖Ψ xHat - yStar‖ ^ 2 ≤ ‖Ψ x - yStar‖ ^ 2 := Iff.rfl

@[simp, grind =] theorem isPreImageMinimizer_iff {M d : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin d)} {xHat : EuclideanSpace ℝ (Fin M)} :
    IsPreImageMinimizer Ψ yStar xHat ↔
      ∀ x : EuclideanSpace ℝ (Fin M), ‖Ψ xHat - yStar‖ ^ 2 ≤ ‖Ψ x - yStar‖ ^ 2 := Iff.rfl

/-- Any exact pre-image `xHat` satisfying `Ψ xHat = yStar` is a global pre-image minimizer. -/
theorem isPreImageMinimizer_of_apply_eq {M d : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin d)} {xHat : EuclideanSpace ℝ (Fin M)}
    (h : Ψ xHat = yStar) : IsPreImageMinimizer Ψ yStar xHat := fun x ↦ by
  rw [h, sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _

end PreImageProblem

section BenchmarkManifolds

/-- The noiseless 3-dimensional *Swiss Roll* benchmark parametrization `ℝ^2 → ℝ^3` mapping intrinsic
coordinates `u = (θ, z)` to `((θ + 0.1 z) sin θ / 4, (θ + 0.1 z) cos θ / 4, z)`. -/
@[expose] noncomputable def swissRollParam (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![ (u 0 + (1 / 10 : ℝ) * u 1) * Real.sin (u 0) / 4,
       (u 0 + (1 / 10 : ℝ) * u 1) * Real.cos (u 0) / 4,
       u 1 ]

/-- Definitional formula for `Papers.arxiv_2601_14794.swissRollParam`. -/
theorem swissRollParam_def (u : EuclideanSpace ℝ (Fin 2)) :
    swissRollParam u = WithLp.toLp 2 ![ (u 0 + (1 / 10 : ℝ) * u 1) * Real.sin (u 0) / 4,
      (u 0 + (1 / 10 : ℝ) * u 1) * Real.cos (u 0) / 4, u 1 ] := rfl

@[simp, grind =] theorem swissRollParam_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    swissRollParam u 0 = (u 0 + (1 / 10 : ℝ) * u 1) * Real.sin (u 0) / 4 := rfl
@[simp, grind =] theorem swissRollParam_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    swissRollParam u 1 = (u 0 + (1 / 10 : ℝ) * u 1) * Real.cos (u 0) / 4 := rfl
@[simp, grind =] theorem swissRollParam_apply_two (u : EuclideanSpace ℝ (Fin 2)) :
    swissRollParam u 2 = u 1 := rfl

/-- The Swiss Roll parametrization `swissRollParam` is `C^∞`-smooth on `ℝ^2`. -/
theorem contDiff_swissRollParam : ContDiff ℝ ∞ swissRollParam := by
  rw [contDiff_piLp]; intro i
  have h0 : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) :=
    contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))
  have h1 : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) :=
    contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))
  fin_cases i
  · exact ((h0.add (contDiff_const.mul h1)).mul (Real.contDiff_sin.comp h0)).div_const 4
  · exact ((h0.add (contDiff_const.mul h1)).mul (Real.contDiff_cos.comp h0)).div_const 4
  · exact h1

private lemma hasFDerivAt_swissRollParam (u : EuclideanSpace ℝ (Fin 2)) :
    let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let r : ℝ := u 0 + (1 / 10 : ℝ) * u 1
    let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (1 / 4 : ℝ) • (Real.sin (u 0) • (L0 + (1 / 10 : ℝ) • L1) + (r * Real.cos (u 0)) • L0)
    let c1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (1 / 4 : ℝ) • (Real.cos (u 0) • (L0 + (1 / 10 : ℝ) • L1) - (r * Real.sin (u 0)) • L0)
    HasFDerivAt swissRollParam
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![c0, c1, L1])) u := by
  intro L0 L1 r c0 c1
  have hr : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ L0 v + (1 / 10 : ℝ) * L1 v)
      (L0 + (1 / 10 : ℝ) • L1) u := by
    convert L0.hasFDerivAt.add (L1.hasFDerivAt.const_smul (1 / 10 : ℝ)) using 1
  have hsin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (L0 v))
      (Real.cos (L0 u) • L0) u := (Real.hasDerivAt_sin (L0 u)).comp_hasFDerivAt u L0.hasFDerivAt
  have hcos : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (L0 v))
      ((-Real.sin (L0 u)) • L0) u := (Real.hasDerivAt_cos (L0 u)).comp_hasFDerivAt u L0.hasFDerivAt
  have hc0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (v 0 + (1 / 10 : ℝ) * v 1) * Real.sin (v 0) / 4) c0 u := by
    convert (hr.mul hsin).const_smul (1 / 4 : ℝ) using 1
    · ext v; simp [L0, L1]; ring
    · ext h; simp only [c0, r, L0, L1, FunLike.coe_smul, FunLike.coe_add,
        Pi.smul_apply, Pi.add_apply, PiLp.proj_apply, smul_eq_mul]; ring
  have hc1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (v 0 + (1 / 10 : ℝ) * v 1) * Real.cos (v 0) / 4) c1 u := by
    convert (hr.mul hcos).const_smul (1 / 4 : ℝ) using 1
    · ext v; simp [L0, L1]; ring
    · ext h; simp only [c1, r, L0, L1, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, PiLp.proj_apply, smul_eq_mul]; ring
  have hpi : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
      ![ (v 0 + (1 / 10 : ℝ) * v 1) * Real.sin (v 0) / 4,
         (v 0 + (1 / 10 : ℝ) * v 1) * Real.cos (v 0) / 4,
         v 1 ]) (ContinuousLinearMap.pi ![c0, c1, L1]) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> [exact hc0; exact hc1; exact L1.hasFDerivAt]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u hpi

/-- Whenever `u 0 + (1 / 10) * u 1 ≠ 0`, `fderiv ℝ swissRollParam u` is injective. -/
theorem injective_fderiv_swissRollParam {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u 0 + (1 / 10 : ℝ) * u 1 ≠ 0) :
    Function.Injective (fderiv ℝ swissRollParam u) := by
  intro v₁ v₂ hv
  have hh : fderiv ℝ swissRollParam u (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  set h := v₁ - v₂
  rw [(hasFDerivAt_swissRollParam u).fderiv] at hh
  have hh0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hh
  have hh1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hh
  have hh2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hh
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply, ContinuousLinearMap.pi_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, PiLp.proj_apply, smul_eq_mul, PiLp.zero_apply] at hh0 hh1 hh2
  have hcomb : (u 0 + (1 / 10 : ℝ) * u 1) * h 0 = 0 := by
    have htrig := Real.sin_sq_add_cos_sq (u 0)
    have eq1 : Real.cos (u 0) * (4 * ((1 / 4 : ℝ) * (Real.sin (u 0) * (h 0 + 1 / 10 * h 1) +
        (u 0 + 1 / 10 * u 1) * Real.cos (u 0) * h 0))) -
      Real.sin (u 0) * (4 * ((1 / 4 : ℝ) * (Real.cos (u 0) * (h 0 + 1 / 10 * h 1) -
        (u 0 + 1 / 10 * u 1) * Real.sin (u 0) * h 0))) = 0 := by rw [hh0, hh1]; ring
    calc (u 0 + (1 / 10 : ℝ) * u 1) * h 0
        = (u 0 + (1 / 10 : ℝ) * u 1) * (Real.sin (u 0) ^ 2 + Real.cos (u 0) ^ 2) * h 0 := by
            rw [htrig, mul_one]
      _ = _ := by linarith
  have hh0_zero : h 0 = 0 := (mul_eq_zero.mp hcomb).resolve_left hu
  have hzero : h = 0 := by ext i; fin_cases i <;> [exact hh0_zero; exact hh2]
  exact sub_eq_zero.mp hzero

/-- On `θ ∈ (π, 4π)` and `z ∈ (-5, 5)`, `fderiv ℝ swissRollParam u` is injective. -/
theorem injective_fderiv_swissRollParam_box {u : EuclideanSpace ℝ (Fin 2)}
    (hθ : u 0 ∈ Set.Ioo Real.pi (4 * Real.pi)) (hz : u 1 ∈ Set.Ioo (-5 : ℝ) 5) :
    Function.Injective (fderiv ℝ swissRollParam u) :=
  injective_fderiv_swissRollParam (by linarith [Real.pi_gt_three, hθ.1, hz.1])

/-- Whenever `u 0 + (1 / 10) * u 1 ≠ 0`, `paramTangentSpace swissRollParam u` has dimension `2`. -/
theorem finrank_paramTangentSpace_swissRollParam {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u 0 + (1 / 10 : ℝ) * u 1 ≠ 0) :
    Module.finrank ℝ (paramTangentSpace swissRollParam u) = 2 :=
  finrank_paramTangentSpace_eq (injective_fderiv_swissRollParam hu)

/-- On `θ ∈ (π, 4π)` and `z ∈ (-5, 5)`, `paramTangentSpace swissRollParam u` has dimension `2`. -/
theorem finrank_paramTangentSpace_swissRollParam_box {u : EuclideanSpace ℝ (Fin 2)}
    (hθ : u 0 ∈ Set.Ioo Real.pi (4 * Real.pi)) (hz : u 1 ∈ Set.Ioo (-5 : ℝ) 5) :
    Module.finrank ℝ (paramTangentSpace swissRollParam u) = 2 :=
  finrank_paramTangentSpace_eq (injective_fderiv_swissRollParam_box hθ hz)

/-- Open parameter rectangle `(π, 2π) × (-5, 5) ⊆ ℝ^2` on which `swissRollParam` is a global
diffeomorphism onto its image in `ℝ^3`. -/
@[expose] def swissRollDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Set.Ioo Real.pi (2 * Real.pi) ∧ u 1 ∈ Set.Ioo (-5 : ℝ) 5}

/-- Definitional formula for `Papers.arxiv_2601_14794.swissRollDomain`. -/
theorem swissRollDomain_def :
    swissRollDomain = {u : EuclideanSpace ℝ (Fin 2) |
      u 0 ∈ Set.Ioo Real.pi (2 * Real.pi) ∧ u 1 ∈ Set.Ioo (-5 : ℝ) 5} := rfl

@[simp, grind =] theorem mem_swissRollDomain_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ swissRollDomain ↔ u 0 ∈ Set.Ioo Real.pi (2 * Real.pi) ∧ u 1 ∈ Set.Ioo (-5 : ℝ) 5 :=
  Iff.rfl

/-- The Swiss Roll parameter rectangle `swissRollDomain` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_swissRollDomain : IsOpen swissRollDomain :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private noncomputable def swissRollInv (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.pi + Real.arccos (-4 * x 1 / Real.sqrt ((4 * x 0) ^ 2 + (4 * x 1) ^ 2)), x 2]

private lemma swissRollParam_denom_eq (u : EuclideanSpace ℝ (Fin 2)) :
    (4 * swissRollParam u 0) ^ 2 + (4 * swissRollParam u 1) ^ 2 =
      (u 0 + (1 / 10 : ℝ) * u 1) ^ 2 := by
  rw [swissRollParam_apply_zero, swissRollParam_apply_one]
  linear_combination (u 0 + (1 / 10 : ℝ) * u 1) ^ 2 * Real.sin_sq_add_cos_sq (u 0)

private lemma swissRollParam_ratio_eq {u : EuclideanSpace ℝ (Fin 2)}
    (hr : 0 < u 0 + (1 / 10 : ℝ) * u 1) :
    -4 * swissRollParam u 1 /
        Real.sqrt ((4 * swissRollParam u 0) ^ 2 + (4 * swissRollParam u 1) ^ 2) =
      -Real.cos (u 0) := by
  rw [swissRollParam_denom_eq, Real.sqrt_sq hr.le, swissRollParam_apply_one]
  have h10 : u 0 * 10 + u 1 ≠ 0 := by linarith
  field_simp [hr.ne', h10]

private lemma swissRollInv_swissRollParam {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ swissRollDomain) : swissRollInv (swissRollParam u) = u := by
  rcases hu with ⟨⟨hθ0, hθ1⟩, ⟨hz0, _⟩⟩
  have hr : 0 < u 0 + (1 / 10 : ℝ) * u 1 := by linarith [Real.pi_gt_three]
  have harccos :
      Real.pi + Real.arccos (-4 * swissRollParam u 1 /
        Real.sqrt ((4 * swissRollParam u 0) ^ 2 + (4 * swissRollParam u 1) ^ 2)) = u 0 := by
    rw [swissRollParam_ratio_eq hr, ← Real.cos_sub_pi,
      Real.arccos_cos (sub_nonneg.mpr hθ0.le) (by linarith), add_sub_cancel]
  ext i; fin_cases i
  · simpa [swissRollInv] using harccos
  · simp [swissRollInv]

private lemma contDiffAt_swissRollInv {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ swissRollDomain) : ContDiffAt ℝ ∞ swissRollInv (swissRollParam u) := by
  rcases hu with ⟨⟨hθ0, hθ1⟩, ⟨hz0, _⟩⟩
  have hr : 0 < u 0 + (1 / 10 : ℝ) * u 1 := by linarith [Real.pi_gt_three]
  have h0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))
  have h1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) :=
    contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))
  have h2 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) :=
    contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))
  have hden_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (4 * y 0) ^ 2 + (4 * y 1) ^ 2) :=
    ((contDiff_const.mul h0).pow 2).add ((contDiff_const.mul h1).pow 2)
  have hden_ne : (4 * swissRollParam u 0) ^ 2 + (4 * swissRollParam u 1) ^ 2 ≠ 0 := by
    rw [swissRollParam_denom_eq]; exact pow_ne_zero 2 hr.ne'
  have hsqrt_ne :
      Real.sqrt ((4 * swissRollParam u 0) ^ 2 + (4 * swissRollParam u 1) ^ 2) ≠ 0 := by
    rw [swissRollParam_denom_eq, Real.sqrt_sq hr.le]; exact hr.ne'
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    -4 * y 1 / Real.sqrt ((4 * y 0) ^ 2 + (4 * y 1) ^ 2)
  have hq_cd : ContDiffAt ℝ ∞ q (swissRollParam u) :=
    (contDiff_const.mul h1).contDiffAt.div (hden_cd.contDiffAt.sqrt hden_ne) hsqrt_ne
  have hqx : q (swissRollParam u) = -Real.cos (u 0) := swissRollParam_ratio_eq hr
  have hsin_ne : Real.sin (u 0) ≠ 0 := by
    have hsp := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ0) (by linarith)
    rw [Real.sin_sub_pi] at hsp; linarith
  have hq_neneg1 : q (swissRollParam u) ≠ -1 := by
    rw [hqx]; intro h; exact hsin_ne (by nlinarith [Real.sin_sq_add_cos_sq (u 0)])
  have hq_ne1 : q (swissRollParam u) ≠ 1 := by
    rw [hqx]; intro h; exact hsin_ne (by nlinarith [Real.sin_sq_add_cos_sq (u 0)])
  have harccos_cd : ContDiffAt ℝ ∞ (fun y ↦ Real.pi + Real.arccos (q y)) (swissRollParam u) :=
    contDiffAt_const.add ((Real.contDiffAt_arccos hq_neneg1 hq_ne1).comp (swissRollParam u) hq_cd)
  have hpi : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ![Real.pi + Real.arccos (q y), y 2]) (swissRollParam u) := by
    rw [contDiffAt_pi]; intro i; fin_cases i <;> [exact harccos_cd; exact h2.contDiffAt]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp (swissRollParam u) hpi

/-- **Non-degenerate `d < M` (`2 < 3`) local parametrization witness.** On the open rectangle
`swissRollDomain = (π, 2π) × (-5, 5) ⊆ ℝ^2`, `swissRollParam` is a `C^∞` immersed local
parametrization onto its image `swissRollParam '' swissRollDomain ⊆ ℝ^3` (Definition 1,
`\eqref{eq:defman}`, and Appendix E, `\eqref{eq:SwissRolleq}`). -/
theorem isLocalParametrization_swissRollParam :
    IsLocalParametrization ∞ swissRollDomain (swissRollParam '' swissRollDomain)
      swissRollParam := by
  have hleft : Set.LeftInvOn swissRollInv swissRollParam swissRollDomain :=
    fun _ hu ↦ swissRollInv_swissRollParam hu
  have hright : Set.RightInvOn swissRollInv swissRollParam (swissRollParam '' swissRollDomain) := by
    rintro _ ⟨u, hu, rfl⟩; rw [hleft hu]
  refine ⟨isOpen_swissRollDomain, ⟨Set.mapsTo_image _ _, hleft.injOn, Set.surjOn_image _ _⟩,
    contDiff_swissRollParam.contDiffOn, ⟨swissRollInv, ⟨hleft, hright⟩, ?_⟩,
    fun v hv ↦ injective_fderiv_swissRollParam (by linarith [Real.pi_gt_three, hv.1.1, hv.2.1])⟩
  rintro _ ⟨u, hu, rfl⟩; exact (contDiffAt_swissRollInv hu).contDiffWithinAt

/-- The noiseless 3-dimensional *S-curve* benchmark parametrization `(θ, w) ↦ (sin θ, w,
sign(θ) (cos θ - 1))` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def sCurveParam (θ w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![ Real.sin θ, w, (if 0 < θ then (1 : ℝ) else if θ < 0 then -1 else 0) * (Real.cos θ - 1) ]

/-- Definitional formula for `Papers.arxiv_2601_14794.sCurveParam`. -/
theorem sCurveParam_def (θ w : ℝ) :
    sCurveParam θ w = WithLp.toLp 2 ![ Real.sin θ, w,
      (if 0 < θ then (1 : ℝ) else if θ < 0 then -1 else 0) * (Real.cos θ - 1) ] := rfl

@[simp, grind =] theorem sCurveParam_apply_zero (θ w : ℝ) : sCurveParam θ w 0 = Real.sin θ := rfl
@[simp, grind =] theorem sCurveParam_apply_one (θ w : ℝ) : sCurveParam θ w 1 = w := rfl
@[simp, grind =] theorem sCurveParam_apply_two (θ w : ℝ) :
    sCurveParam θ w 2 =
      (if 0 < θ then (1 : ℝ) else if θ < 0 then -1 else 0) * (Real.cos θ - 1) := rfl

private lemma continuous_sign_mul_cos_sub_one :
    Continuous (fun θ : ℝ ↦
      (if 0 < θ then (1 : ℝ) else if θ < 0 then -1 else 0) * (Real.cos θ - 1)) := by
  have hpaste :
      (fun θ : ℝ ↦ (if 0 < θ then (1 : ℝ) else if θ < 0 then -1 else 0) * (Real.cos θ - 1)) =
        fun θ : ℝ ↦ if 0 ≤ θ then Real.cos θ - 1 else -(Real.cos θ - 1) := by
    ext θ; rcases lt_trichotomy 0 θ with hpos | rfl | hneg
    · simp [hpos, hpos.le]
    · simp
    · simp [not_lt.mpr hneg.le, hneg, not_le.mpr hneg]
  rw [hpaste]
  refine Continuous.if_le (Real.continuous_cos.sub continuous_const)
    (Real.continuous_cos.sub continuous_const).neg continuous_const continuous_id fun θ hθ ↦ ?_
  subst hθ; simp

/-- Despite the discontinuous sign factor `sign(θ)`, `(θ, w) ↦ sCurveParam θ w` is continuous. -/
theorem continuous_sCurveParam : Continuous (fun p : ℝ × ℝ ↦ sCurveParam p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]; intro i; fin_cases i
  · exact Real.continuous_sin.comp continuous_fst
  · exact continuous_snd
  · exact continuous_sign_mul_cos_sub_one.comp continuous_fst

/-- Ambient `M`-dimensional S-curve parametrization `x(θ, w) = R z(θ, w)` obtained by linearly
projecting `sCurveParam θ w ∈ ℝ^3` into `EuclideanSpace ℝ (Fin M)` via
`R : Matrix (Fin M) (Fin 3) ℝ` (Appendix F). -/
@[expose] noncomputable def sCurveAmbientParam {M : ℕ} (R : Matrix (Fin M) (Fin 3) ℝ)
    (θ w : ℝ) : EuclideanSpace ℝ (Fin M) :=
  R.toEuclideanLin (sCurveParam θ w)

/-- Definitional formula for `Papers.arxiv_2601_14794.sCurveAmbientParam`. -/
theorem sCurveAmbientParam_def {M : ℕ} (R : Matrix (Fin M) (Fin 3) ℝ) (θ w : ℝ) :
    sCurveAmbientParam R θ w = R.toEuclideanLin (sCurveParam θ w) := rfl

/-- For every `R : Matrix (Fin M) (Fin 3) ℝ`, `(θ, w) ↦ sCurveAmbientParam R θ w` is continuous. -/
theorem continuous_sCurveAmbientParam {M : ℕ} (R : Matrix (Fin M) (Fin 3) ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ sCurveAmbientParam R p.1 p.2) :=
  (LinearMap.continuous_of_finiteDimensional R.toEuclideanLin).comp continuous_sCurveParam

/-- When `R : Matrix (Fin M) (Fin 3) ℝ` has orthonormal columns (`Rᵀ * R = 1`),
`‖sCurveAmbientParam R θ w‖ = ‖sCurveParam θ w‖`. -/
theorem norm_sCurveAmbientParam_eq {M : ℕ} {R : Matrix (Fin M) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
    (θ w : ℝ) : ‖sCurveAmbientParam R θ w‖ = ‖sCurveParam θ w‖ := by
  rw [sCurveAmbientParam_def]
  have hq := R.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin M) (Fin M) ℝ)
    (sCurveParam θ w)
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hR,
    show (1 : Matrix (Fin M) (Fin M) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
    show (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
    LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq

end BenchmarkManifolds

/-! ## Section 2: Mass-Preserving Matrices and Reconstruction Error Metrics -/

section MassPreservation

/-- The `n`-dimensional real vector of ones `1_n : Fin n → ℝ`. -/
@[expose] def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1
/-- Definitional formula for `Papers.arxiv_2601_14794.onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := rfl
@[simp, grind =] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl
/-- The dot product of `onesVec n` with itself equals `n`. -/
@[grind =] theorem dotProduct_onesVec_self (n : ℕ) :
    onesVec n ⬝ᵥ onesVec n = (n : ℝ) := by simp [dotProduct]
/-- Left dot product with `onesVec n` sums the entries of `v : Fin n → ℝ`. -/
@[simp, grind =] theorem dotProduct_onesVec_left {n : ℕ} (v : Fin n → ℝ) :
    onesVec n ⬝ᵥ v = ∑ i : Fin n, v i := by simp [dotProduct]
/-- Right dot product with `onesVec n` sums the entries of `v : Fin n → ℝ`. -/
@[simp, grind =] theorem dotProduct_onesVec_right {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ onesVec n = ∑ i : Fin n, v i := by simp [dotProduct]

/-- The `n`-dimensional Euclidean vector of ones `1_n : EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def onesEuclid (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (onesVec n)
/-- Definitional formula for `Papers.arxiv_2601_14794.onesEuclid`. -/
theorem onesEuclid_def (n : ℕ) : onesEuclid n = WithLp.toLp 2 (onesVec n) := rfl
@[simp, grind =] theorem onesEuclid_apply (n : ℕ) (i : Fin n) : onesEuclid n i = 1 := rfl
@[simp] theorem ofLp_onesEuclid (n : ℕ) : (onesEuclid n).ofLp = onesVec n := rfl
/-- The squared Euclidean norm of `onesEuclid n` equals `n`. -/
@[grind =] theorem norm_onesEuclid_sq (n : ℕ) : ‖onesEuclid n‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp
/-- The Euclidean norm of `onesEuclid n` equals `√n`. -/
@[simp, grind =] theorem norm_onesEuclid (n : ℕ) : ‖onesEuclid n‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_onesEuclid_sq]

/-- A vector `x : Fin M → ℝ` is *mass-preserving* if `1_Mᵀ x = 1`. -/
@[expose] def IsVecMassPreserving {M : ℕ} (x : Fin M → ℝ) : Prop := onesVec M ⬝ᵥ x = 1
/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsVecMassPreserving`. -/
theorem isVecMassPreserving_def {M : ℕ} (x : Fin M → ℝ) :
    IsVecMassPreserving x ↔ onesVec M ⬝ᵥ x = 1 := Iff.rfl
@[simp, grind =] theorem isVecMassPreserving_iff {M : ℕ} {x : Fin M → ℝ} :
    IsVecMassPreserving x ↔ ∑ i : Fin M, x i = 1 := by
  rw [isVecMassPreserving_def, dotProduct_onesVec_left]

/-- A matrix `X : Matrix (Fin M) (Fin N) ℝ` is *mass-preserving* if `1_Mᵀ X = 1_Nᵀ`. -/
@[expose] def IsMassPreserving {M N : ℕ} (X : Matrix (Fin M) (Fin N) ℝ) : Prop :=
  vecMul (onesVec M) X = onesVec N
/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsMassPreserving`. -/
theorem isMassPreserving_def {M N : ℕ} (X : Matrix (Fin M) (Fin N) ℝ) :
    IsMassPreserving X ↔ vecMul (onesVec M) X = onesVec N := Iff.rfl
/-- `X` is mass-preserving if and only if each column of `X` sums to `1`. -/
@[simp, grind =] theorem isMassPreserving_iff_col_sum {M N : ℕ} {X : Matrix (Fin M) (Fin N) ℝ} :
    IsMassPreserving X ↔ ∀ j : Fin N, ∑ i : Fin M, X i j = 1 := by
  rw [isMassPreserving_def, funext_iff]
  exact forall_congr' fun _ ↦ by simp [vecMul, dotProduct]
/-- `X` is mass-preserving if and only if `Xᵀ *ᵥ onesVec M = onesVec N`. -/
theorem isMassPreserving_iff_transpose_mulVec {M N : ℕ} {X : Matrix (Fin M) (Fin N) ℝ} :
    IsMassPreserving X ↔ Xᵀ *ᵥ onesVec M = onesVec N := by
  rw [isMassPreserving_def, mulVec_transpose]
/-- Unpacks `IsMassPreserving X` as `vecMul (onesVec M) X = onesVec N`. -/
theorem IsMassPreserving.vecMul_onesVec {M N : ℕ} {X : Matrix (Fin M) (Fin N) ℝ}
    (hX : IsMassPreserving X) : vecMul (onesVec M) X = onesVec N := hX
/-- Unpacks `IsMassPreserving X` in transposed form `Xᵀ *ᵥ onesVec M = onesVec N`. -/
theorem IsMassPreserving.transpose_mulVec {M N : ℕ} {X : Matrix (Fin M) (Fin N) ℝ}
    (hX : IsMassPreserving X) : Xᵀ *ᵥ onesVec M = onesVec N :=
  isMassPreserving_iff_transpose_mulVec.mp hX
/-- Every column of a mass-preserving matrix satisfies `IsVecMassPreserving`. -/
theorem IsMassPreserving.col_isVecMassPreserving {M N : ℕ} {X : Matrix (Fin M) (Fin N) ℝ}
    (hX : IsMassPreserving X) (j : Fin N) : IsVecMassPreserving (fun i ↦ X i j) :=
  isVecMassPreserving_iff.mpr (isMassPreserving_iff_col_sum.mp hX j)
/-- Any mass-preserving `M × N` matrix with `0 < N` has `0 < M`. -/
theorem IsMassPreserving.pos_rows {M N : ℕ} {X : Matrix (Fin M) (Fin N) ℝ}
    (hX : IsMassPreserving X) (hN : 0 < N) : 0 < M := by
  by_contra hM; rcases Nat.eq_zero_of_not_pos hM with rfl
  have hcol := isMassPreserving_iff_col_sum.mp hX ⟨0, hN⟩; simp at hcol
/-- The `M × M` identity matrix `1` is mass-preserving for every `M : ℕ`. -/
theorem isMassPreserving_one (M : ℕ) : IsMassPreserving (1 : Matrix (Fin M) (Fin M) ℝ) := by
  rw [isMassPreserving_def, vecMul_one]

/-- Non-degenerate positive witness for `IsMassPreserving` on `Fin 2`. -/
theorem exists_isMassPreserving_fin_two_nontrivial :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X ≠ 1 ∧ IsMassPreserving X := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 / 3 : ℝ), 1 / 4], ![(2 / 3 : ℝ), 3 / 4]]
  refine ⟨X, fun h ↦ ?_, ?_⟩
  · have h00 := congrFun (congrFun h 0) 0; simp [X] at h00
  · rw [isMassPreserving_iff_col_sum]
    intro j; fin_cases j <;> simp [X, Fin.sum_univ_two] <;> norm_num

/-- Non-degenerate negative witness for `IsMassPreserving` on `Fin 2`. -/
theorem not_isMassPreserving_zero_fin_two :
    ¬ IsMassPreserving (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isMassPreserving_iff_col_sum]; intro h; have h0 := h 0; simp at h0

end MassPreservation

section ErrorMetrics

/-- Per-point relative `L_2` reconstruction error `‖xTilde - x‖_2 / ‖x‖_2`. -/
@[expose] noncomputable def relL2Error {M : ℕ} (xTilde x : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ‖xTilde - x‖ / ‖x‖
/-- Definitional formula for `Papers.arxiv_2601_14794.relL2Error`. -/
theorem relL2Error_def {M : ℕ} (xTilde x : EuclideanSpace ℝ (Fin M)) :
    relL2Error xTilde x = ‖xTilde - x‖ / ‖x‖ := rfl
/-- The relative `L_2` reconstruction error is always nonnegative. -/
theorem relL2Error_nonneg {M : ℕ} (xTilde x : EuclideanSpace ℝ (Fin M)) :
    0 ≤ relL2Error xTilde x := div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- For `x ≠ 0`, `relL2Error xTilde x = 0 ↔ xTilde = x`. -/
theorem relL2Error_eq_zero_iff {M : ℕ} {xTilde x : EuclideanSpace ℝ (Fin M)} (hx : x ≠ 0) :
    relL2Error xTilde x = 0 ↔ xTilde = x := by
  rw [relL2Error_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact or_iff_left hx

/-- Per-point relative `L_∞` reconstruction error `‖xTilde - x‖_∞ / ‖x‖_∞` on `Fin M → ℝ`. -/
@[expose] noncomputable def relLInfError {M : ℕ} (xTilde x : Fin M → ℝ) : ℝ := ‖xTilde - x‖ / ‖x‖
/-- Definitional formula for `Papers.arxiv_2601_14794.relLInfError`. -/
theorem relLInfError_def {M : ℕ} (xTilde x : Fin M → ℝ) :
    relLInfError xTilde x = ‖xTilde - x‖ / ‖x‖ := rfl
/-- The relative `L_∞` reconstruction error is always nonnegative. -/
theorem relLInfError_nonneg {M : ℕ} (xTilde x : Fin M → ℝ) :
    0 ≤ relLInfError xTilde x := div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- For `x ≠ 0`, `relLInfError xTilde x = 0 ↔ xTilde = x`. -/
theorem relLInfError_eq_zero_iff {M : ℕ} {xTilde x : Fin M → ℝ} (hx : x ≠ 0) :
    relLInfError xTilde x = 0 ↔ xTilde = x := by
  rw [relLInfError_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact or_iff_left hx

/-- Per-point mass-conservation error `|1_Mᵀ xTilde - 1|`. -/
@[expose] noncomputable def massConservationError {M : ℕ} (xTilde : Fin M → ℝ) : ℝ :=
  |onesVec M ⬝ᵥ xTilde - 1|
/-- Definitional formula for `Papers.arxiv_2601_14794.massConservationError`. -/
theorem massConservationError_def {M : ℕ} (xTilde : Fin M → ℝ) :
    massConservationError xTilde = |onesVec M ⬝ᵥ xTilde - 1| := rfl
/-- The mass-conservation error is always nonnegative. -/
theorem massConservationError_nonneg {M : ℕ} (xTilde : Fin M → ℝ) :
    0 ≤ massConservationError xTilde := abs_nonneg _
/-- The mass-conservation error vanishes if and only if `xTilde` is mass-preserving. -/
@[simp, grind =] theorem massConservationError_eq_zero_iff {M : ℕ} {xTilde : Fin M → ℝ} :
    massConservationError xTilde = 0 ↔ IsVecMassPreserving xTilde := by
  rw [massConservationError_def, abs_eq_zero, sub_eq_zero, isVecMassPreserving_def]

end ErrorMetrics

/-! ## Section 3: Compact Orthonormal Singular Value Decomposition Interface -/

section CompactSVD

/-- `(U, σ, V)` is an ordered *compact orthonormal singular value decomposition* of
`A : Matrix (Fin n) (Fin m) ℝ` of inner dimension `r`: `A = U * diagonal σ * Vᵀ` with orthonormal
columns `Uᵀ * U = 1`, `Vᵀ * V = 1`, strictly positive `σ i`, and `Antitone σ`. -/
abbrev IsCompactSVD {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  Matrix.IsOrderedPosCompactSVD A U σ V

/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsCompactSVD`. -/
theorem isCompactSVD_def {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) ℝ) :
    IsCompactSVD A U σ V ↔
      A = U * diagonal σ * Vᵀ ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < σ i) ∧ Antitone σ :=
  Matrix.isOrderedPosCompactSVD_def A U σ V

@[grind =] theorem isCompactSVD_iff {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ} :
    IsCompactSVD A U σ V ↔
      A = U * diagonal σ * Vᵀ ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < σ i) ∧ Antitone σ :=
  Matrix.isOrderedPosCompactSVD_iff A U σ V

/-- Projects `A = U * diagonal σ * Vᵀ` from `IsCompactSVD`. -/
theorem IsCompactSVD.eq_mul {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) : A = U * diagonal σ * Vᵀ := Matrix.IsOrderedPosCompactSVD.eq_mul h
/-- Projects `Uᵀ * U = 1` from `IsCompactSVD`. -/
theorem IsCompactSVD.left_orth {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) : Uᵀ * U = 1 := Matrix.IsOrderedPosCompactSVD.left_orth h
/-- Projects `Vᵀ * V = 1` from `IsCompactSVD`. -/
theorem IsCompactSVD.right_orth {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) : Vᵀ * V = 1 := Matrix.IsOrderedPosCompactSVD.right_orth h
/-- Projects `0 < σ i` from `IsCompactSVD`. -/
theorem IsCompactSVD.pos_sv {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) (i : Fin r) : 0 < σ i := Matrix.IsOrderedPosCompactSVD.pos_sv h i
/-- Projects `Antitone σ` from `IsCompactSVD`. -/
theorem IsCompactSVD.antitone_sv {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) : Antitone σ := Matrix.IsOrderedPosCompactSVD.antitone_sv h

/-- **Universal existence of the compact orthonormal SVD.** Every real matrix `A` admits an
ordered compact orthonormal SVD of inner dimension `A.rank`. -/
theorem exists_isCompactSVD {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (U : Matrix (Fin n) (Fin A.rank) ℝ) (σ : Fin A.rank → ℝ)
      (V : Matrix (Fin m) (Fin A.rank) ℝ), IsCompactSVD A U σ V :=
  Matrix.exists_isOrderedPosCompactSVD A

/-- Canonical left singular-vector matrix `U_r : Matrix (Fin n) (Fin A.rank) ℝ` of `A`. -/
noncomputable abbrev compactSVDU {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin A.rank) ℝ := Matrix.orderedPosSVDU A
/-- Canonical positive ordered singular-value vector `σ : Fin A.rank → ℝ` of `A`. -/
noncomputable abbrev compactSVDSigma {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Fin A.rank → ℝ := Matrix.orderedPosSVDSigma A
/-- Canonical right singular-vector matrix `V_r : Matrix (Fin m) (Fin A.rank) ℝ` of `A`. -/
noncomputable abbrev compactSVDV {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin A.rank) ℝ := Matrix.orderedPosSVDV A

/-- The canonical triple `(compactSVDU A, compactSVDSigma A, compactSVDV A)` is a compact SVD. -/
theorem isCompactSVD_compactSVD {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    IsCompactSVD A (compactSVDU A) (compactSVDSigma A) (compactSVDV A) :=
  Matrix.isOrderedPosCompactSVD_orderedPosSVD A

/-- The inner dimension `r` of any compact orthonormal SVD `(U, σ, V)` of `A` equals `A.rank`. -/
theorem IsCompactSVD.rank_eq {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) : A.rank = r := Matrix.IsOrderedPosCompactSVD.rank_eq h

/-- **Moore–Penrose pseudoinverse via compact SVD:** `V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ = A.pinv`.
-/
theorem IsCompactSVD.pinv_eq {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) : V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ = A.pinv :=
  (Matrix.IsOrderedPosCompactSVD.pinv_eq h).symm

/-- For any compact orthonormal SVD `(U, σ, V)` of `A`, `U * Uᵀ = A * A.pinv`. -/
theorem IsCompactSVD.mul_transpose_eq_mul_pinv {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) : U * Uᵀ = A * A.pinv :=
  Matrix.IsOrderedPosCompactSVD.mul_transpose_eq_mul_pinv h

/-- **Spectral filter form of Tikhonov regularization:** for `0 < lam`,
`V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ = A.tikhonovMatrix lam`. -/
theorem IsCompactSVD.tikhonovMatrix_eq {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) {lam : ℝ} (hlam : 0 < lam) :
    V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ = A.tikhonovMatrix lam :=
  (Matrix.IsOrderedPosCompactSVD.tikhonovMatrix_eq h hlam).symm

/-- Orthogonal column-space projection criterion: `(U * Uᵀ) *ᵥ b = b ↔ ∃ x, A *ᵥ x = b`. -/
theorem IsCompactSVD.mul_transpose_mulVec_eq_self_iff {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) (b : Fin n → ℝ) :
    (U * Uᵀ) *ᵥ b = b ↔ ∃ x : Fin m → ℝ, A *ᵥ x = b :=
  Matrix.IsOrderedPosCompactSVD.mul_transpose_mulVec_eq_self_iff h b

/-- Every left singular vector (column of `U`) belongs to the column space of `A`. -/
theorem IsCompactSVD.col_mem_range {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) (j : Fin r) : ∃ x : Fin m → ℝ, A *ᵥ x = fun i ↦ U i j :=
  LinearMap.mem_range.mp (Matrix.IsOrderedPosCompactSVD.col_mem_range h j)

/-- **Bessel's inequality for right singular vectors:**
`∑ i : Fin r, (Vᵀ *ᵥ x) i ^ 2 ≤ ∑ j : Fin m, x j ^ 2`. -/
theorem IsCompactSVD.sum_sq_transpose_mulVec_le {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) (x : Fin m → ℝ) :
    ∑ i : Fin r, (Vᵀ *ᵥ x) i ^ 2 ≤ ∑ j : Fin m, x j ^ 2 :=
  (Matrix.IsOrderedPosCompactSVD.transpose h).sum_sq_transpose_mulVec_le x

/-- Each singular value `σ i` coincides with `(toEuclideanLin A).singularValues i`. -/
theorem IsCompactSVD.sigma_eq_singularValues {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsCompactSVD A U σ V) (i : Fin r) : σ i = (toEuclideanLin A).singularValues i :=
  Matrix.IsOrderedPosCompactSVD.sigma_eq_singularValues h i

end CompactSVD

end Papers.arxiv_2601_14794
