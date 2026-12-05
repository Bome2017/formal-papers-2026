module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2603_21527.LogScaling
public import TauCeti.Geometry.Manifold.ConstantRank
public import TauCeti.Geometry.Manifold.LinearSlice
public import TauCeti.Geometry.Manifold.LocallyFlat.Smooth
public import TauCeti.Geometry.Manifold.TangentCone.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.TangentCone.Chart

/-!
# Constraint Manifold, Scale Invariance, and Effective Dimensionless Count

Formalization of Sections 3.1 and 3.2 of Umpei Miyamoto, *A linear-algebraic formulation of
dimensional analysis with constraints* (`arXiv:2603.21527v2`), building on
`Papers.arxiv_2603_21527.LogScaling`. See `Papers.arxiv_2603_21527.Line260Counterexample` for
the explicit counterexample clarifying the ambient open-neighborhood hypothesis of the constant-rank
theorem at `arxiv_v2.tex:329` (Eq. 27).

## Main declarations

- `Papers.arxiv_2603_21527.mem_constraintManifold_logVec_iff`,
  `Papers.arxiv_2603_21527.toEuclideanLin_jacobianMatrix`,
  `Papers.arxiv_2603_21527.jacobianMatrix_apply_eq_deriv`: logarithmic constraint locus
  `ℳ = ψ⁻¹(0) ∩ U` and Jacobian matrix `J(y) = [∂ψ_i / ∂y_j]`.
- `Papers.arxiv_2603_21527.constraintManifold_isEmbeddedSubmanifold`,
  `Papers.arxiv_2603_21527.constraintManifold_tangentSubspace`,
  `Papers.arxiv_2603_21527.constraintManifold_finrank_tangent`,
  `Papers.arxiv_2603_21527.constraintManifold_isEmbeddedSubmanifold_near`,
  `Papers.arxiv_2603_21527.constraintManifold_tangentSubspace_near`,
  `Papers.arxiv_2603_21527.constraintManifold_finrank_tangent_near`,
  `Papers.arxiv_2603_21527.isCompl_ker_range_transpose`: global and point-localized smooth
  submanifold structure under locally constant Jacobian rank on an ambient open neighborhood,
  `T_y ℳ = ker J(y)`, `dim T_y ℳ = n - rank J(y)`, and `ℝ^n = ker J ⊕ im Jᵀ`.
- `Papers.arxiv_2603_21527.isScaleInvariantJacobian_iff_mul_transpose_eq_zero`,
  `Papers.arxiv_2603_21527.isScaleInvariantJacobian_iff_forall_mulVec`,
  `Papers.arxiv_2603_21527.mul_transpose_eq_zero_of_locally_scaleInvariant`,
  `Papers.arxiv_2603_21527.eq_of_scaleInvariantJacobian_on_convex`: equivalence of
  `im Aᵀ ⊆ ker J`, `J Aᵀ = 0`, and `∀ λ, J (Aᵀ λ) = 0`, and its relation to finite scaling
  invariance.
- `Papers.arxiv_2603_21527.kerMulKernelBasisEquiv`,
  `Papers.arxiv_2603_21527.effectiveDimlessCount_eq_finrank_inf`,
  `Papers.arxiv_2603_21527.effectiveDimlessCount_eq_sub_rank_fromRows`,
  `Papers.arxiv_2603_21527.effectiveDimlessCount_add_ranks`,
  `Papers.arxiv_2603_21527.effectiveDimlessCount_eq_sub_ranks_of_scaleInvariant`,
  `Papers.arxiv_2603_21527.constraintManifold_nondegenerate_witness`: the formulas
  `d_eff = dim ker(JE) = dim(ker A ∩ ker J) = n - rank [A; J]`, Grassmann decomposition,
  `d_eff = n - rank A - rank J` for scale-invariant constraints, and an unconditional nonlinear
  witness.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2603.21527v2`, §3.1–3.2):
  - Equations (24)–(28): `mem_constraintManifold_logVec_iff`,
    `toEuclideanLin_jacobianMatrix`, `jacobianMatrix_apply_eq_deriv`,
    `constraintManifold_isEmbeddedSubmanifold`, `constraintManifold_tangentSubspace`,
    `constraintManifold_finrank_tangent`, `constraintManifold_isEmbeddedSubmanifold_near`,
    `constraintManifold_tangentSubspace_near`, `constraintManifold_finrank_tangent_near`,
    `isCompl_ker_range_transpose`.
  - Equations (29)–(30): `isScaleInvariantJacobian_iff_mul_transpose_eq_zero`,
    `isScaleInvariantJacobian_iff_forall_mulVec`,
    `mul_transpose_eq_zero_of_locally_scaleInvariant`,
    `eq_of_scaleInvariantJacobian_on_convex`.
  - Equations (31)–(38): `mulVec_add_transpose_kernelBasis_of_scaleInvariant`,
    `kerMulKernelBasisEquiv`, `effectiveDimlessCount_eq_finrank_inf`,
    `effectiveDimlessCount_eq_sub_rank_fromRows`, `effectiveDimlessCount_add_ranks`,
    `effectiveDimlessCount_int_eq_grassmann`,
    `effectiveDimlessCount_eq_sub_ranks_of_scaleInvariant`,
    `constraintManifold_nondegenerate_witness`.

## Formalization notes

- Section 3.1 (`arxiv_v2.tex:329`, Eq. 27): see
  `Papers.arxiv_2603_21527.sqDiffScale*` in `Line260Counterexample.lean` and
  `Papers/arxiv_2603_21527/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_21527

open Function Manifold Matrix Module Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### Constraint manifold and Jacobian matrix -/

section ConstraintManifoldSection

/-- A logarithmic constraint `ψ(y) = 0` represents an original constraint `φ(x) = 0` on
`ℝ_{>0}^n` when `φ x = 0 ↔ ψ (ln x) = 0` (Eq. 24). -/
theorem mem_constraintManifold_logVec_iff {n l : ℕ}
    {φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin l)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    (hφ : ∀ x : Fin n → ℝ, IsPosVec x → (φ x = 0 ↔ ψ (logVec x) = 0))
    {x : Fin n → ℝ} (hx : IsPosVec x) :
    logVec x ∈ constraintManifold ψ Set.univ ↔ φ x = 0 := by
  simp [mem_constraintManifold_iff, hφ x hx]

/-- The Euclidean linear map of `jacobianMatrix ψ y` coincides with `fderiv ℝ ψ y`. -/
theorem toEuclideanLin_jacobianMatrix {n l : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))
    (y : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin (jacobianMatrix ψ y) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin l)) =
      (fderiv ℝ ψ y).toLinearMap := by
  ext v i
  have hv : v = ∑ j : Fin n, (v j) • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  calc (Matrix.toEuclideanLin (jacobianMatrix ψ y) v) i
      = ∑ j : Fin n, (jacobianMatrix ψ y) i j * v j := rfl
    _ = ∑ j : Fin n, v j * (fderiv ℝ ψ y (WithLp.toLp 2 (Pi.single j 1))) i :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, jacobianMatrix_apply]
    _ = ((fderiv ℝ ψ y) (∑ j : Fin n, (v j) • WithLp.toLp 2 (Pi.single j (1 : ℝ)))) i := by
        rw [map_sum]; simp [Finset.sum_apply, map_smul, smul_eq_mul]
    _ = (fderiv ℝ ψ y v) i := by rw [← hv]

/-- Coordinatewise partial-derivative formula `J_{ij}(y) = ∂ψ_i/∂y_j(y)` when `ψ` is
differentiable at `y`. -/
theorem jacobianMatrix_apply_eq_deriv {n l : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {y : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ y) (i : Fin l) (j : Fin n) :
    jacobianMatrix ψ y i j =
      deriv (fun t : ℝ ↦ ψ (y + t • WithLp.toLp 2 (Pi.single j 1)) i) 0 := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add y
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ y) (y + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using hψ.hasFDerivAt
  let pi : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)).toContinuousLinearMap
  have hcoord := pi.hasFDerivAt.comp_hasDerivAt 0 (hψ'.comp_hasDerivAt 0 hline)
  rw [jacobianMatrix_apply]; exact hcoord.deriv.symm

/-- Matrix rank of a real `l × n` matrix equals the finrank of the range of `toEuclideanLin`. -/
theorem rank_eq_finrank_range_toEuclideanLin {l n : ℕ} (M : Matrix (Fin l) (Fin n) ℝ) :
    M.rank = Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin M)) := by
  let eL := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)).toLinearEquiv
  let eN := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toLinearEquiv
  have hrange : LinearMap.range M.mulVecLin =
      (LinearMap.range (Matrix.toEuclideanLin M)).map eL.toLinearMap := by
    ext w; simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨Matrix.toEuclideanLin M (eN.symm v), ⟨eN.symm v, rfl⟩, hv⟩,
      fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨eN v, hv⟩⟩
  rw [Matrix.rank, hrange, LinearEquiv.finrank_map_eq]

/-- Manifold derivative rank of `ψ` at `y` equals `rank (jacobianMatrix ψ y)`. -/
theorem mfderivRank_eq_rank_jacobianMatrix {n l : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.mfderivRank 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ψ y = (jacobianMatrix ψ y).rank := by
  let Lmf := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ψ y
  have hmf : (Lmf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) = fderiv ℝ ψ y :=
    mfderiv_eq_fderiv
  let e : LinearMap.range Lmf.toLinearMap ≃ₗ[ℝ] LinearMap.range (fderiv ℝ ψ y).toLinearMap :=
    { toFun := fun w ↦ ⟨w.1, let ⟨v, hv⟩ := w.2; ⟨v, hv ▸ (DFunLike.congr_fun hmf v).symm⟩⟩
      invFun := fun w ↦ ⟨w.1, let ⟨v, hv⟩ := w.2; ⟨v, hv ▸ DFunLike.congr_fun hmf v⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [TauCeti.mfderivRank_def, rank_eq_finrank_range_toEuclideanLin, toEuclideanLin_jacobianMatrix]
  exact e.finrank_eq

/-- Local flattening chart of `constraintManifold ψ U` onto an `(n - k)`-dimensional linear subspace
`K₀ ⊆ EuclideanSpace ℝ (Fin n)` around `y ∈ constraintManifold ψ U`. -/
private theorem exists_subspaceSliceChart_constraintManifold {n l k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hψ : ContDiffOn ℝ r ψ U)
    (hrank : ∀ y ∈ constraintManifold ψ U,
      ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ z ∈ V, (jacobianMatrix ψ z).rank = k)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ constraintManifold ψ U) :
    ∃ (q : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (K₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
        (EuclideanSpace ℝ (Fin n)) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
        q q.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
        q.symm q.target ∧
      TauCeti.IsSliceChart q (K₀ : Set (EuclideanSpace ℝ (Fin n))) (constraintManifold ψ U) ∧
      Module.finrank ℝ K₀ = n - k := by
  obtain ⟨V, hV_open, hyV, hVU, hVk⟩ := hrank y hy
  have hr_le : ∀ z ∈ V,
      TauCeti.mfderivRank 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ψ z ≤
        TauCeti.mfderivRank 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ψ y := fun z hz ↦ by
    rw [mfderivRank_eq_rank_jacobianMatrix, mfderivRank_eq_rank_jacobianMatrix,
      hVk z hz, hVk y hyV]
  obtain ⟨q, hyq, hqV, -, hq, hqsymm, hker⟩ :=
    (hψ.mono hVU).contMDiffOn.exists_openPartialHomeomorph_apply_eq_iff_mem_ker
      hV_open hyV hr hr_le
  let castE := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y
  let K := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ψ y).ker
  let K₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := K.map castE.toLinearEquiv.toLinearMap
  have hfinK₀ : Module.finrank ℝ K₀ = n - k := by
    have hadd := TauCeti.finrank_ker_mfderiv_add_mfderivRank
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin l)))
      (f := ψ) (x := y)
    rw [mfderivRank_eq_rank_jacobianMatrix, hVk y hyV, finrank_euclideanSpace_fin] at hadd
    have hfinK : Module.finrank ℝ K = n - k := by dsimp only [K]; omega
    change Module.finrank ℝ (K.map castE.toLinearEquiv.toLinearMap) = n - k
    rw [LinearEquiv.finrank_map_eq, hfinK]
  have hslice : TauCeti.IsSliceChart q (K₀ : Set (EuclideanSpace ℝ (Fin n)))
      (constraintManifold ψ U) := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    have hzmem : z ∈ constraintManifold ψ U ↔ ψ z = ψ y := by
      rw [mem_constraintManifold_iff, (mem_constraintManifold_iff.1 hy).1,
        and_iff_left (hVU (hqV hz))]
    rw [hzmem, hker z hz]
    simp only [K₀, K, Submodule.mem_map, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, SetLike.mem_coe]
    exact ⟨fun h ↦ ⟨castE.symm (q z), h, castE.apply_symm_apply _⟩,
      fun ⟨w, hw, hweq⟩ ↦ hweq ▸ (castE.symm_apply_apply w).symm ▸ hw⟩
  exact ⟨q, K₀, hyq, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn q hq hqsymm,
    hq, hqsymm, hslice, hfinK₀⟩

/-- **Submanifold structure of the constraint locus (Eq. 27, sharp form)**: if `ψ` is `C^r`
(`1 ≤ r`) on `U` and around every `y ∈ ψ⁻¹(0) ∩ U` there is an ambient open neighborhood `V ⊆ U`
on which `rank (jacobianMatrix ψ z) = k`, then `ℳ = ψ⁻¹(0) ∩ U` carries an `(n - k)`-dimensional
`C^r` manifold structure whose inclusion into `EuclideanSpace ℝ (Fin n)` is a `C^r` locally flat
embedding. -/
theorem constraintManifold_isEmbeddedSubmanifold {n l k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hψ : ContDiffOn ℝ r ψ U)
    (hrank : ∀ y ∈ constraintManifold ψ U,
      ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ z ∈ V, (jacobianMatrix ψ z).rank = k) :
    ∃ C : ChartedSpace (Fin (n - k) → ℝ) ↥(constraintManifold ψ U),
      let _inst := C
      IsManifold 𝓘(ℝ, Fin (n - k) → ℝ) r ↥(constraintManifold ψ U) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - k) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
        (Subtype.val : ↥(constraintManifold ψ U) → EuclideanSpace ℝ (Fin n)) ∧
      TauCeti.IsLocallyFlat (Fin (n - k) → ℝ) (Fin k → ℝ)
        (Subtype.val : ↥(constraintManifold ψ U) → EuclideanSpace ℝ (Fin n)) := by
  classical
  let Z := constraintManifold ψ U
  by_cases hne : Nonempty ↥Z
  · obtain ⟨⟨y₀, hy₀⟩⟩ := hne
    obtain ⟨V₀, _, hy₀V, _, hV₀k⟩ := hrank y₀ hy₀
    have hk_le : k ≤ n := by
      have hadd := LinearMap.finrank_range_add_finrank_ker
        (Matrix.toEuclideanLin (jacobianMatrix ψ y₀))
      rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin, hV₀k y₀ hy₀V] at hadd
      omega
    have hcharts : ∀ y : ↥Z, ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
          ((Fin (n - k) → ℝ) × (Fin k → ℝ)))
        (A : ((Fin (n - k) → ℝ) × (Fin k → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
        TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin k → ℝ))) Z ∧
        (y : EuclideanSpace ℝ (Fin n)) ∈ e.source ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, (Fin (n - k) → ℝ) × (Fin k → ℝ)) r e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (n - k) → ℝ) × (Fin k → ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r e.symm e.target := by
      intro y
      obtain ⟨q, K₀, hyq, -, hq, hqsymm, hslice, hfinK₀⟩ :=
        exists_subspaceSliceChart_constraintManifold hr hψ hrank y.2
      obtain ⟨W, hKW⟩ := K₀.exists_isCompl
      have hfinW : Module.finrank ℝ W = k := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq K₀ W
        rw [hKW.sup_eq_top, hKW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinK₀,
          finrank_euclideanSpace_fin] at hsum; omega
      let eK := LinearEquiv.ofFinrankEq K₀ (Fin (n - k) →
        ℝ) (by rw [hfinK₀, Module.finrank_fin_fun])
      let eW := LinearEquiv.ofFinrankEq W (Fin k → ℝ) (by rw [hfinW, Module.finrank_fin_fun])
      let split := (K₀.prodEquivOfIsCompl W hKW).symm
      let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] ((Fin (n - k) → ℝ) × (Fin k → ℝ)) :=
        (split.trans (LinearEquiv.prodCongr eK eW)).toContinuousLinearEquiv
      have hL_snd (u : EuclideanSpace ℝ (Fin n)) : (L u).2 = 0 ↔ u ∈ K₀ := by
        change eW (split u).2 = 0 ↔ u ∈ K₀
        rw [map_eq_zero_iff eW eW.injective,
          Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero K₀ W hKW]
      let e := q.transHomeomorph L.toHomeomorph
      have he_src : e.source = q.source := OpenPartialHomeomorph.transHomeomorph_source _ _
      refine ⟨e, L.symm, TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_, by rwa [he_src], ?_, ?_⟩
      · rw [he_src] at hz; rw [hslice.mem_iff hz]
        simp [e, hL_snd]
      · rw [he_src]; exact L.contDiff.contMDiff.comp_contMDiffOn hq
      · exact hqsymm.comp L.symm.contDiff.contMDiff.contMDiffOn fun w hw ↦ by
          simpa [e] using hw
    choose e A he hcover hs hi using hcharts
    let := TauCeti.linearSliceChartedSpace e he hcover
    exact ⟨TauCeti.linearSliceChartedSpace e he hcover,
      TauCeti.isManifold_linearSliceChartedSpace e he
        (fun y z hz ↦ (hs y).contMDiffAt ((e y).open_source.mem_nhds hz))
        (fun y z hz ↦ (hi y).contMDiffAt ((e y).open_target.mem_nhds hz)) hcover,
      TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace e he A hs hi hcover,
      TauCeti.IsLocallyFlat.of_isImmersionOfComplement_of_isEmbedding
        (TauCeti.isImmersionOfComplement_subtypeVal_linearSliceChartedSpace e he A hs hi hcover)
        IsEmbedding.subtypeVal⟩
  · let e : ↥Z → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        ((Fin (n - k) → ℝ) × (Fin k → ℝ)) := fun x ↦ False.elim (hne ⟨x⟩)
    let := TauCeti.linearSliceChartedSpace e (fun x ↦ False.elim (hne ⟨x⟩))
      (fun x ↦ False.elim (hne ⟨x⟩))
    exact ⟨TauCeti.linearSliceChartedSpace e (fun x ↦ False.elim (hne ⟨x⟩))
        (fun x ↦ False.elim (hne ⟨x⟩)),
      TauCeti.isManifold_linearSliceChartedSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) e
        (fun x ↦ False.elim (hne ⟨x⟩)) (fun x ↦ False.elim (hne ⟨x⟩))
        (fun x ↦ False.elim (hne ⟨x⟩)) (fun x ↦ False.elim (hne ⟨x⟩)),
      TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace e
        (fun x ↦ False.elim (hne ⟨x⟩)) (fun x ↦ False.elim (hne ⟨x⟩))
        (fun x ↦ False.elim (hne ⟨x⟩)) (fun x ↦ False.elim (hne ⟨x⟩))
        (fun x ↦ False.elim (hne ⟨x⟩)),
      TauCeti.isLocallyFlat_iff_isSliceEmbedding.2
        ⟨IsEmbedding.subtypeVal, fun x ↦ False.elim (hne ⟨x⟩)⟩⟩

/-- At every point `y ∈ ℳ` under the locally constant ambient rank hypothesis, the tangent space
`span ℝ (mtangentConeAt 𝓘(ℝ, ℝ^n) ℳ y)` equals `ker J(y)`. -/
theorem constraintManifold_tangentSubspace {n l k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hψ : ContDiffOn ℝ r ψ U)
    (hrank : ∀ y ∈ constraintManifold ψ U,
      ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ z ∈ V, (jacobianMatrix ψ z).rank = k)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ constraintManifold ψ U) :
    Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (constraintManifold ψ U) y) =
      LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix ψ y)) := by
  obtain ⟨q, K₀, hyq, hq_atlas, -, -, hslice, hfinK₀⟩ :=
    exists_subspaceSliceChart_constraintManifold hr hψ hrank hy
  have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr)
  have hfin_span :=
    hslice.finrank_span_mtangentConeAt hr0 hq_atlas K₀.isClosed_of_finiteDimensional hyq hy
  rw [hfinK₀] at hfin_span
  have hle : Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (constraintManifold ψ U) y) ≤
      LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix ψ y)) := by
    refine Submodule.span_le.2 fun v hv ↦ ?_
    rw [TauCeti.mtangentConeAt_eq_tangentConeAt] at hv
    obtain ⟨V, hV_open, hyV, hVU, _⟩ := hrank y hy
    have hdiff : DifferentiableAt ℝ ψ y :=
      ((hψ.mono hVU).contDiffAt (hV_open.mem_nhds hyV)).differentiableAt (by exact_mod_cast hr0)
    have hmaps :=
      (hdiff.hasFDerivAt.hasFDerivWithinAt (s := constraintManifold ψ U)).mapsTo_tangent_cone hv
    have himg : ψ '' constraintManifold ψ U ⊆ ({0} : Set (EuclideanSpace ℝ (Fin l))) := by
      rintro _ ⟨z, hz, rfl⟩; exact (mem_constraintManifold_iff.1 hz).1
    have hsub : (fderiv ℝ ψ y) v ∈ tangentConeAt ℝ ({0} : Set (EuclideanSpace ℝ (Fin l))) 0 :=
      tangentConeAt_mono himg (by rwa [← (mem_constraintManifold_iff.1 hy).1])
    have hzero : tangentConeAt ℝ ({0} : Set (EuclideanSpace ℝ (Fin l))) 0 ⊆ {0} :=
      tangentConeAt_subset_zero (by
        rw [accPt_iff_clusterPt, Filter.inf_principal]
        simp only [compl_inter_self, Filter.principal_empty]
        exact fun h ↦ h.ne (inf_bot_eq _))
    rw [SetLike.mem_coe, LinearMap.mem_ker, toEuclideanLin_jacobianMatrix]
    exact Set.mem_singleton_iff.1 (hzero hsub)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [hfin_span, finrank_ker_toEuclideanLin, dimlessCount_eq]
  obtain ⟨_, _, hyV, _, hVk⟩ := hrank y hy
  rw [hVk y hyV]

/-- Tangent-space dimension formula `dim T_y ℳ = n - rank J(y)` (Eq. 27). -/
theorem constraintManifold_finrank_tangent {n l k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hψ : ContDiffOn ℝ r ψ U)
    (hrank : ∀ y ∈ constraintManifold ψ U,
      ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ z ∈ V, (jacobianMatrix ψ z).rank = k)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ constraintManifold ψ U) :
    Module.finrank ℝ (Submodule.span ℝ (TauCeti.mtangentConeAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (constraintManifold ψ U) y)) =
      n - (jacobianMatrix ψ y).rank := by
  rw [constraintManifold_tangentSubspace hr hψ hrank hy, finrank_ker_toEuclideanLin,
    dimlessCount_eq]

/-- **Point-localized constant-rank submanifold theorem (line 329 / Eq. 27)**: if `ψ` is `C^r`
(`1 ≤ r`) on `U` and `V ⊆ U` is an open set on which `rank J(z) = k` is constant, then
`ℳ ∩ V = ψ⁻¹(0) ∩ V` carries an `(n - k)`-dimensional `C^r` manifold structure whose inclusion
into `EuclideanSpace ℝ (Fin n)` is a `C^r` locally flat embedding. -/
theorem constraintManifold_isEmbeddedSubmanifold_near {n l k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hψ : ContDiffOn ℝ r ψ U)
    (hV_open : IsOpen V) (hVU : V ⊆ U)
    (hVk : ∀ z ∈ V, (jacobianMatrix ψ z).rank = k) :
    ∃ C : ChartedSpace (Fin (n - k) → ℝ) ↥(constraintManifold ψ V),
      let _inst := C
      IsManifold 𝓘(ℝ, Fin (n - k) → ℝ) r ↥(constraintManifold ψ V) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - k) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
        (Subtype.val : ↥(constraintManifold ψ V) → EuclideanSpace ℝ (Fin n)) ∧
      TauCeti.IsLocallyFlat (Fin (n - k) → ℝ) (Fin k → ℝ)
        (Subtype.val : ↥(constraintManifold ψ V) → EuclideanSpace ℝ (Fin n)) :=
  constraintManifold_isEmbeddedSubmanifold hr (hψ.mono hVU)
    fun _ hy ↦ ⟨V, hV_open, hy.2, Subset.rfl, hVk⟩

/-- Point-localized tangent-space identification `T_{y₀}(ℳ ∩ V) = ker J(y₀)` (line 329 /
Eq. 27). -/
theorem constraintManifold_tangentSubspace_near {n l k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hψ : ContDiffOn ℝ r ψ U)
    (hV_open : IsOpen V) (hVU : V ⊆ U)
    (hVk : ∀ z ∈ V, (jacobianMatrix ψ z).rank = k)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ constraintManifold ψ U) (hy₀V : y₀ ∈ V) :
    Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (constraintManifold ψ V) y₀) =
      LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix ψ y₀)) :=
  constraintManifold_tangentSubspace hr (hψ.mono hVU)
    (fun _ hy ↦ ⟨V, hV_open, hy.2, Subset.rfl, hVk⟩) ⟨hy₀.1, hy₀V⟩

/-- Point-localized tangent-space dimension formula `dim T_{y₀}(ℳ ∩ V) = n - rank J(y₀)`
(line 329 / Eq. 27). -/
theorem constraintManifold_finrank_tangent_near {n l k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hψ : ContDiffOn ℝ r ψ U)
    (hV_open : IsOpen V) (hVU : V ⊆ U)
    (hVk : ∀ z ∈ V, (jacobianMatrix ψ z).rank = k)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ constraintManifold ψ U) (hy₀V : y₀ ∈ V) :
    Module.finrank ℝ (Submodule.span ℝ (TauCeti.mtangentConeAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (constraintManifold ψ V) y₀)) =
      n - (jacobianMatrix ψ y₀).rank :=
  constraintManifold_finrank_tangent hr (hψ.mono hVU)
    (fun _ hy ↦ ⟨V, hV_open, hy.2, Subset.rfl, hVk⟩) ⟨hy₀.1, hy₀V⟩

/-- Orthogonal direct-sum decomposition `ℝ^n = ker J ⊕ im Jᵀ` (Eq. 28). -/
theorem isCompl_ker_range_transpose {l n : ℕ} (J : Matrix (Fin l) (Fin n) ℝ) :
    IsCompl (LinearMap.ker (Matrix.toEuclideanLin J))
      (LinearMap.range (Matrix.toEuclideanLin Jᵀ)) :=
  (isCompl_range_transpose_ker J).symm

end ConstraintManifoldSection

/-! ### Scale-invariant constraints (`im Aᵀ ⊆ ker J` and `J Aᵀ = 0`) -/

section ScaleInvariance

/-- Algebraic equivalence `im Aᵀ ⊆ ker J ↔ J Aᵀ = 0` (Eqs. 29–30). -/
theorem isScaleInvariantJacobian_iff_mul_transpose_eq_zero {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Matrix (Fin l) (Fin n) ℝ) :
    IsScaleInvariantJacobian A J ↔ J * Aᵀ = 0 := by
  rw [isScaleInvariantJacobian_def]
  refine ⟨fun h ↦ ?_, fun hJA _ ⟨lam, hlam⟩ ↦ ?_⟩
  · ext i k
    have hmem := h ⟨WithLp.toLp 2 (Pi.single k (1 : ℝ)), rfl⟩
    rw [LinearMap.mem_ker] at hmem
    simpa [Matrix.toEuclideanLin, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Pi.single_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin l) ↦ v i) hmem
  · subst hlam
    rw [LinearMap.mem_ker]
    exact (WithLp.equiv 2 (Fin l → ℝ)).injective <| by
      change J *ᵥ (Aᵀ *ᵥ WithLp.ofLp lam) = 0
      rw [Matrix.mulVec_mulVec, hJA, Matrix.zero_mulVec]

/-- Pointwise vector equivalence `im Aᵀ ⊆ ker J ↔ ∀ λ, J (Aᵀ λ) = 0` (Eq. 29). -/
theorem isScaleInvariantJacobian_iff_forall_mulVec {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Matrix (Fin l) (Fin n) ℝ) :
    IsScaleInvariantJacobian A J ↔ ∀ lam : Fin m → ℝ, J *ᵥ (Aᵀ *ᵥ lam) = 0 := by
  rw [isScaleInvariantJacobian_iff_mul_transpose_eq_zero]
  refine ⟨fun hJA lam ↦ by rw [Matrix.mulVec_mulVec, hJA, Matrix.zero_mulVec], fun h ↦ ?_⟩
  ext i k
  have hk := congrFun (h (Pi.single k 1)) i
  simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_transpose] at hk
  exact hk

/-- If `ψ` is locally invariant under scaling shifts `y ↦ y + Aᵀ λ` near `y` and differentiable at
`y`, then `J(y) Aᵀ = 0`. -/
theorem mul_transpose_eq_zero_of_locally_scaleInvariant {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {y : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ y)
    (hinv : ∀ lam : EuclideanSpace ℝ (Fin m),
      ∀ᶠ t : ℝ in 𝓝 0, ψ (y + t • Matrix.toEuclideanLin Aᵀ lam) = ψ y) :
    jacobianMatrix ψ y * Aᵀ = 0 := by
  rw [← isScaleInvariantJacobian_iff_mul_transpose_eq_zero]
  rintro _ ⟨lam, rfl⟩
  rw [LinearMap.mem_ker, toEuclideanLin_jacobianMatrix]
  let u : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Aᵀ lam
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ y) (y + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using hψ.hasFDerivAt
  exact (hψ'.comp_hasDerivAt 0 hline).unique
    ((hasDerivAt_const (0 : ℝ) (ψ y)).congr_of_eventuallyEq (hinv lam))

/-- On a convex open set `U`, if `J(z) Aᵀ = 0` everywhere on `U`, then `ψ` is invariant under
finite scaling shifts `z ↦ z + Aᵀ λ` remaining in `U`. -/
theorem eq_of_scaleInvariantJacobian_on_convex {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hψ : DifferentiableOn ℝ ψ U)
    (hJ : ∀ z ∈ U, IsScaleInvariantJacobian A (jacobianMatrix ψ z))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U)
    (lam : EuclideanSpace ℝ (Fin m))
    (hy' : y + Matrix.toEuclideanLin Aᵀ lam ∈ U) :
    ψ (y + Matrix.toEuclideanLin Aᵀ lam) = ψ y := by
  let u : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Aᵀ lam
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • u
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    have hconv := hU_conv hy hy' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • y + t • (y + u) = γ t := by
      simp only [γ, smul_add, sub_smul, one_smul]; abel
    rwa [← heq]
  have h01 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ ψ (γ s)) 0 (Set.Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hγ : HasDerivAt γ u t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add y
    have hψ_at := (hψ.differentiableAt (hU_open.mem_nhds (hmem t ht))).hasFDerivAt
    have hzero : (fderiv ℝ ψ (γ t)) u = 0 := by
      have hk := (isScaleInvariantJacobian_def A (jacobianMatrix ψ (γ t))).1
        (hJ (γ t) (hmem t ht)) ⟨lam, rfl⟩
      rwa [LinearMap.mem_ker, toEuclideanLin_jacobianMatrix] at hk
    have hcomp := hψ_at.comp_hasDerivAt t hγ
    rw [hzero] at hcomp; exact hcomp.hasDerivWithinAt
  have hle := norm_image_sub_le_of_norm_deriv_le_segment_01' h01 (C := 0) fun _ _ ↦ norm_zero.le
  rw [norm_le_zero_iff, sub_eq_zero] at hle; simpa [γ] using hle

end ScaleInvariance

/-! ### Effective number of free dimensionless quantities (`§3.2`) -/

section EffectiveCount

/-- For a scale-invariant constraint (`J * Aᵀ = 0`), applying `J` to a decomposed logarithmic
variation `δy = Aᵀ λ + E η` reduces to `(J * E) *ᵥ η` (Eqs. 31–32). -/
theorem mulVec_add_transpose_kernelBasis_of_scaleInvariant {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) (E : Matrix (Fin n) (Fin d) ℝ)
    (lam : Fin m → ℝ) (eta : Fin d → ℝ) :
    J *ᵥ (Aᵀ *ᵥ lam + E *ᵥ eta) = (J * E) *ᵥ eta := by
  have hmul : J * Aᵀ = 0 := (isScaleInvariantJacobian_iff_mul_transpose_eq_zero A J).1 hJA
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec, zero_add,
    Matrix.mulVec_mulVec]

/-- Algebraic rank-nullity form `d_eff = d - rank(J E)`. -/
theorem effectiveDimlessCount_eq_sub_rank {n d l : ℕ}
    (J : Matrix (Fin l) (Fin n) ℝ) (E : Matrix (Fin n) (Fin d) ℝ) :
    effectiveDimlessCount J E = d - (J * E).rank := by
  rw [effectiveDimlessCount_def, finrank_ker_toEuclideanLin, dimlessCount_eq]

private theorem mul_kernelBasis_proj_eq_of_mem_ker {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ LinearMap.ker (Matrix.toEuclideanLin A)) :
    Matrix.toEuclideanLin E (Matrix.toEuclideanLin ((Eᵀ * E)⁻¹ * Eᵀ) y) = y := by
  obtain ⟨lam, eta, hdec, heta, _⟩ := hE.existsUnique_decomp y
  have hlam0 : Matrix.toEuclideanLin Aᵀ lam = 0 := by
    have hsub : Matrix.toEuclideanLin Aᵀ lam = y - Matrix.toEuclideanLin E eta :=
      eq_sub_of_add_eq hdec.symm
    have hker : Matrix.toEuclideanLin Aᵀ lam ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
      rw [hsub]; exact Submodule.sub_mem _ hy (hE.range_toEuclideanLin_eq_ker ▸ ⟨eta, rfl⟩)
    have hdisj : Matrix.toEuclideanLin Aᵀ lam ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ) ⊓
        LinearMap.ker (Matrix.toEuclideanLin A) := ⟨⟨lam, rfl⟩, hker⟩
    rwa [(isCompl_range_transpose_ker A).inf_eq_bot, Submodule.mem_bot] at hdisj
  rw [← heta, ← zero_add (Matrix.toEuclideanLin E eta), ← hlam0, ← hdec]

/-- Natural linear equivalence `ker(J E) ≃ₗ[ℝ] ker A ∩ ker J` induced by `E` (Eq. 34). -/
noncomputable def kerMulKernelBasisEquiv {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (J : Matrix (Fin l) (Fin n) ℝ) :
    LinearMap.ker (Matrix.toEuclideanLin (J * E)) ≃ₗ[ℝ]
      (LinearMap.ker (Matrix.toEuclideanLin A) ⊓ LinearMap.ker (Matrix.toEuclideanLin J) :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) where
  toFun eta := ⟨Matrix.toEuclideanLin E eta.1,
    ⟨hE.range_toEuclideanLin_eq_ker ▸ ⟨eta.1, rfl⟩,
      (WithLp.equiv 2 (Fin l → ℝ)).injective <| by
        change J *ᵥ (E *ᵥ WithLp.ofLp eta.1) = 0
        rw [Matrix.mulVec_mulVec]
        exact congrArg WithLp.ofLp (LinearMap.mem_ker.1 eta.2)⟩⟩
  invFun dy := ⟨Matrix.toEuclideanLin ((Eᵀ * E)⁻¹ * Eᵀ) dy.1, by
    rw [LinearMap.mem_ker]
    exact (WithLp.equiv 2 (Fin l → ℝ)).injective <| by
      change (J * E) *ᵥ WithLp.ofLp (Matrix.toEuclideanLin ((Eᵀ * E)⁻¹ * Eᵀ) dy.1) = 0
      rw [← Matrix.mulVec_mulVec]
      change J *ᵥ WithLp.ofLp (Matrix.toEuclideanLin E
        (Matrix.toEuclideanLin ((Eᵀ * E)⁻¹ * Eᵀ) dy.1)) = 0
      rw [mul_kernelBasis_proj_eq_of_mem_ker hE dy.2.1]
      exact congrArg WithLp.ofLp (LinearMap.mem_ker.1 dy.2.2)⟩
  left_inv eta := by
    ext j
    have hinv : (Eᵀ * E)⁻¹ * (Eᵀ * E) = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hE.isUnit_transpose_mul_self)
    have heq : Matrix.toEuclideanLin ((Eᵀ * E)⁻¹ * Eᵀ) (Matrix.toEuclideanLin E eta.1) = eta.1 :=
      (WithLp.equiv 2 (Fin d → ℝ)).injective <| by
        change ((Eᵀ * E)⁻¹ * Eᵀ) *ᵥ (E *ᵥ WithLp.ofLp eta.1) = WithLp.ofLp eta.1
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv, Matrix.one_mulVec]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) heq
  right_inv dy := by
    ext j
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j)
      (mul_kernelBasis_proj_eq_of_mem_ker hE dy.2.1)
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]

/-- Geometric characterization `d_eff = dim (ker A ∩ ker J)` (Eq. 35). -/
theorem effectiveDimlessCount_eq_finrank_inf {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (J : Matrix (Fin l) (Fin n) ℝ) :
    effectiveDimlessCount J E =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin A) ⊓
        LinearMap.ker (Matrix.toEuclideanLin J) :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
  (kerMulKernelBasisEquiv hE J).finrank_eq

/-- Kernel of the vertically stacked matrix `[A; J]` equals `ker A ∩ ker J`. -/
theorem ker_toEuclideanLin_fromRows_eq_inf {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Matrix (Fin l) (Fin n) ℝ) :
    LinearMap.ker (Matrix.toEuclideanLin (Matrix.fromRows A J)) =
      LinearMap.ker (Matrix.toEuclideanLin A) ⊓ LinearMap.ker (Matrix.toEuclideanLin J) := by
  ext y; simp only [LinearMap.mem_ker, Submodule.mem_inf]
  constructor
  · intro h
    have hmul : Matrix.fromRows A J *ᵥ WithLp.ofLp y = 0 := congrArg WithLp.ofLp h
    rw [Matrix.fromRows_mulVec] at hmul
    exact ⟨(WithLp.equiv 2 (Fin m → ℝ)).injective (by ext i; exact congrFun hmul (Sum.inl i)),
      (WithLp.equiv 2 (Fin l → ℝ)).injective (by ext i; exact congrFun hmul (Sum.inr i))⟩
  · rintro ⟨hA, hJ⟩
    apply (WithLp.equiv 2 (Fin m ⊕ Fin l → ℝ)).injective; ext s
    change (Matrix.fromRows A J *ᵥ WithLp.ofLp y) s = 0
    rw [Matrix.fromRows_mulVec]
    rcases s with i | i
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hA
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin l) ↦ v i) hJ

/-- Matrix rank of a finite-row real matrix equals the finrank of `range (toEuclideanLin)`. -/
theorem rank_eq_finrank_range_toEuclideanLin_gen {ι : Type*} [Finite ι] {n : ℕ}
    (M : Matrix ι (Fin n) ℝ) :
    M.rank = Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin M)) := by
  have := Fintype.ofFinite ι
  let eI := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toLinearEquiv
  let eN := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toLinearEquiv
  have hrange : LinearMap.range M.mulVecLin =
      (LinearMap.range (Matrix.toEuclideanLin M)).map eI.toLinearMap := by
    ext w; simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨Matrix.toEuclideanLin M (eN.symm v), ⟨eN.symm v, rfl⟩, hv⟩,
      fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨eN v, hv⟩⟩
  rw [Matrix.rank, hrange, LinearEquiv.finrank_map_eq]

/-- Stacked-matrix formula `d_eff = n - rank [A; J]` (Eq. 36). -/
theorem effectiveDimlessCount_eq_sub_rank_fromRows {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (J : Matrix (Fin l) (Fin n) ℝ) :
    effectiveDimlessCount J E = n - (Matrix.fromRows A J).rank := by
  rw [effectiveDimlessCount_eq_finrank_inf hE, ← ker_toEuclideanLin_fromRows_eq_inf A J]
  have hadd := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toEuclideanLin (Matrix.fromRows A J))
  rw [← rank_eq_finrank_range_toEuclideanLin_gen, finrank_euclideanSpace_fin] at hadd
  omega

/-- Grassmann dimension relation `d_eff + rank A + rank J = n + dim (im Aᵀ ∩ im Jᵀ)` (Eq. 37). -/
theorem effectiveDimlessCount_add_ranks {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (J : Matrix (Fin l) (Fin n) ℝ) :
    effectiveDimlessCount J E + A.rank + J.rank =
      n + Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin Aᵀ) ⊓
        LinearMap.range (Matrix.toEuclideanLin Jᵀ) :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
  rw [effectiveDimlessCount_eq_finrank_inf hE]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (Matrix.toEuclideanLin A)) (LinearMap.ker (Matrix.toEuclideanLin J))
  have horth_sup : (LinearMap.ker (Matrix.toEuclideanLin A) ⊔
      LinearMap.ker (Matrix.toEuclideanLin J))ᗮ =
      (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ ⊓ (LinearMap.ker (Matrix.toEuclideanLin J))ᗮ := by
    ext v; simp only [Submodule.mem_orthogonal, Submodule.mem_inf]
    refine ⟨fun hv ↦ ⟨fun u hu ↦ hv u (Submodule.mem_sup_left hu),
        fun w hw ↦ hv w (Submodule.mem_sup_right hw)⟩, fun ⟨h1, h2⟩ z hz ↦ ?_⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    rw [inner_add_left, h1 u hu, h2 w hw, add_zero]
  have hsup := (LinearMap.ker (Matrix.toEuclideanLin A) ⊔
    LinearMap.ker (Matrix.toEuclideanLin J)).finrank_add_finrank_orthogonal
  rw [horth_sup, orthogonal_ker_eq_range_transpose, orthogonal_ker_eq_range_transpose,
    finrank_euclideanSpace_fin] at hsup
  have hkA := finrank_ker_toEuclideanLin A
  have hkJ := finrank_ker_toEuclideanLin J
  have hrankA : A.rank ≤ n := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
    rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin] at h; omega
  have hrankJ : J.rank ≤ n := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin J)
    rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin] at h; omega
  rw [dimlessCount_eq] at hkA hkJ; omega

/-- Signed Grassmann identity matching Eq. (37):
`d_eff = n - rank A - rank J + dim (im Aᵀ ∩ im Jᵀ)` in `ℤ`. -/
theorem effectiveDimlessCount_int_eq_grassmann {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) (J : Matrix (Fin l) (Fin n) ℝ) :
    (effectiveDimlessCount J E : ℤ) = (n : ℤ) - A.rank - J.rank +
      Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin Aᵀ) ⊓
        LinearMap.range (Matrix.toEuclideanLin Jᵀ) :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
  have hnat := effectiveDimlessCount_add_ranks hE J; omega

/-- For a scale-invariant constraint (`im Aᵀ ⊆ ker J`), the subspaces `im Aᵀ` and `im Jᵀ` intersect
trivially: `im Aᵀ ∩ im Jᵀ = {0}`. -/
theorem range_transpose_inf_eq_bot_of_scaleInvariant {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) :
    (LinearMap.range (Matrix.toEuclideanLin Aᵀ) ⊓
      LinearMap.range (Matrix.toEuclideanLin Jᵀ) :
      Submodule ℝ (EuclideanSpace ℝ (Fin n))) = ⊥ := by
  refine eq_bot_iff.2 fun v ⟨hvA, hvJ⟩ ↦ ?_
  have hbot : v ∈ LinearMap.ker (Matrix.toEuclideanLin J) ⊓
      LinearMap.range (Matrix.toEuclideanLin Jᵀ) :=
    ⟨(isScaleInvariantJacobian_def A J).1 hJA hvA, hvJ⟩
  rwa [(isCompl_ker_range_transpose J).inf_eq_bot] at hbot

/-- For a scale-invariant constraint, `rank A + rank J ≤ n`. -/
theorem rank_add_rank_le_of_scaleInvariant {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) :
    A.rank + J.rank ≤ n := by
  obtain ⟨E, hE⟩ := exists_isKernelBasisMatrix A
  have hnat := effectiveDimlessCount_add_ranks hE J
  rw [range_transpose_inf_eq_bot_of_scaleInvariant hJA, finrank_bot, add_zero] at hnat; omega

/-- Scale-invariant effective dimensionless count `d_eff = n - rank A - rank J` (Eq. 38). -/
theorem effectiveDimlessCount_eq_sub_ranks_of_scaleInvariant {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {J : Matrix (Fin l) (Fin n) ℝ}
    (hJA : IsScaleInvariantJacobian A J) :
    effectiveDimlessCount J E = n - A.rank - J.rank := by
  have hnat := effectiveDimlessCount_add_ranks hE J
  rw [range_transpose_inf_eq_bot_of_scaleInvariant hJA, finrank_bot, add_zero] at hnat
  omega

private noncomputable def witnessPsi : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) :=
  fun y ↦ WithLp.toLp 2 fun _ ↦ (y 0 - y 1) ^ 2 + y 2 - 1

private noncomputable def witnessProj (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

private noncomputable def witnessEmb : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap

private theorem witnessPsi_contDiff : ContDiff ℝ ω witnessPsi :=
  witnessEmb.contDiff.comp (contDiff_pi.2 fun _ ↦
    ((((witnessProj 0).contDiff.sub (witnessProj 1).contDiff).pow 2).add
      (witnessProj 2).contDiff).sub contDiff_const)

private theorem witnessPsi_jacobian (z : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix witnessPsi z = Matrix.of ![![2 * (z 0 - z 1), -(2 * (z 0 - z 1)), 1]] := by
  have hp (j : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) : witnessProj j y = y j := rfl
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (y 0 - y 1) ^ 2 + y 2 - 1
  let c1 : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 - y 1)
      (witnessProj 0 - witnessProj 1) z :=
    (witnessProj 0).hasFDerivAt.sub (witnessProj 1).hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 - y 1) ^ 2)
      ((2 * (z 0 - z 1)) • (witnessProj 0 - witnessProj 1)) z := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 - y 1) ^ 2) =
        (fun y ↦ y 0 - y 1) * (fun y ↦ y 0 - y 1) := funext fun y ↦ sq (y 0 - y 1)
    rw [hfun]; convert hsub.mul hsub using 1; ext v; simp [hp]; ring
  have hg : HasFDerivAt g ((2 * (z 0 - z 1)) • (witnessProj 0 - witnessProj 1) + witnessProj 2) z :=
    (hsq.add (witnessProj 2).hasFDerivAt).sub_const 1
  have hψ : HasFDerivAt witnessPsi
      (witnessEmb.comp (c1.comp ((2 * (z 0 - z 1)) • (witnessProj 0 - witnessProj 1) +
        witnessProj 2))) z :=
    (witnessEmb.comp c1).hasFDerivAt.comp z hg
  ext i j; rw [jacobianMatrix_apply, hψ.fderiv]
  fin_cases i; fin_cases j <;> simp [witnessEmb, c1, hp]

private theorem witnessPsi_rank (z : EuclideanSpace ℝ (Fin 3)) :
    (jacobianMatrix witnessPsi z).rank = 1 := by
  have hli : LinearIndependent ℝ (jacobianMatrix witnessPsi z).row :=
    Fintype.linearIndependent_iff.2 fun c hc i ↦ by
      fin_cases i; simpa [witnessPsi_jacobian z] using congrFun hc 2
  exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 1)

private theorem witnessPsi_submanifold :
    ∃ C : ChartedSpace (Fin 2 → ℝ) ↥(constraintManifold witnessPsi Set.univ),
      let _inst := C
      IsManifold 𝓘(ℝ, Fin 2 → ℝ) ω ↥(constraintManifold witnessPsi Set.univ) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω
        (Subtype.val : ↥(constraintManifold witnessPsi Set.univ) → EuclideanSpace ℝ (Fin 3)) ∧
      TauCeti.IsLocallyFlat (Fin 2 → ℝ) (Fin 1 → ℝ)
        (Subtype.val : ↥(constraintManifold witnessPsi Set.univ) → EuclideanSpace ℝ (Fin 3)) :=
  constraintManifold_isEmbeddedSubmanifold (n := 3) (l := 1) (k := 1) (r := ω) le_top
    witnessPsi_contDiff.contDiffOn
    (fun y _ ↦ ⟨Set.univ, isOpen_univ, mem_univ y, Subset.rfl, fun z _ ↦ witnessPsi_rank z⟩)

/-- Unconditional non-degenerate curved Section 3 witness with `m = 1`, `n = 3`, `l = 1`:
`A = [1, 1, 0]`, kernel basis `E = [[1, 0], [-1, 0], [0, 1]]` (`d = 2`), and smooth (`C^ω`)
nonlinear scale-invariant constraint `ψ(y₀, y₁, y₂) = (y₀ - y₁)² + y₂ - 1`, whose Jacobian
`J(z) = [2(z₀ - z₁), -2(z₀ - z₁), 1]` has constant rank `1` on `ℝ³`, cutting out a `2`-dimensional
`C^ω` embedded submanifold `ℳ` with `d_eff = 1 = 3 - rank A - rank J(z)` and distinct points
`(0, 0, 1), (1, 0, 0) ∈ ℳ`. -/
theorem constraintManifold_nondegenerate_witness :
    ∃ (A : Matrix (Fin 1) (Fin 3) ℝ) (E : Matrix (Fin 3) (Fin 2) ℝ)
      (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1))
      (y₁ y₂ : EuclideanSpace ℝ (Fin 3)),
      A ≠ 0 ∧ A.rank = 1 ∧ IsKernelBasisMatrix A E ∧ ContDiff ℝ ω ψ ∧
      (∀ z : EuclideanSpace ℝ (Fin 3), IsScaleInvariantJacobian A (jacobianMatrix ψ z)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 3), (jacobianMatrix ψ z).rank = 1) ∧
      (∃ C : ChartedSpace (Fin 2 → ℝ) ↥(constraintManifold ψ Set.univ),
        let _inst := C
        IsManifold 𝓘(ℝ, Fin 2 → ℝ) ω ↥(constraintManifold ψ Set.univ) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω
          (Subtype.val : ↥(constraintManifold ψ Set.univ) → EuclideanSpace ℝ (Fin 3)) ∧
        TauCeti.IsLocallyFlat (Fin 2 → ℝ) (Fin 1 → ℝ)
          (Subtype.val : ↥(constraintManifold ψ Set.univ) → EuclideanSpace ℝ (Fin 3))) ∧
      (∀ z : EuclideanSpace ℝ (Fin 3),
        effectiveDimlessCount (jacobianMatrix ψ z) E = 1 ∧
        effectiveDimlessCount (jacobianMatrix ψ z) E =
          3 - A.rank - (jacobianMatrix ψ z).rank) ∧
      y₁ ∈ constraintManifold ψ Set.univ ∧ y₂ ∈ constraintManifold ψ Set.univ ∧
      y₁ ≠ y₂ ∧ jacobianMatrix ψ y₁ ≠ jacobianMatrix ψ y₂ := by
  let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 0]]
  let E : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1]]
  let y₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let y₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hliA : LinearIndependent ℝ A.row := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    fin_cases i; simpa [A] using congrFun hc 0
  have hArank : A.rank = 1 := (LinearIndependent.rank_matrix hliA).trans (Fintype.card_fin 1)
  have hE : IsKernelBasisMatrix A E := by
    refine ⟨by rw [dimlessCount_eq, hArank], ?_, ?_⟩
    · ext i k; fin_cases i; fin_cases k <;> simp [A, E, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [← Matrix.rank_transpose]
      have hliE : LinearIndependent ℝ Eᵀ.row := Fintype.linearIndependent_iff.2 fun c hc k ↦ by
        fin_cases k <;> [simpa [E] using congrFun hc 0; simpa [E] using congrFun hc 2]
      exact (LinearIndependent.rank_matrix hliE).trans (Fintype.card_fin 2)
  have hJinv (z : EuclideanSpace ℝ (Fin 3)) :
      IsScaleInvariantJacobian A (jacobianMatrix witnessPsi z) := by
    rw [isScaleInvariantJacobian_iff_mul_transpose_eq_zero]
    ext i k; fin_cases i; fin_cases k
    simp [witnessPsi_jacobian z, A, Matrix.mul_apply, Fin.sum_univ_three]
  have hdeff (z : EuclideanSpace ℝ (Fin 3)) :
      effectiveDimlessCount (jacobianMatrix witnessPsi z) E = 1 ∧
      effectiveDimlessCount (jacobianMatrix witnessPsi z) E =
        3 - A.rank - (jacobianMatrix witnessPsi z).rank := by
    have h1 := effectiveDimlessCount_eq_sub_ranks_of_scaleInvariant hE (hJinv z)
    rw [hArank, witnessPsi_rank z] at h1; exact ⟨h1, by rw [h1, hArank, witnessPsi_rank z]⟩
  exact ⟨A, E, witnessPsi, y₁, y₂, fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0, hArank,
    hE, witnessPsi_contDiff, hJinv, witnessPsi_rank, witnessPsi_submanifold, hdeff,
    mem_constraintManifold_iff.2 ⟨by ext i; fin_cases i; simp [witnessPsi, y₁], mem_univ y₁⟩,
    mem_constraintManifold_iff.2 ⟨by ext i; fin_cases i; simp [witnessPsi, y₂], mem_univ y₂⟩,
    fun h ↦ by simpa [y₁, y₂] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h,
    fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      rw [witnessPsi_jacobian y₁, witnessPsi_jacobian y₂] at h00; simp [y₁, y₂] at h00⟩

end EffectiveCount

end Papers.arxiv_2603_21527
