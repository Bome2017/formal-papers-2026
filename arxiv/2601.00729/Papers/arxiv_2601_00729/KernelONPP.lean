module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Guide, Alaa El Ichi, Khalide
   Jbilou, Lothar Reichel, Hessah Alqahtani, "A Unified Trace-Optimization Framework for
   Multidimensionality Reduction", arXiv:2601.00729, https://arxiv.org/abs/2601.00729. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2601.00729/README.md.
-/

public import Papers.arxiv_2601_00729.KernelPCA

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidimensional Kernel ONPP (`arXiv:2601.00729`, Section 6.2)

Formalization of Multidimensional Kernel Orthogonal Neighborhood Preserving Projections (MKONPP)
in Section 6.2 (`\label{sec:MKBM}`, `\eqref{eq:mkonpp_obj}`, `\eqref{eq:mkonpp_Mker}`,
`\eqref{eq:mkonpp_trace}`, `\eqref{eq:mkonpp_weights}`) of Mohamed El Guide, Alaa El Ichi, Khalide
Jbilou, Lothar Reichel, and Hessah Alqahtani, *A Unified Trace-Optimization Framework for
Multidimensionality Reduction* (`arXiv:2601.00729v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **MKONPP scatter tensor, trace identity, and T-PSD property**: `weightQuadTensor`,
   `mkonppScatterTensor`, `mkonppObjective_eq_tFTrace`, `isTPSD_weightQuadTensor`,
   `isTSymmetric_weightQuadTensor`, `isTPSD_mkonppScatterTensor`,
   `isTSymmetric_mkonppScatterTensor`.
2. **Feature-to-sample eigenvector transfer and arbitrary-Hilbert-space `centeredGramMatrix`
   equivalence**: `mkonpp_eigenvector_transfer`, `mkonpp_eigenvector_transfer_ne_zero`,
   `mkonpp_eigenvector_transfer_converse`, `mkonpp_eigenspace_equiv`,
   `mkonpp_eigenvector_transfer_centeredGramMatrix`,
   `mkonpp_eigenvector_transfer_centeredGramMatrix_converse`, and
   `mkonpp_eigenspace_equiv_centeredGramMatrix`.
3. **MKONPP optimization and row-normalized slice weights** (`\eqref{eq:mkonpp_weights}`):
   `mkonppObjective_ge`, `exists_mkonppObjective_eq`, `normalizedAffinityWeights`,
   `mkonppSliceUnnormWeights` (guarded for `0 < σ`), `mkonppSliceWeights`, `mkonppWeightTensor`,
   `sliceEpsNeighbors`, `tFftReal_mkonppWeightTensor`, `mkonppSliceWeights_row_sum_eq_one`, and
   `one_sub_mkonppSliceWeights_mulVec_one`.
4. **Infinite-dimensional RKHS non-degenerate witness**: `exists_mkpca_mkonpp_nondegenerate_witness`
   instantiated in `RKHS.OfKernel (RKHS.toOpKernel (gaussianKernel 1))`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. MKONPP Scatter Tensor, Eigenvector Transfer, and Equivalence (`\label{sec:MKBM}`) -/

/-- The weight-quadratic tensor `𝒬 = (ℐ - 𝒲ᵀ) * (ℐ - 𝒲)` (`\eqref{eq:mkonpp_Mker}`). -/
def weightQuadTensor {n p : ℕ} [NeZero p] (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Fin p → Matrix (Fin n) (Fin n) ℝ :=
  tMul (tIdentity (Fin n) p ℝ - tTranspose W) (tIdentity (Fin n) p ℝ - W)

theorem weightQuadTensor_def {n p : ℕ} [NeZero p] (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    weightQuadTensor W =
      tMul (tIdentity (Fin n) p ℝ - tTranspose W) (tIdentity (Fin n) p ℝ - W) := by
  rfl

@[simp, grind =]
theorem weightQuadTensor_apply {n p : ℕ} [NeZero p] (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin p) (l q : Fin n) :
    weightQuadTensor W k l q =
      tMul (tIdentity (Fin n) p ℝ - tTranspose W) (tIdentity (Fin n) p ℝ - W) k l q := by
  rfl

/-- The MKONPP feature-space scatter tensor `ℳ^{(ker)} = Ψ̄ * 𝒬 * Ψ̄ᵀ`
(`\eqref{eq:mkonpp_Mker}`). -/
def mkonppScatterTensor {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Fin p → Matrix (Fin M) (Fin M) ℝ :=
  tMul (tMul PsiBar (weightQuadTensor W)) (tTranspose PsiBar)

theorem mkonppScatterTensor_def {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mkonppScatterTensor PsiBar W =
      tMul (tMul PsiBar (weightQuadTensor W)) (tTranspose PsiBar) := by
  rfl

@[simp, grind =]
theorem mkonppScatterTensor_apply {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin p) (r c : Fin M) :
    mkonppScatterTensor PsiBar W k r c =
      tMul (tMul PsiBar (weightQuadTensor W)) (tTranspose PsiBar) k r c := by
  rfl

/-- Reformulation of the squared-Frobenius MKONPP objective (`\eqref{eq:mkonpp_obj}`) as
`tFTrace (tMul (tMul (tTranspose V) (mkonppScatterTensor PsiBar W)) V)`
(`\eqref{eq:mkonpp_trace}`). -/
theorem mkonppObjective_eq_tFTrace {M n d p : ℕ} [NeZero p]
    (V : Fin p → Matrix (Fin M) (Fin d) ℝ)
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    tFrobNorm (tMul (tMul (tTranspose V) PsiBar) (tIdentity (Fin n) p ℝ - tTranspose W)) ^ 2 =
      tFTrace (tMul (tMul (tTranspose V) (mkonppScatterTensor PsiBar W)) V) := by
  let Z : Fin p → Matrix (Fin d) (Fin n) ℝ :=
    tMul (tMul (tTranspose V) PsiBar) (tIdentity (Fin n) p ℝ - tTranspose W)
  have hZt : tTranspose Z = tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose PsiBar) V) := by
    simp only [Z, tTranspose_tMul, tTranspose_sub, tTranspose_tIdentity, tTranspose_tTranspose]
  calc
    tFrobNorm Z ^ 2
      = tFrobNormSq Z := sq_tFrobNorm Z
    _ = tFTrace (tMul (tTranspose Z) Z) := (tFTrace_tTranspose_tMul_self_eq_tFrobNormSq Z).symm
    _ = tFTrace
          (tMul (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose PsiBar) V))
            (tMul (tMul (tTranspose V) PsiBar) (tIdentity (Fin n) p ℝ - tTranspose W))) := by
          rw [hZt]
    _ = tFTrace
          (tMul (tMul (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose PsiBar) V))
            (tMul (tTranspose V) PsiBar)) (tIdentity (Fin n) p ℝ - tTranspose W)) := by
          simp only [tMul_assoc]
    _ = tFTrace
          (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
            (tMul (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose PsiBar) V))
              (tMul (tTranspose V) PsiBar))) :=
          tFTrace_tMul_comm _ _
    _ = tFTrace
          (tMul (tMul (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
            (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose PsiBar) V)))
            (tTranspose V)) PsiBar) := by
          simp only [tMul_assoc]
    _ = tFTrace
          (tMul PsiBar
            (tMul (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
              (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose PsiBar) V)))
              (tTranspose V))) :=
          tFTrace_tMul_comm _ _
    _ = tFTrace
          (tMul (tMul PsiBar
            (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
              (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose PsiBar) V))))
            (tTranspose V)) := by
          simp only [tMul_assoc]
    _ = tFTrace
          (tMul (tTranspose V)
            (tMul PsiBar
              (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
                (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose PsiBar) V))))) :=
          tFTrace_tMul_comm _ _
    _ = tFTrace (tMul (tMul (tTranspose V) (mkonppScatterTensor PsiBar W)) V) := by
          simp only [mkonppScatterTensor_def, weightQuadTensor_def, tMul_assoc]

/-- The weight-quadratic tensor `𝒬 = (ℐ - 𝒲ᵀ) * (ℐ - 𝒲)` is T-PSD (`[NeZero p]`). -/
theorem isTPSD_weightQuadTensor {n p : ℕ} [NeZero p]
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTPSD (weightQuadTensor W) := by
  have heq : weightQuadTensor W =
      tMul (tTranspose (tIdentity (Fin n) p ℝ - W)) (tIdentity (Fin n) p ℝ - W) := by
    rw [weightQuadTensor_def, tTranspose_sub, tTranspose_tIdentity]
  rw [heq]
  exact isTPSD_tTranspose_tMul_self (tIdentity (Fin n) p ℝ - W)

/-- The weight-quadratic tensor `𝒬` is t-symmetric (`[NeZero p]`). -/
theorem isTSymmetric_weightQuadTensor {n p : ℕ} [NeZero p]
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTSymmetric (weightQuadTensor W) :=
  (isTPSD_weightQuadTensor W).isTSymmetric

/-- The MKONPP feature-space scatter tensor `ℳ^{(ker)} = Ψ̄ * 𝒬 * Ψ̄ᵀ` is T-PSD (`[NeZero p]`). -/
theorem isTPSD_mkonppScatterTensor {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTPSD (mkonppScatterTensor PsiBar W) := by
  rw [isTPSD_iff_tFftReal_posSemidef]
  intro ξ
  rw [mkonppScatterTensor_def, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
  set P := tFftReal PsiBar ξ
  set Q := tFftReal (weightQuadTensor W) ξ
  have hQ : Q.PosSemidef :=
    (isTPSD_iff_tFftReal_posSemidef.mp (isTPSD_weightQuadTensor W)) ξ
  have hHerm : (P * Q * Pᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hQ.isHermitian.eq, Matrix.mul_assoc]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm ?_
  intro v
  have hquad : star v ⬝ᵥ ((P * Q * Pᴴ) *ᵥ v) = star (Pᴴ *ᵥ v) ⬝ᵥ (Q *ᵥ (Pᴴ *ᵥ v)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
      conjTranspose_conjTranspose]
  rw [hquad]
  exact (posSemidef_iff_dotProduct_mulVec.mp hQ).2 (Pᴴ *ᵥ v)

/-- The MKONPP feature-space scatter tensor `ℳ^{(ker)}` is t-symmetric (`[NeZero p]`). -/
theorem isTSymmetric_mkonppScatterTensor {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTSymmetric (mkonppScatterTensor PsiBar W) :=
  (isTPSD_mkonppScatterTensor PsiBar W).isTSymmetric

/-- Feature-to-sample eigenvector transfer in MKONPP (`\label{sec:MKBM}`): if
`M̂^{(ker)}_ξ *ᵥ u = λ • u`, then `v = Ψ̄̂_ξᴴ *ᵥ u` satisfies `(Ḡ_ξ * Q̂_ξ) *ᵥ v = λ • v`. -/
theorem mkonpp_eigenvector_transfer {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin p) (lam : ℂ) (u : Fin M → ℂ)
    (hu : tFftReal (mkonppScatterTensor PsiBar W) ξ *ᵥ u = lam • u) :
    (sliceGramMatrix PsiBar ξ * tFftReal (weightQuadTensor W) ξ) *ᵥ
        ((tFftReal PsiBar ξ)ᴴ *ᵥ u) =
      lam • ((tFftReal PsiBar ξ)ᴴ *ᵥ u) := by
  rw [mkonppScatterTensor_def, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose] at hu
  rw [sliceGramMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_mulVec (M := tFftReal PsiBar ξ),
    mulVec_mulVec (M := tFftReal PsiBar ξ * tFftReal (weightQuadTensor W) ξ), hu, mulVec_smul]

/-- For nonzero `λ ≠ 0`, `mkonpp_eigenvector_transfer` preserves nonzero eigenvectors (`u ≠ 0`
implies `Ψ̄̂_ξᴴ *ᵥ u ≠ 0`). -/
theorem mkonpp_eigenvector_transfer_ne_zero {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin p) {lam : ℂ} (hlam : lam ≠ 0) {u : Fin M → ℂ}
    (hu : tFftReal (mkonppScatterTensor PsiBar W) ξ *ᵥ u = lam • u) (hu_ne : u ≠ 0) :
    (tFftReal PsiBar ξ)ᴴ *ᵥ u ≠ 0 := by
  intro hv0
  rw [mkonppScatterTensor_def, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose] at hu
  have h1 :
      (tFftReal PsiBar ξ * tFftReal (weightQuadTensor W) ξ) *ᵥ
        ((tFftReal PsiBar ξ)ᴴ *ᵥ u) = lam • u := by
    rw [mulVec_mulVec]
    exact hu
  rw [hv0, mulVec_zero] at h1
  exact hu_ne ((smul_eq_zero.mp h1.symm).resolve_left hlam)

/-- Sample-to-feature eigenvector transfer in MKONPP for nonzero eigenvalues (`\label{sec:MKBM}`):
if `λ ≠ 0` and `(Ḡ_ξ * Q̂_ξ) *ᵥ v = λ • v`, then `u = λ⁻¹ • (Ψ̄̂_ξ *ᵥ (Q̂_ξ *ᵥ v))` satisfies
`M̂^{(ker)}_ξ *ᵥ u = λ • u`, `Ψ̄̂_ξᴴ *ᵥ u = v`, and `v ≠ 0 → u ≠ 0`. -/
theorem mkonpp_eigenvector_transfer_converse {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin p) {lam : ℂ} (hlam : lam ≠ 0) (v : Fin n → ℂ)
    (hv : (sliceGramMatrix PsiBar ξ * tFftReal (weightQuadTensor W) ξ) *ᵥ v = lam • v) :
    let P := tFftReal PsiBar ξ
    let Q := tFftReal (weightQuadTensor W) ξ
    let u := lam⁻¹ • (P *ᵥ (Q *ᵥ v))
    tFftReal (mkonppScatterTensor PsiBar W) ξ *ᵥ u = lam • u ∧
      Pᴴ *ᵥ u = v ∧ (v ≠ 0 → u ≠ 0) := by
  dsimp only
  set P := tFftReal PsiBar ξ
  set Q := tFftReal (weightQuadTensor W) ξ
  have hM : tFftReal (mkonppScatterTensor PsiBar W) ξ = P * Q * Pᴴ := by
    rw [mkonppScatterTensor_def, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
  have hback : Pᴴ *ᵥ (lam⁻¹ • (P *ᵥ (Q *ᵥ v))) = v := by
    rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, ← sliceGramMatrix_def, hv, smul_smul,
      inv_mul_cancel₀ hlam, one_smul]
  refine ⟨?_, hback, fun hv_ne hu0 ↦ hv_ne (by rw [← hback, hu0, mulVec_zero])⟩
  rw [hM, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hback, smul_smul,
    mul_inv_cancel₀ hlam, one_smul]

/-- For every nonzero eigenvalue `λ ≠ 0`, `u ↦ Ψ̄̂_ξᴴ *ᵥ u` is a linear isomorphism between the
`λ`-eigenspaces of `M̂^{(ker)}_ξ` and `Ḡ_ξ * Q̂_ξ` (`\label{sec:MKBM}`). -/
noncomputable def mkonpp_eigenspace_equiv {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin p) {lam : ℂ} (hlam : lam ≠ 0) :
    Module.End.eigenspace (tFftReal (mkonppScatterTensor PsiBar W) ξ).mulVecLin lam ≃ₗ[ℂ]
      Module.End.eigenspace
        (sliceGramMatrix PsiBar ξ * tFftReal (weightQuadTensor W) ξ).mulVecLin lam where
  toFun u :=
    ⟨(tFftReal PsiBar ξ)ᴴ *ᵥ u.1,
      Module.End.mem_eigenspace_iff.mpr (mkonpp_eigenvector_transfer PsiBar W ξ lam u.1
        (Module.End.mem_eigenspace_iff.mp u.2))⟩
  invFun v :=
    ⟨lam⁻¹ • (tFftReal PsiBar ξ *ᵥ (tFftReal (weightQuadTensor W) ξ *ᵥ v.1)),
      Module.End.mem_eigenspace_iff.mpr (mkonpp_eigenvector_transfer_converse PsiBar W ξ hlam v.1
        (Module.End.mem_eigenspace_iff.mp v.2)).1⟩
  left_inv u := by
    ext r
    dsimp only
    have hu_orig : tFftReal (mkonppScatterTensor PsiBar W) ξ *ᵥ u.1 = lam • u.1 :=
      Module.End.mem_eigenspace_iff.mp u.2
    have h1 : tFftReal PsiBar ξ *ᵥ
        (tFftReal (weightQuadTensor W) ξ *ᵥ ((tFftReal PsiBar ξ)ᴴ *ᵥ u.1)) = lam • u.1 := by
      rw [mulVec_mulVec, mulVec_mulVec,
        ← tFftReal_tTranspose, ← tFftReal_tMul, ← tFftReal_tMul, ← mkonppScatterTensor_def]
      exact hu_orig
    rw [h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hlam, one_mul]
  right_inv v := by
    ext l
    have h2 := (mkonpp_eigenvector_transfer_converse PsiBar W ξ hlam v.1
      (Module.End.mem_eigenspace_iff.mp v.2)).2.1
    exact congrFun h2 l
  map_add' u₁ u₂ := by
    ext l
    simp [mulVec_add]
  map_smul' c u := by
    ext l
    simp [mulVec_smul]

/-- Arbitrary-Hilbert-space feature-to-sample eigenvector transfer in MKONPP (`\label{sec:MKBM}`):
on the sample span coordinates `PsiBar := centeredTensor (sampleFeatureCoordTensor Φ X)`,
any feature eigenvector `M̂^{(ker)}_ξ *ᵥ u = λ • u` transfers to an eigenvector
`((centeredGramMatrix (gramMatrix Φ X)).map Complex.ofReal * Q̂_ξ) *ᵥ v = λ • v` where
`v = Ψ̄̂_ξᴴ *ᵥ u`. -/
theorem mkonpp_eigenvector_transfer_centeredGramMatrix {m n p : ℕ} [NeZero p]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin p) (lam : ℂ)
    (u : Fin (Module.finrank ℝ (sampleSubspace Φ X)) → ℂ)
    (hu : tFftReal (mkonppScatterTensor (centeredTensor (sampleFeatureCoordTensor Φ X)) W) ξ *ᵥ
      u = lam • u) :
    let PsiBar := centeredTensor (sampleFeatureCoordTensor Φ X)
    ((centeredGramMatrix (gramMatrix Φ X)).map Complex.ofReal *
        tFftReal (weightQuadTensor W) ξ) *ᵥ ((tFftReal PsiBar ξ)ᴴ *ᵥ u) =
      lam • ((tFftReal PsiBar ξ)ᴴ *ᵥ u) := by
  dsimp only
  rw [← sliceGramMatrix_centeredTensor_sampleFeatureCoordTensor Φ X ξ]
  exact mkonpp_eigenvector_transfer (centeredTensor (sampleFeatureCoordTensor Φ X)) W ξ lam u hu

/-- Arbitrary-Hilbert-space sample-to-feature eigenvector transfer in MKONPP for nonzero
eigenvalues (`\label{sec:MKBM}`): for any real inner product space `H`, `λ ≠ 0`, and eigenvector
`((centeredGramMatrix (gramMatrix Φ X)).map Complex.ofReal * Q̂_ξ) *ᵥ v = λ • v`,
`u = λ⁻¹ • (Ψ̄̂_ξ *ᵥ (Q̂_ξ *ᵥ v))` is a feature eigenvector with `Ψ̄̂_ξᴴ *ᵥ u = v`. -/
theorem mkonpp_eigenvector_transfer_centeredGramMatrix_converse {m n p : ℕ} [NeZero p]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin p) {lam : ℂ} (hlam : lam ≠ 0)
    (v : Fin n → ℂ)
    (hv : ((centeredGramMatrix (gramMatrix Φ X)).map Complex.ofReal *
        tFftReal (weightQuadTensor W) ξ) *ᵥ v = lam • v) :
    let PsiBar := centeredTensor (sampleFeatureCoordTensor Φ X)
    let P := tFftReal PsiBar ξ
    let Q := tFftReal (weightQuadTensor W) ξ
    let u := lam⁻¹ • (P *ᵥ (Q *ᵥ v))
    tFftReal (mkonppScatterTensor PsiBar W) ξ *ᵥ u = lam • u ∧
      Pᴴ *ᵥ u = v ∧ (v ≠ 0 → u ≠ 0) := by
  rw [← sliceGramMatrix_centeredTensor_sampleFeatureCoordTensor Φ X ξ] at hv
  exact mkonpp_eigenvector_transfer_converse
    (centeredTensor (sampleFeatureCoordTensor Φ X)) W ξ hlam v hv

/-- Arbitrary-Hilbert-space linear isomorphism (`λ ≠ 0`) between the `λ`-eigenspace of the
sample-subspace MKONPP scatter slice and the `λ`-eigenspace of
`(centeredGramMatrix (gramMatrix Φ X)).map Complex.ofReal * tFftReal (weightQuadTensor W) ξ`
(`\label{sec:MKBM}`). -/
noncomputable def mkonpp_eigenspace_equiv_centeredGramMatrix {m n p : ℕ} [NeZero p]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin p) {lam : ℂ} (hlam : lam ≠ 0) :
    Module.End.eigenspace
        (tFftReal (mkonppScatterTensor (centeredTensor (sampleFeatureCoordTensor Φ X)) W)
          ξ).mulVecLin lam ≃ₗ[ℂ]
      Module.End.eigenspace
        ((centeredGramMatrix (gramMatrix Φ X)).map Complex.ofReal *
          tFftReal (weightQuadTensor W) ξ).mulVecLin lam :=
  (mkonpp_eigenspace_equiv (centeredTensor (sampleFeatureCoordTensor Φ X)) W ξ hlam).trans
    (LinearEquiv.ofEq _ _ (by rw [sliceGramMatrix_centeredTensor_sampleFeatureCoordTensor]))

/-! ### 2. MKONPP Optimization and Row-Normalized Fourier Weights (`\eqref{eq:mkonpp_weights}`) -/

/-- **Lower bound in Multidimensional Kernel ONPP** (`\label{sec:MKBM}`, `\eqref{eq:mkonpp_obj}`,
`\eqref{eq:mkonpp_trace}`): for any `V : Fin p → Matrix (Fin M) (Fin d) ℝ` with
`tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`, the squared-Frobenius MKONPP objective is bounded
below by the slicewise average of the sum of the `d` smallest eigenvalues of the Fourier slices of
`mkonppScatterTensor PsiBar W`. -/
theorem mkonppObjective_ge {M n d p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    {V : Fin p → Matrix (Fin M) (Fin d) ℝ}
    (hV : tMul (tTranspose V) V = tIdentity (Fin d) p ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ M - d ≤ j.1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mkonppScatterTensor PsiBar W) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin M).symm j) ≤
      tFrobNorm (tMul (tMul (tTranspose V) PsiBar) (tIdentity (Fin n) p ℝ - tTranspose W)) ^ 2 := by
  rw [mkonppObjective_eq_tFTrace]
  exact min_tFTrace_stiefel_le_of_isTSymmetric (isTSymmetric_mkonppScatterTensor PsiBar W) hV

/-- **Attainment in Multidimensional Kernel ONPP** (`\label{sec:MKBM}`, `\eqref{eq:mkonpp_obj}`,
`\eqref{eq:mkonpp_trace}`): when `d ≤ M` and `p ≠ 0`, there exists
`V : Fin p → Matrix (Fin M) (Fin d) ℝ` with `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`
attaining the MKONPP lower bound. -/
theorem exists_mkonppObjective_eq {M n d p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (hd : d ≤ M) :
    ∃ V : Fin p → Matrix (Fin M) (Fin d) ℝ,
      tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ∧
      tFrobNorm (tMul (tMul (tTranspose V) PsiBar) (tIdentity (Fin n) p ℝ - tTranspose W)) ^ 2 =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ M - d ≤ j.1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp
              (isTSymmetric_mkonppScatterTensor PsiBar W) ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin M).symm j) := by
  obtain ⟨V, hV, htr⟩ :=
    exists_min_tFTrace_stiefel_of_isTSymmetric (isTSymmetric_mkonppScatterTensor PsiBar W) hd
  refine ⟨V, hV, ?_⟩
  rw [mkonppObjective_eq_tFTrace]
  exact htr

/-- Row-normalized affinity weight matrix, guarded to `0` when the row sum vanishes
(`\eqref{eq:mkonpp_weights}`). -/
noncomputable def normalizedAffinityWeights {n : ℕ} (unnorm : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l q ↦
    if ∑ r : Fin n, unnorm l r = 0 then 0 else unnorm l q / ∑ r : Fin n, unnorm l r

theorem normalizedAffinityWeights_def {n : ℕ} (unnorm : Fin n → Fin n → ℝ) :
    normalizedAffinityWeights unnorm =
      Matrix.of fun l q ↦
        if ∑ r : Fin n, unnorm l r = 0 then 0 else unnorm l q / ∑ r : Fin n, unnorm l r := by
  rfl

@[simp, grind =]
theorem normalizedAffinityWeights_apply {n : ℕ} (unnorm : Fin n → Fin n → ℝ) (l q : Fin n) :
    normalizedAffinityWeights unnorm l q =
      if ∑ r : Fin n, unnorm l r = 0 then 0 else unnorm l q / ∑ r : Fin n, unnorm l r := by
  rfl

/-- Each row of `normalizedAffinityWeights unnorm` with nonzero unnormalized row sum has entries
summing to `1` (`\eqref{eq:mkonpp_weights}`). -/
theorem normalizedAffinityWeights_row_sum_eq_one {n : ℕ} (unnorm : Fin n → Fin n → ℝ)
    (l : Fin n) (hrow : ∑ r : Fin n, unnorm l r ≠ 0) :
    ∑ q : Fin n, normalizedAffinityWeights unnorm l q = 1 := by
  simp only [normalizedAffinityWeights_apply, hrow, ↓reduceIte, ← Finset.sum_div]
  exact div_self hrow

/-- Unnormalized Gaussian neighborhood weights on the `ξ`-th Fourier frontal slice of `X`
supported on neighborhood sets `N ξ l`, guarded to `0` unless `0 < σ`
(`\eqref{eq:mkonpp_weights}`). -/
noncomputable def mkonppSliceUnnormWeights {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (N : Fin p → Fin n → Finset (Fin n)) (σ : ℝ)
    (ξ : Fin p) (l q : Fin n) : ℝ :=
  if 0 < σ ∧ q ∈ N ξ l then
    Real.exp (-((∑ r : Fin m, ‖tFftReal X ξ r l - tFftReal X ξ r q‖ ^ 2) / (2 * σ ^ 2)))
  else 0

theorem mkonppSliceUnnormWeights_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (N : Fin p → Fin n → Finset (Fin n)) (σ : ℝ)
    (ξ : Fin p) (l q : Fin n) :
    mkonppSliceUnnormWeights X N σ ξ l q =
      if 0 < σ ∧ q ∈ N ξ l then
        Real.exp (-((∑ r : Fin m, ‖tFftReal X ξ r l - tFftReal X ξ r q‖ ^ 2) / (2 * σ ^ 2)))
      else 0 := by
  rfl

/-- Row-normalized complex Fourier-slice weight matrix `Ŵ_ξ` for MKONPP
(`\eqref{eq:mkonpp_weights}`). -/
noncomputable def mkonppSliceWeights {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (N : Fin p → Fin n → Finset (Fin n)) (σ : ℝ)
    (ξ : Fin p) : Matrix (Fin n) (Fin n) ℂ :=
  (normalizedAffinityWeights (mkonppSliceUnnormWeights X N σ ξ)).map Complex.ofReal

theorem mkonppSliceWeights_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (N : Fin p → Fin n → Finset (Fin n)) (σ : ℝ)
    (ξ : Fin p) :
    mkonppSliceWeights X N σ ξ =
      (normalizedAffinityWeights (mkonppSliceUnnormWeights X N σ ξ)).map Complex.ofReal := by
  rfl

/-- Spatial MKONPP reconstruction weight tensor `𝒲 = ifft(Ŵ, [], 3)` built from
`mkonppSliceWeights` (`\eqref{eq:mkonpp_weights}`). -/
noncomputable def mkonppWeightTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (N : Fin p → Fin n → Finset (Fin n)) (σ : ℝ) :
    Fin p → Matrix (Fin n) (Fin n) ℝ :=
  monppWeightTensorOfSlices (mkonppSliceWeights X N σ)

theorem mkonppWeightTensor_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (N : Fin p → Fin n → Finset (Fin n)) (σ : ℝ) :
    mkonppWeightTensor X N σ = monppWeightTensorOfSlices (mkonppSliceWeights X N σ) := by
  rfl

/-- Canonical `ε`-neighborhood `𝒩_ξ(l) = {q | ∑ r, ‖X̂_ξ r l - X̂_ξ r q‖^2 ≤ ε}` in Fourier slice
`ξ`, preserving conjugate symmetry `ξ ↦ -ξ` (`\eqref{eq:mkonpp_weights}`). -/
noncomputable def sliceEpsNeighbors {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (ξ : Fin p) (l : Fin n) : Finset (Fin n) :=
  by classical
  exact Finset.univ.filter fun q : Fin n ↦
    (∑ r : Fin m, ‖tFftReal X ξ r l - tFftReal X ξ r q‖ ^ 2) ≤ ε

/-- Whenever `0 ≤ ε`, every sample `l` belongs to its own `ε`-neighborhood
`sliceEpsNeighbors X ε ξ l`. -/
theorem mem_sliceEpsNeighbors_self {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ξ : Fin p) (l : Fin n) :
    l ∈ sliceEpsNeighbors X ε ξ l := by
  classical
  simp [sliceEpsNeighbors, hε]

/-- Whenever `0 ≤ ε`, `sliceEpsNeighbors X ε ξ l` is nonempty. -/
theorem sliceEpsNeighbors_nonempty {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ξ : Fin p) (l : Fin n) :
    (sliceEpsNeighbors X ε ξ l).Nonempty :=
  ⟨l, mem_sliceEpsNeighbors_self X hε ξ l⟩

/-- The `ε`-neighborhoods `sliceEpsNeighbors X ε ξ l` are invariant under `ξ ↦ -ξ` (`p ≠ 0`). -/
theorem sliceEpsNeighbors_neg {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (ξ : Fin p) (l : Fin n) :
    sliceEpsNeighbors X ε (-ξ) l = sliceEpsNeighbors X ε ξ l := by
  classical
  ext q
  simp only [sliceEpsNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    norm_sub_tFftReal_neg]

/-- If the neighborhoods satisfy `N (-ξ) l = N ξ l`, then `mkonppSliceWeights X N σ` satisfies
mode-3 conjugate symmetry `(Ŵ_ξ).map star = Ŵ_{-ξ}` (`p ≠ 0`). -/
theorem isConjSymm_mkonppSliceWeights {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) {N : Fin p → Fin n → Finset (Fin n)} (σ : ℝ)
    (hN : ∀ ξ l, N (-ξ) l = N ξ l) (ξ : Fin p) :
    (mkonppSliceWeights X N σ ξ).map star = mkonppSliceWeights X N σ (-ξ) := by
  ext l q
  simp only [mkonppSliceWeights_def, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal,
    normalizedAffinityWeights_apply]
  have hu (r : Fin n) :
      mkonppSliceUnnormWeights X N σ (-ξ) l r = mkonppSliceUnnormWeights X N σ ξ l r := by
    simp only [mkonppSliceUnnormWeights_def, hN ξ l, norm_sub_tFftReal_neg]
  simp_rw [hu]

/-- When `N (-ξ) l = N ξ l`, the `ξ`-th Fourier frontal slice of `mkonppWeightTensor X N σ`
recovers `mkonppSliceWeights X N σ ξ` (`p ≠ 0`, `\eqref{eq:mkonpp_weights}`). -/
theorem tFftReal_mkonppWeightTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) {N : Fin p → Fin n → Finset (Fin n)} (σ : ℝ)
    (hN : ∀ ξ l, N (-ξ) l = N ξ l) (ξ : Fin p) :
    tFftReal (mkonppWeightTensor X N σ) ξ = mkonppSliceWeights X N σ ξ :=
  tFftReal_monppWeightTensorOfSlices (isConjSymm_mkonppSliceWeights X σ hN) ξ

/-- Every row of `mkonppSliceWeights X N σ ξ` sums to `1` whenever `0 < σ` and
`(N ξ l).Nonempty` (`\eqref{eq:mkonpp_weights}`). -/
theorem mkonppSliceWeights_row_sum_eq_one {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (N : Fin p → Fin n → Finset (Fin n)) (σ : ℝ)
    (hσ : 0 < σ) (ξ : Fin p) (l : Fin n) (hl : (N ξ l).Nonempty) :
    ∑ q : Fin n, mkonppSliceWeights X N σ ξ l q = 1 := by
  have hnonneg : ∀ q : Fin n, 0 ≤ mkonppSliceUnnormWeights X N σ ξ l q := by
    intro q
    dsimp only [mkonppSliceUnnormWeights]
    split_ifs <;> positivity
  obtain ⟨q₀, hq₀⟩ := hl
  have hpos_q₀ : 0 < mkonppSliceUnnormWeights X N σ ξ l q₀ := by
    simp [mkonppSliceUnnormWeights_def, hσ, hq₀, Real.exp_pos]
  have hrow_ne : ∑ r : Fin n, mkonppSliceUnnormWeights X N σ ξ l r ≠ 0 := by
    have hle : mkonppSliceUnnormWeights X N σ ξ l q₀ ≤
        ∑ r : Fin n, mkonppSliceUnnormWeights X N σ ξ l r :=
      Finset.single_le_sum (fun r _ ↦ hnonneg r) (Finset.mem_univ q₀)
    exact ne_of_gt (lt_of_lt_of_le hpos_q₀ hle)
  have hr :=
    normalizedAffinityWeights_row_sum_eq_one (mkonppSliceUnnormWeights X N σ ξ) l hrow_ne
  simp only [mkonppSliceWeights_def, Matrix.map_apply, ← Complex.ofReal_sum, hr, Complex.ofReal_one]

/-- When `0 < σ` and all neighborhoods are nonempty, `1 - Ŵ_ξ` annihilates the all-ones vector `1`
(`p ≠ 0`). -/
theorem one_sub_mkonppSliceWeights_mulVec_one {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (N : Fin p → Fin n → Finset (Fin n)) (σ : ℝ)
    (hσ : 0 < σ) (hN_ne : ∀ ξ l, (N ξ l).Nonempty) (ξ : Fin p) :
    (1 - mkonppSliceWeights X N σ ξ) *ᵥ (fun _ ↦ 1) = 0 :=
  one_sub_mulVec_one_eq_zero_of_row_sum_one _
    (fun l ↦ mkonppSliceWeights_row_sum_eq_one X N σ hσ ξ l (hN_ne ξ l))

/-- Substituting `mkonppWeightTensor X N σ` yields a T-PSD MKONPP scatter tensor
(`\eqref{eq:mkonpp_Mker}`). -/
theorem isTPSD_mkonppScatterTensor_weights {M m n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (N : Fin p → Fin n → Finset (Fin n)) (σ : ℝ) :
    IsTPSD (mkonppScatterTensor PsiBar (mkonppWeightTensor X N σ)) :=
  isTPSD_mkonppScatterTensor PsiBar (mkonppWeightTensor X N σ)

/-! ### 3. Infinite-Dimensional RKHS Non-Degenerate Witness for MKPCA & MKONPP -/

/-- A concrete non-degenerate witness instantiated inside the infinite-dimensional Moore–Aronszajn
RKHS `H := RKHS.OfKernel (RKHS.toOpKernel (gaussianKernel 1))` (`m = 1, n = 2, p = 2, d = 1`,
`σ = 1`): `1 ≤ Module.finrank ℝ (sampleSubspace Φ X)`, centered feature coordinates `PsiBar ≠ 0`,
strictly positive MKPCA optimal trace matching `centeredGramMatrix (gramMatrix Φ X)`, T-PSD MKONPP
scatter tensor built from `mkonppWeightTensor`, and row-sum-`1` Fourier weights. -/
theorem exists_mkpca_mkonpp_nondegenerate_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (Φ : (Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) → H)
      (X : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ),
      let PsiBar := centeredTensor (sampleFeatureCoordTensor Φ X)
      let W := mkonppWeightTensor X (sliceEpsNeighbors X 10) 1
      1 ≤ Module.finrank ℝ (sampleSubspace Φ X) ∧
      (gramMatrix Φ X).PosSemidef ∧
      PsiBar ≠ 0 ∧
      (0 : ℝ) <
        ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1),
          (PosSemidef.centeredGramMatrix (gramMatrix_posSemidef Φ X)).isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin 2).symm j) ∧
      IsTPSD (mkonppScatterTensor PsiBar W) ∧
      (1 - tFftReal W 0) *ᵥ (fun _ ↦ 1) = 0 := by
  have : Fact (RKHS.toOpKernel (gaussianKernel (m := 1) (p := 2) (1 : ℝ))).PosSemidef :=
    ⟨(isPsdKernel_gaussianKernel (m := 1) (p := 2) 1).posSemidef_toOpKernel⟩
  let H := RKHS.OfKernel (RKHS.toOpKernel (gaussianKernel (m := 1) (p := 2) (1 : ℝ)))
  let Φ : (Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) → H := fun x ↦ RKHS.kerFun H x 1
  let X : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun k ↦ Matrix.of fun _ l ↦ if k = 0 ∧ l = 1 then 1 else 0
  have hPhi_ker (x y : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) :
      featureKernel Φ x y = gaussianKernel 1 x y := by
    rw [featureKernel_apply, RKHS.inner_kerFun_one_kerFun_one,
      (isPsdKernel_gaussianKernel (m := 1) (p := 2) 1).symm y x]
  let w : ℝ := Real.exp (-(1 / 2 : ℝ))
  let c : ℝ := (1 - w) / 2
  have hw_lt : w < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hdist01 : tFrobNormSq (tLateralSlice X 0 - tLateralSlice X 1) = 1 := by
    rw [tFrobNormSq_def, tFrobInner_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [tLateralSlice_apply, X]
  have hdist10 : tFrobNormSq (tLateralSlice X 1 - tLateralSlice X 0) = 1 := by
    rw [tFrobNormSq_def, tFrobInner_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [tLateralSlice_apply, X]
  have hG00 : gramMatrix Φ X 0 0 = 1 := by
    rw [gramMatrix_apply, hPhi_ker, gaussianKernel_self one_ne_zero]
  have hG11 : gramMatrix Φ X 1 1 = 1 := by
    rw [gramMatrix_apply, hPhi_ker, gaussianKernel_self one_ne_zero]
  have hG01 : gramMatrix Φ X 0 1 = w := by
    rw [gramMatrix_apply, hPhi_ker, gaussianKernel_eq_exp one_ne_zero, hdist01]
    norm_num [w]
  have hG10 : gramMatrix Φ X 1 0 = w := by
    rw [gramMatrix_apply, hPhi_ker, gaussianKernel_eq_exp one_ne_zero, hdist10]
    norm_num [w]
  have hC00 : centeredGramMatrix (gramMatrix Φ X) 0 0 = c := by
    simp only [centeredGramMatrix_apply, Matrix.mul_apply, centeringMatrix_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, hG00, hG01, hG10, hG11]
    norm_num [c, w]
    ring
  have hC11 : centeredGramMatrix (gramMatrix Φ X) 1 1 = c := by
    simp only [centeredGramMatrix_apply, Matrix.mul_apply, centeringMatrix_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, hG00, hG01, hG10, hG11]
    norm_num [c, w]
    ring
  have hGramSlice := sliceGramMatrix_centeredTensor_sampleFeatureCoordTensor Φ X 0
  have hEntry00 :
      sliceGramMatrix (centeredTensor (sampleFeatureCoordTensor Φ X)) 0 0 0 = (c : ℂ) := by
    rw [hGramSlice, Matrix.map_apply, hC00]
  have hM_pos : 1 ≤ Module.finrank ℝ (sampleSubspace Φ X) := by
    by_contra hle
    have hM0 : Module.finrank ℝ (sampleSubspace Φ X) = 0 := by omega
    have : IsEmpty (Fin (Module.finrank ℝ (sampleSubspace Φ X))) :=
      ⟨fun j ↦ Nat.not_lt_zero j.1 (Nat.lt_of_lt_of_eq j.2 hM0)⟩
    have hzero : sliceGramMatrix (centeredTensor (sampleFeatureCoordTensor Φ X)) 0 0 0 = 0 := by
      rw [sliceGramMatrix_apply, Matrix.mul_apply, Fintype.sum_empty]
    rw [hzero] at hEntry00
    exact hc_pos.ne' (Complex.ofReal_injective (by simpa using hEntry00.symm))
  have hPsi_ne : centeredTensor (sampleFeatureCoordTensor Φ X) ≠ 0 := by
    intro h0
    have hfft0 : tFftReal (centeredTensor (sampleFeatureCoordTensor Φ X)) 0 = 0 := by
      rw [h0, tFftReal_zero]
      rfl
    have hzero : sliceGramMatrix (centeredTensor (sampleFeatureCoordTensor Φ X)) 0 0 0 = 0 := by
      rw [sliceGramMatrix_apply, hfft0, conjTranspose_zero, Matrix.zero_mul]
      rfl
    rw [hzero] at hEntry00
    exact hc_pos.ne' (Complex.ofReal_injective (by simpa using hEntry00.symm))
  have hGram := gramMatrix_posSemidef Φ X
  have hC_pos := PosSemidef.centeredGramMatrix hGram
  have htr_pos :
      (0 : ℝ) <
        ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1),
          hC_pos.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm j) := by
    have hfilt : (Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1)) = {0} := by
      ext j; fin_cases j <;> simp
    rw [hfilt, Finset.sum_singleton]
    have htr_eq :
        hC_pos.isHermitian.eigenvalues₀ 0 + hC_pos.isHermitian.eigenvalues₀ 1 =
          (centeredGramMatrix (gramMatrix Φ X)).trace := by
      have ht := hC_pos.isHermitian.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
      have heq : (∑ i : Fin 2, hC_pos.isHermitian.eigenvalues i) =
          ∑ j : Fin (Fintype.card (Fin 2)), hC_pos.isHermitian.eigenvalues₀ j :=
        Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm
          hC_pos.isHermitian.eigenvalues hC_pos.isHermitian.eigenvalues₀ (fun _ ↦ by rfl)
      have h2 : (∑ j : Fin (Fintype.card (Fin 2)), hC_pos.isHermitian.eigenvalues₀ j) =
          hC_pos.isHermitian.eigenvalues₀ 0 + hC_pos.isHermitian.eigenvalues₀ 1 :=
        Fin.sum_univ_two _
      rw [ht, heq, h2]
    have htr_val : (centeredGramMatrix (gramMatrix Φ X)).trace = 2 * c := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      rw [hC00, hC11]
      ring
    have hle : hC_pos.isHermitian.eigenvalues₀ 1 ≤ hC_pos.isHermitian.eigenvalues₀ 0 :=
      hC_pos.isHermitian.eigenvalues₀_antitone (by decide : (0 : Fin 2) ≤ 1)
    change 0 < hC_pos.isHermitian.eigenvalues₀ 0
    linarith
  have hN_conj : ∀ ξ l, sliceEpsNeighbors X 10 (-ξ) l = sliceEpsNeighbors X 10 ξ l :=
    fun ξ l ↦ sliceEpsNeighbors_neg X 10 ξ l
  have hN_ne : ∀ ξ l, (sliceEpsNeighbors X 10 ξ l).Nonempty :=
    fun ξ l ↦ sliceEpsNeighbors_nonempty X (by norm_num) ξ l
  refine ⟨H, inferInstance, inferInstance, Φ, X, hM_pos, hGram, hPsi_ne, htr_pos,
    isTPSD_mkonppScatterTensor_weights _ _ _ _, ?_⟩
  rw [tFftReal_mkonppWeightTensor X 1 hN_conj 0]
  exact one_sub_mkonppSliceWeights_mulVec_one X (sliceEpsNeighbors X 10) 1 one_pos hN_ne 0

end Papers.arxiv_2601_00729
