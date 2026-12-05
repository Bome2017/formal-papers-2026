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

public import Papers.arxiv_2601_00729.GeneralizedTraceOptimization
public import Papers.arxiv_2601_00729.LocallyLinearEmbedding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidimensional Laplacian Eigenmaps (`arXiv:2601.00729`, Section 7.2)

Formalization of Multidimensional Laplacian Eigenmaps (MLE) in Section 7.2 (`\label{sec:MNRM}`,
`\eqref{lap1}`–`\eqref{lap9}`) of Mohamed El Guide, Alaa El Ichi, Khalide Jbilou, Lothar Reichel,
and Hessah Alqahtani, *A Unified Trace-Optimization Framework for Multidimensionality Reduction*
(`arXiv:2601.00729v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using `GeneralizedTraceOptimization.lean` and `NontrivialSpectrum.lean`:

1. **Laplacian tensor and unconstrained MLE optimization** (`\eqref{lap1}`–`\eqref{lap5}`):
   `laplacianTensor`, `mleObjective`, `mleObjective_eq_inv_mul_sum_re_trace`,
   `tMul_tMul_tTranspose_eq_tIdentity_iff`, `mleObjective_ge`, and `exists_mleObjective_eq`.
2. **Gaussian slice affinity, row-sum degree, and graph Laplacian** (`\eqref{lap9}`):
   `mleSliceAffinityReal` (guarded to `0` unless `0 < σ`), `mleSliceAffinity`, `mleAffinityTensor`,
   `mleSliceDegreeReal`, `mleSliceDegree`, `mleDegreeTensor`, `isTPD_mleDegreeTensor` (`0 < σ`),
   `mleLaplacianFromData`, `mleLaplacianFromData_mulVec_one`, `mleLaplacianFromData_quadForm`,
   `isTPSD_mleLaplacianFromData`, and `isTSymmetric_mleLaplacianFromData`.
3. **Nontrivial-mode MLE optimization (`Z * D * 𝟏 = 0`) and reconstruction**
   (`\eqref{lap5}`–`\eqref{lap6}`): `mleObjective_nontrivial_ge`,
   `exists_mleObjective_nontrivial_eq`, `mleObjective_fromData_nontrivial_ge`,
   `exists_mleObjective_fromData_nontrivial_eq`, `mleSliceFromEigvecs`, `mleEmbedding`,
   `tFftReal_mleEmbedding`, `mleEmbedding_constraint_of_orthonormal`, and
   `exists_mle_nontrivial_witness`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. Laplacian Tensor and Unconstrained MLE (`\eqref{lap1}`–`\eqref{lap5}`) -/

/-- The graph Laplacian tensor `ℒ = 𝒟 - 𝒲` (`\eqref{lap1}`). -/
def laplacianTensor {n p : ℕ} (D W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Fin p → Matrix (Fin n) (Fin n) ℝ :=
  D - W

theorem laplacianTensor_def {n p : ℕ} (D W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    laplacianTensor D W = D - W := by
  rfl

@[simp, grind =]
theorem laplacianTensor_apply {n p : ℕ} (D W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin p) (l q : Fin n) :
    laplacianTensor D W k l q = D k l q - W k l q := by
  rfl

/-- The MLE trace objective `tFTrace (𝒵 * ℒ * 𝒵ᵀ)` (`\eqref{lap3}`). -/
noncomputable def mleObjective {d n p : ℕ} [NeZero p]
    (Z : Fin p → Matrix (Fin d) (Fin n) ℝ) (D W : Fin p → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  tFTrace (tMul (tMul Z (laplacianTensor D W)) (tTranspose Z))

theorem mleObjective_def {d n p : ℕ} [NeZero p]
    (Z : Fin p → Matrix (Fin d) (Fin n) ℝ) (D W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mleObjective Z D W = tFTrace (tMul (tMul Z (laplacianTensor D W)) (tTranspose Z)) := by
  rfl

@[simp, grind =]
theorem mleObjective_apply {d n p : ℕ} [NeZero p]
    (Z : Fin p → Matrix (Fin d) (Fin n) ℝ) (D W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mleObjective Z D W = tFTrace (tMul (tMul Z (laplacianTensor D W)) (tTranspose Z)) := by
  rfl

/-- Fourier slicewise splitting of the MLE trace objective (`\eqref{lap3}`–`\eqref{lap5}`). -/
theorem mleObjective_eq_inv_mul_sum_re_trace {d n p : ℕ} [NeZero p]
    (Z : Fin p → Matrix (Fin d) (Fin n) ℝ) (D W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mleObjective Z D W =
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        RCLike.re
          ((tFftReal Z ξ * tFftReal (laplacianTensor D W) ξ * (tFftReal Z ξ)ᴴ).trace) := by
  simpa only [mleObjective_def, tTranspose_tTranspose, tFftReal_tTranspose,
    conjTranspose_conjTranspose] using
    tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace (laplacianTensor D W) (tTranspose Z)

/-- Equivalence of `tMul (tMul Z D) (tTranspose Z) = tIdentity (Fin d) p ℝ` with slicewise
`D̂_ξ`-orthonormality `Ẑ_ξ * D̂_ξ * Ẑ_ξᴴ = 1`. -/
theorem tMul_tMul_tTranspose_eq_tIdentity_iff {d n p : ℕ} [NeZero p]
    (Z : Fin p → Matrix (Fin d) (Fin n) ℝ) (D : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    tMul (tMul Z D) (tTranspose Z) = tIdentity (Fin d) p ℝ ↔
      ∀ ξ : Fin p, tFftReal Z ξ * tFftReal D ξ * (tFftReal Z ξ)ᴴ = 1 := by
  have h : tMul (tMul Z D) (tTranspose Z) =
      tMul (tMul (tTranspose (tTranspose Z)) D) (tTranspose Z) := by
    rw [tTranspose_tTranspose]
  rw [h, tMul_tTranspose_tMul_eq_tIdentity_iff]
  simp only [tFftReal_tTranspose, conjTranspose_conjTranspose]

/-- **Unconstrained MLE lower bound** (`\eqref{lap3}`–`\eqref{lap5}`): for t-symmetric
`laplacianTensor D W` and T-PD `D`, any `Z` with `Z * D * Zᵀ = I_d` satisfies the generalized
Ky Fan lower bound over the `d` smallest generalized eigenvalues of `(L̂_ξ, D̂_ξ)`. -/
theorem mleObjective_ge {d n p : ℕ} [NeZero p]
    {D W : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hL : IsTSymmetric (laplacianTensor D W)) (hD : IsTPD D)
    {Z : Fin p → Matrix (Fin d) (Fin n) ℝ}
    (hZ : tMul (tMul Z D) (tTranspose Z) = tIdentity (Fin d) p ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - d ≤ j.1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hL ξ).genEigenvalues₀ (hD.posDef ξ)
            (Fin.cast (Fintype.card_fin n).symm j) ≤
      mleObjective Z D W := by
  have hV : tMul (tMul (tTranspose (tTranspose Z)) D) (tTranspose Z) = tIdentity (Fin d) p ℝ := by
    simpa only [tTranspose_tTranspose] using hZ
  have hobj : mleObjective Z D W =
      tFTrace (tMul (tMul (tTranspose (tTranspose Z)) (laplacianTensor D W)) (tTranspose Z)) := by
    simp only [mleObjective_def, tTranspose_tTranspose]
  rw [hobj]
  exact min_tFTrace_gen_stiefel_le_of_isTSymmetric hL hD hV

/-- **Unconstrained MLE attainment** (`\eqref{lap3}`–`\eqref{lap5}`): when `d ≤ n` and `p ≠ 0`,
there exists `Z : Fin p → Matrix (Fin d) (Fin n) ℝ` satisfying `Z * D * Zᵀ = I_d` attaining the
generalized Ky Fan lower bound. -/
theorem exists_mleObjective_eq {d n p : ℕ} [NeZero p]
    {D W : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hL : IsTSymmetric (laplacianTensor D W)) (hD : IsTPD D) (hd : d ≤ n) :
    ∃ Z : Fin p → Matrix (Fin d) (Fin n) ℝ,
      tMul (tMul Z D) (tTranspose Z) = tIdentity (Fin d) p ℝ ∧
      mleObjective Z D W =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - d ≤ j.1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hL ξ).genEigenvalues₀ (hD.posDef ξ)
              (Fin.cast (Fintype.card_fin n).symm j) := by
  obtain ⟨V, hV, htr⟩ := exists_min_tFTrace_gen_stiefel_of_isTSymmetric hL hD hd
  refine ⟨tTranspose V, ?_, ?_⟩
  · simpa only [tTranspose_tTranspose] using hV
  · simpa only [mleObjective_def, tTranspose_tTranspose] using htr

/-! ### 2. Gaussian Slice Affinity, Degree, and Graph Laplacian (`\eqref{lap9}`) -/

/-- Real Gaussian graph affinity matrix on the `ξ`-th Fourier frontal slice of `X`, guarded to
`0` unless `0 < σ` (`\eqref{lap9}`). -/
noncomputable def mleSliceAffinityReal {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l q ↦
    if 0 < σ then
      Real.exp (-((∑ r : Fin m, ‖tFftReal X ξ r l - tFftReal X ξ r q‖ ^ 2) / (2 * σ ^ 2)))
    else 0

theorem mleSliceAffinityReal_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    mleSliceAffinityReal X σ ξ =
      Matrix.of fun l q ↦
        if 0 < σ then
          Real.exp (-((∑ r : Fin m, ‖tFftReal X ξ r l - tFftReal X ξ r q‖ ^ 2) / (2 * σ ^ 2)))
        else 0 := by
  rfl

/-- Evaluation of `mleSliceAffinityReal` when `0 < σ` (`\eqref{lap9}`). -/
theorem mleSliceAffinityReal_apply_of_pos {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ) (ξ : Fin p) (l q : Fin n) :
    mleSliceAffinityReal X σ ξ l q =
      Real.exp (-((∑ r : Fin m, ‖tFftReal X ξ r l - tFftReal X ξ r q‖ ^ 2) / (2 * σ ^ 2))) := by
  simp only [mleSliceAffinityReal_def, Matrix.of_apply, hσ, ↓reduceIte]

/-- Complex Fourier-slice Gaussian graph affinity matrix `Ŵ_ξ` for MLE (`\eqref{lap9}`). -/
noncomputable def mleSliceAffinity {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) : Matrix (Fin n) (Fin n) ℂ :=
  (mleSliceAffinityReal X σ ξ).map Complex.ofReal

theorem mleSliceAffinity_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    mleSliceAffinity X σ ξ = (mleSliceAffinityReal X σ ξ).map Complex.ofReal := by
  rfl

/-- Spatial MLE graph affinity tensor `𝒲 = ifft(Ŵ, [], 3)` constructed from `mleSliceAffinity`
(`\eqref{lap9}`). -/
noncomputable def mleAffinityTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) : Fin p → Matrix (Fin n) (Fin n) ℝ :=
  monppWeightTensorOfSlices (mleSliceAffinity X σ)

/-- Mode-3 conjugate symmetry `(Ŵ_ξ).map star = Ŵ_{-ξ}` of `mleSliceAffinity` (`p ≠ 0`). -/
theorem isConjSymm_mleSliceAffinity {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    (mleSliceAffinity X σ ξ).map star = mleSliceAffinity X σ (-ξ) := by
  ext l q
  simp only [mleSliceAffinity_def, mleSliceAffinityReal_def, Matrix.map_apply, Matrix.of_apply,
    RCLike.star_def, Complex.conj_ofReal, norm_sub_tFftReal_neg]

/-- The `ξ`-th Fourier frontal slice of `mleAffinityTensor X σ` equals `mleSliceAffinity X σ ξ`. -/
theorem tFftReal_mleAffinityTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    tFftReal (mleAffinityTensor X σ) ξ = mleSliceAffinity X σ ξ :=
  tFftReal_monppWeightTensorOfSlices (isConjSymm_mleSliceAffinity X σ) ξ

/-- Real row-sum degree matrix `diag(∑_q Ŵ_{lq ξ})` on Fourier slice `ξ` for MLE. -/
noncomputable def mleSliceDegreeReal {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun l ↦ ∑ q : Fin n, mleSliceAffinityReal X σ ξ l q

theorem mleSliceDegreeReal_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    mleSliceDegreeReal X σ ξ =
      Matrix.diagonal fun l ↦ ∑ q : Fin n, mleSliceAffinityReal X σ ξ l q := by
  rfl

/-- Complex Fourier-slice row-sum degree matrix `D̂_ξ` for MLE. -/
noncomputable def mleSliceDegree {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) : Matrix (Fin n) (Fin n) ℂ :=
  (mleSliceDegreeReal X σ ξ).map Complex.ofReal

theorem mleSliceDegree_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    mleSliceDegree X σ ξ = (mleSliceDegreeReal X σ ξ).map Complex.ofReal := by
  rfl

/-- Spatial MLE degree tensor `𝒟 = ifft(D̂, [], 3)` built from `mleSliceDegree`. -/
noncomputable def mleDegreeTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) : Fin p → Matrix (Fin n) (Fin n) ℝ :=
  monppWeightTensorOfSlices (mleSliceDegree X σ)

/-- Mode-3 conjugate symmetry `(D̂_ξ).map star = D̂_{-ξ}` of `mleSliceDegree` (`p ≠ 0`). -/
theorem isConjSymm_mleSliceDegree {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    (mleSliceDegree X σ ξ).map star = mleSliceDegree X σ (-ξ) := by
  ext l q
  simp only [mleSliceDegree_def, mleSliceDegreeReal_def, Matrix.map_apply, diagonal_apply,
    mleSliceAffinityReal_def, Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal]
  split_ifs with hlq
  · simp_rw [norm_sub_tFftReal_neg]
  · rfl
  · rfl

/-- The `ξ`-th Fourier frontal slice of `mleDegreeTensor X σ` equals `mleSliceDegree X σ ξ`. -/
theorem tFftReal_mleDegreeTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    tFftReal (mleDegreeTensor X σ) ξ = mleSliceDegree X σ ξ :=
  tFftReal_monppWeightTensorOfSlices (isConjSymm_mleSliceDegree X σ) ξ

/-- When `0 < σ`, the Gaussian row-sum degree tensor `mleDegreeTensor X σ` is T-PD (`p ≠ 0`). -/
theorem isTPD_mleDegreeTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsTPD (mleDegreeTensor X σ) := by
  rw [isTPD_iff_tFftReal_posDef]
  intro ξ
  rw [tFftReal_mleDegreeTensor]
  have hHerm : (mleSliceDegree X σ ξ).IsHermitian := by
    ext l q
    simp only [mleSliceDegree_def, mleSliceDegreeReal_def, conjTranspose_apply, Matrix.map_apply,
      diagonal_apply, RCLike.star_def, Complex.conj_ofReal]
    split_ifs with h1 h2 <;> simp_all
  refine PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  have hquad :
      star x ⬝ᵥ (mleSliceDegree X σ ξ *ᵥ x) =
        RCLike.ofReal (∑ l : Fin n, mleSliceDegreeReal X σ ξ l l * ‖x l‖ ^ 2) := by
    rw [RCLike.ofReal_sum]
    simp only [dotProduct, mulVec, mleSliceDegree_def, Matrix.map_apply, mleSliceDegreeReal_def,
      diagonal_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l (fun q _ hql ↦ by simp [hql.symm])
      (fun h ↦ absurd (Finset.mem_univ l) h)]
    simp only [↓reduceIte]
    have hnorm : star (x l) * x l = RCLike.ofReal (‖x l‖ ^ 2) := by
      rw [← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow]
    rw [RCLike.ofReal_mul, ← hnorm]
    change star (x l) * (((∑ q : Fin n, mleSliceAffinityReal X σ ξ l q : ℝ) : ℂ) * x l) =
      ((∑ q : Fin n, mleSliceAffinityReal X σ ξ l q : ℝ) : ℂ) * (star (x l) * x l)
    ring
  rw [hquad]
  have hdiag_pos : ∀ l : Fin n, 0 < mleSliceDegreeReal X σ ξ l l := by
    intro l
    have hself : mleSliceAffinityReal X σ ξ l l = 1 := by
      simp [mleSliceAffinityReal_apply_of_pos X hσ]
    have hnonneg : ∀ q : Fin n, 0 ≤ mleSliceAffinityReal X σ ξ l q := by
      intro q
      rw [mleSliceAffinityReal_apply_of_pos X hσ]
      positivity
    have hle : mleSliceAffinityReal X σ ξ l l ≤ ∑ q : Fin n, mleSliceAffinityReal X σ ξ l q :=
      Finset.single_le_sum (fun q _ ↦ hnonneg q) (Finset.mem_univ l)
    have hdiag : mleSliceDegreeReal X σ ξ l l = ∑ q : Fin n, mleSliceAffinityReal X σ ξ l q := by
      simp [mleSliceDegreeReal_def]
    linarith
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ l : Fin n, mleSliceDegreeReal X σ ξ l l * ‖x l‖ ^ 2 :=
    Finset.sum_pos' (fun l _ ↦ mul_nonneg (hdiag_pos l).le (sq_nonneg _))
      ⟨l₀, Finset.mem_univ l₀, mul_pos (hdiag_pos l₀) (sq_pos_of_pos (norm_pos_iff.mpr hl₀))⟩
  exact (RCLike.ofReal_pos (K := ℂ)).mpr hsum_pos

/-- Concrete MLE graph Laplacian tensor `ℒ = mleDegreeTensor X σ - mleAffinityTensor X σ`
(`\label{sec:MNRM}`, `\eqref{lap9}`). -/
noncomputable def mleLaplacianFromData {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) : Fin p → Matrix (Fin n) (Fin n) ℝ :=
  laplacianTensor (mleDegreeTensor X σ) (mleAffinityTensor X σ)

theorem mleLaplacianFromData_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    mleLaplacianFromData X σ = laplacianTensor (mleDegreeTensor X σ) (mleAffinityTensor X σ) := by
  rfl

/-- On every Fourier slice `ξ`, `mleLaplacianFromData X σ` equals
`mleSliceDegree X σ ξ - mleSliceAffinity X σ ξ`. -/
theorem tFftReal_mleLaplacianFromData {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    tFftReal (mleLaplacianFromData X σ) ξ =
      mleSliceDegree X σ ξ - mleSliceAffinity X σ ξ := by
  simp only [mleLaplacianFromData_def, laplacianTensor_def, tFftReal_sub, Pi.sub_apply,
    tFftReal_mleDegreeTensor, tFftReal_mleAffinityTensor]

/-- Every Fourier frontal slice of `mleLaplacianFromData X σ` annihilates the constant vector
`1`. -/
theorem mleLaplacianFromData_mulVec_one {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) :
    tFftReal (mleLaplacianFromData X σ) ξ *ᵥ (fun _ ↦ 1) = 0 := by
  rw [tFftReal_mleLaplacianFromData]
  ext l
  simp only [mulVec, dotProduct, mul_one, Matrix.sub_apply, mleSliceDegree_def,
    mleSliceDegreeReal_def, mleSliceAffinity_def, Matrix.map_apply, diagonal_apply,
    Finset.sum_sub_distrib, Pi.zero_apply]
  rw [Finset.sum_eq_single l (fun q _ hql ↦ by simp [hql.symm])
    (fun h ↦ absurd (Finset.mem_univ l) h)]
  simp [Complex.ofReal_sum]

/-- Graph-Laplacian quadratic form identity:
`Re (star z ⬝ᵥ (L̂_ξ *ᵥ z)) = (1 / 2) * ∑ l q, w_{lq} * ‖z l - z q‖^2`. -/
theorem mleLaplacianFromData_quadForm {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ξ : Fin p) (z : Fin n → ℂ) :
    RCLike.re (star z ⬝ᵥ (tFftReal (mleLaplacianFromData X σ) ξ *ᵥ z)) =
      (1 / 2 : ℝ) * ∑ l : Fin n, ∑ q : Fin n,
        mleSliceAffinityReal X σ ξ l q * ‖z l - z q‖ ^ 2 := by
  rw [tFftReal_mleLaplacianFromData]
  let w : Fin n → Fin n → ℝ := mleSliceAffinityReal X σ ξ
  have hw_symm : ∀ l q : Fin n, w l q = w q l := by
    intro l q
    simp only [w, mleSliceAffinityReal_def, Matrix.of_apply]
    split_ifs with hσ
    · exact congrArg (fun s ↦ Real.exp (-(s / (2 * σ ^ 2))))
        (Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 2) (norm_sub_rev _ _))
    · rfl
  have hquad_c :
      star z ⬝ᵥ ((mleSliceDegree X σ ξ - mleSliceAffinity X σ ξ) *ᵥ z) =
        ∑ l : Fin n, ∑ q : Fin n,
          (w l q : ℂ) * (star (z l) * z l - star (z l) * z q) := by
    simp only [dotProduct, mulVec, Matrix.sub_apply, mleSliceDegree_def, mleSliceDegreeReal_def,
      mleSliceAffinity_def, Matrix.map_apply, diagonal_apply, Pi.star_apply, sub_mul,
      Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l (fun q _ hql ↦ by simp [hql.symm])
      (fun h ↦ absurd (Finset.mem_univ l) h)]
    simp only [↓reduceIte, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [w]
    ring
  have hre :
      RCLike.re (star z ⬝ᵥ ((mleSliceDegree X σ ξ - mleSliceAffinity X σ ξ) *ᵥ z)) =
        ∑ l : Fin n, ∑ q : Fin n,
          w l q * (‖z l‖ ^ 2 - RCLike.re (star (z l) * z q)) := by
    rw [hquad_c, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hre1 : RCLike.re (star (z l) * z l) = ‖z l‖ ^ 2 := by
      rw [← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    change (((w l q : ℂ) * (star (z l) * z l - star (z l) * z q))).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    rw [show (star (z l) * z l).re = ‖z l‖ ^ 2 from hre1]
    rfl
  have hnorm_sq (a b : ℂ) :
      ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * RCLike.re (star a * b) := by
    have ha : RCLike.re (star a * a) = ‖a‖ ^ 2 := by
      rw [← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hb : RCLike.re (star b * b) = ‖b‖ ^ 2 := by
      rw [← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hab : RCLike.re (star (a - b) * (a - b)) = ‖a - b‖ ^ 2 := by
      rw [← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hconj_ab : RCLike.re (star b * a) = RCLike.re (star a * b) := by
      have hc := congrArg RCLike.re (show star (star a * b) = star b * a by simp [mul_comm])
      simpa [RCLike.re_to_complex] using hc.symm
    rw [← hab, star_sub, sub_mul, mul_sub, mul_sub]
    simp only [map_sub]
    rw [ha, hb, hconj_ab]
    ring
  have hdouble :
      ∑ l : Fin n, ∑ q : Fin n, w l q * ‖z l - z q‖ ^ 2 =
        2 * ∑ l : Fin n, ∑ q : Fin n, w l q * (‖z l‖ ^ 2 - RCLike.re (star (z l) * z q)) := by
    simp_rw [hnorm_sq]
    have hsplit :
        (∑ l : Fin n, ∑ q : Fin n, w l q * (‖z l‖ ^ 2 + ‖z q‖ ^ 2 -
            2 * RCLike.re (star (z l) * z q))) =
          (∑ l : Fin n, ∑ q : Fin n, w l q * ‖z l‖ ^ 2) +
            (∑ l : Fin n, ∑ q : Fin n, w l q * ‖z q‖ ^ 2) -
            2 * ∑ l : Fin n, ∑ q : Fin n, w l q * RCLike.re (star (z l) * z q) := by
      have hterm (l q : Fin n) :
          w l q * (‖z l‖ ^ 2 + ‖z q‖ ^ 2 - 2 * RCLike.re (star (z l) * z q)) =
            w l q * ‖z l‖ ^ 2 + w l q * ‖z q‖ ^ 2 -
              2 * (w l q * RCLike.re (star (z l) * z q)) := by
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap :
        ∑ l : Fin n, ∑ q : Fin n, w l q * ‖z q‖ ^ 2 =
          ∑ l : Fin n, ∑ q : Fin n, w l q * ‖z l‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hw_symm l q]
    rw [hsplit, hswap]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hre, hdouble]
  ring

/-- The concrete MLE graph Laplacian `mleLaplacianFromData X σ` is T-PSD (`p ≠ 0`). -/
theorem isTPSD_mleLaplacianFromData {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    IsTPSD (mleLaplacianFromData X σ) := by
  rw [isTPSD_iff_tFftReal_posSemidef]
  intro ξ
  have hHerm : (tFftReal (mleLaplacianFromData X σ) ξ).IsHermitian := by
    rw [tFftReal_mleLaplacianFromData]
    ext l q
    simp only [Matrix.sub_apply, conjTranspose_apply, mleSliceDegree_def, mleSliceDegreeReal_def,
      mleSliceAffinity_def, Matrix.map_apply, diagonal_apply, RCLike.star_def]
    have hw_symm : mleSliceAffinityReal X σ ξ q l = mleSliceAffinityReal X σ ξ l q := by
      simp only [mleSliceAffinityReal_def, Matrix.of_apply]
      split_ifs with hσ
      · exact congrArg (fun s ↦ Real.exp (-(s / (2 * σ ^ 2))))
          (Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 2) (norm_sub_rev _ _))
      · rfl
    rw [hw_symm]
    by_cases hlq : l = q
    · subst hlq; simp
    · have hql : q ≠ l := Ne.symm hlq
      simp [hlq, hql]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm ?_
  intro z
  have hnonneg :
      0 ≤ RCLike.re (star z ⬝ᵥ (tFftReal (mleLaplacianFromData X σ) ξ *ᵥ z)) := by
    rw [mleLaplacianFromData_quadForm]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun q _ ↦ ?_)
    have hw_nn : 0 ≤ mleSliceAffinityReal X σ ξ l q := by
      simp only [mleSliceAffinityReal_def, Matrix.of_apply]; split_ifs <;> positivity
    exact mul_nonneg hw_nn (sq_nonneg _)
  have him :
      (star z ⬝ᵥ (tFftReal (mleLaplacianFromData X σ) ξ *ᵥ z)).im = 0 := by
    have hconj :
        star (star z ⬝ᵥ (tFftReal (mleLaplacianFromData X σ) ξ *ᵥ z)) =
          star z ⬝ᵥ (tFftReal (mleLaplacianFromData X σ) ξ *ᵥ z) := by
      set L := tFftReal (mleLaplacianFromData X σ) ξ
      simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Pi.star_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hql : star (L q l) = L l q := by
        simpa [conjTranspose_apply] using congrFun (congrFun hHerm.eq l) q
      rw [hql]
      ring
    exact Complex.conj_eq_iff_im.mp hconj
  exact RCLike.nonneg_iff.mpr ⟨hnonneg, him⟩

/-- The concrete MLE graph Laplacian `mleLaplacianFromData X σ` is t-symmetric (`p ≠ 0`). -/
theorem isTSymmetric_mleLaplacianFromData {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    IsTSymmetric (mleLaplacianFromData X σ) :=
  (isTPSD_mleLaplacianFromData X σ).isTSymmetric

/-! ### 3. Nontrivial-Mode MLE (`Z * D * 𝟏 = 0`), Reconstruction, and Witness -/

/-- **Nontrivial-mode MLE lower bound** (`\eqref{lap5}`–`\eqref{lap6}`): when `ℒ = D - W` is
T-PSD with `L̂_ξ *ᵥ 1 = 0` and `D` is T-PD, any `Z` satisfying `Z * D * Zᵀ = I_d` and
`Z * D * 𝟏 = 0` bounds `mleObjective Z D W` below by the slicewise average of the `d` smallest
nontrivial generalized eigenvalues `λ_2 ≤ ⋯ ≤ λ_{d+1}` of `(L̂_ξ, D̂_ξ)`. -/
theorem mleObjective_nontrivial_ge {d n p : ℕ} [NeZero p] [NeZero n]
    {D W : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hL : IsTPSD (laplacianTensor D W)) (hD : IsTPD D)
    (hL1 : ∀ ξ : Fin p, tFftReal (laplacianTensor D W) ξ *ᵥ (fun _ ↦ 1) = 0)
    {Z : Fin p → Matrix (Fin d) (Fin n) ℝ}
    (hZ : tMul (tMul Z D) (tTranspose Z) = tIdentity (Fin d) p ℝ)
    (hZ_orth : tMul (tMul Z D) (onesColTensor n p) = 0) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hL.isTSymmetric ξ).genEigenvalues₀
            (hD.posDef ξ) (Fin.cast (Fintype.card_fin n).symm j) ≤
      mleObjective Z D W := by
  rw [mleObjective_eq_inv_mul_sum_re_trace]
  have hZ_unit := (tMul_tMul_tTranspose_eq_tIdentity_iff Z D).mp hZ
  have hZ_zero := (tMul_tMul_onesColTensor_eq_zero_iff Z D).mp hZ_orth
  have h1_ne : (fun _ : Fin n ↦ (1 : ℂ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_) hp_nonneg
  have hLi := isTPSD_iff_tFftReal_posSemidef.mp hL ξ
  have hDi := hD.posDef ξ
  have hVB : ((tFftReal Z ξ)ᴴ)ᴴ * tFftReal D ξ * (tFftReal Z ξ)ᴴ = 1 := by
    simpa only [conjTranspose_conjTranspose] using hZ_unit ξ
  have hVorth : ((tFftReal Z ξ)ᴴ)ᴴ *ᵥ (tFftReal D ξ *ᵥ (fun _ ↦ 1)) = 0 := by
    simpa only [conjTranspose_conjTranspose] using hZ_zero ξ
  have hky := sum_smallest_nontrivial_genEigenvalues₀_le_re_trace_of_mulVec_zero hLi hDi
    h1_ne (hL1 ξ) hVB hVorth
  simpa only [conjTranspose_conjTranspose] using hky

/-- **Nontrivial-mode MLE attainment** (`\eqref{lap5}`–`\eqref{lap6}`): when `d + 1 ≤ n`, `p ≠ 0`,
`ℒ = D - W` is T-PSD with `L̂_ξ *ᵥ 1 = 0`, and `D` is T-PD, there exists
`Z : Fin p → Matrix (Fin d) (Fin n) ℝ` satisfying `Z * D * Zᵀ = I_d` and `Z * D * 𝟏 = 0` attaining
the sum of the `d` smallest nontrivial generalized eigenvalues `λ_2 ≤ ⋯ ≤ λ_{d+1}`. -/
theorem exists_mleObjective_nontrivial_eq {d n p : ℕ} [NeZero p]
    {D W : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hL : IsTPSD (laplacianTensor D W)) (hD : IsTPD D)
    (hL1 : ∀ ξ : Fin p, tFftReal (laplacianTensor D W) ξ *ᵥ (fun _ ↦ 1) = 0)
    (hd : d + 1 ≤ n) :
    ∃ Z : Fin p → Matrix (Fin d) (Fin n) ℝ,
      tMul (tMul Z D) (tTranspose Z) = tIdentity (Fin d) p ℝ ∧
      tMul (tMul Z D) (onesColTensor n p) = 0 ∧
      mleObjective Z D W =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hL.isTSymmetric ξ).genEigenvalues₀
              (hD.posDef ξ) (Fin.cast (Fintype.card_fin n).symm j) := by
  have : NeZero n := ⟨by omega⟩
  let Lhat := tFftReal (laplacianTensor D W)
  let Dhat := tFftReal D
  have hLpos : ∀ ξ : Fin p, (Lhat ξ).PosSemidef :=
    isTPSD_iff_tFftReal_posSemidef.mp hL
  have hDpos : ∀ ξ : Fin p, (Dhat ξ).PosDef := hD.posDef
  have hL_conj : ∀ ξ : Fin p, (Lhat ξ).map star = Lhat (-ξ) :=
    fun ξ ↦ (isConjSymmFreq_tFftReal (laplacianTensor D W) ξ).symm
  have hD_conj : ∀ ξ : Fin p, (Dhat ξ).map star = Dhat (-ξ) :=
    fun ξ ↦ (isConjSymmFreq_tFftReal D ξ).symm
  have h1c_ne : (fun _ : Fin n ↦ (1 : ℂ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  let P : Fin p → Matrix (Fin n) (Fin d) ℂ → Prop := fun ξ M ↦
    Mᴴ * Dhat ξ * M = 1 ∧ Mᴴ *ᵥ (Dhat ξ *ᵥ (fun _ ↦ 1)) = 0 ∧
      RCLike.re ((Mᴴ * Lhat ξ * M).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
          (hLpos ξ).isHermitian.genEigenvalues₀ (hDpos ξ)
            (Fin.cast (Fintype.card_fin n).symm j)
  obtain ⟨V, hV⟩ := exists_tTensor_of_tFftReal_prop P
    (fun ξ M ⟨hMD, hM1, hMtr⟩ ↦ by
      refine ⟨?_, ?_, ?_⟩
      · conv_lhs => rw [← hD_conj ξ]
        rw [conjTranspose_mul_mul_map_star, hMD]
        ext i j; simp [Matrix.one_apply]
      · rw [← hD_conj ξ]
        ext j
        have hj := congrArg star (congrFun hM1 j)
        simp only [mulVec, dotProduct, conjTranspose_apply, Matrix.map_apply, star_sum, star_mul',
          star_star, mul_one, Pi.zero_apply, star_zero] at hj ⊢
        exact hj
      · conv_lhs => rw [← hL_conj ξ]
        rw [conjTranspose_mul_mul_map_star, re_trace_map_star, hMtr]
        have hgen := genEigenvalues₀_conj_of_map_star (hLpos ξ).isHermitian (hDpos ξ)
          (hL_conj ξ) (hD_conj ξ) (hLpos (-ξ)).isHermitian (hDpos (-ξ))
        exact Finset.sum_congr rfl fun j _ ↦ congrFun hgen.symm _)
    (fun ξ hξ ↦ by
      obtain ⟨L_real, D_real, hL_eq, hD_eq, hL_symm, hD_pos⟩ :=
        exists_real_symm_posDef_slice_pair (hLpos ξ).isHermitian (hDpos ξ)
          (by rw [hL_conj ξ, hξ]) (by rw [hD_conj ξ, hξ])
      have hL_pos : L_real.PosSemidef :=
        Matrix.posSemidef_map_ofReal_iff.mp (hL_eq.symm ▸ hLpos ξ)
      have hL_one : L_real *ᵥ (fun _ ↦ 1) = 0 := by
        have hc : Lhat ξ *ᵥ (fun _ ↦ 1) = 0 := hL1 ξ
        rw [← hL_eq] at hc
        ext l
        have hl := congrArg Complex.re (congrFun hc l)
        simpa [mulVec, dotProduct] using hl
      have h1r_ne : (fun _ : Fin n ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
        have h0 := congrFun h 0; norm_num at h0
      obtain ⟨M, hMD, hM1, hMtr⟩ :=
        exists_genOrth_re_trace_eq_sum_smallest_nontrivial_genEigenvalues₀
          hL_pos hD_pos h1r_ne hL_one hd
      have hgen := genEigenvalues₀_ofReal_eq hL_symm hD_pos (hLpos ξ).isHermitian (hDpos ξ)
        hL_eq hD_eq
      refine ⟨M.map Complex.ofReal, by ext i j; simp, ?_, ?_, ?_⟩
      · conv_lhs => rw [← hD_eq]
        have hMD' : Mᵀ * D_real * M = 1 := by simpa using hMD
        rw [conjTranspose_mul_mul_map_ofReal, hMD']
        ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      · rw [← hD_eq]
        ext j
        have hj := congrFun hM1 j
        simp only [mulVec, dotProduct, conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
          Complex.conj_ofReal, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
          Pi.zero_apply] at hj ⊢
        simpa [mulVec, dotProduct] using congrArg Complex.ofReal hj
      · conv_lhs => rw [← hL_eq]
        rw [conjTranspose_mul_mul_map_ofReal, re_trace_map_ofReal]
        have htr' : (Mᵀ * L_real * M).trace = RCLike.re ((Mᴴ * L_real * M).trace) := by
          simp [conjTranspose_eq_transpose_of_trivial]
        rw [htr', hMtr]
        exact Finset.sum_congr rfl fun j _ ↦ congrFun hgen _)
    (fun ξ _ ↦ exists_genOrth_re_trace_eq_sum_smallest_nontrivial_genEigenvalues₀
      (hLpos ξ) (hDpos ξ) h1c_ne (hL1 ξ) hd)
  let Z := tTranspose V
  refine ⟨Z, ?_, ?_, ?_⟩
  · rw [tMul_tMul_tTranspose_eq_tIdentity_iff]
    intro ξ
    simpa only [Z, tFftReal_tTranspose, conjTranspose_conjTranspose] using (hV ξ).1
  · rw [tMul_tMul_onesColTensor_eq_zero_iff]
    intro ξ
    simpa only [Z, tFftReal_tTranspose] using (hV ξ).2.1
  · rw [mleObjective_eq_inv_mul_sum_re_trace]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simpa only [Z, tFftReal_tTranspose, conjTranspose_conjTranspose] using (hV ξ).2.2

/-- **Concrete nontrivial-mode MLE lower bound** for the Gaussian affinity/degree Laplacian
`mleLaplacianFromData X σ` (`0 < σ`, `\eqref{lap5}`–`\eqref{lap9}`). -/
theorem mleObjective_fromData_nontrivial_ge {m d n p : ℕ} [NeZero p] [NeZero n]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Z : Fin p → Matrix (Fin d) (Fin n) ℝ}
    (hZ : tMul (tMul Z (mleDegreeTensor X σ)) (tTranspose Z) = tIdentity (Fin d) p ℝ)
    (hZ_orth : tMul (tMul Z (mleDegreeTensor X σ)) (onesColTensor n p) = 0) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mleLaplacianFromData X σ) ξ).genEigenvalues₀
            ((isTPD_mleDegreeTensor X hσ).posDef ξ)
            (Fin.cast (Fintype.card_fin n).symm j) ≤
      mleObjective Z (mleDegreeTensor X σ) (mleAffinityTensor X σ) :=
  mleObjective_nontrivial_ge (isTPSD_mleLaplacianFromData X σ)
    (isTPD_mleDegreeTensor X hσ) (mleLaplacianFromData_mulVec_one X σ) hZ hZ_orth

/-- **Concrete nontrivial-mode MLE attainment** for the Gaussian affinity/degree Laplacian
`mleLaplacianFromData X σ` (`0 < σ`, `\eqref{lap5}`–`\eqref{lap9}`). -/
theorem exists_mleObjective_fromData_nontrivial_eq {m d n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ) (hd : d + 1 ≤ n) :
    ∃ Z : Fin p → Matrix (Fin d) (Fin n) ℝ,
      tMul (tMul Z (mleDegreeTensor X σ)) (tTranspose Z) = tIdentity (Fin d) p ℝ ∧
      tMul (tMul Z (mleDegreeTensor X σ)) (onesColTensor n p) = 0 ∧
      mleObjective Z (mleDegreeTensor X σ) (mleAffinityTensor X σ) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp
              (isTSymmetric_mleLaplacianFromData X σ) ξ).genEigenvalues₀
              ((isTPD_mleDegreeTensor X hσ).posDef ξ)
              (Fin.cast (Fintype.card_fin n).symm j) :=
  exists_mleObjective_nontrivial_eq (isTPSD_mleLaplacianFromData X σ)
    (isTPD_mleDegreeTensor X hσ) (mleLaplacianFromData_mulVec_one X σ) hd

/-- Form the `ξ`-th Fourier frontal slice `Ẑ_ξ` of the MLE embedding from `d` generalized
eigenvector row slices `v ξ j : Fin n → ℂ` (`\eqref{lap6}`). -/
def mleSliceFromEigvecs {d n p : ℕ} (v : Fin p → Fin d → Fin n → ℂ)
    (ξ : Fin p) : Matrix (Fin d) (Fin n) ℂ :=
  Matrix.of fun j l ↦ v ξ j l

/-- Recover the real spatial MLE embedding tensor `𝒵 = ifft(Ẑ, [], 3)` from the Fourier-domain
generalized eigenvector slices `mleSliceFromEigvecs v` (`\label{sec:MNRM}`). -/
noncomputable def mleEmbedding {d n p : ℕ} [NeZero p] (v : Fin p → Fin d → Fin n → ℂ) :
    Fin p → Matrix (Fin d) (Fin n) ℝ :=
  tIfftReal (mleSliceFromEigvecs v)

/-- When the slice eigenvectors satisfy conjugate symmetry `star (v ξ j l) = v (-ξ) j l`, the
`ξ`-th Fourier frontal slice of `mleEmbedding v` recovers `mleSliceFromEigvecs v ξ`. -/
theorem tFftReal_mleEmbedding {d n p : ℕ} [NeZero p]
    {v : Fin p → Fin d → Fin n → ℂ} (hconj : ∀ ξ j l, star (v ξ j l) = v (-ξ) j l)
    (ξ : Fin p) :
    tFftReal (mleEmbedding v) ξ = mleSliceFromEigvecs v ξ := by
  have hcs : IsConjSymmFreq (mleSliceFromEigvecs v) := fun r ↦ by
    ext j l
    exact (hconj r j l).symm
  exact congrFun (tFftReal_tIfftReal_of_isConjSymmFreq hcs) ξ

/-- When `v` satisfies conjugate symmetry, rowwise `D̂_ξ`-orthonormality, and `D̂_ξ`-orthogonality
to `1`, `mleEmbedding v` satisfies `Z * D * Zᵀ = I_d` and `Z * D * 𝟏 = 0` (`\eqref{lap6}`). -/
theorem mleEmbedding_constraint_of_orthonormal {d n p : ℕ} [NeZero p]
    (D : Fin p → Matrix (Fin n) (Fin n) ℝ) {v : Fin p → Fin d → Fin n → ℂ}
    (hconj : ∀ ξ j l, star (v ξ j l) = v (-ξ) j l)
    (horth : ∀ ξ j₁ j₂,
      ∑ l : Fin n, ∑ q : Fin n,
        v ξ j₁ l * tFftReal D ξ l q * star (v ξ j₂ q) =
        if j₁ = j₂ then 1 else 0)
    (horth1 : ∀ ξ j,
      ∑ l : Fin n,
        v ξ j l * (tFftReal D ξ *ᵥ (fun _ ↦ 1)) l = 0) :
    tMul (tMul (mleEmbedding v) D) (tTranspose (mleEmbedding v)) = tIdentity (Fin d) p ℝ ∧
      tMul (tMul (mleEmbedding v) D) (onesColTensor n p) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [tMul_tMul_tTranspose_eq_tIdentity_iff]
    intro ξ
    rw [tFftReal_mleEmbedding hconj ξ]
    ext j₁ j₂
    simp only [mleSliceFromEigvecs, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (horth ξ j₁ j₂)
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  · rw [tMul_tMul_onesColTensor_eq_zero_iff]
    intro ξ
    rw [tFftReal_mleEmbedding hconj ξ]
    ext j
    simpa [mleSliceFromEigvecs, mulVec, dotProduct] using horth1 ξ j

/-- Concrete non-degenerate `2 × 1 × 2` (`p = 2, m = 1, n = 2, d = 1`) MLE graph Laplacian witness
built from `mleAffinityTensor`, `mleDegreeTensor`, and `mleLaplacianFromData` (`σ = 1`): distinct
samples yield T-PD `D`, T-PSD `L` with `L̂_ξ *ᵥ 1 = 0`, and strictly positive nontrivial generalized
Ky Fan minimum (`λ_2 > 0`). -/
theorem exists_mle_nontrivial_witness :
    ∃ (X : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ),
      X 0 0 0 ≠ X 0 0 1 ∧
      IsTPD (mleDegreeTensor X 1) ∧
      IsTPSD (mleLaplacianFromData X 1) ∧
      (∀ ξ : Fin 2, tFftReal (mleLaplacianFromData X 1) ξ *ᵥ (fun _ ↦ 1) = 0) ∧
      (0 : ℝ) <
        (2 : ℝ)⁻¹ * ∑ ξ : Fin 2,
          ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1 ∧ j.1 < 1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp
              (isTSymmetric_mleLaplacianFromData X 1) ξ).genEigenvalues₀
              ((isTPD_mleDegreeTensor X one_pos).posDef ξ)
              (Fin.cast (Fintype.card_fin 2).symm j) := by
  let X : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun k ↦ Matrix.of fun _ l ↦ if k = 0 ∧ l = 1 then 1 else 0
  have hX_ne : X 0 0 0 ≠ X 0 0 1 := by simp [X]
  refine ⟨X, hX_ne, isTPD_mleDegreeTensor X one_pos, isTPSD_mleLaplacianFromData X 1,
    mleLaplacianFromData_mulVec_one X 1, ?_⟩
  have hdist : ∀ ξ : Fin 2,
      (∑ r : Fin 1, ‖tFftReal X ξ r 0 - tFftReal X ξ r 1‖ ^ 2) = 1 := by
    intro ξ
    have h00 : tFftReal X ξ 0 0 = 0 := by
      simp [tFftReal_def, tFft_entry, X]
    have h01 : tFftReal X ξ 0 1 = 1 := by
      simp [tFftReal_def, tFft_entry, X]
    rw [Fin.sum_univ_one, h00, h01]
    norm_num
  let w : ℝ := Real.exp (-(1 / 2))
  have hw_pos : 0 < w := Real.exp_pos _
  have hslice_pos : ∀ ξ : Fin 2,
      (0 : ℝ) <
        ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1 ∧ j.1 < 1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mleLaplacianFromData X 1) ξ).genEigenvalues₀
            ((isTPD_mleDegreeTensor X one_pos).posDef ξ)
            (Fin.cast (Fintype.card_fin 2).symm j) := by
    intro ξ
    have hfilt : (Finset.univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1 ∧ j.1 < 1)) = {0} := by
      ext j; fin_cases j <;> simp
    have hfilt1 : (Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1)) = {0} := by
      ext j; fin_cases j <;> simp
    rw [hfilt, ← hfilt1]
    let c : ℝ := (Real.sqrt (2 * (1 + w)))⁻¹
    let V : Matrix (Fin 2) (Fin 1) ℂ :=
      Matrix.of fun r _ ↦ ((if r = 0 then -c else c : ℝ) : ℂ)
    have h1w_pos : 0 < 1 + w := by linarith
    have h2_pos : 0 < 2 * (1 + w) := by linarith
    have hcsq : c ^ 2 = (2 * (1 + w))⁻¹ := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt h2_pos.le]
    have hw_entry :
        mleSliceAffinityReal X 1 ξ 0 1 = w ∧ mleSliceAffinityReal X 1 ξ 1 0 = w ∧
          mleSliceAffinityReal X 1 ξ 0 0 = 1 ∧ mleSliceAffinityReal X 1 ξ 1 1 = 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [mleSliceAffinityReal_apply_of_pos X one_pos, hdist ξ]
        norm_num [w]
      · have hdist10 : (∑ r : Fin 1, ‖tFftReal X ξ r 1 - tFftReal X ξ r 0‖ ^ 2) = 1 := by
          rw [← hdist ξ]
          refine Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 2) (norm_sub_rev _ _)
        simp only [mleSliceAffinityReal_apply_of_pos X one_pos, hdist10]
        norm_num [w]
      · simp [mleSliceAffinityReal_apply_of_pos X one_pos]
      · simp [mleSliceAffinityReal_apply_of_pos X one_pos]
    have hD_diag :
        mleSliceDegreeReal X 1 ξ 0 0 = 1 + w ∧ mleSliceDegreeReal X 1 ξ 1 1 = 1 + w := by
      refine ⟨?_, ?_⟩
      · simp [mleSliceDegreeReal_def, Fin.sum_univ_two, hw_entry]
      · simp [mleSliceDegreeReal_def, Fin.sum_univ_two, hw_entry, add_comm]
    have hd01 : mleSliceDegreeReal X 1 ξ 0 1 = 0 := by simp [mleSliceDegreeReal_def]
    have hd10 : mleSliceDegreeReal X 1 ξ 1 0 = 0 := by simp [mleSliceDegreeReal_def]
    have hVD : Vᴴ * tFftReal (mleDegreeTensor X 1) ξ * V = 1 := by
      rw [tFftReal_mleDegreeTensor]
      ext a b
      fin_cases a; fin_cases b
      simp only [V, mleSliceDegree_def, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, RCLike.star_def, Complex.conj_ofReal,
        Matrix.one_apply, ↓reduceIte, one_ne_zero, hD_diag.1, hD_diag.2, hd01, hd10,
        mul_zero, add_zero, zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      have hreal : (-c * (1 + w)) * -c + (c * (1 + w)) * c = 1 := by
        have h1 : (-c * (1 + w)) * -c + (c * (1 + w)) * c = 2 * (1 + w) * c ^ 2 := by ring
        rw [h1, hcsq, mul_inv_cancel₀ h2_pos.ne']
      exact (congrArg Complex.ofReal hreal).trans Complex.ofReal_one
    have hVL_pos :
        (0 : ℝ) < RCLike.re ((Vᴴ * tFftReal (mleLaplacianFromData X 1) ξ * V).trace) := by
      rw [tFftReal_mleLaplacianFromData]
      have hval :
          RCLike.re ((Vᴴ * (mleSliceDegree X 1 ξ - mleSliceAffinity X 1 ξ) * V).trace) =
            4 * w * c ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
          conjTranspose_apply, V, Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal,
          Matrix.sub_apply, mleSliceDegree_def, mleSliceAffinity_def, Matrix.map_apply,
          Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte,
          hD_diag.1, hD_diag.2, hd01, hd10, hw_entry]
        rw [RCLike.re_to_complex]
        simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      rw [hval, hcsq]
      positivity
    have hLi := isTSymmetric_iff_tFftReal_isHermitian.mp
      (isTSymmetric_mleLaplacianFromData X 1) ξ
    have hky := hLi.re_trace_conjTranspose_mul_mul_le_sum_genEigenvalues₀
      ((isTPD_mleDegreeTensor X one_pos).posDef ξ) hVD
    exact lt_of_lt_of_le hVL_pos hky
  have hsum :
      0 < ∑ ξ : Fin 2,
        ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1 ∧ j.1 < 1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mleLaplacianFromData X 1) ξ).genEigenvalues₀
            ((isTPD_mleDegreeTensor X one_pos).posDef ξ)
            (Fin.cast (Fintype.card_fin 2).symm j) :=
    Finset.sum_pos (fun ξ _ ↦ hslice_pos ξ) Finset.univ_nonempty
  exact mul_pos (by norm_num) hsum

end Papers.arxiv_2601_00729
