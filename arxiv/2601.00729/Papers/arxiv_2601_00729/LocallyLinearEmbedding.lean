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

public import Papers.arxiv_2601_00729.KernelONPP
public import Papers.arxiv_2601_00729.NontrivialSpectrum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidimensional Locally Linear Embedding (`arXiv:2601.00729`, Section 7.1)

Formalization of Multidimensional Locally Linear Embedding (MLLE) in Section 7.1
(`\label{sec:MNRM}`, `\eqref{lle1}`–`\eqref{lle3}`) of Mohamed El Guide, Alaa El Ichi, Khalide
Jbilou, Lothar Reichel, and Hessah Alqahtani, *A Unified Trace-Optimization Framework for
Multidimensionality Reduction* (`arXiv:2601.00729v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using the nontrivial-mode Ky Fan trace theorems in
`NontrivialSpectrum.lean`:

1. **MLLE tensor, trace reduction, and unconstrained optimization** (`\eqref{lle1}`–`\eqref{lle2}`):
   `mlleTensor`, `mlleObjective`, `mlleObjective_eq_sq_tFrobNorm`, `isTPSD_mlleTensor`,
   `isTSymmetric_mlleTensor`, `mlleObjective_eq_inv_mul_sum_re_trace`,
   `tMul_tTranspose_right_eq_tIdentity_iff`, `mlleObjective_ge`, and `exists_mlleObjective_eq`.
2. **All-ones tube vector and nontrivial-mode MLLE** (`\eqref{lle3}`): `onesColTensor`,
   `tFftReal_onesColTensor`, `tMul_onesColTensor_eq_zero_iff`,
   `tMul_tMul_onesColTensor_eq_zero_iff`, `mlleTensor_mulVec_one`, `mlleObjective_nontrivial_ge`,
   and `exists_mlleObjective_nontrivial_eq`.
3. **Fourier eigenvector slice reconstruction**: `mlleSliceFromEigvecs`, `mlleEmbedding`,
   `tFftReal_mlleEmbedding`, and `mlleEmbedding_constraint_of_orthonormal`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. MLLE Tensor, Trace Reduction, and Unconstrained Optimization
(`\eqref{lle1}`–`\eqref{lle2}`) -/

/-- The MLLE tensor `𝒩 = (ℐ - 𝒲ᵀ) * (ℐ - 𝒲)` (`\label{sec:MNRM}`). -/
def mlleTensor {n p : ℕ} [NeZero p] (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Fin p → Matrix (Fin n) (Fin n) ℝ :=
  tMul (tIdentity (Fin n) p ℝ - tTranspose W) (tIdentity (Fin n) p ℝ - W)

theorem mlleTensor_def {n p : ℕ} [NeZero p] (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mlleTensor W =
      tMul (tIdentity (Fin n) p ℝ - tTranspose W) (tIdentity (Fin n) p ℝ - W) := by
  rfl

@[simp, grind =]
theorem mlleTensor_apply {n p : ℕ} [NeZero p] (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin p) (l q : Fin n) :
    mlleTensor W k l q =
      tMul (tIdentity (Fin n) p ℝ - tTranspose W) (tIdentity (Fin n) p ℝ - W) k l q := by
  rfl

/-- `mlleTensor W` agrees definitionally with `weightQuadTensor W`. -/
theorem mlleTensor_eq_weightQuadTensor {n p : ℕ} [NeZero p]
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mlleTensor W = weightQuadTensor W := by
  rw [mlleTensor_def, weightQuadTensor_def]

/-- The MLLE trace objective `tFTrace (𝒴 * 𝒩 * 𝒴ᵀ)` (`\eqref{lle1}`). -/
noncomputable def mlleObjective {d n p : ℕ} [NeZero p]
    (Y : Fin p → Matrix (Fin d) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  tFTrace (tMul (tMul Y (mlleTensor W)) (tTranspose Y))

theorem mlleObjective_def {d n p : ℕ} [NeZero p]
    (Y : Fin p → Matrix (Fin d) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mlleObjective Y W = tFTrace (tMul (tMul Y (mlleTensor W)) (tTranspose Y)) := by
  rfl

@[simp, grind =]
theorem mlleObjective_apply {d n p : ℕ} [NeZero p]
    (Y : Fin p → Matrix (Fin d) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mlleObjective Y W = tFTrace (tMul (tMul Y (mlleTensor W)) (tTranspose Y)) := by
  rfl

/-- Equivalence between `mlleObjective Y W` and the squared Frobenius reconstruction error
`tFrobNorm (𝒴 * (ℐ - 𝒲ᵀ)) ^ 2` (`\eqref{lle1}`). -/
theorem mlleObjective_eq_sq_tFrobNorm {d n p : ℕ} [NeZero p]
    (Y : Fin p → Matrix (Fin d) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mlleObjective Y W = tFrobNorm (tMul Y (tIdentity (Fin n) p ℝ - tTranspose W)) ^ 2 := by
  rw [mlleObjective_def, tFTrace_tMul_comm, sq_tFrobNorm,
    ← tFTrace_tTranspose_tMul_self_eq_tFrobNormSq, tTranspose_tMul, tTranspose_sub,
    tTranspose_tIdentity, tTranspose_tTranspose]
  conv_rhs => rw [tMul_assoc, tFTrace_tMul_comm]
  refine congrArg tFTrace ?_
  rw [mlleTensor_def]
  simp only [tMul_assoc]

/-- `mlleTensor W` is T-PSD (`[NeZero p]`, `\label{sec:MNRM}`). -/
theorem isTPSD_mlleTensor {n p : ℕ} [NeZero p] (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTPSD (mlleTensor W) := by
  rw [mlleTensor_eq_weightQuadTensor]
  exact isTPSD_weightQuadTensor W

/-- `mlleTensor W` is t-symmetric (`[NeZero p]`, `\label{sec:MNRM}`). -/
theorem isTSymmetric_mlleTensor {n p : ℕ} [NeZero p] (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTSymmetric (mlleTensor W) :=
  (isTPSD_mlleTensor W).isTSymmetric

/-- Fourier slicewise splitting of the MLLE trace objective (`\eqref{lle2}`). -/
theorem mlleObjective_eq_inv_mul_sum_re_trace {d n p : ℕ} [NeZero p]
    (Y : Fin p → Matrix (Fin d) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    mlleObjective Y W =
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        RCLike.re ((tFftReal Y ξ * tFftReal (mlleTensor W) ξ * (tFftReal Y ξ)ᴴ).trace) := by
  simpa only [mlleObjective_def, tTranspose_tTranspose, tFftReal_tTranspose,
    conjTranspose_conjTranspose] using
    tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace (mlleTensor W) (tTranspose Y)

/-- Equivalence of `tMul Y (tTranspose Y) = tIdentity (Fin d) p ℝ` with slicewise row
orthonormality `(tFftReal Y ξ)ᴴ.IsUnitaryCols` (`\eqref{lle2}`). -/
theorem tMul_tTranspose_right_eq_tIdentity_iff {d n p : ℕ} [NeZero p]
    (Y : Fin p → Matrix (Fin d) (Fin n) ℝ) :
    tMul Y (tTranspose Y) = tIdentity (Fin d) p ℝ ↔
      ∀ ξ : Fin p, (tFftReal Y ξ)ᴴ.IsUnitaryCols := by
  have h : tMul Y (tTranspose Y) = tMul (tTranspose (tTranspose Y)) (tTranspose Y) := by
    rw [tTranspose_tTranspose]
  rw [h, tMul_tTranspose_eq_tIdentity_iff]
  simp only [tFftReal_tTranspose]

/-- **Unconstrained MLLE lower bound** (`\eqref{lle2}`): for any `Y` satisfying
`tMul Y (tTranspose Y) = tIdentity (Fin d) p ℝ`, `mlleObjective Y W` is bounded below by the
slicewise average of the sum of the `d` smallest eigenvalues of `N̂_ξ`. -/
theorem mlleObjective_ge {d n p : ℕ} [NeZero p]
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) {Y : Fin p → Matrix (Fin d) (Fin n) ℝ}
    (hY : tMul Y (tTranspose Y) = tIdentity (Fin d) p ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - d ≤ j.1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mlleTensor W) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm j) ≤
      mlleObjective Y W := by
  have hV : tMul (tTranspose (tTranspose Y)) (tTranspose Y) = tIdentity (Fin d) p ℝ := by
    simpa only [tTranspose_tTranspose] using hY
  have hobj : mlleObjective Y W =
      tFTrace (tMul (tMul (tTranspose (tTranspose Y)) (mlleTensor W)) (tTranspose Y)) := by
    simp only [mlleObjective_def, tTranspose_tTranspose]
  rw [hobj]
  exact min_tFTrace_stiefel_le_of_isTSymmetric (isTSymmetric_mlleTensor W) hV

/-- **Unconstrained MLLE attainment** (`\eqref{lle2}`): when `d ≤ n` and `p ≠ 0`, there exists
`Y : Fin p → Matrix (Fin d) (Fin n) ℝ` satisfying `tMul Y (tTranspose Y) = tIdentity (Fin d) p ℝ`
attaining the MLLE lower bound. -/
theorem exists_mlleObjective_eq {d n p : ℕ} [NeZero p]
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) (hd : d ≤ n) :
    ∃ Y : Fin p → Matrix (Fin d) (Fin n) ℝ,
      tMul Y (tTranspose Y) = tIdentity (Fin d) p ℝ ∧
      mlleObjective Y W =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - d ≤ j.1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp
              (isTSymmetric_mlleTensor W) ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin n).symm j) := by
  obtain ⟨V, hV, htr⟩ := exists_min_tFTrace_stiefel_of_isTSymmetric (isTSymmetric_mlleTensor W) hd
  refine ⟨tTranspose V, ?_, ?_⟩
  · simpa only [tTranspose_tTranspose] using hV
  · simpa only [mlleObjective_def, tTranspose_tTranspose] using htr

/-! ### 2. All-Ones Tube Vector and Nontrivial-Mode MLLE (`\eqref{lle3}`) -/

/-- The all-ones lateral tube vector `𝟏` supported in frontal slice `0`, whose Fourier frontal
slices are all equal to the column vector `1 ∈ ℂ^n`. -/
def onesColTensor (n p : ℕ) : Fin p → Matrix (Fin n) (Fin 1) ℝ :=
  fun k ↦ Matrix.of fun _ _ ↦ if k.1 = 0 then 1 else 0

theorem onesColTensor_def (n p : ℕ) :
    onesColTensor n p = fun k ↦ Matrix.of fun _ _ ↦ if k.1 = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem onesColTensor_apply (n p : ℕ) (k : Fin p) (l : Fin n) (c : Fin 1) :
    onesColTensor n p k l c = if k.1 = 0 then 1 else 0 := by
  rfl

/-- Every Fourier frontal slice of `onesColTensor n p` (`p ≠ 0`) is the constant-`1` column
vector. -/
theorem tFftReal_onesColTensor (n p : ℕ) [NeZero p] (ξ : Fin p) :
    tFftReal (onesColTensor n p) ξ = Matrix.of fun _ _ ↦ (1 : ℂ) := by
  ext l c
  simp only [tFftReal_def, tFft_entry, tComplexOfReal_apply, onesColTensor_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin p)]
  · simp [ZMod.finEquiv]
  · intro k _ hk0
    have hkval : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    simp [hkval]
  · intro hmem
    exact absurd (Finset.mem_univ (0 : Fin p)) hmem

/-- `tMul Y (onesColTensor n p) = 0` holds iff every Fourier slice `tFftReal Y ξ` annihilates
`1`. -/
theorem tMul_onesColTensor_eq_zero_iff {d n p : ℕ} [NeZero p]
    (Y : Fin p → Matrix (Fin d) (Fin n) ℝ) :
    tMul Y (onesColTensor n p) = 0 ↔
      ∀ ξ : Fin p, tFftReal Y ξ *ᵥ (fun _ ↦ 1) = 0 := by
  rw [eq_iff_forall_tFftReal]
  refine forall_congr' fun ξ ↦ ?_
  rw [tFftReal_tMul, tFftReal_onesColTensor, tFftReal_zero, Pi.zero_apply]
  constructor
  · intro h
    ext j
    have hj := congrFun (congrFun h j) 0
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hj
  · intro h
    ext j c
    fin_cases c
    have hj := congrFun h j
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hj

/-- `tMul (tMul Z D) (onesColTensor n p) = 0` holds iff `tFftReal Z ξ *ᵥ (tFftReal D ξ *ᵥ 1) = 0`
for all `ξ`. -/
theorem tMul_tMul_onesColTensor_eq_zero_iff {d n p : ℕ} [NeZero p]
    (Z : Fin p → Matrix (Fin d) (Fin n) ℝ) (D : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    tMul (tMul Z D) (onesColTensor n p) = 0 ↔
      ∀ ξ : Fin p, tFftReal Z ξ *ᵥ (tFftReal D ξ *ᵥ (fun _ ↦ 1)) = 0 := by
  rw [tMul_onesColTensor_eq_zero_iff]
  refine forall_congr' fun ξ ↦ ?_
  rw [tFftReal_tMul, mulVec_mulVec]

/-- When every row of every Fourier weight slice `tFftReal W ξ` sums to `1`, `tFftReal
(mlleTensor W) ξ` annihilates `1`. -/
theorem mlleTensor_mulVec_one {n p : ℕ} [NeZero p] (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (hWrow : ∀ (ξ : Fin p) (l : Fin n), ∑ q : Fin n, tFftReal W ξ l q = 1) (ξ : Fin p) :
    tFftReal (mlleTensor W) ξ *ᵥ (fun _ ↦ 1) = 0 := by
  rw [mlleTensor_def, tFftReal_tMul]
  simp only [tFftReal_sub, Pi.sub_apply, tFftReal_tIdentity]
  rw [← mulVec_mulVec, one_sub_mulVec_one_eq_zero_of_row_sum_one _ (hWrow ξ), mulVec_zero]

/-- **Nontrivial-mode MLLE lower bound** (`\eqref{lle3}`): when `tFftReal W ξ` has row sums `1` and
`Y` satisfies both `Y * Yᵀ = I_d` and `Y * 𝟏 = 0`, `mlleObjective Y W` is bounded below by the
slicewise average of the `d` smallest nontrivial eigenvalues `λ_2 ≤ ⋯ ≤ λ_{d+1}` of `N̂_ξ`. -/
theorem mlleObjective_nontrivial_ge {d n p : ℕ} [NeZero p] [NeZero n]
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (hWrow : ∀ (ξ : Fin p) (l : Fin n), ∑ q : Fin n, tFftReal W ξ l q = 1)
    {Y : Fin p → Matrix (Fin d) (Fin n) ℝ}
    (hY : tMul Y (tTranspose Y) = tIdentity (Fin d) p ℝ)
    (hY_orth : tMul Y (onesColTensor n p) = 0) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mlleTensor W) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm j) ≤
      mlleObjective Y W := by
  rw [mlleObjective_eq_inv_mul_sum_re_trace]
  have hY_unit := (tMul_tTranspose_right_eq_tIdentity_iff Y).mp hY
  have hY_zero := (tMul_onesColTensor_eq_zero_iff Y).mp hY_orth
  have h1_ne : (fun _ : Fin n ↦ (1 : ℂ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num at h0
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_) hp_nonneg
  have hNi := isTPSD_iff_tFftReal_posSemidef.mp (isTPSD_mlleTensor W) ξ
  have hVi_orth : ((tFftReal Y ξ)ᴴ)ᴴ *ᵥ (fun _ ↦ 1) = 0 := by
    simpa only [conjTranspose_conjTranspose] using hY_zero ξ
  have hky := sum_smallest_nontrivial_eigenvalues₀_le_re_trace_of_mulVec_zero hNi h1_ne
    (mlleTensor_mulVec_one W hWrow ξ) (hY_unit ξ) hVi_orth
  simpa only [conjTranspose_conjTranspose] using hky

/-- **Nontrivial-mode MLLE attainment** (`\eqref{lle3}`): when `d + 1 ≤ n`, `p ≠ 0`, and
`tFftReal W ξ` has row sums `1`, there exists `Y : Fin p → Matrix (Fin d) (Fin n) ℝ` satisfying
`Y * Yᵀ = I_d` and `Y * 𝟏 = 0` attaining the sum of the `d` smallest nontrivial eigenvalues
`λ_2 ≤ ⋯ ≤ λ_{d+1}`. -/
theorem exists_mlleObjective_nontrivial_eq {d n p : ℕ} [NeZero p]
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (hWrow : ∀ (ξ : Fin p) (l : Fin n), ∑ q : Fin n, tFftReal W ξ l q = 1)
    (hd : d + 1 ≤ n) :
    ∃ Y : Fin p → Matrix (Fin d) (Fin n) ℝ,
      tMul Y (tTranspose Y) = tIdentity (Fin d) p ℝ ∧
      tMul Y (onesColTensor n p) = 0 ∧
      mlleObjective Y W =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp
              (isTSymmetric_mlleTensor W) ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin n).symm j) := by
  have : NeZero n := ⟨by omega⟩
  let Nhat := tFftReal (mlleTensor W)
  have hNpos : ∀ ξ : Fin p, (Nhat ξ).PosSemidef :=
    isTPSD_iff_tFftReal_posSemidef.mp (isTPSD_mlleTensor W)
  have hN_conj : ∀ ξ : Fin p, (Nhat ξ).map star = Nhat (-ξ) :=
    fun ξ ↦ (isConjSymmFreq_tFftReal (mlleTensor W) ξ).symm
  have h1c_ne : (fun _ : Fin n ↦ (1 : ℂ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  let P : Fin p → Matrix (Fin n) (Fin d) ℂ → Prop := fun ξ M ↦
    M.IsUnitaryCols ∧ Mᴴ *ᵥ (fun _ ↦ 1) = 0 ∧
      RCLike.re ((Mᴴ * Nhat ξ * M).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
          (hNpos ξ).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
  obtain ⟨V, hV⟩ := exists_tTensor_of_tFftReal_prop P
    (fun ξ M ⟨hMu, hM1, hMtr⟩ ↦ by
      refine ⟨isUnitaryCols_map_star hMu, ?_, ?_⟩
      · ext j
        have hj := congrArg star (congrFun hM1 j)
        simp only [mulVec, dotProduct, conjTranspose_apply, Matrix.map_apply, star_sum,
          star_star, mul_one, Pi.zero_apply, star_zero] at hj ⊢
        exact hj
      · conv_lhs => rw [← hN_conj ξ]
        rw [conjTranspose_mul_mul_map_star, re_trace_map_star, hMtr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hNc : ((Nhat ξ).map star).IsHermitian :=
          isHermitian_of_eq (hNpos (-ξ)).isHermitian (hN_conj ξ)
        have hev := eigenvalues₀_map_star (hNpos ξ).isHermitian hNc
        have hev2 := eigenvalues₀_congr hNc (hNpos (-ξ)).isHermitian (hN_conj ξ)
        exact (congrFun (hev2.symm.trans hev) _).symm)
    (fun ξ hξ ↦ by
      have hself : (Nhat ξ).map star = Nhat ξ := by rw [hN_conj ξ, hξ]
      obtain ⟨N_real, hN_eq⟩ := exists_real_slice_of_map_star_eq hself
      have hN_pos : N_real.PosSemidef :=
        Matrix.posSemidef_map_ofReal_iff.mp (hN_eq.symm ▸ hNpos ξ)
      have hN_one : N_real *ᵥ (fun _ ↦ 1) = 0 := by
        have hc : Nhat ξ *ᵥ (fun _ ↦ 1) = 0 := mlleTensor_mulVec_one W hWrow ξ
        rw [← hN_eq] at hc
        ext l
        have hl := congrArg Complex.re (congrFun hc l)
        simpa [mulVec, dotProduct] using hl
      have h1r_ne : (fun _ : Fin n ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
        have h0 := congrFun h 0; norm_num at h0
      obtain ⟨M, hMu, hM1, hMtr⟩ :=
        exists_isUnitaryCols_orth_re_trace_eq_sum_smallest_nontrivial_eigenvalues₀
          hN_pos h1r_ne hN_one hd
      refine ⟨M.map Complex.ofReal, by ext i j; simp,
        isUnitaryCols_map_ofReal (isOrthonormalCols_iff.mpr (by simpa using hMu)), ?_, ?_⟩
      · ext j
        have hj := congrFun hM1 j
        simp only [mulVec, dotProduct, conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
          Complex.conj_ofReal, mul_one, ← Complex.ofReal_sum, Pi.zero_apply] at hj ⊢
        simpa [mulVec, dotProduct] using congrArg Complex.ofReal hj
      · conv_lhs => rw [← hN_eq]
        rw [conjTranspose_mul_mul_map_ofReal, re_trace_map_ofReal]
        have htr' : (Mᵀ * N_real * M).trace = RCLike.re ((Mᴴ * N_real * M).trace) := by
          simp [conjTranspose_eq_transpose_of_trivial]
        rw [htr', hMtr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hNc : (N_real.map Complex.ofReal).IsHermitian :=
          isHermitian_of_eq (hNpos ξ).isHermitian hN_eq
        have hev := eigenvalues₀_map_ofReal hN_pos.isHermitian hNc
        have hev2 := eigenvalues₀_congr hNc (hNpos ξ).isHermitian hN_eq
        exact (congrFun (hev2.symm.trans hev) _).symm)
    (fun ξ _ ↦ exists_isUnitaryCols_orth_re_trace_eq_sum_smallest_nontrivial_eigenvalues₀
      (hNpos ξ) h1c_ne (mlleTensor_mulVec_one W hWrow ξ) hd)
  let Y := tTranspose V
  refine ⟨Y, ?_, ?_, ?_⟩
  · rw [tMul_tTranspose_right_eq_tIdentity_iff]
    intro ξ
    simpa only [Y, tFftReal_tTranspose, conjTranspose_conjTranspose] using (hV ξ).1
  · rw [tMul_onesColTensor_eq_zero_iff]
    intro ξ
    simpa only [Y, tFftReal_tTranspose] using (hV ξ).2.1
  · rw [mlleObjective_eq_inv_mul_sum_re_trace]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simpa only [Y, tFftReal_tTranspose, conjTranspose_conjTranspose] using (hV ξ).2.2

/-! ### 3. MLLE Eigenvector Slice Reconstruction (`\eqref{lle3}`) -/

/-- Form the `ξ`-th Fourier frontal slice `Ŷ_ξ` of the MLLE embedding from `d` row vectors
`v ξ j : Fin n → ℂ` (`\eqref{lle3}`). -/
def mlleSliceFromEigvecs {d n p : ℕ} (v : Fin p → Fin d → Fin n → ℂ)
    (ξ : Fin p) : Matrix (Fin d) (Fin n) ℂ :=
  Matrix.of fun j l ↦ v ξ j l

/-- Recover the real spatial MLLE embedding tensor `𝒴 = ifft(Ŷ, [], 3)` from the Fourier-domain
eigenvector slices `mlleSliceFromEigvecs v` (`\label{sec:MNRM}`). -/
noncomputable def mlleEmbedding {d n p : ℕ} [NeZero p] (v : Fin p → Fin d → Fin n → ℂ) :
    Fin p → Matrix (Fin d) (Fin n) ℝ :=
  tIfftReal (mlleSliceFromEigvecs v)

/-- When the slice eigenvectors satisfy conjugate symmetry `star (v ξ j l) = v (-ξ) j l`, the
`ξ`-th Fourier frontal slice of `mlleEmbedding v` recovers `mlleSliceFromEigvecs v ξ`. -/
theorem tFftReal_mlleEmbedding {d n p : ℕ} [NeZero p]
    {v : Fin p → Fin d → Fin n → ℂ} (hconj : ∀ ξ j l, star (v ξ j l) = v (-ξ) j l)
    (ξ : Fin p) :
    tFftReal (mlleEmbedding v) ξ = mlleSliceFromEigvecs v ξ := by
  have hcs : IsConjSymmFreq (mlleSliceFromEigvecs v) := fun r ↦ by
    ext j l
    exact (hconj r j l).symm
  exact congrFun (tFftReal_tIfftReal_of_isConjSymmFreq hcs) ξ

/-- When `v` satisfies conjugate symmetry, rowwise orthonormality, and orthogonality to `1`,
`mlleEmbedding v` satisfies `Y * Yᵀ = I_d` and `Y * 𝟏 = 0`. -/
theorem mlleEmbedding_constraint_of_orthonormal {d n p : ℕ} [NeZero p]
    {v : Fin p → Fin d → Fin n → ℂ}
    (hconj : ∀ ξ j l, star (v ξ j l) = v (-ξ) j l)
    (horth : ∀ ξ j₁ j₂, ∑ l : Fin n, v ξ j₁ l * star (v ξ j₂ l) = if j₁ = j₂ then 1 else 0)
    (horth1 : ∀ ξ j, ∑ l : Fin n, v ξ j l = 0) :
    tMul (mlleEmbedding v) (tTranspose (mlleEmbedding v)) = tIdentity (Fin d) p ℝ ∧
      tMul (mlleEmbedding v) (onesColTensor n p) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [tMul_tTranspose_right_eq_tIdentity_iff]
    intro ξ
    rw [isUnitaryCols_iff, conjTranspose_conjTranspose, tFftReal_mlleEmbedding hconj ξ]
    ext j₁ j₂
    simpa [mlleSliceFromEigvecs, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
      using horth ξ j₁ j₂
  · rw [tMul_onesColTensor_eq_zero_iff]
    intro ξ
    rw [tFftReal_mlleEmbedding hconj ξ]
    ext j
    simpa [mlleSliceFromEigvecs, mulVec, dotProduct] using horth1 ξ j

end Papers.arxiv_2601_00729
