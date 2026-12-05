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

public import Papers.arxiv_2601_00729.TraceOptimization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Multidimensionality Reduction Methods (`arXiv:2601.00729`, Sections 4–5)

Formalization of Section 4 (`\label{sec:MPCA}`, lines 503–605) and Section 5 (`\label{sec:MONPP}`,
lines 608–672) of Mohamed El Guide, Alaa El Ichi, Khalide Jbilou, Lothar Reichel, and Hessah
Alqahtani, *A Unified Trace-Optimization Framework for Multidimensionality Reduction*
(`arXiv:2601.00729v1`, compiled `main.tex`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Multidimensional Principal Component Analysis (MPCA, Section 4, `\label{sec:MPCA}`)**:
   - Linear projection `mpcaProject` (`\eqref{proj1}`) and slice-wise action
     `tLateralSlice_mpcaProject`.
   - Sample mean lateral slice `meanLateralSlice`, centered data tensor `centeredTensor`, and
     slice-wise centering `tLateralSlice_centeredTensor`.
   - Projected variance `mpcaProjectedVariance` (`\eqref{tpca11}`), covariance tensor
     `mpcaCovarianceTensor`, and trace reformulation `mpcaProjectedVariance_eq_tFTrace`
     (`\eqref{tpca2}`).
   - Positive semidefiniteness `isTPSD_mpcaCovarianceTensor`, t-symmetry
     `isTSymmetric_mpcaCovarianceTensor`, Ky Fan upper bound `mpcaProjectedVariance_le`, and
     attainment `exists_mpcaProjectedVariance_eq`.
2. **Multidimensional Orthogonal Neighborhood Preserving Projections (MONPP, Section 5,
   `\label{sec:MONPP}`)**:
   - Neighborhood-preserving objective `monppObjective` (`\eqref{monpp1}`), scatter tensor
     `monppScatterTensor` (`\eqref{monpp4}`), and trace reformulation
     `monppObjective_eq_tFTrace` (`\eqref{monpp3}`).
   - Fourier frontal-slice factorization `tFftReal_monppScatterTensor`, quadratic-form identity and
     nonnegativity `monppScatterTensor_quadForm_eq_norm_sq` / `monppScatterTensor_quadForm_nonneg`,
     and `isTSymmetric_monppScatterTensor`, `isTPSD_monppScatterTensor`.
   - Ky Fan lower bound `monppObjective_ge` (`\eqref{mintrace}`), attainment
     `exists_monppObjective_eq`, slicewise weight assembly `monppWeightTensorOfSlices`,
     `tFftReal_monppWeightTensorOfSlices`, `tFftReal_monppScatterTensor_of_slices`, and
     `one_sub_mulVec_one_eq_zero_of_row_sum_one`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. Multidimensional Principal Component Analysis (Section 4, `\label{sec:MPCA}`) -/

/-- Linear tensor dimensionality-reduction mapping `mpcaProject V X = tMul (tTranspose V) X`
projecting `X : Fin p → Matrix (Fin m) (Fin n) ℝ` onto `d` features via
`V : Fin p → Matrix (Fin m) (Fin d) ℝ` (`\eqref{proj1}`). -/
def mpcaProject {m n d p : ℕ} (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) : Fin p → Matrix (Fin d) (Fin n) ℝ :=
  tMul (tTranspose V) X

theorem mpcaProject_def {m n d p : ℕ} (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    mpcaProject V X = tMul (tTranspose V) X := by
  rfl

@[simp, grind =]
theorem mpcaProject_apply {m n d p : ℕ} (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (k : Fin p) (i : Fin d) (j : Fin n) :
    mpcaProject V X k i j = tMul (tTranspose V) X k i j := by
  rfl

/-- Each lateral slice of `mpcaProject V X` equals `tMul (tTranspose V) (tLateralSlice X i)`. -/
theorem tLateralSlice_mpcaProject {m n d p : ℕ} (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    tLateralSlice (mpcaProject V X) i = tMul (tTranspose V) (tLateralSlice X i) :=
  (tMul_tLateralSlice (tTranspose V) X i).symm

/-- Sample mean lateral slice `meanLateralSlice X = (n : ℝ)⁻¹ • ∑ j : Fin n, tLateralSlice X j`
of a dataset `X : Fin p → Matrix (Fin m) (Fin n) ℝ` of `n` lateral slices. -/
noncomputable def meanLateralSlice {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    Fin p → Matrix (Fin m) (Fin 1) ℝ :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, tLateralSlice X j

theorem meanLateralSlice_def {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    meanLateralSlice X = (n : ℝ)⁻¹ • ∑ j : Fin n, tLateralSlice X j := by
  rfl

@[simp, grind =]
theorem meanLateralSlice_apply {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (k : Fin p) (i : Fin m) (c : Fin 1) :
    meanLateralSlice X k i c = (n : ℝ)⁻¹ * ∑ j : Fin n, X k i j := by
  simp [meanLateralSlice, Matrix.sum_apply, tLateralSlice_apply]

/-- Centered data tensor `centeredTensor X` obtained by subtracting `meanLateralSlice X` from
each lateral slice of `X`. -/
noncomputable def centeredTensor {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    Fin p → Matrix (Fin m) (Fin n) ℝ :=
  fun k ↦ Matrix.of fun i j ↦ X k i j - meanLateralSlice X k i 0

theorem centeredTensor_def {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    centeredTensor X = fun k ↦ Matrix.of fun i j ↦ X k i j - meanLateralSlice X k i 0 := by
  rfl

@[simp, grind =]
theorem centeredTensor_apply {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (k : Fin p) (i : Fin m) (j : Fin n) :
    centeredTensor X k i j = X k i j - meanLateralSlice X k i 0 := by
  rfl

/-- The `j`-th lateral slice of `centeredTensor X` is `tLateralSlice X j - meanLateralSlice X`. -/
theorem tLateralSlice_centeredTensor {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) :
    tLateralSlice (centeredTensor X) j = tLateralSlice X j - meanLateralSlice X := by
  ext k i c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rw [tLateralSlice_apply, centeredTensor_apply, Pi.sub_apply, Matrix.sub_apply,
    tLateralSlice_apply]

/-- Projected variance
`∑ i : Fin n, tFrobNorm (tMul (tTranspose V) (tLateralSlice (centeredTensor X) i)) ^ 2`
maximized by MPCA (`\eqref{tpca11}`). -/
noncomputable def mpcaProjectedVariance {m n d p : ℕ} (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, tFrobNorm (tMul (tTranspose V) (tLateralSlice (centeredTensor X) i)) ^ 2

theorem mpcaProjectedVariance_def {m n d p : ℕ} (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    mpcaProjectedVariance V X =
      ∑ i : Fin n, tFrobNorm (tMul (tTranspose V) (tLateralSlice (centeredTensor X) i)) ^ 2 := by
  rfl

@[simp, grind =]
theorem mpcaProjectedVariance_apply {m n d p : ℕ} (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    mpcaProjectedVariance V X =
      ∑ i : Fin n, tFrobNorm (tMul (tTranspose V) (tLateralSlice (centeredTensor X) i)) ^ 2 := by
  rfl

/-- Tensor covariance `mpcaCovarianceTensor X = tMul (centeredTensor X) (tTranspose
(centeredTensor X))` (`\mathcal{A} = \overline{\mathcal{X}} * \overline{\mathcal{X}}^T`). -/
noncomputable def mpcaCovarianceTensor {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    Fin p → Matrix (Fin m) (Fin m) ℝ :=
  tMul (centeredTensor X) (tTranspose (centeredTensor X))

theorem mpcaCovarianceTensor_def {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    mpcaCovarianceTensor X = tMul (centeredTensor X) (tTranspose (centeredTensor X)) := by
  rfl

@[simp, grind =]
theorem mpcaCovarianceTensor_apply {m n p : ℕ} (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (k : Fin p) (i j : Fin m) :
    mpcaCovarianceTensor X k i j =
      tMul (centeredTensor X) (tTranspose (centeredTensor X)) k i j := by
  rfl

/-- **MPCA variance-to-trace reformulation** (`\eqref{tpca11}` = `\eqref{tpca2}`):
`mpcaProjectedVariance V X = tFTrace (tMul (tMul (tTranspose V) (mpcaCovarianceTensor X)) V)`. -/
theorem mpcaProjectedVariance_eq_tFTrace {m n d p : ℕ} [NeZero p]
    (V : Fin p → Matrix (Fin m) (Fin d) ℝ) (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    mpcaProjectedVariance V X =
      tFTrace (tMul (tMul (tTranspose V) (mpcaCovarianceTensor X)) V) := by
  let Z : Fin p → Matrix (Fin d) (Fin n) ℝ := tMul (tTranspose V) (centeredTensor X)
  have hZ_lat : ∀ i : Fin n,
      tMul (tTranspose V) (tLateralSlice (centeredTensor X) i) = tLateralSlice Z i :=
    fun i ↦ tMul_tLateralSlice (tTranspose V) (centeredTensor X) i
  calc
    mpcaProjectedVariance V X
      = ∑ i : Fin n, tFrobNormSq (tLateralSlice Z i) := by
          simp only [mpcaProjectedVariance_apply, hZ_lat, sq_tFrobNorm]
    _ = tFrobNormSq Z := (tFrobNormSq_eq_sum_tFrobNormSq_tLateralSlice Z).symm
    _ = tFTrace (tMul (tTranspose Z) Z) :=
          (tFTrace_tTranspose_tMul_self_eq_tFrobNormSq Z).symm
    _ = tFTrace
          (tMul (tMul (tTranspose (centeredTensor X)) V)
            (tMul (tTranspose V) (centeredTensor X))) := by
          simp only [Z, tTranspose_tMul, tTranspose_tTranspose]
    _ = tFTrace
          (tMul (tMul (tTranspose V) (centeredTensor X))
            (tMul (tTranspose (centeredTensor X)) V)) :=
          tFTrace_tMul_comm _ _
    _ = tFTrace (tMul (tMul (tTranspose V) (mpcaCovarianceTensor X)) V) := by
          simp only [mpcaCovarianceTensor_def, tMul_assoc]

/-- The MPCA covariance tensor `mpcaCovarianceTensor X` is T-PSD (`[NeZero p]`). -/
theorem isTPSD_mpcaCovarianceTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    IsTPSD (mpcaCovarianceTensor X) := by
  simpa only [mpcaCovarianceTensor_def, tTranspose_tTranspose] using
    isTPSD_tTranspose_tMul_self (tTranspose (centeredTensor X))

/-- The MPCA covariance tensor `mpcaCovarianceTensor X` is t-symmetric (`[NeZero p]`). -/
theorem isTSymmetric_mpcaCovarianceTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    IsTSymmetric (mpcaCovarianceTensor X) :=
  (isTPSD_mpcaCovarianceTensor X).isTSymmetric

/-- **MPCA upper bound**: for any `V : Fin p → Matrix (Fin m) (Fin d) ℝ` satisfying
`tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`, `mpcaProjectedVariance V X` is bounded above by
the slice-averaged sum of the `d` largest eigenvalues of the Fourier frontal slices of
`mpcaCovarianceTensor X`. -/
theorem mpcaProjectedVariance_le {m n d p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hV : tMul (tTranspose V) V = tIdentity (Fin d) p ℝ) :
    mpcaProjectedVariance V X ≤
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mpcaCovarianceTensor X) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm j) := by
  rw [mpcaProjectedVariance_eq_tFTrace]
  exact max_tFTrace_stiefel_le_of_isTSymmetric (isTSymmetric_mpcaCovarianceTensor X) hV

/-- **MPCA attainment**: when `d ≤ m` and `[NeZero p]`, there exists
`V : Fin p → Matrix (Fin m) (Fin d) ℝ` with `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`
attaining the Ky Fan variance upper bound. -/
theorem exists_mpcaProjectedVariance_eq {m n d p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ∧
      mpcaProjectedVariance V X =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
            (isTSymmetric_iff_tFftReal_isHermitian.mp
              (isTSymmetric_mpcaCovarianceTensor X) ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm j) := by
  simpa only [mpcaProjectedVariance_eq_tFTrace] using
    exists_max_tFTrace_stiefel_of_isTSymmetric (isTSymmetric_mpcaCovarianceTensor X) hd

/-! ### 2. Multidimensional Orthogonal Neighborhood Preserving Projections (Section 5) -/

/-- MONPP reconstruction-error objective
`tFrobNorm (tMul (tMul (tTranspose V) X) (tIdentity (Fin n) p ℝ - tTranspose W)) ^ 2`
(`\eqref{monpp1}`). -/
noncomputable def monppObjective {m n d p : ℕ} [NeZero p]
    (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  tFrobNorm (tMul (tMul (tTranspose V) X) (tIdentity (Fin n) p ℝ - tTranspose W)) ^ 2

theorem monppObjective_def {m n d p : ℕ} [NeZero p]
    (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    monppObjective V X W =
      tFrobNorm (tMul (tMul (tTranspose V) X) (tIdentity (Fin n) p ℝ - tTranspose W)) ^ 2 := by
  rfl

@[simp, grind =]
theorem monppObjective_apply {m n d p : ℕ} [NeZero p]
    (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    monppObjective V X W =
      tFrobNorm (tMul (tMul (tTranspose V) X) (tIdentity (Fin n) p ℝ - tTranspose W)) ^ 2 := by
  rfl

/-- MONPP scatter tensor `ℳ = X * (I - W^T) * (I - W) * X^T` (`\eqref{monpp4}`). -/
def monppScatterTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Fin p → Matrix (Fin m) (Fin m) ℝ :=
  tMul (tMul (tMul X (tIdentity (Fin n) p ℝ - tTranspose W)) (tIdentity (Fin n) p ℝ - W))
    (tTranspose X)

theorem monppScatterTensor_def {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    monppScatterTensor X W =
      tMul (tMul (tMul X (tIdentity (Fin n) p ℝ - tTranspose W)) (tIdentity (Fin n) p ℝ - W))
        (tTranspose X) := by
  rfl

@[simp, grind =]
theorem monppScatterTensor_apply {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin p) (i j : Fin m) :
    monppScatterTensor X W k i j =
      tMul (tMul (tMul X (tIdentity (Fin n) p ℝ - tTranspose W)) (tIdentity (Fin n) p ℝ - W))
        (tTranspose X) k i j := by
  rfl

/-- **MONPP objective-to-trace reformulation** (`\eqref{monpp1}` = `\eqref{monpp3}`):
`monppObjective V X W = tFTrace (tMul (tMul (tTranspose V) (monppScatterTensor X W)) V)`. -/
theorem monppObjective_eq_tFTrace {m n d p : ℕ} [NeZero p]
    (V : Fin p → Matrix (Fin m) (Fin d) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    monppObjective V X W = tFTrace (tMul (tMul (tTranspose V) (monppScatterTensor X W)) V) := by
  let Z : Fin p → Matrix (Fin d) (Fin n) ℝ :=
    tMul (tMul (tTranspose V) X) (tIdentity (Fin n) p ℝ - tTranspose W)
  have hZt : tTranspose Z = tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose X) V) := by
    simp only [Z, tTranspose_tMul, tTranspose_sub, tTranspose_tIdentity, tTranspose_tTranspose]
  calc
    monppObjective V X W
      = tFrobNorm Z ^ 2 := by rw [monppObjective_def]
    _ = tFrobNormSq Z := sq_tFrobNorm Z
    _ = tFTrace (tMul (tTranspose Z) Z) :=
          (tFTrace_tTranspose_tMul_self_eq_tFrobNormSq Z).symm
    _ = tFTrace
          (tMul (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose X) V))
            (tMul (tMul (tTranspose V) X) (tIdentity (Fin n) p ℝ - tTranspose W))) := by
          rw [hZt]
    _ = tFTrace
          (tMul (tMul (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose X) V))
            (tMul (tTranspose V) X)) (tIdentity (Fin n) p ℝ - tTranspose W)) := by
          simp only [tMul_assoc]
    _ = tFTrace
          (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
            (tMul (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose X) V))
              (tMul (tTranspose V) X))) :=
          tFTrace_tMul_comm _ _
    _ = tFTrace
          (tMul (tMul (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
            (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose X) V)))
            (tTranspose V)) X) := by
          simp only [tMul_assoc]
    _ = tFTrace
          (tMul X
            (tMul (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
              (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose X) V)))
              (tTranspose V))) :=
          tFTrace_tMul_comm _ _
    _ = tFTrace
          (tMul (tMul X
            (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
              (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose X) V))))
            (tTranspose V)) := by
          simp only [tMul_assoc]
    _ = tFTrace
          (tMul (tTranspose V)
            (tMul X
              (tMul (tIdentity (Fin n) p ℝ - tTranspose W)
                (tMul (tIdentity (Fin n) p ℝ - W) (tMul (tTranspose X) V))))) :=
          tFTrace_tMul_comm _ _
    _ = tFTrace (tMul (tMul (tTranspose V) (monppScatterTensor X W)) V) := by
          simp only [monppScatterTensor_def, tMul_assoc]

/-- **Fourier frontal-slice factorization of the MONPP scatter tensor**:
`tFftReal (monppScatterTensor X W) ξ = X̂_ξ * (1 - Ŵ_ξᴴ) * (1 - Ŵ_ξ) * X̂_ξᴴ`. -/
theorem tFftReal_monppScatterTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin p) :
    tFftReal (monppScatterTensor X W) ξ =
      tFftReal X ξ * (1 - (tFftReal W ξ)ᴴ) * (1 - tFftReal W ξ) * (tFftReal X ξ)ᴴ := by
  simp only [monppScatterTensor_def, tFftReal_tMul, tFftReal_sub, Pi.sub_apply,
    tFftReal_tIdentity, tFftReal_tTranspose]

/-- **Quadratic-form norm identity for the MONPP Fourier slices** (`main.tex` line 652):
`star z ⬝ᵥ (M̂_ξ *ᵥ z) = (‖WithLp.toLp 2 ((1 - Ŵ_ξ) *ᵥ (X̂_ξᴴ *ᵥ z))‖ ^ 2 : ℂ)`. -/
theorem monppScatterTensor_quadForm_eq_norm_sq {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin p) (z : Fin m → ℂ) :
    star z ⬝ᵥ (tFftReal (monppScatterTensor X W) ξ *ᵥ z) =
      ((‖WithLp.toLp 2 ((1 - tFftReal W ξ) *ᵥ ((tFftReal X ξ)ᴴ *ᵥ z))‖ ^ 2 : ℝ) : ℂ) := by
  let Xhat : Matrix (Fin m) (Fin n) ℂ := tFftReal X ξ
  let What : Matrix (Fin n) (Fin n) ℂ := tFftReal W ξ
  let B : Matrix (Fin m) (Fin n) ℂ := Xhat * (1 - Whatᴴ)
  have hB_conj : Bᴴ = (1 - What) * Xhatᴴ := by
    simp only [B, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      conjTranspose_conjTranspose]
  have hM : tFftReal (monppScatterTensor X W) ξ = B * Bᴴ := by
    rw [tFftReal_monppScatterTensor]
    calc
      Xhat * (1 - Whatᴴ) * (1 - What) * Xhatᴴ
        = (Xhat * (1 - Whatᴴ)) * ((1 - What) * Xhatᴴ) := by simp only [Matrix.mul_assoc]
      _ = B * Bᴴ := by rw [← hB_conj]
  rw [hM, ← mulVec_mulVec]
  let y : Fin n → ℂ := Bᴴ *ᵥ z
  have hy_eq : y = (1 - What) *ᵥ (Xhatᴴ *ᵥ z) := by
    simp only [y, hB_conj, mulVec_mulVec]
  have hquad : star z ⬝ᵥ (B *ᵥ y) = star y ⬝ᵥ y := by
    have h2 : star z ᵥ* B = star (Bᴴ *ᵥ z) := by
      ext s
      simp only [vecMul, mulVec, dotProduct, Pi.star_apply, conjTranspose_apply, star_sum,
        star_mul', star_star]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [dotProduct_mulVec, h2]
  rw [hquad, hy_eq]
  have hinner :
      star ((1 - What) *ᵥ (Xhatᴴ *ᵥ z)) ⬝ᵥ ((1 - What) *ᵥ (Xhatᴴ *ᵥ z)) =
        inner ℂ (WithLp.toLp 2 ((1 - What) *ᵥ (Xhatᴴ *ᵥ z)))
          (WithLp.toLp 2 ((1 - What) *ᵥ (Xhatᴴ *ᵥ z))) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  norm_cast

/-- **Quadratic-form nonnegativity of the MONPP Fourier slices**: for every `ξ : Fin p` and
`z : Fin m → ℂ`, `0 ≤ RCLike.re (star z ⬝ᵥ (M̂_ξ *ᵥ z))`. -/
theorem monppScatterTensor_quadForm_nonneg {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin p) (z : Fin m → ℂ) :
    0 ≤ RCLike.re (star z ⬝ᵥ (tFftReal (monppScatterTensor X W) ξ *ᵥ z)) := by
  rw [monppScatterTensor_quadForm_eq_norm_sq]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact sq_nonneg _

/-- The MONPP scatter tensor `monppScatterTensor X W` is T-PSD (`[NeZero p]`). -/
theorem isTPSD_monppScatterTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTPSD (monppScatterTensor X W) := by
  let B : Fin p → Matrix (Fin n) (Fin m) ℝ :=
    tMul (tIdentity (Fin n) p ℝ - W) (tTranspose X)
  have hB : monppScatterTensor X W = tMul (tTranspose B) B := by
    simp only [B, monppScatterTensor_def, tTranspose_tMul, tTranspose_sub,
      tTranspose_tIdentity, tTranspose_tTranspose, tMul_assoc]
  rw [hB]
  exact isTPSD_tTranspose_tMul_self B

/-- The MONPP scatter tensor `monppScatterTensor X W` is t-symmetric (`[NeZero p]`). -/
theorem isTSymmetric_monppScatterTensor {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTSymmetric (monppScatterTensor X W) :=
  (isTPSD_monppScatterTensor X W).isTSymmetric

/-- **MONPP lower bound** (`\eqref{mintrace}`): for any `V : Fin p → Matrix (Fin m) (Fin d) ℝ`
satisfying `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`, `monppObjective V X W` is bounded below
by the slice-averaged sum of the `d` smallest eigenvalues of the Fourier frontal slices of
`monppScatterTensor X W`. -/
theorem monppObjective_ge {m n d p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hV : tMul (tTranspose V) V = tIdentity (Fin d) p ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_monppScatterTensor X W) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm j) ≤
      monppObjective V X W := by
  rw [monppObjective_eq_tFTrace]
  exact min_tFTrace_stiefel_le_of_isTSymmetric (isTSymmetric_monppScatterTensor X W) hV

/-- **MONPP attainment** (`\eqref{mintrace}`): when `d ≤ m` and `[NeZero p]`, there exists
`V : Fin p → Matrix (Fin m) (Fin d) ℝ` with `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`
attaining the Ky Fan lower bound. -/
theorem exists_monppObjective_eq {m n d p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (W : Fin p → Matrix (Fin n) (Fin n) ℝ) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ∧
      monppObjective V X W =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp
              (isTSymmetric_monppScatterTensor X W) ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm j) := by
  simpa only [monppObjective_eq_tFTrace] using
    exists_min_tFTrace_stiefel_of_isTSymmetric (isTSymmetric_monppScatterTensor X W) hd

/-- Assemble a real MONPP weight tensor `W : Fin p → Matrix (Fin n) (Fin n) ℝ` from Fourier-slice
weight matrices `What : Fin p → Matrix (Fin n) (Fin n) ℂ` via `Matrix.tIfftReal`
(`main.tex`, lines 666–671). -/
noncomputable def monppWeightTensorOfSlices {n p : ℕ} [NeZero p]
    (What : Fin p → Matrix (Fin n) (Fin n) ℂ) : Fin p → Matrix (Fin n) (Fin n) ℝ :=
  tIfftReal What

theorem monppWeightTensorOfSlices_def {n p : ℕ} [NeZero p]
    (What : Fin p → Matrix (Fin n) (Fin n) ℂ) :
    monppWeightTensorOfSlices What = tIfftReal What := by
  rfl

@[simp, grind =]
theorem monppWeightTensorOfSlices_apply {n p : ℕ} [NeZero p]
    (What : Fin p → Matrix (Fin n) (Fin n) ℂ) (k : Fin p) (l q : Fin n) :
    monppWeightTensorOfSlices What k l q = (tIfft What k l q).re := by
  rfl

/-- When Fourier-slice MONPP weights satisfy conjugate symmetry
`∀ ξ, (What ξ).map star = What (-ξ)`, `tFftReal (monppWeightTensorOfSlices What) ξ = What ξ`
(`main.tex`, lines 666–671). -/
theorem tFftReal_monppWeightTensorOfSlices {n p : ℕ} [NeZero p]
    {What : Fin p → Matrix (Fin n) (Fin n) ℂ}
    (hconj : ∀ ξ : Fin p, (What ξ).map star = What (-ξ)) (ξ : Fin p) :
    tFftReal (monppWeightTensorOfSlices What) ξ = What ξ := by
  have hcs : IsConjSymmFreq What := fun r ↦ (hconj r).symm
  exact congrFun (tFftReal_tIfftReal_of_isConjSymmFreq hcs) ξ

/-- Substituting `W = monppWeightTensorOfSlices What` with conjugate-symmetric slice weights
gives `M̂_ξ = X̂_ξ * (1 - What ξᴴ) * (1 - What ξ) * X̂_ξᴴ` (`main.tex`, lines 667–671). -/
theorem tFftReal_monppScatterTensor_of_slices {m n p : ℕ} [NeZero p]
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    {What : Fin p → Matrix (Fin n) (Fin n) ℂ}
    (hconj : ∀ ξ : Fin p, (What ξ).map star = What (-ξ)) (ξ : Fin p) :
    tFftReal (monppScatterTensor X (monppWeightTensorOfSlices What)) ξ =
      tFftReal X ξ * (1 - (What ξ)ᴴ) * (1 - What ξ) * (tFftReal X ξ)ᴴ := by
  rw [tFftReal_monppScatterTensor, tFftReal_monppWeightTensorOfSlices hconj ξ]

/-- If every row of `Wmat` sums to `1` (`∑ q, Wmat l q = 1`), then `(1 - Wmat) *ᵥ 1 = 0`
(`main.tex`, lines 666–668). -/
theorem one_sub_mulVec_one_eq_zero_of_row_sum_one {n : ℕ} (Wmat : Matrix (Fin n) (Fin n) ℂ)
    (hrow : ∀ l : Fin n, ∑ q : Fin n, Wmat l q = 1) :
    (1 - Wmat) *ᵥ (fun _ ↦ 1) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext l
  simp [mulVec, dotProduct, hrow l]

end Papers.arxiv_2601_00729
