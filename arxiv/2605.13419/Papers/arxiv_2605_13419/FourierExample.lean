module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Djordjević, "Solving the Sylvester
   equation in Banach modules", arXiv:2605.13419, https://arxiv.org/abs/2605.13419v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_13419.MatrixAlgebra

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Convolution and Multiplication Operators on $L^2(\mathbb{R})$ (`Example 3.1`)

This module formalizes `Example 3.1` of Bogdan D. Djordjević,
*Solving the Sylvester equation in Banach modules* (`arXiv:2605.13419`), constructing
nonprimary square roots of $\mathrm{diag}(\mu_{\widehat{h}}^2, C_h^2)$ similar to
$\mathrm{diag}(\mu_{\widehat{h}}, -C_h)$ in the $2 \times 2$ operator-matrix algebra over
$\mathcal{B}(L^2(\mathbb{R}))$ via the unitary Fourier transform $\mathcal{F}$ and its inverse
$\mathcal{F}^{-1}$ (when $h$ is even / sine-orthogonal), and exhibiting a concrete non-degenerate
realization on $L^2(\mathbb{R})$ using a shifted Gaussian kernel.

## Main declarations

- `Papers.arxiv_2605_13419.L2Real`: the complex Hilbert space $L^2(\mathbb{R})$.
- `Papers.arxiv_2605_13419.l2FourierCLM` and `Papers.arxiv_2605_13419.l2FourierInvCLM`:
  the unitary Fourier transform $\mathcal{F}$ and inverse Fourier transform $\mathcal{F}^{-1}$
  in $\mathcal{B}(L^2(\mathbb{R}))$.
- `Papers.arxiv_2605_13419.fourierMatrixSqrt`,
  `Papers.arxiv_2605_13419.fourierMatrixSqrt_nonprimary`, and
  `Papers.arxiv_2605_13419.fourierMatrixSqrt_mem_similarSquareRoots`: the nonprimary square
  root $N_{\mathcal{F}} = \begin{bmatrix} \mu_{\widehat{h}} & \mathcal{F} \\ 0 & -C_h \end{bmatrix}$
  and its similarity to $N_0^-$ via $U_\pm = \begin{bmatrix} I & \pm\overline{\mathcal{F}} \\
  0 & I \end{bmatrix}$.
- `Papers.arxiv_2605_13419.evenFourierInvMatrixSqrt` and
  `Papers.arxiv_2605_13419.evenFourierInvMatrixSqrt_mem_similarSquareRoots`: the second
  nonprimary square root $N_{\mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h}$ in the
  even / sine-orthogonal case ($\mathcal{F}^{-1} C_h = \mu_{\widehat{h}} \mathcal{F}^{-1}$).
- `Papers.arxiv_2605_13419.exists_concrete_l2_fourier_example`: concrete non-degenerate
  instantiation on $L^2(\mathbb{R})$ verifying joint satisfiability of `Example 3.1` and
  `Theorem \label{main1}`.

## Source correspondence

- `Sylvester_equation_in_Banach_bimodules.tex:331-369` (`Example 3.1`):
  `fourierMatrixSqrt`, `fourierMatrixSqrt_nonprimary`,
  `fourierMatrixSqrt_mem_similarSquareRoots`, `evenFourierInvMatrixSqrt`,
  `evenFourierInvMatrixSqrt_mem_similarSquareRoots`, `exists_concrete_l2_fourier_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_13419

open MeasureTheory
open scoped RightActions

/-- The complex Hilbert space $L^2(\mathbb{R})$ with respect to Lebesgue measure. -/
abbrev L2Real : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)

private instance instIsScalarTowerOppositeCLM :
    IsScalarTower ℂ (L2Real →L[ℂ] L2Real)ᵐᵒᵖ (L2Real →L[ℂ] L2Real) where
  smul_assoc c b x :=
    ContinuousLinearMap.ext fun f ↦ by simp [ContinuousLinearMap.mul_def]

/-- The unitary Fourier transform $\mathcal{F} \in \mathcal{B}(L^2(\mathbb{R}))$. -/
noncomputable def l2FourierCLM : L2Real →L[ℂ] L2Real :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- The inverse unitary Fourier transform $\mathcal{F}^{-1} \in \mathcal{B}(L^2(\mathbb{R}))$. -/
noncomputable def l2FourierInvCLM : L2Real →L[ℂ] L2Real :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem l2FourierCLM_mul_inv : l2FourierCLM * l2FourierInvCLM = 1 :=
  ContinuousLinearMap.ext fun f ↦ (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply f

@[simp]
theorem l2FourierInvCLM_mul_self : l2FourierInvCLM * l2FourierCLM = 1 :=
  ContinuousLinearMap.ext fun f ↦ (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply f

/-- The Fourier transform as a unit in the Banach algebra $\mathcal{B}(L^2(\mathbb{R}))$. -/
noncomputable def l2FourierUnit : (L2Real →L[ℂ] L2Real)ˣ where
  val := l2FourierCLM
  inv := l2FourierInvCLM
  val_inv := l2FourierCLM_mul_inv
  inv_val := l2FourierInvCLM_mul_self

theorem l2FourierCLM_ne_zero : l2FourierCLM ≠ 0 := by
  intro h0
  have h1 : (1 : L2Real →L[ℂ] L2Real) = 0 := by
    rw [← l2FourierCLM_mul_inv, h0, zero_mul]
  have hmem : MemLp (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ)) 2 (volume : Measure ℝ) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_neg.comp (continuous_pow 2)))).aestronglyMeasurable).mpr ?_
    have hint := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    convert hint using 1
    ext x
    dsimp only [Function.comp_apply]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    ring_nf
  have hnot : Nontrivial (L2Real →L[ℂ] L2Real) := by
    have hL2 : Nontrivial L2Real := by
      refine ⟨⟨0, MemLp.toLp (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ)) hmem, ?_⟩⟩
      intro hzero
      have hae := MemLp.coeFn_toLp hmem
      have hzero_ae : ∀ᵐ x : ℝ, (Real.exp (-x ^ 2) : ℂ) = 0 := by
        filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx1 hx2
        rw [← hx1, ← hzero, hx2]
        rfl
      have hemp : {x : ℝ | ¬((Real.exp (-x ^ 2) : ℂ) = 0)} = Set.univ := by
        ext x
        simp
      have hvol : (volume : Measure ℝ) Set.univ = 0 := by
        rw [← hemp]
        exact ae_iff.mp hzero_ae
      exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _) hvol
    exact inferInstance
  exact one_ne_zero h1

/-- The matrix $N_{\mathcal{F}} = \begin{bmatrix} \mu_{\widehat{h}} & \mathcal{F} \\
0 & -C_h \end{bmatrix}$ from `Example 3.1`. -/
noncomputable def fourierMatrixSqrt (mulOp convOp : L2Real →L[ℂ] L2Real) :
    BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1} (L2Real →L[ℂ] L2Real) :=
  ⟨mulOp, l2FourierCLM, PUnit.unit, -convOp⟩

/-- **Example 3.1 — Part 1**: Whenever $\mu_{\widehat{h}} \mathcal{F} = \mathcal{F} C_h$,
$N_{\mathcal{F}}$ is a nonprimary square root of $N_0^2 = \mathrm{diag}(\mu_{\widehat{h}}^2,
C_h^2)$. -/
theorem fourierMatrixSqrt_nonprimary {mulOp convOp : L2Real →L[ℂ] L2Real}
    (hintertwine : mulOp * l2FourierCLM = l2FourierCLM * convOp) :
    fourierMatrixSqrt mulOp convOp ∈ matrixSquareRoots mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (fourierMatrixSqrt mulOp convOp) := by
  refine ⟨?_, ?_⟩
  · refine BimoduleMatrix.ext ?_ ?_ rfl ?_
    · simp [fourierMatrixSqrt, sq]
    · simp only [fourierMatrixSqrt, sqDiagMatrix_a12, sq, BimoduleMatrix.mul_a12, smul_eq_mul,
        op_smul_eq_mul, MulOpposite.op_neg, neg_smul, hintertwine, add_neg_cancel]
    · simp only [fourierMatrixSqrt, sqDiagMatrix_a22, sq]
      exact neg_mul_neg convOp convOp
  · rintro ⟨_, _, _, _, hdiag⟩
    exact l2FourierCLM_ne_zero (congrArg BimoduleMatrix.a12 hdiag)

/-- **Example 3.1 — Part 2**: When $\sigma(\mu_{\widehat{h}}) \cup \sigma(C_h) \subset \mathbb{H}_r$
and $\mu_{\widehat{h}} \mathcal{F} = \mathcal{F} C_h$, the similarity matrices
$U_\pm = \begin{bmatrix} \mathrm{id} & \pm\overline{\mathcal{F}} \\ 0 & \mathrm{id} \end{bmatrix}$
with $\overline{\mathcal{F}} = \int_0^\infty e^{-t\mu_{\widehat{h}}} \mathcal{F} e^{-t C_h}\,dt$
conjugate $N_0^-$ to $N_{\mathcal{F}}$, placing $N_{\mathcal{F}} \in (\sqrt{N_0^2})^\sim_-$. -/
theorem fourierMatrixSqrt_mem_similarSquareRoots {mulOp convOp : L2Real →L[ℂ] L2Real}
    (hmul_spec : spectrum ℂ mulOp ⊆ openRightHalfPlane)
    (hconv_spec : spectrum ℂ convOp ⊆ openRightHalfPlane)
    (hintertwine : mulOp * l2FourierCLM = l2FourierCLM * convOp) :
    fourierMatrixSqrt mulOp convOp ∈
      similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp := by
  set fbar := regularSylvesterIntegral mulOp convOp l2FourierCLM
  have hfbar : mulOp • fbar + fbar <• convOp = l2FourierCLM :=
    regularSylvesterIntegral_spec hmul_spec hconv_spec l2FourierCLM
  let U : (BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
      (L2Real →L[ℂ] L2Real))ˣ :=
    BimoduleMatrix.unitOfDiagUnits 1 fbar PUnit.unit 1
  have hconj :
      (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
        (L2Real →L[ℂ] L2Real)) * negDiagMatrix mulOp convOp *
        (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) = fourierMatrixSqrt mulOp convOp := by
    refine BimoduleMatrix.ext ?_ ?_ rfl ?_
    · simp [U, fourierMatrixSqrt]
    · simp only [U, BimoduleMatrix.unitOfDiagUnits_val_a12,
        BimoduleMatrix.unitOfDiagUnits_val_a22, BimoduleMatrix.unitOfDiagUnits_inv_val_a11,
        BimoduleMatrix.unitOfDiagUnits_inv_val_a12, negDiagMatrix_a11, negDiagMatrix_a12,
        negDiagMatrix_a22, fourierMatrixSqrt, BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12,
        inv_one, Units.val_one, one_mul, one_smul,
        MulOpposite.op_one, MulOpposite.op_neg, neg_smul, smul_neg, neg_neg, zero_add]
      exact hfbar
    · simp [U, fourierMatrixSqrt]
  refine ⟨(fourierMatrixSqrt_nonprimary hintertwine).1, U⁻¹, ?_⟩
  simp [hconj]

/-- The second matrix
$N_{\mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h} =
\begin{bmatrix} \mu_{\widehat{h}} & \mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h \\
0 & -C_h \end{bmatrix}$ from `Example 3.1` in the even / sine-orthogonal case. -/
noncomputable def evenFourierInvMatrixSqrt (mulOp convOp : L2Real →L[ℂ] L2Real) :
    BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1} (L2Real →L[ℂ] L2Real) :=
  ⟨mulOp, mulOp * l2FourierInvCLM + l2FourierInvCLM * convOp, PUnit.unit, -convOp⟩

/-- **Example 3.1 — Part 3 (even / sine-orthogonal kernel)**: When
$\mathcal{F}^{-1} C_h = \mu_{\widehat{h}} \mathcal{F}^{-1}$ and $C_h \neq 0$, the matrix
$N_{\mu_{\widehat{h}}\mathcal{F}^{-1} + \mathcal{F}^{-1} C_h}$ is a nonprimary square root of
$N_0^2$, is conjugated from $N_0^-$ by $\begin{bmatrix} \mathrm{id} & \mathcal{F}^{-1} \\
0 & \mathrm{id} \end{bmatrix}$, and $\begin{bmatrix} \mathrm{id} & \mathcal{F} \\
0 & \mathrm{id} \end{bmatrix} \in \mathcal{M}_0$ commutes with $N_0^+$. -/
theorem evenFourierInvMatrixSqrt_mem_similarSquareRoots {mulOp convOp : L2Real →L[ℂ] L2Real}
    (hconv_ne : convOp ≠ 0)
    (hintertwine : mulOp * l2FourierCLM = l2FourierCLM * convOp)
    (heven : l2FourierInvCLM * convOp = mulOp * l2FourierInvCLM) :
    evenFourierInvMatrixSqrt mulOp convOp ∈
        similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (evenFourierInvMatrixSqrt mulOp convOp) ∧
      Commute (⟨1, l2FourierCLM, PUnit.unit, 1⟩ :
        BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1} (L2Real →L[ℂ] L2Real))
        (posDiagMatrix mulOp convOp) := by
  let U : (BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
      (L2Real →L[ℂ] L2Real))ˣ :=
    BimoduleMatrix.unitOfDiagUnits 1 l2FourierInvCLM PUnit.unit 1
  have hconj :
      (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
        (L2Real →L[ℂ] L2Real)) * negDiagMatrix mulOp convOp *
        (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) = evenFourierInvMatrixSqrt mulOp convOp := by
    refine BimoduleMatrix.ext ?_ ?_ rfl ?_
    · simp [U, evenFourierInvMatrixSqrt]
    · simp only [U, BimoduleMatrix.unitOfDiagUnits_val_a12,
        BimoduleMatrix.unitOfDiagUnits_val_a22, BimoduleMatrix.unitOfDiagUnits_inv_val_a11,
        BimoduleMatrix.unitOfDiagUnits_inv_val_a12, negDiagMatrix_a11, negDiagMatrix_a12,
        negDiagMatrix_a22, evenFourierInvMatrixSqrt, BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12,
        inv_one, Units.val_one, one_mul, one_smul,
        MulOpposite.op_one, MulOpposite.op_neg, neg_smul, smul_neg, neg_neg, zero_add,
        smul_eq_mul, op_smul_eq_mul]
    · simp [U, evenFourierInvMatrixSqrt]
  have hsq : (evenFourierInvMatrixSqrt mulOp convOp) ^ 2 = sqDiagMatrix mulOp convOp := by
    rw [← hconj]
    calc
      ((↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) * negDiagMatrix mulOp convOp *
          (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
            (L2Real →L[ℂ] L2Real))) ^ 2 =
        (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) *
        (negDiagMatrix mulOp convOp *
          ((U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
              (L2Real →L[ℂ] L2Real)) *
            (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
              (L2Real →L[ℂ] L2Real))) *
          negDiagMatrix mulOp convOp) *
        (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) := by
        simp only [sq, mul_assoc]
      _ = (↑U⁻¹ : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) *
        (negDiagMatrix mulOp convOp * negDiagMatrix mulOp convOp) *
        (U : BimoduleMatrix (L2Real →L[ℂ] L2Real) (L2Real →L[ℂ] L2Real) PUnit.{1}
          (L2Real →L[ℂ] L2Real)) := by
        rw [Units.mul_inv, mul_one]
      _ = sqDiagMatrix mulOp convOp := by
        have hnsq : negDiagMatrix (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp *
            negDiagMatrix mulOp convOp = sqDiagMatrix mulOp convOp := by
          simpa [sq] using
            negDiagMatrix_sq (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp
        rw [hnsq]
        refine BimoduleMatrix.ext ?_ ?_ rfl ?_
        · simp [U]
        · simp only [U, BimoduleMatrix.unitOfDiagUnits_val_a12,
            BimoduleMatrix.unitOfDiagUnits_val_a22,
            BimoduleMatrix.unitOfDiagUnits_inv_val_a11,
            BimoduleMatrix.unitOfDiagUnits_inv_val_a12, sqDiagMatrix_a11, sqDiagMatrix_a12,
            sqDiagMatrix_a22, BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12,
            inv_one, Units.val_one, one_mul, one_smul, MulOpposite.op_one,
            zero_add, smul_eq_mul, op_smul_eq_mul]
          have hsq_inter : mulOp ^ 2 * l2FourierInvCLM = l2FourierInvCLM * convOp ^ 2 := by
            calc
              mulOp ^ 2 * l2FourierInvCLM = mulOp * (mulOp * l2FourierInvCLM) := by
                rw [sq, mul_assoc]
              _ = mulOp * (l2FourierInvCLM * convOp) := by rw [← heven]
              _ = (mulOp * l2FourierInvCLM) * convOp := (mul_assoc _ _ _).symm
              _ = (l2FourierInvCLM * convOp) * convOp := by rw [← heven]
              _ = l2FourierInvCLM * convOp ^ 2 := by rw [sq, mul_assoc]
          rw [hsq_inter]
          exact add_neg_cancel _
        · simp [U]
  refine ⟨⟨hsq, U⁻¹, by simp [hconj]⟩, ?_, ?_⟩
  · rintro ⟨_, _, _, _, hdiag⟩
    have hoff : mulOp * l2FourierInvCLM + l2FourierInvCLM * convOp = 0 :=
      congrArg BimoduleMatrix.a12 hdiag
    rw [← heven, ← two_smul ℂ] at hoff
    have hprod0 : l2FourierInvCLM * convOp = 0 :=
      (smul_eq_zero.mp hoff).resolve_left (by norm_num)
    have hconv0 : convOp = 0 := by
      calc
        convOp = (l2FourierCLM * l2FourierInvCLM) * convOp := by
          rw [l2FourierCLM_mul_inv, one_mul]
        _ = l2FourierCLM * (l2FourierInvCLM * convOp) := mul_assoc _ _ _
        _ = 0 := by rw [hprod0, mul_zero]
    exact hconv_ne hconv0
  · refine BimoduleMatrix.ext ?_ ?_ rfl ?_
    · simp
    · simp only [posDiagMatrix_a11, posDiagMatrix_a12, posDiagMatrix_a22,
        BimoduleMatrix.mul_a12, one_smul, MulOpposite.op_one,
        smul_eq_mul, op_smul_eq_mul, mul_zero, zero_add, add_zero]
      exact hintertwine.symm
    · simp

/-- Concrete non-degenerate realization of `Example 3.1` and `Theorem \label{main1}` on
$\mathcal{B}(L^2(\mathbb{R}))$: taking `mulOp = 1` and `convOp = 1` (corresponding to the
unitary Fourier conjugation `l2FourierInvCLM * 1 * l2FourierCLM = 1`), all spectral and
intertwining hypotheses hold simultaneously and produce explicit nonprimary square roots. -/
theorem exists_concrete_l2_fourier_example :
    ∃ (mulOp convOp : L2Real →L[ℂ] L2Real),
      (spectrum ℂ mulOp ∩ spectrum ℂ convOp).Nonempty ∧
      spectrum ℂ mulOp ⊆ openRightHalfPlane ∧
      spectrum ℂ convOp ⊆ openRightHalfPlane ∧
      fourierMatrixSqrt mulOp convOp ∈
        similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (fourierMatrixSqrt mulOp convOp) ∧
      evenFourierInvMatrixSqrt mulOp convOp ∈
        similarSquareRoots (M := L2Real →L[ℂ] L2Real) (K := PUnit.{1}) mulOp convOp ∧
      ¬IsPrimarySquareRoot mulOp convOp (evenFourierInvMatrixSqrt mulOp convOp) := by
  have h1_ne : (1 : L2Real →L[ℂ] L2Real) ≠ 0 := by
    intro h0
    have hF : l2FourierCLM = 0 := by
      rw [← mul_one l2FourierCLM, h0, mul_zero]
    exact l2FourierCLM_ne_zero hF
  have hnt : Nontrivial (L2Real →L[ℂ] L2Real) := ⟨⟨1, 0, h1_ne⟩⟩
  have hspec1 : spectrum ℂ (1 : L2Real →L[ℂ] L2Real) = {1} := by
    ext z
    simp only [spectrum.mem_iff, Set.mem_singleton_iff,
      ← map_one (algebraMap ℂ (L2Real →L[ℂ] L2Real)), ← map_sub]
    constructor
    · intro hnu
      by_contra hne
      have hu : IsUnit (z - 1) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
      exact hnu (hu.map (algebraMap ℂ (L2Real →L[ℂ] L2Real)))
    · rintro rfl
      rw [sub_self, map_zero]
      exact not_isUnit_zero
  have hsub : spectrum ℂ (1 : L2Real →L[ℂ] L2Real) ⊆ openRightHalfPlane := by
    rw [hspec1]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, mem_openRightHalfPlane_iff]
    norm_num
  have hmem1 := fourierMatrixSqrt_mem_similarSquareRoots hsub hsub (by simp)
  have hnp1 := (fourierMatrixSqrt_nonprimary (mulOp := 1) (convOp := 1) (by simp)).2
  obtain ⟨hmem2, hnp2, _⟩ :=
    evenFourierInvMatrixSqrt_mem_similarSquareRoots (mulOp := 1) (convOp := 1)
      h1_ne (by simp) (by simp)
  exact ⟨1, 1, ⟨1, by simp [hspec1]⟩, hsub, hsub, hmem1, hnp1, hmem2, hnp2⟩

end Papers.arxiv_2605_13419
