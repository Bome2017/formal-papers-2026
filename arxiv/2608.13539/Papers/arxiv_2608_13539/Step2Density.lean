module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "HRT
   counterexamples with exponential tails", arXiv:2608.13539, https://arxiv.org/abs/2608.13539.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13539.ZakTransformBase
public import Papers.arxiv_2608_13539.Step3Scalar

/-!
# Step 2 (Part 1): Density of Finite Mode Combinations (`arXiv:2608.13539`)

Formalization of Section 3.2.1 of *HRT counterexamples with exponential
tails* (`arXiv:2608.13539`):

* `vectorZakModeDualC`: the holomorphic Frobenius dual mode
  `L_{p,q}(z̄)^* = exp(-π i (q z₀ - p z₁ + p q)) X^q Z^p` on `ℂ²`, together with its
  differentiability and Pauli quasi-periodicity.
* `trace_vectorZakModeDualC_mul_vectorZakModeC` and `matrix_eq_sum_vectorZakModeC`: Frobenius trace
  orthogonality and pointwise `2 × 2` matrix decomposition in the basis `{L_{p,q}(z)}_{p,q∈{0,1}}`.
* `vectorZakModeCoeff`, `fourierPartialSum2D`, `tendstoUniformlyOn_fourierPartialSum2D`, and
  `tendsto_stripNorm_sub_fourierPartialSum2D`: holomorphicity and `ℤ²`-periodicity of the Frobenius
  coefficient functions `c_{p,q}` together with uniform convergence of symmetric Fourier partial
  sums on substrips `Ω_{ρ'}`.
* `exists_finite_mode_approx_of_holoExt` and `prop_density`: approximation of any strip-holomorphic
  vector-Zak multiplier in `‖·‖_{ρ'}` by a finite linear combination of half-lattice modes
  `L_{m,n}`.

## Source correspondence

From `hrt_exp.tex` (`arXiv:2608.13539`, Section 3.2.1):
* Section 3.2.1: `vectorZakModeDualC`, `matrix_eq_sum_vectorZakModeC`,
  `exists_finite_mode_approx_of_holoExt`, `prop_density`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_13539

/-! ### Holomorphic Frobenius Dual Modes -/

/-- Holomorphic Frobenius dual mode
`L_{p,q}(z̄)^* = exp(-π i (q z₀ - p z₁ + p q)) X^q Z^p` on `ℂ²`. -/
def vectorZakModeDualC (p q : ℤ) (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (-(Real.pi * Complex.I *
      ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ)))) •
    (pauliXPow q * pauliZPow p)

theorem vectorZakModeDualC_def (p q : ℤ) (z : Fin 2 → ℂ) :
    vectorZakModeDualC p q z =
      Complex.exp (-(Real.pi * Complex.I *
          ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ)))) •
        (pauliXPow q * pauliZPow p) := by
  rfl

@[simp, grind =]
theorem vectorZakModeDualC_apply (p q : ℤ) (z : Fin 2 → ℂ) (i j : Fin 2) :
    vectorZakModeDualC p q z i j =
      Complex.exp (-(Real.pi * Complex.I *
          ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ)))) *
        (pauliXPow q * pauliZPow p) i j := by
  rfl

theorem vectorZakModeDualC_eq_conjTranspose_vectorZakModeC (p q : ℤ) (z : Fin 2 → ℂ) :
    vectorZakModeDualC p q z = (vectorZakModeC p q (star z))ᴴ := by
  rw [vectorZakModeDualC_def, vectorZakModeC_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, pauliXPow_conjTranspose, pauliZPow_conjTranspose]
  congr 1
  change Complex.exp _ = starRingEnd ℂ (Complex.exp _)
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    Pi.star_apply, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

theorem differentiable_vectorZakModeDualC (p q : ℤ) :
    Differentiable ℂ (vectorZakModeDualC p q) := by
  have hfn : vectorZakModeDualC p q = fun z : Fin 2 → ℂ ↦
      Complex.exp (-(Real.pi * Complex.I *
          ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ)))) •
        (pauliXPow q * pauliZPow p) := funext (vectorZakModeDualC_def p q)
  rw [hfn]
  exact ((Differentiable.cexp ((differentiable_const _).mul
    ((((differentiable_const _).mul (differentiable_apply 0)).sub
      ((differentiable_const _).mul (differentiable_apply 1))).add
        (differentiable_const _))).neg)).smul (differentiable_const _)

private lemma pauliZ_mul_pauliXPow_mul_pauliZPow_mul_pauliZ (p q : ℤ) :
    pauliZ * (pauliXPow q * pauliZPow p) * pauliZ =
      (-1 : ℂ) ^ q • (pauliXPow q * pauliZPow p) := by
  have hcomm : pauliZPow p * pauliZ = pauliZ * pauliZPow p := by
    rw [← pauliZPow_one, ← pauliZPow_add, add_comm, pauliZPow_add]
  calc pauliZ * (pauliXPow q * pauliZPow p) * pauliZ
      = (pauliZ * pauliXPow q) * (pauliZPow p * pauliZ) := by simp only [Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ q • (pauliXPow q * pauliZ)) * (pauliZ * pauliZPow p) := by
          rw [pauliZ_mul_pauliXPow, hcomm]
    _ = (-1 : ℂ) ^ q • (pauliXPow q * (pauliZ * pauliZ) * pauliZPow p) := by
          simp only [Algebra.smul_mul_assoc, Matrix.mul_assoc]
    _ = (-1 : ℂ) ^ q • (pauliXPow q * pauliZPow p) := by simp

private lemma pauliX_mul_pauliXPow_mul_pauliZPow_mul_pauliX (p q : ℤ) :
    pauliX * (pauliXPow q * pauliZPow p) * pauliX =
      (-1 : ℂ) ^ p • (pauliXPow q * pauliZPow p) := by
  have hcomm : pauliX * pauliXPow q = pauliXPow q * pauliX := by
    rw [← pauliXPow_one, ← pauliXPow_add, add_comm, pauliXPow_add]
  calc pauliX * (pauliXPow q * pauliZPow p) * pauliX
      = (pauliX * pauliXPow q) * pauliZPow p * pauliX := by simp only [Matrix.mul_assoc]
    _ = pauliXPow q * (pauliX * pauliZPow p) * pauliX := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = pauliXPow q * ((-1 : ℂ) ^ p • (pauliZPow p * pauliX)) * pauliX := by
          rw [pauliX_mul_pauliZPow]
    _ = (-1 : ℂ) ^ p • (pauliXPow q * pauliZPow p * (pauliX * pauliX)) := by
          simp [Matrix.mul_assoc]
    _ = (-1 : ℂ) ^ p • (pauliXPow q * pauliZPow p) := by simp

theorem vectorZakModeDualC_add_single_zero (p q : ℤ) (z : Fin 2 → ℂ) :
    vectorZakModeDualC p q (z + Pi.single 0 1) = pauliZ * vectorZakModeDualC p q z * pauliZ := by
  simp only [vectorZakModeDualC_def, Pi.add_apply, Pi.single_eq_same]
  have hneg : ((-1 : ℂ) ^ (-q)) = (-1 : ℂ) ^ q := by
    rw [zpow_neg]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
    norm_num
  rw [show (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) 1 = 0 by simp, add_zero,
    show -(Real.pi * Complex.I * ((q : ℂ) * (z 0 + 1) - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ))) =
      -(Real.pi * Complex.I * ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ))) +
        ((-q : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, hneg, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, pauliZ_mul_pauliXPow_mul_pauliZPow_mul_pauliZ, smul_smul, mul_comm]

theorem vectorZakModeDualC_add_single_one (p q : ℤ) (z : Fin 2 → ℂ) :
    vectorZakModeDualC p q (z + Pi.single 1 1) = pauliX * vectorZakModeDualC p q z * pauliX := by
  simp only [vectorZakModeDualC_def, Pi.add_apply, Pi.single_eq_same]
  rw [show (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) 0 = 0 by simp, add_zero,
    show -(Real.pi * Complex.I * ((q : ℂ) * z 0 - (p : ℂ) * (z 1 + 1) + ((p * q : ℤ) : ℂ))) =
      -(Real.pi * Complex.I * ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ))) +
        (p : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, pauliX_mul_pauliXPow_mul_pauliZPow_mul_pauliX, smul_smul, mul_comm]

/-! ### Frobenius Trace Orthogonality and Basis Decomposition -/

theorem trace_vectorZakModeDualC_mul_vectorZakModeC (p q p' q' : Fin 2) (z : Fin 2 → ℂ) :
    (vectorZakModeDualC (p : ℤ) (q : ℤ) z * vectorZakModeC (p' : ℤ) (q' : ℤ) z).trace =
      if p = p' ∧ q = q' then 2 else 0 := by
  rw [vectorZakModeDualC_def, vectorZakModeC_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, Matrix.trace_smul, smul_eq_mul]
  fin_cases p <;> fin_cases q <;> fin_cases p' <;> fin_cases q'
  all_goals
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_true, and_false, ↓reduceIte]
  · rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def]
    norm_num
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliX_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply,
      pauliX_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliX_apply]
  · rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliX_apply]
    norm_num
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply,
      pauliX_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply,
      pauliX_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply,
      pauliX_apply]
  · rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply]
    norm_num
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply,
      pauliX_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply,
      pauliX_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply,
      pauliX_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply,
      pauliX_apply]
  · rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZPow_def, pauliXPow_def, pauliZ_apply,
      pauliX_apply]
    norm_num

theorem matrix_eq_sum_vectorZakModeC (z : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ∑ p : Fin 2, ∑ q : Fin 2,
      ((1 / 2 : ℂ) * (vectorZakModeDualC (p : ℤ) (q : ℤ) z * A).trace) •
        vectorZakModeC (p : ℤ) (q : ℤ) z := by
  have hterm : ∀ p q : ℤ,
      ((1 / 2 : ℂ) * (vectorZakModeDualC p q z * A).trace) • vectorZakModeC p q z =
        ((1 / 2 : ℂ) * ((pauliXPow q * pauliZPow p) * A).trace) •
          (pauliZPow p * pauliXPow q) := by
    intro p q
    rw [vectorZakModeDualC_def, vectorZakModeC_def, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, smul_smul]
    congr 1
    calc (1 / 2 : ℂ) * (Complex.exp (-(Real.pi * Complex.I *
              ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ)))) *
            ((pauliXPow q * pauliZPow p) * A).trace) *
          Complex.exp (Real.pi * Complex.I *
              ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ)))
        = (Complex.exp (-(Real.pi * Complex.I *
              ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ)))) *
            Complex.exp (Real.pi * Complex.I *
              ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ)))) *
            ((1 / 2 : ℂ) * ((pauliXPow q * pauliZPow p) * A).trace) := by ring
      _ = (1 / 2 : ℂ) * ((pauliXPow q * pauliZPow p) * A).trace := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  simp_rw [hterm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      pauliZPow_def, pauliXPow_def, pauliZ_apply, pauliX_apply] <;> ring

/-! ### Frobenius Coefficient Functions and 2D Fourier Partial Sums -/

private lemma norm_matrix_entry_le_l2_opNorm (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ‖A i j‖ ≤ ‖A‖ := by
  let ej : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej_norm : ‖ej‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    fin_cases j <;> simp [ej]
  have hcomp : A i j = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A ej) i := by
    rw [Matrix.toEuclideanCLM_toLp]
    simp [Matrix.mulVec_single]
  rw [hcomp]
  calc ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A ej) i‖
      ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A ej‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ * ‖ej‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖A‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hej_norm, mul_one]

private def traceCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := Matrix.trace_smul }
    2
    (fun A ↦ by
      change ‖Matrix.trace A‖ ≤ 2 * ‖A‖
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      calc ‖A 0 0 + A 1 1‖ ≤ ‖A 0 0‖ + ‖A 1 1‖ := norm_add_le _ _
        _ ≤ ‖A‖ + ‖A‖ := add_le_add (norm_matrix_entry_le_l2_opNorm A 0 0)
            (norm_matrix_entry_le_l2_opNorm A 1 1)
        _ = 2 * ‖A‖ := by ring)

/-- The `(p, q)`-th Frobenius basis coefficient function
`c_{p,q}(z) = (1/2) tr(L_{p,q}(z̄)^* M̃(z))` of a matrix-valued map `Mtilde`. -/
def vectorZakModeCoeff (Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (p q : ℤ)
    (z : Fin 2 → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (vectorZakModeDualC p q z * Mtilde z).trace

theorem vectorZakModeCoeff_def (Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (p q : ℤ)
    (z : Fin 2 → ℂ) :
    vectorZakModeCoeff Mtilde p q z =
      (1 / 2 : ℂ) * (vectorZakModeDualC p q z * Mtilde z).trace := by
  rfl

theorem differentiableOn_vectorZakModeCoeff {ρ : ℝ}
    {Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hdiff : DifferentiableOn ℂ Mtilde (omegaStrip ρ)) (p q : ℤ) :
    DifferentiableOn ℂ (vectorZakModeCoeff Mtilde p q) (omegaStrip ρ) := by
  have hfn : vectorZakModeCoeff Mtilde p q = fun z ↦
      (1 / 2 : ℂ) * traceCLM (vectorZakModeDualC p q z * Mtilde z) :=
    funext fun z ↦ by simp [vectorZakModeCoeff_def, traceCLM]
  rw [hfn]
  exact (differentiableOn_const _).mul
    (traceCLM.differentiable.comp_differentiableOn
      ((differentiable_vectorZakModeDualC p q).differentiableOn.mul hdiff))

private lemma trace_pauliZ_conj_mul (D M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((pauliZ * D * pauliZ) * (pauliZ * M * pauliZ)).trace = (D * M).trace := by
  calc ((pauliZ * D * pauliZ) * (pauliZ * M * pauliZ)).trace
      = (pauliZ * (D * (pauliZ * pauliZ) * M) * pauliZ).trace := by simp only [Matrix.mul_assoc]
    _ = (pauliZ * (D * M) * pauliZ).trace := by rw [pauliZ_mul_self, Matrix.mul_one]
    _ = (pauliZ * pauliZ * (D * M)).trace := by rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    _ = (D * M).trace := by rw [pauliZ_mul_self, Matrix.one_mul]

private lemma trace_pauliX_conj_mul (D M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((pauliX * D * pauliX) * (pauliX * M * pauliX)).trace = (D * M).trace := by
  calc ((pauliX * D * pauliX) * (pauliX * M * pauliX)).trace
      = (pauliX * (D * (pauliX * pauliX) * M) * pauliX).trace := by simp only [Matrix.mul_assoc]
    _ = (pauliX * (D * M) * pauliX).trace := by rw [pauliX_mul_self, Matrix.mul_one]
    _ = (pauliX * pauliX * (D * M)).trace := by rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    _ = (D * M).trace := by rw [pauliX_mul_self, Matrix.one_mul]

theorem vectorZakModeCoeff_add_single_zero {ρ : ℝ}
    {Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hqp1 : ∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 0 1) = pauliZ * Mtilde z * pauliZ)
    (p q : ℤ) {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) :
    vectorZakModeCoeff Mtilde p q (z + Pi.single 0 1) = vectorZakModeCoeff Mtilde p q z := by
  rw [vectorZakModeCoeff_def, vectorZakModeCoeff_def, vectorZakModeDualC_add_single_zero,
    hqp1 z hz, trace_pauliZ_conj_mul]

theorem vectorZakModeCoeff_add_single_one {ρ : ℝ}
    {Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hqp2 : ∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 1 1) = pauliX * Mtilde z * pauliX)
    (p q : ℤ) {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) :
    vectorZakModeCoeff Mtilde p q (z + Pi.single 1 1) = vectorZakModeCoeff Mtilde p q z := by
  rw [vectorZakModeCoeff_def, vectorZakModeCoeff_def, vectorZakModeDualC_add_single_one,
    hqp2 z hz, trace_pauliX_conj_mul]

private lemma vectorZakModeCoeff_add_single_zero_of_real
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsVectorZakMultiplier M)
    {ρ : ℝ} (hρ : 0 < ρ) {Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hdiff : DifferentiableOn ℂ Mtilde (omegaStrip ρ))
    (hext : ∀ x ω : ℝ, Mtilde (realPt x ω) = M x ω) (p q : ℤ)
    {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) :
    vectorZakModeCoeff Mtilde p q (z + Pi.single 0 1) = vectorZakModeCoeff Mtilde p q z := by
  have h1 : DifferentiableOn ℂ (fun w ↦ vectorZakModeCoeff Mtilde p q (w + Pi.single 0 1))
      (omegaStrip ρ) := by
    refine (differentiableOn_vectorZakModeCoeff hdiff p q).comp
      (differentiable_id.add (differentiable_const _)).differentiableOn fun w hw ↦ ?_
    simpa only [Complex.ofReal_one] using add_single_zero_mem_omegaStrip hw 1
  have h2 : DifferentiableOn ℂ (vectorZakModeCoeff Mtilde p q) (omegaStrip ρ) :=
    differentiableOn_vectorZakModeCoeff hdiff p q
  refine eq_on_omegaStrip_of_realPt_eq hρ h1 h2 (fun x ω ↦ ?_) hz
  have hadd : realPt x ω + Pi.single 0 (1 : ℂ) = realPt (x + 1) ω := by
    rw [realPt_add_left, Complex.ofReal_one]
  rw [vectorZakModeCoeff_def, vectorZakModeCoeff_def, hadd, hext (x + 1) ω, hext x ω,
    hM.add_one_left x ω]
  have hdual : vectorZakModeDualC p q (realPt (x + 1) ω) =
      pauliZ * vectorZakModeDualC p q (realPt x ω) * pauliZ := by
    rw [← hadd]
    exact vectorZakModeDualC_add_single_zero p q (realPt x ω)
  rw [hdual, trace_pauliZ_conj_mul]

private lemma vectorZakModeCoeff_add_single_one_of_real
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsVectorZakMultiplier M)
    {ρ : ℝ} (hρ : 0 < ρ) {Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hdiff : DifferentiableOn ℂ Mtilde (omegaStrip ρ))
    (hext : ∀ x ω : ℝ, Mtilde (realPt x ω) = M x ω) (p q : ℤ)
    {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) :
    vectorZakModeCoeff Mtilde p q (z + Pi.single 1 1) = vectorZakModeCoeff Mtilde p q z := by
  have h1 : DifferentiableOn ℂ (fun w ↦ vectorZakModeCoeff Mtilde p q (w + Pi.single 1 1))
      (omegaStrip ρ) := by
    refine (differentiableOn_vectorZakModeCoeff hdiff p q).comp
      (differentiable_id.add (differentiable_const _)).differentiableOn fun w hw ↦ ?_
    simpa only [Complex.ofReal_one] using add_single_one_mem_omegaStrip hw 1
  have h2 : DifferentiableOn ℂ (vectorZakModeCoeff Mtilde p q) (omegaStrip ρ) :=
    differentiableOn_vectorZakModeCoeff hdiff p q
  refine eq_on_omegaStrip_of_realPt_eq hρ h1 h2 (fun x ω ↦ ?_) hz
  have hadd : realPt x ω + Pi.single 1 (1 : ℂ) = realPt x (ω + 1) := by
    rw [realPt_add_right, Complex.ofReal_one]
  rw [vectorZakModeCoeff_def, vectorZakModeCoeff_def, hadd, hext x (ω + 1), hext x ω,
    hM.add_one_right x ω]
  have hdual : vectorZakModeDualC p q (realPt x (ω + 1)) =
      pauliX * vectorZakModeDualC p q (realPt x ω) * pauliX := by
    rw [← hadd]
    exact vectorZakModeDualC_add_single_one p q (realPt x ω)
  rw [hdual, trace_pauliX_conj_mul]

/-- Symmetric `[-N, N]²` Fourier partial sum of `f`. -/
def fourierPartialSum2D (f : (Fin 2 → ℂ) → ℂ) (N : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
    fourierCoeff2D f k *
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))

theorem fourierPartialSum2D_def (f : (Fin 2 → ℂ) → ℂ) (N : ℕ) (z : Fin 2 → ℂ) :
    fourierPartialSum2D f N z =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
        fourierCoeff2D f k *
          Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) := by
  rfl

private lemma summable_exp_neg_abs_pair {γ : ℝ} (hγ : 0 < γ) :
    Summable fun k : ℤ × ℤ ↦ Real.exp (-γ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
  let g : ℤ → ℝ := fun m ↦ Real.exp (-γ * |(m : ℝ)|)
  have hg : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable fun n : ℕ ↦ Real.exp (-γ * (n : ℝ)) := by
      have heq : (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-γ)) ^ n :=
        funext fun n ↦ by rw [← Real.exp_nat_mul]; ring_nf
      rw [heq]
      exact summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
    exact ⟨by simpa only [g, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        using hnat,
      by simpa only [g, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat⟩
  have hprod : Summable fun k : ℤ × ℤ ↦ g k.1 * g k.2 := by
    rw [summable_prod_of_nonneg (fun k ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    refine ⟨fun m ↦ hg.mul_left (g m), ?_⟩
    have ht : (fun x : ℤ ↦ ∑' y : ℤ, g x * g y) = fun x : ℤ ↦ g x * ∑' y : ℤ, g y :=
      funext fun x ↦ hg.tsum_mul_left (g x)
    rw [ht]
    exact hg.mul_right _
  refine hprod.congr fun k ↦ ?_
  dsimp [g]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma norm_exp_two_pi_I_le {ρ' : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ')
    (k : ℤ × ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))‖ ≤
      Real.exp (2 * Real.pi * ρ' * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
  rw [mem_omegaStrip_iff] at hz
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)).re =
      -(2 * Real.pi * ((k.1 : ℝ) * (z 0).im + (k.2 : ℝ) * (z 1).im)) := by
    simp [mul_add, Complex.mul_re, Complex.mul_im, Complex.add_re]; ring
  rw [hre]
  calc -(2 * Real.pi * ((k.1 : ℝ) * (z 0).im + (k.2 : ℝ) * (z 1).im))
      ≤ |-(2 * Real.pi * ((k.1 : ℝ) * (z 0).im + (k.2 : ℝ) * (z 1).im))| := le_abs_self _
    _ = 2 * Real.pi * |(k.1 : ℝ) * (z 0).im + (k.2 : ℝ) * (z 1).im| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos]
    _ ≤ 2 * Real.pi * (|(k.1 : ℝ)| * |(z 0).im| + |(k.2 : ℝ)| * |(z 1).im|) := by
        gcongr
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 2 * Real.pi * (|(k.1 : ℝ)| * ρ' + |(k.2 : ℝ)| * ρ') := by
        gcongr
        · exact hz.1.le
        · exact hz.2.le
    _ = 2 * Real.pi * ρ' * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) := by ring

private lemma tendsto_symmBox_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun k ↦ max k.1.natAbs k.2.natAbs), fun N hN k hk ↦ ?_⟩
  have hk_le : max k.1.natAbs k.2.natAbs ≤ N := (Finset.le_sup hk).trans hN
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

private lemma fourierPartialSum2D_error_bound {ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    {f : (Fin 2 → ℂ) → ℂ} (hf_holo : DifferentiableOn ℂ f (omegaStrip ρ))
    (hf_per1 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 0 1) = f z)
    (hf_per2 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 1 1) = f z) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ (N : ℕ) {z : Fin 2 → ℂ}, z ∈ omegaStrip ρ' →
        ‖f z - fourierPartialSum2D f N z‖ ≤ err N := by
  let η : ℝ := (ρ' + ρ) / 2
  have hη0 : 0 ≤ η := by dsimp [η]; linarith
  have hηρ : η < ρ := by dsimp [η]; linarith
  have hηρ' : 0 < η - ρ' := by dsimp [η]; linarith
  obtain ⟨M, hM0, hM⟩ := exists_bound_norm_fourierCoeff2D hη0 hηρ hf_holo hf_per1 hf_per2
  let γ : ℝ := 2 * Real.pi * (η - ρ')
  have hγ : 0 < γ := by positivity
  let u : ℤ × ℤ → ℝ := fun k ↦ M * Real.exp (-γ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))
  have hu : Summable u := (summable_exp_neg_abs_pair hγ).mul_left M
  have hu0 : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg hM0 (Real.exp_pos _).le
  let box : ℕ → Finset (ℤ × ℤ) :=
    fun N ↦ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  refine ⟨fun N ↦ (∑' k : ℤ × ℤ, u k) - ∑ k ∈ box N, u k, ?_, fun N z hz ↦ ?_⟩
  · have hhas_u : Tendsto (fun t : Finset (ℤ × ℤ) ↦ ∑ k ∈ t, u k) atTop
        (𝓝 (∑' k : ℤ × ℤ, u k)) := by
      simpa only [HasSum, SummationFilter.unconditional_filter] using hu.hasSum
    have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ box N, u k) atTop (𝓝 (∑' k : ℤ × ℤ, u k)) :=
      hhas_u.comp tendsto_symmBox_atTop
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k : ℤ × ℤ, u k)).sub hsum_tend
  · let term : ℤ × ℤ → ℂ := fun k ↦ fourierCoeff2D f k *
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))
    have hhas : HasSum term (f z) :=
      hasSum_fourierCoeff2D_of_differentiableOn hf_holo hf_per1 hf_per2
        (omegaStrip_mono hρ.le hz)
    have hterm_le : ∀ k : ℤ × ℤ, ‖term k‖ ≤ u k := fun k ↦ by
      dsimp [term, u]
      rw [norm_mul]
      calc ‖fourierCoeff2D f k‖ *
            ‖Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))‖
          ≤ (M * Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) *
              Real.exp (2 * Real.pi * ρ' * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) :=
            mul_le_mul (hM k) (norm_exp_two_pi_I_le hz k) (norm_nonneg _)
              (mul_nonneg hM0 (Real.exp_pos _).le)
        _ = M * Real.exp (-γ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            dsimp [γ]
            ring
    have hev : ∀ᶠ t : Finset (ℤ × ℤ) in atTop,
        ‖(∑ k ∈ t, term k) - (∑ k ∈ box N, term k)‖ ≤ (∑' k : ℤ × ℤ, u k) - ∑ k ∈ box N, u k := by
      refine eventually_atTop.mpr ⟨box N, fun t hst ↦ ?_⟩
      have hdiff_sum : (∑ k ∈ t, term k) - (∑ k ∈ box N, term k) = ∑ k ∈ t \ box N, term k := by
        rw [← Finset.sum_sdiff hst]; ring
      have hdiff_u : (∑ k ∈ t, u k) - (∑ k ∈ box N, u k) = ∑ k ∈ t \ box N, u k := by
        rw [← Finset.sum_sdiff hst]; ring
      rw [hdiff_sum]
      calc ‖∑ k ∈ t \ box N, term k‖
          ≤ ∑ k ∈ t \ box N, ‖term k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ t \ box N, u k := Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = (∑ k ∈ t, u k) - (∑ k ∈ box N, u k) := hdiff_u.symm
        _ ≤ (∑' k : ℤ × ℤ, u k) - ∑ k ∈ box N, u k :=
            sub_le_sub_right (hu.sum_le_tsum t fun k _ ↦ hu0 k) _
    have hhas' : Tendsto (fun t : Finset (ℤ × ℤ) ↦ ∑ k ∈ t, term k) atTop (𝓝 (f z)) := by
      simpa only [HasSum, SummationFilter.unconditional_filter] using hhas
    have hnorm_tend : Tendsto (fun t : Finset (ℤ × ℤ) ↦ ‖(∑ k ∈ t, term k) - ∑ k ∈ box N, term k‖)
        atTop (𝓝 ‖f z - fourierPartialSum2D f N z‖) := by
      simpa only [fourierPartialSum2D_def, box, term] using (hhas'.sub_const _).norm
    exact le_of_tendsto hnorm_tend hev

theorem tendstoUniformlyOn_fourierPartialSum2D {ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    {f : (Fin 2 → ℂ) → ℂ} (hf_holo : DifferentiableOn ℂ f (omegaStrip ρ))
    (hf_per1 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 0 1) = f z)
    (hf_per2 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 1 1) = f z) :
    TendstoUniformlyOn (fun N : ℕ ↦ fourierPartialSum2D f N) f atTop (omegaStrip ρ') := by
  obtain ⟨err, herr_tend, herr_bd⟩ :=
    fourierPartialSum2D_error_bound hρ' hρ hf_holo hf_per1 hf_per2
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (herr_tend.eventually (gt_mem_nhds hε))
  refine eventually_atTop.mpr ⟨N₀, fun N hN z hz ↦ ?_⟩
  rw [dist_eq_norm]
  exact (herr_bd N hz).trans_lt (hN₀ N hN)

theorem tendsto_stripNorm_sub_fourierPartialSum2D {ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    {f : (Fin 2 → ℂ) → ℂ} (hf_holo : DifferentiableOn ℂ f (omegaStrip ρ))
    (hf_per1 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 0 1) = f z)
    (hf_per2 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 1 1) = f z) :
    Tendsto (fun N : ℕ ↦ stripNorm ρ' (fun z ↦ f z - fourierPartialSum2D f N z)) atTop (𝓝 0) := by
  obtain ⟨err, herr_tend, herr_bd⟩ :=
    fourierPartialSum2D_error_bound hρ' hρ hf_holo hf_per1 hf_per2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_tend (fun N ↦ ?_)
    (fun N ↦ stripNorm_le hρ' fun z hz ↦ herr_bd N (stripFundamental_subset_omegaStrip ρ' hz))
  refine stripNorm_nonneg hρ' (stripBounded_of_bound (M := err N) fun z hz ↦ ?_)
  exact herr_bd N (stripFundamental_subset_omegaStrip ρ' hz)

/-! ### Uniform Finite-Mode Approximation (`prop:density`) -/

private lemma norm_vectorZakModeC_fin2_le {ρ' : ℝ} {z : Fin 2 → ℂ}
    (hz : z ∈ stripFundamental ρ') (p q : Fin 2) :
    ‖vectorZakModeC (p : ℤ) (q : ℤ) z‖ ≤ Real.exp (2 * Real.pi * ρ') := by
  have hzm : z ∈ omegaStrip ρ' := stripFundamental_subset_omegaStrip ρ' hz
  rw [mem_omegaStrip_iff] at hzm
  have hp1 : |((p : ℤ) : ℝ)| ≤ 1 := by fin_cases p <;> norm_num
  have hq1 : |((q : ℤ) : ℝ)| ≤ 1 := by fin_cases q <;> norm_num
  refine (norm_vectorZakModeC_le (p : ℤ) (q : ℤ) z).trans (Real.exp_le_exp.mpr ?_)
  have h1 : |((q : ℤ) : ℝ)| * |(z 0).im| ≤ 1 * ρ' :=
    mul_le_mul hq1 hzm.1.le (abs_nonneg _) zero_le_one
  have h2 : |((p : ℤ) : ℝ)| * |(z 1).im| ≤ 1 * ρ' :=
    mul_le_mul hp1 hzm.2.le (abs_nonneg _) zero_le_one
  nlinarith [Real.pi_pos]

private def modeIndexMap (x : Fin 2 × Fin 2 × ℤ × ℤ) : ℤ × ℤ :=
  (2 * (-x.2.2.2) + (x.1 : ℤ), 2 * x.2.2.1 + (x.2.1 : ℤ))

private def modeIndexInv (mn : ℤ × ℤ) : Fin 2 × Fin 2 × ℤ × ℤ :=
  (⟨(mn.1 % 2).toNat, by omega⟩, ⟨(mn.2 % 2).toNat, by omega⟩, (mn.2 / 2, -(mn.1 / 2)))

private lemma modeIndexInv_modeIndexMap (x : Fin 2 × Fin 2 × ℤ × ℤ) :
    modeIndexInv (modeIndexMap x) = x := by
  rcases x with ⟨p, q, k₁, k₂⟩
  have hp_lt : (p : ℕ) < 2 := p.isLt
  have hq_lt : (q : ℕ) < 2 := q.isLt
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)) <;>
    dsimp [modeIndexInv, modeIndexMap] <;> omega

private lemma injective_modeIndexMap : Function.Injective modeIndexMap :=
  Function.LeftInverse.injective modeIndexInv_modeIndexMap

private lemma exists_finite_mode_approx_of_coeff_periodic {ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    {Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hdiff : DifferentiableOn ℂ Mtilde (omegaStrip ρ))
    (hper1 : ∀ p q : Fin 2, ∀ z ∈ omegaStrip ρ,
      vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) (z + Pi.single 0 1) =
        vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z)
    (hper2 : ∀ p q : Fin 2, ∀ z ∈ omegaStrip ρ,
      vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) (z + Pi.single 1 1) =
        vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ),
      stripNorm ρ' (fun z ↦ Mtilde z - ∑ mn ∈ I, a mn • vectorZakModeC mn.1 mn.2 z) < ε := by
  let B : ℝ := Real.exp (2 * Real.pi * ρ')
  have hB : 0 < B := Real.exp_pos _
  let δ : ℝ := ε / (8 * B)
  have hδ : 0 < δ := by positivity
  have hN_pq : ∀ p q : Fin 2, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      stripNorm ρ' (fun z ↦ vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z -
        fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N z) < δ := by
    intro p q
    have htend := tendsto_stripNorm_sub_fourierPartialSum2D hρ' hρ
      (differentiableOn_vectorZakModeCoeff hdiff (p : ℤ) (q : ℤ))
      (fun z hz ↦ hper1 p q z hz) (fun z hz ↦ hper2 p q z hz)
    exact eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
  choose N_pq hN_pq using hN_pq
  let N : ℕ := max (max (N_pq 0 0) (N_pq 0 1)) (max (N_pq 1 0) (N_pq 1 1))
  have hN_le : ∀ p q : Fin 2, N_pq p q ≤ N := fun p q ↦ by
    fin_cases p <;> fin_cases q <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, N] <;> omega
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  let S : Finset (Fin 2 × Fin 2 × ℤ × ℤ) := Finset.univ ×ˢ Finset.univ ×ˢ box
  let I : Finset (ℤ × ℤ) := S.image modeIndexMap
  let a : ℤ × ℤ → ℂ := fun mn ↦
    let x := modeIndexInv mn
    fourierCoeff2D (vectorZakModeCoeff Mtilde (x.1 : ℤ) (x.2.1 : ℤ)) x.2.2
  refine ⟨I, a, ?_⟩
  have hsum_eq : ∀ z : Fin 2 → ℂ,
      (∑ mn ∈ I, a mn • vectorZakModeC mn.1 mn.2 z) =
        ∑ p : Fin 2, ∑ q : Fin 2,
          fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N z •
            vectorZakModeC (p : ℤ) (q : ℤ) z := by
    intro z
    rw [Finset.sum_image (f := fun mn ↦ a mn • vectorZakModeC mn.1 mn.2 z)
      (fun x _ y _ hxy ↦ injective_modeIndexMap hxy)]
    have hterm_eq : ∀ x ∈ S,
        a (modeIndexMap x) • vectorZakModeC (modeIndexMap x).1 (modeIndexMap x).2 z =
          fourierCoeff2D (vectorZakModeCoeff Mtilde (x.1 : ℤ) (x.2.1 : ℤ)) x.2.2 •
            (Complex.exp (2 * Real.pi * Complex.I *
                ((x.2.2.1 : ℂ) * z 0 + (x.2.2.2 : ℂ) * z 1)) •
              vectorZakModeC (x.1 : ℤ) (x.2.1 : ℤ) z) := by
      intro x _
      dsimp only [a]
      rw [modeIndexInv_modeIndexMap]
      congr 1
      dsimp only [modeIndexMap]
      rw [← exp_mul_vectorZakModeC (-x.2.2.2) x.2.2.1 (x.1 : ℤ) (x.2.1 : ℤ) z]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm_eq]
    dsimp only [S]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [fourierPartialSum2D_def, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul]
  have hnorm_le : stripNorm ρ' (fun z ↦ Mtilde z - ∑ mn ∈ I, a mn • vectorZakModeC mn.1 mn.2 z) ≤
      ε / 2 := by
    refine stripNorm_le hρ' fun z hz ↦ ?_
    rw [hsum_eq z]
    conv_lhs =>
      arg 1; arg 1
      rw [matrix_eq_sum_vectorZakModeC z (Mtilde z)]
    have hsub_sum :
        (∑ p : Fin 2, ∑ q : Fin 2,
          vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z • vectorZakModeC (p : ℤ) (q : ℤ) z) -
          (∑ p : Fin 2, ∑ q : Fin 2,
            fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N z •
              vectorZakModeC (p : ℤ) (q : ℤ) z) =
          ∑ p : Fin 2, ∑ q : Fin 2,
            (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z -
              fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N z) •
              vectorZakModeC (p : ℤ) (q : ℤ) z := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [sub_smul]
    change ‖(∑ p : Fin 2, ∑ q : Fin 2,
        vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z • vectorZakModeC (p : ℤ) (q : ℤ) z) -
        (∑ p : Fin 2, ∑ q : Fin 2,
          fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N z •
            vectorZakModeC (p : ℤ) (q : ℤ) z)‖ ≤ ε / 2
    rw [hsub_sum]
    have hcoeff_bd : ∀ p q : Fin 2,
        ‖vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z -
          fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N z‖ ≤ δ := by
      intro p q
      have hdiff_c : DifferentiableOn ℂ (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ))
          (omegaStrip ρ) :=
        differentiableOn_vectorZakModeCoeff hdiff (p : ℤ) (q : ℤ)
      have hdiff_diff : DifferentiableOn ℂ (fun w ↦ vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) w -
          fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N w) (omegaStrip ρ) := by
        refine hdiff_c.sub (DifferentiableOn.fun_sum fun k _ ↦ ?_)
        refine Differentiable.differentiableOn ?_
        have hlin : Differentiable ℂ fun w : Fin 2 → ℂ ↦
            2 * Real.pi * Complex.I * ((k.1 : ℂ) * w 0 + (k.2 : ℂ) * w 1) :=
          (differentiable_const _).mul
            (((differentiable_const _).mul (differentiable_apply 0)).add
              ((differentiable_const _).mul (differentiable_apply 1)))
        exact (differentiable_const _).mul hlin.cexp
      have hbdd : stripBounded ρ' (fun w ↦ vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) w -
          fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N w) :=
        stripBounded_of_continuousOn_closure hρ hdiff_diff.continuousOn
      exact (norm_le_stripNorm hbdd hz).trans (hN_pq p q N (hN_le p q)).le
    calc ‖∑ p : Fin 2, ∑ q : Fin 2,
          (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z -
            fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N z) •
            vectorZakModeC (p : ℤ) (q : ℤ) z‖
        ≤ ∑ p : Fin 2, ∑ q : Fin 2,
            ‖(vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z -
              fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N z) •
              vectorZakModeC (p : ℤ) (q : ℤ) z‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _)
      _ = ∑ p : Fin 2, ∑ q : Fin 2,
            ‖vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ) z -
              fourierPartialSum2D (vectorZakModeCoeff Mtilde (p : ℤ) (q : ℤ)) N z‖ *
              ‖vectorZakModeC (p : ℤ) (q : ℤ) z‖ := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ norm_smul _ _
      _ ≤ ∑ _p : Fin 2, ∑ _q : Fin 2, δ * B :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
            mul_le_mul (hcoeff_bd p q) (norm_vectorZakModeC_fin2_le hz p q) (norm_nonneg _) hδ.le
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          dsimp [δ]
          field_simp [hB.ne']
          ring
  linarith

/-- Strip-holomorphic multipliers admit arbitrarily close finite linear combinations of half-lattice
modes `vectorZakModeC m n` in `stripNorm ρ'` for every `0 < ρ' < ρ`. -/
theorem exists_finite_mode_approx_of_holoExt {ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    {Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hdiff : DifferentiableOn ℂ Mtilde (omegaStrip ρ))
    (hqp1 : ∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 0 1) = pauliZ * Mtilde z * pauliZ)
    (hqp2 : ∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 1 1) = pauliX * Mtilde z * pauliX)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ),
      stripNorm ρ' (fun z ↦ Mtilde z - ∑ mn ∈ I, a mn • vectorZakModeC mn.1 mn.2 z) < ε :=
  exists_finite_mode_approx_of_coeff_periodic hρ' hρ hdiff
    (fun p q _ hz ↦ vectorZakModeCoeff_add_single_zero hqp1 (p : ℤ) (q : ℤ) hz)
    (fun p q _ hz ↦ vectorZakModeCoeff_add_single_one hqp2 (p : ℤ) (q : ℤ) hz) hε

/-- Every strip-holomorphic vector-Zak multiplier `M` with holomorphic extension `Mtilde` to
`omegaStrip ρ` can be approximated arbitrarily closely in `stripNorm ρ'` (`0 < ρ' < ρ`) by a
finite linear combination of half-lattice Fourier modes `vectorZakModeC m n`. -/
theorem prop_density {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsVectorZakMultiplier M)
    {ρ : ℝ} (hρ : 0 < ρ) {Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hdiff : DifferentiableOn ℂ Mtilde (omegaStrip ρ))
    (hext : ∀ x ω : ℝ, Mtilde (realPt x ω) = M x ω)
    (hqp1 : ∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 0 1) = pauliZ * Mtilde z * pauliZ)
    (hqp2 : ∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 1 1) = pauliX * Mtilde z * pauliX)
    {ρ' : ℝ} (hρ' : 0 < ρ') (hρ'ρ : ρ' < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ),
      stripNorm ρ' (fun z ↦ Mtilde z - ∑ mn ∈ I, a mn • vectorZakModeC mn.1 mn.2 z) < ε := by
  refine exists_finite_mode_approx_of_coeff_periodic hρ' hρ'ρ hdiff (fun p q z hz ↦ ?_)
    (fun p q z hz ↦ ?_) hε
  · fin_cases p
    · exact vectorZakModeCoeff_add_single_zero hqp1 0 (q : ℤ) hz
    · exact vectorZakModeCoeff_add_single_zero_of_real hM hρ hdiff hext 1 (q : ℤ) hz
  · fin_cases p
    · exact vectorZakModeCoeff_add_single_one hqp2 0 (q : ℤ) hz
    · exact vectorZakModeCoeff_add_single_one_of_real hM hρ hdiff hext 1 (q : ℤ) hz

end Papers.arxiv_2608_13539
