module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelo, Yingda Cheng,
   "Gregory Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad
   Equation", arXiv:2606.29002, https://arxiv.org/abs/2606.29002. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29002.Defs

/-!
# Stability Analysis of Gregory Nested Picard Iteration Schemes (`arXiv:2606.29002`)

Formalization of Section 5 and Appendices A–B of Jiuhua Hu, Daniel Appelö, and Yingda Cheng,
*Gregory Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad
Equation* (`arXiv:2606.29002`), establishing single-qubit stability theorems under standard Lean
axioms:

1. **Single-qubit test model and flow A-stability (Section 5)**: identification of the effective
   non-Hermitian drift `J`, relation to `A(k)`, and unit-disk A-stability (`‖ς‖ ≤ 1` for
   `Re(z) ≤ 0`) of the second-order trapezoidal and fourth-order Magnus flow factors.
2. **Exact columnwise vectorization identities (Section 5)**: matrix representations `P_k^{(p)}`,
   `Q_L`, and `Q_{U^{(p)}L, k}` of the unitary/non-Hermitian flow conjugation and Lindblad jump
   superoperators.
3. **Second-order amplification matrix and stability (Section 5.1)**: explicit `4 × 4` upper
   triangular amplification matrix for `Eq. (5.1)` (`main.tex:648-655`), exact closed-form powers,
   uniform power-boundedness criterion (`secondOrder_stability_criterion`), and boundary
   unboundedness (`unbounded_secondOrderAmplification_of_eq_one`).
4. **General `p`-th order and fourth-order stability theorems (Sections 5.2–5.3 & Appendices A–B)**:
   reduction of the `(2p - 3)`-step linearized scheme to `MatrixPolynomial.blockCompanion4`,
   characteristic polynomial factorization, **Theorem 5.2** (`thm_order_p_stable`,
   `main.tex:801-816`), **Theorem 5.1** (`thm_order_4_stable`, `main.tex:767-781`),
   nonnegative-coefficient Schur root characterization for `2 ≤ p ≤ 9`, boundary/norm sharpness,
   and concrete fourth-order stable and unstable witnesses.

## Source correspondence

`main.tex` (`arXiv:2606.29002`):
- Section 5: `qubitTestHamiltonian_isHermitian`,
  `qubitTestJ_eq_effectiveNonHermitian`, `qubitTestA_eq_mul_qubitTestJ`, `re_qubitTestA_nonpos`,
  `norm_flowFactorOrder2_false_le_one`, `norm_flowFactorOrder4_false_le_one`,
  `vec2_conj_qubitFlowApprox`, `vec2_qubitLindbladJumpOp`,
  `vec2_conj_qubitFlowApprox_lindbladJumpOp`.
- Section 5.1 (`Eq. (5.1)`): `secondOrderAmplification`,
  `vec2_gregoryNpiStep_two`, `secondOrderAmplification_eq_explicit`,
  `secondOrderAmplification_pow`, `secondOrder_stability_criterion`,
  `unbounded_secondOrderAmplification_of_eq_one`.
- Section 5.2 & Appendix A (`Theorem 5.1`):
  `thm_order_4_stable`, `exists_stable_order4_witness`, `exists_unstable_order4_witness`.
- Section 5.3 & Appendix B (`Theorem 5.2`):
  `gregoryStabilityC`, `gregoryAmplificationB`, `gregoryAmplificationDReal`,
  `gregoryAmplificationD`, `gregoryAmplificationBlock`, `gregoryAmplificationMatrix`,
  `vec2_gregoryNpiStep_eq_gregoryAmplificationMatrix`,
  `gregoryAmplificationBlock_eq_blockCompanion4Block`,
  `gregoryAmplificationMatrix_eq_blockCompanion4`, `gregoryStabilityPoly_eq_scalarCompanionPoly`,
  `charpoly_gregoryAmplificationMatrix`, `thm_order_p_stable`,
  `forall_norm_lt_one_gregoryStabilityPoly_iff`,
  `unbounded_gregoryAmplificationMatrix_of_eval_one_eq_zero`,
  `unbounded_gregoryAmplificationMatrix_of_one_lt_norm`.

## Formalization Notes

- **Columnwise `vec2` vs. `matP` conjugation** (`main.tex:620-635`): Under columnwise
  vectorization `vec2`, `U ρ U†` corresponds to `matP (star ς)` rather than `matP ς`;
  `vec2_conj_qubitFlowApprox`, `vec2_gregoryNpiStep_two`, and
  `vec2_gregoryNpiStep_eq_gregoryAmplificationMatrix` record the exact `star ς` conjugation.
- **Second-order `(0, 3)` entry** (`main.tex:695-699`): `secondOrderAmplification_eq_explicit`
  uses `(1 / 4 : ℝ) * (dt / T₂)` from `(ω₁^{(2)})^2 = (1/2)^2 = 1/4` rather than `ω₁^{(2)} dt/T₂`.
- **Strict stability threshold** (`main.tex:711, 775, 810`): `secondOrder_stability_criterion`
  uses strict `< 1` (`main.tex:711` writes `≤ 1`), and `thm_order_4_stable` / `thm_order_p_stable`
  use the open unit disk `‖z‖ < 1` (`main.tex:775, 810` write "unit disk"); boundary blow-up is
  proved in `unbounded_secondOrderAmplification_of_eq_one` and
  `unbounded_gregoryAmplificationMatrix_of_eval_one_eq_zero`.
-/

public section

open scoped ComplexOrder Matrix Polynomial Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_29002

/-! ### 1. Single-Qubit Model and Implicit Flow A-Stability (Section 5) -/

/-- The single-qubit test Hamiltonian `H = \mathrm{diag}(0, \Omega)` is Hermitian. -/
theorem qubitTestHamiltonian_isHermitian (Ω : ℝ) : (qubitTestHamiltonian Ω).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Identification `J = -i H - \frac{1}{2}(\mathcal{L}_1^\dagger\mathcal{L}_1 +
\mathcal{L}_2^\dagger\mathcal{L}_2)` for the single-qubit test model (`T_1, T_2 > 0`). -/
theorem qubitTestJ_eq_effectiveNonHermitian (Ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    QuantumInformation.effectiveNonHermitian (qubitTestHamiltonian Ω)
      ![qubitJumpRelax T₁, qubitJumpDephase T₂] = qubitTestJ Ω T₁ T₂ := by
  have hsq₁ : ((Real.sqrt T₁)⁻¹ : ℂ) * ((Real.sqrt T₁)⁻¹ : ℂ) = ((T₁⁻¹ : ℝ) : ℂ) := by
    have h1 : (Real.sqrt T₁)⁻¹ * (Real.sqrt T₁)⁻¹ = T₁⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hT₁.le]
    exact_mod_cast h1
  have hsq₂ : ((Real.sqrt T₂)⁻¹ : ℂ) * ((Real.sqrt T₂)⁻¹ : ℂ) = ((T₂⁻¹ : ℝ) : ℂ) := by
    have h2 : (Real.sqrt T₂)⁻¹ * (Real.sqrt T₂)⁻¹ = T₂⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hT₂.le]
    exact_mod_cast h2
  ext i j
  rw [QuantumInformation.effectiveNonHermitian_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, qubitTestHamiltonian_apply, qubitTestJ_apply]
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, qubitJumpRelax_apply,
      qubitJumpDephase_apply]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, qubitJumpRelax_apply,
      qubitJumpDephase_apply]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, qubitJumpRelax_apply,
      qubitJumpDephase_apply]
  · have hsum11 :
        (((qubitJumpRelax T₁)ᴴ * qubitJumpRelax T₁ +
          (qubitJumpDephase T₂)ᴴ * qubitJumpDephase T₂) 1 1) =
          ((T₁⁻¹ : ℝ) : ℂ) + ((T₂⁻¹ : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, qubitJumpRelax_apply,
        qubitJumpDephase_apply, hsq₁, hsq₂]
    change -Complex.I * (Ω : ℂ) -
      (1 / 2 : ℂ) *
        (((qubitJumpRelax T₁)ᴴ * qubitJumpRelax T₁ +
          (qubitJumpDephase T₂)ᴴ * qubitJumpDephase T₂) 1 1) =
      -Complex.I * (Ω : ℂ) - ((2 * T₁ : ℝ)⁻¹ : ℂ) - ((2 * T₂ : ℝ)⁻¹ : ℂ)
    rw [hsum11]
    push_cast
    ring

/-- Relation `A(k) = k \Delta t \, J_{1,1}` between `qubitTestA` and the excited-state drift rate
of `qubitTestJ`. -/
theorem qubitTestA_eq_mul_qubitTestJ (Ω T₁ T₂ dt : ℝ) (k : ℕ) :
    qubitTestA Ω T₁ T₂ dt k = ((k : ℝ) * dt : ℂ) * qubitTestJ Ω T₁ T₂ 1 1 := by
  rw [qubitTestA_def, qubitTestJ_apply]
  simp only [and_self, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div]
  push_cast
  ring

/-- Nonpositivity of `\mathrm{Re}\,A(k)` for `0 ≤ \Delta t` and `0 < T_1, T_2`. -/
theorem re_qubitTestA_nonpos (Ω : ℝ) {T₁ T₂ dt : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hdt : 0 ≤ dt)
    (k : ℕ) : (qubitTestA Ω T₁ T₂ dt k).re ≤ 0 := by
  rw [qubitTestA_def]
  simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.neg_re,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.I_re, Complex.I_im, sub_self, zero_mul]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : 0 ≤ (k : ℝ) / 2 * (dt / T₁) := by positivity
  have h2 : 0 ≤ (k : ℝ) / 2 * (dt / T₂) := by positivity
  linarith

/-- A-stability of the second-order implicit trapezoidal flow factor: `|\varsigma^{(2,1)}(z)| ≤ 1`
whenever `\mathrm{Re}(z) ≤ 0`. -/
theorem norm_flowFactorOrder2_false_le_one {z : ℂ} (hz : z.re ≤ 0) :
    ‖flowFactorOrder2 false z‖ ≤ 1 := by
  rw [flowFactorOrder2_false, norm_div]
  have hden_pos : 0 < ‖1 - z / 2‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.zero_re] at hre
    linarith
  rw [div_le_one hden_pos]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  nlinarith

/-- A-stability of the fourth-order implicit Magnus flow factor `\varsigma^{(4,1)}(z)`:
`|\varsigma^{(4,1)}(z)| ≤ 1` whenever `\mathrm{Re}(z) ≤ 0`. -/
theorem norm_flowFactorOrder4_false_le_one {z : ℂ} (hz : z.re ≤ 0) :
    ‖flowFactorOrder4 false z‖ ≤ 1 := by
  rw [flowFactorOrder4_false, norm_div, norm_mul, norm_mul]
  set s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  set a : ℝ := 1 / 4
  set b : ℝ := (4 * s)⁻¹
  have hb_pos : 0 < b := by positivity
  have ha_pos : 0 < a := by norm_num
  have hId : Complex.I * (magnusParamD / 4) = (a : ℂ) + (b : ℂ) * Complex.I := by
    rw [magnusParamD_def]
    apply Complex.ext <;> simp [a, b, s, div_eq_mul_inv]
  have hId_star : Complex.I * (star magnusParamD / 4) = -(a : ℂ) + (b : ℂ) * Complex.I := by
    rw [magnusParamD_def]
    apply Complex.ext <;> simp [a, b, s, div_eq_mul_inv]
  rw [hId, hId_star]
  set w1 : ℂ := 1 + ((a : ℂ) + (b : ℂ) * Complex.I) * z
  set w2 : ℂ := 1 - (-(a : ℂ) + (b : ℂ) * Complex.I) * z
  set w3 : ℂ := 1 + (-(a : ℂ) + (b : ℂ) * Complex.I) * z
  set w4 : ℂ := 1 - ((a : ℂ) + (b : ℂ) * Complex.I) * z
  have hw13 : Complex.normSq w1 ≤ Complex.normSq w3 := by
    simp only [w1, w3, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    nlinarith
  have hw24 : Complex.normSq w2 ≤ Complex.normSq w4 := by
    simp only [w2, w4, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im]
    nlinarith
  have hw3_pos : 0 < ‖w3‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [w3, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im] at hre him
    nlinarith [sq_pos_of_pos ha_pos, sq_pos_of_pos hb_pos]
  have hw4_pos : 0 < ‖w4‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [w4, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
    nlinarith [sq_pos_of_pos ha_pos, sq_pos_of_pos hb_pos]
  have h13 : ‖w1‖ ≤ ‖w3‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa only [← Complex.normSq_eq_norm_sq] using hw13)
  have h24 : ‖w2‖ ≤ ‖w4‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa only [← Complex.normSq_eq_norm_sq] using hw24)
  exact (div_le_one (mul_pos hw3_pos hw4_pos)).mpr
    (mul_le_mul h13 h24 (norm_nonneg _) (norm_nonneg _))

/-! ### 2. Exact Columnwise Vectorization Identities (Section 5) -/

private lemma vec2_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) : vec2 (X + Y) = vec2 X + vec2 Y := by
  ext i; fin_cases i <;> rfl

private lemma vec2_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) : vec2 (c • X) = c • vec2 X := by
  ext i; fin_cases i <;> rfl

private lemma vec2_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    vec2 (∑ a ∈ s, f a) = ∑ a ∈ s, vec2 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; fin_cases i <;> rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, vec2_add, ih, Finset.sum_insert ha]

/-- Matrix representation `P_k^{(p)}` of `\rho \mapsto U(\varsigma) \rho U(\varsigma)^\dagger`
under columnwise vectorization `\mathrm{vec}(\rho) = (\rho_{00}, \rho_{10}, \rho_{01}, \rho_{11})^T`
(`Section 5`, where swapping `(1, 2)` off-diagonal indices conjugates `\varsigma`). -/
theorem vec2_conj_qubitFlowApprox (ς : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    vec2 (qubitFlowApprox ς * ρ * (qubitFlowApprox ς)ᴴ) = matP (star ς) *ᵥ vec2 ρ := by
  have hns : ς * ρ 1 1 * starRingEnd ℂ ς = (Complex.normSq ς : ℂ) * ρ 1 1 := by
    calc
      ς * ρ 1 1 * starRingEnd ℂ ς = (ς * starRingEnd ℂ ς) * ρ 1 1 := by ring
      _ = (Complex.normSq ς : ℂ) * ρ 1 1 := by rw [Complex.mul_conj]
  ext i
  fin_cases i <;>
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      qubitFlowApprox_apply, matP_apply, hns]
  ring

/-- Matrix representation `Q_L` of the Lindblad jump superoperator `\mathcal{L}_L(\rho)` under
columnwise vectorization (`T_1, T_2 > 0`, `Section 5`). -/
theorem vec2_qubitLindbladJumpOp {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    vec2 (QuantumInformation.lindbladJumpOp ![qubitJumpRelax T₁, qubitJumpDephase T₂] ρ) =
      matQL T₁ T₂ *ᵥ vec2 ρ := by
  have hsq₁ :
      ((Real.sqrt T₁)⁻¹ : ℂ) * ρ 1 1 * ((Real.sqrt T₁)⁻¹ : ℂ) = ((T₁⁻¹ : ℝ) : ℂ) * ρ 1 1 := by
    have h1 : (Real.sqrt T₁)⁻¹ * (Real.sqrt T₁)⁻¹ = T₁⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hT₁.le]
    have h1c : ((Real.sqrt T₁)⁻¹ : ℂ) * ((Real.sqrt T₁)⁻¹ : ℂ) = ((T₁⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast h1
    calc
      ((Real.sqrt T₁)⁻¹ : ℂ) * ρ 1 1 * ((Real.sqrt T₁)⁻¹ : ℂ) =
          (((Real.sqrt T₁)⁻¹ : ℂ) * ((Real.sqrt T₁)⁻¹ : ℂ)) * ρ 1 1 := by ring
      _ = ((T₁⁻¹ : ℝ) : ℂ) * ρ 1 1 := by rw [h1c]
  have hsq₂ :
      ((Real.sqrt T₂)⁻¹ : ℂ) * ρ 1 1 * ((Real.sqrt T₂)⁻¹ : ℂ) = ((T₂⁻¹ : ℝ) : ℂ) * ρ 1 1 := by
    have h2 : (Real.sqrt T₂)⁻¹ * (Real.sqrt T₂)⁻¹ = T₂⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hT₂.le]
    have h2c : ((Real.sqrt T₂)⁻¹ : ℂ) * ((Real.sqrt T₂)⁻¹ : ℂ) = ((T₂⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast h2
    calc
      ((Real.sqrt T₂)⁻¹ : ℂ) * ρ 1 1 * ((Real.sqrt T₂)⁻¹ : ℂ) =
          (((Real.sqrt T₂)⁻¹ : ℂ) * ((Real.sqrt T₂)⁻¹ : ℂ)) * ρ 1 1 := by ring
      _ = ((T₂⁻¹ : ℝ) : ℂ) * ρ 1 1 := by rw [h2c]
  ext i
  fin_cases i <;>
    simp [QuantumInformation.lindbladJumpOp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.conjTranspose_apply, qubitJumpRelax_apply,
      qubitJumpDephase_apply, matQL_apply, hsq₁, hsq₂]

private lemma matP_mul_matQL (T₁ T₂ : ℝ) (ς : ℂ) :
    matP ς * matQL T₁ T₂ = matQUL T₁ T₂ ς := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, matP_apply, matQL_apply, matQUL_apply,
      div_eq_mul_inv]

private lemma matQUL_star (T₁ T₂ : ℝ) (ς : ℂ) : matQUL T₁ T₂ (star ς) = matQUL T₁ T₂ ς := by
  ext i j
  simp [matQUL_apply]

/-- Matrix representation `Q_{U^{(p)}L, k}` of `\rho \mapsto U \mathcal{L}_L(\rho) U^\dagger`
under columnwise vectorization (`T_1, T_2 > 0`, `Section 5`). -/
theorem vec2_conj_qubitFlowApprox_lindbladJumpOp {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (ς : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    vec2 (qubitFlowApprox ς *
        QuantumInformation.lindbladJumpOp ![qubitJumpRelax T₁, qubitJumpDephase T₂] ρ *
        (qubitFlowApprox ς)ᴴ) =
      matQUL T₁ T₂ ς *ᵥ vec2 ρ := by
  rw [vec2_conj_qubitFlowApprox, vec2_qubitLindbladJumpOp hT₁ hT₂, Matrix.mulVec_mulVec,
    matP_mul_matQL, matQUL_star]

/-! ### 3. Second-Order Amplification Matrix and Stability (Section 5.1) -/

private lemma lindbladJumpOp_add {n m : ℕ} (L : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    QuantumInformation.lindbladJumpOp L (X + Y) =
      QuantumInformation.lindbladJumpOp L X + QuantumInformation.lindbladJumpOp L Y := by
  ext i j
  simp [QuantumInformation.lindbladJumpOp_apply, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib]

private lemma lindbladJumpOp_smul {n m : ℕ} (L : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    QuantumInformation.lindbladJumpOp L (c • X) = c • QuantumInformation.lindbladJumpOp L X := by
  ext i j
  simp [QuantumInformation.lindbladJumpOp_apply]

/-- Amplification matrix of the second-order Gregory NPI scheme (`Eq. (5.1)`, `main.tex:648-655`)
with weights `\omega_0^{(2)} = \omega_1^{(2)} = 1/2` and single-step flow factor `\varsigma_1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def secondOrderAmplification (T₁ T₂ dt : ℝ) (ς₁ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  matP ς₁ +
    ((dt * (1 / 2 : ℝ) : ℝ) : ℂ) • matQUL T₁ T₂ ς₁ +
    ((dt * (1 / 2 : ℝ) : ℝ) : ℂ) • (matQL T₁ T₂ * matP ς₁) +
    ((dt ^ 2 * (1 / 4 : ℝ) : ℝ) : ℂ) • (matQL T₁ T₂ * matQUL T₁ T₂ ς₁) +
    ((dt ^ 2 * (1 / 4 : ℝ) : ℝ) : ℂ) • (matQL T₁ T₂ ^ 2)

theorem secondOrderAmplification_def (T₁ T₂ dt : ℝ) (ς₁ : ℂ) :
    secondOrderAmplification T₁ T₂ dt ς₁ =
      matP ς₁ +
        ((dt * (1 / 2 : ℝ) : ℝ) : ℂ) • matQUL T₁ T₂ ς₁ +
        ((dt * (1 / 2 : ℝ) : ℝ) : ℂ) • (matQL T₁ T₂ * matP ς₁) +
        ((dt ^ 2 * (1 / 4 : ℝ) : ℝ) : ℂ) • (matQL T₁ T₂ * matQUL T₁ T₂ ς₁) +
        ((dt ^ 2 * (1 / 4 : ℝ) : ℝ) : ℂ) • (matQL T₁ T₂ ^ 2) := rfl

/-- Vectorized one-step update of `gregoryNpiStep` at order `p = 2` on the single-qubit model is
given by `secondOrderAmplification T₁ T₂ dt (star ς₁)` under columnwise vectorization `vec2`. -/
theorem vec2_gregoryNpiStep_two {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (dt : ℝ) (ς₁ : ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    vec2 (gregoryNpiStep ![qubitJumpRelax T₁, qubitJumpDephase T₂]
      (fun _ ↦ qubitFlowApprox ς₁) 2 dt (fun _ ↦ ρ)) =
      secondOrderAmplification T₁ T₂ dt (star ς₁) *ᵥ vec2 ρ := by
  have hp2 : 2 ≤ 2 := by decide
  have hw0 : Quadrature.gregoryWeight 2 0 = 1 / 2 := by
    simpa using congrFun Quadrature.gregoryWeight_table_two 0
  have hw1 : Quadrature.gregoryWeight 2 1 = 1 / 2 := by
    have hsym := Quadrature.gregoryWeight_symm (p := 2) (j := 0) (by decide) (by decide)
    simpa using hsym.trans hw0
  let L := ![qubitJumpRelax T₁, qubitJumpDephase T₂]
  let U : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ qubitFlowApprox ς₁
  have hoff : vec2 (gregoryNpiOfflineBase L U 2 dt (fun _ ↦ ρ)) =
      (matP (star ς₁) + ((dt * (1 / 2 : ℝ) : ℝ) : ℂ) • matQUL T₁ T₂ (star ς₁)) *ᵥ vec2 ρ := by
    simp only [gregoryNpiOfflineBase_def, hp2, ↓reduceDIte]
    change vec2 (U 0 * ρ * (U 0)ᴴ +
      ∑ j : Fin 1, ((Quadrature.gregoryWeight 2 j.1 * dt : ℝ) : ℂ) •
        (U j.1 * QuantumInformation.lindbladJumpOp L ρ * (U j.1)ᴴ)) = _
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, U, hw0, one_div]
    rw [vec2_add, vec2_smul, vec2_conj_qubitFlowApprox,
      vec2_conj_qubitFlowApprox_lindbladJumpOp hT₁ hT₂, matQUL_star, Matrix.add_mulVec,
      Matrix.smul_mulVec]
    have hcomm : (((2 : ℝ)⁻¹ * dt : ℝ) : ℂ) = ((dt * 2⁻¹ : ℝ) : ℂ) := by ring_nf
    rw [hcomm]
  simp only [gregoryNpiStep_def, gregoryNpiIterateCompact_succ, gregoryNpiIterateCompact_zero,
    hp2, ↓reduceDIte]
  change vec2 (gregoryNpiCompactPicardStep L dt (Quadrature.gregoryWeight 2 1)
    (gregoryNpiOfflineBase L U 2 dt (fun _ ↦ ρ))
    (gregoryNpiCompactPicardStep L dt (Quadrature.gregoryWeight 2 1)
      (gregoryNpiOfflineBase L U 2 dt (fun _ ↦ ρ)) ρ)) = _
  have hcomm : (((2 : ℝ)⁻¹ * dt : ℝ) : ℂ) = ((dt * 2⁻¹ : ℝ) : ℂ) := by ring_nf
  simp only [gregoryNpiCompactPicardStep_def, hw1, one_div, hcomm, lindbladJumpOp_add,
    lindbladJumpOp_smul, vec2_add, vec2_smul, secondOrderAmplification_def]
  dsimp only [L]
  simp_rw [vec2_qubitLindbladJumpOp hT₁ hT₂]
  have hoff' : vec2 (gregoryNpiOfflineBase ![qubitJumpRelax T₁, qubitJumpDephase T₂] U 2 dt
      fun _ ↦ ρ) =
      (matP (star ς₁) + ((dt * 2⁻¹ : ℝ) : ℂ) • matQUL T₁ T₂ (star ς₁)) *ᵥ vec2 ρ := by
    simpa [L, one_div] using hoff
  rw [hoff']
  set c : ℂ := ((dt * 2⁻¹ : ℝ) : ℂ)
  have hc2 : c * c = ((dt * dt * 4⁻¹ : ℝ) : ℂ) := by
    dsimp [c]; push_cast; ring
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_add, smul_smul, hc2, ← Matrix.mulVec_mulVec, sq]
  abel

/-- Explicit `4 × 4` upper-triangular entrywise form of `secondOrderAmplification`
(`Section 5.1`, `main.tex:695-707`, with the exact `(1 / 4) * (dt / T₂)` coefficient). -/
theorem secondOrderAmplification_eq_explicit (T₁ T₂ dt : ℝ) (ς₁ : ℂ) :
    secondOrderAmplification T₁ T₂ dt ς₁ =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 3 =>
            ((Complex.normSq ς₁ *
                ((1 / 2 : ℝ) * (dt / T₁) + (1 / 4 : ℝ) * (dt ^ 2 / (T₁ * T₂))) +
              (dt / T₁) * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (dt / T₂)) : ℝ) : ℂ)
        | 1, 1 => star ς₁
        | 2, 2 => ς₁
        | 3, 3 =>
            ((Complex.normSq ς₁ * (1 + dt / T₂ + (1 / 4 : ℝ) * (dt / T₂) ^ 2) +
              ((1 / 2 : ℝ) * (dt / T₂)) ^ 2 : ℝ) : ℂ)
        | _, _ => 0 := by
  ext i j
  rw [secondOrderAmplification_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, sq, Fin.sum_univ_four,
      matP_apply, matQUL_apply, matQL_apply] <;>
    ring

private lemma sum_range_succ_mul (β δ : ℂ) (n : ℕ) :
    β + (β * ∑ k ∈ Finset.range n, δ ^ k) * δ =
      β * ∑ k ∈ Finset.range (n + 1), δ ^ k := by
  rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, mul_assoc, Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum, add_comm _ β]
  refine congrArg (β + ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  ring

/-- Explicit closed-form `n`-th power of `secondOrderAmplification T₁ T₂ dt ς₁`. -/
theorem secondOrderAmplification_pow (T₁ T₂ dt : ℝ) (ς₁ : ℂ) (n : ℕ) :
    let β : ℂ :=
      ((Complex.normSq ς₁ *
          ((1 / 2 : ℝ) * (dt / T₁) + (1 / 4 : ℝ) * (dt ^ 2 / (T₁ * T₂))) +
        (dt / T₁) * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (dt / T₂)) : ℝ) : ℂ)
    let δ : ℝ :=
      Complex.normSq ς₁ * (1 + dt / T₂ + (1 / 4 : ℝ) * (dt / T₂) ^ 2) +
        ((1 / 2 : ℝ) * (dt / T₂)) ^ 2
    (secondOrderAmplification T₁ T₂ dt ς₁) ^ n =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 3 => β * ∑ k ∈ Finset.range n, (δ : ℂ) ^ k
        | 1, 1 => (star ς₁) ^ n
        | 2, 2 => ς₁ ^ n
        | 3, 3 => (δ : ℂ) ^ n
        | _, _ => 0 := by
  dsimp only
  set β : ℂ :=
    ((Complex.normSq ς₁ *
        ((1 / 2 : ℝ) * (dt / T₁) + (1 / 4 : ℝ) * (dt ^ 2 / (T₁ * T₂))) +
      (dt / T₁) * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (dt / T₂)) : ℝ) : ℂ)
  set δ : ℝ :=
    Complex.normSq ς₁ * (1 + dt / T₂ + (1 / 4 : ℝ) * (dt / T₂) ^ 2) +
      ((1 / 2 : ℝ) * (dt / T₂)) ^ 2
  have hexp : secondOrderAmplification T₁ T₂ dt ς₁ =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 3 => β
        | 1, 1 => star ς₁
        | 2, 2 => ς₁
        | 3, 3 => (δ : ℂ)
        | _, _ => 0 := secondOrderAmplification_eq_explicit T₁ T₂ dt ς₁
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, hexp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, pow_succ, sum_range_succ_mul]

/-- **Second-order stability theorem (`Section 5.1`, `main.tex:711`)**: when `0 ≤ \Delta t`,
`0 < T_2`, `|\varsigma^{(2)}(1)| ≤ 1`, and the `(3,3)` amplification entry
`|\varsigma^{(2)}(1)|^2 (1 + \Delta t / T_2 + \frac{1}{4}(\Delta t / T_2)^2) +
(\Delta t / (2 T_2))^2 < 1`, powers of `secondOrderAmplification` are uniformly bounded. -/
theorem secondOrder_stability_criterion {T₁ T₂ dt : ℝ} (hT₂ : 0 < T₂) (hdt : 0 ≤ dt)
    {ς₁ : ℂ} (hς₁ : ‖ς₁‖ ≤ 1)
    (hstab :
      Complex.normSq ς₁ * (1 + dt / T₂ + (1 / 4 : ℝ) * (dt / T₂) ^ 2) +
        ((1 / 2 : ℝ) * (dt / T₂)) ^ 2 < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, ‖(secondOrderAmplification T₁ T₂ dt ς₁) ^ n‖ ≤ C) ∧
      (∀ (n : ℕ) (v : Fin 4 → ℂ),
        ‖((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ v‖ ≤ C * ‖v‖) := by
  let β : ℂ :=
    ((Complex.normSq ς₁ *
        ((1 / 2 : ℝ) * (dt / T₁) + (1 / 4 : ℝ) * (dt ^ 2 / (T₁ * T₂))) +
      (dt / T₁) * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (dt / T₂)) : ℝ) : ℂ)
  let δ : ℝ :=
    Complex.normSq ς₁ * (1 + dt / T₂ + (1 / 4 : ℝ) * (dt / T₂) ^ 2) +
      ((1 / 2 : ℝ) * (dt / T₂)) ^ 2
  have hδ_nn : 0 ≤ δ := by
    have hq : 0 ≤ dt / T₂ := div_nonneg hdt hT₂.le
    have hns : 0 ≤ Complex.normSq ς₁ := Complex.normSq_nonneg ς₁
    positivity
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hstab
  let B₀ : ℝ := max 1 (‖β‖ * (1 - δ)⁻¹)
  have hB₀_ge_one : 1 ≤ B₀ := le_max_left _ _
  have hB₀_nn : 0 ≤ B₀ := zero_le_one.trans hB₀_ge_one
  have hentry_le : ∀ (n : ℕ) (i j : Fin 4),
      ‖((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) i j‖ ≤ B₀ := fun n i j ↦ by
    rw [secondOrderAmplification_pow]
    have hsum_le : ‖∑ k ∈ Finset.range n, (δ : ℂ) ^ k‖ ≤ (1 - δ)⁻¹ := by
      have hcast : ∑ k ∈ Finset.range n, (δ : ℂ) ^ k = ((∑ k ∈ Finset.range n, δ ^ k : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ pow_nonneg hδ_nn k),
        geom_sum_eq hstab.ne,
        show (δ ^ n - 1) / (δ - 1) = (1 - δ ^ n) / (1 - δ) by
          rw [← neg_div_neg_eq, neg_sub, neg_sub],
        div_le_iff₀ h1δ_pos, inv_mul_cancel₀ h1δ_pos.ne']
      linarith [pow_nonneg hδ_nn n]
    have hδ_pow : ‖δ‖ ^ n ≤ B₀ :=
      (pow_le_one₀ (norm_nonneg δ)
        (by rw [Real.norm_of_nonneg hδ_nn]; exact hstab.le)).trans hB₀_ge_one
    have hβ_sum : ‖β‖ * ‖∑ k ∈ Finset.range n, (δ : ℂ) ^ k‖ ≤ B₀ :=
      (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg β)).trans (le_max_right 1 _)
    have hς_n : ‖ς₁‖ ^ n ≤ B₀ := (pow_le_one₀ (norm_nonneg ς₁) hς₁).trans hB₀_ge_one
    dsimp only [β, δ] at hβ_sum hδ_pow ⊢
    simp only [Complex.norm_real] at hβ_sum
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, norm_zero, norm_one, norm_pow,
      norm_star, norm_mul, Complex.norm_real]
    all_goals first
      | exact hB₀_nn
      | exact hB₀_ge_one
      | exact hβ_sum
      | exact hδ_pow
      | exact hς_n
  have hvec_le : ∀ (n : ℕ) (v : Fin 4 → ℂ),
      ‖((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ v‖ ≤ 4 * B₀ * ‖v‖ := fun n v ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j : Fin 4, ‖((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) i j * v j‖ ≤ B₀ * ‖v‖ :=
      fun j ↦ by
        rw [norm_mul]
        exact mul_le_mul (hentry_le n i j) (norm_le_pi_norm v j) (norm_nonneg _) hB₀_nn
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp; ring)
  refine ⟨16 * B₀, by positivity, fun n ↦ ?_, fun n v ↦
    (hvec_le n v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))⟩
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  change ‖(EuclideanSpace.equiv (Fin 4) ℂ).symm
      (((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ z.ofLp)‖ ≤ 16 * B₀ * ‖z‖
  have hpi_to_l2 : ‖(EuclideanSpace.equiv (Fin 4) ℂ).symm
      (((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ z.ofLp)‖ ≤
      2 * ‖((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ z.ofLp‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have h4 : (2 * ‖((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ z.ofLp‖) ^ 2 =
        4 * ‖((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ z.ofLp‖ ^ 2 := by ring
    rw [h4]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_pi_norm _ i) 2).trans_eq (by simp)
  have hl2_to_pi : ‖z.ofLp‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦
    PiLp.norm_apply_le z i
  calc
    ‖(EuclideanSpace.equiv (Fin 4) ℂ).symm
        (((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ z.ofLp)‖
      ≤ 2 * ‖((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ z.ofLp‖ := hpi_to_l2
    _ ≤ 2 * (4 * B₀ * ‖z.ofLp‖) :=
        mul_le_mul_of_nonneg_left (hvec_le n z.ofLp) (by norm_num)
    _ ≤ 2 * (4 * B₀ * ‖z‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hl2_to_pi (by positivity)) (by norm_num)
    _ ≤ 16 * B₀ * ‖z‖ := by nlinarith [norm_nonneg z]

/-- **Sharpness at the second-order stability boundary (`main.tex:711`)**: when `0 < T₁`,
`0 < T₂`, `0 < dt`, and the `(3,3)` amplification entry equals `1` (satisfying the non-strict
`≤ 1` condition written at `main.tex:711`), the `(0, 3)` entry of
`(secondOrderAmplification T₁ T₂ dt ς₁) ^ n` grows linearly as `n · β` and the matrix powers
are unbounded. -/
theorem unbounded_secondOrderAmplification_of_eq_one {T₁ T₂ dt : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hdt : 0 < dt) {ς₁ : ℂ}
    (hδ_eq :
      Complex.normSq ς₁ * (1 + dt / T₂ + (1 / 4 : ℝ) * (dt / T₂) ^ 2) +
        ((1 / 2 : ℝ) * (dt / T₂)) ^ 2 = 1) :
    ∀ M : ℝ, ∃ n : ℕ, M < ‖(secondOrderAmplification T₁ T₂ dt ς₁) ^ n‖ := by
  let β : ℝ :=
    Complex.normSq ς₁ * ((1 / 2 : ℝ) * (dt / T₁) + (1 / 4 : ℝ) * (dt ^ 2 / (T₁ * T₂))) +
      (dt / T₁) * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (dt / T₂))
  have hβ_pos : 0 < β := by
    have hns := Complex.normSq_nonneg ς₁
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  let e₃ : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (fun q : Fin 4 ↦ if q = 3 then (1 : ℂ) else 0)
  have he₃ : ‖e₃‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [e₃, Fin.sum_univ_four]
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 0 / β)
  refine ⟨n, (le_max_left M 0).trans_lt (((div_lt_iff₀ hβ_pos).mp hn).trans_le ?_)⟩
  have hentry :
      ((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) 0 3 = (((n : ℝ) * β : ℝ) : ℂ) := by
    rw [secondOrderAmplification_pow, Matrix.of_apply, hδ_eq]
    simp [β, mul_comm]
  have hop := ((secondOrderAmplification T₁ T₂ dt ς₁) ^ n).l2_opNorm_mulVec e₃
  rw [he₃, mul_one] at hop
  have h0 : ‖(((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ e₃.ofLp) 0‖ ≤
      ‖(secondOrderAmplification T₁ T₂ dt ς₁) ^ n‖ :=
    (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 4) ℂ).symm
      (((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ e₃.ofLp)) 0).trans hop
  have hmv : (((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) *ᵥ e₃.ofLp) 0 =
      ((secondOrderAmplification T₁ T₂ dt ς₁) ^ n) 0 3 := by
    simp [e₃, Matrix.mulVec, dotProduct]
  rwa [hmv, hentry, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hβ_pos.le)] at h0

/-- **Concrete second-order boundary instability witness (`main.tex:711`)**: for `T₁ = T₂ = 1`,
`dt = 1`, and `ς₁ = √3 / 3` (so `‖ς₁‖ ≤ 1` and the `(3,3)` entry equals `1`), the matrix powers
`(secondOrderAmplification 1 1 1 ς₁) ^ n` are unbounded. -/
theorem exists_unbounded_secondOrderAmplification_witness :
    let ς₁ : ℂ := ((Real.sqrt 3 / 3 : ℝ) : ℂ)
    ‖ς₁‖ ≤ 1 ∧
      Complex.normSq ς₁ * (1 + 1 / 1 + (1 / 4 : ℝ) * (1 / 1) ^ 2) +
        ((1 / 2 : ℝ) * (1 / 1)) ^ 2 = 1 ∧
      ∀ M : ℝ, ∃ n : ℕ, M < ‖(secondOrderAmplification 1 1 1 ς₁) ^ n‖ := by
  dsimp only
  set ς₁ : ℂ := ((Real.sqrt 3 / 3 : ℝ) : ℂ)
  have hns : Complex.normSq ς₁ = 1 / 3 := by
    dsimp [ς₁]; rw [Complex.normSq_ofReal]
    linear_combination (1 / 9 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hnorm : ‖ς₁‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg ς₁), ← Complex.normSq_eq_norm_sq, hns]; norm_num
  have hδ : Complex.normSq ς₁ * (1 + 1 / 1 + (1 / 4 : ℝ) * (1 / 1) ^ 2) +
      ((1 / 2 : ℝ) * (1 / 1)) ^ 2 = 1 := by rw [hns]; norm_num
  exact ⟨hnorm, hδ, unbounded_secondOrderAmplification_of_eq_one
    (by norm_num) (by norm_num) (by norm_num) hδ⟩

/-! ### 4. General `p`-th Order and Fourth-Order Stability (Sections 5.2–5.3 & Appendices A–B) -/

/-- Auxiliary truncated geometric sum `C^{(p)} = \sum_{j=0}^{p-2} \frac{\omega_{2p-3}^{(p)}\Delta t}
{T_1}\left(\frac{\omega_{2p-3}^{(p)}\Delta t}{T_2}\right)^j` appearing in Appendices A–B. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryStabilityC (p : ℕ) (dt T₁ T₂ : ℝ) : ℝ :=
  let m := gregorySteps p
  ∑ j : Fin (p - 1),
    (Quadrature.gregoryWeight p m * dt / T₁) *
      (Quadrature.gregoryWeight p m * (dt / T₂)) ^ j.1

theorem gregoryStabilityC_def (p : ℕ) (dt T₁ T₂ : ℝ) :
    gregoryStabilityC p dt T₁ T₂ =
      let m := gregorySteps p
      ∑ j : Fin (p - 1),
        (Quadrature.gregoryWeight p m * dt / T₁) *
          (Quadrature.gregoryWeight p m * (dt / T₂)) ^ j.1 := rfl

/-- Upper-right `(0, 3)` coupling coefficients `b_k` (`k = 0, \dots, 2p - 4`) in the block
companion matrix of the `p`-th order Gregory NPI scheme (`Appendices A–B`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryAmplificationB (p : ℕ) (dt T₁ T₂ : ℝ) (ς : ℕ → ℂ)
    (k : Fin (gregorySteps p)) : ℂ :=
  let m := gregorySteps p
  let C := gregoryStabilityC p dt T₁ T₂
  let ωm := Quadrature.gregoryWeight p m
  let ωk := Quadrature.gregoryWeight p (m - 1 - k.1)
  ((ωk * (dt / T₁ + dt / T₂ * Complex.normSq (ς (k.1 + 1)) * C) : ℝ) : ℂ) +
    (if k.1 = 0 then (((ωm * dt) ^ p / (T₁ * T₂ ^ (p - 1)) : ℝ) : ℂ) else 0) +
    (if k.1 + 1 = m then ((Complex.normSq (ς m) * C : ℝ) : ℂ) else 0)

theorem gregoryAmplificationB_def (p : ℕ) (dt T₁ T₂ : ℝ) (ς : ℕ → ℂ)
    (k : Fin (gregorySteps p)) :
    gregoryAmplificationB p dt T₁ T₂ ς k =
      let m := gregorySteps p
      let C := gregoryStabilityC p dt T₁ T₂
      let ωm := Quadrature.gregoryWeight p m
      let ωk := Quadrature.gregoryWeight p (m - 1 - k.1)
      ((ωk * (dt / T₁ + dt / T₂ * Complex.normSq (ς (k.1 + 1)) * C) : ℝ) : ℂ) +
        (if k.1 = 0 then (((ωm * dt) ^ p / (T₁ * T₂ ^ (p - 1)) : ℝ) : ℂ) else 0) +
        (if k.1 + 1 = m then ((Complex.normSq (ς m) * C : ℝ) : ℂ) else 0) := rfl

/-- Real bottom-right `(3, 3)` scalar recurrence coefficients `d_k` (`k = 0, \dots, 2p - 4`) of the
`p`-th order Gregory NPI scheme (`Theorem 5.1`, `main.tex:767-781`, and `Theorem 5.2`,
`main.tex:801-816`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryAmplificationDReal (p : ℕ) (dt T₂ : ℝ) (ς : ℕ → ℂ)
    (k : Fin (gregorySteps p)) : ℝ :=
  let m := gregorySteps p
  let B := gregoryStabilityB p dt T₂
  let ωm := Quadrature.gregoryWeight p m
  let ωk := Quadrature.gregoryWeight p (m - 1 - k.1)
  ωk * B * (dt / T₂) * Complex.normSq (ς (k.1 + 1)) +
    (if k.1 = 0 then ωm ^ p * (dt / T₂) ^ p else 0) +
    (if k.1 + 1 = m then B * Complex.normSq (ς m) else 0)

theorem gregoryAmplificationDReal_def (p : ℕ) (dt T₂ : ℝ) (ς : ℕ → ℂ)
    (k : Fin (gregorySteps p)) :
    gregoryAmplificationDReal p dt T₂ ς k =
      let m := gregorySteps p
      let B := gregoryStabilityB p dt T₂
      let ωm := Quadrature.gregoryWeight p m
      let ωk := Quadrature.gregoryWeight p (m - 1 - k.1)
      ωk * B * (dt / T₂) * Complex.normSq (ς (k.1 + 1)) +
        (if k.1 = 0 then ωm ^ p * (dt / T₂) ^ p else 0) +
        (if k.1 + 1 = m then B * Complex.normSq (ς m) else 0) := rfl

/-- Complexified bottom-right coefficients `d_k \in \mathbb{C}` for `blockCompanion4`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryAmplificationD (p : ℕ) (dt T₂ : ℝ) (ς : ℕ → ℂ)
    (k : Fin (gregorySteps p)) : ℂ :=
  (gregoryAmplificationDReal p dt T₂ ς k : ℂ)

theorem gregoryAmplificationD_def (p : ℕ) (dt T₂ : ℝ) (ς : ℕ → ℂ)
    (k : Fin (gregorySteps p)) :
    gregoryAmplificationD p dt T₂ ς k = (gregoryAmplificationDReal p dt T₂ ς k : ℂ) := rfl

/-- Top-row `4 × 4` amplification blocks `A_1, \dots, A_{n_p}` (`n_p = 2p - 3`) of the linearized
`p`-th order Gregory NPI scheme (`Appendix B`, lines 1326–1334). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryAmplificationBlock (p : ℕ) (dt T₁ T₂ : ℝ) (ς : ℕ → ℂ)
    (k : Fin (gregorySteps p)) : Matrix (Fin 4) (Fin 4) ℂ :=
  let m := gregorySteps p
  let qStep : Matrix (Fin 4) (Fin 4) ℂ :=
    ((Quadrature.gregoryWeight p m * dt : ℝ) : ℂ) • matQL T₁ T₂
  let sSum : Matrix (Fin 4) (Fin 4) ℂ := ∑ r : Fin p, qStep ^ r.1
  sSum * ((if k.1 + 1 = m then matP (ς m) else 0) +
    ((Quadrature.gregoryWeight p (m - 1 - k.1) * dt : ℝ) : ℂ) • matQUL T₁ T₂ (ς (k.1 + 1))) +
    if k.1 = 0 then qStep ^ p else 0

theorem gregoryAmplificationBlock_def (p : ℕ) (dt T₁ T₂ : ℝ) (ς : ℕ → ℂ)
    (k : Fin (gregorySteps p)) :
    gregoryAmplificationBlock p dt T₁ T₂ ς k =
      let m := gregorySteps p
      let qStep : Matrix (Fin 4) (Fin 4) ℂ :=
        ((Quadrature.gregoryWeight p m * dt : ℝ) : ℂ) • matQL T₁ T₂
      let sSum : Matrix (Fin 4) (Fin 4) ℂ := ∑ r : Fin p, qStep ^ r.1
      sSum * ((if k.1 + 1 = m then matP (ς m) else 0) +
        ((Quadrature.gregoryWeight p (m - 1 - k.1) * dt : ℝ) : ℂ) • matQUL T₁ T₂ (ς (k.1 + 1))) +
        if k.1 = 0 then qStep ^ p else 0 := rfl

/-- Full `(2p - 3) × (2p - 3)` four-block amplification matrix `\mathcal{M}^{(p)}` of the `p`-th
order Gregory NPI scheme (`Appendix B`, lines 1317–1322). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryAmplificationMatrix (p : ℕ) (dt T₁ T₂ : ℝ) (ς : ℕ → ℂ) :
    Matrix (Fin (gregorySteps p) × Fin 4) (Fin (gregorySteps p) × Fin 4) ℂ :=
  MatrixPolynomial.generalBlockCompanion (gregoryAmplificationBlock p dt T₁ T₂ ς)

theorem gregoryAmplificationMatrix_def (p : ℕ) (dt T₁ T₂ : ℝ) (ς : ℕ → ℂ) :
    gregoryAmplificationMatrix p dt T₁ T₂ ς =
      MatrixPolynomial.generalBlockCompanion (gregoryAmplificationBlock p dt T₁ T₂ ς) := rfl

/-- Vectorized one-step update of `gregoryNpiStep` at order `p ≥ 2` on the single-qubit model
coincides with the top block row of `gregoryAmplificationMatrix` (evaluated at the conjugated flow
factors `k \mapsto \overline{\varsigma(k)}` for columnwise `vec2`) acting on the reversed history
stack `(\mathrm{vec}(\rho^{n+n_p-1}), \dots, \mathrm{vec}(\rho^n))`. -/
theorem vec2_gregoryNpiStep_eq_gregoryAmplificationMatrix {p : ℕ} (hp : 2 ≤ p)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (dt : ℝ) (ς : ℕ → ℂ)
    (ρ_hist : Fin (gregorySteps p) → Matrix (Fin 2) (Fin 2) ℂ) :
    let m := gregorySteps p
    let L := ![qubitJumpRelax T₁, qubitJumpDephase T₂]
    let U : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ qubitFlowApprox (ς (m - j))
    let state : Fin m × Fin 4 → ℂ := fun ⟨k, α⟩ ↦ vec2 (ρ_hist k.rev) α
    vec2 (gregoryNpiStep L U p dt ρ_hist) =
      fun α ↦ (gregoryAmplificationMatrix p dt T₁ T₂ (fun k ↦ star (ς k)) *ᵥ state)
        (⟨0, by rw [gregorySteps_def]; omega⟩, α) := by
  dsimp only
  have hm : 1 ≤ gregorySteps p := by rw [gregorySteps_def]; omega
  let ς' : ℕ → ℂ := fun k ↦ star (ς k)
  let L := ![qubitJumpRelax T₁, qubitJumpDephase T₂]
  let U : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ qubitFlowApprox (ς (gregorySteps p - j))
  let qStep : Matrix (Fin 4) (Fin 4) ℂ :=
    ((Quadrature.gregoryWeight p (gregorySteps p) * dt : ℝ) : ℂ) • matQL T₁ T₂
  let bOff : Fin 4 → ℂ := vec2 (gregoryNpiOfflineBase L U p dt ρ_hist)
  have hiter : ∀ r : ℕ,
      vec2 (gregoryNpiIterateCompact L U p dt ρ_hist r) =
        (∑ i : Fin r, qStep ^ i.1) *ᵥ bOff +
          (qStep ^ r) *ᵥ vec2 (ρ_hist ⟨gregorySteps p - 1, by omega⟩) := by
    intro r
    induction r with
    | zero =>
      simp [gregoryNpiIterateCompact_zero, hp, Matrix.one_mulVec]
    | succ r ih =>
      rw [gregoryNpiIterateCompact_succ, gregoryNpiCompactPicardStep_def, vec2_add, vec2_smul,
        vec2_qubitLindbladJumpOp hT₁ hT₂, ih, Matrix.mulVec_add, smul_add]
      have hs1 : ((Quadrature.gregoryWeight p (gregorySteps p) * dt : ℝ) : ℂ) •
          (matQL T₁ T₂ *ᵥ ((∑ i : Fin r, qStep ^ i.1) *ᵥ bOff)) =
          (∑ i : Fin r, qStep ^ (i.1 + 1)) *ᵥ bOff := by
        rw [← Matrix.smul_mulVec]
        change (qStep *ᵥ ((∑ i : Fin r, qStep ^ i.1) *ᵥ bOff)) = _
        rw [Matrix.mulVec_mulVec]
        simp_rw [Matrix.mul_sum, Matrix.sum_mulVec, ← pow_succ']
      have hs2 : ((Quadrature.gregoryWeight p (gregorySteps p) * dt : ℝ) : ℂ) •
          (matQL T₁ T₂ *ᵥ ((qStep ^ r) *ᵥ vec2 (ρ_hist ⟨gregorySteps p - 1, by omega⟩))) =
          (qStep ^ (r + 1)) *ᵥ vec2 (ρ_hist ⟨gregorySteps p - 1, by omega⟩) := by
        rw [← Matrix.smul_mulVec]
        change (qStep *ᵥ ((qStep ^ r) *ᵥ vec2 (ρ_hist ⟨gregorySteps p - 1, by omega⟩))) = _
        rw [Matrix.mulVec_mulVec, pow_succ']
      rw [hs1, hs2, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, Matrix.add_mulVec, Matrix.one_mulVec]
      abel
  have hqul : ∀ z : ℂ, matQUL T₁ T₂ (star z) = matQUL T₁ T₂ z := matQUL_star T₁ T₂
  have hbOff : bOff =
      matP (ς' (gregorySteps p)) *ᵥ vec2 (ρ_hist ⟨0, hm⟩) +
        ∑ j : Fin (gregorySteps p),
          (((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) •
            matQUL T₁ T₂ (ς' (gregorySteps p - j.1))) *ᵥ vec2 (ρ_hist j) := by
    dsimp [bOff]
    simp only [gregoryNpiOfflineBase_def, hp, ↓reduceDIte]
    rw [vec2_add, vec2_sum]
    congr 1
    · simpa [U, ς'] using vec2_conj_qubitFlowApprox (ς (gregorySteps p - 0)) (ρ_hist ⟨0, hm⟩)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [vec2_smul, vec2_conj_qubitFlowApprox_lindbladJumpOp hT₁ hT₂,
        ← hqul (ς (gregorySteps p - j.1)), Matrix.smul_mulVec]
      rfl
  have hrev_sum :
      (∑ j : Fin (gregorySteps p),
          (((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) •
            matQUL T₁ T₂ (ς' (gregorySteps p - j.1))) *ᵥ vec2 (ρ_hist j)) =
        ∑ k : Fin (gregorySteps p),
          (((Quadrature.gregoryWeight p (gregorySteps p - 1 - k.1) * dt : ℝ) : ℂ) •
            matQUL T₁ T₂ (ς' (k.1 + 1))) *ᵥ vec2 (ρ_hist k.rev) := by
    refine (Equiv.sum_comp Fin.revPerm fun j : Fin (gregorySteps p) ↦
      (((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) •
        matQUL T₁ T₂ (ς' (gregorySteps p - j.1))) *ᵥ vec2 (ρ_hist j)).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hlt : k.1 < gregorySteps p := k.2
    have hrev : k.rev.1 = gregorySteps p - 1 - k.1 := by simp [Fin.val_rev]; omega
    have hm_sub : gregorySteps p - (gregorySteps p - 1 - k.1) = k.1 + 1 := by omega
    simp only [Fin.revPerm_apply, hrev, hm_sub]
  have hlast_sum :
      (∑ k : Fin (gregorySteps p),
          (if k.1 + 1 = gregorySteps p then matP (ς' (gregorySteps p)) else 0) *ᵥ
            vec2 (ρ_hist k.rev)) =
        matP (ς' (gregorySteps p)) *ᵥ vec2 (ρ_hist ⟨0, hm⟩) := by
    rw [Finset.sum_eq_single ⟨gregorySteps p - 1, by omega⟩]
    · have hcond : (⟨gregorySteps p - 1, by omega⟩ : Fin (gregorySteps p)).1 + 1 =
          gregorySteps p := by dsimp; omega
      have hrev0 : (⟨gregorySteps p - 1, by omega⟩ : Fin (gregorySteps p)).rev = ⟨0, hm⟩ := by
        ext; simp [Fin.val_rev]; omega
      simp [hcond, hrev0]
    · intro k _ hk
      have hne : k.1 + 1 ≠ gregorySteps p := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hfirst_sum :
      (∑ k : Fin (gregorySteps p), (if k.1 = 0 then qStep ^ p else 0) *ᵥ vec2 (ρ_hist k.rev)) =
        (qStep ^ p) *ᵥ vec2 (ρ_hist ⟨gregorySteps p - 1, by omega⟩) := by
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · have hrev_last : (⟨0, hm⟩ : Fin (gregorySteps p)).rev = ⟨gregorySteps p - 1, by omega⟩ := by
        ext; simp [Fin.val_rev]
      simp [hrev_last]
    · intro k _ hk
      have hne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  ext α
  rw [gregoryNpiStep_def]
  change vec2 (gregoryNpiIterateCompact L U p dt ρ_hist p) α = _
  rw [hiter p, hbOff, hrev_sum]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, gregoryAmplificationMatrix_def,
    MatrixPolynomial.generalBlockCompanion_apply, ↓reduceIte]
  rw [← hlast_sum, ← hfirst_sum]
  have hsum_blk :
      (∑ k : Fin (gregorySteps p),
        gregoryAmplificationBlock p dt T₁ T₂ ς' k *ᵥ vec2 (ρ_hist k.rev)) =
        (∑ i : Fin p, qStep ^ i.1) *ᵥ
          ((∑ k : Fin (gregorySteps p),
              (if k.1 + 1 = gregorySteps p then matP (ς' (gregorySteps p)) else 0) *ᵥ
                vec2 (ρ_hist k.rev)) +
            ∑ k : Fin (gregorySteps p),
              (((Quadrature.gregoryWeight p (gregorySteps p - 1 - k.1) * dt : ℝ) : ℂ) •
                matQUL T₁ T₂ (ς' (k.1 + 1))) *ᵥ vec2 (ρ_hist k.rev)) +
          ∑ k : Fin (gregorySteps p),
            (if k.1 = 0 then qStep ^ p else 0) *ᵥ vec2 (ρ_hist k.rev) := by
    ext β
    simp only [gregoryAmplificationBlock_def, Matrix.add_mulVec, Matrix.mulVec_add,
      Matrix.mul_add, Matrix.mulVec_mulVec, Matrix.mulVec_sum, Finset.sum_apply, Pi.add_apply,
      Finset.sum_add_distrib]
    rfl
  have hsum_α : ∀ (f : Fin (gregorySteps p) → Fin 4 → ℂ),
      (∑ k : Fin (gregorySteps p), f k) α = ∑ k : Fin (gregorySteps p), f k α :=
    fun f ↦ Finset.sum_apply α Finset.univ f
  have hblk_row :
      (∑ k : Fin (gregorySteps p),
        gregoryAmplificationBlock p dt T₁ T₂ ς' k *ᵥ vec2 (ρ_hist k.rev)) α =
        ∑ k : Fin (gregorySteps p), ∑ β : Fin 4,
          gregoryAmplificationBlock p dt T₁ T₂ ς' k α β * vec2 (ρ_hist k.rev) β :=
    hsum_α _
  rw [← hblk_row, hsum_blk]

private lemma matQL_pow_succ (T₁ T₂ : ℝ) (r : ℕ) :
    matQL T₁ T₂ ^ (r + 1) =
      Matrix.of fun i j : Fin 4 ↦
        if i = 0 ∧ j = 3 then (((T₁ * T₂ ^ r)⁻¹ : ℝ) : ℂ)
        else if i = 3 ∧ j = 3 then (((T₂ ^ (r + 1))⁻¹ : ℝ) : ℂ)
        else 0 := by
  induction r with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matQL_apply]
  | succ r ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, matQL_apply, pow_succ] <;>
      ring

private lemma smul_matQL_pow_succ (p : ℕ) (dt T₁ T₂ : ℝ) (r : ℕ) :
    let m := gregorySteps p
    let ωm := Quadrature.gregoryWeight p m
    (((ωm * dt : ℝ) : ℂ) • matQL T₁ T₂) ^ (r + 1) =
      Matrix.of fun i j : Fin 4 ↦
        if i = 0 ∧ j = 3 then (((ωm * dt / T₁) * (ωm * (dt / T₂)) ^ r : ℝ) : ℂ)
        else if i = 3 ∧ j = 3 then (((ωm * (dt / T₂)) ^ (r + 1) : ℝ) : ℂ)
        else 0 := by
  dsimp only
  set m := gregorySteps p
  set ωm := Quadrature.gregoryWeight p m
  rw [smul_pow, matQL_pow_succ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, ← inv_pow, mul_pow, pow_succ] <;>
    ring

private lemma sum_smul_matQL_pow {p : ℕ} (hp : 2 ≤ p) (dt T₁ T₂ : ℝ) :
    let m := gregorySteps p
    let qStep : Matrix (Fin 4) (Fin 4) ℂ :=
      ((Quadrature.gregoryWeight p m * dt : ℝ) : ℂ) • matQL T₁ T₂
    (∑ r : Fin p, qStep ^ r.1) =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 3 => (gregoryStabilityC p dt T₁ T₂ : ℂ)
        | 1, 1 => 1
        | 2, 2 => 1
        | 3, 3 => (gregoryStabilityB p dt T₂ : ℂ)
        | _, _ => 0 := by
  dsimp only
  have hp1 : p = (p - 1) + 1 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, hp1⟩
  ext i j
  rw [Fin.sum_univ_succ, Matrix.add_apply, Matrix.sum_apply, gregoryStabilityC_def,
    gregoryStabilityB_def]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero]
  simp_rw [smul_matQL_pow_succ]
  fin_cases i <;> fin_cases j <;> simp

private lemma sSum_mul_apply (C B : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 4) :
    ((Matrix.of fun i j : Fin 4 ↦
      match i.1, j.1 with
      | 0, 0 => (1 : ℂ)
      | 0, 3 => C
      | 1, 1 => 1
      | 2, 2 => 1
      | 3, 3 => B
      | _, _ => 0) * M) α β =
      match α.1 with
      | 0 => M 0 β + C * M 3 β
      | 1 => M 1 β
      | 2 => M 2 β
      | _ => B * M 3 β := by
  fin_cases α <;> fin_cases β <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- **Appendix B block reduction**: for `2 ≤ p`, each `4 × 4` amplification block `A_k` of the
`p`-th order Gregory NPI scheme equals `MatrixPolynomial.blockCompanion4Block b (ς (2p - 3)) d k`.
-/
theorem gregoryAmplificationBlock_eq_blockCompanion4Block {p : ℕ} (hp : 2 ≤ p)
    (dt T₁ T₂ : ℝ) (ς : ℕ → ℂ) (k : Fin (gregorySteps p)) :
    gregoryAmplificationBlock p dt T₁ T₂ ς k =
      MatrixPolynomial.blockCompanion4Block
        (gregoryAmplificationB p dt T₁ T₂ ς) (ς (gregorySteps p))
        (gregoryAmplificationD p dt T₂ ς) k := by
  have hp1 : p = (p - 1) + 1 := by omega
  have hpow_dt : dt ^ p = dt * dt ^ (p - 1) := by
    calc dt ^ p = dt ^ ((p - 1) + 1) := by rw [← hp1]
    _ = dt * dt ^ (p - 1) := pow_succ' dt (p - 1)
  have hpow_T₂ : (T₂ : ℂ) ^ p = (T₂ : ℂ) * (T₂ : ℂ) ^ (p - 1) := by
    calc (T₂ : ℂ) ^ p = (T₂ : ℂ) ^ ((p - 1) + 1) := by rw [← hp1]
    _ = (T₂ : ℂ) * (T₂ : ℂ) ^ (p - 1) := pow_succ' (T₂ : ℂ) (p - 1)
  have hpow_ω : Quadrature.gregoryWeight p (gregorySteps p) ^ p =
      Quadrature.gregoryWeight p (gregorySteps p) *
        Quadrature.gregoryWeight p (gregorySteps p) ^ (p - 1) := by
    calc Quadrature.gregoryWeight p (gregorySteps p) ^ p
        = Quadrature.gregoryWeight p (gregorySteps p) ^ ((p - 1) + 1) := by rw [← hp1]
      _ = Quadrature.gregoryWeight p (gregorySteps p) *
            Quadrature.gregoryWeight p (gregorySteps p) ^ (p - 1) := pow_succ' _ (p - 1)
  have hsum := sum_smul_matQL_pow hp dt T₁ T₂
  dsimp only at hsum
  ext α β
  rw [gregoryAmplificationBlock_def, MatrixPolynomial.blockCompanion4Block_def,
    gregoryAmplificationB_def, gregoryAmplificationD_def, gregoryAmplificationDReal_def]
  dsimp only
  rw [hsum]
  have hqp : (((Quadrature.gregoryWeight p (gregorySteps p) * dt : ℝ) : ℂ) • matQL T₁ T₂) ^ p =
      (((Quadrature.gregoryWeight p (gregorySteps p) * dt : ℝ) : ℂ) • matQL T₁ T₂) ^
        ((p - 1) + 1) := by rw [← hp1]
  rw [hqp, smul_matQL_pow_succ]
  simp only [Matrix.add_apply, Matrix.of_apply, sSum_mul_apply]
  fin_cases α <;> fin_cases β <;>
    by_cases hkm : k.1 + 1 = gregorySteps p <;> by_cases hk0 : k.1 = 0 <;>
    simp only [hkm] <;>
    simp [hk0, mul_pow, inv_pow, hpow_dt, hpow_T₂, hpow_ω, div_eq_mul_inv] <;>
    ring

/-- **Full `(2p - 3)`-step block companion equivalence**: `gregoryAmplificationMatrix p dt T₁ T₂ ς`
coincides with `MatrixPolynomial.blockCompanion4`. -/
theorem gregoryAmplificationMatrix_eq_blockCompanion4 {p : ℕ} (hp : 2 ≤ p)
    (dt T₁ T₂ : ℝ) (ς : ℕ → ℂ) :
    gregoryAmplificationMatrix p dt T₁ T₂ ς =
      MatrixPolynomial.blockCompanion4
        (gregoryAmplificationB p dt T₁ T₂ ς) (ς (gregorySteps p))
        (gregoryAmplificationD p dt T₂ ς) := by
  rw [gregoryAmplificationMatrix_def, MatrixPolynomial.blockCompanion4_def]
  congr 1
  exact funext (gregoryAmplificationBlock_eq_blockCompanion4Block hp dt T₁ T₂ ς)

/-- **Stability polynomial identification**: for `2 ≤ p`, `gregoryStabilityPoly p dt T₂ ς` is the
scalar companion polynomial
`MatrixPolynomial.scalarCompanionPoly (gregoryAmplificationD p dt T₂ ς)`. -/
theorem gregoryStabilityPoly_eq_scalarCompanionPoly {p : ℕ} (hp : 2 ≤ p)
    (dt T₂ : ℝ) (ς : ℕ → ℂ) :
    gregoryStabilityPoly p dt T₂ ς =
      MatrixPolynomial.scalarCompanionPoly (gregoryAmplificationD p dt T₂ ς) := by
  set m := gregorySteps p
  have hm : 1 ≤ m := by dsimp [m]; rw [gregorySteps_def]; omega
  rw [gregoryStabilityPoly_def, MatrixPolynomial.scalarCompanionPoly_def]
  simp only [gregoryAmplificationD_def, gregoryAmplificationDReal_def, Complex.ofReal_add,
    Polynomial.C_add, add_mul, Finset.sum_add_distrib]
  have hsum1 :
      (∑ k : Fin m,
          Polynomial.C (((Quadrature.gregoryWeight p (m - 1 - k.1) *
            gregoryStabilityB p dt T₂ * (dt / T₂) * Complex.normSq (ς (k.1 + 1)) : ℝ) : ℂ)) *
          Polynomial.X ^ (m - 1 - k.1)) =
        ∑ j ∈ Finset.Icc 1 m,
          Polynomial.C (((Quadrature.gregoryWeight p (m - j) *
            gregoryStabilityB p dt T₂ * (dt / T₂) * Complex.normSq (ς j) : ℝ) : ℂ)) *
          Polynomial.X ^ (m - j) := by
    refine Finset.sum_bij (fun k _ ↦ k.1 + 1)
      (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, k.2⟩)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_Icc.mp hj; dsimp; omega⟩)
      (fun k _ ↦ ?_)
    have hsub : m - (k.1 + 1) = m - 1 - k.1 := by omega
    rw [hsub]
  have hsum2 :
      (∑ k : Fin m,
          Polynomial.C (((if k.1 = 0 then (Quadrature.gregoryWeight p m) ^ p * (dt / T₂) ^ p
            else 0 : ℝ) : ℂ)) * Polynomial.X ^ (m - 1 - k.1)) =
        Polynomial.C (((Quadrature.gregoryWeight p m) ^ p * (dt / T₂) ^ p : ℝ) : ℂ) *
          Polynomial.X ^ (m - 1) := by
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro k _ hk
      have hne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hsum3 :
      (∑ k : Fin m,
          Polynomial.C (((if k.1 + 1 = m then gregoryStabilityB p dt T₂ * Complex.normSq (ς m)
            else 0 : ℝ) : ℂ)) * Polynomial.X ^ (m - 1 - k.1)) =
        Polynomial.C (((gregoryStabilityB p dt T₂ * Complex.normSq (ς m) : ℝ) : ℂ)) := by
    rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · have hcond : (⟨m - 1, by omega⟩ : Fin m).1 + 1 = m := by dsimp; omega
      simp [hcond]
    · intro k _ hk
      have hne : k.1 + 1 ≠ m := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum1, hsum2, hsum3]
  abel

/-- **Characteristic polynomial factorization (`Appendices A–B`)**: for `2 ≤ p`,
`\det(\lambda I - \mathcal{M}^{(p)})` factors into `(\lambda^{2p-3} - 1)`,
`(\lambda^{2p-3} - \overline{\varsigma^{(p)}(2p-3)})`,
`(\lambda^{2p-3} - \varsigma^{(p)}(2p-3))`, and `gregoryStabilityPoly p dt T₂ ς`. -/
theorem charpoly_gregoryAmplificationMatrix {p : ℕ} (hp : 2 ≤ p) (dt T₁ T₂ : ℝ) (ς : ℕ → ℂ) :
    (gregoryAmplificationMatrix p dt T₁ T₂ ς).charpoly =
      (Polynomial.X ^ gregorySteps p - 1) *
        (Polynomial.X ^ gregorySteps p - Polynomial.C (star (ς (gregorySteps p)))) *
        (Polynomial.X ^ gregorySteps p - Polynomial.C (ς (gregorySteps p))) *
        gregoryStabilityPoly p dt T₂ ς := by
  have hm : 1 ≤ gregorySteps p := by rw [gregorySteps_def]; omega
  rw [gregoryAmplificationMatrix_eq_blockCompanion4 hp,
    MatrixPolynomial.charpoly_blockCompanion4 hm,
    gregoryStabilityPoly_eq_scalarCompanionPoly hp]

/-- **Theorem 5.2 (`Section 5.3`, `main.tex:801-816`)**: for any order `p ≥ 2`, if
`|\varsigma^{(p)}(2p - 3)| ≤ 1` and every complex root `z` of `gregoryStabilityPoly p dt T₂ ς`
satisfies `‖z‖ < 1`, then the `(2p - 3)`-step amplification matrix `gregoryAmplificationMatrix`
is uniformly power-bounded. -/
theorem thm_order_p_stable {p : ℕ} (hp : 2 ≤ p) (dt T₁ T₂ : ℝ)
    {ς : ℕ → ℂ} (hς : ‖ς (gregorySteps p)‖ ≤ 1)
    (hroots : ∀ z : ℂ, (gregoryStabilityPoly p dt T₂ ς).eval z = 0 → ‖z‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, ‖(gregoryAmplificationMatrix p dt T₁ T₂ ς) ^ n‖ ≤ C) ∧
      (∀ (n : ℕ) (v : Fin (gregorySteps p) × Fin 4 → ℂ),
        ‖((gregoryAmplificationMatrix p dt T₁ T₂ ς) ^ n) *ᵥ v‖ ≤ C * ‖v‖) := by
  have hm : 1 ≤ gregorySteps p := by rw [gregorySteps_def]; omega
  rw [gregoryAmplificationMatrix_eq_blockCompanion4 hp]
  refine MatrixPolynomial.powerBounded_blockCompanion4 hm _ hς _ ?_
  rwa [← gregoryStabilityPoly_eq_scalarCompanionPoly hp]

/-- **Theorem 5.1 (`Section 5.2`, `main.tex:767-781`)**: instantiation of `thm_order_p_stable` at
`p = 4` (`gregorySteps 4 = 5`, fifth-degree stability polynomial). -/
theorem thm_order_4_stable (dt T₁ T₂ : ℝ)
    {ς : ℕ → ℂ} (hς : ‖ς 5‖ ≤ 1)
    (hroots : ∀ z : ℂ, (gregoryStabilityPoly 4 dt T₂ ς).eval z = 0 → ‖z‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, ‖(gregoryAmplificationMatrix 4 dt T₁ T₂ ς) ^ n‖ ≤ C) ∧
      (∀ (n : ℕ) (v : Fin 5 × Fin 4 → ℂ),
        ‖((gregoryAmplificationMatrix 4 dt T₁ T₂ ς) ^ n) *ᵥ v‖ ≤ C * ‖v‖) :=
  thm_order_p_stable (by decide : 2 ≤ 4) dt T₁ T₂ hς hroots

/-! ### 5. Nonnegative-Coefficient Root Criterion, Sharpness, and Order-4 Witnesses -/

private lemma gregoryWeight_pos_of_le_nine {p j : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    (hj : j < 2 * p - 2) : 0 < Quadrature.gregoryWeight p j := by
  have hpos := Quadrature.isPositive_gregoryUnitRule hp2 hp9 ⟨j, hj⟩
  rw [Quadrature.gregoryUnitRule_weights] at hpos
  have hden : (0 : ℝ) < ((2 * p - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (div_pos_iff_of_pos_right hden).mp hpos

private lemma gregorySteps_sub_lt {p j : ℕ} (hj : j < gregorySteps p) :
    gregorySteps p - 1 - j < 2 * p - 2 := by
  rw [gregorySteps_def] at hj ⊢
  omega

/-- Nonnegativity of all scalar recurrence coefficients `d_k` for orders `2 ≤ p ≤ 9` when
`0 ≤ \Delta t` and `0 < T_2`. -/
theorem gregoryAmplificationDReal_nonneg {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    {dt T₂ : ℝ} (hdt : 0 ≤ dt) (hT₂ : 0 < T₂) (ς : ℕ → ℂ) (k : Fin (gregorySteps p)) :
    0 ≤ gregoryAmplificationDReal p dt T₂ ς k := by
  rw [gregoryAmplificationDReal_def, gregoryStabilityB_def]
  have hm_lt : gregorySteps p < 2 * p - 2 := by rw [gregorySteps_def]; omega
  have hωm : 0 < Quadrature.gregoryWeight p (gregorySteps p) :=
    gregoryWeight_pos_of_le_nine hp2 hp9 hm_lt
  have hωk : 0 < Quadrature.gregoryWeight p (gregorySteps p - 1 - k.1) :=
    gregoryWeight_pos_of_le_nine hp2 hp9 (gregorySteps_sub_lt k.2)
  have hq : 0 ≤ dt / T₂ := div_nonneg hdt hT₂.le
  have hB : 0 ≤ ∑ r : Fin p, (Quadrature.gregoryWeight p (gregorySteps p) * (dt / T₂)) ^ r.1 :=
    Finset.sum_nonneg fun r _ ↦ pow_nonneg (mul_nonneg hωm.le hq) r.1
  have hns1 : 0 ≤ Complex.normSq (ς (k.1 + 1)) := Complex.normSq_nonneg _
  have hnsm : 0 ≤ Complex.normSq (ς (gregorySteps p)) := Complex.normSq_nonneg _
  have ht1 : 0 ≤ Quadrature.gregoryWeight p (gregorySteps p - 1 - k.1) *
      (∑ r : Fin p, (Quadrature.gregoryWeight p (gregorySteps p) * (dt / T₂)) ^ r.1) *
      (dt / T₂) * Complex.normSq (ς (k.1 + 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hωk.le hB) hq) hns1
  have ht2 : 0 ≤ if k.1 = 0 then
      (Quadrature.gregoryWeight p (gregorySteps p)) ^ p * (dt / T₂) ^ p else 0 := by
    split_ifs <;> positivity
  have ht3 : 0 ≤ if k.1 + 1 = gregorySteps p then
      (∑ r : Fin p, (Quadrature.gregoryWeight p (gregorySteps p) * (dt / T₂)) ^ r.1) *
        Complex.normSq (ς (gregorySteps p)) else 0 := by
    split_ifs <;> [exact mul_nonneg hB hnsm; exact le_rfl]
  linarith

/-- Evaluation of `gregoryStabilityPoly p dt T₂ ς` at `\lambda = 1` equals
`1 - \sum_{k=0}^{2p-4} d_k`. -/
theorem eval_one_gregoryStabilityPoly {p : ℕ} (hp : 2 ≤ p) (dt T₂ : ℝ) (ς : ℕ → ℂ) :
    (gregoryStabilityPoly p dt T₂ ς).eval 1 =
      ((1 - ∑ k : Fin (gregorySteps p), gregoryAmplificationDReal p dt T₂ ς k : ℝ) : ℂ) := by
  rw [gregoryStabilityPoly_eq_scalarCompanionPoly hp, MatrixPolynomial.scalarCompanionPoly_eval]
  simp only [one_pow, mul_one, gregoryAmplificationD_def, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_sum]

/-- **Schur open-unit-disk criterion for orders `2 ≤ p ≤ 9`**: when `0 ≤ \Delta t` and `0 < T_2`,
every complex root of `gregoryStabilityPoly p dt T₂ ς` satisfies `‖z‖ < 1` if and only if
`0 < \mathrm{Re}(P_{\mathrm{stab}}^{(p)}(1))`. -/
theorem forall_norm_lt_one_gregoryStabilityPoly_iff {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    {dt T₂ : ℝ} (hdt : 0 ≤ dt) (hT₂ : 0 < T₂) (ς : ℕ → ℂ) :
    (∀ z : ℂ, (gregoryStabilityPoly p dt T₂ ς).eval z = 0 → ‖z‖ < 1) ↔
      0 < ((gregoryStabilityPoly p dt T₂ ς).eval 1).re := by
  have hm : 1 ≤ gregorySteps p := by rw [gregorySteps_def]; omega
  rw [gregoryStabilityPoly_eq_scalarCompanionPoly hp2]
  have hiff := MatrixPolynomial.forall_norm_lt_one_iff_eval_one_pos_scalarCompanionPoly_of_nonneg hm
    (gregoryAmplificationDReal p dt T₂ ς)
    (gregoryAmplificationDReal_nonneg hp2 hp9 hdt hT₂ ς)
  have heq_d : (fun k : Fin (gregorySteps p) ↦ (gregoryAmplificationDReal p dt T₂ ς k : ℂ)) =
      gregoryAmplificationD p dt T₂ ς := rfl
  rw [heq_d] at hiff
  rw [hiff, ← gregoryStabilityPoly_eq_scalarCompanionPoly hp2, eval_one_gregoryStabilityPoly hp2,
    Complex.ofReal_re]

/-- **Sharpness at the `\lambda = 1` stability boundary (`2 ≤ p ≤ 9`)**: when `0 < \Delta t`,
`0 < T_1`, `0 < T_2`, and `(gregoryStabilityPoly p dt T₂ ς).eval 1 = 0`, all roots satisfy
`‖z‖ ≤ 1`, yet `(gregoryAmplificationMatrix p dt T₁ T₂ ς) ^ n` is unbounded. -/
theorem unbounded_gregoryAmplificationMatrix_of_eval_one_eq_zero {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    {dt T₁ T₂ : ℝ} (hdt : 0 < dt) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (ς : ℕ → ℂ)
    (heval1 : (gregoryStabilityPoly p dt T₂ ς).eval 1 = 0) :
    (∀ z : ℂ, (gregoryStabilityPoly p dt T₂ ς).eval z = 0 → ‖z‖ ≤ 1) ∧
      ∀ M : ℝ, ∃ n : ℕ, M < ‖(gregoryAmplificationMatrix p dt T₁ T₂ ς) ^ n‖ := by
  have hm : 1 ≤ gregorySteps p := by rw [gregorySteps_def]; omega
  have hsum_d : ∑ k : Fin (gregorySteps p), gregoryAmplificationDReal p dt T₂ ς k = 1 := by
    have hre := congrArg Complex.re heval1
    rw [eval_one_gregoryStabilityPoly hp2, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hd_spec :=
    MatrixPolynomial.eval_one_eq_zero_and_norm_le_one_scalarCompanionPoly_of_sum_eq_one
      hm (gregoryAmplificationDReal p dt T₂ ς)
      (gregoryAmplificationDReal_nonneg hp2 hp9 hdt.le hT₂ ς) hsum_d
  have hsum_dC : ∑ k : Fin (gregorySteps p), gregoryAmplificationD p dt T₂ ς k = 1 := by
    simp only [gregoryAmplificationD_def]
    exact_mod_cast hsum_d
  have hm_lt : gregorySteps p < 2 * p - 2 := by rw [gregorySteps_def]; omega
  have hωm : 0 < Quadrature.gregoryWeight p (gregorySteps p) :=
    gregoryWeight_pos_of_le_nine hp2 hp9 hm_lt
  have hC : 0 ≤ gregoryStabilityC p dt T₁ T₂ := by
    rw [gregoryStabilityC_def]
    exact Finset.sum_nonneg fun j _ ↦ by positivity
  have hb_re_nonneg : ∀ k : Fin (gregorySteps p),
      0 ≤ (gregoryAmplificationB p dt T₁ T₂ ς k).re := fun k ↦ by
    rw [gregoryAmplificationB_def]
    have hωk : 0 < Quadrature.gregoryWeight p (gregorySteps p - 1 - k.1) :=
      gregoryWeight_pos_of_le_nine hp2 hp9 (gregorySteps_sub_lt k.2)
    have hns1 := Complex.normSq_nonneg (ς (k.1 + 1))
    have hnsm := Complex.normSq_nonneg (ς (gregorySteps p))
    simp only [Complex.add_re, Complex.ofReal_re]
    have ht1 : 0 ≤ Quadrature.gregoryWeight p (gregorySteps p - 1 - k.1) *
        (dt / T₁ + dt / T₂ * Complex.normSq (ς (k.1 + 1)) * gregoryStabilityC p dt T₁ T₂) :=
      mul_nonneg hωk.le (add_nonneg (div_nonneg hdt.le hT₁.le)
        (mul_nonneg (mul_nonneg (div_nonneg hdt.le hT₂.le) hns1) hC))
    have hif (c : Prop) [Decidable c] (x : ℝ) (hx : 0 ≤ x) :
        0 ≤ (if c then (x : ℂ) else 0).re := by
      split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re, le_refl, hx]
    have ht2 := hif (k.1 = 0)
      ((Quadrature.gregoryWeight p (gregorySteps p) * dt) ^ p / (T₁ * T₂ ^ (p - 1))) (by positivity)
    have ht3 := hif (k.1 + 1 = gregorySteps p)
      (Complex.normSq (ς (gregorySteps p)) * gregoryStabilityC p dt T₁ T₂) (mul_nonneg hnsm hC)
    linarith
  have hb0_re_pos : 0 < (gregoryAmplificationB p dt T₁ T₂ ς ⟨0, hm⟩).re := by
    rw [gregoryAmplificationB_def]
    have hωk := gregoryWeight_pos_of_le_nine hp2 hp9 (gregorySteps_sub_lt hm)
    have hns1 := Complex.normSq_nonneg (ς 1)
    have hnsm := Complex.normSq_nonneg (ς (gregorySteps p))
    simp only [↓reduceIte, Complex.add_re, Complex.ofReal_re]
    have ht1 : 0 < Quadrature.gregoryWeight p (gregorySteps p - 1 - 0) *
        (dt / T₁ + dt / T₂ * Complex.normSq (ς (0 + 1)) * gregoryStabilityC p dt T₁ T₂) :=
      mul_pos hωk (add_pos_of_pos_of_nonneg (div_pos hdt hT₁)
        (mul_nonneg (mul_nonneg (div_nonneg hdt.le hT₂.le) hns1) hC))
    have ht2 : 0 ≤ (Quadrature.gregoryWeight p (gregorySteps p) * dt) ^ p /
        (T₁ * T₂ ^ (p - 1)) := by positivity
    have ht3 : 0 ≤ (if 0 + 1 = gregorySteps p then
        ((Complex.normSq (ς (gregorySteps p)) * gregoryStabilityC p dt T₁ T₂ : ℝ) : ℂ)
        else 0).re := by
      split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re, le_refl, mul_nonneg hnsm hC]
    linarith
  have hb_sum_ne : ∑ k : Fin (gregorySteps p), gregoryAmplificationB p dt T₁ T₂ ς k ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.re_sum, Complex.zero_re] at hre
    have hpos : 0 < ∑ k : Fin (gregorySteps p), (gregoryAmplificationB p dt T₁ T₂ ς k).re :=
      Finset.sum_pos' (fun k _ ↦ hb_re_nonneg k) ⟨⟨0, hm⟩, Finset.mem_univ _, hb0_re_pos⟩
    linarith
  refine ⟨?_, ?_⟩
  · rw [gregoryStabilityPoly_eq_scalarCompanionPoly hp2]
    exact hd_spec.2
  · rw [gregoryAmplificationMatrix_eq_blockCompanion4 hp2]
    exact (MatrixPolynomial.unbounded_blockCompanion4_of_sum_eq_one hm _ _ _ hsum_dC hb_sum_ne).2

/-- **Sharpness of the flow-factor bound `|\varsigma^{(p)}(2p - 3)| ≤ 1`**: for any `p ≥ 2`,
if `1 < ‖ς (gregorySteps p)‖`, then `(gregoryAmplificationMatrix p dt T₁ T₂ ς) ^ n` is unbounded.
-/
theorem unbounded_gregoryAmplificationMatrix_of_one_lt_norm {p : ℕ} (hp : 2 ≤ p)
    (dt T₁ T₂ : ℝ) {ς : ℕ → ℂ} (hς : 1 < ‖ς (gregorySteps p)‖) :
    ∀ M : ℝ, ∃ n : ℕ, M < ‖(gregoryAmplificationMatrix p dt T₁ T₂ ς) ^ n‖ := by
  have hm : 1 ≤ gregorySteps p := by rw [gregorySteps_def]; omega
  rw [gregoryAmplificationMatrix_eq_blockCompanion4 hp]
  set b := gregoryAmplificationB p dt T₁ T₂ ς
  set d := gregoryAmplificationD p dt T₂ ς
  set ςm := ς (gregorySteps p)
  let M₀ := MatrixPolynomial.blockCompanion4 b ςm d
  let v₀ : Fin (gregorySteps p) × Fin 4 → ℂ := fun q ↦ if q = (⟨0, hm⟩, 2) then 1 else 0
  have hmul_zero : ∀ u : Fin (gregorySteps p) × Fin 4 → ℂ,
      (M₀ *ᵥ u) (⟨0, hm⟩, 2) = ςm * u (⟨gregorySteps p - 1, by omega⟩, 2) := by
    intro u
    dsimp [M₀]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      MatrixPolynomial.blockCompanion4_apply, ↓reduceIte,
      MatrixPolynomial.blockCompanion4Block_apply, Fin.val_two]
    rw [Finset.sum_eq_single ⟨gregorySteps p - 1, by omega⟩]
    · have hcond : (⟨gregorySteps p - 1, by omega⟩ : Fin (gregorySteps p)).1 + 1 =
          gregorySteps p := by dsimp; omega
      simp [hcond, Fin.sum_univ_four]
    · intro j _ hj
      have hne : j.1 + 1 ≠ gregorySteps p := fun h ↦ hj (Fin.ext (by dsimp; omega))
      simp [hne, Fin.sum_univ_four]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hmul_succ : ∀ (u : Fin (gregorySteps p) × Fin 4 → ℂ) (k : ℕ)
      (hk : k + 1 < gregorySteps p),
      (M₀ *ᵥ u) (⟨k + 1, hk⟩, 2) = u (⟨k, by omega⟩, 2) := by
    intro u k hk
    dsimp [M₀]
    have hne0 : (⟨k + 1, hk⟩ : Fin (gregorySteps p)).1 ≠ 0 := Nat.succ_ne_zero k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      MatrixPolynomial.blockCompanion4_apply, hne0, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp
    · intro j _ hj
      have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      simp [hne.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hstep : ∀ (t : ℕ) (r : Fin (gregorySteps p)),
      ((M₀ ^ (t * gregorySteps p + r.1)) *ᵥ v₀) (r, 2) = ςm ^ t := by
    intro t
    induction t with
    | zero =>
      intro r
      obtain ⟨k, hk⟩ := r
      induction k with
      | zero => simp [v₀]
      | succ k ih =>
        rw [zero_mul, zero_add, pow_succ', ← Matrix.mulVec_mulVec, hmul_succ]
        simpa using ih (by omega)
    | succ t ih =>
      intro r
      obtain ⟨k, hk⟩ := r
      induction k with
      | zero =>
        have hexp : (t + 1) * gregorySteps p + 0 =
            (t * gregorySteps p + (gregorySteps p - 1)) + 1 := by
          rw [Nat.add_mul, one_mul, add_zero]; omega
        rw [hexp, pow_succ', ← Matrix.mulVec_mulVec, hmul_zero,
          ih ⟨gregorySteps p - 1, by omega⟩, pow_succ']
      | succ k ih_k =>
        have hexp : (t + 1) * gregorySteps p + (k + 1) =
            ((t + 1) * gregorySteps p + k) + 1 := by omega
        rw [hexp, pow_succ', ← Matrix.mulVec_mulVec, hmul_succ]
        exact ih_k (by omega)
  have hv₀_le : ‖v₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q ↦ by
    dsimp [v₀]; split_ifs <;> simp
  have hcard : (Fintype.card (Fin (gregorySteps p) × Fin 4) : ℝ) = 4 * gregorySteps p := by
    simp [Fintype.card_prod]; ring
  have hsqrt_pos : 0 < Real.sqrt (4 * gregorySteps p) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 4 * gregorySteps p))
  intro M
  obtain ⟨q, hq⟩ := exists_nat_gt ((max M 0 * Real.sqrt (4 * gregorySteps p)) / (‖ςm‖ - 1))
  refine ⟨q * gregorySteps p, ?_⟩
  let x : EuclideanSpace ℂ (Fin (gregorySteps p) × Fin 4) := WithLp.toLp 2 v₀
  have hx_le : ‖x‖ ≤ Real.sqrt (4 * gregorySteps p) := by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by positivity), ← hcard]
    exact (Finset.sum_le_sum fun q' _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm v₀ q').trans hv₀_le) 2).trans_eq (by simp)
  have h1 : ‖((M₀ ^ (q * gregorySteps p)) *ᵥ v₀) (⟨0, hm⟩, 2)‖ ≤
      Real.sqrt (4 * gregorySteps p) * ‖M₀ ^ (q * gregorySteps p)‖ := by
    have hop := (M₀ ^ (q * gregorySteps p)).l2_opNorm_mulVec x
    refine (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin (gregorySteps p) × Fin 4) ℂ).symm
      ((M₀ ^ (q * gregorySteps p)) *ᵥ x.ofLp)) (⟨0, hm⟩, 2)).trans ?_
    calc
      ‖(EuclideanSpace.equiv (Fin (gregorySteps p) × Fin 4) ℂ).symm
          ((M₀ ^ (q * gregorySteps p)) *ᵥ x.ofLp)‖
        ≤ ‖M₀ ^ (q * gregorySteps p)‖ * ‖x‖ := hop
      _ ≤ ‖M₀ ^ (q * gregorySteps p)‖ * Real.sqrt (4 * gregorySteps p) :=
          mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
      _ = Real.sqrt (4 * gregorySteps p) * ‖M₀ ^ (q * gregorySteps p)‖ := by ring
  have hpow_ge : 1 + (q : ℝ) * (‖ςm‖ - 1) ≤ ‖ςm‖ ^ q := by
    simpa [add_comm] using one_add_mul_le_pow (by linarith [norm_nonneg ςm] : (-2 : ℝ) ≤ ‖ςm‖ - 1) q
  have hsub_pos : 0 < ‖ςm‖ - 1 := sub_pos.mpr hς
  have hq_mul : max M 0 * Real.sqrt (4 * gregorySteps p) < (q : ℝ) * (‖ςm‖ - 1) :=
    (div_lt_iff₀ hsub_pos).mp hq
  have hval := hstep q ⟨0, hm⟩
  rw [add_zero] at hval
  rw [hval, norm_pow] at h1
  have hM_le : M ≤ max M 0 := le_max_left M 0
  have hsqrt_ge : 1 ≤ Real.sqrt (4 * gregorySteps p) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ 4 * gregorySteps p))
  nlinarith

private lemma gregoryWeight_4_vals :
    Quadrature.gregoryWeight 4 0 = 3 / 8 ∧ Quadrature.gregoryWeight 4 1 = 7 / 6 ∧
      Quadrature.gregoryWeight 4 2 = 23 / 24 ∧ Quadrature.gregoryWeight 4 3 = 23 / 24 ∧
      Quadrature.gregoryWeight 4 4 = 7 / 6 ∧ Quadrature.gregoryWeight 4 5 = 3 / 8 := by
  have hw0 : Quadrature.gregoryWeight 4 0 = 3 / 8 := by
    simpa using congrFun Quadrature.gregoryWeight_table_four 0
  have hw1 : Quadrature.gregoryWeight 4 1 = 7 / 6 := by
    simpa using congrFun Quadrature.gregoryWeight_table_four 1
  have hw2 : Quadrature.gregoryWeight 4 2 = 23 / 24 := by
    simpa using congrFun Quadrature.gregoryWeight_table_four 2
  have hs (j : ℕ) (hj : j ≤ 2 * 4 - 3) :=
    Quadrature.gregoryWeight_symm (p := 4) (j := j) (by decide) hj
  exact ⟨hw0, hw1, hw2, by simpa using (hs 2 (by decide)).trans hw2,
    by simpa using (hs 1 (by decide)).trans hw1, by simpa using (hs 0 (by decide)).trans hw0⟩

private lemma sum_gregoryAmplificationDReal_4 (dt T₂ : ℝ) (ς : ℕ → ℂ) :
    ∑ k : Fin (gregorySteps 4), gregoryAmplificationDReal 4 dt T₂ ς k =
      let B := gregoryStabilityB 4 dt T₂
      let q := dt / T₂
      (7 / 6 : ℝ) * B * q * Complex.normSq (ς 1) + (3 / 8 : ℝ) ^ 4 * q ^ 4 +
        (23 / 24 : ℝ) * B * q * Complex.normSq (ς 2) +
        (23 / 24 : ℝ) * B * q * Complex.normSq (ς 3) +
        (7 / 6 : ℝ) * B * q * Complex.normSq (ς 4) +
        ((3 / 8 : ℝ) * B * q * Complex.normSq (ς 5) + B * Complex.normSq (ς 5)) := by
  rcases gregoryWeight_4_vals with ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩
  have heq : ∑ k : Fin (gregorySteps 4), gregoryAmplificationDReal 4 dt T₂ ς k =
      ∑ k : Fin 5,
        (Quadrature.gregoryWeight 4 (4 - k.1) * gregoryStabilityB 4 dt T₂ * (dt / T₂) *
            Complex.normSq (ς (k.1 + 1)) +
          (if k.1 = 0 then (Quadrature.gregoryWeight 4 5) ^ 4 * (dt / T₂) ^ 4 else 0) +
          (if k.1 + 1 = 5 then
            gregoryStabilityB 4 dt T₂ * Complex.normSq (ς 5) else 0)) := by
    simp only [gregoryAmplificationDReal_def]; rfl
  rw [heq, Fin.sum_univ_five]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
  rw [hw0, hw1, hw2, hw3, hw4, hw5]
  ring

/-- **Concrete fourth-order stable witness (`Section 5.2`)**: for the single-qubit model with
`\Omega = 0`, `T_1 = 1/2`, `T_2 = 1`, `\Delta t = 1/10`, and fourth-order implicit Magnus flow
factors `\varsigma(k) = \varsigma^{(4,1)}(A(k))`, all roots of `gregoryStabilityPoly 4 (1/10) 1 ς`
lie in the open unit disk `‖z‖ < 1` and `gregoryAmplificationMatrix 4 (1/10) (1/2) 1 ς` is
uniformly power-bounded. -/
theorem exists_stable_order4_witness :
    let ς : ℕ → ℂ := fun k ↦ flowFactorOrder4 false (qubitTestA 0 (1 / 2) 1 (1 / 10) k)
    ‖ς 5‖ ≤ 1 ∧
      (∀ z : ℂ, (gregoryStabilityPoly 4 (1 / 10) 1 ς).eval z = 0 → ‖z‖ < 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ n : ℕ, ‖(gregoryAmplificationMatrix 4 (1 / 10) (1 / 2) 1 ς) ^ n‖ ≤ C) ∧
        (∀ (n : ℕ) (v : Fin 5 × Fin 4 → ℂ),
          ‖((gregoryAmplificationMatrix 4 (1 / 10) (1 / 2) 1 ς) ^ n) *ᵥ v‖ ≤ C * ‖v‖) := by
  dsimp only
  set ς : ℕ → ℂ := fun k ↦ flowFactorOrder4 false (qubitTestA 0 (1 / 2) 1 (1 / 10) k)
  have hς_le : ∀ k : ℕ, ‖ς k‖ ≤ 1 := fun k ↦
    norm_flowFactorOrder4_false_le_one
      (re_qubitTestA_nonpos 0 (by norm_num) (by norm_num) (by norm_num) k)
  have hns_le : ∀ k : ℕ, Complex.normSq (ς k) ≤ 1 := fun k ↦ by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (ς k), hς_le k]
  have hns5 : Complex.normSq (ς 5) ≤ 1 / 4 := by
    have hz5 : qubitTestA 0 (1 / 2) 1 (1 / 10) 5 = (-3 / 4 : ℂ) := by
      rw [qubitTestA_def]; push_cast; ring
    have hς5_eq : ς 5 = flowFactorOrder4 false (-3 / 4 : ℂ) := by
      change flowFactorOrder4 false (qubitTestA 0 (1 / 2) 1 (1 / 10) 5) = _; rw [hz5]
    rw [hς5_eq, flowFactorOrder4_false]
    set s : ℝ := Real.sqrt 3
    have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    set b : ℝ := (4 * s)⁻¹
    have hb_sq : b ^ 2 = (48 : ℝ)⁻¹ := by dsimp [b]; rw [inv_pow, mul_pow, hs_sq]; norm_num
    have hId : Complex.I * (magnusParamD / 4) = (1 / 4 : ℂ) + (b : ℂ) * Complex.I := by
      rw [magnusParamD_def]; apply Complex.ext <;> simp [b, s, div_eq_mul_inv]
    have hId_star : Complex.I * (star magnusParamD / 4) =
        (-1 / 4 : ℂ) + (b : ℂ) * Complex.I := by
      rw [magnusParamD_def]; apply Complex.ext <;> simp [b, s, div_eq_mul_inv]
    rw [hId, hId_star, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul]
    have hz1 : 1 + ((1 / 4 : ℂ) + (b : ℂ) * Complex.I) * (-3 / 4 : ℂ) =
        ((13 / 16 : ℝ) : ℂ) + ((-3 / 4 * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hz2 : 1 - ((-1 / 4 : ℂ) + (b : ℂ) * Complex.I) * (-3 / 4 : ℂ) =
        ((13 / 16 : ℝ) : ℂ) + ((3 / 4 * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hz3 : 1 + ((-1 / 4 : ℂ) + (b : ℂ) * Complex.I) * (-3 / 4 : ℂ) =
        ((19 / 16 : ℝ) : ℂ) + ((-3 / 4 * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hz4 : 1 - ((1 / 4 : ℂ) + (b : ℂ) * Complex.I) * (-3 / 4 : ℂ) =
        ((19 / 16 : ℝ) : ℂ) + ((3 / 4 * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hns_re_im : ∀ x y : ℝ,
        Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I) = x ^ 2 + y ^ 2 := fun x y ↦ by
      simp [Complex.normSq_apply]; ring
    rw [hz1, hz2, hz3, hz4, hns_re_im, hns_re_im, hns_re_im, hns_re_im]
    have hnum : ((13 / 16 : ℝ) ^ 2 + (-3 / 4 * b) ^ 2) * ((13 / 16 : ℝ) ^ 2 + (3 / 4 * b) ^ 2) =
        (43 / 64 : ℝ) ^ 2 := by
      linear_combination (169 / 256 + 9 / 16 * b ^ 2 + 43 / 64) * (9 / 16 * hb_sq)
    have hden : ((19 / 16 : ℝ) ^ 2 + (-3 / 4 * b) ^ 2) * ((19 / 16 : ℝ) ^ 2 + (3 / 4 * b) ^ 2) =
        (91 / 64 : ℝ) ^ 2 := by
      linear_combination (361 / 256 + 9 / 16 * b ^ 2 + 91 / 64) * (9 / 16 * hb_sq)
    rw [hnum, hden]; norm_num
  have hB_val : gregoryStabilityB 4 (1 / 10) 1 = 531947 / 512000 := by
    rw [gregoryStabilityB_def]
    change ∑ k : Fin 4, (Quadrature.gregoryWeight 4 5 * ((1 / 10 : ℝ) / 1)) ^ k.1 = _
    rw [Fin.sum_univ_four, gregoryWeight_4_vals.2.2.2.2.2]; norm_num
  have hsum_lt : ∑ k : Fin (gregorySteps 4), gregoryAmplificationDReal 4 (1 / 10) 1 ς k < 1 := by
    rw [sum_gregoryAmplificationDReal_4, hB_val]
    linarith [hns_le 1, hns_le 2, hns_le 3, hns_le 4, hns5]
  have hroots : ∀ z : ℂ, (gregoryStabilityPoly 4 (1 / 10) 1 ς).eval z = 0 → ‖z‖ < 1 := by
    rw [forall_norm_lt_one_gregoryStabilityPoly_iff (by decide) (by decide)
      (by norm_num) (by norm_num), eval_one_gregoryStabilityPoly (by decide), Complex.ofReal_re]
    linarith
  exact ⟨hς_le 5, hroots, thm_order_4_stable (1 / 10) (1 / 2) 1 (hς_le 5) hroots⟩

/-- **Concrete fourth-order boundary instability witness (`Section 5.2`)**: for `T_1 = T_2 = 1`,
`\Delta t = 1`, and constant flow factor `\varsigma(k) = 1/3` (satisfying `|\varsigma(5)| ≤ 1`),
`\lambda = 1` is a root of `gregoryStabilityPoly 4 1 1 ς` and the amplification matrix powers
`(gregoryAmplificationMatrix 4 1 1 1 ς) ^ n` are unbounded. -/
theorem exists_unstable_order4_witness :
    let ς : ℕ → ℂ := fun _ ↦ (1 / 3 : ℂ)
    ‖ς 5‖ ≤ 1 ∧
      (gregoryStabilityPoly 4 1 1 ς).eval 1 = 0 ∧
      (∀ z : ℂ, (gregoryStabilityPoly 4 1 1 ς).eval z = 0 → ‖z‖ ≤ 1) ∧
      ∀ M : ℝ, ∃ n : ℕ, M < ‖(gregoryAmplificationMatrix 4 1 1 1 ς) ^ n‖ := by
  dsimp only
  set ς : ℕ → ℂ := fun _ ↦ (1 / 3 : ℂ)
  have hς5 : ‖ς 5‖ ≤ 1 := by dsimp [ς]; norm_num
  have hns : ∀ k : ℕ, Complex.normSq (ς k) = 1 / 9 := fun _ ↦ by
    dsimp [ς]; rw [Complex.normSq_apply]; norm_num
  have hB_val : gregoryStabilityB 4 1 1 = 803 / 512 := by
    rw [gregoryStabilityB_def]
    change ∑ k : Fin 4, (Quadrature.gregoryWeight 4 5 * ((1 : ℝ) / 1)) ^ k.1 = _
    rw [Fin.sum_univ_four, gregoryWeight_4_vals.2.2.2.2.2]; norm_num
  have hsum_eq : ∑ k : Fin (gregorySteps 4), gregoryAmplificationDReal 4 1 1 ς k = 1 := by
    rw [sum_gregoryAmplificationDReal_4, hB_val]; simp only [hns]; norm_num
  have heval1 : (gregoryStabilityPoly 4 1 1 ς).eval 1 = 0 := by
    rw [eval_one_gregoryStabilityPoly (by decide), hsum_eq]; norm_num
  have hunb := unbounded_gregoryAmplificationMatrix_of_eval_one_eq_zero (by decide) (by decide)
    (dt := 1) (T₁ := 1) (T₂ := 1) (by norm_num) (by norm_num) (by norm_num) ς heval1
  exact ⟨hς5, heval1, hunb.1, hunb.2⟩

end Papers.arxiv_2606_29002
