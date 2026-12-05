module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Xing, Mengru Wu, Yi Zhang, Guanghui
   Zhang, Jun Gao, Weibing Zhao, Xuhui Zhang, Jinke Ren, Shuguang Cui, "Annotation-Free Indoor
   Radio Mapping via Physics-Informed Trajectory Inference", arXiv:2605.11037 (v1),
   https://arxiv.org/abs/2605.11037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11037.SystemModel
public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.Matrix.Normed

/-!
# Power-Angle-Delay Profile (PADP) Feature Map and Metric Properties

This module formalizes the CSI normalization, Power-Angle-Delay Profile (PADP) feature map
(Equation (4)), and PADP feature distance (Equation (5)) from Section III-A of
`arXiv:2605.11037v1` using Mathlib's Frobenius matrix norm (`Matrix.Norms.Frobenius`) and the
1D unitary DFT matrix `Matrix.unitaryDFT1D`.

## Main declarations

- `Papers.«arxiv-2605.11037».frobenius_norm_eq_sqrt_sum` / `frobenius_norm_sq` /
  `frobenius_norm_mul_unitaryDFT1D_conjTranspose` / `frobenius_norm_unitaryDFT1D`: Frobenius-norm
  and unitary-DFT bridges.
- `Papers.«arxiv-2605.11037».angularDictionary`: angular dictionary `A_q ∈ ℂ^{N_ant × N_a}`.
- `Papers.«arxiv-2605.11037».normalizedCSI`: stabilized CSI normalization
  `H̄_{t,q} = H_{t,q} / (‖H_{t,q}‖ + ε_H)`.
- `Papers.«arxiv-2605.11037».padpFeature`: PADP matrix `P_{t,q} = |A_q^H H̄_{t,q} F^H|`
  (`eq:padp_feature`).
- `Papers.«arxiv-2605.11037».padpDistance`: normalized PADP distance `D(H_{i,q}, H_{j,q})`
  (`eq:padp_distance`).
- `Papers.«arxiv-2605.11037».padpLipschitzConst` / `padpDistance_le_lipschitz` /
  `padpDistance_unitaryDFT1D_le_lipschitz` / `abs_padpDistance_add_noise_sub_le`: global phase
  invariance, Lipschitz continuity, and additive-noise stability bounds.

## Source correspondence

- Section III-A (`main.tex:371-397`):
  - Angular dictionary & stabilized normalization (line 375) -> `angularDictionary`,
    `frobenius_norm_angularDictionary`, `normalizedCSI`, `norm_normalizedCSI_lt_one`,
    `norm_normalizedCSI_sub_le`.
  - Equation (4) (`eq:padp_feature`, lines 376-386) -> `padpFeature`, `padpFeature_apply_nonneg`,
    `padpFeature_smul_unit_phase`, `norm_padpFeature_sub_le`,
    `norm_padpFeature_unitaryDFT1D_sub_le`.
  - Equation (5) (`eq:padp_distance`, lines 387-396) -> `padpDistance`, `padpDistance_nonneg`,
    `padpDistance_self`, `padpDistance_comm`, `padpDistance_triangle`,
    `padpDistance_smul_unit_phase`, `padpLipschitzConst`, `padpDistance_le_lipschitz`,
    `padpDistance_unitaryDFT1D_le_lipschitz`, `abs_padpDistance_add_noise_sub_le`.
-/

public section

namespace Papers.arxiv_2605_11037

open Complex Matrix
open scoped Real InnerProductSpace ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Frobenius Norm and Unitary DFT Helpers -/

/-- Explicit double-sum square-root representation of Mathlib's matrix Frobenius norm. -/
theorem frobenius_norm_eq_sqrt_sum {α m n : Type*} [SeminormedAddCommGroup α]
    [Fintype m] [Fintype n] (M : Matrix m n α) :
    ‖M‖ = Real.sqrt (∑ i : m, ∑ j : n, ‖M i j‖ ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two]

/-- The squared matrix Frobenius norm equals the sum of squared entry norms. -/
theorem frobenius_norm_sq {α m n : Type*} [SeminormedAddCommGroup α]
    [Fintype m] [Fintype n] (M : Matrix m n α) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 := by
  rw [frobenius_norm_eq_sqrt_sum, Real.sq_sqrt]
  positivity

/-- The squared complex Frobenius norm equals `Re(trace(A A^H))`. -/
theorem frobenius_norm_sq_eq_trace_re {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = (A * Aᴴ).trace.re := by
  rw [frobenius_norm_sq, Matrix.trace]
  simp only [Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Right multiplication by the adjoint of `Matrix.unitaryDFT1D n` preserves the matrix Frobenius
norm whenever `n ≠ 0`. -/
theorem frobenius_norm_mul_unitaryDFT1D_conjTranspose {m : Type*} [Fintype m]
    (n : ℕ) [NeZero n] (A : Matrix m (Fin n) ℂ) :
    ‖A * (Matrix.unitaryDFT1D n)ᴴ‖ = ‖A‖ := by
  have hsq : ‖A * (Matrix.unitaryDFT1D n)ᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_re, frobenius_norm_sq_eq_trace_re]
    have hprod :
        (A * (Matrix.unitaryDFT1D n)ᴴ) * (A * (Matrix.unitaryDFT1D n)ᴴ)ᴴ = A * Aᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.unitaryDFT1D n)ᴴ (Matrix.unitaryDFT1D n) Aᴴ,
        Matrix.conjTranspose_mul_unitaryDFT1D n, Matrix.one_mul]
    rw [hprod]
  have h1 : 0 ≤ ‖A * (Matrix.unitaryDFT1D n)ᴴ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖A‖ := norm_nonneg _
  nlinarith

/-- The Frobenius norm of the `N_sub × N_sub` unitary DFT matrix `Matrix.unitaryDFT1D N_sub`
equals `√N_sub`. -/
theorem frobenius_norm_unitaryDFT1D (N_sub : ℕ) [NeZero N_sub] :
    ‖Matrix.unitaryDFT1D N_sub‖ = Real.sqrt (N_sub : ℝ) := by
  have hsq : ‖Matrix.unitaryDFT1D N_sub‖ ^ 2 = (N_sub : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_re, Matrix.unitaryDFT1D_mul_conjTranspose, Matrix.trace_one,
      Fintype.card_fin]
    simp
  rw [← Real.sqrt_sq (norm_nonneg (Matrix.unitaryDFT1D N_sub)), hsq]

/-- Element-wise complex magnitude extraction `M ↦ |M|` is `1`-Lipschitz in the Frobenius
norm (`Proof Sketch of Proposition 1`, `main.tex:413-415`). -/
theorem norm_absMatrix_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (M₁ M₂ : Matrix m n ℂ) :
    ‖absMatrix M₁ - absMatrix M₂‖ ≤ ‖M₁ - M₂‖ := by
  rw [frobenius_norm_eq_sqrt_sum, frobenius_norm_eq_sqrt_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  have hsub : ‖(absMatrix M₁ - absMatrix M₂) i j‖ = |‖M₁ i j‖ - ‖M₂ i j‖| := by
    simp [Real.norm_eq_abs]
  rw [hsub]
  have habs := abs_norm_sub_norm_le (M₁ i j) (M₂ i j)
  have hmul :
      |‖M₁ i j‖ - ‖M₂ i j‖| * |‖M₁ i j‖ - ‖M₂ i j‖| ≤
        ‖(M₁ - M₂) i j‖ * ‖(M₁ - M₂) i j‖ :=
    mul_le_mul habs habs (abs_nonneg _) (norm_nonneg _)
  linarith

/-! ### Section III-A: Angular Dictionary, CSI Normalization, and PADP Distance -/

/-- Angular dictionary `A_q = [a_q(ϑ_1), ..., a_q(ϑ_{N_a})] ∈ ℂ^{N_ant × N_a}` constructed
from the steering vector of Equation (1) over an angular grid `uGrid` (`main.tex:375`). -/
@[expose] noncomputable def angularDictionary {d N_ant N_a : ℕ} (wavelength : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (uGrid : Fin N_a → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N_ant) (Fin N_a) ℂ :=
  Matrix.of fun n a ↦ steeringVector wavelength (uGrid a) Rq r n

@[simp]
lemma angularDictionary_apply {d N_ant N_a : ℕ} (wavelength : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (uGrid : Fin N_a → EuclideanSpace ℝ (Fin d)) (n : Fin N_ant) (a : Fin N_a) :
    angularDictionary wavelength Rq r uGrid n a =
      steeringVector wavelength (uGrid a) Rq r n :=
  rfl

/-- Every entry of the angular dictionary `A_q` has unit modulus, so `‖A_q‖ = √(N_ant * N_a)`. -/
theorem frobenius_norm_angularDictionary {d N_ant N_a : ℕ} (wavelength : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (uGrid : Fin N_a → EuclideanSpace ℝ (Fin d)) :
    ‖angularDictionary wavelength Rq r uGrid‖ =
      Real.sqrt ((N_ant : ℝ) * (N_a : ℝ)) := by
  rw [frobenius_norm_eq_sqrt_sum]
  simp [angularDictionary]

/-- Power-normalized CSI matrix `H̄_{t,q} = H_{t,q} / (‖H_{t,q}‖ + ε_H)` with stabilizing
constant `ε_H > 0` (`main.tex:375`). -/
@[expose] noncomputable def normalizedCSI {N_ant N_sub : ℕ} (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) : Matrix (Fin N_ant) (Fin N_sub) ℂ :=
  ((‖H‖ + εH)⁻¹ : ℝ) • H

lemma normalizedCSI_def {N_ant N_sub : ℕ} (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    normalizedCSI εH H = ((‖H‖ + εH)⁻¹ : ℝ) • H :=
  rfl

/-- The Frobenius norm of the stabilized power-normalized CSI matrix is strictly less than `1`
whenever `ε_H > 0`. -/
theorem norm_normalizedCSI_lt_one {N_ant N_sub : ℕ} {εH : ℝ} (hε : 0 < εH)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    ‖normalizedCSI εH H‖ < 1 := by
  have hden : 0 < ‖H‖ + εH := add_pos_of_nonneg_of_pos (norm_nonneg H) hε
  rw [normalizedCSI_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden),
    inv_mul_eq_div, div_lt_one hden]
  linarith

/-- Global Lipschitz continuity of the power-normalization map `H ↦ H̄` in the Frobenius norm:
`‖H̄₁ - H̄₂‖ ≤ (2 / ε_H) ‖H₁ - H₂‖` for `ε_H > 0`. -/
theorem norm_normalizedCSI_sub_le {N_ant N_sub : ℕ} {εH : ℝ} (hε : 0 < εH)
    (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    ‖normalizedCSI εH H₁ - normalizedCSI εH H₂‖ ≤ (2 / εH) * ‖H₁ - H₂‖ := by
  set a₁ := ‖H₁‖ + εH
  set a₂ := ‖H₂‖ + εH
  have ha₁ : εH ≤ a₁ := by linarith [norm_nonneg H₁]
  have ha₂ : εH ≤ a₂ := by linarith [norm_nonneg H₂]
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le hε ha₁
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le hε ha₂
  have hdecomp :
      normalizedCSI εH H₁ - normalizedCSI εH H₂ =
        a₁⁻¹ • (H₁ - H₂) + (a₁⁻¹ - a₂⁻¹) • H₂ := by
    ext i j
    simp only [normalizedCSI_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul]
    dsimp only [a₁, a₂]
    push_cast
    ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha₁_pos)]
  have hinv_le : a₁⁻¹ ≤ εH⁻¹ := inv_anti₀ hε ha₁
  have hterm1 : a₁⁻¹ * ‖H₁ - H₂‖ ≤ εH⁻¹ * ‖H₁ - H₂‖ :=
    mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
  have hterm2 : |a₁⁻¹ - a₂⁻¹| * ‖H₂‖ ≤ εH⁻¹ * ‖H₁ - H₂‖ := by
    have hinv : a₁⁻¹ - a₂⁻¹ = (‖H₂‖ - ‖H₁‖) / (a₁ * a₂) := by
      rw [inv_sub_inv (ne_of_gt ha₁_pos) (ne_of_gt ha₂_pos)]
      have hnum : a₂ - a₁ = ‖H₂‖ - ‖H₁‖ := by
        dsimp [a₁, a₂]
        ring
      rw [hnum]
    have hrewrite :
        |a₁⁻¹ - a₂⁻¹| * ‖H₂‖ = (a₁⁻¹ * |‖H₂‖ - ‖H₁‖|) * (‖H₂‖ / a₂) := by
      rw [hinv, abs_div, abs_of_pos (mul_pos ha₁_pos ha₂_pos)]
      ring_nf
    rw [hrewrite]
    have hfrac : ‖H₂‖ / a₂ ≤ 1 := by
      rw [div_le_one ha₂_pos]
      dsimp [a₂]
      linarith
    have hdiff : |‖H₂‖ - ‖H₁‖| ≤ ‖H₁ - H₂‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le H₁ H₂
    have hprod1 : a₁⁻¹ * |‖H₂‖ - ‖H₁‖| ≤ εH⁻¹ * ‖H₁ - H₂‖ :=
      mul_le_mul hinv_le hdiff (abs_nonneg _) (le_of_lt (inv_pos.mpr hε))
    have hfrac_nonneg : 0 ≤ ‖H₂‖ / a₂ := div_nonneg (norm_nonneg _) (le_of_lt ha₂_pos)
    have hbound : 0 ≤ εH⁻¹ * ‖H₁ - H₂‖ := mul_nonneg (le_of_lt (inv_pos.mpr hε)) (norm_nonneg _)
    calc
      (a₁⁻¹ * |‖H₂‖ - ‖H₁‖|) * (‖H₂‖ / a₂) ≤ (εH⁻¹ * ‖H₁ - H₂‖) * 1 :=
        mul_le_mul hprod1 hfrac hfrac_nonneg hbound
      _ = εH⁻¹ * ‖H₁ - H₂‖ := mul_one _
  linarith [show εH⁻¹ * ‖H₁ - H₂‖ + εH⁻¹ * ‖H₁ - H₂‖ = (2 / εH) * ‖H₁ - H₂‖ by ring]

/-- Power-Angle-Delay Profile (PADP) representation `P_{t,q} = |A_q^H H̄_{t,q} F^H|` in
`ℝ^{N_a × N_sub}` from Equation (4) (`eq:padp_feature`, `main.tex:377-385`). -/
@[expose] noncomputable def padpFeature {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) : Matrix (Fin N_a) (Fin N_sub) ℝ :=
  absMatrix (Aqᴴ * normalizedCSI εH H * Fᴴ)

lemma padpFeature_def {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpFeature Aq F εH H = absMatrix (Aqᴴ * normalizedCSI εH H * Fᴴ) :=
  rfl

@[simp]
lemma padpFeature_apply {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (a : Fin N_a) (k : Fin N_sub) :
    padpFeature Aq F εH H a k = ‖(Aqᴴ * normalizedCSI εH H * Fᴴ) a k‖ :=
  rfl

/-- Every entry of the PADP matrix `P_{t,q}` is non-negative. -/
theorem padpFeature_apply_nonneg {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (a : Fin N_a) (k : Fin N_sub) :
    0 ≤ padpFeature Aq F εH H a k := by
  simp

/-- Global phase-offset invariance of the PADP representation (`main.tex:330, 746`): multiplying
the CSI matrix `H` by a global unit-modulus phase factor `exp(j ψ)` leaves `P_{t,q}` invariant. -/
theorem padpFeature_smul_unit_phase {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (ψ : ℝ) :
    padpFeature Aq F εH (Complex.exp (↑ψ * Complex.I) • H) = padpFeature Aq F εH H := by
  ext a k
  have hnorm : ‖Complex.exp (↑ψ * Complex.I) • H‖ = ‖H‖ := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcsi : normalizedCSI εH (Complex.exp (↑ψ * Complex.I) • H) =
      Complex.exp (↑ψ * Complex.I) • normalizedCSI εH H := by
    ext i j
    simp only [normalizedCSI_def, hnorm, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  simp only [padpFeature_apply, hcsi, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The PADP feature map `H ↦ P_q(H)` is globally Lipschitz in the Frobenius norm for `ε_H > 0`
(`Proof Sketch of Proposition 1`, `main.tex:413-415`). -/
theorem norm_padpFeature_sub_le {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ)
    {εH : ℝ} (hε : 0 < εH) (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    ‖padpFeature Aq F εH H₁ - padpFeature Aq F εH H₂‖ ≤
      (2 * ‖Aq‖ * ‖F‖ / εH) * ‖H₁ - H₂‖ := by
  rw [padpFeature_def, padpFeature_def]
  refine (norm_absMatrix_sub_le _ _).trans ?_
  have hlin :
      Aqᴴ * normalizedCSI εH H₁ * Fᴴ - Aqᴴ * normalizedCSI εH H₂ * Fᴴ =
        Aqᴴ * (normalizedCSI εH H₁ - normalizedCSI εH H₂) * Fᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hlin]
  have hmul1 := Matrix.frobenius_norm_mul (Aqᴴ * (normalizedCSI εH H₁ - normalizedCSI εH H₂)) Fᴴ
  have hmul2 := Matrix.frobenius_norm_mul Aqᴴ (normalizedCSI εH H₁ - normalizedCSI εH H₂)
  rw [Matrix.frobenius_norm_conjTranspose] at hmul1 hmul2
  have hnorm_csi := norm_normalizedCSI_sub_le hε H₁ H₂
  calc
    ‖Aqᴴ * (normalizedCSI εH H₁ - normalizedCSI εH H₂) * Fᴴ‖ ≤
        ‖Aq‖ * ‖normalizedCSI εH H₁ - normalizedCSI εH H₂‖ * ‖F‖ := by
      refine hmul1.trans ?_
      exact mul_le_mul_of_nonneg_right hmul2 (norm_nonneg F)
    _ ≤ ‖Aq‖ * ((2 / εH) * ‖H₁ - H₂‖) * ‖F‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnorm_csi (norm_nonneg Aq)) (norm_nonneg F)
    _ = (2 * ‖Aq‖ * ‖F‖ / εH) * ‖H₁ - H₂‖ := by ring

/-- When `F = Matrix.unitaryDFT1D N_sub` (`N_sub ≠ 0`), unitary invariance drops the `‖F‖` factor
in the Lipschitz bound of `H ↦ P_q(H)`: `‖P_q(H₁) - P_q(H₂)‖ ≤ (2 ‖A_q‖ / ε_H) ‖H₁ - H₂‖`. -/
theorem norm_padpFeature_unitaryDFT1D_sub_le {N_ant N_a N_sub : ℕ} [NeZero N_sub]
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) {εH : ℝ} (hε : 0 < εH)
    (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    ‖padpFeature Aq (Matrix.unitaryDFT1D N_sub) εH H₁ -
        padpFeature Aq (Matrix.unitaryDFT1D N_sub) εH H₂‖ ≤
      (2 * ‖Aq‖ / εH) * ‖H₁ - H₂‖ := by
  rw [padpFeature_def, padpFeature_def]
  refine (norm_absMatrix_sub_le _ _).trans ?_
  have hlin :
      Aqᴴ * normalizedCSI εH H₁ * (Matrix.unitaryDFT1D N_sub)ᴴ -
          Aqᴴ * normalizedCSI εH H₂ * (Matrix.unitaryDFT1D N_sub)ᴴ =
        (Aqᴴ * (normalizedCSI εH H₁ - normalizedCSI εH H₂)) * (Matrix.unitaryDFT1D N_sub)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hlin, frobenius_norm_mul_unitaryDFT1D_conjTranspose N_sub]
  have hmul2 := Matrix.frobenius_norm_mul Aqᴴ (normalizedCSI εH H₁ - normalizedCSI εH H₂)
  rw [Matrix.frobenius_norm_conjTranspose] at hmul2
  have hnorm_csi := norm_normalizedCSI_sub_le hε H₁ H₂
  calc
    ‖Aqᴴ * (normalizedCSI εH H₁ - normalizedCSI εH H₂)‖ ≤
        ‖Aq‖ * ‖normalizedCSI εH H₁ - normalizedCSI εH H₂‖ := hmul2
    _ ≤ ‖Aq‖ * ((2 / εH) * ‖H₁ - H₂‖) :=
      mul_le_mul_of_nonneg_left hnorm_csi (norm_nonneg Aq)
    _ = (2 * ‖Aq‖ / εH) * ‖H₁ - H₂‖ := by ring

/-- PADP feature distance
`g_{i,j,q} = D(H_{i,q}, H_{j,q}) = (1 / √(N_a N_sub)) ‖P_{i,q} - P_{j,q}‖`
from Equation (5) (`eq:padp_distance`, `main.tex:388-395`). -/
@[expose] noncomputable def padpDistance {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) : ℝ :=
  (1 / Real.sqrt ((N_a : ℝ) * (N_sub : ℝ))) *
    ‖padpFeature Aq F εH H₁ - padpFeature Aq F εH H₂‖

lemma padpDistance_def {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpDistance Aq F εH H₁ H₂ =
      (1 / Real.sqrt ((N_a : ℝ) * (N_sub : ℝ))) *
        ‖padpFeature Aq F εH H₁ - padpFeature Aq F εH H₂‖ :=
  rfl

/-- The PADP distance is always non-negative. -/
theorem padpDistance_nonneg {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    0 ≤ padpDistance Aq F εH H₁ H₂ :=
  mul_nonneg (by positivity) (norm_nonneg _)

/-- The PADP distance from any CSI matrix to itself is zero. -/
@[simp]
theorem padpDistance_self {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpDistance Aq F εH H H = 0 := by
  simp [padpDistance_def]

/-- Symmetry of the PADP distance. -/
theorem padpDistance_comm {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpDistance Aq F εH H₁ H₂ = padpDistance Aq F εH H₂ H₁ := by
  simp only [padpDistance_def, norm_sub_rev]

/-- Triangle inequality for the PADP distance. -/
theorem padpDistance_triangle {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H₁ H₂ H₃ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpDistance Aq F εH H₁ H₃ ≤
      padpDistance Aq F εH H₁ H₂ + padpDistance Aq F εH H₂ H₃ := by
  rw [padpDistance_def, padpDistance_def, padpDistance_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by positivity)

/-- Invariance of the PADP distance under independent global phase offsets `exp(j ψ₁)` and
`exp(j ψ₂)` at the two measurement epochs (`main.tex:330, 746`). -/
theorem padpDistance_smul_unit_phase {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) (ψ₁ ψ₂ : ℝ) :
    padpDistance Aq F εH (Complex.exp (↑ψ₁ * Complex.I) • H₁)
        (Complex.exp (↑ψ₂ * Complex.I) • H₂) =
      padpDistance Aq F εH H₁ H₂ := by
  simp [padpDistance_def, padpFeature_smul_unit_phase]

/-- Lipschitz constant `L_{PADP,q} = 2 ‖A_q‖ ‖F‖ / (ε_H √(N_a N_sub))` bounding the PADP
distance in terms of the CSI Frobenius distance. -/
@[expose] noncomputable def padpLipschitzConst {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ) : ℝ :=
  (1 / Real.sqrt ((N_a : ℝ) * (N_sub : ℝ))) * (2 * ‖Aq‖ * ‖F‖ / εH)

theorem padpLipschitzConst_nonneg {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ)
    {εH : ℝ} (hε : 0 < εH) :
    0 ≤ padpLipschitzConst Aq F εH := by
  unfold padpLipschitzConst
  have h1 : 0 ≤ ‖Aq‖ := norm_nonneg Aq
  have h2 : 0 ≤ ‖F‖ := norm_nonneg F
  positivity

/-- Global Lipschitz bound on the PADP distance (`Proof Sketch of Proposition 1`,
`main.tex:413-415`): `D(H₁, H₂) ≤ L_{PADP,q} ‖H₁ - H₂‖`. -/
theorem padpDistance_le_lipschitz {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ)
    {εH : ℝ} (hε : 0 < εH) (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpDistance Aq F εH H₁ H₂ ≤ padpLipschitzConst Aq F εH * ‖H₁ - H₂‖ := by
  rw [padpDistance_def, padpLipschitzConst, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_padpFeature_sub_le Aq F hε H₁ H₂) (by positivity)

/-- Unitary-DFT Lipschitz bound on the PADP distance (`F = Matrix.unitaryDFT1D N_sub`):
`D(H₁, H₂) ≤ (2 ‖A_q‖ / (ε_H √(N_a N_sub))) ‖H₁ - H₂‖`, sharper by `√N_sub`. -/
theorem padpDistance_unitaryDFT1D_le_lipschitz {N_ant N_a N_sub : ℕ} [NeZero N_sub]
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) {εH : ℝ} (hε : 0 < εH)
    (H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpDistance Aq (Matrix.unitaryDFT1D N_sub) εH H₁ H₂ ≤
      (1 / Real.sqrt ((N_a : ℝ) * (N_sub : ℝ))) * (2 * ‖Aq‖ / εH) * ‖H₁ - H₂‖ := by
  rw [padpDistance_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_padpFeature_unitaryDFT1D_sub_le Aq hε H₁ H₂)
    (by positivity)

/-- Stability of the PADP distance under additive measurement noise perturbations `N₁, N₂`:
`|D(H₁ + N₁, H₂ + N₂) - D(H₁, H₂)| ≤ L_{PADP,q} (‖N₁‖ + ‖N₂‖)`. -/
theorem abs_padpDistance_add_noise_sub_le {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ)
    {εH : ℝ} (hε : 0 < εH) (H₁ H₂ N₁ N₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    |padpDistance Aq F εH (H₁ + N₁) (H₂ + N₂) - padpDistance Aq F εH H₁ H₂| ≤
      padpLipschitzConst Aq F εH * (‖N₁‖ + ‖N₂‖) := by
  have h1 : padpDistance Aq F εH (H₁ + N₁) (H₂ + N₂) ≤
      padpDistance Aq F εH (H₁ + N₁) H₁ +
        padpDistance Aq F εH H₁ H₂ +
        padpDistance Aq F εH H₂ (H₂ + N₂) := by
    calc
      padpDistance Aq F εH (H₁ + N₁) (H₂ + N₂) ≤
          padpDistance Aq F εH (H₁ + N₁) H₂ + padpDistance Aq F εH H₂ (H₂ + N₂) :=
        padpDistance_triangle Aq F εH (H₁ + N₁) H₂ (H₂ + N₂)
      _ ≤ (padpDistance Aq F εH (H₁ + N₁) H₁ + padpDistance Aq F εH H₁ H₂) +
            padpDistance Aq F εH H₂ (H₂ + N₂) := by
        gcongr
        exact padpDistance_triangle Aq F εH (H₁ + N₁) H₁ H₂
  have h2 : padpDistance Aq F εH H₁ H₂ ≤
      padpDistance Aq F εH (H₁ + N₁) H₁ +
        padpDistance Aq F εH (H₁ + N₁) (H₂ + N₂) +
        padpDistance Aq F εH H₂ (H₂ + N₂) := by
    have ht1 := padpDistance_triangle Aq F εH H₁ (H₁ + N₁) H₂
    have ht2 := padpDistance_triangle Aq F εH (H₁ + N₁) (H₂ + N₂) H₂
    rw [padpDistance_comm Aq F εH H₁ (H₁ + N₁)] at ht1
    rw [padpDistance_comm Aq F εH (H₂ + N₂) H₂] at ht2
    linarith
  have hb1 : padpDistance Aq F εH (H₁ + N₁) H₁ ≤ padpLipschitzConst Aq F εH * ‖N₁‖ := by
    simpa using padpDistance_le_lipschitz Aq F hε (H₁ + N₁) H₁
  have hb2 : padpDistance Aq F εH H₂ (H₂ + N₂) ≤ padpLipschitzConst Aq F εH * ‖N₂‖ := by
    rw [padpDistance_comm]
    simpa using padpDistance_le_lipschitz Aq F hε (H₂ + N₂) H₂
  rw [abs_le]
  constructor <;> linarith

end Papers.arxiv_2605_11037
