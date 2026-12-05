module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "An attractive analytic
   solution of the Maxwell's equation", arXiv:2602.19191, https://arxiv.org/abs/2602.19191.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral Analysis of the Curl Operator on Single-Mode Fourier Subspaces

Spectral decomposition of the 3D curl operator on $V^w = \{v e^{i w \cdot x} : v \in \mathbb{C}^3\}$
($w \in \mathbb{R}^3$).

## Main declarations

* `modePlaneWave`, `curlSymbolMat`, `curlEigVal`: plane-wave mode $h(w)$, symbol $\Phi_w$, and
  curl eigenvalues $\mu_{1,w} = 0$, $\mu_{2,w} = -|w|$, $\mu_{3,w} = |w|$.
* `diffVecR`, `coordSumR`, `coordSumC`, `diffNormR`, `eigScaleNu`: wave-vector invariants $r_w$,
  $s_w$, $s_a$, $\gamma_w = |r_w|$, and $\nu_w = \sqrt{2}\gamma_w / |w|$.
* `diagUnitEigVec`, `diagUnitMat`, `diagSpecialEigVal`: unitary diagonal-regime eigenbasis.
* `curlEigVec`, `curlEigMat`, `eigRealPartR`, `eigImagPartR`: normalized eigenvectors $v_{d,w}$,
  unitary matrix $V_w$, and real/imaginary parts $R_w, I_w$.
* `curl3DC_modePlaneWave_eigen_mem`, `curlEigMat_mul_conjTranspose`,
  `curl3DC_curlEigVec_modePlaneWave`, `div3DC_curlEigVec_modePlaneWave`: spectral characterization,
  unitarity, eigenvector verification, and divergence-freeness.

## Source correspondence

Corresponds to `MAXWELL_CloseFormSolution_vacuum.tex`
(`arXiv:2602.19191v2`), Section 2 (lines 290--460) and `\eqref{eq:cor}` (line 547).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_19191

open Electromagnetism Matrix
open scoped Matrix

/-! ### Plane-Wave Modes, Symbol Matrix, and Eigenvalue Characterization -/

section Eigenvalues

/-- Spatial plane-wave mode $h(w)(x) = e^{i (x_0 w_0 + x_1 w_1 + x_2 w_2)}$. -/
noncomputable def modePlaneWave (w x : Vec3R) : ℂ := planeWavePhase 1 w x
lemma modePlaneWave_def (w x : Vec3R) : modePlaneWave w x = planeWavePhase 1 w x := rfl
@[simp, grind =] lemma modePlaneWave_apply (w x : Vec3R) :
    modePlaneWave w x = Complex.exp (Complex.I * ((w ⬝ᵥ x : ℝ) : ℂ)) := by
  simp [modePlaneWave, planeWavePhase_def]
lemma modePlaneWave_zero_vec (x : Vec3R) : modePlaneWave 0 x = 1 := by
  simp [modePlaneWave, planeWavePhase_def]
lemma modePlaneWave_zero_point (w : Vec3R) : modePlaneWave w 0 = 1 := by simp [modePlaneWave]

/-- Action of $\mathbf{curl}$ on $v h(w)$ (`\eqref{eq:curl}`):
$\mathbf{curl}(v h(w))(x) = i (w \times v) h(w)(x)$. -/
theorem curl3DC_smul_modePlaneWave (w : Vec3R) (v : Vec3C) (x : Vec3R) :
    curl3DC (fun y ↦ modePlaneWave w y • v) x =
      (Complex.I * modePlaneWave w x) • (realToComplexVec w ⨯₃ v) := by
  have h : curl3DC (planeWaveField 1 w v) x =
      (Complex.I * (1 : ℂ)) • planeWaveMagneticField 1 w v x :=
    curl3DC_planeWaveField 1 w v x
  ext i; have hi := congr_fun h i
  simp only [planeWaveMagneticField_def, modePlaneWave, Pi.smul_apply, smul_eq_mul, mul_one]
    at hi ⊢
  rw [← mul_assoc] at hi; exact hi

/-- Skew-symmetric symbol matrix $\Phi_w$ representing $v \mapsto w \times v$
(`\eqref{eq:curl}`). -/
def curlSymbolMat (w : Vec3R) : Mat3C :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => -(w 2 : ℂ) | 0, 2 => (w 1 : ℂ)
    | 1, 0 => (w 2 : ℂ) | 1, 1 => 0 | 1, 2 => -(w 0 : ℂ)
    | 2, 0 => -(w 1 : ℂ) | 2, 1 => (w 0 : ℂ) | 2, 2 => 0

lemma curlSymbolMat_def (w : Vec3R) :
    curlSymbolMat w = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -(w 2 : ℂ) | 0, 2 => (w 1 : ℂ)
      | 1, 0 => (w 2 : ℂ) | 1, 1 => 0 | 1, 2 => -(w 0 : ℂ)
      | 2, 0 => -(w 1 : ℂ) | 2, 1 => (w 0 : ℂ) | 2, 2 => 0 := rfl

/-- Multiplication by $\Phi_w$ coincides with the cross product $w \times v$. -/
theorem curlSymbolMat_mulVec_eq_crossProduct (w : Vec3R) (v : Vec3C) :
    curlSymbolMat w *ᵥ v = realToComplexVec w ⨯₃ v := by
  ext i; fin_cases i <;>
    simp [curlSymbolMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- Real eigenvalues $\mu_{1,w} = 0$, $\mu_{2,w} = -|w|$, $\mu_{3,w} = |w|$ of $\mathbf{curl}$ on
$V^w$ (`\eqref{eq:eigenvalue}`, indexed by `0, 1, 2 : Fin 3`). -/
noncomputable def curlEigVal (w : Vec3R) (d : Fin 3) : ℝ :=
  match d with | 0 => 0 | 1 => -euclidNormR w | 2 => euclidNormR w
lemma curlEigVal_zero (w : Vec3R) : curlEigVal w 0 = 0 := rfl
lemma curlEigVal_one (w : Vec3R) : curlEigVal w 1 = -euclidNormR w := rfl
lemma curlEigVal_two (w : Vec3R) : curlEigVal w 2 = euclidNormR w := rfl
@[simp] lemma curlEigVal_zero_vec (d : Fin 3) : curlEigVal 0 d = 0 := by
  fin_cases d <;> simp [curlEigVal]
@[simp] lemma curlEigVal_neg_vec (w : Vec3R) (d : Fin 3) :
    curlEigVal (-w) d = curlEigVal w d := by fin_cases d <;> simp [curlEigVal]

/-- Squaring $\mu_{2,w}$ or $\mu_{3,w}$ yields $|w|^2$. -/
theorem curlEigVal_sq_of_ne_zero {w : Vec3R} {d : Fin 3} (hd : d ≠ 0) :
    curlEigVal w d ^ 2 = normSqR w := by
  fin_cases d
  · exact absurd rfl hd
  · simp [curlEigVal_one]
  · simp [curlEigVal_two]

/-- Reduction of $\mathbf{curl}(v h(w)) = i\lambda(v h(w))$ on $V^w$ to $\Phi_w v = \lambda v$
(`\eqref{eq:Phi_w}`). -/
theorem curl3DC_modePlaneWave_eigen_iff (w : Vec3R) (v : Vec3C) (lam : ℂ) :
    (∀ x : Vec3R, curl3DC (fun y ↦ modePlaneWave w y • v) x =
      (Complex.I * lam) • (modePlaneWave w x • v)) ↔ curlSymbolMat w *ᵥ v = lam • v := by
  constructor
  · intro h
    have h0 := h 0
    rw [curl3DC_smul_modePlaneWave, modePlaneWave_zero_point, mul_one, one_smul,
      ← curlSymbolMat_mulVec_eq_crossProduct] at h0
    ext i; exact mul_left_cancel₀ Complex.I_ne_zero (by simpa [mul_assoc] using congr_fun h0 i)
  · intro h x
    rw [curl3DC_smul_modePlaneWave, ← curlSymbolMat_mulVec_eq_crossProduct, h, smul_smul, smul_smul]
    congr 1; ring

/-- Equivalence between $\mathbf{curl}(v h(w)) = \mu(v h(w))$ and $\Phi_w v = (-i\mu) v$
(`\eqref{eq:Phi_w}`). -/
theorem curl3DC_modePlaneWave_eigen_iff_real (w : Vec3R) (v : Vec3C) (mu : ℂ) :
    (∀ x : Vec3R, curl3DC (fun y ↦ modePlaneWave w y • v) x = mu • (modePlaneWave w x • v)) ↔
      curlSymbolMat w *ᵥ v = (-Complex.I * mu) • v := by
  have h := curl3DC_modePlaneWave_eigen_iff w v (-Complex.I * mu)
  have hmul : Complex.I * (-Complex.I * mu) = mu := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring
  rwa [hmul] at h

/-- Characteristic polynomial of $\Phi_w$:
$\det(\lambda I - \Phi_w) = \lambda (\lambda^2 + |w|^2)$. -/
theorem det_scalar_sub_curlSymbolMat (w : Vec3R) (lam : ℂ) :
    (lam • (1 : Mat3C) - curlSymbolMat w).det = lam * (lam ^ 2 + (normSqR w : ℂ)) := by
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    curlSymbolMat, Matrix.of_apply, smul_eq_mul, normSqR_eq_sum_sq, Complex.ofReal_add,
    Complex.ofReal_pow]
  norm_num [Fin.isValue]; ring

/-- Every eigenvalue $\mu$ of $\mathbf{curl}$ on $V^w$ (with $v \neq 0$) belongs to
$\{\mu_{1,w}, \mu_{2,w}, \mu_{3,w}\}$ (`\eqref{eq:eigenvalue}`). -/
theorem curl3DC_modePlaneWave_eigen_mem {w : Vec3R} {v : Vec3C} (hv : v ≠ 0) (mu : ℂ) :
    (∀ x : Vec3R, curl3DC (fun y ↦ modePlaneWave w y • v) x = mu • (modePlaneWave w x • v)) →
      mu = (curlEigVal w 0 : ℂ) ∨ mu = (curlEigVal w 1 : ℂ) ∨ mu = (curlEigVal w 2 : ℂ) := by
  intro h
  have hzero : ((-Complex.I * mu) • (1 : Mat3C) - curlSymbolMat w) *ᵥ v = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec,
      (curl3DC_modePlaneWave_eigen_iff_real w v mu).mp h, sub_self]
  have hdet := (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv, hzero⟩
  rw [det_scalar_sub_curlSymbolMat, ← euclidNormR_sq w, Complex.ofReal_pow] at hdet
  have hfac : (-Complex.I * mu) * ((-Complex.I * mu) ^ 2 + (euclidNormR w : ℂ) ^ 2) =
      Complex.I * (mu * ((mu - (curlEigVal w 1 : ℂ)) * (mu - (curlEigVal w 2 : ℂ)))) := by
    have hsq : (-Complex.I * mu) ^ 2 = -mu ^ 2 := by
      calc (-Complex.I * mu) ^ 2 = Complex.I ^ 2 * mu ^ 2 := by ring
        _ = -mu ^ 2 := by rw [Complex.I_sq]; ring
    rw [hsq, curlEigVal_one, curlEigVal_two, Complex.ofReal_neg]; ring
  rw [hfac, ← mul_zero Complex.I] at hdet
  have hprod := mul_left_cancel₀ Complex.I_ne_zero hdet
  rw [curlEigVal_zero, Complex.ofReal_zero]
  rcases mul_eq_zero.mp hprod with h0 | h12
  · exact Or.inl h0
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h2))

end Eigenvalues

/-! ### Wave-Vector Invariants and Closed-Form Eigenvectors -/

section Eigenvectors

/-- Difference vector $r_w = (w_y - w_z, w_z - w_x, w_x - w_y)^T \in \mathbb{R}^3$. -/
def diffVecR (w : Vec3R) : Vec3R := ![w 1 - w 2, w 2 - w 0, w 0 - w 1]
lemma diffVecR_def (w : Vec3R) : diffVecR w = ![w 1 - w 2, w 2 - w 0, w 0 - w 1] := rfl
@[simp, grind =] lemma diffVecR_apply_zero (w : Vec3R) : diffVecR w 0 = w 1 - w 2 := rfl
@[simp, grind =] lemma diffVecR_apply_one (w : Vec3R) : diffVecR w 1 = w 2 - w 0 := rfl
@[simp, grind =] lemma diffVecR_apply_two (w : Vec3R) : diffVecR w 2 = w 0 - w 1 := rfl
@[simp] lemma diffVecR_zero : diffVecR 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] lemma diffVecR_neg_vec (w : Vec3R) : diffVecR (-w) = -diffVecR w := by
  ext i; fin_cases i <;> simp [diffVecR] <;> ring
/-- Coordinate sum $s_w = w_x + w_y + w_z \in \mathbb{R}$. -/
def coordSumR (w : Vec3R) : ℝ := w 0 + w 1 + w 2
lemma coordSumR_def (w : Vec3R) : coordSumR w = w 0 + w 1 + w 2 := rfl
@[simp] lemma coordSumR_zero : coordSumR 0 = 0 := by simp [coordSumR]
@[simp] lemma coordSumR_neg_vec (w : Vec3R) : coordSumR (-w) = -coordSumR w := by
  simp [coordSumR]; ring
/-- Complex coordinate sum $s_a = a_x + a_y + a_z \in \mathbb{C}$. -/
def coordSumC (a : Vec3C) : ℂ := a 0 + a 1 + a 2
lemma coordSumC_def (a : Vec3C) : coordSumC a = a 0 + a 1 + a 2 := rfl
@[simp] lemma coordSumC_zero : coordSumC 0 = 0 := by simp [coordSumC]
/-- Euclidean norm $\gamma_w = |r_w| \in \mathbb{R}$. -/
noncomputable def diffNormR (w : Vec3R) : ℝ := euclidNormR (diffVecR w)
lemma diffNormR_def (w : Vec3R) : diffNormR w = euclidNormR (diffVecR w) := rfl
@[simp] lemma diffNormR_zero : diffNormR 0 = 0 := by simp [diffNormR]
@[simp] lemma diffNormR_neg_vec (w : Vec3R) : diffNormR (-w) = diffNormR w := by simp [diffNormR]
theorem diffNormR_nonneg (w : Vec3R) : 0 ≤ diffNormR w := euclidNormR_nonneg _
/-- Identity $\gamma_w^2 = 3|w|^2 - s_w^2$. -/
theorem diffNormR_sq_eq (w : Vec3R) : diffNormR w ^ 2 = 3 * normSqR w - coordSumR w ^ 2 := by
  rw [diffNormR, euclidNormR_sq, normSqR_eq_sum_sq, normSqR_eq_sum_sq, coordSumR]
  simp only [diffVecR_apply_zero, diffVecR_apply_one, diffVecR_apply_two]; ring
/-- Identity $\gamma_w = \sqrt{3|w|^2 - s_w^2}$. -/
theorem diffNormR_eq_sqrt (w : Vec3R) :
    diffNormR w = Real.sqrt (3 * normSqR w - coordSumR w ^ 2) := by
  rw [← diffNormR_sq_eq, Real.sqrt_sq (diffNormR_nonneg w)]
/-- Vanishing of $r_w$ characterizes diagonal wave vectors $w_x = w_y = w_z$. -/
theorem diffVecR_eq_zero_iff (w : Vec3R) : diffVecR w = 0 ↔ w 0 = w 1 ∧ w 1 = w 2 := by
  constructor
  · intro h
    have h0 : w 1 - w 2 = 0 := congr_fun h 0
    have h1 : w 2 - w 0 = 0 := congr_fun h 1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h01, h12⟩; ext i; fin_cases i <;> simp [h01, h12]
/-- Positivity of $\gamma_w$ holds iff $r_w \neq 0$. -/
theorem diffNormR_pos_iff (w : Vec3R) : 0 < diffNormR w ↔ diffVecR w ≠ 0 := by
  constructor
  · intro h h0; rw [diffNormR, h0, euclidNormR_zero] at h; exact lt_irrefl 0 h
  · intro h; exact euclidNormR_pos h
/-- If $r_w \neq 0$, then $w \neq 0$. -/
theorem ne_zero_of_diffVecR_ne_zero {w : Vec3R} (hw : diffVecR w ≠ 0) : w ≠ 0 := by
  intro h0; exact hw (h0 ▸ diffVecR_zero)
/-- Cross product $w \times (1, 1, 1)^T = r_w$. -/
theorem crossProduct_ones_eq_diffVecR (w : Vec3R) :
    realToComplexVec w ⨯₃ (![1, 1, 1] : Vec3C) = realToComplexVec (diffVecR w) := by
  ext i; fin_cases i <;> simp [cross_apply, diffVecR]
/-- Cross product $w \times r_w = s_w w - |w|^2 (1, 1, 1)^T$. -/
theorem crossProduct_diffVecR (w : Vec3R) :
    realToComplexVec w ⨯₃ realToComplexVec (diffVecR w) =
      (coordSumR w : ℂ) • realToComplexVec w -
        ((normSqR w : ℝ) : ℂ) • (![1, 1, 1] : Vec3C) := by
  ext i; fin_cases i <;> simp [cross_apply, diffVecR, coordSumR, normSqR_eq_sum_sq] <;> ring
/-- Normalization factor $\nu_w = \sqrt{2}\,\gamma_w / |w|$ (`L294`). -/
noncomputable def eigScaleNu (w : Vec3R) : ℝ := Real.sqrt 2 * diffNormR w / euclidNormR w
lemma eigScaleNu_def (w : Vec3R) :
    eigScaleNu w = Real.sqrt 2 * diffNormR w / euclidNormR w := rfl
/-- Positivity of $\nu_w$ when $r_w \neq 0$. -/
theorem eigScaleNu_pos {w : Vec3R} (hw : diffVecR w ≠ 0) : 0 < eigScaleNu w := by
  rw [eigScaleNu]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) ((diffNormR_pos_iff w).mpr hw))
    (euclidNormR_pos (ne_zero_of_diffVecR_ne_zero hw))
@[simp] lemma eigScaleNu_neg_vec (w : Vec3R) : eigScaleNu (-w) = eigScaleNu w := by
  simp [eigScaleNu]
/-- First normalized eigenvector $v_{1,w} = w / |w|$ associated with $\mu_{1,w} = 0$. -/
noncomputable def curlEigVec1 (w : Vec3R) : Vec3C :=
  (((euclidNormR w)⁻¹ : ℝ) : ℂ) • realToComplexVec w
lemma curlEigVec1_def (w : Vec3R) :
    curlEigVec1 w = (((euclidNormR w)⁻¹ : ℝ) : ℂ) • realToComplexVec w := rfl
/-- Normalized eigenvectors $v_{d,w}$ for $r_w \neq 0$ and $d \in \{1, 2\}$ (`\eqref{v_d_w_1}`). -/
noncomputable def curlEigVecNonDiag (w : Vec3R) (d : Fin 3) : Vec3C :=
  (((eigScaleNu w)⁻¹ : ℝ) : ℂ) •
    (((coordSumR w / normSqR w : ℝ) : ℂ) • realToComplexVec w - (![1, 1, 1] : Vec3C) -
      Complex.I • (((curlEigVal w d / normSqR w : ℝ) : ℂ) • realToComplexVec (diffVecR w)))
lemma curlEigVecNonDiag_def (w : Vec3R) (d : Fin 3) :
    curlEigVecNonDiag w d = (((eigScaleNu w)⁻¹ : ℝ) : ℂ) •
      (((coordSumR w / normSqR w : ℝ) : ℂ) • realToComplexVec w - (![1, 1, 1] : Vec3C) -
        Complex.I • (((curlEigVal w d / normSqR w : ℝ) : ℂ) •
          realToComplexVec (diffVecR w))) := rfl

/-- Special normalized eigenvectors $v_1, v_2, v_3$ in the diagonal regime $r_w = 0$
(`\eqref{v_d_w_2}`). -/
noncomputable def diagUnitEigVec (d : Fin 3) : Vec3C :=
  match d with
  | 0 => (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (![1, 1, 1] : Vec3C)
  | 1 => (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) •
      ![(1 + Complex.I * Real.sqrt 3) / 2, (1 - Complex.I * Real.sqrt 3) / 2, -1]
  | 2 => (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) •
      ![(1 - Complex.I * Real.sqrt 3) / 2, (1 + Complex.I * Real.sqrt 3) / 2, -1]
lemma diagUnitEigVec_zero :
    diagUnitEigVec 0 = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (![1, 1, 1] : Vec3C) := rfl
lemma diagUnitEigVec_one : diagUnitEigVec 1 = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) •
    ![(1 + Complex.I * Real.sqrt 3) / 2, (1 - Complex.I * Real.sqrt 3) / 2, -1] := rfl
lemma diagUnitEigVec_two : diagUnitEigVec 2 = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) •
    ![(1 - Complex.I * Real.sqrt 3) / 2, (1 + Complex.I * Real.sqrt 3) / 2, -1] := rfl

/-- Diagonal-regime eigenvalues $\eta_{1,\omega} = 0$, $\eta_{2,\omega} = -\omega\sqrt{3}$,
$\eta_{3,\omega} = \omega\sqrt{3}$ (`L367`). -/
noncomputable def diagSpecialEigVal (ω : ℝ) (d : Fin 3) : ℝ :=
  match d with | 0 => 0 | 1 => -ω * Real.sqrt 3 | 2 => ω * Real.sqrt 3
lemma diagSpecialEigVal_zero (ω : ℝ) : diagSpecialEigVal ω 0 = 0 := rfl
lemma diagSpecialEigVal_one (ω : ℝ) : diagSpecialEigVal ω 1 = -ω * Real.sqrt 3 := rfl
lemma diagSpecialEigVal_two (ω : ℝ) : diagSpecialEigVal ω 2 = ω * Real.sqrt 3 := rfl

/-- Special diagonal-regime eigenvector matrix $V = (v_1, v_2, v_3)$ (`L367`). -/
noncomputable def diagUnitMat : Mat3C := Matrix.of fun i d ↦ diagUnitEigVec d i
lemma diagUnitMat_def : diagUnitMat = Matrix.of fun i d ↦ diagUnitEigVec d i := rfl

/-- Unitarity $V^\dagger V = I_3$ in the diagonal regime (`\eqref{eq:normality_special}`). -/
theorem conjTranspose_mul_diagUnitMat : diagUnitMatᴴ * diagUnitMat = 1 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hstar2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have hinv3 : (Real.sqrt 3 : ℂ)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, h3]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, diagUnitMat, diagUnitEigVec, Fin.sum_univ_three, hstar2] <;>
    ring_nf <;> simp [h3, hinv3, Complex.I_sq] <;> ring

/-- Unitarity $V V^\dagger = I_3$ in the diagonal regime (`\eqref{eq:normality_special}`). -/
theorem diagUnitMat_mul_conjTranspose : diagUnitMat * diagUnitMatᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mpr conjTranspose_mul_diagUnitMat

private lemma crossProduct_diagUnitEigVec {w : Vec3R} (hr : diffVecR w = 0) (d : Fin 3) :
    realToComplexVec w ⨯₃ diagUnitEigVec d =
      (-Complex.I * (diagSpecialEigVal (w 0) d : ℂ)) • diagUnitEigVec d := by
  obtain ⟨h01, h12⟩ := (diffVecR_eq_zero_iff w).mp hr
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  fin_cases d <;> ext i <;> fin_cases i <;>
    simp [diagUnitEigVec, diagSpecialEigVal, cross_apply, ← h12, ← h01] <;>
    ring_nf <;> simp [hsq3, Complex.I_sq] <;> ring

/-- Special-case curl eigenvector identity $\mathbf{curl}(v_d h(w)) = \eta_{d,\omega} v_d h(w)$
when $r_w = 0$ (`\eqref{eq:eigen_vector_special}`). -/
theorem curl3DC_diagUnitEigVec_modePlaneWave {w : Vec3R} (hr : diffVecR w = 0) (d : Fin 3)
    (x : Vec3R) :
    curl3DC (fun y ↦ modePlaneWave w y • diagUnitEigVec d) x =
      (diagSpecialEigVal (w 0) d : ℂ) • (modePlaneWave w x • diagUnitEigVec d) := by
  rw [curl3DC_smul_modePlaneWave, crossProduct_diagUnitEigVec hr d, smul_smul, smul_smul]
  congr 1; rw [mul_right_comm, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I]; ring

/-- Unified normalized curl eigenvectors $v_{d,w} \in \mathbb{C}^3$ for all $w \in \mathbb{R}^3$
and $d \in \mathrm{Fin}\,3$ (`\eqref{eq:v_special_def}`). -/
noncomputable def curlEigVec (w : Vec3R) (d : Fin 3) : Vec3C :=
  if w = 0 then Pi.single d 1
  else if d = 0 then curlEigVec1 w
  else if diffVecR w = 0 then
    if 0 ≤ w 0 then diagUnitEigVec d else diagUnitEigVec (if d = 1 then 2 else 1)
  else curlEigVecNonDiag w d

/-- Matrix $V_w = (v_{1,w}, v_{2,w}, v_{3,w})$ of normalized curl eigenvectors (`L351`). -/
noncomputable def curlEigMat (w : Vec3R) : Mat3C := Matrix.of fun i d ↦ curlEigVec w d i
lemma curlEigMat_def (w : Vec3R) : curlEigMat w = Matrix.of fun i d ↦ curlEigVec w d i := rfl

private lemma hermitianDot_neg_left (u v : Vec3C) :
    hermitianDot (-u) v = -hermitianDot u v := by simp [hermitianDot_def]
private lemma hermitianDot_neg_right (u v : Vec3C) :
    hermitianDot u (-v) = -hermitianDot u v := by simp [hermitianDot_def]
private lemma hermitianDot_realToComplexVec (u v : Vec3R) :
    hermitianDot (realToComplexVec u) (realToComplexVec v) = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [hermitianDot_def, dotProduct]
private lemma hermitianDot_lin (u₁ v₁ u₂ v₂ : Vec3R) (a b : ℂ) :
    hermitianDot (realToComplexVec u₁ + a • realToComplexVec v₁)
      (realToComplexVec u₂ + b • realToComplexVec v₂) =
      ((u₁ ⬝ᵥ u₂ : ℝ) : ℂ) + b * ((u₁ ⬝ᵥ v₂ : ℝ) : ℂ) +
        star a * ((v₁ ⬝ᵥ u₂ : ℝ) : ℂ) + star a * b * ((v₁ ⬝ᵥ v₂ : ℝ) : ℂ) := by
  simp only [hermitianDot_add_left, hermitianDot_add_right, hermitianDot_smul_left,
    hermitianDot_smul_right, hermitianDot_realToComplexVec]; ring
private noncomputable def nonDiagBaseVec (w : Vec3R) : Vec3R :=
  (coordSumR w / normSqR w) • w - ![1, 1, 1]
private lemma realToComplexVec_ones :
    realToComplexVec (![1, 1, 1] : Vec3R) = (![1, 1, 1] : Vec3C) := by
  ext i; fin_cases i <;> simp
private lemma curlEigVecNonDiag_eq (w : Vec3R) (d : Fin 3) :
    curlEigVecNonDiag w d = (((eigScaleNu w)⁻¹ : ℝ) : ℂ) •
      (realToComplexVec (nonDiagBaseVec w) +
        (-Complex.I * ((curlEigVal w d / normSqR w : ℝ) : ℂ)) •
          realToComplexVec (diffVecR w)) := by
  rw [curlEigVecNonDiag_def, nonDiagBaseVec, realToComplexVec_sub, realToComplexVec_smul,
    realToComplexVec_ones, sub_eq_add_neg, ← neg_smul, smul_smul, neg_mul]
private lemma dotProduct_nonDiagBaseVec_left {w : Vec3R} (hw : w ≠ 0) :
    w ⬝ᵥ nonDiagBaseVec w = 0 := by
  have hw1 : w ⬝ᵥ (![1, 1, 1] : Vec3R) = coordSumR w := by
    simp [dotProduct, Fin.sum_univ_three, coordSumR]
  rw [nonDiagBaseVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← normSqR_def,
    div_mul_cancel₀ _ (normSqR_pos hw).ne', hw1, sub_self]
private lemma dotProduct_diffVecR_left (w : Vec3R) : w ⬝ᵥ diffVecR w = 0 := by
  simp [dotProduct, Fin.sum_univ_three, diffVecR]; ring
private lemma dotProduct_nonDiagBaseVec_diffVecR (w : Vec3R) :
    nonDiagBaseVec w ⬝ᵥ diffVecR w = 0 := by
  simp [nonDiagBaseVec, dotProduct, Fin.sum_univ_three, diffVecR]; ring
private lemma dotProduct_nonDiagBaseVec_self {w : Vec3R} (hw : w ≠ 0) :
    nonDiagBaseVec w ⬝ᵥ nonDiagBaseVec w = diffNormR w ^ 2 / normSqR w := by
  simp [nonDiagBaseVec, dotProduct, Fin.sum_univ_three]
  field_simp [(normSqR_pos hw).ne']; rw [diffNormR_sq_eq, normSqR_eq_sum_sq, coordSumR]; ring
private lemma diag_w0_ne_zero {w : Vec3R} (hr : diffVecR w = 0) (hw : w ≠ 0) : w 0 ≠ 0 := by
  obtain ⟨h01, h12⟩ := (diffVecR_eq_zero_iff w).mp hr
  exact fun h0 ↦ hw (by ext i; fin_cases i <;> simp [h0, ← h01, ← h12])
private lemma euclidNormR_of_diag {w : Vec3R} (hr : diffVecR w = 0) :
    euclidNormR w = Real.sqrt 3 * |w 0| := by
  obtain ⟨h01, h12⟩ := (diffVecR_eq_zero_iff w).mp hr
  rw [euclidNormR_def, normSqR_eq_sum_sq, ← h12, ← h01]
  have h3 : w 0 ^ 2 + w 0 ^ 2 + w 0 ^ 2 = 3 * w 0 ^ 2 := by ring
  rw [h3, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]

private lemma hermitianDot_curlEigVecNonDiag {w : Vec3R} (hr : diffVecR w ≠ 0) {d₁ d₂ : Fin 3}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    hermitianDot (curlEigVecNonDiag w d₁) (curlEigVecNonDiag w d₂) =
      if d₁ = d₂ then 1 else 0 := by
  have hw := ne_zero_of_diffVecR_ne_zero hr
  have hn2 : (normSqR w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSqR_pos hw).ne'
  have hg : (diffNormR w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((diffNormR_pos_iff w).mpr hr).ne'
  have hnu_sq : (eigScaleNu w : ℂ) ^ 2 = 2 * (diffNormR w : ℂ) ^ 2 / (normSqR w : ℂ) := by
    rw [eigScaleNu, Complex.ofReal_div, Complex.ofReal_mul, div_pow, mul_pow,
      ← Complex.ofReal_pow (Real.sqrt 2) 2, Real.sq_sqrt (by norm_num),
      ← Complex.ofReal_pow (euclidNormR w) 2, euclidNormR_sq]; norm_num
  have hrr : diffVecR w ⬝ᵥ diffVecR w = diffNormR w ^ 2 := by
    rw [← normSqR_def, ← euclidNormR_sq, diffNormR]
  rw [curlEigVecNonDiag_eq, curlEigVecNonDiag_eq, hermitianDot_smul_left, hermitianDot_smul_right,
    hermitianDot_lin, dotProduct_nonDiagBaseVec_diffVecR,
    dotProduct_comm (diffVecR w) (nonDiagBaseVec w), dotProduct_nonDiagBaseVec_diffVecR,
    dotProduct_nonDiagBaseVec_self hw, hrr]
  simp only [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv,
    mul_zero, add_zero, Complex.star_def, map_inv₀, map_div₀, map_mul, map_neg, neg_neg,
    Complex.conj_ofReal, Complex.conj_I]
  have hform : (Complex.I * ((curlEigVal w d₁ : ℂ) / (normSqR w : ℂ))) *
      (-Complex.I * ((curlEigVal w d₂ : ℂ) / (normSqR w : ℂ))) =
      (curlEigVal w d₁ : ℂ) * (curlEigVal w d₂ : ℂ) / (normSqR w : ℂ) ^ 2 := by
    rw [mul_mul_mul_comm, mul_neg, Complex.I_mul_I]; ring
  rw [hform]
  by_cases h : d₁ = d₂
  · subst h
    have hsq : (curlEigVal w d₁ : ℂ) * (curlEigVal w d₁ : ℂ) = (normSqR w : ℂ) := by
      rw [← sq, ← Complex.ofReal_pow, curlEigVal_sq_of_ne_zero hd₁]
    simp only [↓reduceIte, hsq]
    rw [← mul_assoc, ← sq, inv_pow, ← div_eq_inv_mul, hnu_sq]; field_simp [hn2, hg]; ring
  · have hprod : (curlEigVal w d₁ : ℂ) * (curlEigVal w d₂ : ℂ) = -(normSqR w : ℂ) := by
      fin_cases d₁ <;> fin_cases d₂ <;> simp at hd₁ hd₂ h ⊢ <;>
        simp [curlEigVal, ← sq, ← Complex.ofReal_pow]
    simp only [h, ↓reduceIte, hprod]; field_simp [hn2]; ring

private lemma hermitianDot_curlEigVec1_self {w : Vec3R} (hw : w ≠ 0) :
    hermitianDot (curlEigVec1 w) (curlEigVec1 w) = 1 := by
  have hn : (euclidNormR w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hw).ne'
  rw [curlEigVec1, hermitianDot_smul_left, hermitianDot_smul_right, hermitianDot_realToComplexVec,
    ← normSqR_def, ← euclidNormR_sq]
  simp only [Complex.star_def, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal,
    Complex.ofReal_pow]
  field_simp [hn]

private lemma hermitianDot_curlEigVec1_nonDiag {w : Vec3R} (hw : w ≠ 0) (d : Fin 3) :
    hermitianDot (curlEigVec1 w) (curlEigVecNonDiag w d) = 0 := by
  rw [curlEigVec1, curlEigVecNonDiag_eq, hermitianDot_smul_left, hermitianDot_smul_right,
    hermitianDot_add_right, hermitianDot_smul_right, hermitianDot_realToComplexVec,
    hermitianDot_realToComplexVec, dotProduct_nonDiagBaseVec_left hw, dotProduct_diffVecR_left]
  simp

private lemma curlEigVec1_of_diag {w : Vec3R} (hr : diffVecR w = 0) (hw : w ≠ 0) :
    curlEigVec1 w = (if 0 ≤ w 0 then (1 : ℂ) else -1) • diagUnitEigVec 0 := by
  obtain ⟨h01, h12⟩ := (diffVecR_eq_zero_iff w).mp hr
  have hw0 := diag_w0_ne_zero hr hw
  have hc : (w 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0
  have hweq : realToComplexVec w = (w 0 : ℂ) • (![1, 1, 1] : Vec3C) := by
    ext i; fin_cases i <;> simp [← h12, ← h01]
  rw [curlEigVec1, hweq, diagUnitEigVec_zero, euclidNormR_of_diag hr, smul_smul, smul_smul]
  congr 1
  rcases lt_trichotomy (w 0) 0 with hneg | h0 | hpos
  · rw [abs_of_neg hneg, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hneg))]
    push_cast; field_simp [hc]
  · exact absurd h0 hw0
  · rw [abs_of_pos hpos, ite_eq_left_iff.mpr (fun h ↦ absurd hpos.le h)]
    push_cast; field_simp [hc]

/-- Unitarity $V_w^\dagger V_w = I_3$ for all $w \in \mathbb{R}^3$
(`\eqref{eq:normality_general}`). -/
theorem conjTranspose_mul_curlEigMat (w : Vec3R) : (curlEigMat w)ᴴ * curlEigMat w = 1 := by
  ext i j
  have hmul : ((curlEigMat w)ᴴ * curlEigMat w) i j =
      hermitianDot (curlEigVec w i) (curlEigVec w j) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, curlEigMat, hermitianDot_def]
  rw [hmul]
  by_cases hw : w = 0
  · subst hw
    fin_cases i <;> fin_cases j <;> simp [curlEigVec, hermitianDot_def, Fin.sum_univ_three]
  · by_cases hr : diffVecR w = 0
    · have hdiag : ∀ a b : Fin 3,
          hermitianDot (diagUnitEigVec a) (diagUnitEigVec b) = if a = b then 1 else 0 :=
        fun a b ↦ by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, diagUnitMat,
          hermitianDot_def, Matrix.one_apply] using
            congr_fun (congr_fun conjTranspose_mul_diagUnitMat a) b
      by_cases hw0 : 0 ≤ w 0 <;> fin_cases i <;> fin_cases j <;>
        simp [curlEigVec, hw, hr, hw0, curlEigVec1_of_diag hr hw, hermitianDot_neg_left,
          hermitianDot_neg_right, hdiag]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi hj; simp only [curlEigVec, hw, ↓reduceIte, Matrix.one_apply_eq]
        exact hermitianDot_curlEigVec1_self hw
      · subst hi; simp only [curlEigVec, hw, ↓reduceIte, hj, hr, Matrix.one_apply_ne (Ne.symm hj)]
        exact hermitianDot_curlEigVec1_nonDiag hw j
      · subst hj; simp only [curlEigVec, hw, ↓reduceIte, hi, hr, Matrix.one_apply_ne hi]
        rw [← hermitianDot_conj_symm, hermitianDot_curlEigVec1_nonDiag hw i, star_zero]
      · simp only [curlEigVec, hw, ↓reduceIte, hi, hj, hr, Matrix.one_apply]
        exact hermitianDot_curlEigVecNonDiag hr hi hj

/-- Unitarity $V_w V_w^\dagger = I_3$ for all $w \in \mathbb{R}^3$
(`\eqref{eq:normality_general}`). -/
theorem curlEigMat_mul_conjTranspose (w : Vec3R) : curlEigMat w * (curlEigMat w)ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mpr (conjTranspose_mul_curlEigMat w)

private lemma cross_smul_right (c : ℂ) (u v : Vec3C) : u ⨯₃ (c • v) = c • (u ⨯₃ v) :=
  (crossProduct u).map_smul c v
private lemma cross_sub_right (u v₁ v₂ : Vec3C) : u ⨯₃ (v₁ - v₂) = u ⨯₃ v₁ - u ⨯₃ v₂ :=
  (crossProduct u).map_sub v₁ v₂

private lemma crossProduct_curlEigVec (w : Vec3R) (d : Fin 3) :
    realToComplexVec w ⨯₃ curlEigVec w d =
      (-Complex.I * (curlEigVal w d : ℂ)) • curlEigVec w d := by
  by_cases hw : w = 0
  · subst hw; simp [curlEigVec]
  · simp only [curlEigVec, hw, ↓reduceIte]
    by_cases hd0 : d = 0
    · subst hd0; simp only [↓reduceIte, curlEigVec1, curlEigVal_zero, Complex.ofReal_zero,
        mul_zero, zero_smul]; rw [cross_smul_right, cross_self, smul_zero]
    · simp only [hd0, ↓reduceIte]
      by_cases hr : diffVecR w = 0
      · simp only [hr, ↓reduceIte]
        have hnorm := euclidNormR_of_diag hr
        have hcases : d = 1 ∨ d = 2 := by fin_cases d <;> simp at hd0 ⊢
        by_cases hpos : 0 ≤ w 0 <;> simp only [hpos, ↓reduceIte] <;>
          rw [crossProduct_diagUnitEigVec hr] <;> rcases hcases with rfl | rfl
        · rw [show diagSpecialEigVal (w 0) 1 = curlEigVal w 1 by
            rw [diagSpecialEigVal_one, curlEigVal_one, hnorm, abs_of_nonneg hpos]; ring]
        · rw [show diagSpecialEigVal (w 0) 2 = curlEigVal w 2 by
            rw [diagSpecialEigVal_two, curlEigVal_two, hnorm, abs_of_nonneg hpos]; ring]
        · simp [show diagSpecialEigVal (w 0) 2 = curlEigVal w 1 by
            rw [diagSpecialEigVal_two, curlEigVal_one, hnorm, abs_of_neg (lt_of_not_ge hpos)]; ring]
        · simp [show diagSpecialEigVal (w 0) 1 = curlEigVal w 2 by
            rw [diagSpecialEigVal_one, curlEigVal_two, hnorm, abs_of_neg (lt_of_not_ge hpos)]; ring]
      · simp only [hr, ↓reduceIte, curlEigVecNonDiag]
        have hn2 : (normSqR w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSqR_pos hw).ne'
        have hnu : (eigScaleNu w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (eigScaleNu_pos hr).ne'
        have hsq : (curlEigVal w d : ℂ) ^ 2 = (normSqR w : ℂ) := by
          rw [← Complex.ofReal_pow, curlEigVal_sq_of_ne_zero hd0]
        rw [cross_smul_right, cross_sub_right, cross_sub_right, cross_smul_right, cross_self,
          smul_zero, zero_sub, crossProduct_ones_eq_diffVecR, cross_smul_right, cross_smul_right,
          crossProduct_diffVecR]
        ext i; simp only [Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul,
          Complex.ofReal_div, Complex.ofReal_inv]
        field_simp [hn2, hnu]; ring_nf; simp [hsq, Complex.I_sq]

/-- Eigenvector property $\mathbf{curl}(v_{d,w} h(w)) = \mu_{d,w} v_{d,w} h(w)$ for all
$w \in \mathbb{R}^3$ and $d \in \mathrm{Fin}\,3$ (`\eqref{eq:eigen_vector_general}`). -/
theorem curl3DC_curlEigVec_modePlaneWave (w : Vec3R) (d : Fin 3) (x : Vec3R) :
    curl3DC (fun y ↦ modePlaneWave w y • curlEigVec w d) x =
      (curlEigVal w d : ℂ) • (modePlaneWave w x • curlEigVec w d) := by
  rw [curl3DC_smul_modePlaneWave, crossProduct_curlEigVec, smul_smul, smul_smul]
  congr 1; rw [mul_right_comm, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I]; ring

/-- Symbol-matrix action $\Phi_w v_{d,w} = -i\mu_{d,w} v_{d,w}$ (Remark item 1, `L439`). -/
theorem curlSymbolMat_mulVec_curlEigVec (w : Vec3R) (d : Fin 3) :
    curlSymbolMat w *ᵥ curlEigVec w d = (-Complex.I * (curlEigVal w d : ℂ)) • curlEigVec w d := by
  rw [curlSymbolMat_mulVec_eq_crossProduct, crossProduct_curlEigVec]

/-- Sign-flip symmetry $v_{1,-w} = -v_{1,w}$ for $w \neq 0$ (Remark item 1, `L433`). -/
theorem curlEigVec_zero_neg_vec {w : Vec3R} (hw : w ≠ 0) :
    curlEigVec (-w) 0 = -curlEigVec w 0 := by
  simp [curlEigVec, hw, neg_ne_zero.mpr hw, curlEigVec1, realToComplexVec_neg]

private lemma curlEigVec_swap_neg_vec {w : Vec3R} (hw : w ≠ 0) {d₁ d₂ : Fin 3}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hswap : curlEigVal w d₁ = -curlEigVal w d₂)
    (hdiag : d₁ ≠ d₂) : curlEigVec (-w) d₁ = curlEigVec w d₂ := by
  simp only [curlEigVec, neg_ne_zero.mpr hw, hw, ↓reduceIte, hd₁, hd₂]
  by_cases hr : diffVecR w = 0
  · have hw0 := diag_w0_ne_zero hr hw
    simp only [hr, diffVecR_neg_vec, neg_zero, ↓reduceIte]
    have h12 : (d₁ = 1 ∧ d₂ = 2) ∨ (d₁ = 2 ∧ d₂ = 1) := by
      fin_cases d₁ <;> fin_cases d₂ <;> simp at hd₁ hd₂ hdiag ⊢
    rcases lt_trichotomy (w 0) 0 with hneg | h0 | hpos
    · have h1 : w 0 ≤ 0 := hneg.le
      have h2 : ¬ 0 ≤ w 0 := not_le.mpr hneg
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h1, h2]
    · exact absurd h0 hw0
    · have h1 : ¬ w 0 ≤ 0 := not_le.mpr hpos
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h1, hpos.le]
  · simp only [hr, diffVecR_neg_vec, neg_eq_zero, ↓reduceIte, curlEigVecNonDiag,
      eigScaleNu_neg_vec, coordSumR_neg_vec, normSqR_neg, realToComplexVec_neg,
      curlEigVal_neg_vec, hswap]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_neg]; ring

/-- Sign-flip symmetry $v_{2,-w} = v_{3,w}$ for $w \neq 0$ (Remark item 1, `L433`). -/
theorem curlEigVec_one_neg_vec {w : Vec3R} (hw : w ≠ 0) : curlEigVec (-w) 1 = curlEigVec w 2 :=
  curlEigVec_swap_neg_vec hw (by decide) (by decide) (by simp [curlEigVal]) (by decide)

/-- Sign-flip symmetry $v_{3,-w} = v_{2,w}$ for $w \neq 0$ (Remark item 1, `L433`). -/
theorem curlEigVec_two_neg_vec {w : Vec3R} (hw : w ≠ 0) : curlEigVec (-w) 2 = curlEigVec w 1 :=
  curlEigVec_swap_neg_vec hw (by decide) (by decide) (by simp [curlEigVal]) (by decide)

/-- Reality of the longitudinal eigenvector $v_{1,w}$ (all components have zero imaginary part). -/
theorem curlEigVec_zero_im (w : Vec3R) (i : Fin 3) : (curlEigVec w 0 i).im = 0 := by
  by_cases hw : w = 0; · subst hw; fin_cases i <;> simp [curlEigVec]
  · simp [curlEigVec, hw, curlEigVec1]

/-- Conjugate symmetry $v_{3,w} = \overline{v_{2,w}}$ for all $w \neq 0$. -/
theorem curlEigVec_two_eq_conj {w : Vec3R} (hw : w ≠ 0) (i : Fin 3) :
    curlEigVec w 2 i = star (curlEigVec w 1 i) := by
  simp only [curlEigVec, hw, ↓reduceIte, Fin.reduceEq]
  by_cases hr : diffVecR w = 0
  · simp only [hr, ↓reduceIte]
    split_ifs <;> fin_cases i <;> simp [diagUnitEigVec_one, diagUnitEigVec_two] <;> ring
  · simp only [hr, ↓reduceIte, curlEigVecNonDiag_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      realToComplexVec_apply, star_mul', star_add, Complex.star_def, map_inv₀, map_div₀, map_neg,
      Complex.conj_ofReal, Complex.conj_I, curlEigVal_one, curlEigVal_two,
      Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_neg]
    ring

/-- Orthogonality $w \cdot v_{d,w} = 0$ for the transverse modes $d \in \{1, 2\}$. -/
theorem dotProduct_curlEigVec_eq_zero (w : Vec3R) {d : Fin 3} (hd : d ≠ 0) :
    realToComplexVec w ⬝ᵥ curlEigVec w d = 0 := by
  by_cases hw : w = 0; · subst hw; simp
  · simp only [curlEigVec, hw, ↓reduceIte, hd]
    by_cases hr : diffVecR w = 0
    · simp only [hr, ↓reduceIte]
      obtain ⟨h01, h12⟩ := (diffVecR_eq_zero_iff w).mp hr
      rcases (by fin_cases d <;> simp at hd ⊢ : d = 1 ∨ d = 2) with rfl | rfl <;>
        split_ifs <;> simp [dotProduct, Fin.sum_univ_three, ← h12, ← h01,
          diagUnitEigVec_one, diagUnitEigVec_two] <;> ring
    · simp only [hr, ↓reduceIte, curlEigVecNonDiag_eq]
      rw [dotProduct_smul, dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct,
        realToComplexVec_dotProduct, dotProduct_nonDiagBaseVec_left hw, dotProduct_diffVecR_left]
      simp

/-- Divergence-freeness of the transverse eigenmodes $v_{d,w} e^{i x \cdot w}$ for $d \in \{1, 2\}$
(`\eqref{eq:cor}`). -/
theorem div3DC_curlEigVec_modePlaneWave (w : Vec3R) {d : Fin 3} (hd : d ≠ 0) (x : Vec3R) :
    div3DC (fun y ↦ modePlaneWave w y • curlEigVec w d) x = 0 := by
  have hcomp : ∀ i : Fin 3, partialDerivC i (fun y ↦ modePlaneWave w y * curlEigVec w d i) x =
      Complex.I * (w i : ℂ) * modePlaneWave w x * curlEigVec w d i := by
    intro i
    have hg := congr_fun (grad3DC_planeWavePhase 1 w x) i
    simp only [grad3DC_apply, planeWavePhase_apply, Pi.smul_apply, realToComplexVec_apply,
      smul_eq_mul, Complex.ofReal_one, mul_one] at hg
    have hmul := partialDerivC_smul_field (differentiableAt_planeWavePhase 1 w x)
      (differentiableAt_const (c := curlEigVec w d i)) i
    rw [partialDerivC_const, mul_zero, add_zero] at hmul
    change partialDerivC i (fun y ↦ planeWavePhase 1 w y * curlEigVec w d i) x = _
    rw [modePlaneWave_apply, hmul, hg]; ring
  rw [div3DC_def, Fin.sum_univ_three]; simp only [Pi.smul_apply, smul_eq_mul, hcomp]
  have hdot := dotProduct_curlEigVec_eq_zero w hd
  simp only [dotProduct, Fin.sum_univ_three, realToComplexVec_apply] at hdot
  linear_combination Complex.I * modePlaneWave w x * hdot

/-- Real part $R_w = \frac{1}{2}(v_{2,w} + \bar{v}_{2,w})$ of $v_{2,w}$ (Remark item 2, `L449`). -/
noncomputable def eigRealPartR (w : Vec3R) (i : Fin 3) : ℝ :=
  ((curlEigVec w 1 i + star (curlEigVec w 1 i)) / 2).re
lemma eigRealPartR_def (w : Vec3R) :
    eigRealPartR w = fun i ↦ ((curlEigVec w 1 i + star (curlEigVec w 1 i)) / 2).re := rfl
lemma eigRealPartR_apply (w : Vec3R) (i : Fin 3) :
    eigRealPartR w i = ((curlEigVec w 1 i + star (curlEigVec w 1 i)) / 2).re := rfl
/-- Imaginary part $I_w = \frac{1}{2i}(v_{2,w} - \bar{v}_{2,w})$ of $v_{2,w}$
(Remark item 2, `L449`). -/
noncomputable def eigImagPartR (w : Vec3R) (i : Fin 3) : ℝ :=
  ((curlEigVec w 1 i - star (curlEigVec w 1 i)) / (2 * Complex.I)).re
lemma eigImagPartR_def (w : Vec3R) : eigImagPartR w =
    fun i ↦ ((curlEigVec w 1 i - star (curlEigVec w 1 i)) / (2 * Complex.I)).re := rfl
lemma eigImagPartR_apply (w : Vec3R) (i : Fin 3) : eigImagPartR w i =
    ((curlEigVec w 1 i - star (curlEigVec w 1 i)) / (2 * Complex.I)).re := rfl
private lemma eigRealPartR_eq_re (w : Vec3R) (i : Fin 3) :
    eigRealPartR w i = (curlEigVec w 1 i).re := by simp [eigRealPartR]
private lemma eigImagPartR_eq_im (w : Vec3R) (i : Fin 3) :
    eigImagPartR w i = (curlEigVec w 1 i).im := by
  rw [eigImagPartR]
  have h : curlEigVec w 1 i - star (curlEigVec w 1 i) =
      (((2 * (curlEigVec w 1 i).im : ℝ) : ℂ) * Complex.I) := by apply Complex.ext <;> simp; ring
  rw [h, Complex.ofReal_mul]
  have hdiv : ((2 : ℝ) : ℂ) * ((curlEigVec w 1 i).im : ℂ) * Complex.I / (2 * Complex.I) =
      ((curlEigVec w 1 i).im : ℂ) := by push_cast; field_simp [Complex.I_ne_zero]
  rw [hdiv, Complex.ofReal_re]

/-- Decomposition $v_{2,w} = R_w + i I_w$ (`L453`). -/
theorem curlEigVec_one_eq_eigReal_add_I_eigImag (w : Vec3R) :
    curlEigVec w 1 =
      realToComplexVec (eigRealPartR w) + Complex.I • realToComplexVec (eigImagPartR w) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, realToComplexVec_apply, smul_eq_mul, eigRealPartR_eq_re,
    eigImagPartR_eq_im, mul_comm Complex.I]
  exact (Complex.re_add_im (curlEigVec w 1 i)).symm
/-- Decomposition $v_{3,w} = R_w - i I_w$ for $w \neq 0$ (`L453`). -/
theorem curlEigVec_two_eq_eigReal_sub_I_eigImag {w : Vec3R} (hw : w ≠ 0) :
    curlEigVec w 2 =
      realToComplexVec (eigRealPartR w) - Complex.I • realToComplexVec (eigImagPartR w) := by
  ext i; rw [curlEigVec_two_eq_conj hw i]
  simp only [Pi.sub_apply, Pi.smul_apply, realToComplexVec_apply, smul_eq_mul, eigRealPartR_eq_re,
    eigImagPartR_eq_im, Complex.star_def]
  apply Complex.ext <;> simp
/-- Orthogonality $w \cdot R_w = 0$ (`L457`). -/
theorem dotProduct_eigRealPartR_eq_zero (w : Vec3R) : w ⬝ᵥ eigRealPartR w = 0 := by
  have h := dotProduct_curlEigVec_eq_zero w (by decide : (1 : Fin 3) ≠ 0)
  rw [curlEigVec_one_eq_eigReal_add_I_eigImag, dotProduct_add, dotProduct_smul,
    realToComplexVec_dotProduct, realToComplexVec_dotProduct] at h
  simpa [smul_eq_mul] using congrArg Complex.re h
/-- Orthogonality $w \cdot I_w = 0$ (`L457`). -/
theorem dotProduct_eigImagPartR_eq_zero (w : Vec3R) : w ⬝ᵥ eigImagPartR w = 0 := by
  have h := dotProduct_curlEigVec_eq_zero w (by decide : (1 : Fin 3) ≠ 0)
  rw [curlEigVec_one_eq_eigReal_add_I_eigImag, dotProduct_add, dotProduct_smul,
    realToComplexVec_dotProduct, realToComplexVec_dotProduct] at h
  simpa [smul_eq_mul] using congrArg Complex.im h
private lemma eigReal_eigImag_relations {w : Vec3R} (hw : w ≠ 0) :
    normSqR (eigRealPartR w) + normSqR (eigImagPartR w) = 1 ∧
      normSqR (eigRealPartR w) - normSqR (eigImagPartR w) = 0 ∧
      eigRealPartR w ⬝ᵥ eigImagPartR w = 0 := by
  have hU := conjTranspose_mul_curlEigMat w
  have h11 : hermitianDot (curlEigVec w 1) (curlEigVec w 1) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, curlEigMat, hermitianDot_def] using
      congr_fun (congr_fun hU 1) 1
  have h21 : hermitianDot (curlEigVec w 2) (curlEigVec w 1) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, curlEigMat, hermitianDot_def] using
      congr_fun (congr_fun hU 2) 1
  rw [curlEigVec_one_eq_eigReal_add_I_eigImag, hermitianDot_lin] at h11
  rw [curlEigVec_two_eq_eigReal_sub_I_eigImag hw, curlEigVec_one_eq_eigReal_add_I_eigImag,
    sub_eq_add_neg, ← neg_smul, hermitianDot_lin] at h21
  have h11_re := congrArg Complex.re h11
  have h21_re := congrArg Complex.re h21
  have h21_im := congrArg Complex.im h21
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_mul, Complex.I_mul_I,
    dotProduct_comm (eigImagPartR w) (eigRealPartR w)] at h11_re h21_re h21_im
  norm_num at h11_re h21_re h21_im; simp only [normSqR_def]
  exact ⟨by linarith, by linarith, by linarith⟩
/-- Orthogonality $R_w \cdot I_w = 0$ for $w \neq 0$ (`L457`). -/
theorem dotProduct_eigRealPartR_eigImagPartR_eq_zero {w : Vec3R} (hw : w ≠ 0) :
    eigRealPartR w ⬝ᵥ eigImagPartR w = 0 := (eigReal_eigImag_relations hw).2.2
/-- Squared norm $|R_w|^2 = 1/2$ for $w \neq 0$ (`L457`). -/
theorem normSqR_eigRealPartR {w : Vec3R} (hw : w ≠ 0) : normSqR (eigRealPartR w) = 1 / 2 := by
  obtain ⟨hsum, hdiff, _⟩ := eigReal_eigImag_relations hw; linarith
/-- Squared norm $|I_w|^2 = 1/2$ for $w \neq 0$ (`L457`). -/
theorem normSqR_eigImagPartR {w : Vec3R} (hw : w ≠ 0) : normSqR (eigImagPartR w) = 1 / 2 := by
  obtain ⟨hsum, hdiff, _⟩ := eigReal_eigImag_relations hw; linarith

end Eigenvectors

end Papers.arxiv_2602_19191
