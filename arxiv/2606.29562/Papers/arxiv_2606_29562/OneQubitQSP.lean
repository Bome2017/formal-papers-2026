module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29562.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One-Qubit QAOA and Quantum Signal Processing Expressibility

This module formalizes Section 3 and Appendix B of Kunal Marwaha, *"The QAOA on the ring of
disagrees"* (`arXiv:2606.29562`):

- Rewriting the depth-$p$ single-qubit QAOA unitary in alternating $R_X(\phi_j) R_Y(\theta/2)$
  form (`oneQubitQaoaUnitary_eq_qspRotUnitary`, `main.tex` L224).
- Formal Laurent-polynomial QSP matrix products $V_r(z) = C(\phi_r) D \cdots D C(\phi_0)$ and
  their structural form (`qspPolyMat_eq_matrix_form`, `main.tex` L943 `\label{eq:matrix-form-V}`).
- Complete characterization of QSP state vectors as the Laurent-pair class $\mathcal{S}_r$
  (`qspPolyVec_range_eq_laurentPairClass`, `main.tex` L296 `\label{thm:state-theorem}`) and the
  unitary corollary (`qspUnitary_range_eq_laurentPairClass`, `main.tex` L312
  `\label{cor:state-theorem}`).
- The one-qubit QAOA expressibility theorem (`expressibility_theorem`, `main.tex` L210
  `\label{thm:express}`).
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset Matrix NormedSpace
open scoped BigOperators ComplexConjugate InnerProductSpace LaurentPolynomial

/-! ### 1. Rewriting the single-qubit QAOA unitary (`main.tex` §3.1, L224) -/

/-- Explicit entry formula for `pauliRot pauliY φ`. -/
theorem pauliRot_pauliY_apply (φ : ℝ) (b c : Bool) :
    pauliRot Cslib.Quantum.pauliY φ b c =
      match b, c with
      | false, false => (Real.cos φ : ℂ)
      | false, true => -(Real.sin φ : ℂ)
      | true, false => (Real.sin φ : ℂ)
      | true, true => (Real.cos φ : ℂ) := by
  rw [pauliRot_eq, exp_neg_I_smul_of_sq_eq_one Cslib.Quantum.pauliY_mul_self φ]
  cases b <;> cases c <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Cslib.Quantum.pauliY_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · ring
  · have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    linear_combination (Real.sin φ : ℂ) * hI
  · have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(Real.sin φ : ℂ) * hI
  · ring

/-- Explicit entry formula for `pauliRot pauliX φ`. -/
theorem pauliRot_pauliX_apply (φ : ℝ) (b c : Bool) :
    pauliRot Cslib.Quantum.pauliX φ b c =
      if b = c then (Real.cos φ : ℂ) else -Complex.I * (Real.sin φ : ℂ) := by
  rw [pauliRot_eq, exp_neg_I_smul_of_sq_eq_one Cslib.Quantum.pauliX_mul_self φ]
  cases b <;> cases c <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Cslib.Quantum.pauliX_apply, smul_eq_mul, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false] <;> ring

/-- Conjugation identity $h_c(\theta) = R_Y(-\theta/2) X R_Y(\theta/2)$ (`main.tex` L257). -/
theorem oneQubitCost_eq_conj_pauliX (θ : ℝ) :
    oneQubitCost θ =
      pauliRot Cslib.Quantum.pauliY (-θ / 2) * Cslib.Quantum.pauliX *
        pauliRot Cslib.Quantum.pauliY (θ / 2) := by
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h; exact h
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h; exact h
  have hneg : -θ / 2 = -(θ / 2) := by ring
  ext b c
  rw [oneQubitCost_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, Fintype.sum_bool, smul_eq_mul,
    pauliRot_pauliY_apply, hneg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  cases b <;> cases c <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, Bool.true_eq_false]
  · have hs : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
      exact_mod_cast hsin
    linear_combination hs
  · have hc : (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
      exact_mod_cast hcos
    linear_combination hc
  · have hc : (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
      exact_mod_cast hcos
    linear_combination hc
  · have hs : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
      exact_mod_cast hsin
    linear_combination -hs

/-- Conjugate transpose of `pauliRot P φ` for Hermitian `P` is `pauliRot P (-φ)`. -/
theorem conjTranspose_pauliRot {P : Matrix Bool Bool ℂ} (hP : P.IsHermitian) (φ : ℝ) :
    (pauliRot P φ)ᴴ = pauliRot P (-φ) := by
  rw [pauliRot_eq, pauliRot_eq, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hP.eq]
  congr 2
  simp

/-- Rotation around $h_c(\theta)$ equals $R_Y(-\theta/2) R_X(\tilde{\gamma}) R_Y(\theta/2)$
(`main.tex` L260). -/
theorem pauliRot_oneQubitCost (θ γ : ℝ) :
    pauliRot (oneQubitCost θ) γ =
      pauliRot Cslib.Quantum.pauliY (-θ / 2) * pauliRot Cslib.Quantum.pauliX γ *
        pauliRot Cslib.Quantum.pauliY (θ / 2) := by
  have hU : pauliRot Cslib.Quantum.pauliY (-θ / 2) ∈ Matrix.unitaryGroup Bool ℂ :=
    pauliRot_mem_unitary Cslib.Quantum.pauliY_isHermitian (-θ / 2)
  have hconj : (pauliRot Cslib.Quantum.pauliY (-θ / 2))ᴴ =
      pauliRot Cslib.Quantum.pauliY (θ / 2) := by
    rw [conjTranspose_pauliRot Cslib.Quantum.pauliY_isHermitian]
    congr 1; ring
  rw [pauliRot_eq, oneQubitCost_eq_conj_pauliX θ, ← hconj]
  have hsmul :
      (-Complex.I * (γ : ℂ)) •
        (pauliRot Cslib.Quantum.pauliY (-θ / 2) * Cslib.Quantum.pauliX *
          (pauliRot Cslib.Quantum.pauliY (-θ / 2))ᴴ) =
      pauliRot Cslib.Quantum.pauliY (-θ / 2) *
        ((-Complex.I * (γ : ℂ)) • Cslib.Quantum.pauliX) *
        (pauliRot Cslib.Quantum.pauliY (-θ / 2))ᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul, exp_unitary_conj hU, ← pauliRot_eq]

/-- Sign flip identity $R_Y(-\theta/2) = R_X(\pi/2) R_Y(\theta/2) R_X(-\pi/2)$
(`main.tex` L268). -/
theorem pauliRot_pauliY_neg_eq (θ : ℝ) :
    pauliRot Cslib.Quantum.pauliY (-θ / 2) =
      pauliRot Cslib.Quantum.pauliX (Real.pi / 2) * pauliRot Cslib.Quantum.pauliY (θ / 2) *
        pauliRot Cslib.Quantum.pauliX (-(Real.pi / 2)) := by
  have hneg : -θ / 2 = -(θ / 2) := by ring
  have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  ext b c
  simp only [Matrix.mul_apply, Fintype.sum_bool, pauliRot_pauliY_apply, pauliRot_pauliX_apply,
    hneg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg]
  cases b <;> cases c <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · linear_combination (Real.cos (θ / 2) : ℂ) * hI
  · linear_combination (Real.sin (θ / 2) : ℂ) * hI
  · linear_combination -(Real.sin (θ / 2) : ℂ) * hI
  · linear_combination (Real.cos (θ / 2) : ℂ) * hI

/-- One layer of single-qubit QAOA in alternating $R_X R_Y$ form (`main.tex` L274). -/
theorem oneQubitQaoaLayer_eq_qsp (θ γ β : ℝ) :
    oneQubitQaoaLayer θ γ β =
      pauliRot Cslib.Quantum.pauliX (β + Real.pi / 2) * pauliRot Cslib.Quantum.pauliY (θ / 2) *
        pauliRot Cslib.Quantum.pauliX (γ - Real.pi / 2) *
        pauliRot Cslib.Quantum.pauliY (θ / 2) := by
  rw [oneQubitQaoaLayer_eq, pauliRot_oneQubitCost, pauliRot_pauliY_neg_eq]
  have h1 :
      pauliRot Cslib.Quantum.pauliX β *
        (pauliRot Cslib.Quantum.pauliX (Real.pi / 2) * pauliRot Cslib.Quantum.pauliY (θ / 2) *
          pauliRot Cslib.Quantum.pauliX (-(Real.pi / 2)) * pauliRot Cslib.Quantum.pauliX γ *
          pauliRot Cslib.Quantum.pauliY (θ / 2)) =
      (pauliRot Cslib.Quantum.pauliX β * pauliRot Cslib.Quantum.pauliX (Real.pi / 2)) *
        pauliRot Cslib.Quantum.pauliY (θ / 2) *
        (pauliRot Cslib.Quantum.pauliX (-(Real.pi / 2)) * pauliRot Cslib.Quantum.pauliX γ) *
        pauliRot Cslib.Quantum.pauliY (θ / 2) := by
    simp only [Matrix.mul_assoc]
  rw [h1, pauliRot_add, pauliRot_add, add_comm (-(Real.pi / 2)) γ, ← sub_eq_add_neg]

/-- Alternating QSP rotation product
$R_X(\phi_{m}) R_Y(\theta/2) \cdots R_X(\phi_1) R_Y(\theta/2)$ (0-indexed). -/
noncomputable def qspRotUnitary (θ : ℝ) : (m : ℕ) → (Fin m → ℝ) → Matrix Bool Bool ℂ
  | 0, _ => 1
  | m + 1, φ =>
      pauliRot Cslib.Quantum.pauliX (φ (Fin.last m)) * pauliRot Cslib.Quantum.pauliY (θ / 2) *
        qspRotUnitary θ m (fun j ↦ φ j.castSucc)

/-- Angle map $(\vec{\tilde{\gamma}}, \vec{\tilde{\beta}}) \mapsto \vec{\phi}$ with
$\phi_{2j-1} = \tilde{\gamma}_j - \pi/2$ and $\phi_{2j} = \tilde{\beta}_j + \pi/2$
(`main.tex` L229). -/
noncomputable def qspAnglesOfQaoa {p : ℕ} (γ β : Fin p → ℝ) : Fin (2 * p) → ℝ := fun i ↦
  if i.val % 2 = 0 then
    γ ⟨i.val / 2, by omega⟩ - Real.pi / 2
  else
    β ⟨i.val / 2, by omega⟩ + Real.pi / 2

/-- Inverse map recovering $\vec{\tilde{\gamma}}$ from QSP angles $\vec{\phi}$. -/
noncomputable def qaoaGammaOfQsp {p : ℕ} (φ : Fin (2 * p) → ℝ) : Fin p → ℝ := fun j ↦
  φ ⟨2 * j.val, by omega⟩ + Real.pi / 2

/-- Evaluation formula for `qaoaGammaOfQsp`. -/
theorem qaoaGammaOfQsp_apply {p : ℕ} (φ : Fin (2 * p) → ℝ) (j : Fin p) :
    qaoaGammaOfQsp φ j = φ ⟨2 * j.val, by omega⟩ + Real.pi / 2 := by
  rfl

/-- Inverse map recovering $\vec{\tilde{\beta}}$ from QSP angles $\vec{\phi}$. -/
noncomputable def qaoaBetaOfQsp {p : ℕ} (φ : Fin (2 * p) → ℝ) : Fin p → ℝ := fun j ↦
  φ ⟨2 * j.val + 1, by omega⟩ - Real.pi / 2

/-- Evaluation formula for `qaoaBetaOfQsp`. -/
theorem qaoaBetaOfQsp_apply {p : ℕ} (φ : Fin (2 * p) → ℝ) (j : Fin p) :
    qaoaBetaOfQsp φ j = φ ⟨2 * j.val + 1, by omega⟩ - Real.pi / 2 := by
  rfl

theorem qspAnglesOfQaoa_inv {p : ℕ} (φ : Fin (2 * p) → ℝ) :
    qspAnglesOfQaoa (qaoaGammaOfQsp φ) (qaoaBetaOfQsp φ) = φ := by
  funext i
  simp only [qspAnglesOfQaoa, qaoaGammaOfQsp, qaoaBetaOfQsp]
  split_ifs with h
  · have hidx : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * p)) = i := by
      ext; dsimp only; omega
    rw [hidx]; ring
  · have hidx : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * p)) = i := by
      ext; dsimp only; omega
    rw [hidx]; ring

/-- **Claim (`main.tex` §3.1, L224)**: The depth-$p$ single-qubit QAOA unitary equals the
alternating product $R_X(\phi_{2p}) R_Y(\theta/2) \cdots R_X(\phi_1) R_Y(\theta/2)$ where
$\phi_{2j} = \tilde{\beta}_j + \pi/2$ and $\phi_{2j-1} = \tilde{\gamma}_j - \pi/2$. -/
theorem oneQubitQaoaUnitary_eq_qspRotUnitary (p : ℕ) (θ : ℝ) (γ β : Fin p → ℝ) :
    oneQubitQaoaUnitary θ p γ β = qspRotUnitary θ (2 * p) (qspAnglesOfQaoa γ β) := by
  induction p with
  | zero =>
    rw [oneQubitQaoaUnitary_zero, qspRotUnitary]
  | succ p ih =>
    rw [oneQubitQaoaUnitary_succ, oneQubitQaoaLayer_eq_qsp, ih]
    change _ = qspRotUnitary θ ((2 * p + 1) + 1) (qspAnglesOfQaoa γ β)
    rw [qspRotUnitary, qspRotUnitary]
    have hlast : qspAnglesOfQaoa γ β (Fin.last (2 * p + 1)) = β (Fin.last p) + Real.pi / 2 := by
      simp only [qspAnglesOfQaoa, Fin.val_last]
      have hmod : (2 * p + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      congr 2; ext; simp; omega
    have hprev :
        qspAnglesOfQaoa γ β (Fin.last (2 * p)).castSucc = γ (Fin.last p) - Real.pi / 2 := by
      simp only [qspAnglesOfQaoa, Fin.val_castSucc, Fin.val_last]
      have hmod : (2 * p) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
      congr 2; ext; simp
    have htail :
        (fun j : Fin (2 * p) ↦ qspAnglesOfQaoa γ β j.castSucc.castSucc) =
          qspAnglesOfQaoa (fun j : Fin p ↦ γ j.castSucc) (fun j : Fin p ↦ β j.castSucc) := by
      funext j
      simp only [qspAnglesOfQaoa, Fin.val_castSucc]
      split_ifs <;> rfl
    rw [hlast, hprev, htail]
    simp only [Matrix.mul_assoc]

/-! ### 2. Formal Laurent-polynomial QSP matrices (`main.tex` §3.2 & Appendix B) -/

/-- The rotation matrix $C(\phi) = \begin{pmatrix} \cos\phi & -\sin\phi \\ \sin\phi & \cos\phi
\end{pmatrix}$ over $\mathbb{R}[z, z^{-1}]$ (`main.tex` L285). -/
noncomputable def qspC (φ : ℝ) : Matrix Bool Bool ℝ[T;T⁻¹] :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => LaurentPolynomial.C (Real.cos φ)
    | false, true => LaurentPolynomial.C (-Real.sin φ)
    | true, false => LaurentPolynomial.C (Real.sin φ)
    | true, true => LaurentPolynomial.C (Real.cos φ)

/-- The diagonal signal matrix $D = \begin{pmatrix} z^{-1} & 0 \\ 0 & z \end{pmatrix}$ over
$\mathbb{R}[z, z^{-1}]$ (`main.tex` L289). -/
noncomputable def qspD : Matrix Bool Bool ℝ[T;T⁻¹] :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => LaurentPolynomial.T (-1)
    | false, true => 0
    | true, false => 0
    | true, true => LaurentPolynomial.T 1

/-- The QSP Laurent-polynomial matrix $V_r(z) = C(\phi_r) D C(\phi_{r-1}) D \cdots D C(\phi_0)$. -/
noncomputable def qspPolyMat : (r : ℕ) → (Fin (r + 1) → ℝ) → Matrix Bool Bool ℝ[T;T⁻¹]
  | 0, φ => qspC (φ 0)
  | r + 1, φ => qspC (φ (Fin.last (r + 1))) * qspD * qspPolyMat r (fun j ↦ φ j.castSucc)

/-- Base case of `qspPolyMat`. -/
theorem qspPolyMat_zero (φ : Fin 1 → ℝ) : qspPolyMat 0 φ = qspC (φ 0) := by
  rfl

/-- Step equation of `qspPolyMat`. -/
theorem qspPolyMat_succ (r : ℕ) (φ : Fin (r + 2) → ℝ) :
    qspPolyMat (r + 1) φ =
      qspC (φ (Fin.last (r + 1))) * qspD * qspPolyMat r (fun j ↦ φ j.castSucc) := by
  rfl

/-- The QSP first-column Laurent pair $(A, B) = V_r(z) \begin{pmatrix} 1 \\ 0 \end{pmatrix}$
(`main.tex` L301). -/
noncomputable def qspPolyVec (r : ℕ) (φ : Fin (r + 1) → ℝ) : ℝ[T;T⁻¹] × ℝ[T;T⁻¹] :=
  (qspPolyMat r φ false false, qspPolyMat r φ true false)

/-- Construct the $2 \times 2$ QSP matrix $\begin{pmatrix} A & -B^\# \\ B & A^\# \end{pmatrix}$
from a Laurent pair $(A, B)$ (`main.tex` L955). -/
noncomputable def qspPairMat (A B : ℝ[T;T⁻¹]) : Matrix Bool Bool ℝ[T;T⁻¹] :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => A
    | false, true => -LaurentPolynomial.invert B
    | true, false => B
    | true, true => LaurentPolynomial.invert A

/-- `qspC φ` written in `qspPairMat` form. -/
theorem qspC_eq_qspPairMat (φ : ℝ) :
    qspC φ = qspPairMat (LaurentPolynomial.C (Real.cos φ)) (LaurentPolynomial.C (Real.sin φ)) := by
  ext b c
  cases b <;> cases c <;> simp [qspC, qspPairMat, LaurentPolynomial.invert_C]

/-- Extracting `qspPolyVec` from a `qspPairMat` identification of `qspPolyMat`. -/
theorem qspPolyVec_eq_of_qspPolyMat_eq {r : ℕ} {φ : Fin (r + 1) → ℝ} {A B : ℝ[T;T⁻¹]}
    (h : qspPolyMat r φ = qspPairMat A B) :
    qspPolyVec r φ = (A, B) := by
  simp only [qspPolyVec, h, qspPairMat, Matrix.of_apply]

/-- Construct the $2 \times 2$ matrix
$\begin{pmatrix} z^{-1} A & -z B^\# \\ z^{-1} B & z A^\# \end{pmatrix}$
(`main.tex` L322). -/
noncomputable def qspShiftedPairMat (A B : ℝ[T;T⁻¹]) : Matrix Bool Bool ℝ[T;T⁻¹] :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => LaurentPolynomial.T (-1) * A
    | false, true => -(LaurentPolynomial.T 1 * LaurentPolynomial.invert B)
    | true, false => LaurentPolynomial.T (-1) * B
    | true, true => LaurentPolynomial.T 1 * LaurentPolynomial.invert A

/-- Left multiplication of `qspPairMat A B` by `qspD`. -/
theorem qspD_mul_qspPairMat (A B : ℝ[T;T⁻¹]) :
    qspD * qspPairMat A B =
      qspPairMat (LaurentPolynomial.T (-1) * A) (LaurentPolynomial.T 1 * B) := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, qspD, qspPairMat, LaurentPolynomial.invert_T]

/-- Right multiplication of `qspPairMat A B` by `qspD`. -/
theorem qspPairMat_mul_qspD (A B : ℝ[T;T⁻¹]) :
    qspPairMat A B * qspD = qspShiftedPairMat A B := by
  apply Matrix.ext
  intro b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspD, qspPairMat, qspShiftedPairMat,
      Matrix.of_apply, mul_zero, add_zero, zero_add]
  · exact mul_comm _ _
  · rw [neg_mul, mul_comm]
  · exact mul_comm _ _
  · exact mul_comm _ _

/-- Left multiplication of `qspPairMat A B` by `qspC φ`. -/
theorem qspC_mul_qspPairMat (φ : ℝ) (A B : ℝ[T;T⁻¹]) :
    qspC φ * qspPairMat A B =
      qspPairMat (LaurentPolynomial.C (Real.cos φ) * A - LaurentPolynomial.C (Real.sin φ) * B)
        (LaurentPolynomial.C (Real.sin φ) * A + LaurentPolynomial.C (Real.cos φ) * B) := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, qspC, qspPairMat, LaurentPolynomial.invert_C] <;>
    ring

/-- **Lemma (`main.tex` Appendix B.2, L943 `\label{eq:matrix-form-V}`)**:
If $V_r(z) = C(\phi_r) D \cdots D C(\phi_0)$ has first column $(A, B)^T$, then
$V_r(z) = \begin{pmatrix} A & -B^\# \\ B & A^\# \end{pmatrix}$. -/
theorem qspPolyMat_eq_matrix_form (r : ℕ) (φ : Fin (r + 1) → ℝ) :
    qspPolyMat r φ = qspPairMat (qspPolyVec r φ).1 (qspPolyVec r φ).2 := by
  have hex : ∀ (r : ℕ) (φ : Fin (r + 1) → ℝ),
      ∃ A B : ℝ[T;T⁻¹], qspPolyMat r φ = qspPairMat A B := by
    intro r
    induction r with
    | zero =>
      intro φ
      refine ⟨LaurentPolynomial.C (Real.cos (φ 0)), LaurentPolynomial.C (Real.sin (φ 0)), ?_⟩
      ext b c
      cases b <;> cases c <;> simp [qspPolyMat, qspC, qspPairMat, LaurentPolynomial.invert_C]
    | succ r ih =>
      intro φ
      obtain ⟨A, B, hAB⟩ := ih (fun j ↦ φ j.castSucc)
      refine ⟨LaurentPolynomial.C (Real.cos (φ (Fin.last (r + 1)))) *
          (LaurentPolynomial.T (-1) * A) -
        LaurentPolynomial.C (Real.sin (φ (Fin.last (r + 1)))) *
          (LaurentPolynomial.T 1 * B),
        LaurentPolynomial.C (Real.sin (φ (Fin.last (r + 1)))) *
          (LaurentPolynomial.T (-1) * A) +
        LaurentPolynomial.C (Real.cos (φ (Fin.last (r + 1)))) *
          (LaurentPolynomial.T 1 * B), ?_⟩
      rw [qspPolyMat, hAB, Matrix.mul_assoc, qspD_mul_qspPairMat, qspC_mul_qspPairMat]
  obtain ⟨A, B, hAB⟩ := hex r φ
  have h1 : (qspPolyVec r φ).1 = A := by simp [qspPolyVec, hAB, qspPairMat]
  have h2 : (qspPolyVec r φ).2 = B := by simp [qspPolyVec, hAB, qspPairMat]
  rw [h1, h2, hAB]

private lemma laurentPairClass_step_D {r : ℕ} {A B : ℝ[T;T⁻¹]}
    (hAB : (A, B) ∈ laurentPairClass r) :
    (LaurentPolynomial.T (-1) * A, LaurentPolynomial.T 1 * B) ∈ laurentPairClass (r + 1) := by
  rw [mem_laurentPairClass_iff] at hAB ⊢
  rcases hAB with ⟨hdegA, hdegB, hparA, hparB, hnorm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [laurentDegree_le_iff]
    intro j hj
    rw [coeff_T_mul]
    apply laurentDegree_le_iff.mp hdegA
    omega
  · rw [laurentDegree_le_iff]
    intro j hj
    rw [coeff_T_mul]
    apply laurentDegree_le_iff.mp hdegB
    omega
  · rw [hasLaurentParity_iff]
    intro j hj
    rw [coeff_T_mul] at hj
    have hev := (hasLaurentParity_iff.mp hparA) (j - (-1)) hj
    obtain ⟨k, hk⟩ := hev
    exact ⟨k - 1, by omega⟩
  · rw [hasLaurentParity_iff]
    intro j hj
    rw [coeff_T_mul] at hj
    have hev := (hasLaurentParity_iff.mp hparB) (j - 1) hj
    obtain ⟨k, hk⟩ := hev
    exact ⟨k, by omega⟩
  · simp only [map_mul, LaurentPolynomial.invert_T, neg_neg]
    have hT1 : (LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    have hT2 : (LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    calc
      LaurentPolynomial.T (-1) * A * (LaurentPolynomial.T 1 * LaurentPolynomial.invert A) +
          LaurentPolynomial.T 1 * B * (LaurentPolynomial.T (-1) * LaurentPolynomial.invert B)
        = (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) *
              (A * LaurentPolynomial.invert A) +
            (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) *
              (B * LaurentPolynomial.invert B) := by
            ring
      _ = A * LaurentPolynomial.invert A + B * LaurentPolynomial.invert B := by
            rw [hT1, hT2, one_mul, one_mul]
      _ = 1 := hnorm

private lemma laurentPairClass_step_C {r : ℕ} (φ : ℝ) {A B : ℝ[T;T⁻¹]}
    (hAB : (A, B) ∈ laurentPairClass r) :
    (LaurentPolynomial.C (Real.cos φ) * A - LaurentPolynomial.C (Real.sin φ) * B,
      LaurentPolynomial.C (Real.sin φ) * A + LaurentPolynomial.C (Real.cos φ) * B) ∈
      laurentPairClass r := by
  rw [mem_laurentPairClass_iff] at hAB ⊢
  rcases hAB with ⟨hdegA, hdegB, hparA, hparB, hnorm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (laurentDegree_sub_le _ _).trans
      (max_le ((laurentDegree_smul_le _ _).trans hdegA) ((laurentDegree_smul_le _ _).trans hdegB))
  · exact (laurentDegree_add_le _ _).trans
      (max_le ((laurentDegree_smul_le _ _).trans hdegA) ((laurentDegree_smul_le _ _).trans hdegB))
  · rw [hasLaurentParity_iff]
    intro j hj
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul, coeff_C_mul] at hj
    by_cases hA0 : A.coeff j = 0
    · have hB0 : B.coeff j ≠ 0 := by intro hB; simp [hA0, hB] at hj
      exact (hasLaurentParity_iff.mp hparB) j hB0
    · exact (hasLaurentParity_iff.mp hparA) j hA0
  · rw [hasLaurentParity_iff]
    intro j hj
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul] at hj
    by_cases hA0 : A.coeff j = 0
    · have hB0 : B.coeff j ≠ 0 := by intro hB; simp [hA0, hB] at hj
      exact (hasLaurentParity_iff.mp hparB) j hB0
    · exact (hasLaurentParity_iff.mp hparA) j hA0
  · simp only [map_sub, map_add, map_mul, LaurentPolynomial.invert_C]
    have htrig :
        (LaurentPolynomial.C (Real.cos φ) : ℝ[T;T⁻¹]) ^ 2 +
          (LaurentPolynomial.C (Real.sin φ) : ℝ[T;T⁻¹]) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, Real.cos_sq_add_sin_sq, map_one]
    calc
      (LaurentPolynomial.C (Real.cos φ) * A - LaurentPolynomial.C (Real.sin φ) * B) *
          (LaurentPolynomial.C (Real.cos φ) * LaurentPolynomial.invert A -
            LaurentPolynomial.C (Real.sin φ) * LaurentPolynomial.invert B) +
        (LaurentPolynomial.C (Real.sin φ) * A + LaurentPolynomial.C (Real.cos φ) * B) *
          (LaurentPolynomial.C (Real.sin φ) * LaurentPolynomial.invert A +
            LaurentPolynomial.C (Real.cos φ) * LaurentPolynomial.invert B)
        = (LaurentPolynomial.C (Real.cos φ) ^ 2 + LaurentPolynomial.C (Real.sin φ) ^ 2) *
            (A * LaurentPolynomial.invert A + B * LaurentPolynomial.invert B) := by ring
      _ = 1 := by rw [htrig, hnorm, one_mul]

private lemma exists_angle_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = x ∧ Real.sin φ = y := by
  let z : ℂ := ⟨x, y⟩
  have hnorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [z, sq] using h
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  refine ⟨z.arg, ?_, ?_⟩
  · have hz0 : z ≠ 0 := by intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm
    have hre := Complex.cos_arg hz0
    rw [hnorm, div_one] at hre
    exact hre
  · have him := Complex.sin_arg z
    rw [hnorm, div_one] at him
    exact him

/-- Helper: top-coefficient orthogonality $a_r a_{-r} + b_r b_{-r} = 0$ for
$(A, B) \in \mathcal{S}_r$ when $r \ge 1$ (`main.tex` L904–908). -/
private lemma top_coeff_orthog_of_mem_laurentPairClass {r : ℕ} (hr : 1 ≤ r) {A B : ℝ[T;T⁻¹]}
    (hAB : (A, B) ∈ laurentPairClass r) :
    A.coeff r * A.coeff (-r) + B.coeff r * B.coeff (-r) = 0 := by
  rw [mem_laurentPairClass_iff] at hAB
  rcases hAB with ⟨hdegA, hdegB, _, _, hnorm⟩
  have hcoeff := congr_arg (fun f : ℝ[T;T⁻¹] ↦ f.coeff (2 * (r : ℤ))) hnorm
  have h1 : (1 : ℝ[T;T⁻¹]).coeff (2 * (r : ℤ)) = 0 := by
    change (LaurentPolynomial.C (1 : ℝ)).coeff (2 * (r : ℤ)) = 0
    rw [LaurentPolynomial.C_apply]
    have hne : (2 * (r : ℤ)) ≠ 0 := by omega
    simp [hne]
  rw [h1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff
  have hprod : ∀ f : ℝ[T;T⁻¹], laurentDegree f ≤ r →
      (f * LaurentPolynomial.invert f).coeff (2 * (r : ℤ)) = f.coeff r * f.coeff (-r) := by
    intro f hdeg
    rw [AddMonoidAlgebra.coeff_mul]
    have hzero : ∀ a ∈ f.coeff.support, ∀ b ∈ (LaurentPolynomial.invert f).coeff.support,
        (if a + b = 2 * (r : ℤ) then f.coeff a * (LaurentPolynomial.invert f).coeff b else 0) =
        (if a = (r : ℤ) ∧ b = (r : ℤ) then
          f.coeff r * (LaurentPolynomial.invert f).coeff r else 0) := by
      intro a ha b hb
      have ha_le : a.natAbs ≤ r := (natAbs_le_laurentDegree_of_mem_support ha).trans hdeg
      have hb_le : b.natAbs ≤ r :=
        (natAbs_le_laurentDegree_of_mem_support hb).trans (by rw [laurentDegree_invert]; exact hdeg)
      split_ifs with h1 h2 h2
      · rcases h2 with ⟨rfl, rfl⟩; rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    calc
      ∑ a ∈ f.coeff.support, ∑ b ∈ (LaurentPolynomial.invert f).coeff.support,
          (if a + b = 2 * (r : ℤ) then f.coeff a * (LaurentPolynomial.invert f).coeff b else 0)
        = ∑ a ∈ f.coeff.support, ∑ b ∈ (LaurentPolynomial.invert f).coeff.support,
            (if a = (r : ℤ) ∧ b = (r : ℤ) then
              f.coeff r * (LaurentPolynomial.invert f).coeff r else 0) := by
              apply Finset.sum_congr rfl; intro a ha
              apply Finset.sum_congr rfl; intro b hb
              exact hzero a ha b hb
      _ = f.coeff r * f.coeff (-r) := by
            by_cases har : (r : ℤ) ∈ f.coeff.support
            · rw [Finset.sum_eq_single (r : ℤ)]
              · by_cases hbr : (r : ℤ) ∈ (LaurentPolynomial.invert f).coeff.support
                · rw [Finset.sum_eq_single (r : ℤ)]
                  · simp [LaurentPolynomial.invert_apply]
                  · intro b _ hbne; simp [hbne]
                  · intro h; exact (h hbr).elim
                · have hb0 : f.coeff (-r) = 0 := by
                    rw [Finsupp.mem_support_iff, not_not] at hbr
                    simpa [LaurentPolynomial.invert_apply] using hbr
                  rw [hb0, mul_zero]
                  apply Finset.sum_eq_zero
                  intro b hb
                  have hbne : b ≠ (r : ℤ) := fun h ↦ hbr (h ▸ hb)
                  simp [hbne]
              · intro a _ hane
                apply Finset.sum_eq_zero; intro b _; simp [hane]
              · intro h; exact (h har).elim
            · have ha0 : f.coeff r = 0 := by
                rw [Finsupp.mem_support_iff, not_not] at har; exact har
              simp [ha0]
  rw [hprod A hdegA, hprod B hdegB] at hcoeff
  exact hcoeff

/-- **Claim (`main.tex` §3.2, L296 `\label{thm:state-theorem}`)**:
For every $r \ge 0$, the set of first-column Laurent polynomial pairs generated by
$C(\phi_r) D C(\phi_{r-1}) D \cdots D C(\phi_0) \binom{1}{0}$ equals $\mathcal{S}_r$. -/
theorem qspPolyVec_range_eq_laurentPairClass (r : ℕ) :
    Set.range (qspPolyVec r) = laurentPairClass r := by
  ext ⟨A, B⟩
  constructor
  · rintro ⟨φ, hφ⟩
    rw [← hφ]
    clear hφ A B
    induction r with
    | zero =>
      have hvec : qspPolyVec 0 φ =
          (LaurentPolynomial.C (Real.cos (φ 0)), LaurentPolynomial.C (Real.sin (φ 0))) := by
        simp [qspPolyVec, qspPolyMat, qspC]
      rw [hvec, mem_laurentPairClass_iff]
      refine ⟨laurentDegree_C _, laurentDegree_C _, ?_, ?_, ?_⟩
      · rw [hasLaurentParity_iff]
        intro j hj
        rw [LaurentPolynomial.C_apply] at hj
        have hj0 : j = 0 := by by_contra h; simp [h] at hj
        subst hj0; simp
      · rw [hasLaurentParity_iff]
        intro j hj
        rw [LaurentPolynomial.C_apply] at hj
        have hj0 : j = 0 := by by_contra h; simp [h] at hj
        subst hj0; simp
      · simp only [LaurentPolynomial.invert_C, ← map_mul, ← map_add]
        have hsq : Real.cos (φ 0) * Real.cos (φ 0) + Real.sin (φ 0) * Real.sin (φ 0) = 1 := by
          simpa [sq] using Real.cos_sq_add_sin_sq (φ 0)
        rw [hsq, map_one]
    | succ r ih =>
      have hmat : qspPolyMat (r + 1) φ =
          qspC (φ (Fin.last (r + 1))) *
            (qspD * qspPairMat (qspPolyVec r (fun j ↦ φ j.castSucc)).1
              (qspPolyVec r (fun j ↦ φ j.castSucc)).2) := by
        rw [qspPolyMat, Matrix.mul_assoc, ← qspPolyMat_eq_matrix_form]
      rw [qspD_mul_qspPairMat, qspC_mul_qspPairMat] at hmat
      have hvec : qspPolyVec (r + 1) φ =
          (LaurentPolynomial.C (Real.cos (φ (Fin.last (r + 1)))) *
              (LaurentPolynomial.T (-1) * (qspPolyVec r (fun j ↦ φ j.castSucc)).1) -
            LaurentPolynomial.C (Real.sin (φ (Fin.last (r + 1)))) *
              (LaurentPolynomial.T 1 * (qspPolyVec r (fun j ↦ φ j.castSucc)).2),
           LaurentPolynomial.C (Real.sin (φ (Fin.last (r + 1)))) *
              (LaurentPolynomial.T (-1) * (qspPolyVec r (fun j ↦ φ j.castSucc)).1) +
            LaurentPolynomial.C (Real.cos (φ (Fin.last (r + 1)))) *
              (LaurentPolynomial.T 1 * (qspPolyVec r (fun j ↦ φ j.castSucc)).2)) := by
        simp [qspPolyVec, hmat, qspPairMat]
      rw [hvec]
      exact laurentPairClass_step_C _ (laurentPairClass_step_D (ih (fun j ↦ φ j.castSucc)))
  · intro hAB
    induction r generalizing A B with
    | zero =>
      rw [mem_laurentPairClass_iff] at hAB
      rcases hAB with ⟨hdegA, hdegB, _, _, hnorm⟩
      have hA : A = LaurentPolynomial.C (A.coeff 0) := by
        ext j
        rw [LaurentPolynomial.C_apply]
        split_ifs with h0
        · subst h0; rfl
        · exact laurentDegree_le_iff.mp hdegA j (by omega)
      have hB : B = LaurentPolynomial.C (B.coeff 0) := by
        ext j
        rw [LaurentPolynomial.C_apply]
        split_ifs with h0
        · subst h0; rfl
        · exact laurentDegree_le_iff.mp hdegB j (by omega)
      have hsq : A.coeff 0 ^ 2 + B.coeff 0 ^ 2 = 1 := by
        rw [hA, hB] at hnorm
        have h0 := congr_arg (fun f : ℝ[T;T⁻¹] ↦ f.coeff 0) hnorm
        simp only [LaurentPolynomial.invert_C, ← map_mul, ← map_add,
          LaurentPolynomial.C_apply, ↓reduceIte] at h0
        have h1 : (1 : ℝ[T;T⁻¹]).coeff 0 = 1 := by
          change (LaurentPolynomial.C (1 : ℝ)).coeff 0 = 1
          simp
        rw [h1] at h0
        nlinarith
      obtain ⟨φ0, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one hsq
      refine ⟨fun _ ↦ φ0, ?_⟩
      simp [qspPolyVec, qspPolyMat, qspC, hcos, hsin, ← hA, ← hB]
    | succ r ih =>
      have horth := top_coeff_orthog_of_mem_laurentPairClass (Nat.succ_pos r) hAB
      let ar := A.coeff (r + 1 : ℕ)
      let br := B.coeff (r + 1 : ℕ)
      let am := A.coeff (-(r + 1 : ℕ))
      let bm := B.coeff (-(r + 1 : ℕ))
      have hexφ : ∃ φ : ℝ,
          Real.cos φ * ar + Real.sin φ * br = 0 ∧
          -Real.sin φ * am + Real.cos φ * bm = 0 := by
        by_cases htop : ar = 0 ∧ br = 0
        · by_cases hbot : am = 0 ∧ bm = 0
          · exact ⟨0, by simp [htop.1, htop.2], by simp [hbot.1, hbot.2]⟩
          · have hpos : 0 < am ^ 2 + bm ^ 2 := by
              rcases not_and_or.mp hbot with ha | hb
              · positivity
              · positivity
            let R := Real.sqrt (am ^ 2 + bm ^ 2)
            have hRpos : 0 < R := Real.sqrt_pos.mpr hpos
            have hsq : (am / R) ^ 2 + (bm / R) ^ 2 = 1 := by
              rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
            obtain ⟨φ, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one hsq
            refine ⟨φ, by simp [htop.1, htop.2], ?_⟩
            rw [hcos, hsin]
            field_simp [hRpos.ne']
            ring
        · have hpos : 0 < ar ^ 2 + br ^ 2 := by
            rcases not_and_or.mp htop with ha | hb
            · positivity
            · positivity
          let R := Real.sqrt (ar ^ 2 + br ^ 2)
          have hRpos : 0 < R := Real.sqrt_pos.mpr hpos
          have hsq : (-br / R) ^ 2 + (ar / R) ^ 2 = 1 := by
            rw [div_pow, div_pow, ← add_div, neg_sq, add_comm, Real.sq_sqrt hpos.le,
              div_self hpos.ne']
          obtain ⟨φ, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one hsq
          refine ⟨φ, ?_, ?_⟩
          · rw [hcos, hsin]; field_simp [hRpos.ne']; ring
          · rw [hcos, hsin]
            have h1 : -(ar / R) * am + -br / R * bm = -(ar * am + br * bm) / R := by ring
            rw [h1]
            have horth' : ar * am + br * bm = 0 := horth
            rw [horth', neg_zero, zero_div]
      obtain ⟨φlast, hA'top, hB'bot⟩ := hexφ
      let A' := LaurentPolynomial.C (Real.cos (-φlast)) * A -
        LaurentPolynomial.C (Real.sin (-φlast)) * B
      let B' := LaurentPolynomial.C (Real.sin (-φlast)) * A +
        LaurentPolynomial.C (Real.cos (-φlast)) * B
      have hA'B' : (A', B') ∈ laurentPairClass (r + 1) := laurentPairClass_step_C (-φlast) hAB
      have hA'top' : A'.coeff (r + 1 : ℕ) = 0 := by
        simp only [A', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul,
          Real.cos_neg, Real.sin_neg]
        linarith
      have hB'bot' : B'.coeff (-(r + 1 : ℕ)) = 0 := by
        simp only [B', AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
          Real.cos_neg, Real.sin_neg]
        linarith
      let At := LaurentPolynomial.T 1 * A'
      let Bt := LaurentPolynomial.T (-1) * B'
      have hAtBt : (At, Bt) ∈ laurentPairClass r := by
        rw [mem_laurentPairClass_iff] at hA'B' ⊢
        rcases hA'B' with ⟨hdegA', hdegB', hparA', hparB', hnorm'⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [laurentDegree_le_iff]
          intro j hj
          rw [coeff_T_mul]
          by_cases hgt : r + 1 < (j - 1).natAbs
          · exact laurentDegree_le_iff.mp hdegA' (j - 1) hgt
          · have hcase : j - 1 = (r + 1 : ℤ) ∨ j - 1 = (r : ℤ) := by omega
            rcases hcase with h1 | h2
            · rw [h1]; exact hA'top'
            · by_contra hne
              have hev := (hasLaurentParity_iff.mp hparA') (j - 1) hne
              rw [h2] at hev
              obtain ⟨k, hk⟩ := hev
              omega
        · rw [laurentDegree_le_iff]
          intro j hj
          rw [coeff_T_mul]
          by_cases hgt : r + 1 < (j - (-1)).natAbs
          · exact laurentDegree_le_iff.mp hdegB' (j - (-1)) hgt
          · have hcase : j - (-1) = -((r + 1 : ℕ) : ℤ) ∨ j - (-1) = -(r : ℤ) := by omega
            rcases hcase with h1 | h2
            · rw [h1]; exact hB'bot'
            · by_contra hne
              have hev := (hasLaurentParity_iff.mp hparB') (j - (-1)) hne
              rw [h2] at hev
              obtain ⟨k, hk⟩ := hev
              omega
        · rw [hasLaurentParity_iff]
          intro j hj
          rw [coeff_T_mul] at hj
          have hev := (hasLaurentParity_iff.mp hparA') (j - 1) hj
          obtain ⟨k, hk⟩ := hev
          exact ⟨k + 1, by omega⟩
        · rw [hasLaurentParity_iff]
          intro j hj
          rw [coeff_T_mul] at hj
          have hev := (hasLaurentParity_iff.mp hparB') (j - (-1)) hj
          obtain ⟨k, hk⟩ := hev
          exact ⟨k, by omega⟩
        · simp only [At, Bt, map_mul, LaurentPolynomial.invert_T, neg_neg]
          have hT1 : (LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
            rw [← LaurentPolynomial.T_add]; simp
          have hT2 : (LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
            rw [← LaurentPolynomial.T_add]; simp
          calc
            LaurentPolynomial.T 1 * A' * (LaurentPolynomial.T (-1) * LaurentPolynomial.invert A') +
                LaurentPolynomial.T (-1) * B' *
                  (LaurentPolynomial.T 1 * LaurentPolynomial.invert B')
              = (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) *
                  (A' * LaurentPolynomial.invert A') +
                (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) *
                  (B' * LaurentPolynomial.invert B') := by ring
            _ = 1 := by rw [hT1, hT2, one_mul, one_mul, hnorm']
      obtain ⟨φprev, hφprev⟩ := ih (A := At) (B := Bt) hAtBt
      let φ : Fin (r + 2) → ℝ := Fin.snoc φprev φlast
      refine ⟨φ, ?_⟩
      have hmat : qspPolyMat (r + 1) φ =
          qspC φlast * (qspD * qspPairMat At Bt) := by
        rw [qspPolyMat]
        have hlast : φ (Fin.last (r + 1)) = φlast := Fin.snoc_last _ _
        have hsub : (fun j : Fin (r + 1) ↦ φ j.castSucc) = φprev := by
          funext j; exact Fin.snoc_castSucc _ _ j
        rw [hlast, hsub, Matrix.mul_assoc, qspPolyMat_eq_matrix_form, hφprev]
      rw [qspD_mul_qspPairMat, qspC_mul_qspPairMat] at hmat
      have hT1 : (LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
        rw [← LaurentPolynomial.T_add]; simp
      have hT2 : (LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
        rw [← LaurentPolynomial.T_add]; simp
      have hAt' : LaurentPolynomial.T (-1) * At = A' := by
        dsimp only [At]; rw [← mul_assoc, hT1, one_mul]
      have hBt' : LaurentPolynomial.T 1 * Bt = B' := by
        dsimp only [Bt]; rw [← mul_assoc, hT2, one_mul]
      rw [hAt', hBt'] at hmat
      have htrig :
          (LaurentPolynomial.C (Real.cos φlast) : ℝ[T;T⁻¹]) ^ 2 +
            (LaurentPolynomial.C (Real.sin φlast) : ℝ[T;T⁻¹]) ^ 2 = 1 := by
        rw [← map_pow, ← map_pow, ← map_add, Real.cos_sq_add_sin_sq, map_one]
      have hrecA :
          LaurentPolynomial.C (Real.cos φlast) * A' -
            LaurentPolynomial.C (Real.sin φlast) * B' = A := by
        simp only [A', B', Real.cos_neg, Real.sin_neg]
        calc
          LaurentPolynomial.C (Real.cos φlast) *
              (LaurentPolynomial.C (Real.cos φlast) * A -
                LaurentPolynomial.C (-Real.sin φlast) * B) -
            LaurentPolynomial.C (Real.sin φlast) *
              (LaurentPolynomial.C (-Real.sin φlast) * A +
                LaurentPolynomial.C (Real.cos φlast) * B)
            = (LaurentPolynomial.C (Real.cos φlast) ^ 2 +
                LaurentPolynomial.C (Real.sin φlast) ^ 2) * A := by
              simp only [map_neg]; ring
          _ = A := by rw [htrig, one_mul]
      have hrecB :
          LaurentPolynomial.C (Real.sin φlast) * A' +
            LaurentPolynomial.C (Real.cos φlast) * B' = B := by
        simp only [A', B', Real.cos_neg, Real.sin_neg]
        calc
          LaurentPolynomial.C (Real.sin φlast) *
              (LaurentPolynomial.C (Real.cos φlast) * A -
                LaurentPolynomial.C (-Real.sin φlast) * B) +
            LaurentPolynomial.C (Real.cos φlast) *
              (LaurentPolynomial.C (-Real.sin φlast) * A +
                LaurentPolynomial.C (Real.cos φlast) * B)
            = (LaurentPolynomial.C (Real.cos φlast) ^ 2 +
                LaurentPolynomial.C (Real.sin φlast) ^ 2) * B := by
              simp only [map_neg]; ring
          _ = B := by rw [htrig, one_mul]
      rw [hrecA, hrecB] at hmat
      simp [qspPolyVec, hmat, qspPairMat]

/-- **Corollary (`main.tex` §3.2, L312 `\label{cor:state-theorem}`)**:
For every $p \ge 1$, the set of $Y$-basis Laurent matrices
$C(\phi_{2p}) D C(\phi_{2p-1}) D \cdots D C(\phi_1) D$ equals
$\{ \mathrm{qspShiftedPairMat}(A, B) \mid (A, B) \in \mathcal{S}_{2p-1} \}$. -/
theorem qspUnitary_range_eq_laurentPairClass {p : ℕ} (hp : 1 ≤ p) :
    Set.range (fun φ : Fin (2 * p) → ℝ ↦
        qspPolyMat (2 * p - 1) (φ ∘ Fin.cast (by omega)) * qspD) =
      { M | ∃ AB ∈ laurentPairClass (2 * p - 1), M = qspShiftedPairMat AB.1 AB.2 } := by
  ext M
  have h2p : 2 * p = 2 * p - 1 + 1 := by omega
  constructor
  · rintro ⟨φ, rfl⟩
    let φ' : Fin (2 * p - 1 + 1) → ℝ := φ ∘ Fin.cast h2p.symm
    refine ⟨qspPolyVec (2 * p - 1) φ', ?_, ?_⟩
    · rw [← qspPolyVec_range_eq_laurentPairClass]
      exact ⟨φ', rfl⟩
    · dsimp only
      rw [qspPolyMat_eq_matrix_form, qspPairMat_mul_qspD]
  · rintro ⟨⟨A, B⟩, hAB, rfl⟩
    rw [← qspPolyVec_range_eq_laurentPairClass] at hAB
    obtain ⟨φ', hφ'⟩ := hAB
    refine ⟨φ' ∘ Fin.cast h2p, ?_⟩
    dsimp only
    have hcomp : (φ' ∘ Fin.cast h2p) ∘ Fin.cast h2p.symm = φ' := by
      funext i; simp
    rw [hcomp, qspPolyMat_eq_matrix_form, hφ', qspPairMat_mul_qspD]

/-! ### 3. $Y$-basis unitary and the Expressibility Theorem (`main.tex` §3.3, L210) -/

/-- Entrywise evaluation of a $2 \times 2$ Laurent polynomial matrix at `z : ℂˣ`. -/
noncomputable def evalLaurentMat (M : Matrix Bool Bool ℝ[T;T⁻¹]) (z : ℂˣ) :
    Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ evalLaurentC (M b c) z

theorem evalLaurentMat_mul (M N : Matrix Bool Bool ℝ[T;T⁻¹]) (z : ℂˣ) :
    evalLaurentMat (M * N) z = evalLaurentMat M z * evalLaurentMat N z := by
  ext b c
  simp only [evalLaurentMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_bool,
    evalLaurentC_add, evalLaurentC_mul]

/-- The $Y$-basis change-of-basis unitary $U_Y = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -i \\
1 & i \end{pmatrix}$ satisfying $U_Y X U_Y^\dagger = Y$, $U_Y Y U_Y^\dagger = Z$, and
$U_Y Z U_Y^\dagger = X$. -/
noncomputable def yBasisUnitary : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun b c ↦
    match b, c with
    | false, false => 1
    | false, true => -Complex.I
    | true, false => 1
    | true, true => Complex.I

theorem yBasisUnitary_mem_unitary : yBasisUnitary ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change yBasisUnitary * yBasisUnitaryᴴ = 1
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_bool, smul_eq_mul, yBasisUnitary, star_mul', star_inv₀,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_neg, map_one, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false]
  · field_simp [hs0]
    linear_combination -h2 - hI
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · field_simp [hs0]
    linear_combination -h2 - hI

theorem yBasis_conj_pauliX :
    yBasisUnitary * Cslib.Quantum.pauliX * yBasisUnitaryᴴ = Cslib.Quantum.pauliY := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply, Fintype.sum_bool, smul_eq_mul,
      yBasisUnitary, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      map_neg, map_one, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
  · field_simp [hs0]; ring
  · field_simp [hs0]; linear_combination Complex.I * h2
  · field_simp [hs0]; linear_combination -Complex.I * h2
  · field_simp [hs0]; ring

theorem yBasis_conj_pauliY :
    yBasisUnitary * Cslib.Quantum.pauliY * yBasisUnitaryᴴ = Cslib.Quantum.pauliZ := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
      Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply, Fintype.sum_bool, smul_eq_mul,
      yBasisUnitary, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      map_neg, map_one, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · field_simp [hs0]; linear_combination -h2 - 2 * hI
  · field_simp [hs0]; ring
  · field_simp [hs0]; ring
  · field_simp [hs0]; linear_combination h2 + 2 * hI

theorem yBasis_conj_pauliRot_X (φ : ℝ) :
    yBasisUnitary * pauliRot Cslib.Quantum.pauliX φ * yBasisUnitaryᴴ =
      evalLaurentMat (qspC φ) (halfAngleUnit 0) := by
  have hrot : yBasisUnitary * pauliRot Cslib.Quantum.pauliX φ * yBasisUnitaryᴴ =
      pauliRot Cslib.Quantum.pauliY φ := by
    rw [pauliRot_eq, ← exp_unitary_conj yBasisUnitary_mem_unitary,
      Matrix.mul_smul, Matrix.smul_mul, yBasis_conj_pauliX, pauliRot_eq]
  rw [hrot]
  ext b c
  cases b <;> cases c <;>
    simp [pauliRot_pauliY_apply, evalLaurentMat, qspC, evalLaurentC_neg]

theorem yBasis_conj_pauliRot_X_any (φ θ : ℝ) :
    yBasisUnitary * pauliRot Cslib.Quantum.pauliX φ * yBasisUnitaryᴴ =
      evalLaurentMat (qspC φ) (halfAngleUnit θ) := by
  have hrot : yBasisUnitary * pauliRot Cslib.Quantum.pauliX φ * yBasisUnitaryᴴ =
      pauliRot Cslib.Quantum.pauliY φ := by
    rw [pauliRot_eq, ← exp_unitary_conj yBasisUnitary_mem_unitary,
      Matrix.mul_smul, Matrix.smul_mul, yBasis_conj_pauliX, pauliRot_eq]
  rw [hrot]
  ext b c
  cases b <;> cases c <;>
    simp [pauliRot_pauliY_apply, evalLaurentMat, qspC, evalLaurentC_neg]

theorem yBasis_conj_pauliRot_Y (θ : ℝ) :
    yBasisUnitary * pauliRot Cslib.Quantum.pauliY (θ / 2) * yBasisUnitaryᴴ =
      evalLaurentMat qspD (halfAngleUnit θ) := by
  have hrot : yBasisUnitary * pauliRot Cslib.Quantum.pauliY (θ / 2) * yBasisUnitaryᴴ =
      pauliRot Cslib.Quantum.pauliZ (θ / 2) := by
    rw [pauliRot_eq, ← exp_unitary_conj yBasisUnitary_mem_unitary,
      Matrix.mul_smul, Matrix.smul_mul, yBasis_conj_pauliY, pauliRot_eq]
  rw [hrot, pauliRot_eq, exp_neg_I_smul_of_sq_eq_one Cslib.Quantum.pauliZ_mul_self (θ / 2)]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Cslib.Quantum.pauliZ_apply,
      evalLaurentMat, Matrix.of_apply, qspD, evalLaurentC_T, evalLaurentC_zero, smul_eq_mul,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · rw [_root_.zpow_neg_one, Units.val_inv_eq_inv_val, halfAngleUnit_inv_val]
    have h := Complex.exp_mul_I ((-(θ / 2) : ℝ) : ℂ)
    have h1 : ((-(θ / 2) : ℝ) : ℂ) * Complex.I = -Complex.I * ((θ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  · ring
  · ring
  · simp only [zpow_one, halfAngleUnit_val]
    have h := Complex.exp_mul_I ((θ / 2 : ℝ) : ℂ)
    have h1 : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := by ring
    rw [h1] at h
    rw [h, Complex.ofReal_cos, Complex.ofReal_sin]
    ring

/-- Conjugation of `qspRotUnitary θ (m + 1) φ` into the $Y$-basis equals evaluating
`qspPolyMat m φ * qspD` at $z = e^{i\theta/2}$. -/
theorem yBasis_conj_qspRotUnitary (θ : ℝ) :
    ∀ (m : ℕ) (φ : Fin (m + 1) → ℝ),
      yBasisUnitary * qspRotUnitary θ (m + 1) φ * yBasisUnitaryᴴ =
        evalLaurentMat (qspPolyMat m φ * qspD) (halfAngleUnit θ)
  | 0, φ => by
    rw [qspRotUnitary, qspRotUnitary, Matrix.mul_one, qspPolyMat]
    have hU : yBasisUnitaryᴴ * yBasisUnitary = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp yBasisUnitary_mem_unitary
    calc
      yBasisUnitary * (pauliRot Cslib.Quantum.pauliX (φ (Fin.last 0)) *
          pauliRot Cslib.Quantum.pauliY (θ / 2)) * yBasisUnitaryᴴ
        = (yBasisUnitary * pauliRot Cslib.Quantum.pauliX (φ 0) * yBasisUnitaryᴴ) *
            (yBasisUnitary * pauliRot Cslib.Quantum.pauliY (θ / 2) * yBasisUnitaryᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc yBasisUnitaryᴴ yBasisUnitary, hU, Matrix.one_mul]
          rfl
      _ = evalLaurentMat (qspC (φ 0)) (halfAngleUnit θ) *
            evalLaurentMat qspD (halfAngleUnit θ) := by
          rw [yBasis_conj_pauliRot_X_any, yBasis_conj_pauliRot_Y]
      _ = evalLaurentMat (qspC (φ 0) * qspD) (halfAngleUnit θ) := by
          rw [evalLaurentMat_mul]
  | m + 1, φ => by
    have ih := yBasis_conj_qspRotUnitary θ m (fun j ↦ φ j.castSucc)
    have hU : yBasisUnitaryᴴ * yBasisUnitary = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp yBasisUnitary_mem_unitary
    rw [qspRotUnitary, qspPolyMat]
    calc
      yBasisUnitary *
          (pauliRot Cslib.Quantum.pauliX (φ (Fin.last (m + 1))) *
            pauliRot Cslib.Quantum.pauliY (θ / 2) *
            qspRotUnitary θ (m + 1) (fun j ↦ φ j.castSucc)) *
          yBasisUnitaryᴴ
        = (yBasisUnitary * pauliRot Cslib.Quantum.pauliX (φ (Fin.last (m + 1))) *
              yBasisUnitaryᴴ) *
            (yBasisUnitary * pauliRot Cslib.Quantum.pauliY (θ / 2) * yBasisUnitaryᴴ) *
            (yBasisUnitary * qspRotUnitary θ (m + 1) (fun j ↦ φ j.castSucc) * yBasisUnitaryᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc yBasisUnitaryᴴ yBasisUnitary, hU, Matrix.one_mul,
            ← Matrix.mul_assoc yBasisUnitaryᴴ yBasisUnitary, hU, Matrix.one_mul]
      _ = evalLaurentMat (qspC (φ (Fin.last (m + 1)))) (halfAngleUnit θ) *
            evalLaurentMat qspD (halfAngleUnit θ) *
            evalLaurentMat (qspPolyMat m (fun j ↦ φ j.castSucc) * qspD) (halfAngleUnit θ) := by
          rw [yBasis_conj_pauliRot_X_any, yBasis_conj_pauliRot_Y, ih]
      _ = evalLaurentMat (qspC (φ (Fin.last (m + 1))) * qspD *
            qspPolyMat m (fun j ↦ φ j.castSucc) * qspD) (halfAngleUnit θ) := by
          simp only [← evalLaurentMat_mul, Matrix.mul_assoc]

private lemma qspRotUnitary_cast {m k : ℕ} (h : m = k) (θ : ℝ) (φ : Fin k → ℝ) :
    qspRotUnitary θ m (φ ∘ Fin.cast h) = qspRotUnitary θ k φ := by
  subst h; rfl

/-- Evaluating the single-qubit expectation `⟨χ(θ) | h_c(θ) | χ(θ)⟩` from a Laurent pair `(A, B)`
representing the QSP unitary in the $Y$-basis (`main.tex` §3.3, L330–367). -/
theorem oneQubitExpectation_of_qspPair {p : ℕ} (hp : 1 ≤ p) (θ : ℝ)
    (γ β : Fin p → ℝ) {A B : ℝ[T;T⁻¹]}
    (hAB : qspPolyVec (2 * p - 1) (qspAnglesOfQaoa γ β ∘ Fin.cast (by omega)) = (A, B)) :
    oneQubitExpectation p θ γ β = -1 + 2 * ‖amplitudeVal A B (halfAngleUnit θ)‖ ^ 2 := by
  let U := oneQubitQaoaUnitary θ p γ β
  let R := pauliRot Cslib.Quantum.pauliY (θ / 2)
  let M := R * U
  have hU_unit : U ∈ Matrix.unitaryGroup Bool ℂ := oneQubitQaoaUnitary_mem_unitary θ p γ β
  have hR_unit : R ∈ Matrix.unitaryGroup Bool ℂ :=
    pauliRot_mem_unitary Cslib.Quantum.pauliY_isHermitian (θ / 2)
  have hM_unit : M ∈ Matrix.unitaryGroup Bool ℂ := Submonoid.mul_mem _ hR_unit hU_unit
  have hR_conj : Rᴴ = pauliRot Cslib.Quantum.pauliY (-θ / 2) := by
    rw [conjTranspose_pauliRot Cslib.Quantum.pauliY_isHermitian]; congr 1; ring
  have hhc : oneQubitCost θ = Rᴴ * Cslib.Quantum.pauliX * R := by
    rw [hR_conj]; exact oneQubitCost_eq_conj_pauliX θ
  -- Step 1: ⟨χ | h_c | χ⟩ = ⟨M + | X | M +⟩ = 2 |⟨+ | M | +⟩|^2 - 1.
  have hexp_eq :
      ⟪oneQubitQaoaState p θ γ β, (oneQubitCost θ).toEuclideanLin (oneQubitQaoaState p θ γ β)⟫_ℂ =
        ⟪M.toEuclideanLin oneQubitPlus,
          Cslib.Quantum.pauliX.toEuclideanLin (M.toEuclideanLin oneQubitPlus)⟫_ℂ := by
    simp only [oneQubitQaoaState_eq, M, U]
    rw [hhc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  have hX_proj :
      ∀ ψ : EuclideanSpace ℂ Bool, ‖ψ‖ = 1 →
        (⟪ψ, Cslib.Quantum.pauliX.toEuclideanLin ψ⟫_ℂ).re =
          2 * ‖⟪oneQubitPlus, ψ⟫_ℂ‖ ^ 2 - 1 := by
    intro ψ hψ
    have hnorm : ‖ψ.ofLp false‖ ^ 2 + ‖ψ.ofLp true‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq ψ
      rw [hψ, one_pow, Fintype.sum_bool, add_comm] at h
      exact h.symm
    have h1 : ⟪ψ, Cslib.Quantum.pauliX.toEuclideanLin ψ⟫_ℂ =
        conj (ψ.ofLp false) * ψ.ofLp true + conj (ψ.ofLp true) * ψ.ofLp false := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
      change (Cslib.Quantum.pauliX *ᵥ ψ.ofLp) true * star (ψ.ofLp true) +
          (Cslib.Quantum.pauliX *ᵥ ψ.ofLp) false * star (ψ.ofLp false) = _
      simp only [Cslib.Quantum.pauliX_mulVec, Bool.not_true, Bool.not_false, Complex.star_def]
      ring
    have h2 : ⟪oneQubitPlus, ψ⟫_ℂ =
        ((Real.sqrt 2 : ℂ)⁻¹) * (ψ.ofLp false + ψ.ofLp true) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
      simp only [oneQubitPlus_ofLp, Pi.star_apply, star_inv₀, Complex.star_def,
        Complex.conj_ofReal]
      ring
    have hsq : ‖⟪oneQubitPlus, ψ⟫_ℂ‖ ^ 2 =
        (1 / 2 : ℝ) * (‖ψ.ofLp false‖ ^ 2 + ‖ψ.ofLp true‖ ^ 2 +
          2 * (conj (ψ.ofLp false) * ψ.ofLp true).re) := by
      rw [h2, norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
      have hns : ‖ψ.ofLp false + ψ.ofLp true‖ ^ 2 =
          ‖ψ.ofLp false‖ ^ 2 + ‖ψ.ofLp true‖ ^ 2 +
            2 * (conj (ψ.ofLp false) * ψ.ofLp true).re := by
        have hC : ((‖ψ.ofLp false + ψ.ofLp true‖ ^ 2 : ℝ) : ℂ) =
            conj (ψ.ofLp false + ψ.ofLp true) * (ψ.ofLp false + ψ.ofLp true) := by
          rw [Complex.conj_mul']; push_cast; rfl
        have hre := congr_arg Complex.re hC
        simp only [Complex.ofReal_re, map_add, add_mul, mul_add, Complex.add_re] at hre
        rw [hre]
        have hf : (conj (ψ.ofLp false) * ψ.ofLp false).re = ‖ψ.ofLp false‖ ^ 2 := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        have ht : (conj (ψ.ofLp true) * ψ.ofLp true).re = ‖ψ.ofLp true‖ ^ 2 := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        have hcross : (conj (ψ.ofLp true) * ψ.ofLp false).re =
            (conj (ψ.ofLp false) * ψ.ofLp true).re := by
          rw [← Complex.conj_re (conj (ψ.ofLp false) * ψ.ofLp true)]
          simp [map_mul, mul_comm]
        linarith
      rw [hns]; ring
    have hre1 : (⟪ψ, Cslib.Quantum.pauliX.toEuclideanLin ψ⟫_ℂ).re =
        2 * (conj (ψ.ofLp false) * ψ.ofLp true).re := by
      rw [h1, Complex.add_re]
      have hcross : (conj (ψ.ofLp true) * ψ.ofLp false).re =
          (conj (ψ.ofLp false) * ψ.ofLp true).re := by
        rw [← Complex.conj_re (conj (ψ.ofLp false) * ψ.ofLp true)]
        simp [map_mul, mul_comm]
      linarith
    rw [hre1, hsq, hnorm]; ring
  have hMnorm : ‖M.toEuclideanLin oneQubitPlus‖ = 1 := by
    have hsq : ‖M.toEuclideanLin oneQubitPlus‖ ^ 2 = 1 := by
      have h1 : (‖M.toEuclideanLin oneQubitPlus‖ ^ 2 : ℂ) =
          ⟪M.toEuclideanLin oneQubitPlus, M.toEuclideanLin oneQubitPlus⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; rfl
      rw [inner_unitary_mulVec hM_unit, inner_self_eq_norm_sq_to_K, norm_oneQubitPlus] at h1
      exact_mod_cast (by simpa using h1 : (‖M.toEuclideanLin oneQubitPlus‖ ^ 2 : ℂ) = 1)
    have hnn := norm_nonneg (M.toEuclideanLin oneQubitPlus)
    nlinarith
  have hstep1 : oneQubitExpectation p θ γ β =
      -1 + 2 * ‖⟪oneQubitPlus, M.toEuclideanLin oneQubitPlus⟫_ℂ‖ ^ 2 := by
    rw [oneQubitExpectation_eq, hexp_eq, hX_proj _ hMnorm]
    ring
  -- Step 2: Compute ⟪+, M +⟫ in the Y-basis and match amplitudeVal A B z.
  have hYM : yBasisUnitary * M * yBasisUnitaryᴴ =
      evalLaurentMat (qspD * (qspPolyMat (2 * p - 1)
        (qspAnglesOfQaoa γ β ∘ Fin.cast (by omega)) * qspD)) (halfAngleUnit θ) := by
    have hUeq : U = qspRotUnitary θ (2 * p - 1 + 1)
        (qspAnglesOfQaoa γ β ∘ Fin.cast (by omega)) := by
      dsimp only [U]
      rw [oneQubitQaoaUnitary_eq_qspRotUnitary, qspRotUnitary_cast]
    have hYU := yBasis_conj_qspRotUnitary θ (2 * p - 1)
      (qspAnglesOfQaoa γ β ∘ Fin.cast (by omega))
    have hUunit : yBasisUnitaryᴴ * yBasisUnitary = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp yBasisUnitary_mem_unitary
    calc
      yBasisUnitary * M * yBasisUnitaryᴴ
        = (yBasisUnitary * R * yBasisUnitaryᴴ) * (yBasisUnitary * U * yBasisUnitaryᴴ) := by
          dsimp only [M]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc yBasisUnitaryᴴ yBasisUnitary, hUunit, Matrix.one_mul]
      _ = evalLaurentMat qspD (halfAngleUnit θ) *
            evalLaurentMat (qspPolyMat (2 * p - 1)
              (qspAnglesOfQaoa γ β ∘ Fin.cast (by omega)) * qspD) (halfAngleUnit θ) := by
          rw [yBasis_conj_pauliRot_Y, hUeq, hYU]
      _ = evalLaurentMat (qspD * (qspPolyMat (2 * p - 1)
            (qspAnglesOfQaoa γ β ∘ Fin.cast (by omega)) * qspD)) (halfAngleUnit θ) := by
          rw [← evalLaurentMat_mul]
  have hYmat :
      qspD * (qspPolyMat (2 * p - 1) (qspAnglesOfQaoa γ β ∘ Fin.cast (by omega)) * qspD) =
        Matrix.of fun b c ↦
          match b, c with
          | false, false => LaurentPolynomial.T (-2) * A
          | false, true => -LaurentPolynomial.invert B
          | true, false => B
          | true, true => LaurentPolynomial.T 2 * LaurentPolynomial.invert A := by
    rw [qspPolyMat_eq_matrix_form, hAB, qspPairMat_mul_qspD]
    ext b c
    have hTneg : (LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) * LaurentPolynomial.T (-1) =
        LaurentPolynomial.T (-2) := by rw [← LaurentPolynomial.T_add]; norm_num
    have hTpos : (LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) * LaurentPolynomial.T 1 =
        LaurentPolynomial.T 2 := by rw [← LaurentPolynomial.T_add]; norm_num
    have hT1 : (LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    have hT2 : (LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    cases b <;> cases c <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, qspD, qspShiftedPairMat, Matrix.of_apply,
        zero_mul, add_zero, zero_add, mul_neg, neg_zero, ← mul_assoc, hTneg, hTpos, hT1, hT2,
        one_mul]
  have hYplus : (yBasisUnitary.toEuclideanLin oneQubitPlus).ofLp =
      fun b : Bool ↦ ((1 - Complex.I) / 2) * (if b then Complex.I else 1) := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num)
    have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    funext b
    change (yBasisUnitary *ᵥ oneQubitPlus.ofLp) b = _
    cases b <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, yBasisUnitary, oneQubitPlus_ofLp,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
    · field_simp [hs0]; rw [h2]; ring
    · field_simp [hs0]; rw [h2]; ring_nf; rw [Complex.I_sq]; ring
  have hinner_eq :
      ⟪oneQubitPlus, M.toEuclideanLin oneQubitPlus⟫_ℂ =
        amplitudeVal A B (halfAngleUnit θ) := by
    have hconj : ⟪oneQubitPlus, M.toEuclideanLin oneQubitPlus⟫_ℂ =
        ⟪yBasisUnitary.toEuclideanLin oneQubitPlus,
          (yBasisUnitary * M * yBasisUnitaryᴴ).toEuclideanLin
            (yBasisUnitary.toEuclideanLin oneQubitPlus)⟫_ℂ := by
      rw [← inner_unitary_mulVec yBasisUnitary_mem_unitary]
      congr 1
      have hUunit : yBasisUnitaryᴴ * yBasisUnitary = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp yBasisUnitary_mem_unitary
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        ← toEuclideanLin_mul_apply yBasisUnitaryᴴ yBasisUnitary, hUunit, toEuclideanLin_one_apply,
        ← toEuclideanLin_mul_apply]
      dsimp only [M]
      rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    rw [hconj, hYM, hYmat, EuclideanSpace.inner_eq_star_dotProduct]
    change ((evalLaurentMat _ (halfAngleUnit θ)) *ᵥ
        (yBasisUnitary.toEuclideanLin oneQubitPlus).ofLp) ⬝ᵥ
        star (yBasisUnitary.toEuclideanLin oneQubitPlus).ofLp = _
    rw [hYplus, amplitudeVal_eq]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, evalLaurentMat, Matrix.of_apply,
      Pi.star_apply, evalLaurentC_mul, evalLaurentC_neg, evalLaurentC_T,
      Complex.star_def, map_mul, map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat,
      ↓reduceIte, Bool.false_eq_true, mul_one]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [pow_succ, hI3, neg_mul, Complex.I_mul_I, neg_neg]
    ring_nf
    simp only [hI2, hI3, hI4]
    ring
  rw [hstep1, hinner_eq]

/-- **Theorem 4 (Expressibility Theorem, `main.tex` §3, L210 `\label{thm:express}`)**:
Fix $p \ge 1$. For any depth-$p$ single-qubit QAOA angles $(\vec{\tilde{\gamma}},
\vec{\tilde{\beta}})$, there exists $(A, B) \in \mathcal{S}_{2p-1}$ such that for all $\theta$,
$\bra{\chi(\theta)} h_c(\theta) \ket{\chi(\theta)} = -1 + \frac{1}{2} \lvert z^{-2} A(z) +
z^2 A^\#(z) - i B(z) - i B^\#(z) \rvert^2$ with $z = e^{i\theta/2}$; and conversely, every
$(A, B) \in \mathcal{S}_{2p-1}$ arises in this way from some angles $(\vec{\tilde{\gamma}},
\vec{\tilde{\beta}})$. -/
theorem expressibility_theorem {p : ℕ} (hp : 1 ≤ p) :
    (∀ γ β : Fin p → ℝ, ∃ AB ∈ laurentPairClass (2 * p - 1), ∀ θ : ℝ,
      oneQubitExpectation p θ γ β =
        -1 + (1 / 2 : ℝ) * ‖(halfAngleUnit θ ^ (-2 : ℤ) : ℂˣ).val *
            evalLaurentC AB.1 (halfAngleUnit θ) +
          (halfAngleUnit θ ^ (2 : ℤ) : ℂˣ).val *
            evalLaurentC (LaurentPolynomial.invert AB.1) (halfAngleUnit θ) -
          Complex.I * evalLaurentC AB.2 (halfAngleUnit θ) -
          Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2) (halfAngleUnit θ)‖ ^ 2) ∧
    (∀ AB ∈ laurentPairClass (2 * p - 1), ∃ γ β : Fin p → ℝ, ∀ θ : ℝ,
      oneQubitExpectation p θ γ β =
        -1 + (1 / 2 : ℝ) * ‖(halfAngleUnit θ ^ (-2 : ℤ) : ℂˣ).val *
            evalLaurentC AB.1 (halfAngleUnit θ) +
          (halfAngleUnit θ ^ (2 : ℤ) : ℂˣ).val *
            evalLaurentC (LaurentPolynomial.invert AB.1) (halfAngleUnit θ) -
          Complex.I * evalLaurentC AB.2 (halfAngleUnit θ) -
          Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2) (halfAngleUnit θ)‖ ^ 2) := by
  have hnorm_amp : ∀ (A B : ℝ[T;T⁻¹]) (z : ℂˣ),
      2 * ‖amplitudeVal A B z‖ ^ 2 =
        (1 / 2 : ℝ) * ‖(z ^ (-2 : ℤ) : ℂˣ).val * evalLaurentC A z +
          (z ^ (2 : ℤ) : ℂˣ).val * evalLaurentC (LaurentPolynomial.invert A) z -
          Complex.I * evalLaurentC B z -
          Complex.I * evalLaurentC (LaurentPolynomial.invert B) z‖ ^ 2 := by
    intro A B z
    rw [amplitudeVal_eq, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
    ring
  constructor
  · intro γ β
    let φ' : Fin (2 * p - 1 + 1) → ℝ := qspAnglesOfQaoa γ β ∘ Fin.cast (by omega)
    refine ⟨qspPolyVec (2 * p - 1) φ', ?_, fun θ ↦ ?_⟩
    · rw [← qspPolyVec_range_eq_laurentPairClass]; exact ⟨φ', rfl⟩
    · rw [oneQubitExpectation_of_qspPair hp θ γ β rfl, hnorm_amp]
      rfl
  · intro ⟨A, B⟩ hAB
    rw [← qspPolyVec_range_eq_laurentPairClass] at hAB
    obtain ⟨φ', hφ'⟩ := hAB
    let φ : Fin (2 * p) → ℝ := φ' ∘ Fin.cast (by omega)
    refine ⟨qaoaGammaOfQsp φ, qaoaBetaOfQsp φ, fun θ ↦ ?_⟩
    have hcomp : qspAnglesOfQaoa (qaoaGammaOfQsp φ) (qaoaBetaOfQsp φ) ∘
        Fin.cast (by omega) = φ' := by
      rw [qspAnglesOfQaoa_inv]
      funext i; simp [φ]
    rw [oneQubitExpectation_of_qspPair hp θ _ _ (by rw [hcomp, hφ']), hnorm_amp]

end Papers.arxiv_2606_29562
