module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico D'Alessandro, Phattharaporn
   Singkanipa, Daniel Lidar, "Proof of the Error Scaling for Universally Robust Dynamical
   Decoupling Sequences", arXiv:2604.25807 (v1), https://arxiv.org/abs/2604.25807v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Hom.Basic
public import TauCeti.RepresentationTheory.SU2.Basic

/-!
# Core Definitions for Universally Robust Dynamical Decoupling Sequences

Core mathematical definitions and API lemmas for the formalization of:

* Domenico D'Alessandro, Phattharaporn Singkanipa, and Daniel Lidar,
  *Proof of the Error Scaling for Universally Robust Dynamical Decoupling Sequences*,
  `arXiv:2604.25807v1` (2026), <https://arxiv.org/abs/2604.25807v1>.

All declarations live strictly inside `namespace Papers.arxiv_2604_25807`.

## Main declarations

* `rotMatrix`, `modY`, `singlePulse`, `seqPropagator`, `idealPropagator`: $z$-axis rotation
  $R(\varphi)$, modified $Y$ gate, imperfect single-pulse propagator $U_\epsilon(\varphi)$,
  $n$-pulse propagator $U_\epsilon$, and ideal propagator $U_0$.
* `hsInner`, `hsOverlap`, `fidelity`: Hilbert–Schmidt inner product $\langle A, B\rangle =
  \mathrm{Tr}(A^\dagger B)$, normalized overlap $G(\epsilon)$, and fidelity $F(\epsilon)$.
* `phaseDiff`, `effAngle`, `gammaSum`, `urPhi`, `urPhase`: angle differences $\Delta_j$,
  $\chi_j$, alternating sum $\Gamma$, and the universally robust (UR$n$) phase prescription.
* `tildePTerm`, `tildeP`, `overlapCoeff`: Taylor-expansion operators $\tilde P_l$ and even-power
  overlap coefficients $a_k$.
* `incSeqs`, `altForm`, `genAltSign`, `genAltForm`, `signature`, `weightedSignature`: strictly
  increasing index sequences $\mathcal{D}$, alternating linear form $\mathcal{L}$, generalized
  alternating form $\mathcal{L}_r$, signature $S(r)$, and weighted signature $W(r)$.
* `revDelta`, `revChi`, `natVec`, `etaAngle`, `omega`, `qRoot`, `fourierSum`: reversed angle
  vectors, effective parameter $\eta$, roots of unity $\omega, q = \omega^2$, and Fourier sums
  $A_s^{(k)}$.

## Source correspondence

* Section II (`sec:setup`, `eq:Uephi`, `eq:UE`, `eq:fidelity1`, `eq:RZY`, `eq:DC`, `eq:Gamma`,
  `eq:choice`): `singlePulse`, `seqPropagator`, `hsOverlap`, `fidelity`, `rotMatrix`, `modY`,
  `phaseDiff`, `effAngle`, `gammaSum`, `urPhi`, `urPhase`.
* Section III.A–B (`subsec:taylor`, `subsec:L-func`, `eq:akFinal`, `eq:SWdef`, `eq:DC2`,
  `eq:XCXDXN`): `tildeP`, `overlapCoeff`, `altForm`, `genAltForm`, `signature`,
  `weightedSignature`, `revDelta`, `revChi`, `natVec`.
* Section IV (`subsec:main-th`, `eq:eta`, `eq:Asdef`): `etaAngle`, `omega`, `qRoot`, `fourierSum`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_25807

public section

noncomputable section

open Complex Matrix

/-! ### Rotations, modified $Y$ gate, and pulse propagators -/

/-- The single-qubit $z$-axis rotation matrix $R(\varphi) = \mathrm{diag}(e^{i\varphi/2},
e^{-i\varphi/2})$, defined via `TauCeti.SU2.torusExp (φ / 2)`. -/
def rotMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (TauCeti.SU2.torusExp (φ / 2) : Matrix (Fin 2) (Fin 2) ℂ)

/-- Unfolding lemma for `rotMatrix`. -/
lemma rotMatrix_def (φ : ℝ) :
    rotMatrix φ = (TauCeti.SU2.torusExp (φ / 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [rotMatrix]

@[simp]
lemma rotMatrix_apply_zero_zero (φ : ℝ) :
    rotMatrix φ 0 0 = Complex.exp (Complex.I * ((φ : ℂ) / 2)) := by
  simp only [rotMatrix_def, TauCeti.SU2.coe_torusExp, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring_nf

@[simp]
lemma rotMatrix_apply_zero_one (φ : ℝ) : rotMatrix φ 0 1 = 0 := by
  simp [rotMatrix_def, TauCeti.SU2.coe_torusExp]

@[simp]
lemma rotMatrix_apply_one_zero (φ : ℝ) : rotMatrix φ 1 0 = 0 := by
  simp [rotMatrix_def, TauCeti.SU2.coe_torusExp]

@[simp]
lemma rotMatrix_apply_one_one (φ : ℝ) :
    rotMatrix φ 1 1 = Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) := by
  simp only [rotMatrix_def, TauCeti.SU2.coe_torusExp, Matrix.diagonal_apply_eq,
    Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring_nf

/-- Explicit $2 \times 2$ matrix representation of `rotMatrix`. -/
lemma rotMatrix_eq_of (φ : ℝ) :
    rotMatrix φ = Matrix.of
      ![![Complex.exp (Complex.I * ((φ : ℂ) / 2)), 0],
        ![0, Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
lemma rotMatrix_zero : rotMatrix 0 = 1 := by
  simp [rotMatrix_def]

/-- Composition law $R(a + b) = R(a) R(b)$. -/
lemma rotMatrix_add (a b : ℝ) : rotMatrix (a + b) = rotMatrix a * rotMatrix b := by
  rw [rotMatrix_def, add_div, TauCeti.SU2.torusExp_add, rotMatrix_def, rotMatrix_def]
  rfl

/-- Conjugate transpose of $R(\varphi)$ equals $R(-\varphi)$. -/
lemma rotMatrix_conjTranspose (φ : ℝ) : (rotMatrix φ)ᴴ = rotMatrix (-φ) := by
  have hstar : star (TauCeti.SU2.torusExp (φ / 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (TauCeti.SU2.torusExp (φ / 2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := rfl
  rw [rotMatrix_def, rotMatrix_def, ← hstar]
  have hinv : (TauCeti.SU2.torusExp (-φ / 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      star (TauCeti.SU2.torusExp (φ / 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [neg_div, TauCeti.SU2.torusExp_neg]
    rfl
  exact hinv.symm

/-- Every `rotMatrix φ` belongs to $\mathrm{SU}(2)$. -/
lemma rotMatrix_mem_specialUnitaryGroup (φ : ℝ) :
    rotMatrix φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [rotMatrix_def]
  exact (TauCeti.SU2.torusExp (φ / 2)).prop

/-- Trace of $R(\varphi)$ equals $2\cos(\varphi/2)$. -/
lemma rotMatrix_trace (φ : ℝ) :
    (rotMatrix φ).trace = 2 * (Real.cos (φ / 2) : ℂ) := by
  rw [rotMatrix_def, TauCeti.SU2.trace_torusExp]

/-- Periodicity of $R(\varphi)$ under integer multiples of $4\pi$. -/
lemma rotMatrix_add_four_pi_mul_int (φ : ℝ) (k : ℤ) :
    rotMatrix (φ + k * (4 * Real.pi)) = rotMatrix φ := by
  rw [rotMatrix_add]
  suffices h : rotMatrix (k * (4 * Real.pi)) = 1 by rw [h, mul_one]
  rw [rotMatrix_def, show (k : ℝ) * (4 * Real.pi) / 2 = (k : ℝ) * (2 * Real.pi) by ring]
  have h1 : TauCeti.SU2.torusExp ((k : ℝ) * (2 * Real.pi)) = 1 :=
    TauCeti.SU2.torusExp_eq_one_iff.mpr ⟨k, rfl⟩
  rw [h1]
  rfl

/-- The modified $Y$ gate $Y = \begin{pmatrix} 0 & e^{i(\beta-\alpha)} \\
-e^{-i(\beta-\alpha)} & 0 \end{pmatrix}$. -/
def modY (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![0, Complex.exp (Complex.I * ((β - α : ℝ) : ℂ))],
      ![-Complex.exp (-(Complex.I * ((β - α : ℝ) : ℂ))), 0]]

/-- Unfolding lemma for `modY`. -/
lemma modY_def (α β : ℝ) :
    modY α β = Matrix.of
      ![![0, Complex.exp (Complex.I * ((β - α : ℝ) : ℂ))],
        ![-Complex.exp (-(Complex.I * ((β - α : ℝ) : ℂ))), 0]] := by
  rw [modY]

@[simp]
lemma modY_apply_zero_zero (α β : ℝ) : modY α β 0 0 = 0 := by simp [modY]

@[simp]
lemma modY_apply_zero_one (α β : ℝ) :
    modY α β 0 1 = Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) := by simp [modY]

@[simp]
lemma modY_apply_one_zero (α β : ℝ) :
    modY α β 1 0 = -Complex.exp (-(Complex.I * ((β - α : ℝ) : ℂ))) := by simp [modY]

@[simp]
lemma modY_apply_one_one (α β : ℝ) : modY α β 1 1 = 0 := by simp [modY]

/-- Conjugate transpose of $Y$ is $-Y$. -/
lemma modY_conjTranspose (α β : ℝ) : (modY α β)ᴴ = -modY α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, ← Complex.exp_conj, Complex.conj_ofReal]

/-- Square of the modified $Y$ gate is $-1$. -/
lemma modY_mul_self (α β : ℝ) : modY α β * modY α β = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, ← Complex.exp_add]

/-- Commutation relation $Y R(b) = R(-b) Y$. -/
lemma modY_mul_rot (α β b : ℝ) : modY α β * rotMatrix b = rotMatrix (-b) * modY α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, neg_div] <;>
    ring_nf

/-- Key paired-pulse identity $R(c) Y R(b) Y = -R(c - b)$. -/
lemma rot_mul_modY_mul_rot_mul_modY (α β b c : ℝ) :
    rotMatrix c * modY α β * rotMatrix b * modY α β = -rotMatrix (c - b) := by
  calc rotMatrix c * modY α β * rotMatrix b * modY α β
      = rotMatrix c * (modY α β * rotMatrix b) * modY α β := by simp only [mul_assoc]
    _ = rotMatrix c * (rotMatrix (-b) * modY α β) * modY α β := by rw [modY_mul_rot]
    _ = (rotMatrix c * rotMatrix (-b)) * (modY α β * modY α β) := by simp only [mul_assoc]
    _ = rotMatrix (c + -b) * (-1) := by rw [← rotMatrix_add, modY_mul_self]
    _ = -rotMatrix (c - b) := by simp [sub_eq_add_neg]

/-- The modified $Y$ gate belongs to $\mathrm{SU}(2)$. -/
lemma modY_mem_specialUnitaryGroup (α β : ℝ) :
    modY α β ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · have hstar : star (modY α β) = (modY α β)ᴴ := rfl
    rw [hstar, modY_conjTranspose, mul_neg, modY_mul_self, neg_neg]
  · simp [Matrix.det_fin_two, ← Complex.exp_add]

/-- The imperfect single-pulse propagator $U_\epsilon(\varphi)$. -/
def singlePulse (α β ε φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(ε : ℂ) * Complex.exp (Complex.I * (α : ℂ)),
        (Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (Complex.I * ((β + φ : ℝ) : ℂ))],
      ![-(Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (-(Complex.I * ((β + φ : ℝ) : ℂ))),
        (ε : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)))]]

/-- Unfolding lemma for `singlePulse`. -/
lemma singlePulse_def (α β ε φ : ℝ) :
    singlePulse α β ε φ = Matrix.of
      ![![(ε : ℂ) * Complex.exp (Complex.I * (α : ℂ)),
          (Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (Complex.I * ((β + φ : ℝ) : ℂ))],
        ![-(Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (-(Complex.I * ((β + φ : ℝ) : ℂ))),
          (ε : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)))]] := by
  rw [singlePulse]

@[simp]
lemma singlePulse_apply_zero_zero (α β ε φ : ℝ) :
    singlePulse α β ε φ 0 0 = (ε : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
  simp [singlePulse]

@[simp]
lemma singlePulse_apply_zero_one (α β ε φ : ℝ) :
    singlePulse α β ε φ 0 1 =
      (Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (Complex.I * ((β + φ : ℝ) : ℂ)) := by
  simp [singlePulse]

@[simp]
lemma singlePulse_apply_one_zero (α β ε φ : ℝ) :
    singlePulse α β ε φ 1 0 =
      -(Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (-(Complex.I * ((β + φ : ℝ) : ℂ))) := by
  simp [singlePulse]

@[simp]
lemma singlePulse_apply_one_one (α β ε φ : ℝ) :
    singlePulse α β ε φ 1 1 = (ε : ℂ) * Complex.exp (-(Complex.I * (α : ℂ))) := by
  simp [singlePulse]

/-- Factoring $U_\epsilon(0) = R(2\alpha)(\epsilon \mathbf{1} + \sqrt{1 - \epsilon^2}\, Y)$. -/
lemma singlePulse_zero_eq (α β ε : ℝ) :
    singlePulse α β ε 0 =
      rotMatrix (2 * α) * ((ε : ℂ) • 1 + (Real.sqrt (1 - ε ^ 2) : ℂ) • modY α β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      rotMatrix_apply_zero_zero, rotMatrix_apply_zero_one,
      rotMatrix_apply_one_zero, rotMatrix_apply_one_one,
      modY_apply_zero_zero, modY_apply_zero_one, modY_apply_one_zero, modY_apply_one_one,
      singlePulse_apply_zero_zero, singlePulse_apply_zero_one,
      singlePulse_apply_one_zero, singlePulse_apply_one_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat,
      add_zero, zero_add, mul_zero, zero_mul, smul_eq_mul, mul_one, mul_neg, neg_mul, neg_zero]
  · rw [mul_comm]; ring_nf
  · rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 3; push_cast; ring
  · rw [mul_comm]; ring_nf

/-- Conjugation formula $U_\epsilon(\varphi) = R(\varphi) U_\epsilon(0) R(-\varphi)$. -/
lemma singlePulse_eq_conj_rot (α β ε φ : ℝ) :
    singlePulse α β ε φ = rotMatrix φ * singlePulse α β ε 0 * rotMatrix (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      rotMatrix_apply_zero_zero, rotMatrix_apply_zero_one,
      rotMatrix_apply_one_zero, rotMatrix_apply_one_one,
      singlePulse_apply_zero_zero, singlePulse_apply_zero_one,
      singlePulse_apply_one_zero, singlePulse_apply_one_one,
      Complex.ofReal_neg, Complex.ofReal_add,
      add_zero, zero_add, mul_zero, zero_mul, neg_div, mul_neg, neg_neg]
  · calc (ε : ℂ) * Complex.exp (Complex.I * (α : ℂ))
        = (ε : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
            (Complex.exp (Complex.I * ((φ : ℂ) / 2)) *
              Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))) := by
            rw [← Complex.exp_add]; simp
      _ = Complex.exp (Complex.I * ((φ : ℂ) / 2)) *
            ((ε : ℂ) * Complex.exp (Complex.I * (α : ℂ))) *
            Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) := by ring
  · calc (Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (Complex.I * ((β : ℂ) + (φ : ℂ)))
        = (Real.sqrt (1 - ε ^ 2) : ℂ) *
            (Complex.exp (Complex.I * ((φ : ℂ) / 2)) *
              (Complex.exp (Complex.I * (β : ℂ)) *
                Complex.exp (Complex.I * ((φ : ℂ) / 2)))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; ring
      _ = Complex.exp (Complex.I * ((φ : ℂ) / 2)) *
            ((Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (Complex.I * (β : ℂ))) *
            Complex.exp (Complex.I * ((φ : ℂ) / 2)) := by ring
  · calc -(Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (-(Complex.I * ((β : ℂ) + (φ : ℂ))))
        = -(Real.sqrt (1 - ε ^ 2) : ℂ) *
            (Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) *
              (Complex.exp (-(Complex.I * (β : ℂ))) *
                Complex.exp (-(Complex.I * ((φ : ℂ) / 2))))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; ring
      _ = Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) *
            (-(Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (-(Complex.I * (β : ℂ)))) *
            Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) := by ring
  · calc (ε : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)))
        = (ε : ℂ) * Complex.exp (-(Complex.I * (α : ℂ))) *
            (Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) *
              Complex.exp (Complex.I * ((φ : ℂ) / 2))) := by
            rw [← Complex.exp_add]; simp
      _ = Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) *
            ((ε : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)))) *
            Complex.exp (Complex.I * ((φ : ℂ) / 2)) := by ring

/-- Every single-pulse propagator with $|\epsilon| \le 1$ belongs to $\mathrm{SU}(2)$. -/
lemma singlePulse_mem_specialUnitaryGroup (α β ε φ : ℝ) (hε : |ε| ≤ 1) :
    singlePulse α β ε φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hsq : 1 - ε ^ 2 ≥ 0 := by nlinarith [abs_le.mp hε]
  have hs : (Real.sqrt (1 - ε ^ 2) : ℂ) ^ 2 = ((1 - ε ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hsq
  let K : Matrix (Fin 2) (Fin 2) ℂ :=
    (ε : ℂ) • 1 + (Real.sqrt (1 - ε ^ 2) : ℂ) • modY α β
  have hK : K ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · have hstarK : star K = Kᴴ := rfl
      have hKdag : Kᴴ = (ε : ℂ) • 1 - (Real.sqrt (1 - ε ^ 2) : ℂ) • modY α β := by
        simp [K, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          modY_conjTranspose, sub_eq_add_neg]
      rw [hstarK, hKdag]
      calc K * ((ε : ℂ) • 1 - (Real.sqrt (1 - ε ^ 2) : ℂ) • modY α β)
          = ((ε : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              ((Real.sqrt (1 - ε ^ 2) : ℂ) ^ 2) • (modY α β * modY α β) := by
            simp only [K, add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
              smul_smul, sq]
            rw [mul_comm (Real.sqrt _ : ℂ) (ε : ℂ)]
            abel
        _ = ((ε : ℂ) ^ 2 + (Real.sqrt (1 - ε ^ 2) : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [modY_mul_self, smul_neg, sub_neg_eq_add, add_smul]
        _ = 1 := by
            rw [hs]
            have h1 : (ε : ℂ) ^ 2 + ((1 - ε ^ 2 : ℝ) : ℂ) = 1 := by push_cast; ring
            rw [h1, one_smul]
    · simp only [K, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), modY_apply_zero_zero,
        modY_apply_zero_one, modY_apply_one_zero, modY_apply_one_one, smul_eq_mul, mul_zero,
        add_zero, zero_add, mul_one]
      have hprod : Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((β - α : ℝ) : ℂ))) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (ε : ℂ) * (ε : ℂ) -
            (Real.sqrt (1 - ε ^ 2) : ℂ) * Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) *
              ((Real.sqrt (1 - ε ^ 2) : ℂ) * -Complex.exp (-(Complex.I * ((β - α : ℝ) : ℂ))))
          = (ε : ℂ) ^ 2 + (Real.sqrt (1 - ε ^ 2) : ℂ) ^ 2 *
              (Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * ((β - α : ℝ) : ℂ)))) := by ring
        _ = (ε : ℂ) ^ 2 + ((1 - ε ^ 2 : ℝ) : ℂ) * 1 := by rw [hprod, hs]
        _ = 1 := by push_cast; ring
  rw [singlePulse_eq_conj_rot, singlePulse_zero_eq]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _
    (rotMatrix_mem_specialUnitaryGroup φ)
    (Submonoid.mul_mem _ (rotMatrix_mem_specialUnitaryGroup (2 * α)) hK))
    (rotMatrix_mem_specialUnitaryGroup (-φ))

/-- The $n$-pulse propagator $U_\epsilon = U_\epsilon(\varphi_n)\cdots U_\epsilon(\varphi_1)$. -/
def seqPropagator (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun j : Fin n ↦ singlePulse α β ε (φ j)).reverse.prod

/-- Unfolding lemma for `seqPropagator`. -/
lemma seqPropagator_def (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    seqPropagator α β ε φ =
      (List.ofFn fun j : Fin n ↦ singlePulse α β ε (φ j)).reverse.prod := by
  rw [seqPropagator]

@[simp]
lemma seqPropagator_zero (α β ε : ℝ) (φ : Fin 0 → ℝ) :
    seqPropagator α β ε φ = 1 := by
  simp [seqPropagator_def]

lemma seqPropagator_succ (α β ε : ℝ) {n : ℕ} (φ : Fin (n + 1) → ℝ) :
    seqPropagator α β ε φ =
      singlePulse α β ε (φ (Fin.last n)) * seqPropagator α β ε (fun j : Fin n ↦ φ j.castSucc) := by
  rw [seqPropagator_def, seqPropagator_def, List.ofFn_succ', List.concat_eq_append,
    List.reverse_append, List.prod_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one]

/-- For $|\epsilon| \le 1$, the full sequence propagator $U_\epsilon$ lies in $\mathrm{SU}(2)$. -/
lemma seqPropagator_mem_specialUnitaryGroup (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ)
    (hε : |ε| ≤ 1) :
    seqPropagator α β ε φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  induction n with
  | zero =>
    rw [seqPropagator_zero]
    exact Submonoid.one_mem _
  | succ n ih =>
    rw [seqPropagator_succ]
    exact Submonoid.mul_mem _ (singlePulse_mem_specialUnitaryGroup α β ε _ hε) (ih _)

/-- The ideal ($\epsilon = 0$) sequence propagator $U_0$. -/
def idealPropagator (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  seqPropagator α β 0 φ

/-- Unfolding lemma for `idealPropagator`. -/
lemma idealPropagator_def (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    idealPropagator α β φ = seqPropagator α β 0 φ := by
  rw [idealPropagator]

/-- The ideal propagator $U_0$ lies in $\mathrm{SU}(2)$. -/
lemma idealPropagator_mem_specialUnitaryGroup (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    idealPropagator α β φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [idealPropagator_def]
  exact seqPropagator_mem_specialUnitaryGroup α β 0 φ (by norm_num)

/-! ### Hilbert–Schmidt inner product, overlap $G(\epsilon)$, and fidelity $F(\epsilon)$ -/

/-- The Hilbert–Schmidt inner product $\langle A, B\rangle = \mathrm{Tr}(A^\dagger B)$. -/
def hsInner (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Unfolding lemma for `hsInner`. -/
lemma hsInner_def (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    hsInner A B = (Aᴴ * B).trace := by
  rw [hsInner]

/-- The normalized Hilbert–Schmidt overlap $G(\epsilon) = \frac{1}{2}\mathrm{Tr}(U_0^\dagger
U_\epsilon)$. -/
def hsOverlap (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) : ℂ :=
  (1 / 2 : ℂ) * hsInner (idealPropagator α β φ) (seqPropagator α β ε φ)

/-- Unfolding lemma for `hsOverlap`. -/
lemma hsOverlap_def (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    hsOverlap α β ε φ =
      (1 / 2 : ℂ) * hsInner (idealPropagator α β φ) (seqPropagator α β ε φ) := by
  rw [hsOverlap]

/-- The trace fidelity $F(\epsilon) = |G(\epsilon)| = \frac{1}{2}|\mathrm{Tr}(U_0^\dagger
U_\epsilon)|$. -/
def fidelity (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) : ℝ :=
  ‖hsOverlap α β ε φ‖

/-- Unfolding lemma for `fidelity`. -/
lemma fidelity_def (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    fidelity α β ε φ = ‖hsOverlap α β ε φ‖ := by
  rw [fidelity]

lemma fidelity_nonneg (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    0 ≤ fidelity α β ε φ := by
  rw [fidelity_def]
  exact norm_nonneg _

/-! ### Phase differences $\Delta_j$, $\chi_j$, $\Gamma$, and UR$n$ phases -/

/-- Phase differences $\Delta_j = \varphi_j - \varphi_{j+1}$ ($0$-indexed) with
$\varphi_{n+1} = 0$. -/
def phaseDiff {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) : ℝ :=
  φ j - if h : (j : ℕ) + 1 < n then φ ⟨(j : ℕ) + 1, h⟩ else 0

/-- Unfolding lemma for `phaseDiff`. -/
lemma phaseDiff_def {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) :
    phaseDiff φ j = φ j - if h : (j : ℕ) + 1 < n then φ ⟨(j : ℕ) + 1, h⟩ else 0 := by
  rw [phaseDiff]

lemma phaseDiff_lt {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) (h : (j : ℕ) + 1 < n) :
    phaseDiff φ j = φ j - φ ⟨(j : ℕ) + 1, h⟩ := by
  rw [phaseDiff_def]
  split_ifs
  rfl

lemma phaseDiff_last {n : ℕ} (φ : Fin (n + 1) → ℝ) :
    phaseDiff φ (Fin.last n) = φ (Fin.last n) := by
  rw [phaseDiff_def]
  split_ifs with h
  · exfalso; simp at h
  · ring

/-- Shifted angle $\chi_j = \Delta_j + 2\alpha$. -/
def effAngle (α : ℝ) {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) : ℝ :=
  phaseDiff φ j + 2 * α

/-- Unfolding lemma for `effAngle`. -/
lemma effAngle_def (α : ℝ) {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) :
    effAngle α φ j = phaseDiff φ j + 2 * α := by
  rw [effAngle]

/-- Alternating phase-difference sum $\Gamma = \sum_{j=1}^n (-1)^{j-1} \Delta_j$. -/
def gammaSum {n : ℕ} (φ : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * phaseDiff φ j

/-- Unfolding lemma for `gammaSum`. -/
lemma gammaSum_def {n : ℕ} (φ : Fin n → ℝ) :
    gammaSum φ = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * phaseDiff φ j := by
  rw [gammaSum]

/-- The UR$n$ phase parameter $\Phi$, indexed by `plus : Bool` for the $\pm$ sign choice:
$\pm\pi/m$ when $n = 4m$, and $\pm 2m\pi/(2m+1)$ when $n = 4m+2$. -/
def urPhi (n : ℕ) (plus : Bool) : ℝ :=
  (if plus then (1 : ℝ) else -1) *
    (if 4 ∣ n then Real.pi / ((n / 4 : ℕ) : ℝ)
    else 2 * ((n / 4 : ℕ) : ℝ) * Real.pi / (2 * ((n / 4 : ℕ) : ℝ) + 1))

/-- Unfolding lemma for `urPhi`. -/
lemma urPhi_def (n : ℕ) (plus : Bool) :
    urPhi n plus =
      (if plus then (1 : ℝ) else -1) *
        (if 4 ∣ n then Real.pi / ((n / 4 : ℕ) : ℝ)
        else 2 * ((n / 4 : ℕ) : ℝ) * Real.pi / (2 * ((n / 4 : ℕ) : ℝ) + 1)) := by
  rw [urPhi]

lemma urPhi_four_mul {m : ℕ} (plus : Bool) :
    urPhi (4 * m) plus = (if plus then (1 : ℝ) else -1) * (Real.pi / (m : ℝ)) := by
  rw [urPhi_def, Nat.mul_div_right m (by omega)]
  have hdiv : 4 ∣ 4 * m := ⟨m, rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdiv))]

lemma urPhi_four_mul_add_two {m : ℕ} (plus : Bool) :
    urPhi (4 * m + 2) plus =
      (if plus then (1 : ℝ) else -1) * (2 * (m : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) := by
  have hndiv : ¬ (4 ∣ 4 * m + 2) := by omega
  have hdiv : (4 * m + 2) / 4 = m := by omega
  rw [urPhi_def, hdiv, ite_eq_right_iff.mpr (fun h ↦ False.elim (hndiv h))]

lemma urPhi_false_eq_neg (n : ℕ) : urPhi n false = -urPhi n true := by
  rw [urPhi_def, urPhi_def]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]

/-- The UR$n$ phase prescription $\varphi_k = (k-1)\varphi_2 + \frac{(k-1)(k-2)}{2}\Phi$
($0$-indexed as $j = k - 1$). -/
def urPhase (n : ℕ) (plus : Bool) (φ₂ : ℝ) (j : Fin n) : ℝ :=
  (j : ℝ) * φ₂ + (((j : ℕ) * ((j : ℕ) - 1) / 2 : ℕ) : ℝ) * urPhi n plus

/-- Unfolding lemma for `urPhase`. -/
lemma urPhase_def (n : ℕ) (plus : Bool) (φ₂ : ℝ) (j : Fin n) :
    urPhase n plus φ₂ j =
      (j : ℝ) * φ₂ + (((j : ℕ) * ((j : ℕ) - 1) / 2 : ℕ) : ℝ) * urPhi n plus := by
  rw [urPhase]

@[simp]
lemma urPhase_zero {n : ℕ} [NeZero n] (plus : Bool) (φ₂ : ℝ) :
    urPhase n plus φ₂ 0 = 0 := by
  simp [urPhase_def]

lemma urPhase_one {n : ℕ} (hn : 1 < n) (plus : Bool) (φ₂ : ℝ) :
    urPhase n plus φ₂ ⟨1, hn⟩ = φ₂ := by
  simp [urPhase_def]

/-! ### Combinatorial matrix sums $\tilde P_l$ and overlap coefficients $a_k$ -/

/-- Individual summand in $\tilde P_l$ corresponding to the subset `S` of positions carrying a
$Y$ factor. -/
def tildePTerm (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun j : Fin n ↦
    if j ∈ S then rotMatrix (effAngle α φ j) * modY α β
    else rotMatrix (effAngle α φ j)).reverse.prod

/-- Unfolding lemma for `tildePTerm`. -/
lemma tildePTerm_def (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    tildePTerm α β φ S =
      (List.ofFn fun j : Fin n ↦
        if j ∈ S then rotMatrix (effAngle α φ j) * modY α β else
          rotMatrix (effAngle α φ j)).reverse.prod := by
  rw [tildePTerm]

/-- The matrix sum $\tilde P_l$ of all products with exactly $l$ factors of $Y$. -/
def tildeP (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (l : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard l, tildePTerm α β φ S

/-- Unfolding lemma for `tildeP`. -/
lemma tildeP_def (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (l : ℕ) :
    tildeP α β φ l =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard l, tildePTerm α β φ S := by
  rw [tildeP]

lemma tildeP_eq_zero_of_lt (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) {l : ℕ} (hl : n < l) :
    tildeP α β φ l = 0 := by
  rw [tildeP_def, Finset.powersetCard_eq_empty.mpr (by simpa using hl), Finset.sum_empty]

/-- The coefficient $a_k$ of $\epsilon^{2k}$ in $\mathrm{Tr}(U_0^\dagger U_\epsilon)$. -/
def overlapCoeff (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : ℕ) : ℂ :=
  ∑ s ∈ Finset.range (k + 1),
    (Nat.choose (n / 2 - s) (k - s) : ℂ) * (-1 : ℂ) ^ (k - s) *
      hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * s))

/-- Unfolding lemma for `overlapCoeff`. -/
lemma overlapCoeff_def (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : ℕ) :
    overlapCoeff α β φ k =
      ∑ s ∈ Finset.range (k + 1),
        (Nat.choose (n / 2 - s) (k - s) : ℂ) * (-1 : ℂ) ^ (k - s) *
          hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * s)) := by
  rw [overlapCoeff]

lemma overlapCoeff_zero (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    overlapCoeff α β φ 0 = hsInner (tildeP α β φ n) (tildeP α β φ n) := by
  simp [overlapCoeff_def]

/-! ### Increasing index tuples, alternating forms $\mathcal{L}_r$, and signatures -/

/-- Injectivity of `Finset.orderEmbOfFin` on subsets of `Fin n` of fixed cardinality `m`. -/
lemma orderEmbOfFin_powerset_injective (n m : ℕ) :
    Function.Injective
      (fun s : { u : Finset (Fin n) // u ∈ (Finset.univ : Finset (Fin n)).powersetCard m } ↦
        s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2) := by
  intro s t hst
  have himg : ∀ (u : Finset (Fin n)) (hu : u.card = m),
      Finset.univ.map (u.orderEmbOfFin hu).toEmbedding = u := by
    intro u hu
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem u hu i
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hu]
  apply Subtype.ext
  have hs := himg s.1 (Finset.mem_powersetCard.mp s.2).2
  have ht := himg t.1 (Finset.mem_powersetCard.mp t.2).2
  rw [← hs, ← ht]
  congr 1
  ext i
  exact congrArg Fin.val (congrArg (fun f : Fin m ↪o Fin n ↦ f i) hst)

/-- The finite set $\mathcal{D}$ of strictly increasing $m$-tuples `Fin m ↪o Fin n`. -/
def incSeqs (n m : ℕ) : Finset (Fin m ↪o Fin n) :=
  ((Finset.univ : Finset (Fin n)).powersetCard m).attach.map
    ⟨fun s ↦ s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2,
      orderEmbOfFin_powerset_injective n m⟩

/-- Unfolding lemma for `incSeqs`. -/
lemma incSeqs_def (n m : ℕ) :
    incSeqs n m =
      ((Finset.univ : Finset (Fin n)).powersetCard m).attach.map
        ⟨fun s ↦ s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2,
          orderEmbOfFin_powerset_injective n m⟩ := by
  rw [incSeqs]

@[simp]
lemma mem_incSeqs {n m : ℕ} (r : Fin m ↪o Fin n) : r ∈ incSeqs n m := by
  rw [incSeqs_def, Finset.mem_map]
  let S : Finset (Fin n) := Finset.univ.map r.toEmbedding
  have hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard m := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp [S]⟩
  refine ⟨⟨S, hS⟩, Finset.mem_attach _ _, ?_⟩
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma incSeqs_card (n m : ℕ) : (incSeqs n m).card = Nat.choose n m := by
  rw [incSeqs_def, Finset.card_map, Finset.card_attach, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- The alternating linear form $\mathcal{L}(x_1,\dots,x_m) = \sum_{j=1}^m (-1)^{j-1} x_j$. -/
def altForm {R : Type*} [Ring R] {m : ℕ} (x : Fin m → R) : R :=
  ∑ j : Fin m, (-1 : R) ^ (j : ℕ) * x j

/-- Unfolding lemma for `altForm`. -/
lemma altForm_def {R : Type*} [Ring R] {m : ℕ} (x : Fin m → R) :
    altForm x = ∑ j : Fin m, (-1 : R) ^ (j : ℕ) * x j := by
  rw [altForm]

@[simp]
lemma altForm_zero {R : Type*} [Ring R] (x : Fin 0 → R) : altForm x = 0 := by
  simp [altForm_def]

lemma altForm_add {R : Type*} [Ring R] {m : ℕ} (x y : Fin m → R) :
    altForm (x + y) = altForm x + altForm y := by
  simp [altForm_def, mul_add, Finset.sum_add_distrib]

lemma altForm_smul {R : Type*} [CommRing R] {m : ℕ} (c : R) (x : Fin m → R) :
    altForm (c • x) = c * altForm x := by
  simp only [altForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The sign $(\pm 1)$ of coordinate `i : Fin n` in the generalized alternating form
$\mathcal{L}_r$: starts at $+1$, repeats at each index in the range of `r`, and alternates
elsewhere. -/
def genAltSign {m n : ℕ} (r : Fin m ↪o Fin n) (i : Fin n) : ℤ :=
  (-1 : ℤ) ^ ((i : ℕ) + (Finset.univ.filter fun j : Fin m ↦ r j < i).card)

/-- Explicit parity formula for `genAltSign`. -/
lemma genAltSign_eq_pow {m n : ℕ} (r : Fin m ↪o Fin n) (i : Fin n) :
    genAltSign r i = (-1 : ℤ) ^ ((i : ℕ) + (Finset.univ.filter fun j : Fin m ↦ r j < i).card) := by
  rw [genAltSign]

/-- Unfolding characterization of `genAltSign` at `0`. -/
lemma genAltSign_zero {m n : ℕ} [NeZero n] (r : Fin m ↪o Fin n) :
    genAltSign r 0 = 1 := by
  rw [genAltSign_eq_pow]
  simp

/-- Recurrence relation for `genAltSign` from position `i` to `i + 1`. -/
lemma genAltSign_succ {m n : ℕ} (r : Fin m ↪o Fin n) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    genAltSign r ⟨(i : ℕ) + 1, hi⟩ =
      if ∃ j : Fin m, r j = i then genAltSign r i else -genAltSign r i := by
  rw [genAltSign_eq_pow, genAltSign_eq_pow]
  by_cases hex : ∃ j : Fin m, r j = i
  · rcases hex with ⟨j0, hj0⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨j0, hj0⟩))]
    have hfilt :
        (Finset.univ.filter fun j : Fin m ↦ r j < ⟨(i : ℕ) + 1, hi⟩) =
          insert j0 (Finset.univ.filter fun j : Fin m ↦ r j < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (r.injective (Fin.ext heq |>.trans hj0.symm))
      · rintro (rfl | hlt)
        · rw [hj0]; omega
        · omega
    have hj0not : j0 ∉ (Finset.univ.filter fun j : Fin m ↦ r j < i) := by
      simp [hj0]
    rw [hfilt, Finset.card_insert_of_notMem hj0not, Fin.val_mk,
      show (i : ℕ) + 1 + ((Finset.univ.filter fun j : Fin m ↦ r j < i).card + 1) =
        ((i : ℕ) + (Finset.univ.filter fun j : Fin m ↦ r j < i).card) + 2 by omega, pow_add]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hex h))]
    have hfilt :
        (Finset.univ.filter fun j : Fin m ↦ r j < ⟨(i : ℕ) + 1, hi⟩) =
          Finset.univ.filter fun j : Fin m ↦ r j < i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
        · exact hlt
        · exact False.elim (hex ⟨j, Fin.ext heq⟩)
      · intro h; omega
    rw [hfilt, Fin.val_mk,
      show (i : ℕ) + 1 + (Finset.univ.filter fun j : Fin m ↦ r j < i).card =
        ((i : ℕ) + (Finset.univ.filter fun j : Fin m ↦ r j < i).card) + 1 by omega, pow_succ]
    ring

lemma genAltSign_sq {m n : ℕ} (r : Fin m ↪o Fin n) (i : Fin n) :
    genAltSign r i ^ 2 = 1 := by
  rw [genAltSign_eq_pow, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- The generalized alternating linear form $\mathcal{L}_r(X)$. -/
def genAltForm {R : Type*} [CommRing R] {m n : ℕ} (r : Fin m ↪o Fin n) (x : Fin n → R) : R :=
  ∑ i : Fin n, (genAltSign r i : R) * x i

/-- Unfolding lemma for `genAltForm`. -/
lemma genAltForm_def {R : Type*} [CommRing R] {m n : ℕ} (r : Fin m ↪o Fin n) (x : Fin n → R) :
    genAltForm r x = ∑ i : Fin n, (genAltSign r i : R) * x i := by
  rw [genAltForm]

lemma genAltForm_add {R : Type*} [CommRing R] {m n : ℕ} (r : Fin m ↪o Fin n) (x y : Fin n → R) :
    genAltForm r (x + y) = genAltForm r x + genAltForm r y := by
  simp [genAltForm_def, mul_add, Finset.sum_add_distrib]

lemma genAltForm_smul {R : Type*} [CommRing R] {m n : ℕ} (r : Fin m ↪o Fin n) (c : R)
    (x : Fin n → R) :
    genAltForm r (c • x) = c * genAltForm r x := by
  simp only [genAltForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma genAltForm_cast_real {m n : ℕ} (r : Fin m ↪o Fin n) (x : Fin n → ℤ) :
    ((genAltForm r x : ℤ) : ℝ) = genAltForm r (fun i ↦ (x i : ℝ)) := by
  simp [genAltForm_def]

/-- The signature $S(r) = \sum_{j=1}^{m} (-1)^{j + r_j}$ (in $1$-based coordinates). -/
def signature {m n : ℕ} (r : Fin m ↪o Fin n) : ℤ :=
  ∑ j : Fin m, (-1 : ℤ) ^ (((j : ℕ) + 1) + ((r j : ℕ) + 1))

/-- Unfolding lemma for `signature`. -/
lemma signature_def {m n : ℕ} (r : Fin m ↪o Fin n) :
    signature r = ∑ j : Fin m, (-1 : ℤ) ^ (((j : ℕ) + 1) + ((r j : ℕ) + 1)) := by
  rw [signature]

lemma signature_eq {m n : ℕ} (r : Fin m ↪o Fin n) :
    signature r = ∑ j : Fin m, (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) := by
  rw [signature_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (j : ℕ) + 1 + ((r j : ℕ) + 1) = ((j : ℕ) + (r j : ℕ)) + 2 by omega, pow_add]
  norm_num

lemma even_signature {k n : ℕ} (r : Fin (2 * k) ↪o Fin n) : Even (signature r) := by
  rw [signature_eq]
  have hmod : (∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ))) % 2 = 0 := by
    have h1 : ∀ j : Fin (2 * k), ((-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ))) % 2 = 1 := by
      intro j
      rcases neg_one_pow_eq_or ℤ ((j : ℕ) + (r j : ℕ)) with h | h <;> simp [h]
    rw [Finset.sum_int_mod]
    simp_rw [h1]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact Int.even_iff.mpr hmod

/-- The weighted signature $W(r) = \sum_{j=1}^m (-1)^{j + r_j} r_j$ (in $1$-based
coordinates). -/
def weightedSignature {m n : ℕ} (r : Fin m ↪o Fin n) : ℤ :=
  ∑ j : Fin m, (-1 : ℤ) ^ (((j : ℕ) + 1) + ((r j : ℕ) + 1)) * (((r j : ℕ) + 1 : ℕ) : ℤ)

/-- Unfolding lemma for `weightedSignature`. -/
lemma weightedSignature_def {m n : ℕ} (r : Fin m ↪o Fin n) :
    weightedSignature r =
      ∑ j : Fin m, (-1 : ℤ) ^ (((j : ℕ) + 1) + ((r j : ℕ) + 1)) * (((r j : ℕ) + 1 : ℕ) : ℤ) := by
  rw [weightedSignature]

lemma weightedSignature_eq {m n : ℕ} (r : Fin m ↪o Fin n) :
    weightedSignature r =
      ∑ j : Fin m, (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) + 1 : ℕ) : ℤ) := by
  rw [weightedSignature_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (j : ℕ) + 1 + ((r j : ℕ) + 1) = ((j : ℕ) + (r j : ℕ)) + 2 by omega, pow_add]
  norm_num

/-! ### Reversed angle vectors, $\eta$, $\omega$, $q$, and Fourier sums $A_s^{(k)}$ -/

/-- Reversed difference vector $X_D$ with $D_j = \Delta_{n-j+1}$. -/
def revDelta {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) : ℝ :=
  phaseDiff φ j.rev

/-- Unfolding lemma for `revDelta`. -/
lemma revDelta_def {n : ℕ} (φ : Fin n → ℝ) :
    revDelta φ = fun j ↦ phaseDiff φ j.rev := by
  ext j; rw [revDelta]

@[simp]
lemma revDelta_apply {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) :
    revDelta φ j = phaseDiff φ j.rev := by
  rw [revDelta]

/-- Reversed shifted-angle vector $X_C$ with $C_j = \chi_{n-j+1}$. -/
def revChi (α : ℝ) {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) : ℝ :=
  effAngle α φ j.rev

/-- Unfolding lemma for `revChi`. -/
lemma revChi_def (α : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    revChi α φ = fun j ↦ effAngle α φ j.rev := by
  ext j; rw [revChi]

@[simp]
lemma revChi_apply (α : ℝ) {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) :
    revChi α φ j = effAngle α φ j.rev := by
  rw [revChi]

/-- Vector $X_N = (1, 2, \dots, n)$. -/
def natVec (n : ℕ) (j : Fin n) : ℝ :=
  ((j : ℕ) + 1 : ℝ)

/-- Unfolding lemma for `natVec`. -/
lemma natVec_def (n : ℕ) : natVec n = fun j : Fin n ↦ ((j : ℕ) + 1 : ℝ) := by
  ext j; rw [natVec]

@[simp]
lemma natVec_apply (n : ℕ) (j : Fin n) : natVec n j = ((j : ℕ) + 1 : ℝ) := by
  rw [natVec]

/-- Combined parameter $\eta = 2\alpha - \varphi_2 - n\Phi + \frac{\Phi}{2}$. -/
def etaAngle (n : ℕ) (plus : Bool) (α φ₂ : ℝ) : ℝ :=
  2 * α - φ₂ - (n : ℝ) * urPhi n plus + urPhi n plus / 2

/-- Unfolding lemma for `etaAngle`. -/
lemma etaAngle_def (n : ℕ) (plus : Bool) (α φ₂ : ℝ) :
    etaAngle n plus α φ₂ = 2 * α - φ₂ - (n : ℝ) * urPhi n plus + urPhi n plus / 2 := by
  rw [etaAngle]

/-- Root of unity $\omega = e^{i\Phi/2}$. -/
def omega (n : ℕ) (plus : Bool) : ℂ :=
  Complex.exp (Complex.I * ((urPhi n plus : ℂ) / 2))

/-- Unfolding lemma for `omega`. -/
lemma omega_def (n : ℕ) (plus : Bool) :
    omega n plus = Complex.exp (Complex.I * ((urPhi n plus : ℂ) / 2)) := by
  rw [omega]

lemma omega_false_eq_star (n : ℕ) : omega n false = star (omega n true) := by
  rw [omega_def, omega_def, urPhi_false_eq_neg, Complex.ofReal_neg, Complex.star_def,
    ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

lemma star_omega (n : ℕ) (plus : Bool) : star (omega n plus) = (omega n plus)⁻¹ := by
  rw [omega_def, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

lemma norm_omega (n : ℕ) (plus : Bool) : ‖omega n plus‖ = 1 := by
  rw [omega_def]
  have harg :
      Complex.I * ((urPhi n plus : ℂ) / 2) = (((urPhi n plus / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I (urPhi n plus / 2)

/-- Root of unity $q = \omega^2 = e^{i\Phi}$. -/
def qRoot (n : ℕ) (plus : Bool) : ℂ :=
  (omega n plus) ^ 2

/-- Unfolding lemma for `qRoot`. -/
lemma qRoot_def (n : ℕ) (plus : Bool) : qRoot n plus = (omega n plus) ^ 2 := by
  rw [qRoot]

lemma qRoot_eq_exp (n : ℕ) (plus : Bool) :
    qRoot n plus = Complex.exp (Complex.I * (urPhi n plus : ℂ)) := by
  rw [qRoot_def, omega_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The signature-restricted Fourier sum $A_s^{(k)} = \sum_{r \in \mathcal{D},\, S(r)=s}
\omega^{W(r)}$. -/
def fourierSum (n k : ℕ) (plus : Bool) (s : ℤ) : ℂ :=
  ∑ r ∈ (incSeqs n (2 * k)).filter (fun r ↦ signature r = s),
    (omega n plus) ^ (weightedSignature r)

/-- Unfolding lemma for `fourierSum`. -/
lemma fourierSum_def (n k : ℕ) (plus : Bool) (s : ℤ) :
    fourierSum n k plus s =
      ∑ r ∈ (incSeqs n (2 * k)).filter (fun r ↦ signature r = s),
        (omega n plus) ^ (weightedSignature r) := by
  rw [fourierSum]

lemma star_fourierSum (n k : ℕ) (plus : Bool) (s : ℤ) :
    star (fourierSum n k plus s) =
      ∑ r ∈ (incSeqs n (2 * k)).filter (fun r ↦ signature r = s),
        (omega n plus) ^ (-weightedSignature r) := by
  rw [fourierSum_def, star_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [star_zpow₀, star_omega, _root_.inv_zpow, ← _root_.zpow_neg]

lemma fourierSum_false_eq_star (n k : ℕ) (s : ℤ) :
    fourierSum n k false s = star (fourierSum n k true s) := by
  rw [fourierSum_def, star_fourierSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [omega_false_eq_star, star_omega, _root_.inv_zpow, ← _root_.zpow_neg]

lemma abs_signature_le {m n : ℕ} (r : Fin m ↪o Fin n) : |signature r| ≤ (m : ℤ) := by
  rw [signature_eq]
  calc |∑ j : Fin m, (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ))|
      ≤ ∑ j : Fin m, |(-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _j : Fin m, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_pow, abs_neg, abs_one, one_pow]
    _ = (m : ℤ) := by simp

lemma fourierSum_eq_zero_of_abs_gt (n k : ℕ) (plus : Bool) {s : ℤ}
    (hs : ((2 * k : ℕ) : ℤ) < |s|) :
    fourierSum n k plus s = 0 := by
  rw [fourierSum_def]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_filter] at hr
  have hle := abs_signature_le r
  rw [hr.2] at hle
  omega

end

end

end Papers.arxiv_2604_25807
