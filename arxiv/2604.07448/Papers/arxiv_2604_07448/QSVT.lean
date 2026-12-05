module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Paganelli, Michele Grossi, Andrea
   Giachero, Thomas E. O'Brien, Oriel Kiss, "When is randomization advantageous in quantum
   simulation?", arXiv:2604.07448, https://arxiv.org/abs/2604.07448. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2604_07448.LCU
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Singular Value Transformation (QSVT) Error Amplification

This module formalizes projector-controlled phase operators, alternating QSVT sequences, and
QSVT error amplification bounds from Paganelli, Grossi, Giachero, O'Brien, and Kiss,
*When is randomization advantageous in quantum simulation?* (`arXiv:2604.07448`),
Section 2.3 (`eq:ProjectorControlledPhases`), Section 3.2 (`theo:MainQSVTPropagation`),
Appendix A (`theo:QSVTPropagation`), and Appendix C (the `C_Π NOT` decomposition).

## Main definitions

* `Papers.arxiv_2604_07448.projectorPhase`: projector-controlled phase operator
  `P_φ = exp(i φ (2 P - 1))`.
* `Papers.arxiv_2604_07448.rzGate` and `Papers.arxiv_2604_07448.cPiNot`: single-qubit
  `R_z(θ)` rotation and projector-controlled NOT gate `C_P NOT = X ⊗ P + I ⊗ (I - P)`.
* `Papers.arxiv_2604_07448.qsvtSequenceVarying` and
  `Papers.arxiv_2604_07448.qsvtSequence`: degree-`d` alternating QSVT phase sequence with
  per-step or fixed block-encoding oracle.

## Main results

* `Papers.arxiv_2604_07448.projectorPhase_eq`: closed form
  `exp(i φ (2 P - 1)) = e^{iφ} P + e^{-iφ} (1 - P)` and unitarity (`projectorPhase_mem_unitary`).
* `Papers.arxiv_2604_07448.cPiNot_conj_rz_topLeftBlock`: exact Appendix C identity realizing
  `P_φ` in the `|0⟩⟨0|` ancilla block of `(C_P NOT) (R_z(2φ) ⊗ I) (C_P NOT)`.
* `Papers.arxiv_2604_07448.qsvt_error_amplification_varying`: telescoping hybrid bound
  `‖U_φ(U) - U_φ(U')‖ ≤ ∑ k, ‖U k - U' k‖` for independent per-step approximations.
* `Papers.arxiv_2604_07448.qsvt_error_amplification`: Appendix A Theorem 2
  (`theo:QSVTPropagation`), `‖U_φ(U) - U_φ(U')‖ ≤ d ‖U - U'‖` (proved exactly without
  first-order truncation).
* `Papers.arxiv_2604_07448.qsvt_total_error_bound` and
  `Papers.arxiv_2604_07448.qsvt_projected_total_error_bound`: Section 3.2 Theorem 2
  (`theo:MainQSVTPropagation`), `ε_QSVT ≤ d ε_BE + ε_poly`.
* `Papers.arxiv_2604_07448.qsvt_lcu_prepare_error_bound` and
  `Papers.arxiv_2604_07448.qsvt_lcu_select_error_bound`: composed LCU–QSVT bounds.
* `Papers.arxiv_2604_07448.qsvt_error_amplification_fails_without_contraction` and
  `Papers.arxiv_2604_07448.qsvt_error_amplification_asymptotically_sharp`: necessity of
  contraction and asymptotic tightness of the factor `d`.
-/

public section

namespace Papers.arxiv_2604_07448

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Projector-Controlled Phase Operators -/

section ProjectorPhase

variable {A : Type*} [CStarAlgebra A]

/-- Exponential of a scalar multiple of an idempotent element:
`exp(z • e) = e^z • e + (1 - e)` whenever `e * e = e`. -/
theorem exp_smul_of_isIdempotentElem {e : A} (he : IsIdempotentElem e) (z : ℂ) :
    NormedSpace.exp (z • e) = Complex.exp z • e + (1 - e) := by
  have hpow : ∀ n : ℕ, (z • e) ^ (n + 1) = z ^ (n + 1) • e := by
    intro n
    rw [smul_pow, he.pow_succ_eq n]
  have hterm : ∀ n : ℕ,
      ((n + 1).factorial⁻¹ : ℂ) • (z • e) ^ (n + 1) =
        (((n + 1).factorial⁻¹ : ℂ) * z ^ (n + 1)) • e := by
    intro n
    rw [hpow n, smul_smul]
  have hsumm_c : Summable (fun n : ℕ ↦ ((n.factorial⁻¹ : ℂ) * z ^ n)) := by
    have hs := NormedSpace.expSeries_div_summable (𝔸 := ℂ) z
    simpa [div_eq_inv_mul] using hs
  have hsumm_shift :
      Summable (fun n : ℕ ↦ (((n + 1).factorial⁻¹ : ℂ) * z ^ (n + 1)) • e) :=
    (hsumm_c.comp_injective Nat.succ_injective).smul_const e
  have hsumm_a : Summable (fun n : ℕ ↦ (n.factorial⁻¹ : ℂ) • (z • e) ^ n) := by
    rw [← summable_nat_add_iff 1]
    simpa only [hterm] using hsumm_shift
  have htsum_c : ∑' n : ℕ, ((n + 1).factorial⁻¹ : ℂ) * z ^ (n + 1) = Complex.exp z - 1 := by
    have hce : Complex.exp z = ∑' n : ℕ, (n.factorial⁻¹ : ℂ) * z ^ n := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      simp [smul_eq_mul]
    rw [hce, hsumm_c.tsum_eq_zero_add]
    simp
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [hsumm_a.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  simp_rw [hterm]
  have hhas : HasSum (fun n : ℕ ↦ (((n + 1).factorial⁻¹ : ℂ) * z ^ (n + 1)) • e)
      ((Complex.exp z - 1) • e) := by
    rw [← htsum_c]
    exact (hsumm_c.comp_injective Nat.succ_injective).hasSum.smul_const e
  rw [hhas.tsum_eq, sub_smul, one_smul]
  abel

/-- The projector-controlled phase operator `P_φ = exp(i φ (2 P - 1))`
(Section 2.3, `eq:ProjectorControlledPhases`). -/
noncomputable def projectorPhase (P : A) (φ : ℝ) : A :=
  NormedSpace.exp ((Complex.I * (φ : ℂ)) • (2 • P - 1))

private lemma exp_add_of_commute_cstar {x y : A} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball hxy
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

/-- For any star projection `P`, `P_φ = e^{iφ} P + e^{-iφ} (1 - P)`, applying phase `e^{iφ}` on
the block-encoding subspace and `e^{-iφ}` on its orthogonal complement (Section 2.3). -/
theorem projectorPhase_eq {P : A} (hP : IsStarProjection P) (φ : ℝ) :
    projectorPhase P φ =
      Complex.exp (Complex.I * φ) • P + Complex.exp (-(Complex.I * φ)) • (1 - P) := by
  have hsplit :
      (Complex.I * (φ : ℂ)) • (2 • P - 1) =
        (Complex.I * (φ : ℂ)) • P + (-(Complex.I * (φ : ℂ))) • (1 - P) := by
    rw [neg_smul, smul_sub, smul_sub, two_smul, smul_add]
    abel
  have hcomm : Commute ((Complex.I * (φ : ℂ)) • P) ((-(Complex.I * (φ : ℂ))) • (1 - P)) := by
    apply Commute.smul_left
    apply Commute.smul_right
    rw [Commute, SemiconjBy, hP.mul_one_sub_self, hP.one_sub_mul_self]
  rw [projectorPhase, hsplit, exp_add_of_commute_cstar hcomm,
    exp_smul_of_isIdempotentElem hP.isIdempotentElem,
    exp_smul_of_isIdempotentElem hP.one_sub.isIdempotentElem]
  have h1 : P * P = P := hP.isIdempotentElem
  have h2 : P * (1 - P) = 0 := hP.mul_one_sub_self
  have h3 : (1 - P) * P = 0 := hP.one_sub_mul_self
  have h4 : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem
  have h5 : (1 : A) - (1 - P) = P := sub_sub_cancel 1 P
  rw [h5]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4,
    smul_zero, add_zero, zero_add]
  rw [add_comm]

@[simp]
theorem projectorPhase_zero (P : A) : projectorPhase P 0 = 1 := by
  simp [projectorPhase]

/-- Group law `P_φ P_ψ = P_{φ + ψ}` for projector-controlled phase operators. -/
theorem projectorPhase_mul {P : A} (hP : IsStarProjection P) (φ ψ : ℝ) :
    projectorPhase P φ * projectorPhase P ψ = projectorPhase P (φ + ψ) := by
  rw [projectorPhase_eq hP, projectorPhase_eq hP, projectorPhase_eq hP]
  have h1 : P * P = P := hP.isIdempotentElem
  have h2 : P * (1 - P) = 0 := hP.mul_one_sub_self
  have h3 : (1 - P) * P = 0 := hP.one_sub_mul_self
  have h4 : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2, h3, h4,
    smul_zero, add_zero, zero_add, ← Complex.exp_add]
  congr 1
  · congr 2; push_cast; ring
  · congr 2; push_cast; ring

/-- Adjoint identity `(P_φ)⋆ = P_{-φ}`. -/
theorem star_projectorPhase {P : A} (hP : IsStarProjection P) (φ : ℝ) :
    star (projectorPhase P φ) = projectorPhase P (-φ) := by
  rw [projectorPhase_eq hP, projectorPhase_eq hP]
  rw [star_add, star_smul, star_smul, hP.isSelfAdjoint.star_eq, hP.one_sub.isSelfAdjoint.star_eq]
  have hst1 : star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (Complex.I * (-φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  have hst2 : star (Complex.exp (-(Complex.I * (φ : ℂ)))) =
      Complex.exp (-(Complex.I * (-φ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  rw [hst1, hst2]
  simp

/-- Every projector-controlled phase operator `P_φ` is unitary. -/
theorem projectorPhase_mem_unitary {P : A} (hP : IsStarProjection P) (φ : ℝ) :
    projectorPhase P φ ∈ unitary A := by
  refine ⟨?_, ?_⟩
  · rw [star_projectorPhase hP, projectorPhase_mul hP]
    simp
  · rw [star_projectorPhase hP, projectorPhase_mul hP]
    simp

/-- Every projector-controlled phase operator satisfies `‖P_φ‖ ≤ 1`. -/
theorem norm_projectorPhase_le {P : A} (hP : IsStarProjection P) (φ : ℝ) :
    ‖projectorPhase P φ‖ ≤ 1 := by
  by_cases hnt : Nontrivial A
  · exact (CStarRing.norm_of_mem_unitary (projectorPhase_mem_unitary hP φ)).le
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : projectorPhase P φ = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    norm_num

end ProjectorPhase

/-! ### Appendix C: `C_Π NOT` Decomposition of `Π_φ` -/

section CPiNot

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Single-qubit `Z`-rotation `R_z(θ) = exp(-i (θ / 2) Z)` (Appendix C). -/
noncomputable def rzGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  NormedSpace.exp ((-(Complex.I * ((θ / 2 : ℝ) : ℂ))) • Cslib.Quantum.pauliZ)

/-- The projector-controlled NOT gate `C_P NOT = X ⊗ P + I ⊗ (I - P)` acting on one ancilla
qubit and the system register `κ` (Appendix C). -/
noncomputable def cPiNot (P : Matrix κ κ ℂ) : Matrix (Bool × κ) (Bool × κ) ℂ :=
  Cslib.Quantum.pauliX ⊗ₖ P + (1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - P)

/-- Closed-form diagonal entries of `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
theorem rzGate_eq_diagonal (θ : ℝ) :
    rzGate θ = Matrix.diagonal (fun b : Bool ↦
      if b then Complex.exp (Complex.I * (θ / 2 : ℝ))
      else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))) := by
  let P0 : Matrix Bool Bool ℂ := Matrix.diagonal (fun b : Bool ↦ if b then 0 else 1)
  have hP0 : IsStarProjection P0 := by
    refine ⟨?_, ?_⟩
    · ext b c
      cases b <;> cases c <;> simp [P0, Matrix.mul_apply]
    · ext b c
      cases b <;> cases c <;> simp [P0]
  have hZ : Cslib.Quantum.pauliZ = 2 • P0 - 1 := by
    ext b c
    cases b <;> cases c <;>
      simp [P0, Cslib.Quantum.pauliZ_apply, two_smul]
  have hrz : rzGate θ = projectorPhase P0 (-(θ / 2)) := by
    simp only [rzGate, projectorPhase, hZ]
    congr 2
    push_cast
    ring
  rw [hrz, projectorPhase_eq hP0]
  ext b c
  cases b <;> cases c <;>
    simp [P0]

/-- `C_P NOT` is Hermitian when `P` is a star projection. -/
theorem cPiNot_isHermitian {P : Matrix κ κ ℂ} (hP : IsStarProjection P) :
    (cPiNot P).IsHermitian := by
  rw [Matrix.IsHermitian, cPiNot, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_kronecker, Cslib.Quantum.pauliX_isHermitian.eq, conjTranspose_one]
  have h1 : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have h2 : (1 - P)ᴴ = 1 - P := hP.one_sub.isSelfAdjoint.star_eq
  rw [h1, h2]

/-- `C_P NOT` is involutory: `(C_P NOT)^2 = I`. -/
theorem cPiNot_mul_self {P : Matrix κ κ ℂ} (hP : IsStarProjection P) :
    cPiNot P * cPiNot P = 1 := by
  simp only [cPiNot, add_mul, mul_add, ← mul_kronecker_mul, Cslib.Quantum.pauliX_mul_self,
    Matrix.one_mul, Matrix.mul_one, hP.isIdempotentElem.eq, hP.mul_one_sub_self,
    hP.one_sub_mul_self, hP.one_sub.isIdempotentElem.eq, kronecker_zero, add_zero, zero_add,
    ← kronecker_add, add_sub_cancel, one_kronecker_one]

/-- `C_P NOT` is unitary when `P` is a star projection. -/
theorem cPiNot_mem_unitaryGroup {P : Matrix κ κ ℂ} (hP : IsStarProjection P) :
    cPiNot P ∈ Matrix.unitaryGroup (Bool × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, (cPiNot_isHermitian hP).eq,
    cPiNot_mul_self hP]

/-- Conjugating `R_z(2φ) ⊗ I` by `C_P NOT` flips the rotation sign on the `P` subspace
(Appendix C). -/
theorem cPiNot_conj_rz {P : Matrix κ κ ℂ} (hP : IsStarProjection P) (φ : ℝ) :
    cPiNot P * (rzGate (2 * φ) ⊗ₖ (1 : Matrix κ κ ℂ)) * cPiNot P =
      rzGate (-(2 * φ)) ⊗ₖ P + rzGate (2 * φ) ⊗ₖ (1 - P) := by
  have hflip : Cslib.Quantum.pauliX * rzGate (2 * φ) * Cslib.Quantum.pauliX =
      rzGate (-(2 * φ)) := by
    rw [rzGate_eq_diagonal, rzGate_eq_diagonal]
    ext b c
    cases b <;> cases c <;>
      simp [Matrix.mul_apply, Cslib.Quantum.pauliX_apply, Matrix.diagonal_apply]
    all_goals
      congr 1
      ring
  have h1 : P * P = P := hP.isIdempotentElem
  have h2 : P * (1 - P) = 0 := hP.mul_one_sub_self
  have h3 : (1 - P) * P = 0 := hP.one_sub_mul_self
  have h4 : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem
  simp only [cPiNot, add_mul, mul_add, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    h1, h2, h3, h4, kronecker_zero, add_zero, zero_add, hflip]

/-- **Appendix C `C_P NOT` Implementation of `P_φ`**: restricting
`(C_P NOT) (R_z(2φ) ⊗ I) (C_P NOT)` to the `|0⟩⟨0|` (`false, false`) ancilla block yields the
exact projector-controlled phase operator `P_φ = exp(i φ (2 P - 1))`. -/
theorem cPiNot_conj_rz_topLeftBlock {P : Matrix κ κ ℂ} (hP : IsStarProjection P) (φ : ℝ)
    (x y : κ) :
    (cPiNot P * (rzGate (2 * φ) ⊗ₖ (1 : Matrix κ κ ℂ)) * cPiNot P) (false, x) (false, y) =
      projectorPhase P φ x y := by
  rw [cPiNot_conj_rz hP φ, projectorPhase_eq hP φ, rzGate_eq_diagonal, rzGate_eq_diagonal]
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq,
    Bool.false_eq_true, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
  have h1 : (-(2 * φ) / 2 : ℝ) = -φ := by ring
  have h2 : (2 * φ / 2 : ℝ) = φ := by ring
  rw [h1, h2]
  simp

end CPiNot

/-! ### Degree-`d` Alternating QSVT Sequence and Theorem 2 -/

section QSVTSequence

variable {A : Type*} [CStarAlgebra A]

/-- Degree-`d` alternating QSVT phase sequence with per-step block-encoding operators
`U : Fin d → A` and phase angles `φ : Fin d → ℝ` (Sections 2.3 and 3.2):
* `d = 0`: `1`;
* `d = 1`: `Q_{φ 0} U 0`;
* `d = 2`: `P_{φ 0} (U 0)⋆ Q_{φ 1} U 1`;
* `d = 3`: `Q_{φ 0} U 0 P_{φ 1} (U 1)⋆ Q_{φ 2} U 2`; etc. -/
noncomputable def qsvtSequenceVarying (P Q : A) :
    ∀ (d : ℕ), (Fin d → A) → (Fin d → ℝ) → A
  | 0, _, _ => 1
  | n + 1, U, φ =>
      (if Even n then projectorPhase Q (φ 0) * U 0
       else projectorPhase P (φ 0) * star (U 0)) *
        qsvtSequenceVarying P Q n (U ∘ Fin.succ) (φ ∘ Fin.succ)

/-- Degree-`d` alternating QSVT phase sequence using a fixed block-encoding `U` at every step
(Section 3.2 `theo:MainQSVTPropagation` and Appendix A `theo:QSVTPropagation`). -/
noncomputable def qsvtSequence (P Q U : A) (d : ℕ) (φ : Fin d → ℝ) : A :=
  qsvtSequenceVarying P Q d (fun _ ↦ U) φ

@[simp]
lemma qsvtSequenceVarying_zero (P Q : A) (U : Fin 0 → A) (φ : Fin 0 → ℝ) :
    qsvtSequenceVarying P Q 0 U φ = 1 := by rfl

lemma qsvtSequenceVarying_succ (P Q : A) (n : ℕ) (U : Fin (n + 1) → A) (φ : Fin (n + 1) → ℝ) :
    qsvtSequenceVarying P Q (n + 1) U φ =
      (if Even n then projectorPhase Q (φ 0) * U 0
       else projectorPhase P (φ 0) * star (U 0)) *
        qsvtSequenceVarying P Q n (U ∘ Fin.succ) (φ ∘ Fin.succ) := by rfl

@[simp]
lemma qsvtSequence_zero (P Q U : A) (φ : Fin 0 → ℝ) :
    qsvtSequence P Q U 0 φ = 1 := by rfl

lemma qsvtSequence_one (P Q U : A) (φ : Fin 1 → ℝ) :
    qsvtSequence P Q U 1 φ = projectorPhase Q (φ 0) * U := by
  simp [qsvtSequence, qsvtSequenceVarying]

lemma qsvtSequence_two (P Q U : A) (φ : Fin 2 → ℝ) :
    qsvtSequence P Q U 2 φ =
      projectorPhase P (φ 0) * star U * (projectorPhase Q (φ 1) * U) := by
  simp [qsvtSequence, qsvtSequenceVarying]

/-- A QSVT sequence of unitary block-encodings and star projections is unitary. -/
theorem qsvtSequenceVarying_mem_unitary {P Q : A} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    ∀ {d : ℕ} {U : Fin d → A}, (∀ k, U k ∈ unitary A) → ∀ (φ : Fin d → ℝ),
      qsvtSequenceVarying P Q d U φ ∈ unitary A
  | 0, _, _, _ => Submonoid.one_mem _
  | n + 1, U, hU, φ => by
      rw [qsvtSequenceVarying_succ]
      have htail := qsvtSequenceVarying_mem_unitary hP hQ (fun k ↦ hU k.succ) (φ ∘ Fin.succ)
      split_ifs
      · exact Submonoid.mul_mem _
          (Submonoid.mul_mem _ (projectorPhase_mem_unitary hQ (φ 0)) (hU 0)) htail
      · have hstar : star (U 0) ∈ unitary A :=
          ⟨by simpa using (hU 0).2, by simpa using (hU 0).1⟩
        exact Submonoid.mul_mem _
          (Submonoid.mul_mem _ (projectorPhase_mem_unitary hP (φ 0)) hstar) htail

/-- Every fixed-oracle QSVT sequence of a unitary block-encoding is unitary. -/
theorem qsvtSequence_mem_unitary {P Q U : A} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hU : U ∈ unitary A) (d : ℕ) (φ : Fin d → ℝ) :
    qsvtSequence P Q U d φ ∈ unitary A :=
  qsvtSequenceVarying_mem_unitary hP hQ (fun _ ↦ hU) φ

/-- Every QSVT sequence of contractive block-encodings (`‖U k‖ ≤ 1`) has norm at most `1`. -/
theorem norm_qsvtSequenceVarying_le_one {P Q : A} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    ∀ {d : ℕ} {U : Fin d → A}, (∀ k, ‖U k‖ ≤ 1) → ∀ (φ : Fin d → ℝ),
      ‖qsvtSequenceVarying P Q d U φ‖ ≤ 1
  | 0, _, _, _ => by
      rw [qsvtSequenceVarying_zero]
      by_cases hnt : Nontrivial A
      · exact (CStarRing.norm_one (E := A)).le
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have h1 : (1 : A) = 0 := Subsingleton.elim _ _
        rw [h1, norm_zero]
        norm_num
  | n + 1, U, hU, φ => by
      rw [qsvtSequenceVarying_succ]
      have htail := norm_qsvtSequenceVarying_le_one hP hQ (fun k ↦ hU k.succ) (φ ∘ Fin.succ)
      have hstep :
          ‖if Even n then projectorPhase Q (φ 0) * U 0
           else projectorPhase P (φ 0) * star (U 0)‖ ≤ 1 := by
        split_ifs
        · calc
            ‖projectorPhase Q (φ 0) * U 0‖
              ≤ ‖projectorPhase Q (φ 0)‖ * ‖U 0‖ := norm_mul_le _ _
            _ ≤ 1 * 1 := mul_le_mul (norm_projectorPhase_le hQ _) (hU 0) (norm_nonneg _)
                (by norm_num)
            _ = 1 := one_mul 1
        · calc
            ‖projectorPhase P (φ 0) * star (U 0)‖
              ≤ ‖projectorPhase P (φ 0)‖ * ‖star (U 0)‖ := norm_mul_le _ _
            _ = ‖projectorPhase P (φ 0)‖ * ‖U 0‖ := by rw [norm_star]
            _ ≤ 1 * 1 := mul_le_mul (norm_projectorPhase_le hP _) (hU 0) (norm_nonneg _)
                (by norm_num)
            _ = 1 := one_mul 1
      calc
        ‖(if Even n then projectorPhase Q (φ 0) * U 0
          else projectorPhase P (φ 0) * star (U 0)) *
            qsvtSequenceVarying P Q n (U ∘ Fin.succ) (φ ∘ Fin.succ)‖
          ≤ ‖if Even n then projectorPhase Q (φ 0) * U 0
             else projectorPhase P (φ 0) * star (U 0)‖ *
              ‖qsvtSequenceVarying P Q n (U ∘ Fin.succ) (φ ∘ Fin.succ)‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul hstep htail (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1

/-- **Per-Step Varying-Oracle QSVT Error Amplification** (telescoping hybrid bound):
for independent per-step contractive approximations `U' k` of `U k`,
`‖U_φ(U) - U_φ(U')‖ ≤ ∑ k, ‖U k - U' k‖`. -/
theorem qsvt_error_amplification_varying {P Q : A} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    ∀ {d : ℕ} {U U' : Fin d → A}, (∀ k, ‖U k‖ ≤ 1) → (∀ k, ‖U' k‖ ≤ 1) → ∀ (φ : Fin d → ℝ),
      ‖qsvtSequenceVarying P Q d U φ - qsvtSequenceVarying P Q d U' φ‖ ≤
        ∑ k : Fin d, ‖U k - U' k‖
  | 0, _, _, _, _, _ => by simp
  | n + 1, U, U', hU, hU', φ => by
      rw [qsvtSequenceVarying_succ, qsvtSequenceVarying_succ, Fin.sum_univ_succ]
      set R : A := if Even n then projectorPhase Q (φ 0) else projectorPhase P (φ 0)
      set X : A := if Even n then U 0 else star (U 0)
      set X' : A := if Even n then U' 0 else star (U' 0)
      set T : A := qsvtSequenceVarying P Q n (U ∘ Fin.succ) (φ ∘ Fin.succ)
      set T' : A := qsvtSequenceVarying P Q n (U' ∘ Fin.succ) (φ ∘ Fin.succ)
      have hLHS :
          (if Even n then projectorPhase Q (φ 0) * U 0
            else projectorPhase P (φ 0) * star (U 0)) * T -
          (if Even n then projectorPhase Q (φ 0) * U' 0
            else projectorPhase P (φ 0) * star (U' 0)) * T' =
          R * (X - X') * T + R * X' * (T - T') := by
        dsimp only [R, X, X']
        split_ifs <;> noncomm_ring
      have hR : ‖R‖ ≤ 1 := by
        dsimp only [R]
        split_ifs
        · exact norm_projectorPhase_le hQ _
        · exact norm_projectorPhase_le hP _
      have hXdiff : ‖X - X'‖ = ‖U 0 - U' 0‖ := by
        dsimp only [X, X']
        split_ifs
        · rfl
        · rw [← star_sub, norm_star]
      have hX' : ‖X'‖ ≤ 1 := by
        dsimp only [X']
        split_ifs
        · exact hU' 0
        · rw [norm_star]; exact hU' 0
      have hT : ‖T‖ ≤ 1 :=
        norm_qsvtSequenceVarying_le_one hP hQ (fun k ↦ hU k.succ) (φ ∘ Fin.succ)
      have hih : ‖T - T'‖ ≤ ∑ k : Fin n, ‖U k.succ - U' k.succ‖ :=
        qsvt_error_amplification_varying hP hQ (fun k ↦ hU k.succ) (fun k ↦ hU' k.succ)
          (φ ∘ Fin.succ)
      have hterm1 : ‖R * (X - X') * T‖ ≤ ‖U 0 - U' 0‖ := by
        calc
          ‖R * (X - X') * T‖
            ≤ ‖R * (X - X')‖ * ‖T‖ := norm_mul_le _ _
          _ ≤ (‖R‖ * ‖X - X'‖) * ‖T‖ := by
              gcongr
              exact norm_mul_le _ _
          _ = (‖R‖ * ‖U 0 - U' 0‖) * ‖T‖ := by rw [hXdiff]
          _ ≤ (1 * ‖U 0 - U' 0‖) * 1 := by gcongr
          _ = ‖U 0 - U' 0‖ := by ring
      have hterm2 : ‖R * X' * (T - T')‖ ≤ ∑ k : Fin n, ‖U k.succ - U' k.succ‖ := by
        calc
          ‖R * X' * (T - T')‖
            ≤ ‖R * X'‖ * ‖T - T'‖ := norm_mul_le _ _
          _ ≤ (‖R‖ * ‖X'‖) * ‖T - T'‖ := by
              gcongr
              exact norm_mul_le _ _
          _ ≤ (1 * 1) * (∑ k : Fin n, ‖U k.succ - U' k.succ‖) := by gcongr
          _ = ∑ k : Fin n, ‖U k.succ - U' k.succ‖ := by ring
      rw [hLHS]
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Theorem 2 (QSVT Error Amplification — Contractive Form)** (`theo:QSVTPropagation` L801–815):
for any contractive block-encodings `U, U'` (`‖U‖ ≤ 1`, `‖U'‖ ≤ 1`), a degree-`d` QSVT sequence
satisfies `‖U_φ(U) - U_φ(U')‖ ≤ d ‖U - U'‖` exactly (without first-order approximation). -/
theorem qsvt_error_amplification_of_norm_le_one {P Q U U' : A} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hU : ‖U‖ ≤ 1) (hU' : ‖U'‖ ≤ 1) (d : ℕ) (φ : Fin d → ℝ) :
    ‖qsvtSequence P Q U d φ - qsvtSequence P Q U' d φ‖ ≤ (d : ℝ) * ‖U - U'‖ := by
  have h := qsvt_error_amplification_varying hP hQ (U := fun _ ↦ U) (U' := fun _ ↦ U')
    (fun _ ↦ hU) (fun _ ↦ hU') φ
  simpa [qsvtSequence, Finset.sum_const, nsmul_eq_mul] using h

/-- **Theorem 2 (QSVT Error Amplification — Appendix A Unitary Form)**
(`theo:QSVTPropagation` L801–815):
given exact unitary block-encoding `U` and approximate unitary block-encoding `U'`, a degree-`d`
QSVT sequence obeys `‖U_φ(U) - U_φ(U')‖ ≤ d ‖U - U'‖`. -/
theorem qsvt_error_amplification {P Q U U' : A} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hU : U ∈ unitary A) (hU' : U' ∈ unitary A)
    (d : ℕ) (φ : Fin d → ℝ) :
    ‖qsvtSequence P Q U d φ - qsvtSequence P Q U' d φ‖ ≤ (d : ℝ) * ‖U - U'‖ := by
  by_cases hnt : Nontrivial A
  · exact qsvt_error_amplification_of_norm_le_one hP hQ
      (CStarRing.norm_of_mem_unitary hU).le (CStarRing.norm_of_mem_unitary hU').le d φ
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : qsvtSequence P Q U d φ - qsvtSequence P Q U' d φ = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity

/-- **Theorem 2 (QSVT Total Error Bound — Section 3.2)** (`theo:MainQSVTPropagation` L483–500):
if the exact degree-`d` QSVT unitary approximates a target operator `F` to polynomial truncation
error `ε_poly`, then substituting an approximate unitary block-encoding `U'` satisfies
`‖F - U_φ(U')‖ ≤ d ‖U - U'‖ + ε_poly`. -/
theorem qsvt_total_error_bound {P Q U U' F : A} {ε_poly : ℝ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hU : U ∈ unitary A) (hU' : U' ∈ unitary A)
    (d : ℕ) (φ : Fin d → ℝ)
    (hpoly : ‖F - qsvtSequence P Q U d φ‖ ≤ ε_poly) :
    ‖F - qsvtSequence P Q U' d φ‖ ≤ (d : ℝ) * ‖U - U'‖ + ε_poly := by
  calc
    ‖F - qsvtSequence P Q U' d φ‖
      = ‖(qsvtSequence P Q U d φ - qsvtSequence P Q U' d φ) +
          (F - qsvtSequence P Q U d φ)‖ := by congr 1; abel
    _ ≤ ‖qsvtSequence P Q U d φ - qsvtSequence P Q U' d φ‖ +
          ‖F - qsvtSequence P Q U d φ‖ := norm_add_le _ _
    _ ≤ (d : ℝ) * ‖U - U'‖ + ε_poly :=
        add_le_add (qsvt_error_amplification hP hQ hU hU' d φ) hpoly

/-- **Theorem 2 (QSVT Projected Block-Encoding Total Error Bound)**
(`theo:MainQSVTPropagation` L483–500):
if the projected exact QSVT block `Q U_φ(U) P` approximates a target operator `F` within
`ε_poly`, then the projected approximate QSVT block satisfies
`‖F - Q U_φ(U') P‖ ≤ d ‖U - U'‖ + ε_poly`. -/
theorem qsvt_projected_total_error_bound {P Q U U' F : A} {ε_poly : ℝ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hU : U ∈ unitary A) (hU' : U' ∈ unitary A)
    (d : ℕ) (φ : Fin d → ℝ)
    (hpoly : ‖F - Q * qsvtSequence P Q U d φ * P‖ ≤ ε_poly) :
    ‖F - Q * qsvtSequence P Q U' d φ * P‖ ≤ (d : ℝ) * ‖U - U'‖ + ε_poly := by
  have hproj :
      ‖Q * qsvtSequence P Q U d φ * P - Q * qsvtSequence P Q U' d φ * P‖ ≤
        (d : ℝ) * ‖U - U'‖ := by
    have hfac :
        Q * qsvtSequence P Q U d φ * P - Q * qsvtSequence P Q U' d φ * P =
          Q * (qsvtSequence P Q U d φ - qsvtSequence P Q U' d φ) * P := by
      noncomm_ring
    rw [hfac]
    calc
      ‖Q * (qsvtSequence P Q U d φ - qsvtSequence P Q U' d φ) * P‖
        ≤ ‖Q * (qsvtSequence P Q U d φ - qsvtSequence P Q U' d φ)‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ (‖Q‖ * ‖qsvtSequence P Q U d φ - qsvtSequence P Q U' d φ‖) * ‖P‖ := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ (1 * ((d : ℝ) * ‖U - U'‖)) * 1 := by
          gcongr
          · exact hQ.norm_le
          · exact qsvt_error_amplification hP hQ hU hU' d φ
          · exact hP.norm_le
      _ = (d : ℝ) * ‖U - U'‖ := by ring
  calc
    ‖F - Q * qsvtSequence P Q U' d φ * P‖
      = ‖(Q * qsvtSequence P Q U d φ * P - Q * qsvtSequence P Q U' d φ * P) +
          (F - Q * qsvtSequence P Q U d φ * P)‖ := by congr 1; abel
    _ ≤ ‖Q * qsvtSequence P Q U d φ * P - Q * qsvtSequence P Q U' d φ * P‖ +
          ‖F - Q * qsvtSequence P Q U d φ * P‖ := norm_add_le _ _
    _ ≤ (d : ℝ) * ‖U - U'‖ + ε_poly := add_le_add hproj hpoly

end QSVTSequence

/-! ### Composed LCU + QSVT Error Bounds (Theorems 1 & 2 Combined) -/

section ComposedLCUQSVT

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Composing Theorem 1 (Prepare error) and Theorem 2 (QSVT error amplification):
an approximate unitary Prepare oracle `V'` induces total QSVT error at most
`2 d ‖V - V'‖ + ε_poly`. -/
theorem qsvt_lcu_prepare_error_bound
    {P Q S F : Matrix (ι × κ) (ι × κ) ℂ} {V V' : Matrix ι ι ℂ} {ε_poly : ℝ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) (hV' : V' ∈ Matrix.unitaryGroup ι ℂ)
    (hS : S ∈ Matrix.unitaryGroup (ι × κ) ℂ)
    (d : ℕ) (φ : Fin d → ℝ)
    (hpoly : ‖F - qsvtSequence P Q (lcuBlockEncoding V S) d φ‖ ≤ ε_poly) :
    ‖F - qsvtSequence P Q (lcuBlockEncoding V' S) d φ‖ ≤
      2 * (d : ℝ) * ‖V - V'‖ + ε_poly := by
  have h1 := qsvt_total_error_bound hP hQ
    (lcuBlockEncoding_mem_unitaryGroup hV hS)
    (lcuBlockEncoding_mem_unitaryGroup hV' hS) d φ hpoly
  have h2 := lcu_prepare_error_bound hV hV' hS
  have h3 : (d : ℝ) * ‖lcuBlockEncoding V S - lcuBlockEncoding V' S‖ ≤
      (d : ℝ) * (2 * ‖V - V'‖) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
  linarith

/-- Composing Theorem 1 (Select error) and Theorem 2 (QSVT error amplification)
(Section 5.1, `fig:SelectPropagation`):
an approximate unitary Select oracle `S'` induces total QSVT error at most
`d ‖S - S'‖ + ε_poly`. -/
theorem qsvt_lcu_select_error_bound
    {P Q S S' F : Matrix (ι × κ) (ι × κ) ℂ} {V : Matrix ι ι ℂ} {ε_poly : ℝ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hS : S ∈ Matrix.unitaryGroup (ι × κ) ℂ)
    (hS' : S' ∈ Matrix.unitaryGroup (ι × κ) ℂ)
    (d : ℕ) (φ : Fin d → ℝ)
    (hpoly : ‖F - qsvtSequence P Q (lcuBlockEncoding V S) d φ‖ ≤ ε_poly) :
    ‖F - qsvtSequence P Q (lcuBlockEncoding V S') d φ‖ ≤
      (d : ℝ) * ‖S - S'‖ + ε_poly := by
  have h1 := qsvt_total_error_bound hP hQ
    (lcuBlockEncoding_mem_unitaryGroup hV hS)
    (lcuBlockEncoding_mem_unitaryGroup hV hS') d φ hpoly
  rw [lcu_select_error_eq hV] at h1
  exact h1

end ComposedLCUQSVT

/-! ### Sharpness, Necessity of Contraction, and Joint Non-Vacuity Witnesses -/

section QSVTWitnesses

/-- Concrete witness that without the unitary/contraction assumption `‖U'‖ ≤ 1` on the
approximate block-encoding, Theorem 2 (`‖U_φ(U) - U_φ(U')‖ ≤ d ‖U - U'‖`) fails at `d = 2`
(`3 > 2`). -/
theorem qsvt_error_amplification_fails_without_contraction :
    ∃ (P Q U U' : Matrix Bool Bool ℂ) (φ : Fin 2 → ℝ),
      IsStarProjection P ∧
      IsStarProjection Q ∧
      U ∈ Matrix.unitaryGroup Bool ℂ ∧
      (2 : ℝ) * ‖U - U'‖ < ‖qsvtSequence P Q U 2 φ - qsvtSequence P Q U' 2 φ‖ := by
  refine ⟨1, 1, 1, (2 : ℂ) • (1 : Matrix Bool Bool ℂ), fun _ ↦ 0,
    IsStarProjection.one _, IsStarProjection.one _, Submonoid.one_mem _, ?_⟩
  have hq1 : qsvtSequence (1 : Matrix Bool Bool ℂ) 1 1 2 (fun _ ↦ 0) = 1 := by
    rw [qsvtSequence_two]
    simp
  have hq2 : qsvtSequence (1 : Matrix Bool Bool ℂ) 1
      ((2 : ℂ) • (1 : Matrix Bool Bool ℂ)) 2 (fun _ ↦ 0) =
      (4 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    rw [qsvtSequence_two]
    have hstar : star ((2 : ℂ) • (1 : Matrix Bool Bool ℂ)) =
        (2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by simp
    simp only [projectorPhase_zero, Matrix.one_mul, hstar, smul_mul_smul_comm, mul_one]
    norm_num
  have hdiff1 : (1 : Matrix Bool Bool ℂ) - (2 : ℂ) • (1 : Matrix Bool Bool ℂ) = -1 := by
    ext b c; cases b <;> cases c <;> simp <;> norm_num
  have hdiff2 : (1 : Matrix Bool Bool ℂ) - (4 : ℂ) • (1 : Matrix Bool Bool ℂ) =
      (-3 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext b c; cases b <;> cases c <;> simp
    all_goals ring
  rw [hq1, hq2, hdiff1, hdiff2, norm_neg, CStarRing.norm_one, norm_smul, CStarRing.norm_one]
  norm_num

private lemma rotYMatrix_add (α β : ℝ) :
    rotYMatrix α * rotYMatrix β = rotYMatrix (α + β) := by
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, rotYMatrix_false_false, rotYMatrix_false_true,
      rotYMatrix_true_false, rotYMatrix_true_true] <;>
    norm_cast
  · rw [Real.cos_add]; ring
  · rw [Real.sin_add]; ring
  · rw [Real.sin_add]; ring
  · rw [Real.cos_add]; ring

private lemma star_rotYMatrix (θ : ℝ) :
    star (rotYMatrix θ) = rotYMatrix (-θ) := by
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.star_apply, Complex.star_def, rotYMatrix_false_false, rotYMatrix_false_true,
      rotYMatrix_true_false, rotYMatrix_true_true, Complex.conj_ofReal, map_neg,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_neg]

private lemma pauliZ_mul_rotYMatrix_mul_pauliZ (θ : ℝ) :
    Cslib.Quantum.pauliZ * rotYMatrix θ * Cslib.Quantum.pauliZ = rotYMatrix (-θ) := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Cslib.Quantum.pauliZ_apply,
      rotYMatrix_false_false, rotYMatrix_false_true, rotYMatrix_true_false, rotYMatrix_true_true,
      Real.cos_neg, Real.sin_neg]

/-- Asymptotic sharpness of the factor `d` in Theorem 2 on genuine alternating unitary QSVT
circuits: with `P = Q = |0⟩⟨0|`, `φ_k = π/2`, `U = I`, and `U' = R_y(2θ)`, the exact QSVT error
equals `2 |sin(d θ / 2)|` while `‖U - U'‖ = 2 |sin(θ / 2)|`, whose ratio tends to `d` as
`θ → 0`. -/
theorem qsvt_error_amplification_asymptotically_sharp (d : ℕ) (hd : 1 ≤ d) (θ : ℝ) (hθ : 0 < θ)
    (hdθ : (d : ℝ) * θ ≤ Real.pi) :
    let P0 : Matrix Bool Bool ℂ := Matrix.diagonal (fun b : Bool ↦ if b then 0 else 1)
    let U : Matrix Bool Bool ℂ := 1
    let U' : Matrix Bool Bool ℂ := rotYMatrix θ
    let φ : Fin d → ℝ := fun _ ↦ Real.pi / 2
    IsStarProjection P0 ∧
    U ∈ Matrix.unitaryGroup Bool ℂ ∧
    U' ∈ Matrix.unitaryGroup Bool ℂ ∧
    2 * Real.sin ((d : ℝ) * θ / 2) ≤ ‖qsvtSequence P0 P0 U d φ - qsvtSequence P0 P0 U' d φ‖ ∧
    ‖U - U'‖ ≤ 2 * Real.sin (θ / 2) := by
  intro P0 U U' φ
  have hP0 : IsStarProjection P0 := by
    refine ⟨?_, ?_⟩
    · ext b c; cases b <;> cases c <;> simp [P0, Matrix.mul_apply]
    · ext b c; cases b <;> cases c <;> simp [P0]
  have hphase : projectorPhase P0 (Real.pi / 2) = Complex.I • Cslib.Quantum.pauliZ := by
    rw [projectorPhase_eq hP0]
    have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm, Complex.exp_pi_div_two_mul_I]
    have h2 : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
      rw [Complex.exp_neg, h1, Complex.inv_I]
    rw [h1, h2]
    ext b c
    cases b <;> cases c <;> simp [P0, Cslib.Quantum.pauliZ_apply]
  have heval : ∀ (n : ℕ) (α : ℝ),
      qsvtSequence P0 P0 (rotYMatrix α) n (fun _ ↦ Real.pi / 2) =
        (Complex.I ^ n) •
          (if Even n then rotYMatrix ((n : ℝ) * α)
           else Cslib.Quantum.pauliZ * rotYMatrix ((n : ℝ) * α)) := by
    intro n α
    induction n with
    | zero =>
        simp only [qsvtSequence_zero, pow_zero, one_smul, Even.zero, ↓reduceIte, Nat.cast_zero,
          zero_mul]
        ext b c
        cases b <;> cases c <;> simp
    | succ m ih =>
        have hstep :
            qsvtSequence P0 P0 (rotYMatrix α) (m + 1) (fun _ ↦ Real.pi / 2) =
              (if Even m then projectorPhase P0 (Real.pi / 2) * rotYMatrix α
               else projectorPhase P0 (Real.pi / 2) * star (rotYMatrix α)) *
                qsvtSequence P0 P0 (rotYMatrix α) m (fun _ ↦ Real.pi / 2) := by rfl
        rw [hstep, ih, hphase]
        by_cases hm : Even m
        · have hm1 : ¬ Even (m + 1) := by
            simpa [Nat.even_add_one] using hm
          simp only [hm, hm1, ↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul,
            Matrix.mul_assoc, rotYMatrix_add]
          rw [mul_comm (Complex.I ^ m), ← pow_succ']
          congr 3
          push_cast
          ring
        · have hm1 : Even (m + 1) := by
            simpa [Nat.even_add_one] using hm
          simp only [hm, hm1, ↓reduceIte, star_rotYMatrix, smul_mul_assoc, mul_smul_comm, smul_smul]
          have hZrot :
              Cslib.Quantum.pauliZ * rotYMatrix (-α) *
                (Cslib.Quantum.pauliZ * rotYMatrix ((m : ℝ) * α)) =
              rotYMatrix (((m + 1 : ℕ) : ℝ) * α) := by
            calc
              Cslib.Quantum.pauliZ * rotYMatrix (-α) *
                  (Cslib.Quantum.pauliZ * rotYMatrix ((m : ℝ) * α))
                = (Cslib.Quantum.pauliZ * rotYMatrix (-α) * Cslib.Quantum.pauliZ) *
                    rotYMatrix ((m : ℝ) * α) := by simp [Matrix.mul_assoc]
              _ = rotYMatrix (- -α) * rotYMatrix ((m : ℝ) * α) := by
                    rw [pauliZ_mul_rotYMatrix_mul_pauliZ]
              _ = rotYMatrix (α + (m : ℝ) * α) := by rw [neg_neg, rotYMatrix_add]
              _ = rotYMatrix (((m + 1 : ℕ) : ℝ) * α) := by
                    congr 1; push_cast; ring
          rw [hZrot, mul_comm (Complex.I ^ m), ← pow_succ']
  have hrot0 : rotYMatrix 0 = (1 : Matrix Bool Bool ℂ) := by
    ext b c; cases b <;> cases c <;> simp
  have hnorm_rot : ∀ α : ℝ, 0 ≤ α → α ≤ Real.pi →
      ‖(1 : Matrix Bool Bool ℂ) - rotYMatrix α‖ = 2 * Real.sin (α / 2) := by
    intro α hα0 hαpi
    have hmul :
        ((1 : Matrix Bool Bool ℂ) - rotYMatrix α)ᴴ * ((1 : Matrix Bool Bool ℂ) - rotYMatrix α) =
          ((2 * (1 - Real.cos α) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      ext b c
      cases b <;> cases c <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.smul_apply, rotYMatrix_false_false, rotYMatrix_false_true,
          rotYMatrix_true_false, rotYMatrix_true_true, Fintype.sum_bool,
          star_sub, Complex.star_def, Complex.conj_ofReal, map_neg, map_one, map_zero,
          smul_eq_mul, reduceCtorEq, ↓reduceIte]
      · norm_cast
        have := Real.cos_sq_add_sin_sq α
        linarith
      · ring
      · ring
      · norm_cast
        have := Real.cos_sq_add_sin_sq α
        linarith
    have hsq : ‖(1 : Matrix Bool Bool ℂ) - rotYMatrix α‖ *
        ‖(1 : Matrix Bool Bool ℂ) - rotYMatrix α‖ = 2 * (1 - Real.cos α) := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul, norm_smul, CStarRing.norm_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      linarith [Real.cos_le_one α]
    have hhalf : 2 * (1 - Real.cos α) = (2 * Real.sin (α / 2)) ^ 2 := by
      have hcos := Real.cos_two_mul' (α / 2)
      rw [show 2 * (α / 2) = α by ring] at hcos
      have hpy := Real.cos_sq_add_sin_sq (α / 2)
      linarith
    have hsin_nonneg : 0 ≤ 2 * Real.sin (α / 2) :=
      mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    nlinarith [norm_nonneg ((1 : Matrix Bool Bool ℂ) - rotYMatrix α)]
  refine ⟨hP0, Submonoid.one_mem _, rotYMatrix_mem_unitaryGroup θ, ?_, ?_⟩
  · have hqU : qsvtSequence P0 P0 U d φ =
        (Complex.I ^ d) • (if Even d then (1 : Matrix Bool Bool ℂ) else Cslib.Quantum.pauliZ) := by
      have h := heval d 0
      simpa [U, φ, hrot0] using h
    have hqU' : qsvtSequence P0 P0 U' d φ =
        (Complex.I ^ d) • (if Even d then rotYMatrix ((d : ℝ) * θ)
          else Cslib.Quantum.pauliZ * rotYMatrix ((d : ℝ) * θ)) := heval d θ
    rw [hqU, hqU', ← smul_sub, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have hnorm_eq :
        ‖(if Even d then (1 : Matrix Bool Bool ℂ) else Cslib.Quantum.pauliZ) -
          (if Even d then rotYMatrix ((d : ℝ) * θ)
            else Cslib.Quantum.pauliZ * rotYMatrix ((d : ℝ) * θ))‖ =
        ‖(1 : Matrix Bool Bool ℂ) - rotYMatrix ((d : ℝ) * θ)‖ := by
      split_ifs
      · rfl
      · rw [show Cslib.Quantum.pauliZ - Cslib.Quantum.pauliZ * rotYMatrix ((d : ℝ) * θ) =
            Cslib.Quantum.pauliZ * (1 - rotYMatrix ((d : ℝ) * θ)) by noncomm_ring]
        exact CStarRing.norm_mem_unitary_mul _ Cslib.Quantum.pauliZ_mem_unitaryGroup
    rw [hnorm_eq, hnorm_rot ((d : ℝ) * θ) (by positivity) hdθ]
  · have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hθpi : θ ≤ Real.pi := by nlinarith
    exact (hnorm_rot θ hθ.le hθpi).le

/-- Unconditional joint non-vacuity witness for Theorem 2 (`qsvt_error_amplification`,
`qsvt_total_error_bound`, and `qsvt_projected_total_error_bound`) on a nontrivial degree-3
alternating QSVT sequence with distinct non-identity unitaries `U ≠ U'` and non-trivial
projector `P = |0⟩⟨0|`. -/
theorem qsvt_nonvacuity_witness :
    ∃ (P U U' F : Matrix Bool Bool ℂ) (φ : Fin 3 → ℝ),
      IsStarProjection P ∧
      P ≠ 0 ∧ P ≠ 1 ∧
      U ∈ Matrix.unitaryGroup Bool ℂ ∧
      U' ∈ Matrix.unitaryGroup Bool ℂ ∧
      U ≠ U' ∧
      ‖F - qsvtSequence P P U 3 φ‖ ≤ (1 / 10 : ℝ) ∧
      ‖F - qsvtSequence P P U' 3 φ‖ ≤ (3 : ℝ) * ‖U - U'‖ + (1 / 10 : ℝ) := by
  let P0 : Matrix Bool Bool ℂ := Matrix.diagonal (fun b : Bool ↦ if b then 0 else 1)
  let U : Matrix Bool Bool ℂ := rotYMatrix (Real.pi / 6)
  let U' : Matrix Bool Bool ℂ := rotYMatrix (Real.pi / 4)
  let φ : Fin 3 → ℝ := ![Real.pi / 2, Real.pi / 3, Real.pi / 4]
  let F : Matrix Bool Bool ℂ := qsvtSequence P0 P0 U 3 φ
  have hP0 : IsStarProjection P0 := by
    refine ⟨?_, ?_⟩
    · ext b c; cases b <;> cases c <;> simp [P0, Matrix.mul_apply]
    · ext b c; cases b <;> cases c <;> simp [P0]
  have hP0_ne0 : P0 ≠ 0 := by
    intro h
    have := congr_fun (congr_fun h false) false
    simp [P0] at this
  have hP0_ne1 : P0 ≠ 1 := by
    intro h
    have := congr_fun (congr_fun h true) true
    simp [P0] at this
  have hU : U ∈ Matrix.unitaryGroup Bool ℂ := rotYMatrix_mem_unitaryGroup _
  have hU' : U' ∈ Matrix.unitaryGroup Bool ℂ := rotYMatrix_mem_unitaryGroup _
  have hne : U ≠ U' := by
    intro heq
    have h := congr_fun (congr_fun heq true) false
    simp only [U, U', rotYMatrix_true_false, Complex.ofReal_inj,
      Real.sin_pi_div_six, Real.sin_pi_div_four] at h
    have hsq : ((1 : ℝ) / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by rw [h]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  have hpoly : ‖F - qsvtSequence P0 P0 U 3 φ‖ ≤ (1 / 10 : ℝ) := by
    simp [F]
  exact ⟨P0, U, U', F, φ, hP0, hP0_ne0, hP0_ne1, hU, hU', hne, hpoly,
    qsvt_total_error_bound hP0 hP0 hU hU' 3 φ hpoly⟩

end QSVTWitnesses

end Papers.arxiv_2604_07448
