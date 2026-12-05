module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.MinimalSupport

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Clifford Reduction for LU-Equivalent Graph States

This module proves the Zeng–Chung–Cross–Chuang / Ji–Chen–Wei–Ying semi-Clifford reduction for
locally unitarily equivalent graph states and combines it with
`diagonal_equiv_to_graphState_xRot_zRot` to reduce any LU-equivalence between graph states to an
`X`/`Z` rotation normal form:

* `IsSemiClifford`: a single-qubit unitary of the form $e^{i\gamma} C_2 Z(\theta) C_1$ with
  $C_1, C_2 \in \mathrm{clifford1}$.
* `luEquiv_graphState_exists_semiClifford`: any LU-equivalence between two graph states is realized
  by a local semi-Clifford unitary.
* `luEquiv_graphState_to_xRot_zRot`: any LU-equivalence between graph states $|G_1\rangle$ and
  $|G_2\rangle$ yields LC-related graphs $G_1', G_2'$, a common independent set $S$ with identical
  incident edges, and angles $\alpha, \beta$ with
  $\big(\bigotimes_{u \in S} X(\alpha_u) \bigotimes_{v \notin S} Z(\beta_v)\big) |G_1'\rangle =
  |G_2'\rangle$.
-/

public section

noncomputable section

open Complex Matrix Finset
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2603_25219

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma val_one_zmod2 : (1 : ZMod 2).val = 1 := by decide

private lemma sum_zmod_two {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair zmod2_zero_ne_one]

/-! ### 1. Single-qubit semi-Clifford unitaries and Bloch-sphere orthogonality -/

/-- A single-qubit unitary `U` is *semi-Clifford* if it factors as
`phaseGate γ * (C₂ * zRot θ * C₁)` with `C₁, C₂ ∈ clifford1`. -/
def IsSemiClifford (U : Matrix.unitaryGroup (ZMod 2) ℂ) : Prop :=
  ∃ (C₁ C₂ : Matrix.unitaryGroup (ZMod 2) ℂ) (θ γ : ℝ),
    C₁ ∈ clifford1 ∧ C₂ ∈ clifford1 ∧ U = phaseGate γ * (C₂ * zRot θ * C₁)

/-- Every single-qubit Clifford gate is semi-Clifford. -/
theorem isSemiClifford_of_mem_clifford1 {U : Matrix.unitaryGroup (ZMod 2) ℂ}
    (hU : U ∈ clifford1) : IsSemiClifford U :=
  ⟨1, U, 0, 0, clifford1.one_mem, hU, by simp [phaseGate_zero, zRot_zero]⟩

private lemma eq_phaseGate_mul_zRot_of_comm_Z {W : Matrix.unitaryGroup (ZMod 2) ℂ}
    (hZ : (W : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 *
        (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = pauli1 0 1) :
    ∃ θ γ : ℝ, W = phaseGate γ * zRot θ := by
  have hWW : (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (W : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp W.2
  have hcommZ : (W : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 =
      pauli1 0 1 * (W : Matrix (ZMod 2) (ZMod 2) ℂ) := by
    have h := congrArg (· * (W : Matrix (ZMod 2) (ZMod 2) ℂ)) hZ
    simpa [Matrix.mul_assoc, hWW] using h
  have h01 : (W : Matrix (ZMod 2) (ZMod 2) ℂ) 0 1 = 0 := by
    have h := congrFun (congrFun hcommZ 0) 1
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two] at h
    simp only [pauli1_apply, ZMod.val_zero, val_one_zmod2, mul_zero, mul_one,
      pow_zero, pow_one, add_zero, zmod2_zero_ne_one, ↓reduceIte] at h
    linear_combination -h / 2
  have h10 : (W : Matrix (ZMod 2) (ZMod 2) ℂ) 1 0 = 0 := by
    have h := congrFun (congrFun hcommZ 1) 0
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two] at h
    simp only [pauli1_apply, ZMod.val_zero, val_one_zmod2, mul_zero, mul_one,
      pow_zero, pow_one, add_zero, zmod2_zero_ne_one.symm, ↓reduceIte] at h
    linear_combination h / 2
  set c₀ : ℂ := (W : Matrix (ZMod 2) (ZMod 2) ℂ) 0 0
  set c₁ : ℂ := (W : Matrix (ZMod 2) (ZMod 2) ℂ) 1 1
  have hnorm₀ : ‖c₀‖ = 1 := by
    have h00 := congrFun (congrFun hWW 0) 0
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.one_apply_eq] at h00
    simp only [Matrix.conjTranspose_apply, h10, star_zero, zero_mul, add_zero] at h00
    have hsq : ‖c₀‖ ^ 2 = 1 := by
      have hc : star c₀ * c₀ = (‖c₀‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have : (‖c₀‖ ^ 2 : ℂ) = (1 : ℝ) := by rw [← hc]; exact_mod_cast h00
      exact_mod_cast this
    nlinarith [norm_nonneg c₀]
  have hnorm₁ : ‖c₁‖ = 1 := by
    have h11 := congrFun (congrFun hWW 1) 1
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.one_apply_eq] at h11
    simp only [Matrix.conjTranspose_apply, h01, star_zero, zero_mul, zero_add] at h11
    have hsq : ‖c₁‖ ^ 2 = 1 := by
      have hc : star c₁ * c₁ = (‖c₁‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have : (‖c₁‖ ^ 2 : ℂ) = (1 : ℝ) := by rw [← hc]; exact_mod_cast h11
      exact_mod_cast this
    nlinarith [norm_nonneg c₁]
  refine ⟨Complex.arg c₁ - Complex.arg c₀, Complex.arg c₀, ?_⟩
  apply Subtype.ext; ext i j
  rw [Submonoid.coe_mul, coe_phaseGate, coe_zRot, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, smul_eq_mul, zRotMat_apply]
  have hexp₀ : Complex.exp (Complex.I * Complex.arg c₀) = c₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I c₀
    rw [hnorm₀, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
  have hexp₁ : Complex.exp (Complex.I * Complex.arg c₁) = c₁ := by
    have h := Complex.norm_mul_exp_arg_mul_I c₁
    rw [hnorm₁, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
  · simp [c₀, hexp₀]
  · simp [h01]
  · simp [h10]
  · simp only [↓reduceIte, zmod2_zero_ne_one.symm, ← Complex.exp_add]
    have harg : Complex.I * ↑(Complex.arg c₀) + Complex.I * ↑(Complex.arg c₁ - Complex.arg c₀) =
        Complex.I * ↑(Complex.arg c₁) := by push_cast; ring
    rw [harg, hexp₁]

private lemma exists_clifford1_conj_to_Z (x z : ZMod 2) (hne : (x, z) ≠ (0, 0)) (s : ZMod 2) :
    ∃ C ∈ clifford1,
      (C : Matrix (ZMod 2) (ZMod 2) ℂ) * (((-1 : ℂ) ^ s.val) • pauli1 x z) *
        (C : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = pauli1 0 1 := by
  have hX_conj_Z :
      (xRot Real.pi : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 *
        (xRot Real.pi : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = (-1 : ℂ) • pauli1 0 1 := by
    ext i j
    rw [xRot_pi_eq_pauli1, Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two,
      Matrix.mul_apply, sum_zmod_two, Matrix.smul_apply, smul_eq_mul, pauli1_conjTranspose]
    simp only [pauli1_apply]
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
      simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]
  have hbase : ∃ C₀ ∈ clifford1, ∃ t : ZMod 2,
      (C₀ : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
        (C₀ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = ((-1 : ℂ) ^ t.val) • pauli1 0 1 := by
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl
    · exact False.elim (hne rfl)
    · exact ⟨1, clifford1.one_mem, 0, by simp⟩
    · exact ⟨hadamard, hadamard_mem_clifford1, 0, by simpa using hadamard_conj_pauli1.1⟩
    · refine ⟨hadamard * zRot (Real.pi / 2),
        clifford1.mul_mem hadamard_mem_clifford1 zRot_pi_div_two_mem_clifford1, 1, ?_⟩
      rw [Submonoid.coe_mul, Matrix.conjTranspose_mul]
      have hassoc : (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ) *
          (zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 1 *
          ((zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
            (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
          (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ) *
            ((zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 1 *
              (zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
            (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by simp [Matrix.mul_assoc]
      rw [hassoc, sGate_conj_pauli1_Y, Matrix.mul_smul, Matrix.smul_mul, hadamard_conj_pauli1.1]
      simp [val_one_zmod2]
  obtain ⟨C₀, hC₀, t, hC₀_eq⟩ := hbase
  let P : Matrix.unitaryGroup (ZMod 2) ℂ := if s + t = 0 then 1 else xRot Real.pi
  have hP_mem : P ∈ clifford1 := by
    by_cases h : s + t = 0 <;> simp [P, h, clifford1.one_mem, xRot_pi_mem_clifford1]
  refine ⟨P * C₀, clifford1.mul_mem hP_mem hC₀, ?_⟩
  rw [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hassoc : (P : Matrix (ZMod 2) (ZMod 2) ℂ) * (C₀ : Matrix (ZMod 2) (ZMod 2) ℂ) *
      pauli1 x z *
      ((C₀ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (P : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
      (P : Matrix (ZMod 2) (ZMod 2) ℂ) *
        ((C₀ : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
          (C₀ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
        (P : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by simp [Matrix.mul_assoc]
  rw [hassoc, hC₀_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
  · simp [P]
  · simp [P, val_one_zmod2, hX_conj_Z]
  · simp [P, val_one_zmod2, hX_conj_Z]
  · simp [P, val_one_zmod2, zmod2_add_self]

private lemma isSemiClifford_of_conj_single_pauli {U : Matrix.unitaryGroup (ZMod 2) ℂ}
    {x z x' z' s : ZMod 2} (hne : (x, z) ≠ (0, 0)) (hne' : (x', z') ≠ (0, 0))
    (hconj : (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = ((-1 : ℂ) ^ s.val) • pauli1 x' z') :
    IsSemiClifford U := by
  obtain ⟨C₁, hC₁, hC₁_eq⟩ := exists_clifford1_conj_to_Z x z hne 0
  obtain ⟨C₂, hC₂, hC₂_eq⟩ := exists_clifford1_conj_to_Z x' z' hne' s
  simp only [ZMod.val_zero, pow_zero, one_smul] at hC₁_eq
  let W : Matrix.unitaryGroup (ZMod 2) ℂ := C₂ * U * C₁⁻¹
  have hW_Z : (W : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 *
      (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = pauli1 0 1 := by
    have hC₁_inv : (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 0 1 *
        (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ) = pauli1 x z := by
      have h1 : (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp C₁.2
      calc (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 0 1 *
              (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)
          = (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
              ((C₁ : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
                (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
              (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ) := by rw [hC₁_eq]
        _ = ((C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)) *
              pauli1 x z *
              ((C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)) := by
            simp [Matrix.mul_assoc]
        _ = pauli1 x z := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    have hinv : ((C₁⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) =
        (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := rfl
    simp only [W, Submonoid.coe_mul, Matrix.conjTranspose_mul, hinv,
      Matrix.conjTranspose_conjTranspose]
    calc (C₂ : Matrix (ZMod 2) (ZMod 2) ℂ) * (U : Matrix (ZMod 2) (ZMod 2) ℂ) *
            (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 0 1 *
            ((C₁ : Matrix (ZMod 2) (ZMod 2) ℂ) * ((U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
              (C₂ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ))
        = (C₂ : Matrix (ZMod 2) (ZMod 2) ℂ) *
            ((U : Matrix (ZMod 2) (ZMod 2) ℂ) *
              ((C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 0 1 *
                (C₁ : Matrix (ZMod 2) (ZMod 2) ℂ)) *
              (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
            (C₂ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by simp [Matrix.mul_assoc]
      _ = (C₂ : Matrix (ZMod 2) (ZMod 2) ℂ) *
            (((-1 : ℂ) ^ s.val) • pauli1 x' z') *
            (C₂ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by rw [hC₁_inv, hconj]
      _ = pauli1 0 1 := hC₂_eq
  obtain ⟨θ, γ, hW_eq⟩ := eq_phaseGate_mul_zRot_of_comm_Z hW_Z
  refine ⟨C₁, C₂⁻¹, θ, γ, hC₁, clifford1.inv_mem hC₂, ?_⟩
  have hU_eq : U = C₂⁻¹ * W * C₁ := by simp [W, mul_assoc]
  rw [hU_eq, hW_eq]
  apply Subtype.ext; ext i j
  simp [Submonoid.coe_mul, coe_phaseGate, Matrix.mul_assoc]

private lemma matrix_eq_sum_pauli1 (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    A = ((2 : ℂ)⁻¹) • ∑ x : ZMod 2, ∑ z : ZMod 2,
      Matrix.trace (A * pauli1 x z) • pauli1 x z := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    sum_zmod_two, Matrix.mul_apply, pauli1_apply]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
  · simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]; ring
  · simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]; ring_nf; rw [Complex.I_sq]; ring
  · simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]; ring_nf; rw [Complex.I_sq]; ring
  · simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]; ring

private lemma trace_conj_pauli1_im_zero (U : Matrix.unitaryGroup (ZMod 2) ℂ)
    (x₁ z₁ x₂ z₂ : ZMod 2) :
    (Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x₁ z₁ *
      (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 x₂ z₂)).im = 0 := by
  set M := (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x₁ z₁ *
      (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ
  have hM_herm : Mᴴ = M := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      pauli1_conjTranspose, Matrix.mul_assoc]
  have hconj : star (Matrix.trace (M * pauli1 x₂ z₂)) = Matrix.trace (M * pauli1 x₂ z₂) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauli1_conjTranspose, hM_herm,
      Matrix.trace_mul_comm]
  rw [Complex.star_def] at hconj
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

private lemma trace_conj_pauli1_eq_real (U : Matrix.unitaryGroup (ZMod 2) ℂ)
    (x₁ z₁ x₂ z₂ : ZMod 2) :
    ((2 : ℂ)⁻¹ * Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x₁ z₁ *
      (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 x₂ z₂)) =
    (((2 : ℂ)⁻¹ * Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x₁ z₁ *
      (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 x₂ z₂)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [trace_conj_pauli1_im_zero]

private lemma pauli1_bloch_decomp (U : Matrix.unitaryGroup (ZMod 2) ℂ)
    (q : Fin 3 → ZMod 2 × ZMod 2) (hq_ne : ∀ l, q l ≠ (0, 0)) (hq_inj : Function.Injective q)
    (x z : ZMod 2) (hne : (x, z) ≠ (0, 0)) :
    (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
      ∑ l : Fin 3,
        ((((2 : ℂ)⁻¹ * Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
          (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 (q l).1 (q l).2)).re : ℝ) : ℂ) •
          pauli1 (q l).1 (q l).2 := by
  set A := (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ
  have htr0 : Matrix.trace A = 0 := by
    have hUU : (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [show A = ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z) *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hUU, Matrix.one_mul, pauli1_trace_eq]
    have hnot : ¬ (x = 0 ∧ z = 0) := fun ⟨hx, hz⟩ ↦ hne (Prod.ext hx hz)
    simp [hnot]
  have himg : Finset.univ.image q = Finset.univ.filter fun t : ZMod 2 × ZMod 2 ↦ t ≠ (0, 0) := by
    refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
    · rcases Finset.mem_image.mp ht with ⟨l, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_ne l⟩
    · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
      decide
  conv_lhs => rw [matrix_eq_sum_pauli1 A]
  rw [Finset.smul_sum]
  have hpair :
      (∑ a : ZMod 2, (2 : ℂ)⁻¹ • ∑ b : ZMod 2, Matrix.trace (A * pauli1 a b) • pauli1 a b) =
      ∑ t : ZMod 2 × ZMod 2,
        ((2 : ℂ)⁻¹ * Matrix.trace (A * pauli1 t.1 t.2)) • pauli1 t.1 t.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_smul]
  rw [hpair, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : ZMod 2 × ZMod 2 ↦ t ≠ (0, 0))]
  have hzero_term :
      ∑ t ∈ Finset.univ.filter (fun t : ZMod 2 × ZMod 2 ↦ ¬ t ≠ (0, 0)),
        ((2 : ℂ)⁻¹ * Matrix.trace (A * pauli1 t.1 t.2)) • pauli1 t.1 t.2 = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht0 : t = (0, 0) := not_not.mp (Finset.mem_filter.mp ht).2
    subst ht0; simp [pauli1_zero_zero, htr0]
  rw [hzero_term, add_zero, ← himg, Finset.sum_image (fun i _ j _ h ↦ hq_inj h)]
  refine Finset.sum_congr rfl fun l _ ↦
    congrArg (· • pauli1 (q l).1 (q l).2) (trace_conj_pauli1_eq_real U x z (q l).1 (q l).2)

private lemma pauli1_bloch_row_norm_sq (U : Matrix.unitaryGroup (ZMod 2) ℂ)
    (q : Fin 3 → ZMod 2 × ZMod 2) (hq_ne : ∀ l, q l ≠ (0, 0)) (hq_inj : Function.Injective q)
    (x z : ZMod 2) (hne : (x, z) ≠ (0, 0)) :
    ∑ l : Fin 3,
      (((2 : ℂ)⁻¹ * Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 (q l).1 (q l).2)).re) ^ 2 = 1 := by
  let R : Fin 3 → ℝ := fun l ↦
    ((2 : ℂ)⁻¹ * Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
      (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 (q l).1 (q l).2)).re
  set A := (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ
  have hdec : A = ∑ l : Fin 3, (R l : ℂ) • pauli1 (q l).1 (q l).2 :=
    pauli1_bloch_decomp U q hq_ne hq_inj x z hne
  have hA_sq : A * A = 1 := by
    have hUU : (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    have hUU' : (U : Matrix (ZMod 2) (ZMod 2) ℂ) * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    calc A * A
        = (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
            ((U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U : Matrix (ZMod 2) (ZMod 2) ℂ)) *
            pauli1 x z * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by simp [A, Matrix.mul_assoc]
      _ = (U : Matrix (ZMod 2) (ZMod 2) ℂ) * (pauli1 x z * pauli1 x z) *
            (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by
          rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [pauli1_mul_self, Matrix.mul_one, hUU']
  have htr : Matrix.trace (A * A) = 2 := by
    rw [hA_sq, Matrix.trace_one]; simp [ZMod.card]
  have htr2 : Matrix.trace (A * A) = ∑ l : Fin 3, (2 : ℂ) * (R l : ℂ) ^ 2 := by
    conv_lhs => rw [hdec]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single l]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        pauli1_trace_mul]
      simp [sq]; ring
    · intro l' _ hne'
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        pauli1_trace_mul]
      have hdiff : ¬ ((q l).1 = (q l').1 ∧ (q l).2 = (q l').2) := fun ⟨h1, h2⟩ ↦
        hne' (hq_inj (Prod.ext h1 h2)).symm
      simp [hdiff]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [htr2] at htr
  have hC : ((∑ l : Fin 3, R l ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
    push_cast
    have h2 : (2 : ℂ) * ∑ l : Fin 3, (R l : ℂ) ^ 2 = 2 := by
      rw [Finset.mul_sum]; exact htr
    linear_combination h2 / 2
  exact_mod_cast hC

private lemma pauli1_bloch_col_norm_sq (U : Matrix.unitaryGroup (ZMod 2) ℂ)
    (p : Fin 3 → ZMod 2 × ZMod 2) (hp_ne : ∀ k, p k ≠ (0, 0)) (hp_inj : Function.Injective p)
    (x' z' : ZMod 2) (hne' : (x', z') ≠ (0, 0)) :
    ∑ k : Fin 3,
      (((2 : ℂ)⁻¹ * Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2 *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 x' z')).re) ^ 2 = 1 := by
  have h := pauli1_bloch_row_norm_sq U⁻¹ p hp_ne hp_inj x' z' hne'
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  have hinv : ((U⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) =
      (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := rfl
  rw [hinv, Matrix.conjTranspose_conjTranspose]
  have htr : Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2 *
      (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 x' z') =
      Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 x' z' *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2) := by
    calc Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2 *
            (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 x' z')
        = Matrix.trace (((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2) *
            ((U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 x' z')) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (((U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 x' z') *
            ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2)) :=
          Matrix.trace_mul_comm _ _
      _ = _ := by simp [Matrix.mul_assoc]
  rw [htr]

private lemma mem_clifford1_of_bloch_col_unit (U : Matrix.unitaryGroup (ZMod 2) ℂ)
    (p q : Fin 3 → ZMod 2 × ZMod 2)
    (hp_ne : ∀ k, p k ≠ (0, 0)) (hp_inj : Function.Injective p)
    (hq_ne : ∀ l, q l ≠ (0, 0)) (hq_inj : Function.Injective q)
    (hunit : ∀ l : Fin 3, ∃ k : Fin 3,
      |((2 : ℂ)⁻¹ * Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2 *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 (q l).1 (q l).2)).re| = 1) :
    U ∈ clifford1 := by
  let R : Fin 3 → Fin 3 → ℝ := fun k l ↦
    ((2 : ℂ)⁻¹ * Matrix.trace ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2 *
      (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 (q l).1 (q l).2)).re
  have hrow : ∀ k, ∑ l : Fin 3, (R k l) ^ 2 = 1 := fun k ↦
    pauli1_bloch_row_norm_sq U q hq_ne hq_inj (p k).1 (p k).2 (hp_ne k)
  choose σ hσ using hunit
  have hσR : ∀ l : Fin 3, |R (σ l) l| = 1 := hσ
  have hσ_row_zero : ∀ l l', l' ≠ l → R (σ l) l' = 0 := by
    intro l l' hne
    have hsum := hrow (σ l)
    have hsq1 : (R (σ l) l) ^ 2 = 1 := by rw [← sq_abs, hσR l]; norm_num
    have hle : (R (σ l) l) ^ 2 + (R (σ l) l') ^ 2 ≤ ∑ j : Fin 3, (R (σ l) j) ^ 2 := by
      have hpair : ({l, l'} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
      have hle' := Finset.sum_le_sum_of_subset_of_nonneg hpair
        (fun j _ _ ↦ sq_nonneg (R (σ l) j))
      rwa [Finset.sum_pair hne.symm] at hle'
    nlinarith [sq_nonneg (R (σ l) l')]
  have hσ_inj : Function.Injective σ := by
    intro l₁ l₂ heq
    by_contra hne
    have h0 := hσ_row_zero l₁ l₂ (Ne.symm hne)
    rw [heq] at h0
    have h1 := hσR l₂
    rw [h0, abs_zero] at h1
    norm_num at h1
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  let τ : Fin 3 ≃ Fin 3 := (Equiv.ofBijective σ hσ_bij).symm
  have hU_pauli : ∀ k : Fin 3, ∃ s : ZMod 2,
      (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2 *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        ((-1 : ℂ) ^ s.val) • pauli1 (q (τ k)).1 (q (τ k)).2 := by
    intro k
    have hσ_eq : σ (τ k) = k := Equiv.ofBijective_apply_symm_apply σ hσ_bij k
    have hdec : (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p k).1 (p k).2 *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = ∑ l : Fin 3, (R k l : ℂ) • pauli1 (q l).1 (q l).2 :=
      pauli1_bloch_decomp U q hq_ne hq_inj (p k).1 (p k).2 (hp_ne k)
    rw [Finset.sum_eq_single (τ k)] at hdec
    · have habs : |R k (τ k)| = 1 := by
        have h1 := hσR (τ k)
        rwa [hσ_eq] at h1
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with h1 | hm1
      · exact ⟨0, by simpa [h1] using hdec⟩
      · exact ⟨1, by simpa [hm1, val_one_zmod2] using hdec⟩
    · intro l _ hne
      have h0 : R k l = 0 := by rw [← hσ_eq]; exact hσ_row_zero (τ k) l hne
      simp [h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hp_surj : ∀ t : ZMod 2 × ZMod 2, t ≠ (0, 0) → ∃ k : Fin 3, p k = t := by
    have himg : Finset.univ.image p = Finset.univ.filter fun t : ZMod 2 × ZMod 2 ↦ t ≠ (0, 0) := by
      refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
      · rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_ne k⟩
      · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]; decide
    intro t ht
    have hmem : t ∈ Finset.univ.image p := by
      rw [himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  obtain ⟨kX, hkX⟩ := hp_surj (1, 0) (by decide)
  obtain ⟨kZ, hkZ⟩ := hp_surj (0, 1) (by decide)
  have hkXZ : kX ≠ kZ := fun h ↦ by
    rw [h, hkZ] at hkX
    exact (by decide : ((0 : ZMod 2), (1 : ZMod 2)) ≠ ((1 : ZMod 2), (0 : ZMod 2))) hkX
  obtain ⟨sX, hUX⟩ := hU_pauli kX
  obtain ⟨sZ, hUZ⟩ := hU_pauli kZ
  rw [hkX] at hUX
  rw [hkZ] at hUZ
  set a := (q (τ kX)).1
  set c := (q (τ kX)).2
  set b := (q (τ kZ)).1
  set d := (q (τ kZ)).2
  have hdet : a * d + b * c = 1 := by
    have hne1 : (a, c) ≠ (0, 0) := hq_ne (τ kX)
    have hne2 : (b, d) ≠ (0, 0) := hq_ne (τ kZ)
    have hne12 : (a, c) ≠ (b, d) := fun h ↦ hkXZ (τ.injective (hq_inj h))
    generalize a = a', b = b', c = c', d = d' at hne1 hne2 hne12 ⊢
    revert a' b' c' d' hne1 hne2 hne12; decide
  exact (mem_clifford1_iff_normalizes_pauli U).mpr
    ((normalizesPauli1_iff U).mpr ⟨a, b, c, d, sX, sZ, hdet, hUX, hUZ⟩)

/-! ### 2. Minimal-support semi-Clifford cases and LU-to-`X`/`Z` reduction -/

section SemiCliffordReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Case 1 (`|S(M)| = 2`): every qubit `v ∈ M` has a semi-Clifford unitary `U v`. -/
private lemma isSemiClifford_of_minSupp_card2 (G₁ G₂ : SimpleGraph V)
    (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) (φ : ℝ)
    (h : Complex.exp (Complex.I * φ) • tensorLin U (graphState G₁) = graphState G₂)
    (M : Finset V) (hcard2 : (localStabFinset G₁ M).card = 2)
    (hmin : ∀ M' ⊂ M, (localStabFinset G₁ M').card = 1)
    {v : V} (hv : v ∈ M) : IsSemiClifford (U v) := by
  have hcard2' : (localStabFinset G₂ M).card = 2 := by
    rw [← localStab_card_eq_of_luEquiv G₁ G₂ U φ h M, hcard2]
  have hmin' : ∀ M' ⊂ M, (localStabFinset G₂ M').card = 1 := fun M' hM' ↦ by
    rw [← localStab_card_eq_of_luEquiv G₁ G₂ U φ h M', hmin M' hM']
  have h1₁ : (1 : PauliOp V) ∈ localStabFinset G₁ M :=
    (mem_localStabFinset_iff G₁ M 1).mpr
      ⟨(graphStabilizerCode G₁).stabilizer.one_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have h1₂ : (1 : PauliOp V) ∈ localStabFinset G₂ M :=
    (mem_localStabFinset_iff G₂ M 1).mpr
      ⟨(graphStabilizerCode G₂).stabilizer.one_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  obtain ⟨P, hP_erase⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h1₁, hcard2])
  obtain ⟨Q, hQ_erase⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h1₂, hcard2'])
  have hP_in : P ∈ localStabFinset G₁ M :=
    Finset.mem_of_mem_erase (hP_erase ▸ Finset.mem_singleton_self P)
  have hP1 : P ≠ 1 := Finset.ne_of_mem_erase (hP_erase ▸ Finset.mem_singleton_self P)
  have hQ_in : Q ∈ localStabFinset G₂ M :=
    Finset.mem_of_mem_erase (hQ_erase ▸ Finset.mem_singleton_self Q)
  have hQ1 : Q ≠ 1 := Finset.ne_of_mem_erase (hQ_erase ▸ Finset.mem_singleton_self Q)
  have hset₁ : localStabFinset G₁ M = {1, P} := by
    rw [← Finset.insert_erase h1₁, hP_erase]
  have hset₂ : localStabFinset G₂ M = {1, Q} := by
    rw [← Finset.insert_erase h1₂, hQ_erase]
  have hρ := reducedDensity_tensorLin U φ h M
  rw [reducedDensity_graphState G₁ M, reducedDensity_graphState G₂ M, hset₁, hset₂,
    Finset.sum_pair hP1.symm, Finset.sum_pair hQ1.symm] at hρ
  let UM := tensorMatrix (fun u : M ↦ (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ))
  have hUM_unit : UM * UMᴴ = 1 := tensorMatrix_mul_conjTranspose_self (fun u : M ↦ U u.1)
  have hrestrict1 : restrictPauliMat M (1 : PauliOp V) = 1 := restrictPauliMat_one M
  rw [hrestrict1, Matrix.mul_smul, Matrix.smul_mul] at hρ
  have h2ne : ((2 : ℂ) ^ M.card)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
  have hsum_eq : UM * (1 + restrictPauliMat M P) * UMᴴ = 1 + restrictPauliMat M Q :=
    smul_right_injective _ h2ne hρ.symm
  have hconj_eq : UM * restrictPauliMat M P * UMᴴ = restrictPauliMat M Q := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUM_unit] at hsum_eq
    exact add_left_cancel hsum_eq
  have hUM_conj : UM * restrictPauliMat M P * UMᴴ =
      pauliHermPhase P • tensorMatrix (fun u : M ↦
        (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec u.1) (P.zVec u.1) *
          (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) := by
    rw [restrictPauliMat_eq, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hUM_H : UMᴴ = tensorMatrix fun u : M ↦ (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by
      ext x y
      rw [Matrix.conjTranspose_apply]
      change star (tensorMatrix (fun u : M ↦ (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) y x) = _
      rw [tensorMatrix_apply, tensorMatrix_apply, star_prod]
      rfl
    rw [hUM_H, tensorMatrix_mul, tensorMatrix_mul]
  rw [hUM_conj, restrictPauliMat_eq] at hconj_eq
  have hP_ne : ∀ u ∈ M, (P.xVec u, P.zVec u) ≠ (0, 0) := fun u hu h0 ↦
    hP1 (congrArg Subtype.val ((minimalSupport_structure G₁ M (by omega) hmin).1 u hu
      (a₁ := ⟨P, hP_in⟩) (a₂ := ⟨1, h1₁⟩) h0))
  have hQ_ne : ∀ u ∈ M, (Q.xVec u, Q.zVec u) ≠ (0, 0) := fun u hu h0 ↦
    hQ1 (congrArg Subtype.val ((minimalSupport_structure G₂ M (by omega) hmin').1 u hu
      (a₁ := ⟨Q, hQ_in⟩) (a₂ := ⟨1, h1₂⟩) h0))
  have hex_nz : ∀ u : M, ∃ i j : ZMod 2,
      ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec u.1) (P.zVec u.1) *
        (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) i j ≠ 0 := by
    intro u
    by_contra hall; push Not at hall
    have h0 : (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec u.1) (P.zVec u.1) *
        (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 0 := Matrix.ext hall
    have hUU : (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (U u.1).2
    have hP0 : pauli1 (P.xVec u.1) (P.zVec u.1) = 0 := by
      calc pauli1 (P.xVec u.1) (P.zVec u.1)
          = ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *
              pauli1 (P.xVec u.1) (P.zVec u.1) *
              ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) := by
            rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
              ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec u.1) (P.zVec u.1) *
                (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
              (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have h1 := pauli1_mul_self (P.xVec u.1) (P.zVec u.1)
    rw [hP0, Matrix.zero_mul] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  choose a₀ b₀ hnz using hex_nz
  let vM : M := ⟨v, hv⟩
  set cP : ℂ := pauliHermPhase P *
    ∏ u ∈ Finset.univ.erase vM,
      ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec u.1) (P.zVec u.1) *
        (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) (a₀ u) (b₀ u)
  set cQ : ℂ := pauliHermPhase Q *
    ∏ u ∈ Finset.univ.erase vM, pauli1 (Q.xVec u.1) (Q.zVec u.1) (a₀ u) (b₀ u)
  have hcP_ne : cP ≠ 0 := by
    have hph : pauliHermPhase P ≠ 0 := by
      rcases pauliHermPhase_mem_pm_one_of_mem_graphStab G₁
          ((mem_localStabFinset_iff G₁ M P).mp hP_in).1 with h1 | hm1
      · rw [h1]; exact one_ne_zero
      · rw [hm1]; exact neg_ne_zero.mpr one_ne_zero
    exact mul_ne_zero hph (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hnz u)
  have hprop :
      (U v : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec v) (P.zVec v) *
        (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = (cQ / cP) • pauli1 (Q.xVec v) (Q.zVec v) := by
    ext i j
    let a : M → ZMod 2 := Function.update a₀ vM i
    let b : M → ZMod 2 := Function.update b₀ vM j
    have h := congrFun (congrFun hconj_eq a) b
    simp only [Matrix.smul_apply, smul_eq_mul, tensorMatrix_apply] at h
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vM),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vM)] at h
    have hupd1 : ∀ u ∈ Finset.univ.erase vM,
        ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec u.1) (P.zVec u.1) *
          (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) (a u) (b u) =
        ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec u.1) (P.zVec u.1) *
          (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) (a₀ u) (b₀ u) := fun u hu ↦ by
      have hne := Finset.ne_of_mem_erase hu
      simp [a, b, Function.update_of_ne hne]
    have hupd2 : ∀ u ∈ Finset.univ.erase vM,
        pauli1 (Q.xVec u.1) (Q.zVec u.1) (a u) (b u) =
        pauli1 (Q.xVec u.1) (Q.zVec u.1) (a₀ u) (b₀ u) := fun u hu ↦ by
      have hne := Finset.ne_of_mem_erase hu
      simp [a, b, Function.update_of_ne hne]
    rw [Finset.prod_congr rfl hupd1, Finset.prod_congr rfl hupd2] at h
    simp only [a, b, Function.update_self] at h
    have h' : cP * ((U v : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec v) (P.zVec v) *
        (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) i j = cQ * pauli1 (Q.xVec v) (Q.zVec v) i j := by
      simp only [cP, cQ, vM]; linear_combination h
    rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hcP_ne]
    linear_combination h'
  have hsq : (cQ / cP) ^ 2 = 1 := by
    have hA2 : ((U v : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec v) (P.zVec v) *
        (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
        ((U v : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec v) (P.zVec v) *
          (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) = 1 := by
      have hUU : (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U v : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (U v).2
      have hUU' : (U v : Matrix (ZMod 2) (ZMod 2) ℂ) * (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (U v).2
      calc _ = (U v : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec v) (P.zVec v) *
              ((U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) *
              pauli1 (P.xVec v) (P.zVec v) * (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by
            simp [Matrix.mul_assoc]
        _ = (U v : Matrix (ZMod 2) (ZMod 2) ℂ) * (pauli1 (P.xVec v) (P.zVec v) *
              pauli1 (P.xVec v) (P.zVec v)) * (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by
            rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [pauli1_mul_self, Matrix.mul_one, hUU']
    rw [hprop, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli1_mul_self] at hA2
    have h00 := congrFun (congrFun hA2 0) 0
    simpa [sq] using h00
  have hfac : (cQ / cP - 1) * (cQ / cP + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | hm1
  · have hc : cQ / cP = 1 := sub_eq_zero.mp h1
    rw [hc] at hprop
    exact isSemiClifford_of_conj_single_pauli (s := 0) (hP_ne v hv) (hQ_ne v hv)
      (by simpa using hprop)
  · have hc : cQ / cP = -1 := eq_neg_of_add_eq_zero_left hm1
    rw [hc] at hprop
    exact isSemiClifford_of_conj_single_pauli (s := 1) (hP_ne v hv) (hQ_ne v hv)
      (by simpa [val_one_zmod2] using hprop)

/-- Case 2 (`|S(M)| = 4` and `4 ≤ |M|`): every qubit `v ∈ M` has `U v ∈ clifford1`. -/
private lemma mem_clifford1_of_minSupp_card4_ge4 (G₁ G₂ : SimpleGraph V)
    (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) (φ : ℝ)
    (h : Complex.exp (Complex.I * φ) • tensorLin U (graphState G₁) = graphState G₂)
    (M : Finset V) (hcard4 : (localStabFinset G₁ M).card = 4)
    (hmin : ∀ M' ⊂ M, (localStabFinset G₁ M').card = 1) (hM4 : 4 ≤ M.card)
    {v : V} (hv : v ∈ M) : U v ∈ clifford1 := by
  have hcard4' : (localStabFinset G₂ M).card = 4 := by
    rw [← localStab_card_eq_of_luEquiv G₁ G₂ U φ h M, hcard4]
  have hmin' : ∀ M' ⊂ M, (localStabFinset G₂ M').card = 1 := fun M' hM' ↦ by
    rw [← localStab_card_eq_of_luEquiv G₁ G₂ U φ h M', hmin M' hM']
  have h1₁ : (1 : PauliOp V) ∈ localStabFinset G₁ M :=
    (mem_localStabFinset_iff G₁ M 1).mpr
      ⟨(graphStabilizerCode G₁).stabilizer.one_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have h1₂ : (1 : PauliOp V) ∈ localStabFinset G₂ M :=
    (mem_localStabFinset_iff G₂ M 1).mpr
      ⟨(graphStabilizerCode G₂).stabilizer.one_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have h3₁ : ((localStabFinset G₁ M).erase 1).card = 3 := by
    rw [Finset.card_erase_of_mem h1₁, hcard4]
  have h3₂ : ((localStabFinset G₂ M).erase 1).card = 3 := by
    rw [Finset.card_erase_of_mem h1₂, hcard4']
  let eP : Fin 3 ≃ ((localStabFinset G₁ M).erase 1) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h3₁)).symm
  let eQ : Fin 3 ≃ ((localStabFinset G₂ M).erase 1) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h3₂)).symm
  let P : Fin 3 → PauliOp V := fun k ↦ (eP k).1
  let Q : Fin 3 → PauliOp V := fun l ↦ (eQ l).1
  have hP_in : ∀ k, P k ∈ localStabFinset G₁ M := fun k ↦ Finset.mem_of_mem_erase (eP k).2
  have hP_ne1 : ∀ k, P k ≠ 1 := fun k ↦ Finset.ne_of_mem_erase (eP k).2
  have hP_inj : Function.Injective P := fun k₁ k₂ h ↦ eP.injective (Subtype.ext h)
  have hQ_in : ∀ l, Q l ∈ localStabFinset G₂ M := fun l ↦ Finset.mem_of_mem_erase (eQ l).2
  have hQ_ne1 : ∀ l, Q l ≠ 1 := fun l ↦ Finset.ne_of_mem_erase (eQ l).2
  have hQ_inj : Function.Injective Q := fun l₁ l₂ h ↦ eQ.injective (Subtype.ext h)
  let UM := tensorMatrix (fun u : M ↦ (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ))
  have hUM_unit : UM * UMᴴ = 1 := tensorMatrix_mul_conjTranspose_self (fun u : M ↦ U u.1)
  have hρ := reducedDensity_tensorLin U φ h M
  rw [reducedDensity_graphState G₁ M, reducedDensity_graphState G₂ M,
    Matrix.mul_smul, Matrix.smul_mul] at hρ
  have h2ne : ((2 : ℂ) ^ M.card)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
  have hsum_all := smul_right_injective _ h2ne hρ.symm
  have hsplit₁ : ∑ x ∈ localStabFinset G₁ M, restrictPauliMat M x =
      1 + ∑ k : Fin 3, restrictPauliMat M (P k) := by
    rw [← Finset.add_sum_erase _ _ h1₁]
    congr 1
    · exact restrictPauliMat_one M
    · rw [← Finset.sum_coe_sort ((localStabFinset G₁ M).erase 1), ← Equiv.sum_comp eP]
  have hsplit₂ : ∑ x ∈ localStabFinset G₂ M, restrictPauliMat M x =
      1 + ∑ l : Fin 3, restrictPauliMat M (Q l) := by
    rw [← Finset.add_sum_erase _ _ h1₂]
    congr 1
    · exact restrictPauliMat_one M
    · rw [← Finset.sum_coe_sort ((localStabFinset G₂ M).erase 1), ← Equiv.sum_comp eQ]
  rw [hsplit₁, hsplit₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUM_unit] at hsum_all
  have hsum_eq : ∑ k : Fin 3, UM * restrictPauliMat M (P k) * UMᴴ =
      ∑ l : Fin 3, restrictPauliMat M (Q l) := by
    have h1 := add_left_cancel hsum_all
    rwa [Finset.mul_sum, Finset.sum_mul] at h1
  let p : M → Fin 3 → ZMod 2 × ZMod 2 := fun u k ↦ ((P k).xVec u.1, (P k).zVec u.1)
  let q : M → Fin 3 → ZMod 2 × ZMod 2 := fun u l ↦ ((Q l).xVec u.1, (Q l).zVec u.1)
  have hp_ne : ∀ (u : M) k, p u k ≠ (0, 0) := fun u k h0 ↦
    hP_ne1 k (Subtype.mk.inj ((minimalSupport_structure G₁ M (by omega) hmin).1 u.1 u.2
      (a₁ := ⟨P k, hP_in k⟩) (a₂ := ⟨1, h1₁⟩) h0))
  have hp_inj : ∀ u : M, Function.Injective (p u) := fun u k₁ k₂ h ↦
    hP_inj (Subtype.mk.inj ((minimalSupport_structure G₁ M (by omega) hmin).1 u.1 u.2
      (a₁ := ⟨P k₁, hP_in k₁⟩) (a₂ := ⟨P k₂, hP_in k₂⟩) h))
  have hq_ne : ∀ (u : M) l, q u l ≠ (0, 0) := fun u l h0 ↦
    hQ_ne1 l (Subtype.mk.inj ((minimalSupport_structure G₂ M (by omega) hmin').1 u.1 u.2
      (a₁ := ⟨Q l, hQ_in l⟩) (a₂ := ⟨1, h1₂⟩) h0))
  have hq_inj : ∀ u : M, Function.Injective (q u) := fun u l₁ l₂ h ↦
    hQ_inj (Subtype.mk.inj ((minimalSupport_structure G₂ M (by omega) hmin').1 u.1 u.2
      (a₁ := ⟨Q l₁, hQ_in l₁⟩) (a₂ := ⟨Q l₂, hQ_in l₂⟩) h))
  let R : M → Fin 3 → Fin 3 → ℝ := fun u k l ↦
    ((2 : ℂ)⁻¹ * Matrix.trace ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) *
      pauli1 (p u k).1 (p u k).2 * (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
      pauli1 (q u l).1 (q u l).2)).re
  have hcol_norm : ∀ (u : M) l, ∑ k : Fin 3, (R u k l) ^ 2 = 1 := fun u l ↦
    pauli1_bloch_col_norm_sq (U u.1) (p u) (hp_ne u) (hp_inj u) (q u l).1 (q u l).2 (hq_ne u l)
  have hR_le1 : ∀ (u : M) k l, |R u k l| ≤ 1 := fun u k l ↦ by
    have hsq : (R u k l) ^ 2 ≤ 1 := by
      have h1 := Finset.single_le_sum (f := fun k' ↦ (R u k' l) ^ 2)
        (fun k' _ ↦ sq_nonneg _) (Finset.mem_univ k)
      linarith [hcol_norm u l]
    exact (sq_le_one_iff_abs_le_one _).mp hsq
  have htrace_id : ∀ l : Fin 3,
      ∑ k : Fin 3, (pauliHermPhase (P k) * pauliHermPhase (Q l)) *
        ∏ u : M, (R u k l : ℂ) = 1 := by
    intro l
    have htr := congrArg (fun X ↦ Matrix.trace (X * restrictPauliMat M (Q l))) hsum_eq
    rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum] at htr
    have hrhs : ∑ l' : Fin 3, Matrix.trace (restrictPauliMat M (Q l') * restrictPauliMat M (Q l)) =
        (2 : ℂ) ^ M.card := by
      rw [Finset.sum_eq_single l]
      · rw [trace_restrictPauliMat_mul G₂ M (hQ_in l) (hQ_in l), ite_eq_left rfl]
      · intro l' _ hne
        rw [trace_restrictPauliMat_mul G₂ M (hQ_in l') (hQ_in l),
          ite_eq_right (fun h ↦ hne (hQ_inj h))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hrhs] at htr
    have hlhs : ∀ k : Fin 3,
        Matrix.trace ((UM * restrictPauliMat M (P k) * UMᴴ) * restrictPauliMat M (Q l)) =
        (2 : ℂ) ^ M.card * ((pauliHermPhase (P k) * pauliHermPhase (Q l)) *
          ∏ u : M, (R u k l : ℂ)) := fun k ↦ by
      have hUM_H : UMᴴ = tensorMatrix fun u : M ↦ (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by
        ext x y
        rw [Matrix.conjTranspose_apply]
        change star (tensorMatrix (fun u : M ↦ (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) y x) = _
        rw [tensorMatrix_apply, tensorMatrix_apply, star_prod]; rfl
      simp only [restrictPauliMat_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.trace_smul, hUM_H, UM, tensorMatrix_mul]
      have htr_prod :
          Matrix.trace (tensorMatrix fun u : M ↦
            (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p u k).1 (p u k).2 *
              (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 (q u l).1 (q u l).2) =
          ∏ u : M, Matrix.trace ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) *
            pauli1 (p u k).1 (p u k).2 * (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
            pauli1 (q u l).1 (q u l).2) := by
        simp only [Matrix.trace, Matrix.diag, tensorMatrix_apply]
        exact (Fintype.prod_sum (fun (u : M) (b : ZMod 2) ↦
          ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (p u k).1 (p u k).2 *
            (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * pauli1 (q u l).1 (q u l).2) b b)).symm
      rw [htr_prod, smul_eq_mul]
      have hfac : ∀ u : M,
          Matrix.trace ((U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) *
            pauli1 (p u k).1 (p u k).2 * (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
            pauli1 (q u l).1 (q u l).2) = 2 * (R u k l : ℂ) := fun u ↦ by
        have hre := trace_conj_pauli1_eq_real (U u.1) (p u k).1 (p u k).2 (q u l).1 (q u l).2
        change (2 : ℂ)⁻¹ * _ = (R u k l : ℂ) at hre
        linear_combination 2 * hre
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      ring
    simp_rw [hlhs, ← Finset.mul_sum] at htr
    have h2ne' : (2 : ℂ) ^ M.card ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ h2ne' (by simpa using htr)
  let vM : M := ⟨v, hv⟩
  have hcard_er : (Finset.univ.erase vM : Finset M).card ≥ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ vM), Finset.card_univ, Fintype.card_coe]; omega
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase vM : Finset M).card)
  have hcard_er2 : ((Finset.univ.erase vM).erase u₁ : Finset M).card ≥ 1 := by
    rw [Finset.card_erase_of_mem hu₁]; omega
  obtain ⟨u₂, hu₂⟩ :=
    Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase vM).erase u₁ : Finset M).card)
  have hv_ne₁ : vM ≠ u₁ := (Finset.ne_of_mem_erase hu₁).symm
  have hv_ne₂ : vM ≠ u₂ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₂)).symm
  have hu₁_ne₂ : u₁ ≠ u₂ := (Finset.ne_of_mem_erase hu₂).symm
  refine mem_clifford1_of_bloch_col_unit (U v) (p vM) (q vM) (hp_ne vM) (hp_inj vM)
    (hq_ne vM) (hq_inj vM) (fun l ↦ ?_)
  set m := max |R vM 0 l| (max |R vM 1 l| |R vM 2 l|)
  have hm_ge : ∀ k : Fin 3, |R vM k l| ≤ m := fun k ↦ by
    fin_cases k
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hm_le1 : m ≤ 1 := max_le (hR_le1 vM 0 l) (max_le (hR_le1 vM 1 l) (hR_le1 vM 2 l))
  have h1_le_m : 1 ≤ m := by
    have hnorm1 : (1 : ℝ) = ‖(∑ k : Fin 3, (pauliHermPhase (P k) * pauliHermPhase (Q l)) *
        ∏ u : M, (R u k l : ℂ))‖ := by rw [htrace_id l]; simp
    have htri : ‖∑ k : Fin 3, (pauliHermPhase (P k) * pauliHermPhase (Q l)) *
        ∏ u : M, (R u k l : ℂ)‖ ≤
        ∑ k : Fin 3, ∏ u : M, |R u k l| := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_mul]
      have hP1' : ‖pauliHermPhase (P k)‖ = 1 := by
        rcases pauliHermPhase_mem_pm_one_of_mem_graphStab G₁
            ((mem_localStabFinset_iff G₁ M (P k)).mp (hP_in k)).1 with h1 | hm1
        · rw [h1]; simp
        · rw [hm1]; simp
      have hQ1' : ‖pauliHermPhase (Q l)‖ = 1 := by
        rcases pauliHermPhase_mem_pm_one_of_mem_graphStab G₂
            ((mem_localStabFinset_iff G₂ M (Q l)).mp (hQ_in l)).1 with h1 | hm1
        · rw [h1]; simp
        · rw [hm1]; simp
      rw [hP1', hQ1', mul_one, one_mul, norm_prod]
      exact le_of_eq (Finset.prod_congr rfl fun u _ ↦ by simp [Complex.norm_real])
    have hprod_le : ∀ k : Fin 3, ∏ u : M, |R u k l| ≤ |R vM k l| * |R u₁ k l| * |R u₂ k l| := by
      intro k
      let T : Finset M := {vM, u₁, u₂}
      have hsub : T ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hsub]
      have hrest_le : ∏ u ∈ Finset.univ \ T, |R u k l| ≤ 1 := by
        induction (Finset.univ \ T) using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has]
          have hnn : 0 ≤ ∏ u ∈ s, |R u k l| := Finset.prod_nonneg fun u _ ↦ abs_nonneg _
          nlinarith [abs_nonneg (R a k l), hR_le1 a k l]
      have hT_eq : ∏ u ∈ T, |R u k l| = |R vM k l| * |R u₁ k l| * |R u₂ k l| := by
        have hv_not : vM ∉ ({u₁, u₂} : Finset M) := by simp [hv_ne₁, hv_ne₂]
        simp only [T]
        rw [Finset.prod_insert hv_not, Finset.prod_pair hu₁_ne₂, mul_assoc]
      rw [hT_eq]
      have hnonneg : 0 ≤ |R vM k l| * |R u₁ k l| * |R u₂ k l| := by positivity
      nlinarith
    have hamgm : ∀ k : Fin 3, |R vM k l| * |R u₁ k l| * |R u₂ k l| ≤
        m * (((R u₁ k l) ^ 2 + (R u₂ k l) ^ 2) / 2) := fun k ↦ by
      have h1 : |R u₁ k l| * |R u₂ k l| ≤ ((R u₁ k l) ^ 2 + (R u₂ k l) ^ 2) / 2 := by
        have hsq : 0 ≤ (|R u₁ k l| - |R u₂ k l|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (R u₁ k l), sq_abs (R u₂ k l)]
      have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (hm_ge 0)
      have hk_le := hm_ge k
      have hnn : 0 ≤ |R u₁ k l| * |R u₂ k l| := by positivity
      calc |R vM k l| * |R u₁ k l| * |R u₂ k l|
          = |R vM k l| * (|R u₁ k l| * |R u₂ k l|) := mul_assoc _ _ _
        _ ≤ m * (|R u₁ k l| * |R u₂ k l|) := mul_le_mul_of_nonneg_right hk_le hnn
        _ ≤ m * (((R u₁ k l) ^ 2 + (R u₂ k l) ^ 2) / 2) := mul_le_mul_of_nonneg_left h1 hm0
    have hsum_amgm : ∑ k : Fin 3, m * (((R u₁ k l) ^ 2 + (R u₂ k l) ^ 2) / 2) = m := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hcol_norm u₁ l,
        hcol_norm u₂ l]
      ring
    calc (1 : ℝ) ≤ ∑ k : Fin 3, ∏ u : M, |R u k l| := by linarith
      _ ≤ ∑ k : Fin 3, |R vM k l| * |R u₁ k l| * |R u₂ k l| :=
          Finset.sum_le_sum fun k _ ↦ hprod_le k
      _ ≤ ∑ k : Fin 3, m * (((R u₁ k l) ^ 2 + (R u₂ k l) ^ 2) / 2) :=
          Finset.sum_le_sum fun k _ ↦ hamgm k
      _ = m := hsum_amgm
  have hm_eq1 : m = 1 := le_antisymm hm_le1 h1_le_m
  rcases max_choice |R vM 0 l| (max |R vM 1 l| |R vM 2 l|) with h0 | h12
  · exact ⟨0, by rw [← h0]; exact hm_eq1⟩
  · rcases max_choice |R vM 1 l| |R vM 2 l| with h1 | h2
    · exact ⟨1, by rw [← h1, ← h12]; exact hm_eq1⟩
    · exact ⟨2, by rw [← h2, ← h12]; exact hm_eq1⟩

/-- **Zeng–Chung–Cross–Chuang / Ji–Chen–Wei–Ying semi-Clifford theorem**:
if two graph states are LU-equivalent, then there exists a local *semi-Clifford* unitary
mapping `graphState G₁` to `graphState G₂` up to global phase. -/
theorem luEquiv_graphState_exists_semiClifford (G₁ G₂ : SimpleGraph V)
    (hLU : LUEquiv (graphState G₁) (graphState G₂)) :
    ∃ (φ : ℝ) (U : V → Matrix.unitaryGroup (ZMod 2) ℂ),
      (∀ v : V, IsSemiClifford (U v)) ∧
      Complex.exp (Complex.I * φ) • tensorLin U (graphState G₁) = graphState G₂ := by
  classical
  obtain ⟨φ, U, hU⟩ := (luEquiv_iff _ _).mp hLU
  let K₂Set : Finset V := Finset.univ.filter fun v ↦
    ∃ w : V, G₁.Adj v w ∧ (∀ u, G₁.Adj v u → u = w) ∧ (∀ u, G₁.Adj w u → u = v)
  have hK₂_same_adj : ∀ v ∈ K₂Set, ∀ u : V, G₁.Adj v u ↔ G₂.Adj v u := by
    intro v hv u
    simp only [K₂Set, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨w, hvw, hNv, hNw⟩ := hv
    have hne : v ≠ w := G₁.ne_of_adj hvw
    have h1 := (isolatedK2_iff_minSupp_card2_4 G₁ hne).mpr ⟨hvw, hNv, hNw⟩
    have h2 : (localStabFinset G₂ {v, w}).card = 4 ∧
        (localStabFinset G₂ {v}).card = 1 ∧ (localStabFinset G₂ {w}).card = 1 := by
      rw [← localStab_card_eq_of_luEquiv G₁ G₂ U φ hU {v, w},
        ← localStab_card_eq_of_luEquiv G₁ G₂ U φ hU {v},
        ← localStab_card_eq_of_luEquiv G₁ G₂ U φ hU {w}]
      exact h1
    obtain ⟨hvw₂, hNv₂, _⟩ := (isolatedK2_iff_minSupp_card2_4 G₂ hne).mp h2
    exact ⟨fun h ↦ hNv u h ▸ hvw₂, fun h ↦ hNv₂ u h ▸ hvw⟩
  have hK₂_no_cross : ∀ (G : SimpleGraph V), (∀ v ∈ K₂Set, ∀ u : V, G.Adj v u ↔ G₁.Adj v u) →
      ∀ v ∈ K₂Set, ∀ u ∉ K₂Set, ¬ G.Adj v u := by
    intro G hsame v hv u hu hadj
    rw [hsame v hv u] at hadj
    simp only [K₂Set, Finset.mem_filter, Finset.mem_univ, true_and] at hv hu
    obtain ⟨w, hvw, hNv, hNw⟩ := hv
    have huw : u = w := hNv u hadj
    subst huw
    exact hu ⟨v, hvw.symm, hNw, hNv⟩
  let phaseIn (G : SimpleGraph V) (a : K₂Set → ZMod 2) : ℂ :=
    ∏ e ∈ G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, w ∈ K₂Set),
      if ∀ w ∈ e, joinBits K₂Set a 0 w = 1 then (-1 : ℂ) else 1
  let phaseOut (G : SimpleGraph V) (b : (K₂Setᶜ : Finset V) → ZMod 2) : ℂ :=
    ∏ e ∈ G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, w ∉ K₂Set),
      if ∀ w ∈ e, joinBits K₂Set 0 b w = 1 then (-1 : ℂ) else 1
  have hphase_split : ∀ (G : SimpleGraph V),
      (∀ v ∈ K₂Set, ∀ u : V, G.Adj v u ↔ G₁.Adj v u) →
      ∀ (a : K₂Set → ZMod 2) (b : (K₂Setᶜ : Finset V) → ZMod 2),
        graphPhase G (joinBits K₂Set a b) = phaseIn G a * phaseOut G b := by
    intro G hsame a b
    rw [graphPhase_eq]
    have hdisj : Disjoint
        (G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ K₂Set)
        (G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∉ K₂Set) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ x y =>
        exact (Finset.mem_filter.mp h2).2 x (Sym2.mem_mk_left x y)
          ((Finset.mem_filter.mp h1).2 x (Sym2.mem_mk_left x y))
    have hunion :
        (G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ K₂Set) ∪
          (G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∉ K₂Set) = G.edgeFinset := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro he
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
          by_cases hx : x ∈ K₂Set
          · have hy : y ∈ K₂Set := by
              by_contra hy; exact hK₂_no_cross G hsame x hx y hy hxy
            exact Or.inl ⟨he, fun w hw ↦ by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
          · have hy : y ∉ K₂Set := fun hy ↦ hK₂_no_cross G hsame y hy x hx hxy.symm
            exact Or.inr ⟨he, fun w hw ↦ by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      have hall := (Finset.mem_filter.mp he).2
      have hiff : (∀ w ∈ e, joinBits K₂Set a b w = 1) ↔ (∀ w ∈ e, joinBits K₂Set a 0 w = 1) :=
        forall₂_congr fun w hw ↦ by
          rw [joinBits_of_mem K₂Set a b (hall w hw), joinBits_of_mem K₂Set a 0 (hall w hw)]
      simp [hiff]
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      have hall := (Finset.mem_filter.mp he).2
      have hiff : (∀ w ∈ e, joinBits K₂Set a b w = 1) ↔ (∀ w ∈ e, joinBits K₂Set 0 b w = 1) :=
        forall₂_congr fun w hw ↦ by
          rw [joinBits_of_notMem K₂Set a b (hall w hw), joinBits_of_notMem K₂Set 0 b (hall w hw)]
      simp [hiff]
  have hphaseIn_eq : phaseIn G₂ = phaseIn G₁ := by
    ext a; simp only [phaseIn]
    congr 1; ext e; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨hxy, hall⟩
        exact ⟨(hK₂_same_adj x (hall x (Sym2.mem_mk_left x y)) y).mpr hxy, hall⟩
      · rintro ⟨hxy, hall⟩
        exact ⟨(hK₂_same_adj x (hall x (Sym2.mem_mk_left x y)) y).mp hxy, hall⟩
  let vIn : (K₂Set → ZMod 2) → ℂ := fun a ↦
    ∑ x : K₂Set → ZMod 2,
      (∏ u : K₂Set, (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) (a u) (x u)) * phaseIn G₁ x
  let vOut : ((K₂Setᶜ : Finset V) → ZMod 2) → ℂ := fun b ↦
    ∑ z : (K₂Setᶜ : Finset V) → ZMod 2,
      (∏ u : (K₂Setᶜ : Finset V), (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) (b u) (z u)) *
        phaseOut G₁ z
  have hfactor : ∀ (a : K₂Set → ZMod 2) (b : (K₂Setᶜ : Finset V) → ZMod 2),
      Complex.exp (Complex.I * φ) * (vIn a * vOut b) = phaseIn G₁ a * phaseOut G₂ b := by
    intro a b
    have hnorm_ne : ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))))
    have hpt := congrFun (congrArg WithLp.ofLp hU) (joinBits K₂Set a b)
    rw [PiLp.smul_apply, smul_eq_mul, tensorLin_ofLp, graphState_ofLp_eq_graphPhase,
      hphase_split G₂ (fun v hv u ↦ (hK₂_same_adj v hv u).symm) a b, hphaseIn_eq] at hpt
    have hsum :
        (∑ x : V → ZMod 2,
          (∏ q : V, (U q : Matrix (ZMod 2) (ZMod 2) ℂ) (joinBits K₂Set a b q) (x q)) *
            (graphState G₁).ofLp x) =
        ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) * (vIn a * vOut b) := by
      rw [← Equiv.sum_comp (splitEquiv K₂Set), Fintype.sum_prod_type]
      simp only [vIn, vOut, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [splitEquiv_apply]
      dsimp only
      rw [graphState_ofLp_eq_graphPhase, hphase_split G₁ (fun _ _ _ ↦ Iff.rfl) x z,
        ← Finset.prod_mul_prod_compl K₂Set, ← Finset.prod_coe_sort K₂Set,
        ← Finset.prod_coe_sort K₂Setᶜ]
      have hp1 : (∏ u : K₂Set, (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)
          (joinBits K₂Set a b u.1) (joinBits K₂Set x z u.1)) =
          ∏ u : K₂Set, (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) (a u) (x u) :=
        Finset.prod_congr rfl fun u _ ↦ by
          rw [joinBits_of_mem K₂Set a b u.2, joinBits_of_mem K₂Set x z u.2]
      have hp2 : (∏ u : (K₂Setᶜ : Finset V), (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)
          (joinBits K₂Set a b u.1) (joinBits K₂Set x z u.1)) =
          ∏ u : (K₂Setᶜ : Finset V), (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) (b u) (z u) :=
        Finset.prod_congr rfl fun u _ ↦ by
          have hu : u.1 ∉ K₂Set := Finset.mem_compl.mp u.2
          rw [joinBits_of_notMem K₂Set a b hu, joinBits_of_notMem K₂Set x z hu]
      rw [hp1, hp2]; ring
    rw [hsum] at hpt
    exact mul_left_cancel₀ hnorm_ne (by linear_combination hpt)
  have hphaseIn0 : phaseIn G₁ 0 = 1 := by
    refine Finset.prod_eq_one fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∈ K₂Set := (Finset.mem_filter.mp he).2 x (Sym2.mem_mk_left x y)
      have h0 : joinBits K₂Set 0 0 x = 0 := by rw [joinBits_of_mem K₂Set 0 0 hx]; rfl
      rw [ite_eq_right (fun h ↦ zmod2_zero_ne_one (h0.symm.trans (h x (Sym2.mem_mk_left x y))))]
  have hphaseOut0 : phaseOut G₂ 0 = 1 := by
    refine Finset.prod_eq_one fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∉ K₂Set := (Finset.mem_filter.mp he).2 x (Sym2.mem_mk_left x y)
      have h0 : joinBits K₂Set 0 0 x = 0 := by rw [joinBits_of_notMem K₂Set 0 0 hx]; rfl
      rw [ite_eq_right (fun h ↦ zmod2_zero_ne_one (h0.symm.trans (h x (Sym2.mem_mk_left x y))))]
  have h00 := hfactor 0 0
  rw [hphaseIn0, hphaseOut0, mul_one] at h00
  have hvOut0_ne : vOut 0 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, mul_zero] at h00; exact zero_ne_one h00
  have hvIn_eq : ∀ a, vIn a = vIn 0 * phaseIn G₁ a := fun a ↦ by
    have ha := hfactor a 0
    rw [hphaseOut0, mul_one] at ha
    have hmul : Complex.exp (Complex.I * φ) * vOut 0 ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) hvOut0_ne
    refine mul_left_cancel₀ hmul ?_
    calc Complex.exp (Complex.I * φ) * vOut 0 * vIn a
        = Complex.exp (Complex.I * φ) * (vIn a * vOut 0) := by ring
      _ = phaseIn G₁ a := ha
      _ = (Complex.exp (Complex.I * φ) * (vIn 0 * vOut 0)) * phaseIn G₁ a := by rw [h00, one_mul]
      _ = Complex.exp (Complex.I * φ) * vOut 0 * (vIn 0 * phaseIn G₁ a) := by ring
  have hnorm_vIn0 : ‖vIn 0‖ = 1 := by
    let UIn := tensorMatrix (fun u : K₂Set ↦ (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ))
    have hUIn : UInᴴ * UIn = 1 := tensorMatrix_conjTranspose_mul_self (fun u : K₂Set ↦ U u.1)
    have hsum_norm : ∑ a : K₂Set → ZMod 2, conj (vIn a) * vIn a =
        ∑ x : K₂Set → ZMod 2, conj (phaseIn G₁ x) * phaseIn G₁ x := by
      have hvIn_vec : ∀ a, vIn a = (UIn *ᵥ phaseIn G₁) a := fun a ↦ by
        simp only [vIn, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change (∏ u : K₂Set, _) * _ =
          tensorMatrix (fun u : K₂Set ↦ (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) a x * _
        rw [tensorMatrix_apply]
      simp_rw [hvIn_vec, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      have hmid :
          (∑ y : K₂Set → ZMod 2, ∑ a : K₂Set → ZMod 2,
            conj (UIn a x) * conj (phaseIn G₁ x) * (UIn a y * phaseIn G₁ y)) =
          ∑ y : K₂Set → ZMod 2,
            (if x = y then 1 else 0) * (conj (phaseIn G₁ x) * phaseIn G₁ y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have h1 := congrFun (congrFun hUIn x) y
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Complex.star_def] at h1
        rw [← h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hmid, Finset.sum_eq_single x]
      · simp
      · intro y _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hpm1 : ∀ x : K₂Set → ZMod 2, conj (phaseIn G₁ x) * phaseIn G₁ x = 1 := fun x ↦ by
      have hterm : ∀ e ∈ G₁.edgeFinset.filter (fun e ↦ ∀ w ∈ e, w ∈ K₂Set),
          conj (if ∀ w ∈ e, joinBits K₂Set x 0 w = 1 then (-1 : ℂ) else 1) *
            (if ∀ w ∈ e, joinBits K₂Set x 0 w = 1 then (-1 : ℂ) else 1) = 1 := fun e _ ↦ by
        split_ifs <;> simp
      simp only [phaseIn, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one hterm
    have hlhs_rw : ∑ a : K₂Set → ZMod 2, conj (vIn a) * vIn a =
        ∑ a : K₂Set → ZMod 2, conj (vIn 0) * conj (phaseIn G₁ a) * (vIn 0 * phaseIn G₁ a) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hvIn_eq a, map_mul]
    rw [hlhs_rw] at hsum_norm
    have hlhs : ∑ a : K₂Set → ZMod 2, conj (vIn 0) * conj (phaseIn G₁ a) * (vIn 0 * phaseIn G₁ a) =
        (conj (vIn 0) * vIn 0) * (2 : ℂ) ^ K₂Set.card := by
      have h1 : ∀ a : K₂Set → ZMod 2,
          conj (vIn 0) * conj (phaseIn G₁ a) * (vIn 0 * phaseIn G₁ a) = conj (vIn 0) * vIn 0 :=
        fun a ↦ by linear_combination (conj (vIn 0) * vIn 0) * hpm1 a
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, ZMod.card, nsmul_eq_mul, mul_comm]; push_cast; rfl
    have hrhs :
        ∑ x : K₂Set → ZMod 2, conj (phaseIn G₁ x) * phaseIn G₁ x = (2 : ℂ) ^ K₂Set.card := by
      simp_rw [hpm1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, ZMod.card, nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [hlhs, hrhs] at hsum_norm
    have h2ne : (2 : ℂ) ^ K₂Set.card ≠ 0 := pow_ne_zero _ (by norm_num)
    have h1 : conj (vIn 0) * vIn 0 = 1 := mul_right_cancel₀ h2ne (by simpa using hsum_norm)
    have hsq : ‖vIn 0‖ ^ 2 = 1 := by
      have hc : conj (vIn 0) * vIn 0 = (‖vIn 0‖ ^ 2 : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have : (‖vIn 0‖ ^ 2 : ℂ) = (1 : ℝ) := by rw [← hc]; exact_mod_cast h1
      exact_mod_cast this
    nlinarith [norm_nonneg (vIn 0)]
  let U' : V → Matrix.unitaryGroup (ZMod 2) ℂ := fun v ↦ if v ∈ K₂Set then 1 else U v
  let φ' : ℝ := φ + Complex.arg (vIn 0)
  have hexp_vIn0 : Complex.exp (Complex.I * Complex.arg (vIn 0)) = vIn 0 := by
    have h := Complex.norm_mul_exp_arg_mul_I (vIn 0)
    rw [hnorm_vIn0, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
  refine ⟨φ', U', fun v ↦ ?_, ?_⟩
  · by_cases hv : v ∈ K₂Set
    · simp only [U', hv, ↓reduceIte]
      exact isSemiClifford_of_mem_clifford1 clifford1.one_mem
    · simp only [U', hv, ↓reduceIte]
      obtain ⟨M, hvM, hgt1, hmin⟩ := exists_minimalSupport_mem G₁ v
      rcases (minimalSupport_structure G₁ M hgt1 hmin).2 with h2 | ⟨h4, hMeven⟩
      · exact isSemiClifford_of_minSupp_card2 G₁ G₂ U φ hU M h2 hmin hvM
      · have hM_ne0 : M.card ≠ 0 := Finset.card_ne_zero.mpr ⟨v, hvM⟩
        have hM_ne2 : M.card ≠ 2 := by
          intro h2
          obtain ⟨u, w, huw, hMuw⟩ := Finset.card_eq_two.mp h2
          subst hMuw
          have hu1 : (localStabFinset G₁ {u}).card = 1 := hmin {u} (by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨by simp, fun h ↦ huw ?_⟩
            have hw : w ∈ ({u} : Finset V) :=
              h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
            exact (Finset.mem_singleton.mp hw).symm)
          have hw1 : (localStabFinset G₁ {w}).card = 1 := hmin {w} (by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨by simp, fun h ↦ huw ?_⟩
            have hu' : u ∈ ({w} : Finset V) := h.symm ▸ Finset.mem_insert_self u {w}
            exact Finset.mem_singleton.mp hu')
          obtain ⟨hadj, hNu, hNw⟩ := (isolatedK2_iff_minSupp_card2_4 G₁ huw).mp ⟨h4, hu1, hw1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvM
          rcases hvM with rfl | rfl
          · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hadj, hNu, hNw⟩)
          · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hadj.symm, hNw, hNu⟩)
        rcases hMeven with ⟨k, hk⟩
        have hM4 : 4 ≤ M.card := by omega
        exact isSemiClifford_of_mem_clifford1
          (mem_clifford1_of_minSupp_card4_ge4 G₁ G₂ U φ hU M h4 hmin hM4 hvM)
  · ext x
    obtain ⟨⟨a, b⟩, rfl⟩ := (splitEquiv K₂Set).surjective x
    rw [splitEquiv_apply]
    dsimp only
    rw [PiLp.smul_apply, smul_eq_mul, tensorLin_ofLp, graphState_ofLp_eq_graphPhase,
      hphase_split G₂ (fun v hv u ↦ (hK₂_same_adj v hv u).symm) a b, hphaseIn_eq]
    have hsum' :
        (∑ y : V → ZMod 2,
          (∏ q : V, (U' q : Matrix (ZMod 2) (ZMod 2) ℂ) (joinBits K₂Set a b q) (y q)) *
            (graphState G₁).ofLp y) =
        ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) * (phaseIn G₁ a * vOut b) := by
      rw [← Equiv.sum_comp (splitEquiv K₂Set), Fintype.sum_prod_type]
      simp only [vOut, Finset.mul_sum]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [splitEquiv_apply]
        dsimp only
        rw [graphState_ofLp_eq_graphPhase, hphase_split G₁ (fun _ _ _ ↦ Iff.rfl) a z,
          ← Finset.prod_mul_prod_compl K₂Set, ← Finset.prod_coe_sort K₂Set,
          ← Finset.prod_coe_sort K₂Setᶜ]
        have hp1 : (∏ u : K₂Set, (U' u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)
            (joinBits K₂Set a b u.1) (joinBits K₂Set a z u.1)) = 1 :=
          Finset.prod_eq_one fun u _ ↦ by
            rw [joinBits_of_mem K₂Set a b u.2, joinBits_of_mem K₂Set a z u.2]
            simp [U', u.2]
        have hp2 : (∏ u : (K₂Setᶜ : Finset V), (U' u.1 : Matrix (ZMod 2) (ZMod 2) ℂ)
            (joinBits K₂Set a b u.1) (joinBits K₂Set a z u.1)) =
            ∏ u : (K₂Setᶜ : Finset V), (U u.1 : Matrix (ZMod 2) (ZMod 2) ℂ) (b u) (z u) :=
          Finset.prod_congr rfl fun u _ ↦ by
            have hu : u.1 ∉ K₂Set := Finset.mem_compl.mp u.2
            rw [joinBits_of_notMem K₂Set a b hu, joinBits_of_notMem K₂Set a z hu]
            simp [U', hu]
        rw [hp1, hp2, one_mul]; ring
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        obtain ⟨u, hu⟩ := Function.ne_iff.mp ha'
        have h0 : (∏ q : V, (U' q : Matrix (ZMod 2) (ZMod 2) ℂ) (joinBits K₂Set a b q)
            (joinBits K₂Set a' z q)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ u.1) (by
            rw [joinBits_of_mem K₂Set a b u.2, joinBits_of_mem K₂Set a' z u.2]
            simp [U', u.2, Ne.symm hu])
        rw [splitEquiv_apply]
        dsimp only
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum']
    have hphi' : Complex.exp (Complex.I * φ') = Complex.exp (Complex.I * φ) * vIn 0 := by
      simp only [φ', Complex.ofReal_add, mul_add, Complex.exp_add, hexp_vIn0]
    rw [hphi']
    have hfac := hfactor 0 b
    rw [hphaseIn0, one_mul] at hfac
    calc Complex.exp (Complex.I * ↑φ) * vIn 0 *
          (((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) * (phaseIn G₁ a * vOut b))
        = ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) *
          (phaseIn G₁ a * (Complex.exp (Complex.I * ↑φ) * (vIn 0 * vOut b))) := by ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) * (phaseIn G₁ a * phaseOut G₂ b) := by
          rw [hfac]

/-- **Graph-state `X`/`Z`-rotation normal form for LU-equivalent graph states**:
if two graph states `graphState G₁` and `graphState G₂` are LU-equivalent, then there exist
LC-related graphs `G₁'` (`LCRelated G₁ G₁'`) and `G₂'` (`LCRelated G₂' G₂`), a common independent
set `S : Finset V` with identical incident edges in `G₁'` and `G₂'`, and angles `α, β : V → ℝ`
such that
`tensorLin (fun v ↦ if v ∈ S then xRot (α v) else zRot (β v)) (graphState G₁') = graphState G₂'`. -/
theorem luEquiv_graphState_to_xRot_zRot (G₁ G₂ : SimpleGraph V)
    (hLU : LUEquiv (graphState G₁) (graphState G₂)) :
    ∃ (G₁' G₂' : SimpleGraph V) (S : Finset V) (α β : V → ℝ),
      LCRelated G₁ G₁' ∧
      LCRelated G₂' G₂ ∧
      G₁'.IsIndepSet (S : Set V) ∧
      G₂'.IsIndepSet (S : Set V) ∧
      (∀ u ∈ S, ∀ v : V, G₁'.Adj u v ↔ G₂'.Adj u v) ∧
      tensorLin (fun v ↦ if v ∈ S then xRot (α v) else zRot (β v)) (graphState G₁') =
        graphState G₂' := by
  obtain ⟨φ, U, hsemi, hU⟩ := luEquiv_graphState_exists_semiClifford G₁ G₂ hLU
  choose C₁ C₂ θ γ hC₁ hC₂ hU_fac using hsemi
  let ψ₁ : QubitHilbert V := tensorLin C₁ (graphState G₁)
  let ψ₂ : QubitHilbert V := tensorLin (fun v ↦ (C₂ v)⁻¹) (graphState G₂)
  have hlc₁ : LCEquiv (graphState G₁) ψ₁ := (lcEquiv_iff _ _).mpr ⟨0, C₁, hC₁, by simp [ψ₁]⟩
  have hlc₂ : LCEquiv (graphState G₂) ψ₂ :=
    (lcEquiv_iff _ _).mpr ⟨0, fun v ↦ (C₂ v)⁻¹, fun v ↦ clifford1.inv_mem (hC₂ v), by simp [ψ₂]⟩
  have hst₁ : IsStabilizerState ψ₁ :=
    isStabilizerState_of_lcEquiv (isStabilizerState_graphState G₁) hlc₁
  have hst₂ : IsStabilizerState ψ₂ :=
    isStabilizerState_of_lcEquiv (isStabilizerState_graphState G₂) hlc₂
  have hdiag : Complex.exp (Complex.I * ((φ + ∑ v : V, γ v : ℝ) : ℂ)) •
      tensorLin (fun v ↦ zRot (θ v)) ψ₁ = ψ₂ := by
    have hU_vec : ∀ (W : V → Matrix.unitaryGroup (ZMod 2) ℂ) (v : QubitHilbert V),
        (tensorLin W v).ofLp =
          (tensorMatrix fun q ↦ (W q : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ v.ofLp := fun W v ↦
      funext fun y ↦ by
        rw [tensorLin_ofLp]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [tensorMatrix_apply]
    have hcomp_inv := LinearMap.congr_fun
      (tensorLin_comp (fun v ↦ (C₂ v)⁻¹) U) (graphState G₁)
    rw [LinearMap.comp_apply] at hcomp_inv
    have hψ₂_eq : ψ₂ = Complex.exp (Complex.I * φ) •
        tensorLin (fun v ↦ (C₂ v)⁻¹ * U v) (graphState G₁) := by
      simp only [ψ₂, ← hU, map_smul, hcomp_inv]
    have hprod : (fun v ↦ (C₂ v)⁻¹ * U v) = fun v ↦ phaseGate (γ v) * (zRot (θ v) * C₁ v) := by
      funext v
      rw [hU_fac v]
      apply Subtype.ext
      have hC₂_mat : (((C₂ v)⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) *
          (C₂ v : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 := by
        simp
      simp only [Submonoid.coe_mul, coe_phaseGate, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (((C₂ v)⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) :
          Matrix (ZMod 2) (ZMod 2) ℂ) (C₂ v : Matrix (ZMod 2) (ZMod 2) ℂ),
        hC₂_mat, Matrix.one_mul]
    rw [hprod] at hψ₂_eq
    have hmat_smul :
        tensorMatrix (fun v ↦ ((phaseGate (γ v) * (zRot (θ v) * C₁ v) :
          Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ)) =
        Complex.exp (Complex.I * ∑ v : V, γ v) •
          tensorMatrix (fun v ↦ ((zRot (θ v) * C₁ v : Matrix.unitaryGroup (ZMod 2) ℂ) :
            Matrix (ZMod 2) (ZMod 2) ℂ)) := by
      have hfac : ∀ v : V,
          ((phaseGate (γ v) * (zRot (θ v) * C₁ v) : Matrix.unitaryGroup (ZMod 2) ℂ) :
            Matrix (ZMod 2) (ZMod 2) ℂ) =
          Complex.exp (Complex.I * γ v) •
            ((zRot (θ v) * C₁ v : Matrix.unitaryGroup (ZMod 2) ℂ) :
              Matrix (ZMod 2) (ZMod 2) ℂ) := fun v ↦ by
        simp [Submonoid.coe_mul, coe_phaseGate]
      rw [show (fun v ↦ ((phaseGate (γ v) * (zRot (θ v) * C₁ v) :
          Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ)) = _ from funext hfac,
        tensorMatrix_smul_fun]
      congr 1; rw [← Complex.exp_sum, ← Finset.mul_sum]; push_cast; rfl
    have hcomp_z := LinearMap.congr_fun (tensorLin_comp (fun v ↦ zRot (θ v)) C₁) (graphState G₁)
    rw [LinearMap.comp_apply] at hcomp_z
    rw [hψ₂_eq]
    ext y
    change (Complex.exp (Complex.I * ((φ + ∑ v : V, γ v : ℝ) : ℂ)) •
      tensorLin (fun v ↦ zRot (θ v)) (tensorLin C₁ (graphState G₁))).ofLp y = _
    rw [hcomp_z, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      congrFun (hU_vec (fun v ↦ zRot (θ v) * C₁ v) (graphState G₁)) y,
      congrFun (hU_vec (fun v ↦ phaseGate (γ v) * (zRot (θ v) * C₁ v)) (graphState G₁)) y,
      hmat_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  obtain ⟨G₁', G₂', S, α, β, hlc₁', hlc₂', hInd₁, hInd₂, hAdj, hEq⟩ :=
    diagonal_equiv_to_graphState_xRot_zRot hst₁ hst₂ (φ + ∑ v : V, γ v) θ hdiag
  have hLC1 : LCRelated G₁ G₁' :=
    (lcEquiv_graphState_iff_lcRelated G₁ G₁').mp (hlc₁.trans hlc₁')
  have hLC2 : LCRelated G₂' G₂ :=
    (lcEquiv_graphState_iff_lcRelated G₂' G₂).mp ((hlc₂.trans hlc₂').symm)
  exact ⟨G₁', G₂', S, α, β, hLC1, hLC2, hInd₁, hInd₂, hAdj, hEq⟩

end SemiCliffordReduction

end Papers.arxiv_2603_25219

end
