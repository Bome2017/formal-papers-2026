module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Brearley and T. L. Howarth,
   "Linear combination of unitaries with exponential convergence", arXiv:2601.18024v1,
   https://arxiv.org/abs/2601.18024v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2601_18024.Decomposition

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quantum Block Encodings and the Fourier-LCU Circuit

This module formalizes Section 3 and the block-encoding aspects of Section 5 of
`arXiv:2601.18024v1` (*Linear combination of unitaries with exponential convergence* by
P. Brearley and T. L. Howarth):

- Definition 1 (`def:block_encoding`, `main.tex:148-152`): `IsBlockEncoding`, defining an
  `(α, n_a, ε)`-block-encoding of an `n`-qubit operator `A` by an `(n_a + n)`-qubit unitary `U`
  acting on `Cslib.Quantum.Qubits (n_a + n)` via the ancilla isometry `|0⟩^{⊗ n_a} ⊗ I`.
- Unitary subnormalization lower bound `‖A‖₂ - ε ≤ α` (`main.tex:276`).
- Preparation columns `V_{i,0}` and `W_{i,0}` (Eqs. (11)–(12), `eq:V_definition`,
  `eq:W_definition`) and existence of unitary completions `V, W` via orthonormal basis extension.
- Controlled-unitary `SELECT` and LCU circuit unitary `(Wᴴ ⊗ I) SELECT (V ⊗ I)`, exact LCU block
  extraction and statevector map (Eq. (13), `eq:lcu_map`), and postselection success probability
  `1 / (α Q)²` (`main.tex:272`).
- Main Fourier-LCU block-encoding theorems combining the `4m`-term Fourier-LCU decomposition
  (Eqs. (9)–(10)) with the subnormalization formula (Eq. (14), `eq:alpha`).
-/

public section

namespace Papers.arxiv_2601_18024

open scoped Matrix Matrix.Norms.L2Operator Kronecker

section BlockEncodingDefinition

/-- The all-zero computational basis state `0^{⊗ n_a}` on `n_a` ancilla qubits. -/
def zeroAnc (n_a : ℕ) : Fin n_a → Bool :=
  fun _ ↦ false

/-- Canonical splitting equivalence `(Fin (n_a + n) → Bool) ≃ (Fin n_a → Bool) × (Fin n → Bool)`
separating the `n_a` ancilla qubits from the `n` main-register qubits. -/
def ancSplitEquiv (n_a n : ℕ) :
    (Fin (n_a + n) → Bool) ≃ (Fin n_a → Bool) × (Fin n → Bool) where
  toFun b := (fun i ↦ b (Fin.castAdd n i), fun j ↦ b (Fin.natAdd n_a j))
  invFun p := Fin.append p.1 p.2
  left_inv b := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j
  right_inv p := by
    ext i
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 i

/-- The isometric embedding `|0⟩^{⊗ n_a} ⊗ I_n` mapping `n`-qubit states into `(n_a + n)`-qubit
states with the `n_a` ancilla qubits initialized in `|0⟩^{⊗ n_a}`. -/
def isometryZero (n_a n : ℕ) : Matrix (Fin (n_a + n) → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun z y ↦ if z = (ancSplitEquiv n_a n).symm (zeroAnc n_a, y) then 1 else 0

/-- `isometryZero` is an isometry: `(|0⟩^{⊗ n_a} ⊗ I)ᴴ (|0⟩^{⊗ n_a} ⊗ I) = I`. -/
theorem isometryZero_conjTranspose_mul_self (n_a n : ℕ) :
    (isometryZero n_a n)ᴴ * isometryZero n_a n = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isometryZero, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ((ancSplitEquiv n_a n).symm (zeroAnc n_a, x))]
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hne : (ancSplitEquiv n_a n).symm (zeroAnc n_a, x) ≠
          (ancSplitEquiv n_a n).symm (zeroAnc n_a, y) := by
        intro h
        exact hxy (congrArg Prod.snd ((ancSplitEquiv n_a n).symm.injective h))
      simp [hne, hxy]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The L2 operator norm of `isometryZero n_a n` is at most `1`. -/
theorem l2_opNorm_isometryZero_le (n_a n : ℕ) : ‖isometryZero n_a n‖ ≤ 1 := by
  have hsq : ‖isometryZero n_a n‖ * ‖isometryZero n_a n‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, isometryZero_conjTranspose_mul_self]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (isometryZero n_a n)]

/-- Action of `isometryZero n_a n` on computational basis kets:
`(|0⟩^{⊗ n_a} ⊗ I) |y⟩ = |0^{⊗ n_a} y⟩`. -/
theorem isometryZero_mulVec_ket (n_a n : ℕ) (y : Fin n → Bool) :
    isometryZero n_a n *ᵥ (Cslib.Quantum.ket y).ofLp =
      (Cslib.Quantum.ket ((ancSplitEquiv n_a n).symm (zeroAnc n_a, y))).ofLp := by
  funext z
  simp only [Matrix.mulVec, dotProduct, isometryZero, Matrix.of_apply, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro w _ hw
    simp [hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entrywise formula for the ancilla-`0` projected block
`(⟨0|^{⊗ n_a} ⊗ I) M (|0⟩^{⊗ n_a} ⊗ I)`. -/
theorem conjTranspose_isometryZero_mul_mul_isometryZero_apply (n_a n : ℕ)
    (M : Matrix (Fin (n_a + n) → Bool) (Fin (n_a + n) → Bool) ℂ) (x y : Fin n → Bool) :
    ((isometryZero n_a n)ᴴ * M * isometryZero n_a n) x y =
      M ((ancSplitEquiv n_a n).symm (zeroAnc n_a, x))
        ((ancSplitEquiv n_a n).symm (zeroAnc n_a, y)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isometryZero, Matrix.of_apply]
  rw [Finset.sum_eq_single ((ancSplitEquiv n_a n).symm (zeroAnc n_a, y))]
  · rw [Finset.sum_eq_single ((ancSplitEquiv n_a n).symm (zeroAnc n_a, x))]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Definition 1 (Block encoding)** (`def:block_encoding`, `main.tex:148-152`):
an `(n_a + n)`-qubit unitary `U` is an `(α, n_a, ε)`-block-encoding of an `n`-qubit operator `A`
if `0 < α`, `0 ≤ ε`, and
`‖A - α (⟨0|^{⊗ n_a} ⊗ I) U (|0⟩^{⊗ n_a} ⊗ I)‖₂ ≤ ε`. -/
def IsBlockEncoding {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (α : ℝ) (n_a : ℕ) (ε : ℝ)
    (U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ) : Prop :=
  0 < α ∧ 0 ≤ ε ∧
    ‖A - (α : ℂ) • ((isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n)‖ ≤ ε

/-- Positivity of the subnormalization `α` of a block encoding. -/
theorem IsBlockEncoding.pos_alpha {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {α ε : ℝ} {n_a : ℕ} {U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ}
    (h : IsBlockEncoding A α n_a ε U) : 0 < α := h.1

/-- Non-negativity of the error budget `ε` of a block encoding. -/
theorem IsBlockEncoding.nonneg_eps {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {α ε : ℝ} {n_a : ℕ} {U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ}
    (h : IsBlockEncoding A α n_a ε U) : 0 ≤ ε := h.2.1

/-- Operator-norm error bound of a block encoding. -/
theorem IsBlockEncoding.error_le {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {α ε : ℝ} {n_a : ℕ} {U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ}
    (h : IsBlockEncoding A α n_a ε U) :
    ‖A - (α : ℂ) • ((isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n)‖ ≤ ε := h.2.2

/-- Monotonicity of `IsBlockEncoding` in the error tolerance `ε`. -/
theorem IsBlockEncoding.mono_eps {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {α ε₁ ε₂ : ℝ} {n_a : ℕ} {U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ}
    (h : IsBlockEncoding A α n_a ε₁ U) (hle : ε₁ ≤ ε₂) :
    IsBlockEncoding A α n_a ε₂ U :=
  ⟨h.1, h.2.1.trans hle, h.2.2.trans hle⟩

/-- Subnormalization lower bound for any block encoding (`main.tex:276`):
since `‖U‖₂ = 1`, any `(α, n_a, ε)`-block-encoding of `A` satisfies `‖A‖₂ - ε ≤ α`. -/
theorem IsBlockEncoding.norm_sub_le {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {α ε : ℝ} {n_a : ℕ} {U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ}
    (h : IsBlockEncoding A α n_a ε U) :
    ‖A‖ - ε ≤ α := by
  rcases h with ⟨hα, _, hbound⟩
  have hU_le : ‖U.1‖ ≤ 1 := by
    have hsq : ‖U.1‖ * ‖U.1‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
      have h1 : U.1ᴴ * U.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
      rw [h1]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U.1]
  have hK : ‖isometryZero n_a n‖ ≤ 1 := l2_opNorm_isometryZero_le n_a n
  have hKh : ‖(isometryZero n_a n)ᴴ‖ ≤ 1 := by
    rwa [Matrix.l2_opNorm_conjTranspose]
  have hblock : ‖(isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n‖ ≤ 1 := by
    calc ‖(isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n‖
        ≤ ‖(isometryZero n_a n)ᴴ * U.1‖ * ‖isometryZero n_a n‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(isometryZero n_a n)ᴴ‖ * ‖U.1‖) * 1 := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * 1) * 1 := by gcongr
      _ = 1 := by ring
  have htri : ‖A‖ ≤ ‖A - (α : ℂ) • ((isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n)‖ +
      ‖(α : ℂ) • ((isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n)‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (A - (α : ℂ) • ((isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n))
      ((α : ℂ) • ((isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα] at htri
  nlinarith

/-- Postselection success probability (`main.tex:272`):
when an `(n_a + n)`-qubit unitary `U` has ancilla-`0` block `α⁻¹ • B`, applying `U` to
`|0⟩^{⊗ n_a} ⊗ |ψ₀⟩` and measuring the ancilla register yields outcome `0^{⊗ n_a}` with
probability `‖B *ᵥ ψ₀‖² / α²`, i.e. `1 / (α Q)²` where `Q = ‖ψ₀‖ / ‖B *ᵥ ψ₀‖`. -/
theorem postselection_prob_eq {n n_a : ℕ}
    (U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ)
    (B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) {α : ℝ} (hα : 0 < α)
    (hblock : (isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n = ((α : ℂ)⁻¹) • B)
    (ψ₀ : Cslib.Quantum.Qubits n) :
    Cslib.Quantum.measureProb
      (Cslib.Quantum.unitaryEquiv U (WithLp.toLp 2 (isometryZero n_a n *ᵥ ψ₀.ofLp)))
      (Finset.univ.image fun x : Fin n → Bool ↦ (ancSplitEquiv n_a n).symm (zeroAnc n_a, x)) =
      ‖WithLp.toLp 2 (B *ᵥ ψ₀.ofLp)‖ ^ 2 / α ^ 2 := by
  unfold Cslib.Quantum.measureProb
  have hinj : Function.Injective
      (fun x : Fin n → Bool ↦ (ancSplitEquiv n_a n).symm (zeroAnc n_a, x)) := by
    intro x y h
    exact congrArg Prod.snd ((ancSplitEquiv n_a n).symm.injective h)
  rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
  have hcomp : ∀ x : Fin n → Bool,
      (Cslib.Quantum.unitaryEquiv U (WithLp.toLp 2 (isometryZero n_a n *ᵥ ψ₀.ofLp))).ofLp
        ((ancSplitEquiv n_a n).symm (zeroAnc n_a, x)) =
      ((α : ℂ)⁻¹) * (B *ᵥ ψ₀.ofLp) x := by
    intro x
    rw [Cslib.Quantum.unitaryEquiv_apply]
    have hmul : (U.1 *ᵥ (isometryZero n_a n *ᵥ ψ₀.ofLp))
        ((ancSplitEquiv n_a n).symm (zeroAnc n_a, x)) =
        (((isometryZero n_a n)ᴴ * U.1 * isometryZero n_a n) *ᵥ ψ₀.ofLp) x := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, conjTranspose_isometryZero_mul_mul_isometryZero_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      congr 1
      simp only [Matrix.mul_apply, isometryZero, Matrix.of_apply]
      rw [Finset.sum_eq_single ((ancSplitEquiv n_a n).symm (zeroAnc n_a, y))]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul, hblock, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp_rw [hcomp, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα,
    mul_pow, inv_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, div_eq_inv_mul]

end BlockEncodingDefinition

section LCUCircuitConstruction

/-- Any unit vector `v : α → ℂ` (`∑ i, ‖v i‖² = 1`) extends to the `a₀`-th column of a unitary
matrix `V ∈ unitaryGroup α ℂ` (`main.tex:131`). -/
theorem exists_unitaryGroup_col_eq {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (v : α → ℂ) (hv : ∑ i : α, ‖v i‖ ^ 2 = 1) :
    ∃ V : Matrix.unitaryGroup α ℂ, ∀ i : α, V.1 i a₀ = v i := by
  let vE : EuclideanSpace ℂ α := WithLp.toLp 2 v
  have hv_norm : ‖vE‖ = 1 := by
    have hsq : ‖vE‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hv
    nlinarith [norm_nonneg vE]
  have hon : Orthonormal ℂ (({a₀} : Set α).domRestrict (fun _ : α ↦ vE)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [hv_norm]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ α) = Fintype.card α := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
  let Vmat : Matrix α α ℂ := Matrix.of fun i j ↦ (b j).ofLp i
  have hV_unitary : Vmat ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_orthonormal_cols]
    simp [Vmat]
  refine ⟨⟨Vmat, hV_unitary⟩, fun i ↦ ?_⟩
  have hb0 : b a₀ = vE := hb a₀ (Set.mem_singleton a₀)
  simp [Vmat, hb0, vE]

/-- Canonical enumeration of the `n_a`-qubit ancilla basis `Fin n_a → Bool ≃ Fin (2 ^ n_a)`. -/
noncomputable def ancIndexEquiv (n_a : ℕ) : (Fin n_a → Bool) ≃ Fin (2 ^ n_a) :=
  Fintype.equivFinOfCardEq (by simp)

/-- First column of the amplitude-preparation unitary `V` (Eq. (11), `eq:V_definition`,
`main.tex:123`): `V_{i,0} = √(|κ_i| / ∑ |κ_j|)` for `i < L`, padded by `0`. -/
noncomputable def lcuPrepColV {n_a L : ℕ} (κ : Fin L → ℂ) (a : Fin n_a → Bool) : ℂ :=
  if h : (ancIndexEquiv n_a a).1 < L then
    (Real.sqrt (‖κ ⟨(ancIndexEquiv n_a a).1, h⟩‖ / ∑ j : Fin L, ‖κ j‖) : ℂ)
  else
    0

/-- First column of the phase-preparation unitary `W` (Eq. (12), `eq:W_definition`,
`main.tex:128`): `W_{i,0} = (κ_i^* / |κ_i|) √(|κ_i| / ∑ |κ_j|)` for `κ_i ≠ 0` and `i < L`,
and `0` otherwise. -/
noncomputable def lcuPrepColW {n_a L : ℕ} (κ : Fin L → ℂ) (a : Fin n_a → Bool) : ℂ :=
  if h : (ancIndexEquiv n_a a).1 < L then
    if κ ⟨(ancIndexEquiv n_a a).1, h⟩ = 0 then 0
    else (star (κ ⟨(ancIndexEquiv n_a a).1, h⟩) / (‖κ ⟨(ancIndexEquiv n_a a).1, h⟩‖ : ℂ)) *
      (Real.sqrt (‖κ ⟨(ancIndexEquiv n_a a).1, h⟩‖ / ∑ j : Fin L, ‖κ j‖) : ℂ)
  else
    0

/-- Exact product identity `V_{i,0} W_{i,0}^* = κ_i / α` (`main.tex:131`). -/
theorem lcuPrepColV_mul_star_lcuPrepColW {n_a L : ℕ} (κ : Fin L → ℂ) (a : Fin n_a → Bool) :
    lcuPrepColV (n_a := n_a) κ a * star (lcuPrepColW (n_a := n_a) κ a) =
      if h : (ancIndexEquiv n_a a).1 < L then
        κ ⟨(ancIndexEquiv n_a a).1, h⟩ / ((∑ j : Fin L, ‖κ j‖ : ℝ) : ℂ)
      else
        0 := by
  unfold lcuPrepColV lcuPrepColW
  by_cases h : (ancIndexEquiv n_a a).1 < L
  · simp only [h, ↓reduceDIte]
    set j₀ : Fin L := ⟨(ancIndexEquiv n_a a).1, h⟩
    set c : ℂ := κ j₀
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      set α : ℝ := ∑ j : Fin L, ‖κ j‖
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hα_pos : 0 < α := lt_of_lt_of_le hc_pos
        (Finset.single_le_sum (f := fun j ↦ ‖κ j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j₀))
      have hdiv_nonneg : 0 ≤ ‖c‖ / α := div_nonneg hc_pos.le hα_pos.le
      rw [star_mul', star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal]
      have hsq : ((Real.sqrt (‖c‖ / α) : ℝ) : ℂ) * ((Real.sqrt (‖c‖ / α) : ℝ) : ℂ) =
          ((‖c‖ / α : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdiv_nonneg]
      calc ((Real.sqrt (‖c‖ / α) : ℝ) : ℂ) *
            ((c / (‖c‖ : ℂ)) * ((Real.sqrt (‖c‖ / α) : ℝ) : ℂ))
          = (((Real.sqrt (‖c‖ / α) : ℝ) : ℂ) * ((Real.sqrt (‖c‖ / α) : ℝ) : ℂ)) *
              (c / (‖c‖ : ℂ)) := by ring
        _ = ((‖c‖ / α : ℝ) : ℂ) * (c / (‖c‖ : ℂ)) := by rw [hsq]
        _ = c / (α : ℂ) := by
              rw [Complex.ofReal_div]
              have hcn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
              have hαn : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
              field_simp [hcn, hαn]
  · simp [h]

/-- `lcuPrepColV` is a unit vector when `L ≤ 2 ^ n_a` and `0 < ∑ j, ‖κ j‖`. -/
theorem sum_norm_sq_lcuPrepColV {n_a L : ℕ} (hL : L ≤ 2 ^ n_a) {κ : Fin L → ℂ}
    (hα : 0 < ∑ j : Fin L, ‖κ j‖) :
    ∑ a : Fin n_a → Bool, ‖lcuPrepColV (n_a := n_a) κ a‖ ^ 2 = 1 := by
  rw [Fintype.sum_equiv (ancIndexEquiv n_a) _
    (fun k : Fin (2 ^ n_a) ↦
      if h : k.1 < L then ‖κ ⟨k.1, h⟩‖ / ∑ j : Fin L, ‖κ j‖ else 0)]
  · have hsplit :
        (∑ k : Fin (2 ^ n_a), if h : k.1 < L then ‖κ ⟨k.1, h⟩‖ / ∑ j : Fin L, ‖κ j‖ else 0) =
        ∑ j : Fin L, ‖κ j‖ / ∑ j' : Fin L, ‖κ j'‖ := by
      let emb : Fin L ↪ Fin (2 ^ n_a) := ⟨Fin.castLE hL, Fin.castLE_injective hL⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlt : (emb j).1 < L := j.2
        simp only [hlt, ↓reduceDIte]
        congr 2
      · intro k _ hk
        have hge : ¬ k.1 < L := by
          intro hlt
          apply hk
          rw [Finset.mem_map]
          exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hge]
    rw [hsplit, ← Finset.sum_div, div_self hα.ne']
  · intro a
    unfold lcuPrepColV
    by_cases h : (ancIndexEquiv n_a a).1 < L
    · simp only [h, ↓reduceDIte]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (norm_nonneg _) hα.le)]
    · simp [h]

/-- `lcuPrepColW` is a unit vector when `L ≤ 2 ^ n_a` and `0 < ∑ j, ‖κ j‖`. -/
theorem sum_norm_sq_lcuPrepColW {n_a L : ℕ} (hL : L ≤ 2 ^ n_a) {κ : Fin L → ℂ}
    (hα : 0 < ∑ j : Fin L, ‖κ j‖) :
    ∑ a : Fin n_a → Bool, ‖lcuPrepColW (n_a := n_a) κ a‖ ^ 2 = 1 := by
  have heq : ∀ a : Fin n_a → Bool,
      ‖lcuPrepColW (n_a := n_a) κ a‖ ^ 2 = ‖lcuPrepColV (n_a := n_a) κ a‖ ^ 2 := by
    intro a
    unfold lcuPrepColW lcuPrepColV
    by_cases h : (ancIndexEquiv n_a a).1 < L
    · simp only [h, ↓reduceDIte]
      set c : ℂ := κ ⟨(ancIndexEquiv n_a a).1, h⟩
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
        rw [norm_mul, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg c), div_self hcn, one_mul]
    · simp [h]
  simp_rw [heq]
  exact sum_norm_sq_lcuPrepColV hL hα

/-- Controlled-unitary `SELECT` matrix on `(Fin n_a → Bool) × (Fin n → Bool)`:
`SELECT = ∑_a |a⟩⟨a| ⊗ U_a`. -/
def selectUnitary {n_a n : ℕ}
    (U_sel : (Fin n_a → Bool) → Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix.unitaryGroup ((Fin n_a → Bool) × (Fin n → Bool)) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.1 = q.1 then (U_sel p.1).1 p.2 q.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, true_and]
        have hu : (U_sel a).1ᴴ * (U_sel a).1 = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (U_sel a)
        have hxy := congrFun (congrFun hu x) y
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hxy
      · intro c _ hca
        simp [hca]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [hab, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hca : c = a
      · subst hca; simp [hab]
      · simp [hca]⟩

/-- Tensor product of two unitary matrices `V ⊗ W` as a unitary matrix on the product index. -/
def kroneckerUnitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (V : Matrix.unitaryGroup α ℂ) (W : Matrix.unitaryGroup β ℂ) :
    Matrix.unitaryGroup (α × β) ℂ :=
  ⟨V.1 ⊗ₖ W.1, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    have hV : V.1ᴴ * V.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
    have hW : W.1ᴴ * W.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self W
    rw [hV, hW, Matrix.one_kronecker_one]⟩

/-- The `(n_a + n)`-qubit LCU circuit unitary `(Wᴴ ⊗ I) SELECT (V ⊗ I)` reindexed onto
`Fin (n_a + n) → Bool` (Fig. 1 and Eq. (13), `eq:lcu_map`, `main.tex:140-146`). -/
def lcuCircuitUnitary {n_a n : ℕ}
    (V W : Matrix.unitaryGroup (Fin n_a → Bool) ℂ)
    (U_sel : (Fin n_a → Bool) → Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ :=
  let M : Matrix.unitaryGroup ((Fin n_a → Bool) × (Fin n → Bool)) ℂ :=
    kroneckerUnitary (star W) 1 * selectUnitary U_sel * kroneckerUnitary V 1
  ⟨Matrix.reindex (ancSplitEquiv n_a n).symm (ancSplitEquiv n_a n).symm M.1, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
    have hM : M.1ᴴ * M.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self M
    ext x y
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.one_apply]
    rw [Fintype.sum_equiv (ancSplitEquiv n_a n) _
      (fun p ↦ M.1ᴴ (ancSplitEquiv n_a n x) p * M.1 p (ancSplitEquiv n_a n y))
      (fun _ ↦ rfl)]
    have hxy := congrFun (congrFun hM (ancSplitEquiv n_a n x)) (ancSplitEquiv n_a n y)
    simpa [Matrix.mul_apply, Matrix.one_apply, (ancSplitEquiv n_a n).injective.eq_iff] using hxy⟩

/-- Exact LCU block extraction (Eq. (13), `eq:lcu_map`):
`(⟨0|^{⊗ n_a} ⊗ I) U_LCU (|0⟩^{⊗ n_a} ⊗ I) = ∑_a V_{a,0} W_{a,0}^* U_a`. -/
theorem blockEncodeBlock_lcuCircuitUnitary {n_a n : ℕ}
    (V W : Matrix.unitaryGroup (Fin n_a → Bool) ℂ)
    (U_sel : (Fin n_a → Bool) → Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (isometryZero n_a n)ᴴ * (lcuCircuitUnitary V W U_sel).1 * isometryZero n_a n =
      ∑ a : Fin n_a → Bool,
        (V.1 a (zeroAnc n_a) * star (W.1 a (zeroAnc n_a))) • (U_sel a).1 := by
  ext x y
  rw [conjTranspose_isometryZero_mul_mul_isometryZero_apply]
  simp only [lcuCircuitUnitary, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, Submonoid.coe_mul, Matrix.mul_apply,
    kroneckerUnitary, selectUnitary, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, OneMemClass.coe_one, Matrix.one_apply_eq, mul_one]
        ring
      · intro z _ hzx
        simp [OneMemClass.coe_one, Matrix.one_apply_ne (Ne.symm hzx)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hba
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      simp [hba]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hzy
    simp [OneMemClass.coe_one, Matrix.one_apply_ne hzy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **General LCU block-encoding theorem** (Childs–Wiebe / Section 3, `main.tex:140-146`):
given `L ≤ 2 ^ n_a`, weights `κ : Fin L → ℂ` with `α = ∑ j, ‖κ j‖ > 0`, unitaries `U_j`,
and `‖A - ∑ j, κ_j U_j‖₂ ≤ ε`, there exists an `(n_a + n)`-qubit unitary forming an
`(α, n_a, ε)`-block-encoding of `A`. -/
theorem exists_lcu_blockEncoding {n n_a L : ℕ} (hL : L ≤ 2 ^ n_a)
    (κ : Fin L → ℂ) (U : Fin L → Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) {ε : ℝ}
    (hα : 0 < ∑ j : Fin L, ‖κ j‖)
    (happrox : ‖A - ∑ j : Fin L, κ j • (U j).1‖ ≤ ε) :
    ∃ U_lcu : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ,
      IsBlockEncoding A (∑ j : Fin L, ‖κ j‖) n_a ε U_lcu := by
  obtain ⟨V, hV⟩ := exists_unitaryGroup_col_eq (zeroAnc n_a) (lcuPrepColV (n_a := n_a) κ)
    (sum_norm_sq_lcuPrepColV hL hα)
  obtain ⟨W, hW⟩ := exists_unitaryGroup_col_eq (zeroAnc n_a) (lcuPrepColW (n_a := n_a) κ)
    (sum_norm_sq_lcuPrepColW hL hα)
  let U_sel : (Fin n_a → Bool) → Matrix.unitaryGroup (Fin n → Bool) ℂ := fun a ↦
    if h : (ancIndexEquiv n_a a).1 < L then U ⟨(ancIndexEquiv n_a a).1, h⟩ else 1
  refine ⟨lcuCircuitUnitary V W U_sel, hα, le_trans (norm_nonneg _) happrox, ?_⟩
  rw [blockEncodeBlock_lcuCircuitUnitary]
  have hsum :
      (((∑ j : Fin L, ‖κ j‖ : ℝ) : ℂ) •
        ∑ a : Fin n_a → Bool,
          (V.1 a (zeroAnc n_a) * star (W.1 a (zeroAnc n_a))) • (U_sel a).1) =
      ∑ j : Fin L, κ j • (U j).1 := by
    have hαc : ((∑ j : Fin L, ‖κ j‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    rw [Finset.smul_sum]
    have hterm : ∀ a : Fin n_a → Bool,
        ((∑ j : Fin L, ‖κ j‖ : ℝ) : ℂ) •
          ((V.1 a (zeroAnc n_a) * star (W.1 a (zeroAnc n_a))) • (U_sel a).1) =
        if h : (ancIndexEquiv n_a a).1 < L then
          κ ⟨(ancIndexEquiv n_a a).1, h⟩ • (U ⟨(ancIndexEquiv n_a a).1, h⟩).1
        else 0 := by
      intro a
      rw [hV a, hW a, lcuPrepColV_mul_star_lcuPrepColW, smul_smul]
      by_cases h : (ancIndexEquiv n_a a).1 < L
      · simp only [h, ↓reduceDIte, U_sel]
        rw [mul_div_cancel₀ _ hαc]
      · simp [h]
    simp_rw [hterm]
    rw [Fintype.sum_equiv (ancIndexEquiv n_a) _
      (fun k : Fin (2 ^ n_a) ↦
        if h : k.1 < L then κ ⟨k.1, h⟩ • (U ⟨k.1, h⟩).1 else 0)
      (fun _ ↦ rfl)]
    let emb : Fin L ↪ Fin (2 ^ n_a) := ⟨Fin.castLE hL, Fin.castLE_injective hL⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : (emb j).1 < L := j.2
      simp only [hlt, ↓reduceDIte]
      congr 2
    · intro k _ hk
      have hge : ¬ k.1 < L := by
        intro hlt
        apply hk
        rw [Finset.mem_map]
        exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hge]
  rw [hsum]
  exact happrox

/-- **Fourier-LCU block-encoding theorem** (Sections 2–3, Eqs. (9)–(14)):
given an `n`-qubit operator `A`, sine coefficients `a : Fin m → ℝ` with `∑ |a_k| > 0`,
`η > 0`, `τ > 0` satisfying `τ max(‖H₁‖₂, ‖H₂‖₂) ≤ π / η`, ancilla count `4m ≤ 2^{n_a}`,
and uniform sine error `δ ≥ 0` on `[-π/η, π/η]`, there exists an `(n_a + n)`-qubit unitary
which is an `((2/τ) ∑ |a_k|, n_a, (2/τ) δ)`-block-encoding of `A`. -/
theorem exists_fourierLCU_blockEncoding {n n_a m : ℕ} (hanc : 4 * m ≤ 2 ^ n_a)
    (a : Fin m → ℝ) {τ η δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (ha : 0 < coeffL1Norm a)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hspec : τ * max ‖hermitianPart A‖ ‖antiHermitianPart A‖ ≤ Real.pi / η)
    (happrox : ∀ θ ∈ Set.Icc (-(Real.pi / η)) (Real.pi / η), |θ - sineSeries a θ| ≤ δ) :
    ∃ U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ,
      IsBlockEncoding A ((2 / τ) * coeffL1Norm a) n_a ((2 / τ) * δ) U := by
  have hα_eq : ∑ j : Fin (4 * m), ‖fourierLCUCoeff a τ j‖ = (2 / τ) * coeffL1Norm a :=
    sum_norm_fourierLCUCoeff a hτ
  have hα_pos : 0 < ∑ j : Fin (4 * m), ‖fourierLCUCoeff a τ j‖ := by
    rw [hα_eq]; positivity
  have herr : ‖A - ∑ j : Fin (4 * m),
      fourierLCUCoeff a τ j • (fourierLCUUnitary A τ j).1‖ ≤ (2 / τ) * δ := by
    rw [sum_fourierLCUCoeff_smul_unitary]
    exact norm_sub_fourierLCUApprox_le a hτ hδ A hspec happrox
  obtain ⟨U, hU⟩ := exists_lcu_blockEncoding hanc (fourierLCUCoeff a τ) (fourierLCUUnitary A τ)
    A hα_pos herr
  rw [hα_eq] at hU
  exact ⟨U, hU⟩

/-- Optimal-`τ` specialization of the Fourier-LCU block-encoding theorem (Eq. (14), `eq:alpha`):
taking `τ = π / (η max(‖H₁‖₂, ‖H₂‖₂))` for a nonzero `n`-qubit operator `A` yields an
`((2 η / π) max(‖H₁‖₂, ‖H₂‖₂) ∑ |a_k|, n_a, (2 η / π) max(‖H₁‖₂, ‖H₂‖₂) δ)`-block-encoding. -/
theorem exists_fourierLCU_blockEncoding_optimalTau {n n_a m : ℕ} (hanc : 4 * m ≤ 2 ^ n_a)
    (a : Fin m → ℝ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (ha : 0 < coeffL1Norm a)
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : A ≠ 0)
    (happrox : ∀ θ ∈ Set.Icc (-(Real.pi / η)) (Real.pi / η), |θ - sineSeries a θ| ≤ δ) :
    let scale := max ‖hermitianPart A‖ ‖antiHermitianPart A‖
    ∃ U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ,
      IsBlockEncoding A ((2 * η / Real.pi) * scale * coeffL1Norm a) n_a
        ((2 * η / Real.pi) * scale * δ) U := by
  intro scale
  have hscale_pos : 0 < scale := by
    have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
    linarith [norm_le_two_mul_max_hermitian_parts A]
  set τ := Real.pi / (η * scale)
  have hτ : 0 < τ := by positivity
  have hspec : τ * scale ≤ Real.pi / η := le_of_eq (optimalTau_spec hη A hscale_pos.ne')
  obtain ⟨U, hU⟩ := exists_fourierLCU_blockEncoding hanc a hτ hδ ha A hspec happrox
  have h2τ : 2 / τ = (2 * η / Real.pi) * scale := by
    dsimp [τ]
    field_simp [hη.ne', hscale_pos.ne', Real.pi_ne_zero]
  rw [h2τ] at hU
  exact ⟨U, hU⟩

end LCUCircuitConstruction

end Papers.arxiv_2601_18024
