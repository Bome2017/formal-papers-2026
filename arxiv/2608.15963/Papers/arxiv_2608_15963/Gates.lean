module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yan, "Classical Verification of Quantum
   Advantage via Clifford Obfuscation", arXiv:2608.15963, https://arxiv.org/abs/2608.15963.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_15963.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Single-Qubit and Two-Qubit Quantum Gates

This module defines the embedded single-qubit and two-qubit quantum gates on `ι → ZMod 2` used in
`arXiv:2608.15963`, together with their unitarity,
commutation, and Clifford membership proofs:

- Single-qubit embedding `embedSingleQubitMat` and `embedSingleQubit`.
- Pauli matrices `pauliX1`, `pauliZ1`, `pauliY1` and embedded gates `pauliXGate`, `pauliZGate`.
- Euler rotations `rxMat`, `rzMat`, `rxGate`, `rzGate`, `eulerGate` (`main.tex:126`).
- Clifford and non-Clifford gates `hadamardGate`, `phaseSGate`, `phaseTGate`, `czGate`, `cnotGate`.
- Clifford proofs `isClifford_embedSingleQubit`, `isClifford_hadamardGate`, `isClifford_phaseSGate`,
  `isClifford_czGate`, `isClifford_cnotGate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15963

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ a : ZMod 2, f a) = f 0 + f 1 := by
  exact Fin.sum_univ_two f

private lemma inv_sqrt_two_mul_self_mul_two :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  calc ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2
      = ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
          ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [h2]
    _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hne, one_mul]

section Gates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Embedding a `2 × 2` single-qubit matrix `G` on qubit `q : ι` as an operator on `ι → ZMod 2`. -/
def embedSingleQubitMat (q : ι) (G : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if ∀ j, j ≠ q → u j = v j then G (u q) (v q) else 0

theorem embedSingleQubitMat_apply (q : ι) (G : Matrix (ZMod 2) (ZMod 2) ℂ)
    (u v : ι → ZMod 2) :
    embedSingleQubitMat q G u v = if ∀ j, j ≠ q → u j = v j then G (u q) (v q) else 0 := by
  rfl

theorem embedSingleQubitMat_apply_of_agree {q : ι} {G : Matrix (ZMod 2) (ZMod 2) ℂ}
    {u v : ι → ZMod 2} (h : ∀ j, j ≠ q → u j = v j) :
    embedSingleQubitMat q G u v = G (u q) (v q) := by
  rw [embedSingleQubitMat_apply]
  split_ifs
  rfl

theorem embedSingleQubitMat_apply_of_not_agree {q : ι} {G : Matrix (ZMod 2) (ZMod 2) ℂ}
    {u v : ι → ZMod 2} (h : ¬ ∀ j, j ≠ q → u j = v j) :
    embedSingleQubitMat q G u v = 0 := by
  rw [embedSingleQubitMat_apply]
  split_ifs
  rfl

theorem embedSingleQubitMat_one (q : ι) :
    embedSingleQubitMat q (1 : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [embedSingleQubitMat_apply_of_agree (fun _ _ ↦ rfl), Matrix.one_apply_eq,
      Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne huv]
    by_cases hoff : ∀ j, j ≠ q → u j = v j
    · have hq : u q ≠ v q := by
        intro hq
        apply huv; ext j
        by_cases hj : j = q
        · subst hj; exact hq
        · exact hoff j hj
      rw [embedSingleQubitMat_apply_of_agree hoff, Matrix.one_apply_ne hq]
    · exact embedSingleQubitMat_apply_of_not_agree hoff

theorem embedSingleQubitMat_mul (q : ι) (G H : Matrix (ZMod 2) (ZMod 2) ℂ) :
    embedSingleQubitMat q (G * H) =
      embedSingleQubitMat q G * embedSingleQubitMat q H := by
  ext u w
  rw [Matrix.mul_apply]
  by_cases hoff : ∀ j, j ≠ q → u j = w j
  · rw [embedSingleQubitMat_apply_of_agree hoff, Matrix.mul_apply]
    have hsub :
        (∑ v ∈ Finset.image (Function.update u q) Finset.univ,
          embedSingleQubitMat q G u v * embedSingleQubitMat q H v w) =
        ∑ v : ι → ZMod 2,
          embedSingleQubitMat q G u v * embedSingleQubitMat q H v w := by
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      have hnot : ¬ ∀ j, j ≠ q → u j = v j := by
        intro h
        apply hv
        refine Finset.mem_image.mpr ⟨v q, Finset.mem_univ _, ?_⟩
        ext j
        by_cases hj : j = q
        · subst hj; simp
        · simp [hj, h j hj]
      rw [embedSingleQubitMat_apply_of_not_agree hnot, zero_mul]
    rw [← hsub, Finset.sum_image (fun a _ b _ hab ↦ by simpa using congrFun hab q)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : ∀ j, j ≠ q → u j = Function.update u q a j := fun j hj ↦ by simp [hj]
    have h2 : ∀ j, j ≠ q → Function.update u q a j = w j := fun j hj ↦ by simp [hj, hoff j hj]
    rw [embedSingleQubitMat_apply_of_agree h1, embedSingleQubitMat_apply_of_agree h2,
      Function.update_self]
  · rw [embedSingleQubitMat_apply_of_not_agree hoff]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases h1 : ∀ j, j ≠ q → u j = v j
    · have h2 : ¬ ∀ j, j ≠ q → v j = w j := fun h2 ↦
        hoff fun j hj ↦ (h1 j hj).trans (h2 j hj)
      rw [embedSingleQubitMat_apply_of_not_agree h2, mul_zero]
    · rw [embedSingleQubitMat_apply_of_not_agree h1, zero_mul]

theorem embedSingleQubitMat_conjTranspose (q : ι) (G : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (embedSingleQubitMat q G)ᴴ = embedSingleQubitMat q Gᴴ := by
  ext u v
  rw [Matrix.conjTranspose_apply]
  have hiff : (∀ j, j ≠ q → v j = u j) ↔ (∀ j, j ≠ q → u j = v j) :=
    ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ q → u j = v j
  · rw [embedSingleQubitMat_apply_of_agree (hiff.mpr h), embedSingleQubitMat_apply_of_agree h,
      Matrix.conjTranspose_apply]
  · rw [embedSingleQubitMat_apply_of_not_agree (mt hiff.mp h),
      embedSingleQubitMat_apply_of_not_agree h, star_zero]

theorem embedSingleQubitMat_smul (q : ι) (c : ℂ) (G : Matrix (ZMod 2) (ZMod 2) ℂ) :
    embedSingleQubitMat q (c • G) = c • embedSingleQubitMat q G := by
  ext u v
  rw [Matrix.smul_apply]
  by_cases h : ∀ j, j ≠ q → u j = v j
  · rw [embedSingleQubitMat_apply_of_agree h, embedSingleQubitMat_apply_of_agree h,
      Matrix.smul_apply]
  · rw [embedSingleQubitMat_apply_of_not_agree h, embedSingleQubitMat_apply_of_not_agree h,
      smul_zero]

theorem embedSingleQubitMat_comm_of_ne {q₁ q₂ : ι} (hq : q₁ ≠ q₂)
    (G H : Matrix (ZMod 2) (ZMod 2) ℂ) :
    embedSingleQubitMat q₁ G * embedSingleQubitMat q₂ H =
      embedSingleQubitMat q₂ H * embedSingleQubitMat q₁ G := by
  ext u w
  simp only [Matrix.mul_apply]
  let v₁ : ι → ZMod 2 := Function.update u q₁ (w q₁)
  let v₂ : ι → ZMod 2 := Function.update u q₂ (w q₂)
  by_cases hoff : ∀ j, j ≠ q₁ → j ≠ q₂ → u j = w j
  · have hsum1 : (∑ v : ι → ZMod 2,
        embedSingleQubitMat q₁ G u v * embedSingleQubitMat q₂ H v w) =
        G (u q₁) (w q₁) * H (u q₂) (w q₂) := by
      rw [Finset.sum_eq_single v₁]
      · have h1 : ∀ j, j ≠ q₁ → u j = v₁ j := fun j hj ↦ by simp [v₁, hj]
        have h2 : ∀ j, j ≠ q₂ → v₁ j = w j := fun j hj ↦ by
          by_cases hj1 : j = q₁
          · rw [hj1]; simp [v₁]
          · simp [v₁, hj1, hoff j hj1 hj]
        rw [embedSingleQubitMat_apply_of_agree h1, embedSingleQubitMat_apply_of_agree h2]
        simp [v₁, hq.symm]
      · intro v _ hv
        by_cases h1 : ∀ j, j ≠ q₁ → u j = v j
        · by_cases h2 : ∀ j, j ≠ q₂ → v j = w j
          · exfalso; apply hv; ext j
            by_cases hj1 : j = q₁
            · rw [hj1]; simp [v₁, h2 q₁ hq]
            · simp [v₁, hj1, h1 j hj1]
          · rw [embedSingleQubitMat_apply_of_not_agree h2, mul_zero]
        · rw [embedSingleQubitMat_apply_of_not_agree h1, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum2 : (∑ v : ι → ZMod 2,
        embedSingleQubitMat q₂ H u v * embedSingleQubitMat q₁ G v w) =
        H (u q₂) (w q₂) * G (u q₁) (w q₁) := by
      rw [Finset.sum_eq_single v₂]
      · have h1 : ∀ j, j ≠ q₂ → u j = v₂ j := fun j hj ↦ by simp [v₂, hj]
        have h2 : ∀ j, j ≠ q₁ → v₂ j = w j := fun j hj ↦ by
          by_cases hj2 : j = q₂
          · rw [hj2]; simp [v₂]
          · simp [v₂, hj2, hoff j hj hj2]
        rw [embedSingleQubitMat_apply_of_agree h1, embedSingleQubitMat_apply_of_agree h2]
        simp [v₂, hq]
      · intro v _ hv
        by_cases h1 : ∀ j, j ≠ q₂ → u j = v j
        · by_cases h2 : ∀ j, j ≠ q₁ → v j = w j
          · exfalso; apply hv; ext j
            by_cases hj2 : j = q₂
            · rw [hj2]; simp [v₂, h2 q₂ hq.symm]
            · simp [v₂, hj2, h1 j hj2]
          · rw [embedSingleQubitMat_apply_of_not_agree h2, mul_zero]
        · rw [embedSingleQubitMat_apply_of_not_agree h1, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum1, hsum2, mul_comm]
  · have hzero1 : (∑ v : ι → ZMod 2,
        embedSingleQubitMat q₁ G u v * embedSingleQubitMat q₂ H v w) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases h1 : ∀ j, j ≠ q₁ → u j = v j
      · have h2 : ¬ ∀ j, j ≠ q₂ → v j = w j := fun h2 ↦
          hoff fun j hj1 hj2 ↦ (h1 j hj1).trans (h2 j hj2)
        rw [embedSingleQubitMat_apply_of_not_agree h2, mul_zero]
      · rw [embedSingleQubitMat_apply_of_not_agree h1, zero_mul]
    have hzero2 : (∑ v : ι → ZMod 2,
        embedSingleQubitMat q₂ H u v * embedSingleQubitMat q₁ G v w) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases h1 : ∀ j, j ≠ q₂ → u j = v j
      · have h2 : ¬ ∀ j, j ≠ q₁ → v j = w j := fun h2 ↦
          hoff fun j hj1 hj2 ↦ (h1 j hj2).trans (h2 j hj1)
        rw [embedSingleQubitMat_apply_of_not_agree h2, mul_zero]
      · rw [embedSingleQubitMat_apply_of_not_agree h1, zero_mul]
    rw [hzero1, hzero2]

/-- Group homomorphism embedding single-qubit unitaries on qubit `q : ι` into `QubitUnitary ι`. -/
def embedSingleQubit (q : ι) :
    Matrix.unitaryGroup (ZMod 2) ℂ →* QubitUnitary ι where
  toFun U := ⟨embedSingleQubitMat q (U : Matrix _ _ ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    change embedSingleQubitMat q (U : Matrix _ _ ℂ) *
      (embedSingleQubitMat q (U : Matrix _ _ ℂ))ᴴ = 1
    rw [embedSingleQubitMat_conjTranspose, ← embedSingleQubitMat_mul]
    have hU : (U : Matrix (ZMod 2) (ZMod 2) ℂ) * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    rw [hU, embedSingleQubitMat_one]⟩
  map_one' := Subtype.ext (embedSingleQubitMat_one q)
  map_mul' U V := Subtype.ext (embedSingleQubitMat_mul q _ _)

theorem coe_embedSingleQubit (q : ι) (U : Matrix.unitaryGroup (ZMod 2) ℂ) :
    (embedSingleQubit q U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      embedSingleQubitMat q (U : Matrix _ _ ℂ) := by
  rfl

theorem embedSingleQubit_comm_of_ne {q₁ q₂ : ι} (hq : q₁ ≠ q₂)
    (U V : Matrix.unitaryGroup (ZMod 2) ℂ) :
    embedSingleQubit q₁ U * embedSingleQubit q₂ V =
      embedSingleQubit q₂ V * embedSingleQubit q₁ U := by
  ext u w
  exact congrFun₂ (embedSingleQubitMat_comm_of_ne hq (U : Matrix _ _ ℂ) (V : Matrix _ _ ℂ)) u w

/-- Single-qubit Pauli-`X` matrix on `ZMod 2`. -/
def pauliX1 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = b + 1 then 1 else 0

/-- Single-qubit Pauli-`Z` matrix on `ZMod 2`. -/
def pauliZ1 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = b then (-1 : ℂ) ^ b.val else 0

/-- Single-qubit Pauli-`Y = i X Z` matrix on `ZMod 2`. -/
def pauliY1 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = b + 1 then Complex.I * (-1 : ℂ) ^ b.val else 0

theorem embedSingleQubitMat_pauliX1 (q : ι) :
    embedSingleQubitMat q pauliX1 = (PauliOp.pauliX (Pi.single q 1)).toMatrix := by
  ext u v
  rw [PauliOp.toMatrix_apply]
  simp only [PauliOp.phase_pauliX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, ZMod.val_zero,
    pow_zero, Pi.zero_apply, zero_mul, prod_const_one, mul_one]
  have hiff : (u = v + Pi.single q 1) ↔ ((∀ j, j ≠ q → u j = v j) ∧ u q = v q + 1) := by
    constructor
    · intro h; subst h
      exact ⟨fun j hj ↦ by simp [Pi.single_eq_of_ne hj], by simp⟩
    · rintro ⟨hoff, hq⟩; ext j
      by_cases hj : j = q
      · rw [hj]; simpa using hq
      · simp [Pi.single_eq_of_ne hj, hoff j hj]
  by_cases hoff : ∀ j, j ≠ q → u j = v j
  · rw [embedSingleQubitMat_apply_of_agree hoff]
    simp only [pauliX1, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hiff.mpr ⟨hoff, h1⟩)).elim
    · exact (h1 (hiff.mp h2).2).elim
    · rfl
  · rw [embedSingleQubitMat_apply_of_not_agree hoff]
    split_ifs with h
    · exact (hoff (hiff.mp h).1).elim
    · rfl

theorem embedSingleQubitMat_pauliZ1 (q : ι) :
    embedSingleQubitMat q pauliZ1 = (PauliOp.pauliZ (Pi.single q 1)).toMatrix := by
  ext u v
  rw [PauliOp.toMatrix_apply]
  simp only [PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero,
    pow_zero, add_zero, one_mul]
  have hprod : (∏ j : ι, (-1 : ℂ) ^ ((Pi.single q (1 : ZMod 2) : ι → ZMod 2) j * v j).val) =
      (-1 : ℂ) ^ (v q).val := by
    rw [Finset.prod_eq_single q]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hprod]
  have hiff : u = v ↔ ((∀ j, j ≠ q → u j = v j) ∧ u q = v q) := by
    constructor
    · intro h; subst h; exact ⟨fun _ _ ↦ rfl, rfl⟩
    · rintro ⟨hoff, hq⟩; ext j
      by_cases hj : j = q
      · rw [hj]; exact hq
      · exact hoff j hj
  by_cases hoff : ∀ j, j ≠ q → u j = v j
  · rw [embedSingleQubitMat_apply_of_agree hoff]
    simp only [pauliZ1, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hiff.mpr ⟨hoff, h1⟩)).elim
    · exact (h1 (hiff.mp h2).2).elim
    · rfl
  · rw [embedSingleQubitMat_apply_of_not_agree hoff]
    split_ifs with h
    · exact (hoff (hiff.mp h).1).elim
    · rfl

theorem embedSingleQubitMat_pauliY1 (q : ι) :
    embedSingleQubitMat q pauliY1 =
      (pauliOfSymplectic (Pi.single q (1, 1))).toMatrix := by
  have hY : pauliY1 = Complex.I • (pauliX1 * pauliZ1) := by
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum_zmod_two,
      pauliY1, pauliX1, pauliZ1, Matrix.of_apply]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [zmod2_one_add_one, zmod2_val_one]
  have hP : (pauliOfSymplectic (Pi.single q (1, 1))) =
      PauliOp.mk 1 0 0 * (PauliOp.pauliX (Pi.single q 1) * PauliOp.pauliZ (Pi.single q 1)) := by
    ext j
    · simp only [pauliOfSymplectic_phase, PauliOp.phase_mul, PauliOp.pauliX_mul_pauliZ]
      rw [Finset.sum_eq_single q]
      · simp only [Pi.single_eq_same, mul_one, ZMod.natCast_val, add_zero, Pi.zero_apply,
          zero_mul, sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero]
        decide
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases hj : j = q
      · subst hj; simp [pauliOfSymplectic_xVec]
      · simp [pauliOfSymplectic_xVec, Pi.single_eq_of_ne hj]
    · by_cases hj : j = q
      · subst hj; simp [pauliOfSymplectic_zVec]
      · simp [pauliOfSymplectic_zVec, Pi.single_eq_of_ne hj]
  rw [hY, embedSingleQubitMat_smul, embedSingleQubitMat_mul, embedSingleQubitMat_pauliX1,
    embedSingleQubitMat_pauliZ1, hP, PauliOp.toMatrix_mul, PauliOp.toMatrix_mul,
    toMatrix_mk_phase, smul_mul_assoc, Matrix.one_mul]
  have hv1 : (1 : ZMod 4).val = 1 := by decide
  rw [hv1, pow_one]

/-- Single-qubit gate on qubit `q` commutes with any Pauli operator acting trivially on `q`. -/
theorem embedSingleQubitMat_comm_pauli_of_zero (q : ι) (G : Matrix (ZMod 2) (ZMod 2) ℂ)
    {P : PauliOp ι} (hx : P.xVec q = 0) (hz : P.zVec q = 0) :
    embedSingleQubitMat q G * P.toMatrix = P.toMatrix * embedSingleQubitMat q G := by
  ext u w
  simp only [Matrix.mul_apply]
  have hlhs : (∑ v : ι → ZMod 2, embedSingleQubitMat q G u v * P.toMatrix v w) =
      embedSingleQubitMat q G u (w + P.xVec) * P.toMatrix (w + P.xVec) w := by
    refine Finset.sum_eq_single (w + P.xVec) (fun v _ hv ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
    simp [PauliOp.toMatrix_apply, hv]
  have hrhs : (∑ v : ι → ZMod 2, P.toMatrix u v * embedSingleQubitMat q G v w) =
      P.toMatrix u (u + P.xVec) * embedSingleQubitMat q G (u + P.xVec) w := by
    refine Finset.sum_eq_single (u + P.xVec) (fun v _ hv ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
    have hne : u ≠ v + P.xVec := by
      intro h; apply hv; rw [h, add_assoc]
      have hxx : P.xVec + P.xVec = 0 := funext fun j ↦ by
        have : ∀ a : ZMod 2, a + a = 0 := by decide
        exact this (P.xVec j)
      rw [hxx, add_zero]
    simp [PauliOp.toMatrix_apply, hne]
  rw [hlhs, hrhs]
  have hiff : (∀ j, j ≠ q → u j = (w + P.xVec) j) ↔ (∀ j, j ≠ q → (u + P.xVec) j = w j) := by
    have hadd : ∀ a b c : ZMod 2, a = b + c ↔ a + c = b := by decide
    exact ⟨fun h j hj ↦ (hadd _ _ _).mp (h j hj), fun h j hj ↦ (hadd _ _ _).mpr (h j hj)⟩
  by_cases hoff : ∀ j, j ≠ q → u j = (w + P.xVec) j
  · have hoff' := hiff.mp hoff
    rw [embedSingleQubitMat_apply_of_agree hoff, embedSingleQubitMat_apply_of_agree hoff']
    simp only [Pi.add_apply, hx, add_zero, PauliOp.toMatrix_apply]
    have hu : u = u + P.xVec + P.xVec := by
      ext j; simp only [Pi.add_apply]
      have : ∀ a b : ZMod 2, a = a + b + b := by decide
      exact this _ _
    simp only [↓reduceIte]
    split_ifs
    have hprod : (∏ j : ι, (-1 : ℂ) ^ (P.zVec j * w j).val) =
        ∏ j : ι, (-1 : ℂ) ^ (P.zVec j * (u j + P.xVec j)).val := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = q
      · subst hj; simp [hz]
      · have hjw : u j + P.xVec j = w j := hoff' j hj
        rw [hjw]
    rw [hprod, mul_comm]
  · rw [embedSingleQubitMat_apply_of_not_agree hoff,
      embedSingleQubitMat_apply_of_not_agree (mt hiff.mpr hoff), zero_mul, mul_zero]

/-- Single-qubit `X`-rotation `R_x(θ) = cos(θ/2) I - i sin(θ/2) X` (`main.tex:126`). -/
def rxMat (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦
    if a = b then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

/-- Single-qubit `Z`-rotation `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` (`main.tex:126`). -/
def rzMat (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a ↦
    if a = 0 then Complex.exp (-Complex.I * (θ / 2)) else Complex.exp (Complex.I * (θ / 2))

/-- Single-qubit Hadamard matrix `H`. -/
def hadamardMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1

/-- Single-qubit phase (`S = diag(1, i)`) matrix. -/
def phaseSMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a ↦ if a = 0 then 1 else Complex.I

/-- Single-qubit `T` (`π/4`-phase, `diag(1, e^{iπ/4})`) matrix (`main.tex:183, 451`). -/
def phaseTMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a ↦ if a = 0 then 1 else Complex.exp (Complex.I * (Real.pi / 4))

theorem rxMat_mul (θ₁ θ₂ : ℝ) : rxMat θ₁ * rxMat θ₂ = rxMat (θ₁ + θ₂) := by
  ext a b
  have hadd : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  simp only [Matrix.mul_apply, sum_zmod_two, rxMat, Matrix.of_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, hadd, Real.cos_add, Real.sin_add,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  · linear_combination ((Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ)) * Complex.I_sq
  · ring
  · ring
  · linear_combination ((Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ)) * Complex.I_sq

theorem rxMat_zero : rxMat 0 = 1 := by
  ext a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [rxMat]

theorem rxMat_conjTranspose (θ : ℝ) : (rxMat θ)ᴴ = rxMat (-θ) := by
  ext a b
  have hneg : (-θ) / 2 = -(θ / 2) := by ring
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [rxMat, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, hneg, Real.cos_neg, Real.sin_neg, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_neg, mul_neg, neg_mul]

theorem rxMat_mem_unitaryGroup (θ : ℝ) : rxMat θ ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change rxMat θ * (rxMat θ)ᴴ = 1
  rw [rxMat_conjTranspose, rxMat_mul, add_neg_cancel, rxMat_zero]

theorem rzMat_mul (θ₁ θ₂ : ℝ) : rzMat θ₁ * rzMat θ₂ = rzMat (θ₁ + θ₂) := by
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, rzMat, Matrix.diagonal_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
      ← Complex.exp_add]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

theorem rzMat_zero : rzMat 0 = 1 := by
  ext a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [rzMat]

theorem rzMat_conjTranspose (θ : ℝ) : (rzMat θ)ᴴ = rzMat (-θ) := by
  ext a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp only [rzMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte,
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_neg, map_div₀,
      Complex.conj_ofReal, map_ofNat]
    congr 1; push_cast; ring
  · simp [rzMat]
  · simp [rzMat]
  · simp only [rzMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte,
      one_ne_zero, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_div₀,
      Complex.conj_ofReal, map_ofNat]
    congr 1; push_cast; ring

theorem rzMat_mem_unitaryGroup (θ : ℝ) : rzMat θ ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change rzMat θ * (rzMat θ)ᴴ = 1
  rw [rzMat_conjTranspose, rzMat_mul, add_neg_cancel, rzMat_zero]

theorem hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, Matrix.star_apply, hadamardMat, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Complex.star_def]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [↓reduceIte, zero_ne_one, and_false, and_true, mul_one, mul_neg, neg_mul, neg_neg,
      map_neg, map_inv₀, Complex.conj_ofReal, Matrix.one_apply_eq,
      Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero]
  · linear_combination inv_sqrt_two_mul_self_mul_two
  · ring
  · ring
  · linear_combination inv_sqrt_two_mul_self_mul_two

theorem phaseSMat_mem_unitaryGroup : phaseSMat ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, Matrix.star_apply, phaseSMat, Matrix.diagonal_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

theorem phaseTMat_mem_unitaryGroup : phaseTMat ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hnorm : Complex.exp (Complex.I * (Real.pi / 4)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (Real.pi / 4))) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : Complex.I * ((Real.pi : ℂ) / 4) +
        (starRingEnd ℂ) (Complex.I * ((Real.pi : ℂ) / 4)) = 0 := by
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    rw [h0, Complex.exp_zero]
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, Matrix.star_apply, phaseTMat, Matrix.diagonal_apply,
    Complex.star_def]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [hnorm]

/-- Single-qubit `R_x(θ)` gate on qubit `q : ι`. -/
def rxGate (q : ι) (θ : ℝ) : QubitUnitary ι :=
  embedSingleQubit q ⟨rxMat θ, rxMat_mem_unitaryGroup θ⟩

/-- Single-qubit `R_z(θ)` gate on qubit `q : ι`. -/
def rzGate (q : ι) (θ : ℝ) : QubitUnitary ι :=
  embedSingleQubit q ⟨rzMat θ, rzMat_mem_unitaryGroup θ⟩

/-- Single-qubit Euler rotation `R_q = R_x(γ) R_z(β) R_x(α)` on qubit `q : ι`
(`main.tex:126`). -/
def eulerGate (q : ι) (α β γ : ℝ) : QubitUnitary ι :=
  rxGate q γ * rzGate q β * rxGate q α

/-- Single-qubit Hadamard gate `H_q` on qubit `q : ι`. -/
def hadamardGate (q : ι) : QubitUnitary ι :=
  embedSingleQubit q ⟨hadamardMat, hadamardMat_mem_unitaryGroup⟩

/-- Single-qubit phase gate `S_q = diag(1, i)` on qubit `q : ι`. -/
def phaseSGate (q : ι) : QubitUnitary ι :=
  embedSingleQubit q ⟨phaseSMat, phaseSMat_mem_unitaryGroup⟩

/-- Single-qubit `T` gate `T_q = diag(1, e^{iπ/4})` on qubit `q : ι`. -/
def phaseTGate (q : ι) : QubitUnitary ι :=
  embedSingleQubit q ⟨phaseTMat, phaseTMat_mem_unitaryGroup⟩

/-- Single-qubit Pauli-`X` (NOT) gate `X_q` on qubit `q : ι`. -/
def pauliXGate (q : ι) : QubitUnitary ι :=
  pauliToUnitary (PauliOp.pauliX (Pi.single q 1))

/-- Single-qubit Pauli-`Z` gate `Z_q` on qubit `q : ι`. -/
def pauliZGate (q : ι) : QubitUnitary ι :=
  pauliToUnitary (PauliOp.pauliZ (Pi.single q 1))

theorem rxGate_add (q : ι) (θ₁ θ₂ : ℝ) :
    rxGate q (θ₁ + θ₂) = rxGate q θ₁ * rxGate q θ₂ := by
  rw [rxGate, rxGate, rxGate, ← map_mul]
  congr 1; exact Subtype.ext (rxMat_mul θ₁ θ₂).symm

theorem rxGate_zero (q : ι) : rxGate q 0 = 1 := by
  rw [rxGate, ← map_one (embedSingleQubit q)]
  congr 1; exact Subtype.ext rxMat_zero

theorem rxGate_neg (q : ι) (θ : ℝ) : rxGate q (-θ) = (rxGate q θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rxGate_add, neg_add_cancel, rxGate_zero]

theorem rzGate_add (q : ι) (θ₁ θ₂ : ℝ) :
    rzGate q (θ₁ + θ₂) = rzGate q θ₁ * rzGate q θ₂ := by
  rw [rzGate, rzGate, rzGate, ← map_mul]
  congr 1; exact Subtype.ext (rzMat_mul θ₁ θ₂).symm

theorem rzGate_zero (q : ι) : rzGate q 0 = 1 := by
  rw [rzGate, ← map_one (embedSingleQubit q)]
  congr 1; exact Subtype.ext rzMat_zero

theorem rzGate_neg (q : ι) (θ : ℝ) : rzGate q (-θ) = (rzGate q θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rzGate_add, neg_add_cancel, rzGate_zero]

theorem phaseTGate_apply (q : ι) (u v : ι → ZMod 2) :
    (phaseTGate q : Matrix _ _ ℂ) u v =
      if u = v then (if u q = 0 then 1 else Complex.exp (Complex.I * (Real.pi / 4))) else 0 := by
  change embedSingleQubitMat q phaseTMat u v = _
  have hiff : u = v ↔ ((∀ j, j ≠ q → u j = v j) ∧ u q = v q) := by
    constructor
    · intro h; subst h; exact ⟨fun _ _ ↦ rfl, rfl⟩
    · rintro ⟨hoff, hq⟩; ext j
      by_cases hj : j = q
      · rw [hj]; exact hq
      · exact hoff j hj
  by_cases hoff : ∀ j, j ≠ q → u j = v j
  · rw [embedSingleQubitMat_apply_of_agree hoff]
    simp only [phaseTMat, Matrix.diagonal_apply]
    by_cases hq : u q = v q
    · have huv : u = v := hiff.mpr ⟨hoff, hq⟩
      simp [huv]
    · have huv : u ≠ v := fun h ↦ hq (hiff.mp h).2
      simp [hq, huv]
  · rw [embedSingleQubitMat_apply_of_not_agree hoff]
    have huv : u ≠ v := fun h ↦ hoff (hiff.mp h).1
    simp [huv]

/-- Two-qubit controlled-`Z` gate `CZ_{q₁, q₂}` sending `|x⟩ ↦ (-1)^{x_{q₁} x_{q₂}} |x⟩`
(`main.tex:124`). -/
def czGate {q₁ q₂ : ι} (_ : q₁ ≠ q₂) : QubitUnitary ι :=
  ⟨Matrix.diagonal fun x : ι → ZMod 2 ↦ (-1 : ℂ) ^ (x q₁ * x q₂).val, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [Matrix.mul_apply, Matrix.diagonal_apply, ← mul_pow]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, huv, Ne.symm huv]⟩

theorem czGate_apply {q₁ q₂ : ι} (h : q₁ ≠ q₂) (u v : ι → ZMod 2) :
    (czGate h : Matrix _ _ ℂ) u v = if u = v then (-1 : ℂ) ^ (u q₁ * u q₂).val else 0 := by
  simp [czGate, Matrix.diagonal_apply]

/-- Two-qubit controlled-NOT gate `CNOT_{ctrl → tgt}` sending
`|x⟩ ↦ |x with tgt ↦ x tgt + x ctrl⟩`. -/
def cnotGate {ctrl tgt : ι} (h : ctrl ≠ tgt) : QubitUnitary ι :=
  ⟨Matrix.of fun u v ↦ if u = Function.update v tgt (v tgt + v ctrl) then 1 else 0, by
    have hinv : ∀ x : ι → ZMod 2,
        Function.update (Function.update x tgt (x tgt + x ctrl)) tgt
          (Function.update x tgt (x tgt + x ctrl) tgt +
            Function.update x tgt (x tgt + x ctrl) ctrl) = x := by
      intro x; ext j
      by_cases hj : j = tgt
      · subst hj
        simp only [Function.update_self, Function.update_of_ne h]
        have : ∀ a b : ZMod 2, a + b + b = a := by decide
        exact this _ _
      · simp [hj]
    rw [Matrix.mem_unitaryGroup_iff]
    ext u w
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    let v₀ := Function.update u tgt (u tgt + u ctrl)
    have hiff : ∀ x y : ι → ZMod 2,
        (x = Function.update y tgt (y tgt + y ctrl)) ↔
          (y = Function.update x tgt (x tgt + x ctrl)) := fun x y ↦
      ⟨fun hxy ↦ by rw [hxy, hinv], fun hyx ↦ by rw [hyx, hinv]⟩
    rw [Finset.sum_eq_single v₀]
    · have h1 : u = Function.update v₀ tgt (v₀ tgt + v₀ ctrl) := (hiff u v₀).mpr rfl
      simp only [h1, ↓reduceIte, one_mul, Matrix.star_apply]
      by_cases huw : u = w
      · subst huw; simp [h1]
      · have hne : w ≠ Function.update v₀ tgt (v₀ tgt + v₀ ctrl) := by rwa [← h1, ne_comm]
        simp [hne, Ne.symm hne]
    · intro v _ hv
      have hne : u ≠ Function.update v tgt (v tgt + v ctrl) := fun heq ↦ hv ((hiff u v).mp heq)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim⟩

theorem cnotGate_apply {ctrl tgt : ι} (h : ctrl ≠ tgt) (u v : ι → ZMod 2) :
    (cnotGate h : Matrix _ _ ℂ) u v =
      if u = Function.update v tgt (v tgt + v ctrl) then 1 else 0 := by
  rfl

/-- General criterion: an embedded single-qubit unitary `embedSingleQubit q G` is Clifford
whenever `G` conjugates `X` and `Z` into single-qubit Paulis (up to nonzero scalar). -/
theorem isClifford_embedSingleQubit (q : ι) (G : Matrix.unitaryGroup (ZMod 2) ℂ)
    (hX : ∃ (c : ℂ) (a b : ZMod 2), c ≠ 0 ∧
      (G : Matrix _ _ ℂ) * pauliX1 * (G : Matrix _ _ ℂ)ᴴ =
        c • (if a = 0 then (if b = 0 then 1 else pauliZ1)
             else (if b = 0 then pauliX1 else pauliY1)))
    (hZ : ∃ (c : ℂ) (a b : ZMod 2), c ≠ 0 ∧
      (G : Matrix _ _ ℂ) * pauliZ1 * (G : Matrix _ _ ℂ)ᴴ =
        c • (if a = 0 then (if b = 0 then 1 else pauliZ1)
             else (if b = 0 then pauliX1 else pauliY1))) :
    IsClifford (embedSingleQubit q G) := by
  rw [isClifford_iff]
  have hsingle : ∀ a b : ZMod 2,
      MapsToPauli (embedSingleQubit q G) (Pi.single q (a, b)) := by
    have hlocal (a b : ZMod 2) :
        embedSingleQubitMat q
          (if a = 0 then (if b = 0 then 1 else pauliZ1)
           else (if b = 0 then pauliX1 else pauliY1)) =
          (pauliOfSymplectic (Pi.single q (a, b))).toMatrix := by
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
      · simp only [↓reduceIte, embedSingleQubitMat_one]
        have h0 : (Pi.single q ((0 : ZMod 2), (0 : ZMod 2)) : ι → ZMod 2 × ZMod 2) = 0 := by
          ext j <;> by_cases hj : j = q <;> simp [hj]
        rw [h0, pauliOfSymplectic_zero, PauliOp.toMatrix_one]
      · simp only [↓reduceIte, one_ne_zero]
        rw [embedSingleQubitMat_pauliZ1]
        congr 1
        ext j
        · rw [PauliOp.phase_pauliZ, pauliOfSymplectic_phase]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : k = q <;> simp [hk]
        · by_cases hj : j = q <;> simp [pauliOfSymplectic_xVec, hj]
        · by_cases hj : j = q <;> simp [pauliOfSymplectic_zVec, hj]
      · simp only [one_ne_zero, ↓reduceIte]
        rw [embedSingleQubitMat_pauliX1]
        congr 1
        ext j
        · rw [PauliOp.phase_pauliX, pauliOfSymplectic_phase]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : k = q <;> simp [hk]
        · by_cases hj : j = q <;> simp [pauliOfSymplectic_xVec, hj]
        · by_cases hj : j = q <;> simp [pauliOfSymplectic_zVec, hj]
      · simp only [one_ne_zero, ↓reduceIte]
        exact embedSingleQubitMat_pauliY1 q
    have h10 : MapsToPauli (embedSingleQubit q G) (Pi.single q (1, 0)) := by
      rw [mapsToPauli_iff]
      obtain ⟨c, a', b', hc, hmat⟩ := hX
      refine ⟨c, Pi.single q (a', b'), hc, ?_⟩
      rw [pauliConjugate_eq, coe_embedSingleQubit, embedSingleQubitMat_conjTranspose,
        ← hlocal 1 0]
      simp only [one_ne_zero, ↓reduceIte]
      rw [← embedSingleQubitMat_mul, ← embedSingleQubitMat_mul, hmat,
        embedSingleQubitMat_smul, hlocal a' b']
    have h01 : MapsToPauli (embedSingleQubit q G) (Pi.single q (0, 1)) := by
      rw [mapsToPauli_iff]
      obtain ⟨c, a', b', hc, hmat⟩ := hZ
      refine ⟨c, Pi.single q (a', b'), hc, ?_⟩
      rw [pauliConjugate_eq, coe_embedSingleQubit, embedSingleQubitMat_conjTranspose,
        ← hlocal 0 1]
      simp only [↓reduceIte, one_ne_zero]
      rw [← embedSingleQubitMat_mul, ← embedSingleQubitMat_mul, hmat,
        embedSingleQubitMat_smul, hlocal a' b']
    intro a b
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · have h0 : (Pi.single q ((0 : ZMod 2), (0 : ZMod 2)) : ι → ZMod 2 × ZMod 2) = 0 := by
        ext j <;> by_cases hj : j = q <;> simp [hj]
      rw [h0, ← mem_unitaryStabilizerGroup_iff]
      exact (unitaryStabilizerGroup (embedSingleQubit q G)).zero_mem
    · exact h01
    · exact h10
    · have hadd : (Pi.single q ((1 : ZMod 2), (1 : ZMod 2)) : ι → ZMod 2 × ZMod 2) =
          Pi.single q (1, 0) + Pi.single q (0, 1) := by
        ext j <;> by_cases hj : j = q <;> simp [hj]
      rw [hadd, ← mem_unitaryStabilizerGroup_iff]
      exact (unitaryStabilizerGroup (embedSingleQubit q G)).add_mem
        (mem_unitaryStabilizerGroup_iff.mpr h10) (mem_unitaryStabilizerGroup_iff.mpr h01)
  intro v
  let vq : ι → ZMod 2 × ZMod 2 := Pi.single q (v q)
  let vrest : ι → ZMod 2 × ZMod 2 := Function.update v q (0, 0)
  have hv_eq : v = vq + vrest := by
    ext j <;> by_cases hj : j = q <;> simp [vq, vrest, hj]
  rw [hv_eq, ← mem_unitaryStabilizerGroup_iff]
  refine (unitaryStabilizerGroup (embedSingleQubit q G)).add_mem
    (mem_unitaryStabilizerGroup_iff.mpr (hsingle (v q).1 (v q).2)) ?_
  rw [mem_unitaryStabilizerGroup_iff, mapsToPauli_iff]
  refine ⟨1, vrest, one_ne_zero, ?_⟩
  rw [one_smul, pauliConjugate_eq, coe_embedSingleQubit]
  have hx : (pauliOfSymplectic vrest).xVec q = 0 := by simp [pauliOfSymplectic_xVec, vrest]
  have hz : (pauliOfSymplectic vrest).zVec q = 0 := by simp [pauliOfSymplectic_zVec, vrest]
  rw [embedSingleQubitMat_comm_pauli_of_zero q _ hx hz, Matrix.mul_assoc,
    embedSingleQubitMat_conjTranspose, ← embedSingleQubitMat_mul]
  have hG : (G : Matrix (ZMod 2) (ZMod 2) ℂ) * (G : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp G.2
  rw [hG, embedSingleQubitMat_one, Matrix.mul_one]

/-- Hadamard gate `H_q` is a Clifford unitary. -/
theorem isClifford_hadamardGate (q : ι) : IsClifford (hadamardGate q) := by
  refine isClifford_embedSingleQubit q ⟨hadamardMat, hadamardMat_mem_unitaryGroup⟩ ?_ ?_
  · refine ⟨1, 0, 1, one_ne_zero, ?_⟩
    ext a b
    simp only [↓reduceIte, one_ne_zero, Matrix.mul_apply, sum_zmod_two,
      Matrix.conjTranspose_apply, hadamardMat, pauliX1, pauliZ1, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Complex.star_def]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_add, zmod2_one_add_one, zmod2_val_one,
        ZMod.val_zero, pow_zero, pow_one, and_false, and_true, mul_one, mul_zero,
        add_zero, mul_neg, neg_mul, map_neg, map_inv₀, Complex.conj_ofReal]
    · linear_combination inv_sqrt_two_mul_self_mul_two
    · ring
    · ring
    · linear_combination -inv_sqrt_two_mul_self_mul_two
  · refine ⟨1, 1, 0, one_ne_zero, ?_⟩
    ext a b
    simp only [↓reduceIte, one_ne_zero, Matrix.mul_apply, sum_zmod_two,
      Matrix.conjTranspose_apply, hadamardMat, pauliX1, pauliZ1, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Complex.star_def]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_add, zmod2_one_add_one, zmod2_val_one,
        ZMod.val_zero, pow_zero, pow_one, and_false, and_true, mul_one, mul_zero,
        add_zero, mul_neg, neg_mul, neg_neg, map_neg, map_inv₀, Complex.conj_ofReal]
    · ring
    · linear_combination inv_sqrt_two_mul_self_mul_two
    · linear_combination inv_sqrt_two_mul_self_mul_two
    · ring

/-- Phase gate `S_q` is a Clifford unitary. -/
theorem isClifford_phaseSGate (q : ι) : IsClifford (phaseSGate q) := by
  refine isClifford_embedSingleQubit q ⟨phaseSMat, phaseSMat_mem_unitaryGroup⟩ ?_ ?_
  · refine ⟨1, 1, 1, one_ne_zero, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, sum_zmod_two, Matrix.conjTranspose_apply, phaseSMat,
      pauliX1, pauliY1, Matrix.diagonal_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [zmod2_one_add_one, zmod2_val_one]
  · refine ⟨1, 0, 1, one_ne_zero, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, sum_zmod_two, Matrix.conjTranspose_apply, phaseSMat,
      pauliZ1, Matrix.diagonal_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [zmod2_val_one]

/-- Controlled-`Z` gate `CZ_{q₁, q₂}` is a Clifford unitary (`main.tex:124-127`). -/
theorem isClifford_czGate {q₁ q₂ : ι} (h : q₁ ≠ q₂) : IsClifford (czGate h) := by
  rw [isClifford_iff]
  intro v
  rw [mapsToPauli_iff]
  let w : ι → ZMod 2 × ZMod 2 := fun j ↦
    if j = q₁ then ((v q₁).1, (v q₁).2 + (v q₂).1)
    else if j = q₂ then ((v q₂).1, (v q₂).2 + (v q₁).1)
    else v j
  let α : ZMod 4 := (pauliOfSymplectic v).phase - (pauliOfSymplectic w).phase
  let c : ℂ := (-1 : ℂ) ^ ((v q₁).1 * (v q₂).1).val * Complex.I ^ α.val
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ Complex.I_ne_zero)
  refine ⟨c, w, hc, ?_⟩
  ext u x
  simp only [pauliConjugate_eq, Matrix.mul_apply, czGate_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Ne.symm hy])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single u (fun y _ hy ↦ by simp [Ne.symm hy])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, star_pow, star_neg, star_one, PauliOp.toMatrix_apply]
  have hxw : (pauliOfSymplectic w).xVec = (pauliOfSymplectic v).xVec := by
    ext j
    by_cases h1 : j = q₁
    · rw [h1]; simp [pauliOfSymplectic_xVec, w]
    · by_cases h2 : j = q₂
      · rw [h2]; simp [pauliOfSymplectic_xVec, w, h.symm]
      · simp [pauliOfSymplectic_xVec, w, h1, h2]
  rw [hxw]
  by_cases hux : u = x + (pauliOfSymplectic v).xVec
  · subst hux
    simp only [↓reduceIte]
    have hI : Complex.I ^ (pauliOfSymplectic v).phase.val =
        Complex.I ^ α.val * Complex.I ^ (pauliOfSymplectic w).phase.val := by
      have hph : (pauliOfSymplectic v).phase = α + (pauliOfSymplectic w).phase := by simp [α]
      have hIadd : ∀ a b : ZMod 4, (Complex.I : ℂ) ^ (a + b).val =
          Complex.I ^ a.val * Complex.I ^ b.val := by
        intro a b
        have hmod : ∀ n : ℕ, (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := fun n ↦ by
          conv_lhs => rw [← Nat.div_add_mod n 4]
          rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
        rw [← pow_add, hmod (a + b).val, hmod (a.val + b.val)]
        congr 1; revert a b; decide
      rw [hph, hIadd]
    have hneg_add : ∀ a b : ZMod 2,
        (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := fun a b ↦ by
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        simp [zmod2_val_one, zmod2_one_add_one]
    have hbilin :
        ((-1 : ℂ) ^ (((x + (pauliOfSymplectic v).xVec) q₁ *
            (x + (pauliOfSymplectic v).xVec) q₂).val)) *
          ((-1 : ℂ) ^ (x q₁ * x q₂).val) =
        (-1 : ℂ) ^ ((v q₁).1 * (v q₂).1).val *
          ((-1 : ℂ) ^ ((v q₂).1 * x q₁).val * (-1 : ℂ) ^ ((v q₁).1 * x q₂).val) := by
      have hx1 : (pauliOfSymplectic v).xVec q₁ = (v q₁).1 := pauliOfSymplectic_xVec v q₁
      have hx2 : (pauliOfSymplectic v).xVec q₂ = (v q₂).1 := pauliOfSymplectic_xVec v q₂
      simp only [Pi.add_apply, hx1, hx2, ← hneg_add]
      congr 2
      have hring : ∀ a b c d : ZMod 2, (a + b) * (c + d) + a * c = b * d + (d * a + b * c) := by
        decide
      exact hring _ _ _ _
    have hprod_w :
        (∏ j : ι, (-1 : ℂ) ^ ((pauliOfSymplectic w).zVec j * x j).val) =
          ((-1 : ℂ) ^ ((v q₂).1 * x q₁).val * (-1 : ℂ) ^ ((v q₁).1 * x q₂).val) *
            ∏ j : ι, (-1 : ℂ) ^ ((pauliOfSymplectic v).zVec j * x j).val := by
      have hterm : ∀ j : ι,
          (-1 : ℂ) ^ ((pauliOfSymplectic w).zVec j * x j).val =
            (if j = q₁ then (-1 : ℂ) ^ ((v q₂).1 * x q₁).val
             else if j = q₂ then (-1 : ℂ) ^ ((v q₁).1 * x q₂).val
             else 1) * (-1 : ℂ) ^ ((pauliOfSymplectic v).zVec j * x j).val := by
        intro j
        by_cases h1 : j = q₁
        · rw [h1]
          have hw1 : (pauliOfSymplectic w).zVec q₁ = (v q₁).2 + (v q₂).1 := by
            simp [pauliOfSymplectic_zVec, w]
          have hv1 : (pauliOfSymplectic v).zVec q₁ = (v q₁).2 := pauliOfSymplectic_zVec v q₁
          simp only [↓reduceIte]
          rw [hw1, hv1, add_mul, hneg_add, mul_comm]
        · by_cases h2 : j = q₂
          · rw [h2]
            have hw2 : (pauliOfSymplectic w).zVec q₂ = (v q₂).2 + (v q₁).1 := by
              simp [pauliOfSymplectic_zVec, w, h.symm]
            have hv2 : (pauliOfSymplectic v).zVec q₂ = (v q₂).2 := pauliOfSymplectic_zVec v q₂
            simp only [h.symm, ↓reduceIte]
            rw [hw2, hv2, add_mul, hneg_add, mul_comm]
          · have hwj : (pauliOfSymplectic w).zVec j = (pauliOfSymplectic v).zVec j := by
              simp [pauliOfSymplectic_zVec, w, h1, h2]
            simp only [h1, h2, ↓reduceIte, one_mul, hwj]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₁)]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.prod_eq_single q₂]
      · simp [h.symm]
      · intro j hjmem hj2
        have hj1 : j ≠ q₁ := (Finset.mem_erase.mp hjmem).1
        simp [hj1, hj2]
      · intro hmem
        exact (hmem (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ q₂⟩)).elim
    rw [hprod_w, hI]
    simp only [c]
    linear_combination
      (Complex.I ^ α.val * Complex.I ^ (pauliOfSymplectic w).phase.val *
        ∏ j : ι, (-1 : ℂ) ^ ((pauliOfSymplectic v).zVec j * x j).val) * hbilin
  · simp [hux]

/-- Identity `CNOT_{ctrl → tgt} = H_{tgt} CZ_{ctrl, tgt} H_{tgt}`. -/
theorem cnotGate_eq_hadamard_cz_hadamard {ctrl tgt : ι} (h : ctrl ≠ tgt) :
    cnotGate h = hadamardGate tgt * czGate h * hadamardGate tgt := by
  ext u w
  simp only [cnotGate_apply, Submonoid.coe_mul, hadamardGate, coe_embedSingleQubit,
    Matrix.mul_apply, czGate_apply]
  have hinner (x : ι → ZMod 2) :
      (∑ y : ι → ZMod 2,
        embedSingleQubitMat tgt hadamardMat u y *
          if y = x then (-1 : ℂ) ^ (y ctrl * y tgt).val else 0) =
      embedSingleQubitMat tgt hadamardMat u x * (-1 : ℂ) ^ (x ctrl * x tgt).val := by
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte]
  simp_rw [hinner]
  by_cases hoff : ∀ j, j ≠ tgt → u j = w j
  · have hsub :
        (∑ x ∈ Finset.image (Function.update u tgt) Finset.univ,
          embedSingleQubitMat tgt hadamardMat u x * (-1 : ℂ) ^ (x ctrl * x tgt).val *
            embedSingleQubitMat tgt hadamardMat x w) =
        ∑ x : ι → ZMod 2,
          embedSingleQubitMat tgt hadamardMat u x * (-1 : ℂ) ^ (x ctrl * x tgt).val *
            embedSingleQubitMat tgt hadamardMat x w := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      have hnot : ¬ ∀ j, j ≠ tgt → u j = x j := by
        intro hux; apply hx
        refine Finset.mem_image.mpr ⟨x tgt, Finset.mem_univ _, ?_⟩
        ext j
        by_cases hj : j = tgt
        · subst hj; simp
        · simp [hj, hux j hj]
      rw [embedSingleQubitMat_apply_of_not_agree hnot, zero_mul, zero_mul]
    rw [← hsub, Finset.sum_image (fun a _ b _ hab ↦ by simpa using congrFun hab tgt)]
    have hterm : ∀ a : ZMod 2,
        embedSingleQubitMat tgt hadamardMat u (Function.update u tgt a) *
          (-1 : ℂ) ^ ((Function.update u tgt a ctrl) * (Function.update u tgt a tgt)).val *
          embedSingleQubitMat tgt hadamardMat (Function.update u tgt a) w =
        hadamardMat (u tgt) a * (-1 : ℂ) ^ (w ctrl * a).val * hadamardMat a (w tgt) := by
      intro a
      have h1 : ∀ j, j ≠ tgt → u j = Function.update u tgt a j := fun j hj ↦ by simp [hj]
      have h2 : ∀ j, j ≠ tgt → Function.update u tgt a j = w j := fun j hj ↦ by simp [hj, hoff j hj]
      rw [embedSingleQubitMat_apply_of_agree h1, embedSingleQubitMat_apply_of_agree h2,
        Function.update_self, Function.update_of_ne h, hoff ctrl h]
    simp_rw [hterm]
    have heq_iff : (u = Function.update w tgt (w tgt + w ctrl)) ↔ u tgt = w tgt + w ctrl := by
      constructor
      · intro heq; simpa using congrFun heq tgt
      · intro ht; ext j
        by_cases hj : j = tgt
        · subst hj; simpa using ht
        · simp [hj, hoff j hj]
    rw [if_congr heq_iff rfl rfl, sum_zmod_two]
    rcases zmod2_cases (u tgt) with hu | hu <;> rcases zmod2_cases (w tgt) with hw | hw <;>
      rcases zmod2_cases (w ctrl) with hc | hc <;>
      simp only [hu, hw, hc, hadamardMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        zmod2_one_add_one, zmod2_val_one, ZMod.val_zero, zero_add, add_zero, mul_zero, mul_one,
        pow_zero, pow_one, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, and_true, mul_neg,
        neg_mul, neg_neg] <;>
      first | linear_combination -inv_sqrt_two_mul_self_mul_two
            | linear_combination inv_sqrt_two_mul_self_mul_two
            | ring
  · have hne : u ≠ Function.update w tgt (w tgt + w ctrl) := by
      intro heq; apply hoff; intro j hj
      have := congrFun heq j
      simpa [hj] using this
    simp only [hne, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : ∀ j, j ≠ tgt → u j = x j
    · have h2 : ¬ ∀ j, j ≠ tgt → x j = w j := fun h2 ↦
        hoff fun j hj ↦ (h1 j hj).trans (h2 j hj)
      rw [embedSingleQubitMat_apply_of_not_agree h2, mul_zero]
    · rw [embedSingleQubitMat_apply_of_not_agree h1, zero_mul, zero_mul]

/-- Controlled-NOT gate `CNOT_{ctrl → tgt}` is a Clifford unitary. -/
theorem isClifford_cnotGate {ctrl tgt : ι} (h : ctrl ≠ tgt) : IsClifford (cnotGate h) := by
  rw [cnotGate_eq_hadamard_cz_hadamard h]
  exact isClifford_mul (isClifford_mul (isClifford_hadamardGate tgt) (isClifford_czGate h))
    (isClifford_hadamardGate tgt)

theorem eulerGate_eq (q : ι) (α β γ : ℝ) :
    eulerGate q α β γ = rxGate q γ * rzGate q β * rxGate q α := by
  rfl

theorem pauliXGate_eq (q : ι) :
    pauliXGate q = pauliToUnitary (PauliOp.pauliX (Pi.single q 1)) := by
  rfl

theorem isClifford_pauliXGate (q : ι) : IsClifford (pauliXGate q) := by
  rw [pauliXGate_eq]
  exact isClifford_pauliToUnitary _

/-- Single-qubit `R_x(π/2)` gate is Clifford (`main.tex:127`). -/
theorem isClifford_rxGate_pi_div_two (q : ι) : IsClifford (rxGate q (Real.pi / 2)) := by
  have h4 : (Real.pi / 2 : ℝ) / 2 = Real.pi / 4 := by ring
  have hsq : ((Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2 : ℂ)) * 2 = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination (1 / 2 : ℂ) * h2
  refine isClifford_embedSingleQubit q
    ⟨rxMat (Real.pi / 2), rxMat_mem_unitaryGroup (Real.pi / 2)⟩ ?_ ?_
  · refine ⟨1, 1, 0, one_ne_zero, ?_⟩
    ext a b
    simp only [↓reduceIte, one_ne_zero, Matrix.mul_apply, sum_zmod_two,
      Matrix.conjTranspose_apply, rxMat, pauliX1, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, h4, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.star_def]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_add, zmod2_one_add_one,
        Complex.ofReal_div, Complex.ofReal_ofNat, map_mul, map_neg, map_div₀, Complex.conj_I,
        Complex.conj_ofReal, map_ofNat, mul_one, mul_zero, add_zero, neg_mul]
    · ring
    · linear_combination hsq - ((Real.sqrt 2 : ℂ) / 2) ^ 2 * Complex.I_sq
    · linear_combination hsq - ((Real.sqrt 2 : ℂ) / 2) ^ 2 * Complex.I_sq
    · ring
  · refine ⟨-1, 1, 1, by norm_num, ?_⟩
    ext a b
    simp only [↓reduceIte, one_ne_zero, Matrix.mul_apply, sum_zmod_two,
      Matrix.conjTranspose_apply, rxMat, pauliZ1, pauliY1, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, h4, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.star_def]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_add, zmod2_one_add_one,
        zmod2_val_one, ZMod.val_zero, pow_zero, pow_one, Complex.ofReal_div,
        Complex.ofReal_ofNat, map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat, mul_one, mul_zero, add_zero, neg_mul]
    · linear_combination ((Real.sqrt 2 : ℂ) / 2) ^ 2 * Complex.I_sq
    · linear_combination Complex.I * hsq
    · linear_combination -Complex.I * hsq
    · linear_combination -((Real.sqrt 2 : ℂ) / 2) ^ 2 * Complex.I_sq

/-- Single-qubit `R_z(π/2)` gate is Clifford (equals `e^{-iπ/4} S_q`) (`main.tex:127`). -/
theorem isClifford_rzGate_pi_div_two (q : ι) : IsClifford (rzGate q (Real.pi / 2)) := by
  let c : ℂ := Complex.exp (-Complex.I * ((Real.pi : ℂ) / 4))
  have hc : ‖c‖ = 1 := by
    have h : -Complex.I * ((Real.pi : ℂ) / 4) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show c = Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) by exact congrArg Complex.exp h]
    exact Complex.norm_exp_ofReal_mul_I _
  have hmat : rzMat (Real.pi / 2) = c • phaseSMat := by
    ext a b
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · simp only [rzMat, phaseSMat, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
        smul_eq_mul, mul_one, c]
      congr 1; push_cast; ring
    · simp [rzMat, phaseSMat]
    · simp [rzMat, phaseSMat]
    · simp only [rzMat, phaseSMat, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
        one_ne_zero, smul_eq_mul]
      have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      calc Complex.exp (Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2))
          = Complex.exp (-Complex.I * ((Real.pi : ℂ) / 4) +
              ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
        _ = c * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.exp_add]
        _ = c * Complex.I := by rw [← hI]
  have hgate : rzGate q (Real.pi / 2) = smulUnitUnitary c hc (phaseSGate q) := by
    apply Subtype.ext
    rw [coe_smulUnitUnitary]
    change embedSingleQubitMat q (rzMat (Real.pi / 2)) =
      c • embedSingleQubitMat q phaseSMat
    rw [hmat, embedSingleQubitMat_smul]
  rw [hgate]
  exact isClifford_smulUnit c hc (isClifford_phaseSGate q)

theorem pauliZGate_eq (q : ι) :
    pauliZGate q = pauliToUnitary (PauliOp.pauliZ (Pi.single q 1)) := by
  rfl

/-- Coordinate action of `H_q` on any state `ψ ∈ QubitHilbert ι`. -/
theorem applyUnitary_hadamardGate_ofLp (q : ι) (ψ : QubitHilbert ι) (z : ι → ZMod 2) :
    (applyUnitary (hadamardGate q) ψ).ofLp z =
      (Real.sqrt 2 : ℂ)⁻¹ *
        (ψ.ofLp (Function.update z q 0) +
          (-1 : ℂ) ^ (z q).val * ψ.ofLp (Function.update z q 1)) := by
  rw [applyUnitary_ofLp]
  change (embedSingleQubitMat q hadamardMat *ᵥ ψ.ofLp) z = _
  rw [Matrix.mulVec, dotProduct]
  let z0 : ι → ZMod 2 := Function.update z q 0
  let z1 : ι → ZMod 2 := Function.update z q 1
  have hz01 : z0 ≠ z1 := by
    intro h
    have hq := congrFun h q
    simp [z0, z1] at hq
  have hsub : (∑ v : ι → ZMod 2, embedSingleQubitMat q hadamardMat z v * ψ.ofLp v) =
      ∑ v ∈ ({z0, z1} : Finset (ι → ZMod 2)),
        embedSingleQubitMat q hadamardMat z v * ψ.ofLp v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    have hnot : ¬ (∀ j, j ≠ q → z j = v j) := by
      intro hagree
      apply hv
      rcases zmod2_cases (v q) with hvq | hvq
      · have hv0 : v = z0 := by
          ext j
          by_cases hj : j = q
          · subst hj; simp [z0, hvq]
          · simp [z0, hj, (hagree j hj).symm]
        rw [hv0]; exact Finset.mem_insert_self _ _
      · have hv1 : v = z1 := by
          ext j
          by_cases hj : j = q
          · subst hj; simp [z1, hvq]
          · simp [z1, hj, (hagree j hj).symm]
        rw [hv1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [embedSingleQubitMat_apply_of_not_agree hnot, zero_mul]
  rw [hsub, Finset.sum_pair hz01]
  have hag0 : ∀ j, j ≠ q → z j = z0 j := fun j hj ↦ by simp [z0, hj]
  have hag1 : ∀ j, j ≠ q → z j = z1 j := fun j hj ↦ by simp [z1, hj]
  rw [embedSingleQubitMat_apply_of_agree hag0, embedSingleQubitMat_apply_of_agree hag1]
  simp only [z0, z1, Function.update_self, hadamardMat, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  rcases zmod2_cases (z q) with hzq | hzq <;>
    simp only [hzq, ZMod.val_zero, zmod2_val_one, pow_zero, pow_one, zero_ne_one, and_false,
      and_true, ↓reduceIte, mul_one, mul_neg, one_mul]
  · ring
  · ring

/-- Coordinate action of `CNOT_{ctrl → tgt}` on any state `ψ ∈ QubitHilbert ι`. -/
theorem applyUnitary_cnotGate_ofLp {ctrl tgt : ι} (h : ctrl ≠ tgt) (ψ : QubitHilbert ι)
    (z : ι → ZMod 2) :
    (applyUnitary (cnotGate h) ψ).ofLp z =
      ψ.ofLp (Function.update z tgt (z tgt + z ctrl)) := by
  rw [applyUnitary_ofLp]
  change ((cnotGate h : Matrix _ _ ℂ) *ᵥ ψ.ofLp) z = _
  rw [Matrix.mulVec, dotProduct]
  let z' : ι → ZMod 2 := Function.update z tgt (z tgt + z ctrl)
  have hinv : ∀ v : ι → ZMod 2,
      z = Function.update v tgt (v tgt + v ctrl) ↔ v = z' := by
    intro v
    have hadd : ∀ a b : ZMod 2, a + b + b = a := by decide
    constructor
    · intro hz
      ext j
      by_cases hj : j = tgt
      · rw [hj]
        have h1 := congrFun hz tgt
        have h2 := congrFun hz ctrl
        simp only [Function.update_self, Function.update_of_ne h] at h1 h2
        simp only [z', Function.update_self, h1, h2]
        exact (hadd (v tgt) (v ctrl)).symm
      · have h1 := congrFun hz j
        simp only [Function.update_of_ne hj] at h1
        simp only [z', Function.update_of_ne hj, h1]
    · intro hv
      subst hv
      ext j
      by_cases hj : j = tgt
      · rw [hj]
        simp only [z', Function.update_self, Function.update_of_ne h]
        exact (hadd (z tgt) (z ctrl)).symm
      · simp only [z', Function.update_of_ne hj]
  rw [Finset.sum_eq_single z']
  · have h1 : z = Function.update z' tgt (z' tgt + z' ctrl) := (hinv z').mpr rfl
    have hite : (if z = Function.update z' tgt (z' tgt + z' ctrl) then (1 : ℂ) else 0) = 1 := by
      simp [← h1]
    change (if z = Function.update z' tgt (z' tgt + z' ctrl) then (1 : ℂ) else 0) *
      ψ.ofLp z' = ψ.ofLp z'
    rw [hite, one_mul]
  · intro v _ hv
    have hne : z ≠ Function.update v tgt (v tgt + v ctrl) := fun heq ↦ hv ((hinv v).mp heq)
    simp [cnotGate, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Any single-qubit gate on qubit `q` fixes any Pauli operator acting trivially on `q`. -/
theorem pauliConjugate_embedSingleQubit_of_zero (q : ι) (U : Matrix.unitaryGroup (ZMod 2) ℂ)
    {P : PauliOp ι} (hx : P.xVec q = 0) (hz : P.zVec q = 0) :
    pauliConjugate (embedSingleQubit q U) P = P.toMatrix := by
  rw [pauliConjugate_eq, coe_embedSingleQubit,
    embedSingleQubitMat_comm_pauli_of_zero q (U : Matrix _ _ ℂ) hx hz, Matrix.mul_assoc]
  have hU : (embedSingleQubit q U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
      (embedSingleQubit q U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ = 1 :=
    unitary_mul_conjTranspose (embedSingleQubit q U)
  rw [coe_embedSingleQubit] at hU
  rw [hU, Matrix.mul_one]

/-- `H_q X_q H_q† = Z_q`. -/
theorem pauliConjugate_hadamardGate_pauliX (q : ι) :
    pauliConjugate (hadamardGate q) (PauliOp.pauliX (Pi.single q 1)) =
      (PauliOp.pauliZ (Pi.single q 1)).toMatrix := by
  rw [pauliConjugate_eq, ← embedSingleQubitMat_pauliX1, ← embedSingleQubitMat_pauliZ1]
  change embedSingleQubitMat q hadamardMat * embedSingleQubitMat q pauliX1 *
      (embedSingleQubitMat q hadamardMat)ᴴ = embedSingleQubitMat q pauliZ1
  rw [embedSingleQubitMat_conjTranspose, ← embedSingleQubitMat_mul, ← embedSingleQubitMat_mul]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, Matrix.conjTranspose_apply, hadamardMat, pauliX1,
    pauliZ1, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Complex.star_def]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_add, zmod2_one_add_one,
      ZMod.val_zero, zmod2_val_one, pow_zero, pow_one, and_false, and_true, map_neg, map_inv₀,
      Complex.conj_ofReal, mul_one, mul_zero, add_zero, mul_neg, neg_mul]
  · linear_combination inv_sqrt_two_mul_self_mul_two
  · ring
  · ring
  · linear_combination -inv_sqrt_two_mul_self_mul_two

/-- `H_q Z_q H_q† = X_q`. -/
theorem pauliConjugate_hadamardGate_pauliZ (q : ι) :
    pauliConjugate (hadamardGate q) (PauliOp.pauliZ (Pi.single q 1)) =
      (PauliOp.pauliX (Pi.single q 1)).toMatrix := by
  rw [pauliConjugate_eq, ← embedSingleQubitMat_pauliZ1, ← embedSingleQubitMat_pauliX1]
  change embedSingleQubitMat q hadamardMat * embedSingleQubitMat q pauliZ1 *
      (embedSingleQubitMat q hadamardMat)ᴴ = embedSingleQubitMat q pauliX1
  rw [embedSingleQubitMat_conjTranspose, ← embedSingleQubitMat_mul, ← embedSingleQubitMat_mul]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, Matrix.conjTranspose_apply, hadamardMat, pauliZ1,
    pauliX1, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Complex.star_def]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_add, zmod2_one_add_one,
      ZMod.val_zero, zmod2_val_one, pow_zero, pow_one, and_false, and_true, map_neg, map_inv₀,
      Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_neg]
  · ring
  · linear_combination inv_sqrt_two_mul_self_mul_two
  · linear_combination inv_sqrt_two_mul_self_mul_two
  · ring

/-- `(H_q S_q†) Y_q (H_q S_q†)† = Z_q` (single-qubit Clifford rotation mapping `Y` to `Z`). -/
theorem pauliConjugate_hadamard_phaseS_inv_pauliY (q : ι) :
    pauliConjugate (hadamardGate q * (phaseSGate q)⁻¹) (pauliOfSymplectic (Pi.single q (1, 1))) =
      (PauliOp.pauliZ (Pi.single q 1)).toMatrix := by
  have hSinvY : pauliConjugate (phaseSGate q)⁻¹ (pauliOfSymplectic (Pi.single q (1, 1))) =
      (PauliOp.pauliX (Pi.single q 1)).toMatrix := by
    have hinv_coe : (((phaseSGate q)⁻¹ : QubitUnitary ι) : Matrix _ _ ℂ) =
        (embedSingleQubitMat q phaseSMat)ᴴ := Matrix.UnitaryGroup.inv_apply (phaseSGate q)
    rw [pauliConjugate_eq, hinv_coe, Matrix.conjTranspose_conjTranspose,
      embedSingleQubitMat_conjTranspose, ← embedSingleQubitMat_pauliY1,
      ← embedSingleQubitMat_pauliX1, ← embedSingleQubitMat_mul, ← embedSingleQubitMat_mul]
    congr 1
    ext a b
    simp only [Matrix.mul_apply, sum_zmod_two, Matrix.conjTranspose_apply, phaseSMat, pauliY1,
      pauliX1, Matrix.diagonal_apply, Matrix.of_apply, Complex.star_def]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [zmod2_one_add_one, zmod2_val_one]
  rw [pauliConjugate_mul_left, hSinvY, ← pauliConjugate_hadamardGate_pauliX q, pauliConjugate_eq]

/-- `CNOT_{ctrl → tgt} Z^z CNOT_{ctrl → tgt}† = Z^{update z ctrl (z ctrl + z tgt)}`. -/
theorem pauliConjugate_cnotGate_pauliZ {ctrl tgt : ι} (h : ctrl ≠ tgt) (z : ι → ZMod 2) :
    pauliConjugate (cnotGate h) (PauliOp.pauliZ z) =
      (PauliOp.pauliZ (Function.update z ctrl (z ctrl + z tgt))).toMatrix := by
  let f : (ι → ZMod 2) → (ι → ZMod 2) := fun x ↦ Function.update x tgt (x tgt + x ctrl)
  have hf_inv : ∀ x, f (f x) = x := by
    intro x; ext j
    by_cases hj : j = tgt
    · subst hj
      simp only [f, Function.update_self, Function.update_of_ne h]
      exact (by decide : ∀ a b : ZMod 2, a + b + b = a) _ _
    · simp only [f, Function.update_of_ne hj]
  have hprod_eq : ∀ u : ι → ZMod 2,
      (∏ j : ι, (-1 : ℂ) ^ (z j * (f u) j).val) =
        ∏ j : ι, (-1 : ℂ) ^ ((Function.update z ctrl (z ctrl + z tgt)) j * u j).val := by
    intro u
    have hneg_add : ∀ a b : ZMod 2,
        (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
      intro a b
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        simp [zmod2_one_add_one, zmod2_val_one]
    have hprod_sum : ∀ g : ι → ZMod 2,
        (∏ j : ι, (-1 : ℂ) ^ (g j).val) = (-1 : ℂ) ^ (∑ j : ι, g j).val := by
      intro g
      have hgen : ∀ s : Finset ι, (∏ j ∈ s, (-1 : ℂ) ^ (g j).val) =
          (-1 : ℂ) ^ (∑ j ∈ s, g j).val := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.sum_insert hat, hneg_add, ih]
      exact hgen Finset.univ
    rw [hprod_sum, hprod_sum]
    congr 2
    have hdiff : (∑ j : ι, z j * (f u) j) +
        (∑ j : ι, (Function.update z ctrl (z ctrl + z tgt)) j * u j) = 0 := by
      rw [← Finset.sum_add_distrib]
      have hsplit : (∑ j : ι, (z j * (f u) j +
          (Function.update z ctrl (z ctrl + z tgt)) j * u j)) =
          ∑ j ∈ ({ctrl, tgt} : Finset ι), (z j * (f u) j +
            (Function.update z ctrl (z ctrl + z tgt)) j * u j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hjc : j ≠ ctrl := fun heq ↦ hj (by rw [heq]; exact Finset.mem_insert_self _ _)
        have hjt : j ≠ tgt := fun heq ↦
          hj (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [f, Function.update_of_ne hjt, Function.update_of_ne hjc]
        exact (by decide : ∀ a : ZMod 2, a + a = 0) _
      rw [hsplit, Finset.sum_pair h]
      simp only [f, Function.update_self, Function.update_of_ne h, Function.update_of_ne h.symm]
      have h2 : ∀ a b c d : ZMod 2, a * b + (a + c) * b + (c * (d + b) + c * d) = 0 := by decide
      exact h2 (z ctrl) (u ctrl) (z tgt) (u tgt)
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hdiff
  ext u v
  rw [pauliConjugate_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cnotGate, Matrix.of_apply,
    PauliOp.toMatrix_apply, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
    ZMod.val_zero, pow_zero, add_zero, one_mul, Complex.star_def]
  rw [Finset.sum_eq_single (f u)]
  · rw [Finset.sum_eq_single (f u)]
    · have hfu : f (f u) = u := hf_inv u
      change (if u = f (f u) then (1 : ℂ) else 0) *
          (if f u = f u then ∏ q : ι, (-1 : ℂ) ^ (z q * (f u) q).val else 0) *
          (starRingEnd ℂ) (if v = f (f u) then (1 : ℂ) else 0) = _
      simp only [hfu, ↓reduceIte, one_mul]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, map_one, mul_one]
        exact hprod_eq u
      · have hvne : v ≠ u := Ne.symm huv
        simp [hvne, huv]
    · intro x _ hx
      simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro y _ hy
    have hne : u ≠ f y := fun heq ↦ hy (by rw [heq, hf_inv])
    have h0 : (∑ x : ι → ZMod 2, (if u = f x then (1 : ℂ) else 0) *
        (if x = y then ∏ q : ι, (-1 : ℂ) ^ (z q * y q).val else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp [hne]
      · simp [hxy]
    change (∑ x : ι → ZMod 2, (if u = f x then (1 : ℂ) else 0) *
        (if x = y then ∏ q : ι, (-1 : ℂ) ^ (z q * y q).val else 0)) * _ = 0
    rw [h0, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end Gates

end Papers.arxiv_2608_15963
