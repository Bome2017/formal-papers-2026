module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Sai Mineesh Reddy, Navin Kashyap,
   "Asymptotically good CSS codes that realize the logical transversal Clifford group
   fault-tolerantly", arXiv:2601.08568 (v2), https://arxiv.org/abs/2601.08568. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.CSSCode
public import PaperLib.InformationTheory.Coding.DivisibleCode
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Quantum Gate, Clifford Hierarchy, and Coding Preliminaries (`arXiv:2601.08568v2`, §2)

This module formalizes Section 2 of Reddy–Kashyap (`arXiv:2601.08568v2`) on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers using standard Lean axioms:

1. **Single-qubit and $n$-qubit Pauli operators (`pauliE`)**: binary-indexed Pauli unitaries
   $E(a, b) = \bigotimes_{j=1}^n (i^{a_j b_j} X^{a_j} Z^{b_j})$, Hermiticity, involution,
   commutation law $E(a, b) E(c, d) = (-1)^{a \cdot d + b \cdot c} E(c, d) E(a, b)$, and
   characterization of `QuantumInformation.pauliQubitGroup n` as $\{ i^{\kappa} E(a, b) \}$.
2. **Clifford hierarchy and standard gates (`cliffordHierarchy`, `cliffordGroup`)**: recursive
   Clifford hierarchy $\mathcal{C}^{(l)}$, normalizer identification $\mathcal{C}^{(2)} =
   \mathcal{C}_n$, standard gates `hadamardU`, `phaseSU`, `rzPowTwoU`, `tGateU`, `cnotU`, `czU`,
   identity $(I_2 \otimes H) \cdot \mathrm{CNOT} \cdot (I_2 \otimes H) = \mathrm{CZ}$, hierarchy
   membership ($H, S, \mathrm{CNOT}, \mathrm{CZ} \in \mathcal{C}^{(2)}$, $R_Z(\pi/2^m) \in
   \mathcal{C}^{(m+1)}$, $T \in \mathcal{C}^{(3)}$), two-qubit Clifford generator equivalence, and
   Hilbert-space ket actions via `applyUnitary`.
3. **Schur products, inclusion-exclusion (Eq. (1)), and $2^m$-divisibility (Eq. (2))**:
   binary Schur-product code `schurCode`, Hamming-weight inclusion-exclusion identity
   `hammingNorm_sum_inclusionExclusion` with modulo-$8$ and modulo-$4$ forms, and the
   $2^m$-divisibility bound `isDivisible_pow_two_prod_dvd`.
-/

public section

namespace Papers.arxiv_2601_08568

open scoped Matrix MatrixGroups InnerProductSpace
open QuantumInformation TauCeti

section PauliOperators

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl

private lemma decide_eq_one_ite_bool (b : Bool) :
    decide ((if b then (1 : ZMod 2) else 0) = 1) = b := by cases b <;> rfl

private lemma ite_decide_eq_one (x : ZMod 2) :
    (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by fin_cases x <;> rfl

private def liftTwoZMod4 : ZMod 2 →+ ZMod 4 where
  toFun a := if a = 1 then 2 else 0
  map_zero' := rfl
  map_add' a b := by fin_cases a <;> fin_cases b <;> rfl

private lemma pauliMulPhase_sub_swap (a b c d : ZMod 2) :
    pauliMulPhase (decide (a = 1)) (decide (b = 1)) (decide (c = 1)) (decide (d = 1)) -
      pauliMulPhase (decide (c = 1)) (decide (d = 1)) (decide (a = 1)) (decide (b = 1)) =
      liftTwoZMod4 (a * d + b * c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

private lemma pauliPhase_liftTwoZMod4 (x : ZMod 2) :
    pauliPhase (liftTwoZMod4 x) = (-1 : ℂ) ^ x.val := by
  fin_cases x
  · change pauliPhase 0 = (-1 : ℂ) ^ 0; simp
  · change pauliPhase 2 = (-1 : ℂ) ^ 1; simp

private lemma pauliNMat_eq_smul_zero (k : ZMod 4) {n : ℕ} (x z : Fin n → Bool) :
    pauliNMat k x z = pauliPhase k • pauliNMat 0 x z := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, pauliNMat_def, pauliNMat_def, pauliPhase_zero, one_mul]

/-- The $n$-qubit Pauli operator $E(a, b) = \bigotimes_{j=1}^n (i^{a_j b_j} X^{a_j} Z^{b_j})$
for binary vectors $a, b \in \mathbb{F}_2^n$. -/
noncomputable def pauliE {n : ℕ} (a b : Fin n → ZMod 2) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun i ↦ decide (a i = 1)) (fun i ↦ decide (b i = 1))

/-- Definitional expansion of `pauliE`. -/
lemma pauliE_def {n : ℕ} (a b : Fin n → ZMod 2) :
    pauliE a b = pauliNUnitary 0 (fun i ↦ decide (a i = 1)) (fun i ↦ decide (b i = 1)) := by rfl

/-- Matrix coercion of `pauliE a b` to `pauliNMat`. -/
@[simp, grind =]
lemma coe_pauliE {n : ℕ} (a b : Fin n → ZMod 2) :
    (pauliE a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      pauliNMat 0 (fun i ↦ decide (a i = 1)) (fun i ↦ decide (b i = 1)) := by rfl

/-- Single-qubit tensor factor formula $i^{a b} X^a Z^b$ matching `pauliBitMat`. -/
lemma pauliBitMat_decide_eq (a b : ZMod 2) :
    pauliBitMat (decide (a = 1)) (decide (b = 1)) =
      (Complex.I ^ (a.val * b.val)) • (pauliXMatC ^ a.val * pauliZMatC ^ b.val) := by
  fin_cases a <;> fin_cases b
  · change pauliBitMat false false = (Complex.I ^ (0 * 0)) • (pauliXMatC ^ 0 * pauliZMatC ^ 0); simp
  · change pauliBitMat false true = (Complex.I ^ (0 * 1)) • (pauliXMatC ^ 0 * pauliZMatC ^ 1); simp
  · change pauliBitMat true false = (Complex.I ^ (1 * 0)) • (pauliXMatC ^ 1 * pauliZMatC ^ 0); simp
  · change pauliBitMat true true = (Complex.I ^ (1 * 1)) • (pauliXMatC ^ 1 * pauliZMatC ^ 1)
    simp only [pauliBitMat_true_true, pow_one, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliXMatC_apply, pauliZMatC_apply, pauliXMat_apply_zero_zero,
        pauliXMat_apply_zero_one, pauliXMat_apply_one_zero, pauliXMat_apply_one_one,
        pauliZMat_apply_zero_zero, pauliZMat_apply_zero_one, pauliZMat_apply_one_zero,
        pauliZMat_apply_one_one, pauliYMat_apply_zero_zero, pauliYMat_apply_zero_one,
        pauliYMat_apply_one_zero, pauliYMat_apply_one_one, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise tensor-product formula for `E(a, b)` matching Eq. `E(a, b)`. -/
lemma coe_pauliE_apply {n : ℕ} (a b : Fin n → ZMod 2) (x y : Fin n → Bool) :
    (pauliE a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y =
      ∏ i : Fin n,
        ((Complex.I ^ ((a i).val * (b i).val)) •
          (pauliXMatC ^ (a i).val * pauliZMatC ^ (b i).val))
          (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i)) := by
  rw [coe_pauliE, pauliNMat_def, pauliPhase_zero, one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [pauliBitMat_decide_eq]

lemma pauliE_zero_zero {n : ℕ} : pauliE (0 : Fin n → ZMod 2) 0 = 1 := by
  rw [pauliE_def]; exact pauliNUnitary_zero_false_false

@[simp, grind =] lemma pauliE_zero_right {n : ℕ} (a : Fin n → ZMod 2) : pauliE a 0 = pauliX a := by
  rw [pauliE_def, pauliX_def]; rfl

@[simp, grind =] lemma pauliE_zero_left {n : ℕ} (b : Fin n → ZMod 2) : pauliE 0 b = pauliZ b := by
  rw [pauliE_def, pauliZ_def]; rfl

/-- Every $E(a, b)$ is Hermitian. -/
lemma pauliE_isHermitian {n : ℕ} (a b : Fin n → ZMod 2) :
    (pauliE a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
  rw [Matrix.IsHermitian, coe_pauliE, pauliNMat_conjTranspose, neg_zero]

/-- Every $E(a, b)$ is involutory: $E(a, b)^2 = I$. -/
@[simp] lemma pauliE_mul_self {n : ℕ} (a b : Fin n → ZMod 2) : pauliE a b * pauliE a b = 1 := by
  rw [pauliE_def, pauliNUnitary_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (decide (a i = 1)) (decide (b i = 1))
      (decide (a i = 1)) (decide (b i = 1)) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_zero, Bool.xor_self, pauliNUnitary_zero_false_false]

/-- Squared identity $E(a, b)^2 = 1$. -/
lemma pauliE_sq {n : ℕ} (a b : Fin n → ZMod 2) : pauliE a b ^ 2 = 1 := by rw [sq, pauliE_mul_self]

@[simp] lemma pauliE_inv {n : ℕ} (a b : Fin n → ZMod 2) : (pauliE a b)⁻¹ = pauliE a b :=
  inv_eq_of_mul_eq_one_left (pauliE_mul_self a b)

lemma pauliE_mem_pauliQubitGroup {n : ℕ} (a b : Fin n → ZMod 2) :
    pauliE a b ∈ pauliQubitGroup n := by
  rw [pauliE_def]; exact pauliNUnitary_mem_pauliQubitGroup _ _ _

lemma pauliE_injective {n : ℕ} :
    Function.Injective (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ pauliE p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  change pauliE a₁ b₁ = pauliE a₂ b₂ at h; rw [pauliE_def, pauliE_def] at h
  have h1 := (Prod.mk.injEq _ _ _ _).mp (@pauliNUnitary_injective n
    (0, fun i ↦ decide (a₁ i = 1), fun i ↦ decide (b₁ i = 1))
    (0, fun i ↦ decide (a₂ i = 1), fun i ↦ decide (b₂ i = 1)) h)
  have h2 := (Prod.mk.injEq _ _ _ _).mp h1.2
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · dsimp only; rw [← ite_decide_eq_one (a₁ i), congrFun h2.1 i, ite_decide_eq_one]
  · dsimp only; rw [← ite_decide_eq_one (b₁ i), congrFun h2.2 i, ite_decide_eq_one]

/-- Commutation relation $E(a, b) E(c, d) = (-1)^{a \cdot d + b \cdot c} E(c, d) E(a, b)$. -/
theorem pauliE_mul_comm {n : ℕ} (a b c d : Fin n → ZMod 2) :
    ((pauliE a b * pauliE c d : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((-1 : ℂ) ^ (a ⬝ᵥ d + b ⬝ᵥ c).val) •
        ((pauliE c d : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (pauliE a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  have hL : ((pauliE a b * pauliE c d : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (pauliNUnitary (∑ i : Fin n, pauliMulPhase (decide (a i = 1)) (decide (b i = 1))
        (decide (c i = 1)) (decide (d i = 1)))
        (fun i ↦ xor (decide (a i = 1)) (decide (c i = 1)))
        (fun i ↦ xor (decide (b i = 1)) (decide (d i = 1))) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    simp only [pauliE_def, pauliNUnitary_mul, zero_add]
  have hR : (pauliE c d : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (pauliE a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (pauliNUnitary (∑ i : Fin n, pauliMulPhase (decide (c i = 1)) (decide (d i = 1))
        (decide (a i = 1)) (decide (b i = 1)))
        (fun i ↦ xor (decide (c i = 1)) (decide (a i = 1)))
        (fun i ↦ xor (decide (d i = 1)) (decide (b i = 1))) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [← Matrix.UnitaryGroup.mul_val]; simp only [pauliE_def, pauliNUnitary_mul, zero_add]
  rw [hL, hR, coe_pauliNUnitary, coe_pauliNUnitary]
  let k₁ : ZMod 4 := ∑ i : Fin n,
    pauliMulPhase (decide (a i = 1)) (decide (b i = 1)) (decide (c i = 1)) (decide (d i = 1))
  let k₂ : ZMod 4 := ∑ i : Fin n,
    pauliMulPhase (decide (c i = 1)) (decide (d i = 1)) (decide (a i = 1)) (decide (b i = 1))
  have hk : k₁ - k₂ = liftTwoZMod4 (a ⬝ᵥ d + b ⬝ᵥ c) := by
    dsimp only [k₁, k₂]; rw [← Finset.sum_sub_distrib]
    simp_rw [pauliMulPhase_sub_swap, ← map_sum]
    congr 1; simp [dotProduct, Finset.sum_add_distrib]
  have hx : (fun i ↦ xor (decide (a i = 1)) (decide (c i = 1))) =
      fun i ↦ xor (decide (c i = 1)) (decide (a i = 1)) := funext fun i ↦ Bool.xor_comm _ _
  have hz : (fun i ↦ xor (decide (b i = 1)) (decide (d i = 1))) =
      fun i ↦ xor (decide (d i = 1)) (decide (b i = 1)) := funext fun i ↦ Bool.xor_comm _ _
  change pauliNMat k₁ _ _ = ((-1 : ℂ) ^ (a ⬝ᵥ d + b ⬝ᵥ c).val) • pauliNMat k₂ _ _
  rw [pauliNMat_eq_smul_zero k₁, pauliNMat_eq_smul_zero k₂, hx, hz, smul_smul]; congr 1
  calc pauliPhase k₁ = pauliPhase ((k₁ - k₂) + k₂) := by rw [sub_add_cancel]
    _ = pauliPhase (k₁ - k₂) * pauliPhase k₂ := pauliPhase_add _ _
    _ = (-1 : ℂ) ^ (a ⬝ᵥ d + b ⬝ᵥ c).val * pauliPhase k₂ := by
      rw [hk, pauliPhase_liftTwoZMod4]

/-- Two Pauli operators $E(a, b)$ and $E(c, d)$ commute iff $a \cdot d + b \cdot c = 0$. -/
theorem commute_pauliE_iff {n : ℕ} (a b c d : Fin n → ZMod 2) :
    Commute (pauliE a b) (pauliE c d) ↔ a ⬝ᵥ d + b ⬝ᵥ c = 0 := by
  constructor
  · intro hcomm
    have hmat := pauliE_mul_comm a b c d; rw [hcomm.eq, Matrix.UnitaryGroup.mul_val] at hmat
    have hu : ((pauliE c d : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (pauliE a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
        ((pauliE c d * pauliE a b : Matrix.unitaryGroup (Fin n → Bool) ℂ)⁻¹).1 = 1 := by
      rw [← Matrix.UnitaryGroup.mul_val, ← Matrix.UnitaryGroup.mul_val, mul_inv_cancel,
        Matrix.UnitaryGroup.one_val]
    have h1 := congrArg (· *
        ((pauliE c d * pauliE a b : Matrix.unitaryGroup (Fin n → Bool) ℂ)⁻¹).1) hmat
    rw [Algebra.smul_mul_assoc, hu] at h1
    have h00 := congrFun (congrFun h1 (fun _ ↦ false)) (fun _ ↦ false)
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h00
    generalize a ⬝ᵥ d + b ⬝ᵥ c = s at h00 ⊢
    rcases zmod2_cases s with rfl | rfl
    · rfl
    · exfalso; change (1 : ℂ) = (-1 : ℂ) ^ 1 at h00; norm_num at h00
  · intro hdot; apply Subtype.ext
    have hmat := pauliE_mul_comm a b c d
    rwa [hdot, ZMod.val_zero, pow_zero, one_smul] at hmat

/-- Scalar phase factor relating `pauliNUnitary` to `pauliE`. -/
lemma coe_pauliNUnitary_eq_smul_pauliE {n : ℕ} (κ : ZMod 4) (a b : Fin n → ZMod 2) :
    (pauliNUnitary κ (fun i ↦ decide (a i = 1)) (fun i ↦ decide (b i = 1)) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Complex.I ^ κ.val) • (pauliE a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [coe_pauliNUnitary, pauliNMat_eq_smul_zero, coe_pauliE, pauliPhase_def]

/-- Characterization of `pauliQubitGroup n` as $\{ i^\kappa E(a, b) \}$. -/
theorem mem_pauliQubitGroup_iff_pauliE {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ pauliQubitGroup n ↔
      ∃ (κ : ZMod 4) (a b : Fin n → ZMod 2),
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          (Complex.I ^ κ.val) • (pauliE a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [mem_pauliQubitGroup_iff]
  constructor
  · rintro ⟨κ, x, z, rfl⟩
    refine ⟨κ, (fun i ↦ if x i then 1 else 0), (fun i ↦ if z i then 1 else 0), ?_⟩
    have hx : (fun i ↦ decide ((if x i then (1 : ZMod 2) else 0) = 1)) = x :=
      funext fun i ↦ decide_eq_one_ite_bool (x i)
    have hz : (fun i ↦ decide ((if z i then (1 : ZMod 2) else 0) = 1)) = z :=
      funext fun i ↦ decide_eq_one_ite_bool (z i)
    rw [← coe_pauliNUnitary_eq_smul_pauliE, hx, hz]
  · rintro ⟨κ, a, b, hU⟩
    refine ⟨κ, (fun i ↦ decide (a i = 1)), (fun i ↦ decide (b i = 1)), Subtype.ext ?_⟩
    rw [hU, ← coe_pauliNUnitary_eq_smul_pauliE]

end PauliOperators

section CliffordHierarchyAndGates

/-- The $l$-th level $\mathcal{C}^{(l)}$ of the $n$-qubit Clifford hierarchy: $\mathcal{C}^{(1)} =
\mathcal{P}_n$, $\mathcal{C}^{(l+1)} = \{ U : U P U^\dagger \in \mathcal{C}^{(l)} \ \forall P
\in \mathcal{P}_n \}$ for $l \ge 1$, and $\mathcal{C}^{(0)} = \{1\}$. -/
noncomputable def cliffordHierarchy (n : ℕ) : ℕ → Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)
  | 0 => {1}
  | 1 => (pauliQubitGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ))
  | l + 2 =>
    {U | ∀ P ∈ pauliQubitGroup n, U * P * U⁻¹ ∈ cliffordHierarchy n (l + 1)}

lemma cliffordHierarchy_zero (n : ℕ) : cliffordHierarchy n 0 = {1} := by rfl

lemma cliffordHierarchy_one (n : ℕ) :
    cliffordHierarchy n 1 = (pauliQubitGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)) := by
  rfl

@[simp, grind =] lemma mem_cliffordHierarchy_one_iff {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ cliffordHierarchy n 1 ↔ U ∈ pauliQubitGroup n := by rfl

lemma cliffordHierarchy_succ {n l : ℕ} (hl : 1 ≤ l) :
    cliffordHierarchy n (l + 1) =
      {U | ∀ P ∈ pauliQubitGroup n, U * P * U⁻¹ ∈ cliffordHierarchy n l} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0); rfl

lemma mem_cliffordHierarchy_succ_iff {n l : ℕ} (hl : 1 ≤ l)
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ cliffordHierarchy n (l + 1) ↔
      ∀ P ∈ pauliQubitGroup n, U * P * U⁻¹ ∈ cliffordHierarchy n l := by
  rw [cliffordHierarchy_succ hl]; rfl

/-- Monotonicity $\mathcal{C}^{(l_1)} \subseteq \mathcal{C}^{(l_2)}$ for $1 \le l_1 \le l_2$. -/
theorem cliffordHierarchy_mono {n l₁ l₂ : ℕ} (hl1 : 1 ≤ l₁) (hle : l₁ ≤ l₂) :
    cliffordHierarchy n l₁ ⊆ cliffordHierarchy n l₂ := by
  have hstep : ∀ l : ℕ, 1 ≤ l → cliffordHierarchy n l ⊆ cliffordHierarchy n (l + 1) := by
    intro l hl; induction l with
    | zero => omega
    | succ l ih =>
      rcases l with _ | l
      · intro U hU; rw [mem_cliffordHierarchy_succ_iff le_rfl]; intro P hP
        rw [mem_cliffordHierarchy_one_iff] at hU ⊢
        exact (pauliQubitGroup n).mul_mem ((pauliQubitGroup n).mul_mem hU hP)
          ((pauliQubitGroup n).inv_mem hU)
      · intro U hU; rw [mem_cliffordHierarchy_succ_iff (by omega)]; intro P hP
        exact ih (Nat.succ_pos l) ((mem_cliffordHierarchy_succ_iff (Nat.succ_pos l)).mp hU P hP)
  induction hle with
  | refl => exact Set.Subset.rfl
  | @step m hm ih => exact ih.trans (hstep m (le_trans hl1 hm))

lemma one_mem_cliffordHierarchy (n l : ℕ) :
    (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈ cliffordHierarchy n l := by
  rcases l with _ | _ | l
  · rfl
  · exact (pauliQubitGroup n).one_mem
  · rw [mem_cliffordHierarchy_succ_iff (Nat.succ_pos l)]; intro P hP
    simpa only [one_mul, inv_one, mul_one] using cliffordHierarchy_mono le_rfl (Nat.succ_pos l) hP

private noncomputable def scaleUnitary {n : ℕ} (c : unitary ℂ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨(c : ℂ) • (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), by
    have hUu : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, Unitary.coe_star_mul_self c,
      one_smul, hUu]⟩

private lemma scalar_mul_mem_cliffordHierarchy {n k : ℕ} (c : unitary ℂ)
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordHierarchy n (k + 2)) :
    scaleUnitary c U ∈ cliffordHierarchy n (k + 2) := by
  rw [mem_cliffordHierarchy_succ_iff (Nat.succ_pos k)]; intro P hP
  have hU' := (mem_cliffordHierarchy_succ_iff (Nat.succ_pos k)).mp hU P hP
  convert hU' using 1; apply Subtype.ext
  have hW : (scaleUnitary c U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = (c : ℂ) • U.1 := rfl
  have hWi : ((scaleUnitary c U)⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ).1 =
      star (c : ℂ) • (U⁻¹ : _).1 := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
      Matrix.star_eq_conjTranspose, hW, Matrix.conjTranspose_smul]
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    Matrix.UnitaryGroup.mul_val, hW, hWi, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, smul_smul, Unitary.coe_star_mul_self c, one_smul]

private lemma mul_pauli_mem_cliffordHierarchy {n k : ℕ}
    {U Q : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordHierarchy n (k + 2))
    (hQ : Q ∈ pauliQubitGroup n) : U * Q ∈ cliffordHierarchy n (k + 2) := by
  rw [mem_cliffordHierarchy_succ_iff (Nat.succ_pos k)]; intro P hP
  have hQP : Q * P * Q⁻¹ ∈ pauliQubitGroup n :=
    (pauliQubitGroup n).mul_mem ((pauliQubitGroup n).mul_mem hQ hP) ((pauliQubitGroup n).inv_mem hQ)
  have hconj : (U * Q) * P * (U * Q)⁻¹ = U * (Q * P * Q⁻¹) * U⁻¹ := by simp [mul_inv_rev, mul_assoc]
  rw [hconj]; exact (mem_cliffordHierarchy_succ_iff (Nat.succ_pos k)).mp hU _ hQP

/-- The $n$-qubit Clifford group $\mathcal{C}_n = N(\mathcal{P}_n)$ as a subgroup of
`Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  Subgroup.normalizer (pauliQubitGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ))

lemma cliffordGroup_def (n : ℕ) :
    cliffordGroup n =
      Subgroup.normalizer (pauliQubitGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)) := by rfl

/-- Characterization of the Clifford group as the second level $\mathcal{C}^{(2)}$. -/
theorem coe_cliffordGroup (n : ℕ) :
    (cliffordGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)) = cliffordHierarchy n 2 := by
  ext U
  rw [SetLike.mem_coe, cliffordGroup_def, Subgroup.mem_normalizer_iff,
    mem_cliffordHierarchy_succ_iff le_rfl]
  simp_rw [mem_cliffordHierarchy_one_iff]
  constructor
  · intro h P hP; exact (h P).mp hP
  · intro h P; refine ⟨h P, fun hconj ↦ ?_⟩
    have : Finite ↥(pauliQubitGroup n) :=
      Nat.finite_of_card_ne_zero (by rw [natCard_pauliQubitGroup]; positivity)
    let f : ↥(pauliQubitGroup n) → ↥(pauliQubitGroup n) :=
      fun Q ↦ ⟨U * Q.1 * U⁻¹, h Q.1 Q.2⟩
    have hf_inj : Function.Injective f := fun Q₁ Q₂ hQ ↦ Subtype.ext <|
      mul_left_cancel (mul_right_cancel (congrArg Subtype.val hQ))
    obtain ⟨Q, hQ⟩ := (Finite.injective_iff_surjective.mp hf_inj) ⟨U * P * U⁻¹, hconj⟩
    rw [← mul_left_cancel (mul_right_cancel (congrArg Subtype.val hQ))]; exact Q.2

@[simp, grind =]
theorem mem_cliffordGroup_iff_mem_cliffordHierarchy_two {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ cliffordGroup n ↔ U ∈ cliffordHierarchy n 2 := by rw [← SetLike.mem_coe, coe_cliffordGroup]

private lemma mem_cliffordHierarchy_two_of_sites {n : ℕ} (hn : 0 < n)
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hX : ∀ i : Fin n, U * pauliSiteX i * U⁻¹ ∈ pauliQubitGroup n)
    (hY : ∀ i : Fin n, U * pauliSiteY i * U⁻¹ ∈ pauliQubitGroup n)
    (hZ : ∀ i : Fin n, U * pauliSiteZ i * U⁻¹ ∈ pauliQubitGroup n) :
    U ∈ cliffordHierarchy n 2 := by
  rw [mem_cliffordHierarchy_succ_iff le_rfl]; simp_rw [mem_cliffordHierarchy_one_iff]
  intro P hP; rw [pauliQubitGroup_eq_closure_sites hn] at hP
  induction hP using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> [exact hX i; exact hY i; exact hZ i]
  | one => simp [(pauliQubitGroup n).one_mem]
  | mul a b _ _ iha ihb =>
    have hmul : U * (a * b) * U⁻¹ = (U * a * U⁻¹) * (U * b * U⁻¹) := by simp [mul_assoc]
    rw [hmul]; exact (pauliQubitGroup n).mul_mem iha ihb
  | inv a _ iha =>
    have hinv : U * a⁻¹ * U⁻¹ = (U * a * U⁻¹)⁻¹ := by simp [mul_inv_rev, mul_assoc]
    rw [hinv]; exact (pauliQubitGroup n).inv_mem iha

private lemma diagonal_mem_unitary_of {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (hd : ∀ a, d a * star (d a) = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext a; exact hd a

private lemma diagonal_mul_mul_diagonal_apply {α : Type*} [Fintype α] [DecidableEq α]
    (d₁ d₂ : α → ℂ) (M : Matrix α α ℂ) (a b : α) :
    (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) a b = d₁ a * M a b * d₂ b := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma const_fin1_eq_iff (x y : Bool) : (fun _ : Fin 1 ↦ x) = (fun _ : Fin 1 ↦ y) ↔ x = y :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ h ▸ rfl⟩

private lemma fin1_bool_fun_default (c : Fin 1 → Bool) : (fun _ : Fin 1 ↦ c default) = c :=
  funext fun j ↦ congrArg c (Subsingleton.elim default j)

private lemma fin1_bool_sum {f : (Fin 1 → Bool) → ℂ} :
    (∑ c : Fin 1 → Bool, f c) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun c ↦ f (fun _ ↦ c))
    (fun c ↦ congrArg f (fin1_bool_fun_default c).symm), Fintype.sum_bool, add_comm]

private lemma fin1_bool_cases {P : (Fin 1 → Bool) → Prop} (h0 : P (fun _ ↦ false))
    (h1 : P (fun _ ↦ true)) (a : Fin 1 → Bool) : P a := by
  rw [← fin1_bool_fun_default a]; cases a default <;> [exact h0; exact h1]

private lemma fin2_bool_sum {f : (Fin 2 → Bool) → ℂ} :
    (∑ c : Fin 2 → Bool, f c) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    ⟨fun p ↦ ![p.1, p.2], fun g ↦ (g 0, g 1), fun _ ↦ rfl,
      fun g ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [← Fintype.sum_equiv e (fun p ↦ f ![p.1, p.2]) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]; ring

private lemma fin2_bool_cases {P : (Fin 2 → Bool) → Prop} (h00 : P ![false, false])
    (h01 : P ![false, true]) (h10 : P ![true, false]) (h11 : P ![true, true]) (a : Fin 2 → Bool) :
    P a := by
  have ha : a = ![a 0, a 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [ha]; cases a 0 <;> cases a 1 <;> [exact h00; exact h01; exact h10; exact h11]

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma inv_sqrt2_conj (a b : Bool) :
    starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹ * (if a && b then (-1 : ℂ) else 1)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (if a && b then (-1 : ℂ) else 1) := by cases a <;> cases b <;> simp

/-- Tensor product $\bigotimes_{i=0}^{n-1} u_i$ of single-qubit unitaries on `Fin n → Bool`. -/
noncomputable def tensorUnitary {n : ℕ} (u : Fin n → Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.of fun a b ↦ ∏ i : Fin n, (u i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ a i) (fun _ ↦ b i), by
    classical
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext a b; rw [Matrix.mul_apply]
    have hterm : ∀ c : Fin n → Bool,
        (∏ i : Fin n, (u i).1 (fun _ ↦ a i) (fun _ ↦ c i)) *
          (Matrix.of fun x y ↦ ∏ i : Fin n, (u i).1 (fun _ ↦ x i) (fun _ ↦ y i))ᴴ c b =
          ∏ i : Fin n, (u i).1 (fun _ ↦ a i) (fun _ ↦ c i) *
            ((u i).1)ᴴ (fun _ ↦ c i) (fun _ ↦ b i) := fun c ↦ by
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
    change (∑ c : Fin n → Bool, (∏ i : Fin n, (u i).1 (fun _ ↦ a i) (fun _ ↦ c i)) *
        (Matrix.of fun x y ↦ ∏ i : Fin n, (u i).1 (fun _ ↦ x i) (fun _ ↦ y i))ᴴ c b) =
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) a b
    simp_rw [hterm, ← Fintype.prod_sum fun i c' ↦
      (u i).1 (fun _ ↦ a i) (fun _ ↦ c') * ((u i).1)ᴴ (fun _ ↦ c') (fun _ ↦ b i)]
    have hfac : ∀ i : Fin n, (∑ c' : Bool, (u i).1 (fun _ ↦ a i) (fun _ ↦ c') *
          ((u i).1)ᴴ (fun _ ↦ c') (fun _ ↦ b i)) = if a i = b i then 1 else 0 := by
      intro i
      have hUi : (u i).1 * ((u i).1)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (u i).2
      have hentry := congrFun (congrFun hUi (fun _ ↦ a i)) (fun _ ↦ b i)
      rw [Matrix.mul_apply, Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
        (fun c' ↦ (u i).1 (fun _ ↦ a i) (fun _ ↦ c') * ((u i).1)ᴴ (fun _ ↦ c') (fun _ ↦ b i))
        (fun c ↦ by simp only [Equiv.funUnique_apply, fin1_bool_fun_default])] at hentry
      by_cases hab : a i = b i <;> simpa [hab, Matrix.one_apply, const_fin1_eq_iff] using hentry
    simp_rw [hfac]
    by_cases hab : a = b
    · subst hab; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab; rw [Matrix.one_apply_ne hab]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])⟩

lemma tensorUnitary_def {n : ℕ} (u : Fin n → Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    (tensorUnitary u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Matrix.of fun a b ↦ ∏ i : Fin n, (u i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ a i) (fun _ ↦ b i) := by rfl

@[simp, grind =] lemma coe_tensorUnitary_apply {n : ℕ}
    (u : Fin n → Matrix.unitaryGroup (Fin 1 → Bool) ℂ) (a b : Fin n → Bool) :
    (tensorUnitary u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) a b =
      ∏ i : Fin n, (u i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ a i) (fun _ ↦ b i) := by rfl

@[simp] lemma tensorUnitary_one {n : ℕ} :
    tensorUnitary (fun _ : Fin n ↦ (1 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)) = 1 := by
  ext a b; rw [coe_tensorUnitary_apply]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    change (∏ j : Fin n, (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ a j) (fun _ ↦ b j)) = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) a b
    rw [Matrix.one_apply_ne hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Matrix.one_apply_ne fun h ↦ hi (congrFun h 0))

lemma tensorUnitary_mul {n : ℕ} (u v : Fin n → Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    tensorUnitary u * tensorUnitary v = tensorUnitary (fun i ↦ u i * v i) := by
  classical
  ext a b; rw [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
  have hterm : ∀ c : Fin n → Bool,
      (tensorUnitary u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) a c *
        (tensorUnitary v : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) c b =
        ∏ i : Fin n, (u i).1 (fun _ ↦ a i) (fun _ ↦ c i) *
          (v i).1 (fun _ ↦ c i) (fun _ ↦ b i) := fun c ↦ by
    simp only [coe_tensorUnitary_apply, Finset.prod_mul_distrib]
  simp_rw [hterm, ← Fintype.prod_sum fun i c' ↦
    (u i).1 (fun _ ↦ a i) (fun _ ↦ c') * (v i).1 (fun _ ↦ c') (fun _ ↦ b i)]
  rw [coe_tensorUnitary_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _
    (fun c ↦ by simp only [Equiv.funUnique_apply, fin1_bool_fun_default])).symm

@[simp] lemma tensorUnitary_inv {n : ℕ} (u : Fin n → Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    (tensorUnitary u)⁻¹ = tensorUnitary (fun i ↦ (u i)⁻¹) := by
  apply inv_eq_of_mul_eq_one_left; rw [tensorUnitary_mul]; simp_rw [inv_mul_cancel]
  exact tensorUnitary_one

/-- Two-qubit tensor product unitary $U \otimes V$ on `Fin 2 → Bool`. -/
noncomputable def tensorTwoU (U V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    Matrix.unitaryGroup (Fin 2 → Bool) ℂ := tensorUnitary ![U, V]

lemma tensorTwoU_def (U V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    tensorTwoU U V = tensorUnitary ![U, V] := by rfl

@[simp, grind =] lemma coe_tensorTwoU_apply (U V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)
    (a b : Fin 2 → Bool) :
    (tensorTwoU U V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a 0) (fun _ ↦ b 0) *
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a 1) (fun _ ↦ b 1) := by
  rw [tensorTwoU_def, coe_tensorUnitary_apply, Fin.prod_univ_two]; rfl

lemma tensorTwoU_mul (U₁ V₁ U₂ V₂ : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    tensorTwoU U₁ V₁ * tensorTwoU U₂ V₂ = tensorTwoU (U₁ * U₂) (V₁ * V₂) := by
  rw [tensorTwoU_def, tensorTwoU_def, tensorTwoU_def, tensorUnitary_mul]
  congr 1; funext i; fin_cases i <;> rfl

@[simp] lemma tensorTwoU_one_one : tensorTwoU 1 1 = 1 := by
  rw [tensorTwoU_def, show (![1, 1] : Fin 2 → Matrix.unitaryGroup (Fin 1 → Bool) ℂ) = fun _ ↦ 1
    from funext fun i ↦ by fin_cases i <;> rfl, tensorUnitary_one]

@[simp] lemma tensorTwoU_inv (U V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    (tensorTwoU U V)⁻¹ = tensorTwoU U⁻¹ V⁻¹ := by
  apply inv_eq_of_mul_eq_one_left; rw [tensorTwoU_mul, inv_mul_cancel, inv_mul_cancel,
    tensorTwoU_one_one]

/-- Transversal $n$-qubit gate $U^{\otimes n}$ for a single-qubit unitary $U$. -/
noncomputable def transversalU {n : ℕ} (U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ := tensorUnitary (fun _ ↦ U)

lemma transversalU_def {n : ℕ} (U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    transversalU (n := n) U = tensorUnitary (fun _ ↦ U) := by rfl

@[simp, grind =] lemma coe_transversalU_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)
    (a b : Fin n → Bool) :
    (transversalU (n := n) U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) a b =
      ∏ _i : Fin n, (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ a _i) (fun _ ↦ b _i) := by rfl

lemma transversalU_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    transversalU (n := n) U * transversalU (n := n) V = transversalU (n := n) (U * V) :=
  tensorUnitary_mul _ _

@[simp] lemma transversalU_one {n : ℕ} : transversalU (n := n) 1 = 1 := tensorUnitary_one

@[simp] lemma transversalU_inv {n : ℕ} (U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    (transversalU (n := n) U)⁻¹ = transversalU (n := n) U⁻¹ := tensorUnitary_inv _

/-- Single-qubit Hadamard unitary gate $H = \frac{1}{\sqrt{2}} \begin{bmatrix} 1 & 1 \\ 1 & -1
\end{bmatrix}$ on `Fin 1 → Bool`. -/
noncomputable def hadamardU : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
  ⟨Matrix.of fun a b ↦ ((Real.sqrt 2 : ℂ)⁻¹) * (if a 0 && b 0 then -1 else 1), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext a b; rw [Matrix.mul_apply]
    change (∑ c : Fin 1 → Bool,
        ((Real.sqrt 2 : ℂ)⁻¹ * (if a 0 && c 0 then (-1 : ℂ) else 1)) *
          starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹ * (if b 0 && c 0 then (-1 : ℂ) else 1))) =
        (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b
    rw [fin1_bool_sum, inv_sqrt2_conj, inv_sqrt2_conj]
    induction a using fin1_bool_cases <;> induction b using fin1_bool_cases <;>
      simp [const_fin1_eq_iff] <;> ring_nf <;> simp [sqrt2_sq]⟩

lemma hadamardU_def :
    (hadamardU : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Matrix.of fun a b ↦ (Real.sqrt 2 : ℂ)⁻¹ * (if a 0 && b 0 then -1 else 1) := by rfl

@[simp, grind =] lemma coe_hadamardU_apply (a b : Fin 1 → Bool) :
    (hadamardU : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
      (Real.sqrt 2 : ℂ)⁻¹ * (if a 0 && b 0 then -1 else 1) := by rfl

lemma hadamardU_isHermitian :
    (hadamardU : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).IsHermitian := by
  ext a b; rw [Matrix.conjTranspose_apply, coe_hadamardU_apply, coe_hadamardU_apply]
  change starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹ * (if b 0 && a 0 then (-1 : ℂ) else 1)) = _
  rw [inv_sqrt2_conj, Bool.and_comm]

@[simp] lemma hadamardU_mul_self : hadamardU * hadamardU = 1 := by
  apply Subtype.ext; rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.one_val]
  calc hadamardU.1 * hadamardU.1 = hadamardU.1 * star hadamardU.1 := by
        rw [Matrix.star_eq_conjTranspose, hadamardU_isHermitian]
    _ = 1 := Matrix.mem_unitaryGroup_iff.mp hadamardU.2

@[simp] lemma hadamardU_inv : hadamardU⁻¹ = hadamardU :=
  inv_eq_of_mul_eq_one_left hadamardU_mul_self

private lemma exp_real_mul_I_mem_unitary (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  have hstar : star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
    change starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = _
    rw [← Complex.exp_conj]; simp
  rw [hstar, ← Complex.exp_add, ← Complex.exp_add]; constructor <;> simp

/-- Family of $Z$-rotation gates $R_Z(\pi / 2^m) = \mathrm{diag}(1, e^{i \pi / 2^m})$ on
`Fin 1 → Bool`. -/
noncomputable def rzPowTwoU (m : ℕ) : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
  ⟨Matrix.diagonal fun a ↦ if a 0 then Complex.exp (Complex.I * Real.pi / 2 ^ m) else 1,
    diagonal_mem_unitary_of _ fun a ↦ by
      by_cases ha : a 0
      · have h := exp_real_mul_I_mem_unitary (Real.pi / (2 : ℝ) ^ m)
        simpa [ha, mul_div_assoc] using Unitary.coe_mul_star_self ⟨_, h⟩
      · simp [ha]⟩

lemma rzPowTwoU_def (m : ℕ) :
    (rzPowTwoU m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Matrix.diagonal fun a ↦ if a 0 then Complex.exp (Complex.I * Real.pi / 2 ^ m) else 1 := by
  rfl

@[simp, grind =] lemma coe_rzPowTwoU_apply (m : ℕ) (a b : Fin 1 → Bool) :
    (rzPowTwoU m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
      if a = b then (if a 0 then Complex.exp (Complex.I * Real.pi / 2 ^ m) else 1) else 0 := by
  rw [rzPowTwoU_def, Matrix.diagonal_apply]

/-- Single-qubit phase gate $S = \mathrm{diag}(1, i)$ on `Fin 1 → Bool`. -/
noncomputable def phaseSU : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
  ⟨Matrix.diagonal fun a ↦ if a 0 then Complex.I else 1,
    diagonal_mem_unitary_of _ fun a ↦ by by_cases ha : a 0 <;> simp [ha]⟩

lemma phaseSU_def :
    (phaseSU : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Matrix.diagonal fun a ↦ if a 0 then Complex.I else 1 := by rfl

@[simp, grind =] lemma coe_phaseSU_apply (a b : Fin 1 → Bool) :
    (phaseSU : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
      if a = b then (if a 0 then Complex.I else 1) else 0 := by
  rw [phaseSU_def, Matrix.diagonal_apply]

/-- Single-qubit $T$ gate $T = R_Z(\pi / 4)$ on `Fin 1 → Bool`. -/
noncomputable def tGateU : Matrix.unitaryGroup (Fin 1 → Bool) ℂ := rzPowTwoU 2

lemma tGateU_def : tGateU = rzPowTwoU 2 := by rfl

lemma rzPowTwo_zero_eq_pauliZ : rzPowTwoU 0 = pauliZ (fun _ ↦ 1) := by
  ext a b; rw [coe_rzPowTwoU_apply]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ) / 2 ^ 0) = -1 := by
    simpa [mul_comm] using Complex.exp_pi_mul_I
  rw [hpi, pauliZ_def, coe_pauliNUnitary, pauliNMat_def, pauliPhase_zero, one_mul,
    Fin.prod_univ_one]
  induction a using fin1_bool_cases <;> induction b using fin1_bool_cases <;>
    simp [const_fin1_eq_iff, finTwoEquiv]

lemma rzPowTwo_one_eq_phaseS : rzPowTwoU 1 = phaseSU := by
  ext a b; rw [coe_rzPowTwoU_apply, coe_phaseSU_apply]
  have hpi2 : Complex.exp (Complex.I * (Real.pi : ℂ) / 2 ^ 1) = Complex.I := by
    have h := Complex.exp_pi_div_two_mul_I
    rwa [show (Real.pi : ℂ) / 2 * Complex.I = Complex.I * Real.pi / 2 ^ 1 by ring] at h
  rw [hpi2]

lemma rzPowTwo_two_eq_tGate : rzPowTwoU 2 = tGateU := by rfl

lemma rzPowTwoU_mul_self (m : ℕ) : rzPowTwoU (m + 1) * rzPowTwoU (m + 1) = rzPowTwoU m := by
  ext a b
  rw [Matrix.UnitaryGroup.mul_val, rzPowTwoU_def, rzPowTwoU_def, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; by_cases ha : a 0
    · simp only [ha, ↓reduceIte, ← Complex.exp_add]; congr 1; rw [pow_succ']; ring
    · simp [ha]
  · simp [hab]

private def cnotPerm : Equiv.Perm (Fin 2 → Bool) where
  toFun a := ![a 0, xor (a 0) (a 1)]
  invFun a := ![a 0, xor (a 0) (a 1)]
  left_inv a := by ext i; fin_cases i <;> simp
  right_inv a := by ext i; fin_cases i <;> simp

private lemma cnotPerm_eq_iff (a b : Fin 2 → Bool) :
    a = ![b 0, xor (b 0) (b 1)] ↔ cnotPerm a = b := by
  change a = cnotPerm b ↔ cnotPerm a = b
  constructor <;> rintro rfl <;> ext i <;> fin_cases i <;> simp [cnotPerm]

/-- Two-qubit Controlled-NOT gate $\mathrm{CNOT} = \begin{bmatrix} I_2 & 0 \\ 0 & X \end{bmatrix}$
on `Fin 2 → Bool` (qubit $0$ controls qubit $1$). -/
noncomputable def cnotU : Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
  ⟨Matrix.of fun a b ↦ if a = ![b 0, xor (b 0) (b 1)] then 1 else 0, by
    have hperm : (Matrix.of fun a b : Fin 2 → Bool ↦
        if a = ![b 0, xor (b 0) (b 1)] then (1 : ℂ) else 0) =
        (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).submatrix cnotPerm (Equiv.refl _) := by
      ext a b; simp [Matrix.one_apply, cnotPerm_eq_iff]
    rw [hperm]
    exact Matrix.submatrix_equiv_mem_unitary.mpr (1 : Matrix.unitaryGroup (Fin 2 → Bool) ℂ).2⟩

lemma cnotU_def :
    (cnotU : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Matrix.of fun a b ↦ if a = ![b 0, xor (b 0) (b 1)] then 1 else 0 := by rfl

@[simp, grind =]
lemma coe_cnotU_apply (a b : Fin 2 → Bool) :
    (cnotU : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b =
      if a = ![b 0, xor (b 0) (b 1)] then 1 else 0 := by rfl

@[simp] lemma cnotU_mul_self : cnotU * cnotU = 1 := by
  have hsymm : (cnotU : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)ᴴ = cnotU.1 := by
    ext a b; rw [Matrix.conjTranspose_apply, coe_cnotU_apply, coe_cnotU_apply]
    have hiff : b = ![a 0, xor (a 0) (a 1)] ↔ a = ![b 0, xor (b 0) (b 1)] := by
      constructor <;> rintro rfl <;> ext i <;> fin_cases i <;> simp
    by_cases h : a = ![b 0, xor (b 0) (b 1)]
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hiff.mpr h) hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd h hc, star_one]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd (hiff.mp hc) h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h, star_zero]
  apply Subtype.ext; rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.one_val]
  calc cnotU.1 * cnotU.1 = cnotU.1 * star cnotU.1 := by rw [Matrix.star_eq_conjTranspose, hsymm]
    _ = 1 := Matrix.mem_unitaryGroup_iff.mp cnotU.2

@[simp] lemma cnotU_inv : cnotU⁻¹ = cnotU := inv_eq_of_mul_eq_one_left cnotU_mul_self

/-- Two-qubit Controlled-$Z$ gate $\mathrm{CZ} = \begin{bmatrix} I_2 & 0 \\ 0 & Z \end{bmatrix}$
on `Fin 2 → Bool`. -/
noncomputable def czU : Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
  ⟨Matrix.diagonal fun a ↦ if a 0 && a 1 then -1 else 1,
    diagonal_mem_unitary_of _ fun a ↦ by by_cases ha : a 0 && a 1 <;> simp [ha]⟩

lemma czU_def :
    (czU : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Matrix.diagonal fun a ↦ if a 0 && a 1 then -1 else 1 := by rfl

@[simp, grind =] lemma coe_czU_apply (a b : Fin 2 → Bool) :
    (czU : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b =
      if a = b then (if a 0 && a 1 then -1 else 1) else 0 := by rw [czU_def, Matrix.diagonal_apply]

@[simp] lemma czU_mul_self : czU * czU = 1 := by
  ext a b; rw [Matrix.UnitaryGroup.mul_val, czU_def, Matrix.diagonal_mul_diagonal]
  by_cases hab : a = b
  · subst hab; cases h0 : a 0 <;> cases h1 : a 1 <;> simp [h0, h1]
  · simp [hab]

@[simp] lemma czU_inv : czU⁻¹ = czU := inv_eq_of_mul_eq_one_left czU_mul_self

/-- Identity $(I_2 \otimes H) \cdot \mathrm{CNOT} \cdot (I_2 \otimes H) = \mathrm{CZ}$. -/
theorem tensor_one_hadamardU_mul_cnotU_mul_tensor_one_hadamardU :
    tensorTwoU 1 hadamardU * cnotU * tensorTwoU 1 hadamardU = czU := by
  ext a b; rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
  simp only [Matrix.mul_apply, fin2_bool_sum]
  induction a using fin2_bool_cases <;> induction b using fin2_bool_cases <;>
    simp [coe_tensorTwoU_apply, coe_hadamardU_apply, coe_cnotU_apply, coe_czU_apply,
      funext_iff, Fin.forall_fin_two] <;> ring_nf <;> simp [sqrt2_sq]

private lemma pauliBitMat_apply_bool (x z a b : Bool) :
    pauliBitMat x z (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      match x, z, a, b with
      | false, false, false, false => 1 | false, false, true, true => 1
      | true, false, false, true => 1   | true, false, true, false => 1
      | false, true, false, false => 1  | false, true, true, true => -1
      | true, true, false, true => -Complex.I | true, true, true, false => Complex.I
      | _, _, _, _ => 0 := by
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [pauliBitMat_false_false, pauliBitMat_true_false, pauliBitMat_false_true,
      pauliBitMat_true_true, pauliXMatC_apply, pauliZMatC_apply, finTwoEquiv,
      pauliXMat_apply_zero_zero, pauliXMat_apply_zero_one, pauliXMat_apply_one_zero,
      pauliXMat_apply_one_one, pauliYMat_apply_zero_zero, pauliYMat_apply_zero_one,
      pauliYMat_apply_one_zero, pauliYMat_apply_one_one, pauliZMat_apply_zero_zero,
      pauliZMat_apply_zero_one, pauliZMat_apply_one_zero, pauliZMat_apply_one_one]

theorem hadamardU_mem_cliffordHierarchy_two : hadamardU ∈ cliffordHierarchy 1 2 := by
  have hsite : ∀ (P Q : Matrix.unitaryGroup (Fin 1 → Bool) ℂ), Q ∈ pauliQubitGroup 1 →
      (∀ a b, ((hadamardU * P * hadamardU⁻¹ : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
        (Q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b) →
      hadamardU * P * hadamardU⁻¹ ∈ pauliQubitGroup 1 := by
    intro P Q hQ hPQ; convert hQ using 1; exact Subtype.ext (Matrix.ext hPQ)
  refine mem_cliffordHierarchy_two_of_sites Nat.one_pos ?_ ?_ ?_ <;> intro i <;> rw [Fin.eq_zero i]
  · refine hsite _ _ (pauliSiteZ_mem_pauliQubitGroup 0) fun a b ↦ ?_
    rw [hadamardU_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
    simp only [Matrix.mul_apply, fin1_bool_sum, pauliSiteX_def, pauliSiteZ_def,
      coe_pauliNUnitary, pauliNMat_def, Fin.prod_univ_one]
    induction a using fin1_bool_cases <;> induction b using fin1_bool_cases <;>
      simp [coe_hadamardU_apply, pauliBitMat_apply_bool] <;> ring_nf <;> simp [sqrt2_sq]
  · refine hsite _ _ (pauliNUnitary_mem_pauliQubitGroup 2 (fun _ ↦ true) (fun _ ↦ true))
      fun a b ↦ ?_
    rw [hadamardU_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
    simp only [Matrix.mul_apply, fin1_bool_sum, pauliSiteY_def,
      coe_pauliNUnitary, pauliNMat_def, Fin.prod_univ_one]
    induction a using fin1_bool_cases <;> induction b using fin1_bool_cases
    all_goals simp [coe_hadamardU_apply, pauliBitMat_apply_bool]
    all_goals ring_nf; simp [sqrt2_sq]; ring
  · refine hsite _ _ (pauliSiteX_mem_pauliQubitGroup 0) fun a b ↦ ?_
    rw [hadamardU_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
    simp only [Matrix.mul_apply, fin1_bool_sum, pauliSiteX_def, pauliSiteZ_def,
      coe_pauliNUnitary, pauliNMat_def, Fin.prod_univ_one]
    induction a using fin1_bool_cases <;> induction b using fin1_bool_cases <;>
      simp [coe_hadamardU_apply, pauliBitMat_apply_bool] <;> ring_nf <;> simp [sqrt2_sq]

theorem phaseSU_mem_cliffordHierarchy_two : phaseSU ∈ cliffordHierarchy 1 2 := by
  have hinv : (phaseSU⁻¹ : Matrix.unitaryGroup (Fin 1 → Bool) ℂ).1 =
      Matrix.diagonal fun a ↦ if a 0 then -Complex.I else 1 := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, phaseSU_def,
      Matrix.diagonal_conjTranspose]
    ext a b; rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; cases ha : a 0 <;> simp [ha]
    · simp [hab]
  have hsite : ∀ (P Q : Matrix.unitaryGroup (Fin 1 → Bool) ℂ), Q ∈ pauliQubitGroup 1 →
      (∀ a b, ((phaseSU * P * phaseSU⁻¹ : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
        (Q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b) →
      phaseSU * P * phaseSU⁻¹ ∈ pauliQubitGroup 1 := by
    intro P Q hQ hPQ; convert hQ using 1; exact Subtype.ext (Matrix.ext hPQ)
  refine mem_cliffordHierarchy_two_of_sites Nat.one_pos ?_ ?_ ?_ <;> intro i <;>
    rw [Fin.eq_zero i] <;>
    [refine hsite _ _ (pauliSiteY_mem_pauliQubitGroup 0) fun a b ↦ ?_;
     refine hsite _ _ (pauliNUnitary_mem_pauliQubitGroup 2 (fun _ ↦ true) (fun _ ↦ false))
       fun a b ↦ ?_;
     refine hsite _ _ (pauliSiteZ_mem_pauliQubitGroup 0) fun a b ↦ ?_]
  all_goals simp only [Matrix.UnitaryGroup.mul_val, hinv, phaseSU_def,
    diagonal_mul_mul_diagonal_apply, pauliSiteX_def, pauliSiteY_def, pauliSiteZ_def,
    coe_pauliNUnitary, pauliNMat_def, Fin.prod_univ_one]
  all_goals induction a using fin1_bool_cases <;> induction b using fin1_bool_cases <;>
    simp [pauliBitMat_apply_bool]

theorem cnotU_mem_cliffordHierarchy_two : cnotU ∈ cliffordHierarchy 2 2 := by
  have hconj : ∀ P : Matrix.unitaryGroup (Fin 2 → Bool) ℂ, ∀ a b : Fin 2 → Bool,
      ((cnotU * P * cnotU⁻¹ : Matrix.unitaryGroup (Fin 2 → Bool) ℂ) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b =
        (P : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (cnotPerm a) (cnotPerm b) := by
    intro P a b; rw [cnotU_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
      Matrix.mul_apply]; simp only [Matrix.mul_apply, fin2_bool_sum, coe_cnotU_apply]
    induction a using fin2_bool_cases <;> induction b using fin2_bool_cases <;>
      simp [cnotPerm, funext_iff, Fin.forall_fin_two]
  have hsite : ∀ (P Q : Matrix.unitaryGroup (Fin 2 → Bool) ℂ), Q ∈ pauliQubitGroup 2 →
      (∀ a b, (P : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (cnotPerm a) (cnotPerm b) =
        (Q : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b) →
      cnotU * P * cnotU⁻¹ ∈ pauliQubitGroup 2 := by
    intro P Q hQ hPQ; convert hQ using 1; ext a b; rw [hconj, hPQ]
  refine mem_cliffordHierarchy_two_of_sites (by decide) ?_ ?_ ?_ <;>
    (intro i; fin_cases i) <;>
    [refine hsite _ _ (pauliNUnitary_mem_pauliQubitGroup 0 ![true, true] ![false, false]) ?_;
     refine hsite _ _ (pauliSiteX_mem_pauliQubitGroup 1) ?_;
     refine hsite _ _ (pauliNUnitary_mem_pauliQubitGroup 0 ![true, true] ![true, false]) ?_;
     refine hsite _ _ (pauliNUnitary_mem_pauliQubitGroup 0 ![false, true] ![true, true]) ?_;
     refine hsite _ _ (pauliSiteZ_mem_pauliQubitGroup 0) ?_;
     refine hsite _ _ (pauliNUnitary_mem_pauliQubitGroup 0 ![false, false] ![true, true]) ?_]
  all_goals intro a b; simp only [pauliSiteX_def, pauliSiteY_def, pauliSiteZ_def,
    coe_pauliNUnitary, pauliNMat_def, Fin.prod_univ_two]
  all_goals induction a using fin2_bool_cases <;> induction b using fin2_bool_cases <;>
    simp [cnotPerm, pauliBitMat_apply_bool]

private lemma tensorTwoU_mem_cliffordGroup {U V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ}
    (hU : U ∈ cliffordHierarchy 1 2) (hV : V ∈ cliffordHierarchy 1 2) :
    tensorTwoU U V ∈ cliffordGroup 2 := by
  rw [mem_cliffordGroup_iff_mem_cliffordHierarchy_two, mem_cliffordHierarchy_succ_iff le_rfl]
  simp_rw [mem_cliffordHierarchy_one_iff]; intro P hP
  obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hP
  let P₀ : Matrix.unitaryGroup (Fin 1 → Bool) ℂ := pauliNUnitary k (fun _ ↦ x 0) (fun _ ↦ z 0)
  let P₁ : Matrix.unitaryGroup (Fin 1 → Bool) ℂ := pauliNUnitary 0 (fun _ ↦ x 1) (fun _ ↦ z 1)
  have hPeq : pauliNUnitary k x z = tensorTwoU P₀ P₁ := by
    ext a b; rw [coe_pauliNUnitary, pauliNMat_def, Fin.prod_univ_two, coe_tensorTwoU_apply]
    simp only [P₀, P₁, coe_pauliNUnitary, pauliNMat_def, Fin.prod_univ_one, pauliPhase_zero,
      one_mul]; ring
  rw [hPeq, tensorTwoU_inv, tensorTwoU_mul, tensorTwoU_mul]
  have hQ₀ : U * P₀ * U⁻¹ ∈ pauliQubitGroup 1 := by
    have h1 :=
      (mem_cliffordHierarchy_succ_iff le_rfl).mp hU P₀ (pauliNUnitary_mem_pauliQubitGroup _ _ _)
    rwa [mem_cliffordHierarchy_one_iff] at h1
  have hQ₁ : V * P₁ * V⁻¹ ∈ pauliQubitGroup 1 := by
    have h1 :=
      (mem_cliffordHierarchy_succ_iff le_rfl).mp hV P₁ (pauliNUnitary_mem_pauliQubitGroup _ _ _)
    rwa [mem_cliffordHierarchy_one_iff] at h1
  obtain ⟨k₀, x₀, z₀, hk₀⟩ := mem_pauliQubitGroup_iff.mp hQ₀
  obtain ⟨k₁, x₁, z₁, hk₁⟩ := mem_pauliQubitGroup_iff.mp hQ₁
  rw [hk₀, hk₁]
  have hres : tensorTwoU (pauliNUnitary k₀ x₀ z₀) (pauliNUnitary k₁ x₁ z₁) =
      pauliNUnitary (k₀ + k₁) ![x₀ 0, x₁ 0] ![z₀ 0, z₁ 0] := by
    ext a b
    rw [coe_tensorTwoU_apply, coe_pauliNUnitary, coe_pauliNUnitary, coe_pauliNUnitary,
      pauliNMat_def, pauliNMat_def, pauliNMat_def, Fin.prod_univ_one, Fin.prod_univ_one,
      Fin.prod_univ_two, pauliPhase_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hres]; exact pauliNUnitary_mem_pauliQubitGroup _ _ _

theorem czU_mem_cliffordHierarchy_two : czU ∈ cliffordHierarchy 2 2 := by
  rw [← mem_cliffordGroup_iff_mem_cliffordHierarchy_two,
    ← tensor_one_hadamardU_mul_cnotU_mul_tensor_one_hadamardU]
  have hIH : tensorTwoU 1 hadamardU ∈ cliffordGroup 2 :=
    tensorTwoU_mem_cliffordGroup (one_mem_cliffordHierarchy 1 2) hadamardU_mem_cliffordHierarchy_two
  have hCNOT : cnotU ∈ cliffordGroup 2 :=
    mem_cliffordGroup_iff_mem_cliffordHierarchy_two.mpr cnotU_mem_cliffordHierarchy_two
  exact (cliffordGroup 2).mul_mem ((cliffordGroup 2).mul_mem hIH hCNOT) hIH

/-- Two-qubit Clifford generator equivalence:
$\langle H \otimes I, I \otimes H, S \otimes I, I \otimes S, \mathrm{CNOT} \rangle =
\langle H \otimes I, I \otimes H, S \otimes I, I \otimes S, \mathrm{CZ} \rangle \le
\mathcal{C}_2$. -/
theorem twoQubitClifford_cnot_eq_cz :
    Subgroup.closure
        {tensorTwoU hadamardU 1, tensorTwoU 1 hadamardU,
          tensorTwoU phaseSU 1, tensorTwoU 1 phaseSU, cnotU} =
      Subgroup.closure
        {tensorTwoU hadamardU 1, tensorTwoU 1 hadamardU,
          tensorTwoU phaseSU 1, tensorTwoU 1 phaseSU, czU} ∧
      Subgroup.closure
        {tensorTwoU hadamardU 1, tensorTwoU 1 hadamardU,
          tensorTwoU phaseSU 1, tensorTwoU 1 phaseSU, cnotU} ≤ cliffordGroup 2 := by
  have hcnot_eq : cnotU = tensorTwoU 1 hadamardU * czU * tensorTwoU 1 hadamardU := by
    rw [← tensor_one_hadamardU_mul_cnotU_mul_tensor_one_hadamardU]
    have hIH2 : tensorTwoU 1 hadamardU * tensorTwoU 1 hadamardU = 1 := by
      rw [tensorTwoU_mul, one_mul, hadamardU_mul_self, tensorTwoU_one_one]
    calc cnotU = 1 * cnotU * 1 := by rw [one_mul, mul_one]
      _ = (tensorTwoU 1 hadamardU * tensorTwoU 1 hadamardU) * cnotU *
            (tensorTwoU 1 hadamardU * tensorTwoU 1 hadamardU) := by rw [hIH2]
      _ = tensorTwoU 1 hadamardU * (tensorTwoU 1 hadamardU * cnotU * tensorTwoU 1 hadamardU) *
            tensorTwoU 1 hadamardU := by simp only [mul_assoc]
  refine ⟨le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_),
      (Subgroup.closure_le _).mpr ?_⟩
  · rintro g (rfl | rfl | rfl | rfl | rfl) <;>
      [exact Subgroup.subset_closure (by simp); exact Subgroup.subset_closure (by simp);
       exact Subgroup.subset_closure (by simp); exact Subgroup.subset_closure (by simp);
       (rw [hcnot_eq]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _
         (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
         (Subgroup.subset_closure (by simp)))]
  · rintro g (rfl | rfl | rfl | rfl | rfl) <;>
      [exact Subgroup.subset_closure (by simp); exact Subgroup.subset_closure (by simp);
       exact Subgroup.subset_closure (by simp); exact Subgroup.subset_closure (by simp);
       (rw [← tensor_one_hadamardU_mul_cnotU_mul_tensor_one_hadamardU]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp)))]
  · rintro g (rfl | rfl | rfl | rfl | rfl) <;>
      [exact tensorTwoU_mem_cliffordGroup hadamardU_mem_cliffordHierarchy_two
         (one_mem_cliffordHierarchy 1 2);
       exact tensorTwoU_mem_cliffordGroup (one_mem_cliffordHierarchy 1 2)
         hadamardU_mem_cliffordHierarchy_two;
       exact tensorTwoU_mem_cliffordGroup phaseSU_mem_cliffordHierarchy_two
         (one_mem_cliffordHierarchy 1 2);
       exact tensorTwoU_mem_cliffordGroup (one_mem_cliffordHierarchy 1 2)
         phaseSU_mem_cliffordHierarchy_two;
       exact mem_cliffordGroup_iff_mem_cliffordHierarchy_two.mpr cnotU_mem_cliffordHierarchy_two]

private lemma rzPowTwoU_inv_matrix (m : ℕ) :
    ((rzPowTwoU m)⁻¹ : Matrix.unitaryGroup (Fin 1 → Bool) ℂ).1 =
      Matrix.diagonal fun a ↦
        if a 0 then Complex.exp (-Complex.I * Real.pi / 2 ^ m) else 1 := by
  rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, rzPowTwoU_def,
    Matrix.diagonal_conjTranspose]
  ext a b; rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    change starRingEnd ℂ (if a 0 then Complex.exp (Complex.I * (Real.pi : ℂ) / 2 ^ m) else 1) = _
    by_cases ha : a 0
    · simp only [ha, ↓reduceIte]; rw [← Complex.exp_conj]; congr 1
      simp only [map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    · simp [ha]
  · simp [hab]

private lemma rzPowTwoU_conj_pauliN_false (m : ℕ) (k : ZMod 4) (x z : Fin 1 → Bool)
    (hx : x 0 = false) :
    rzPowTwoU m * pauliNUnitary k x z * (rzPowTwoU m)⁻¹ = pauliNUnitary k x z := by
  have h1 : x = fun _ ↦ false := funext fun i ↦ by rw [Fin.eq_zero i, hx]
  have h2 : z = fun _ ↦ z 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [h1, h2]; ext a b
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, rzPowTwoU_inv_matrix m,
    rzPowTwoU_def, diagonal_mul_mul_diagonal_apply, coe_pauliNUnitary, pauliNMat_def,
    Fin.prod_univ_one]
  induction a using fin1_bool_cases <;> induction b using fin1_bool_cases <;>
    cases hz : z 0 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, pauliBitMat_apply_bool, mul_zero, zero_mul,
      mul_one, one_mul, mul_neg, neg_mul, neg_inj] <;>
    rw [mul_right_comm _ (pauliPhase k), ← Complex.exp_add, neg_div, add_neg_cancel,
      Complex.exp_zero, one_mul]

private lemma rzPowTwoU_conj_pauliN_true (m : ℕ) (k : ZMod 4) (x z : Fin 1 → Bool)
    (hx : x 0 = true) :
    (rzPowTwoU (m + 1) * pauliNUnitary k x z * (rzPowTwoU (m + 1))⁻¹ :
        Matrix.unitaryGroup (Fin 1 → Bool) ℂ).1 =
      Complex.exp (-Complex.I * Real.pi / 2 ^ (m + 1)) •
        (rzPowTwoU m * pauliNUnitary k x z : Matrix.unitaryGroup (Fin 1 → Bool) ℂ).1 := by
  have h1 : x = fun _ ↦ true := funext fun i ↦ by rw [Fin.eq_zero i, hx]
  have h2 : z = fun _ ↦ z 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [h1, h2]; ext a b
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.smul_apply, smul_eq_mul,
    Matrix.UnitaryGroup.mul_val, rzPowTwoU_inv_matrix (m + 1), rzPowTwoU_def, rzPowTwoU_def,
    diagonal_mul_mul_diagonal_apply, Matrix.diagonal_mul, coe_pauliNUnitary, pauliNMat_def,
    Fin.prod_univ_one]
  induction a using fin1_bool_cases <;> induction b using fin1_bool_cases <;>
    cases hz : z 0 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, pauliBitMat_apply_bool, mul_zero, zero_mul,
      mul_one, one_mul, mul_neg, neg_mul, neg_inj]
  all_goals first
    | ring1
    | rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      congr 2; rw [pow_succ]; ring1

/-- Every $Z$-rotation $R_Z(\pi / 2^m)$ belongs to level $m + 1$ of the Clifford hierarchy. -/
theorem rzPowTwoU_mem_cliffordHierarchy (m : ℕ) :
    rzPowTwoU m ∈ cliffordHierarchy 1 (m + 1) := by
  induction m with
  | zero =>
    rw [rzPowTwo_zero_eq_pauliZ, mem_cliffordHierarchy_one_iff]; exact pauliZ_mem_pauliQubitGroup _
  | succ m ih =>
    rcases m with _ | m
    · rw [rzPowTwo_one_eq_phaseS]; exact phaseSU_mem_cliffordHierarchy_two
    · rw [mem_cliffordHierarchy_succ_iff (by omega)]; intro P hP
      obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hP
      by_cases hx : x 0 = false
      · rw [rzPowTwoU_conj_pauliN_false (m + 2) k x z hx]
        exact cliffordHierarchy_mono le_rfl (by omega) (pauliNUnitary_mem_pauliQubitGroup k x z)
      · have hx1 : x 0 = true := by cases h : x 0 <;> simp_all
        let θ : ℝ := -(Real.pi / 2 ^ (m + 2))
        let c : unitary ℂ := ⟨Complex.exp (Complex.I * (θ : ℂ)), exp_real_mul_I_mem_unitary θ⟩
        have hc : (c : ℂ) = Complex.exp (-Complex.I * Real.pi / 2 ^ (m + 2)) := by
          change Complex.exp (Complex.I * ((-(Real.pi / 2 ^ (m + 2)) : ℝ) : ℂ)) = _
          push_cast; congr 1; ring
        have hprod : rzPowTwoU (m + 1) * pauliNUnitary k x z ∈ cliffordHierarchy 1 (m + 2) :=
          mul_pauli_mem_cliffordHierarchy ih (pauliNUnitary_mem_pauliQubitGroup k x z)
        convert scalar_mul_mem_cliffordHierarchy c hprod using 1; apply Subtype.ext
        change (rzPowTwoU (m + 2) * pauliNUnitary k x z * (rzPowTwoU (m + 2))⁻¹).1 =
          (c : ℂ) • (rzPowTwoU (m + 1) * pauliNUnitary k x z).1
        rw [rzPowTwoU_conj_pauliN_true (m + 1) k x z hx1, hc]

theorem tGateU_mem_cliffordHierarchy_three : tGateU ∈ cliffordHierarchy 1 3 :=
  rzPowTwoU_mem_cliffordHierarchy 2

/-- Action of a unitary matrix `U : Matrix.unitaryGroup (Fin n → Bool) ℂ` on `QubitSpace n` as a
$\mathbb{C}$-linear isometric equivalence. -/
noncomputable def applyUnitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv :=
    { toFun := Matrix.toEuclideanLin U.1
      invFun := Matrix.toEuclideanLin U⁻¹.1
      left_inv := fun ψ ↦ by
        ext a; change (U⁻¹.1 *ᵥ (U.1 *ᵥ ψ.ofLp)) a = ψ.ofLp a
        rw [Matrix.mulVec_mulVec, ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel,
          Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]
      right_inv := fun ψ ↦ by
        ext a; change (U.1 *ᵥ (U⁻¹.1 *ᵥ ψ.ofLp)) a = ψ.ofLp a
        rw [Matrix.mulVec_mulVec, ← Matrix.UnitaryGroup.mul_val, mul_inv_cancel,
          Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]
      map_add' := fun ψ₁ ψ₂ ↦ (Matrix.toEuclideanLin U.1).map_add ψ₁ ψ₂
      map_smul' := fun c ψ ↦ (Matrix.toEuclideanLin U.1).map_smul c ψ }
  norm_map' := fun ψ ↦ by
    have hinner : ⟪Matrix.toEuclideanLin U.1 ψ, Matrix.toEuclideanLin U.1 ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change (U.1 *ᵥ ψ.ofLp) ⬝ᵥ star (U.1 *ᵥ ψ.ofLp) = ψ.ofLp ⬝ᵥ star ψ.ofLp
      rw [Matrix.star_mulVec, dotProduct_comm (U.1 *ᵥ ψ.ofLp), ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, show U.1ᴴ * U.1 = 1 by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2,
        Matrix.one_mulVec, dotProduct_comm]
    change ‖Matrix.toEuclideanLin U.1 ψ‖ = ‖ψ‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

lemma applyUnitary_def {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    applyUnitary U ψ = Matrix.toEuclideanLin U.1 ψ := by rfl

lemma applyUnitary_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    applyUnitary U ψ = Matrix.toEuclideanLin U.1 ψ := by rfl

lemma applyUnitary_toLinearMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (applyUnitary U).toLinearMap = Matrix.toEuclideanLin U.1 := by rfl

@[simp] lemma applyUnitary_one {n : ℕ} :
    applyUnitary (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
      LinearIsometryEquiv.refl ℂ (QubitSpace n) := by ext ψ a; simp [applyUnitary_apply]

@[simp] lemma applyUnitary_symm {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (applyUnitary U).symm = applyUnitary U⁻¹ := by ext ψ; rfl

lemma applyUnitary_mul_apply {n : ℕ} (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ : QubitSpace n) : applyUnitary (U * V) ψ = applyUnitary U (applyUnitary V ψ) := by
  ext a; change ((U.1 * V.1) *ᵥ ψ.ofLp) a = (U.1 *ᵥ (V.1 *ᵥ ψ.ofLp)) a; rw [Matrix.mulVec_mulVec]

lemma applyUnitary_ket {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (x : Fin n → Bool) :
    applyUnitary U (ket x) = ∑ y : Fin n → Bool, U.1 y x • ket y := by
  ext a; rw [applyUnitary_apply, WithLp.ofLp_sum, Finset.sum_apply]
  change (U.1 *ᵥ (ket x).ofLp) a = ∑ y : Fin n → Bool, (U.1 y x • ket y).ofLp a
  rw [Matrix.mulVec, dotProduct]
  have h1 : (∑ b : Fin n → Bool, U.1 a b * (ket x).ofLp b) = U.1 a x := by simp [ket_apply]
  have h2 : (∑ y : Fin n → Bool, (U.1 y x • ket y).ofLp a) = U.1 a x := by simp [ket_apply]
  rw [h1, h2]

@[simp] lemma applyUnitary_hadamardU_ket (x : Fin 1 → Bool) :
    applyUnitary hadamardU (ket x) = ((Real.sqrt 2 : ℂ)⁻¹) •
      (ket (fun _ ↦ false) + (if x 0 then (-1 : ℂ) else 1) • ket (fun _ ↦ true)) := by
  rw [applyUnitary_ket, Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
    (fun b ↦ (hadamardU : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) x • ket (fun _ ↦ b))
    (fun y ↦ by simp only [Equiv.funUnique_apply, fin1_bool_fun_default]), Fintype.sum_bool]
  cases hx : x 0 <;> simp [hx, smul_add, add_comm]

@[simp] lemma applyUnitary_rzPowTwoU_ket (m : ℕ) (x : Fin 1 → Bool) :
    applyUnitary (rzPowTwoU m) (ket x) =
      (if x 0 then Complex.exp (Complex.I * Real.pi / 2 ^ m) else 1) • ket x := by
  rw [applyUnitary_ket]; simp only [coe_rzPowTwoU_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

@[simp] lemma applyUnitary_phaseSU_ket (x : Fin 1 → Bool) :
    applyUnitary phaseSU (ket x) = (if x 0 then Complex.I else 1) • ket x := by
  rw [← rzPowTwo_one_eq_phaseS, applyUnitary_rzPowTwoU_ket]
  have h := Complex.exp_pi_div_two_mul_I
  rw [show Complex.I * (Real.pi : ℂ) / 2 ^ 1 = (Real.pi : ℂ) / 2 * Complex.I by ring, h]

@[simp] lemma applyUnitary_tGateU_ket (x : Fin 1 → Bool) :
    applyUnitary tGateU (ket x) =
      (if x 0 then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket x := by
  rw [tGateU_def, applyUnitary_rzPowTwoU_ket]; norm_num

@[simp] lemma applyUnitary_cnotU_ket (x : Fin 2 → Bool) :
    applyUnitary cnotU (ket x) = ket ![x 0, xor (x 0) (x 1)] := by
  rw [applyUnitary_ket]; simp only [coe_cnotU_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp] lemma applyUnitary_czU_ket (x : Fin 2 → Bool) :
    applyUnitary czU (ket x) = (if x 0 && x 1 then (-1 : ℂ) else 1) • ket x := by
  rw [applyUnitary_ket]; simp [coe_czU_apply, ite_smul]

private lemma pauliBitMat_mul_ket_entry (a b : ZMod 2) (x y : Bool) :
    pauliBitMat (decide (a = 1)) (decide (b = 1)) (finTwoEquiv.symm y) (finTwoEquiv.symm x) =
      if y = xor (decide (a = 1)) x then
        Complex.I ^ (a.val * b.val) * (-1 : ℂ) ^ (b * (if x then (1 : ZMod 2) else 0)).val
      else 0 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    cases x <;> cases y <;> simp [pauliBitMat_apply_bool,
      show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

@[simp] lemma applyUnitary_pauliE_ket {n : ℕ} (a b : Fin n → ZMod 2) (x : Fin n → Bool) :
    applyUnitary (pauliE a b) (ket x) =
      (Complex.I ^ (∑ i : Fin n, (a i).val * (b i).val) *
        (-1 : ℂ) ^ (b ⬝ᵥ fun i ↦ if x i then (1 : ZMod 2) else 0).val) •
        ket (fun i ↦ xor (decide (a i = 1)) (x i)) := by
  ext y; rw [applyUnitary_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, coe_pauliE]
  change (pauliNMat 0 (fun i ↦ decide (a i = 1)) (fun i ↦ decide (b i = 1)) *ᵥ (ket x).ofLp) y = _
  rw [Matrix.mulVec, dotProduct]
  have h1 : (∑ c : Fin n → Bool,
      pauliNMat 0 (fun i ↦ decide (a i = 1)) (fun i ↦ decide (b i = 1)) y c * (ket x).ofLp c) =
      pauliNMat 0 (fun i ↦ decide (a i = 1)) (fun i ↦ decide (b i = 1)) y x := by simp [ket_apply]
  rw [h1, pauliNMat_def, pauliPhase_zero, one_mul]; simp_rw [pauliBitMat_mul_ket_entry]
  by_cases hy : y = fun i ↦ xor (decide (a i = 1)) (x i)
  · subst hy; simp only [↓reduceIte, mul_one, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hmod2 : ∀ s : Finset (Fin n), ∀ f : Fin n → ZMod 2,
        (-1 : ℂ) ^ (∑ i ∈ s, (f i).val) = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, pow_add, ih]
        generalize f j = u, ∑ i ∈ s, f i = v
        rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
          simp [show (1 + 1 : ZMod 2) = 0 by decide,
            show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]
    exact hmod2 Finset.univ _
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma applyUnitary_transversalU_rzPowTwoU_ket {n : ℕ} (m : ℕ) (v : Fin n → ZMod 2) :
    applyUnitary (transversalU (n := n) (rzPowTwoU m)) (ket (fun i ↦ decide (v i = 1))) =
      Complex.exp (Complex.I * Real.pi * (hammingNorm v : ℂ) / 2 ^ m) •
        ket (fun i ↦ decide (v i = 1)) := by
  ext y; rw [applyUnitary_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  change ((transversalU (n := n) (rzPowTwoU m)).1 *ᵥ
      (ket (fun i ↦ decide (v i = 1))).ofLp) y = _
  rw [Matrix.mulVec, dotProduct]
  have h1 : (∑ c : Fin n → Bool,
      (transversalU (n := n) (rzPowTwoU m)).1 y c * (ket (fun i ↦ decide (v i = 1))).ofLp c) =
      (transversalU (n := n) (rzPowTwoU m)).1 y (fun i ↦ decide (v i = 1)) := by simp [ket_apply]
  rw [h1, coe_transversalU_apply]; simp_rw [coe_rzPowTwoU_apply]
  by_cases hy : y = fun i ↦ decide (v i = 1)
  · subst hy; simp only [↓reduceIte, mul_one]
    have hfac : ∀ i : Fin n,
        (if decide (v i = 1) then Complex.exp (Complex.I * Real.pi / 2 ^ m) else 1) =
          Complex.exp (Complex.I * Real.pi * ((v i).val : ℂ) / 2 ^ m) := by
      intro i; rcases zmod2_cases (v i) with h0 | h1
      · simp [h0]
      · simp [h1, show (1 : ZMod 2).val = 1 from rfl]
    simp_rw [hfac, ← Complex.exp_sum]; congr 1
    rw [← sum_val_eq_hammingNorm v]; push_cast; simp only [← Finset.sum_div, ← Finset.mul_sum]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : (fun _ : Fin 1 ↦ y i) ≠ (fun _ : Fin 1 ↦ decide (v i = 1)) :=
      fun h ↦ hi (congrFun h 0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]

end CliffordHierarchyAndGates

section SchurProductsAndInclusionExclusion

/-- Schur product code $C_1 * C_2 = \langle x * y : x \in C_1, y \in C_2 \rangle$. -/
def schurCode {ι : Type*} (C₁ C₂ : LinearCode (ZMod 2) ι) : LinearCode (ZMod 2) ι :=
  Submodule.span (ZMod 2) {w : ι → ZMod 2 | ∃ x ∈ C₁, ∃ y ∈ C₂, x * y = w}

lemma schurCode_def {ι : Type*} (C₁ C₂ : LinearCode (ZMod 2) ι) :
    schurCode C₁ C₂ =
      Submodule.span (ZMod 2) {w : ι → ZMod 2 | ∃ x ∈ C₁, ∃ y ∈ C₂, x * y = w} := by rfl

@[simp] lemma mem_schurCode {ι : Type*} (C₁ C₂ : LinearCode (ZMod 2) ι) {w : ι → ZMod 2} :
    w ∈ schurCode C₁ C₂ ↔
      w ∈ Submodule.span (ZMod 2) {z : ι → ZMod 2 | ∃ x ∈ C₁, ∃ y ∈ C₂, x * y = z} := by rfl

lemma mul_mem_schurCode {ι : Type*} {C₁ C₂ : LinearCode (ZMod 2) ι}
    {x y : ι → ZMod 2} (hx : x ∈ C₁) (hy : y ∈ C₂) : x * y ∈ schurCode C₁ C₂ :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

lemma schurCode_le_iff {ι : Type*} {C₁ C₂ D : LinearCode (ZMod 2) ι} :
    schurCode C₁ C₂ ≤ D ↔ ∀ x ∈ C₁, ∀ y ∈ C₂, x * y ∈ D := by
  rw [schurCode_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
    fun h w ⟨x, hx, y, hy, hw⟩ ↦ hw ▸ h x hx y hy⟩

theorem schurCode_comm {ι : Type*} (C₁ C₂ : LinearCode (ZMod 2) ι) :
    schurCode C₁ C₂ = schurCode C₂ C₁ := by
  rw [schurCode_def, schurCode_def]; congr 1; ext w
  constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, mul_comm y x⟩

theorem schurCode_mono {ι : Type*} {C₁ C₁' C₂ C₂' : LinearCode (ZMod 2) ι}
    (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') : schurCode C₁ C₂ ≤ schurCode C₁' C₂' :=
  schurCode_le_iff.mpr fun _ hx _ hy ↦ mul_mem_schurCode (h₁ hx) (h₂ hy)

private lemma zmod2_val_mul (a b : ZMod 2) : (a * b).val = a.val * b.val := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma zmod2_prod_val {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ZMod.val_one]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, zmod2_val_mul, ih]

private lemma zmod2_one_sub_two_val_add (a b : ZMod 2) :
    (1 - 2 * ((a + b).val : ℤ)) = (1 - 2 * (a.val : ℤ)) * (1 - 2 * (b.val : ℤ)) := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma zmod2_prod_one_sub_two_val {α : Type*} (t : Finset α) (u : α → ZMod 2) :
    (∏ i ∈ t, (1 - 2 * ((u i).val : ℤ))) = 1 - 2 * ((∑ i ∈ t, u i).val : ℤ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zmod2_one_sub_two_val_add]

private lemma zmod2_bit_inclusionExclusion {α : Type*} (t : Finset α) (u : α → ZMod 2) :
    ((∑ i ∈ t, u i).val : ℤ) =
      ∑ s ∈ t.powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ (s.card - 1) * ((∏ i ∈ s, (u i).val : ℕ) : ℤ) := by
  classical
  have hprod : (∏ i ∈ t, (1 + (-2 : ℤ) * ((u i).val : ℤ))) =
      ∑ s ∈ t.powerset, (-2 : ℤ) ^ s.card * ((∏ i ∈ s, (u i).val : ℕ) : ℤ) := by
    rw [Finset.prod_one_add]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.cast_prod]
  have hpowerset :
      (∑ s ∈ t.powerset, (-2 : ℤ) ^ s.card * ((∏ i ∈ s, (u i).val : ℕ) : ℤ)) =
        1 + (-2 : ℤ) * ∑ s ∈ t.powerset.filter Finset.Nonempty,
          (-2 : ℤ) ^ (s.card - 1) * ((∏ i ∈ s, (u i).val : ℕ) : ℤ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not t.powerset Finset.Nonempty
      (fun s ↦ (-2 : ℤ) ^ s.card * ((∏ i ∈ s, (u i).val : ℕ) : ℤ))
    have hnot : (t.powerset.filter fun s ↦ ¬s.Nonempty) = {∅} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ Finset.empty_subset t, h⟩⟩
    rw [← hsplit, hnot, Finset.sum_singleton, Finset.card_empty, pow_zero, Finset.prod_empty,
      Nat.cast_one, mul_one, add_comm]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Finset.mem_filter.mp hs).2.card_pos]
  have hlhs : (∏ i ∈ t, (1 + (-2 : ℤ) * ((u i).val : ℤ))) =
      1 - 2 * ((∑ i ∈ t, u i).val : ℤ) := by
    convert zmod2_prod_one_sub_two_val t u using 2 with i; ring
  rw [hlhs, hpowerset] at hprod; linarith

/-- Inclusion-exclusion formula (`eqn_1`) for Hamming weight of binary linear combinations over
an arbitrary `Finset α`. -/
theorem hammingNorm_finset_sum_inclusionExclusion {α ι : Type*} [Fintype ι]
    (t : Finset α) (a : α → ZMod 2) (x : α → (ι → ZMod 2)) :
    (hammingNorm (∑ i ∈ t, a i • x i) : ℤ) =
      ∑ s ∈ t.powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ (s.card - 1) * ((∏ i ∈ s, (a i).val : ℕ) : ℤ) *
          (hammingNorm (∏ i ∈ s, x i) : ℤ) := by
  classical
  have hwt : ∀ v : ι → ZMod 2, (hammingNorm v : ℤ) = ∑ j : ι, ((v j).val : ℤ) := fun v ↦ by
    rw [← sum_val_eq_hammingNorm v, Nat.cast_sum]
  rw [hwt (∑ i ∈ t, a i • x i)]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord : ∀ j : ι, ((∑ i ∈ t, a i * x i j).val : ℤ) =
      ∑ s ∈ t.powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ (s.card - 1) * ((∏ i ∈ s, (a i).val : ℕ) : ℤ) *
          (((∏ i ∈ s, x i) j).val : ℤ) := by
    intro j; rw [zmod2_bit_inclusionExclusion t (fun i ↦ a i * x i j)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_assoc]; congr 1; rw [← Nat.cast_mul]; congr 1
    simp_rw [zmod2_val_mul, Finset.prod_mul_distrib, ← zmod2_prod_val, Finset.prod_apply]
  simp_rw [hcoord]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← Finset.mul_sum, hwt (∏ i ∈ s, x i)]

/-- Inclusion-exclusion formula (`eqn_1`) for `∑ i : Fin k, a i • x i`. -/
theorem hammingNorm_sum_inclusionExclusion {k : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin k → ZMod 2) (x : Fin k → (ι → ZMod 2)) :
    (hammingNorm (∑ i, a i • x i) : ℤ) =
      ∑ s ∈ Finset.univ.powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ (s.card - 1) * ((∏ i ∈ s, (a i).val : ℕ) : ℤ) *
          (hammingNorm (∏ i ∈ s, x i) : ℤ) :=
  hammingNorm_finset_sum_inclusionExclusion Finset.univ a x

/-- Cardinality-grouped form of `eqn_1`:
$w_H(\bigoplus_{i=1}^k a_i x_i) = \sum_{r=1}^k (-2)^{r-1} \sum_{|S|=r} (\prod_{i \in S} a_i)
w_H(\prod_{i \in S} x_i)$. -/
theorem hammingNorm_sum_inclusionExclusion_card {k : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin k → ZMod 2) (x : Fin k → (ι → ZMod 2)) :
    (hammingNorm (∑ i, a i • x i) : ℤ) =
      ∑ r ∈ Finset.Icc 1 k, (-2 : ℤ) ^ (r - 1) *
        ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          ((∏ i ∈ s, (a i).val : ℕ) : ℤ) * (hammingNorm (∏ i ∈ s, x i) : ℤ) := by
  rw [hammingNorm_sum_inclusionExclusion]
  have hpart : ((Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty) =
      (Finset.Icc 1 k).biUnion fun r ↦ (Finset.univ : Finset (Fin k)).powersetCard r := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    exact ⟨fun hs ↦ ⟨s.card, ⟨hs.card_pos, by simpa using s.card_le_univ⟩, rfl⟩,
      fun ⟨r, ⟨hr1, _⟩, hcard⟩ ↦ Finset.card_pos.mp (hcard ▸ hr1)⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [(Finset.mem_powersetCard.mp hs).2, mul_assoc]
  · intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂; rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)

private lemma sum_Icc_zmod8_trunc (k : ℕ) (f : ℕ → ZMod 8) :
    (∑ r ∈ Finset.Icc 1 k, (-2 : ZMod 8) ^ (r - 1) * f r) =
      (if 1 ≤ k then f 1 else 0) - 2 * (if 2 ≤ k then f 2 else 0) +
        4 * (if 3 ≤ k then f 3 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    rcases k with _ | _ | _ | k
    · simp
    · simp; ring
    · simp; norm_num [mul_assoc]
    · have h0 : (-2 : ZMod 8) ^ (k + 3) = 0 := by
        rw [pow_add, show (-2 : ZMod 8) ^ 3 = 0 by decide, mul_zero]
      simp only [Nat.add_sub_cancel, h0, zero_mul, add_zero, show 1 ≤ k + 3 by omega,
        show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega, show 1 ≤ k + 4 by omega,
        show 2 ≤ k + 4 by omega, show 3 ≤ k + 4 by omega, ↓reduceIte]

/-- Modulo-$8$ specialization of inclusion-exclusion (`eqn_1`): only subsets of size $1, 2, 3$
contribute. -/
theorem zmod8_hammingNorm_sum {k : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin k → ZMod 2) (x : Fin k → (ι → ZMod 2)) :
    (hammingNorm (∑ i, a i • x i) : ZMod 8) =
      (∑ i : Fin k, ((a i).val : ZMod 8) * (hammingNorm (x i) : ZMod 8)) -
        2 * (∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
          ((∏ i ∈ s, (a i).val : ℕ) : ZMod 8) * (hammingNorm (∏ i ∈ s, x i) : ZMod 8)) +
        4 * (∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 3,
          ((∏ i ∈ s, (a i).val : ℕ) : ZMod 8) * (hammingNorm (∏ i ∈ s, x i) : ZMod 8)) := by
  have hint := congrArg (Int.cast (R := ZMod 8)) (hammingNorm_sum_inclusionExclusion_card a x)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_ofNat] at hint
  rw [hint, sum_Icc_zmod8_trunc]
  have h1 : (if 1 ≤ k then ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 1,
      ((∏ i ∈ s, (a i).val : ℕ) : ZMod 8) * (hammingNorm (∏ i ∈ s, x i) : ZMod 8) else 0) =
      ∑ i : Fin k, ((a i).val : ZMod 8) * (hammingNorm (x i) : ZMod 8) := by
    split_ifs with hk
    · rw [Finset.powersetCard_one, Finset.sum_map]; simp
    · obtain rfl : k = 0 := (by omega); rw [Fin.sum_univ_zero]
  have hdrop : ∀ r : ℕ, (if r ≤ k then ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      ((∏ i ∈ s, (a i).val : ℕ) : ZMod 8) * (hammingNorm (∏ i ∈ s, x i) : ZMod 8) else 0) =
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
        ((∏ i ∈ s, (a i).val : ℕ) : ZMod 8) * (hammingNorm (∏ i ∈ s, x i) : ZMod 8) := by
    intro r; by_cases hk : r ≤ k
    · simp [hk]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        Finset.powersetCard_eq_empty.mpr (by simpa using (by omega : k < r)), Finset.sum_empty]
  rw [h1, hdrop 2, hdrop 3]

/-- Modulo-$4$ specialization of inclusion-exclusion (`eqn_1`): only subsets of size $1$ and $2$
contribute. -/
theorem zmod4_hammingNorm_sum {k : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin k → ZMod 2) (x : Fin k → (ι → ZMod 2)) :
    (hammingNorm (∑ i, a i • x i) : ZMod 4) =
      (∑ i : Fin k, ((a i).val : ZMod 4) * (hammingNorm (x i) : ZMod 4)) +
        2 * (∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
          ((∏ i ∈ s, (a i).val : ℕ) : ZMod 4) * (hammingNorm (∏ i ∈ s, x i) : ZMod 4)) := by
  have hint := congrArg (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) (zmod8_hammingNorm_sum a x)
  simp only [map_natCast, map_add, map_sub, map_mul, map_sum, map_ofNat] at hint
  rw [hint, show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero, sub_eq_add_neg, ← neg_mul,
    show (-2 : ZMod 4) = 2 by decide]

private lemma isDivisible_pow_two_finset_prod_dvd {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {m : ℕ} (hC : C.IsDivisible (2 ^ m)) {κ : Type*} :
    ∀ (r : ℕ) (t : Finset κ) (x : κ → (ι → ZMod 2)), t.card = r → 1 ≤ r → r ≤ m →
      (∀ j ∈ t, x j ∈ C) → 2 ^ (m - r + 1) ∣ hammingNorm (∏ j ∈ t, x j) := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro t x hcard hr1 hrm hx
    have hsum_mem : (∑ j ∈ t, (1 : ZMod 2) • x j) ∈ C :=
      C.sum_mem fun j hj ↦ C.smul_mem 1 (hx j hj)
    have hsum_dvd : (2 : ℤ) ^ m ∣ (hammingNorm (∑ j ∈ t, (1 : ZMod 2) • x j) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (LinearCode.isDivisible_iff.mp hC _ hsum_mem)
    rw [hammingNorm_finset_sum_inclusionExclusion] at hsum_dvd
    have ht_mem : t ∈ t.powerset.filter Finset.Nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Set.Subset.rfl, Finset.card_pos.mp (by omega)⟩
    rw [← Finset.add_sum_erase _ _ ht_mem] at hsum_dvd
    have hproper : (2 : ℤ) ^ m ∣ ∑ s ∈ (t.powerset.filter Finset.Nonempty).erase t,
        (-2 : ℤ) ^ (s.card - 1) * ((∏ i ∈ s, (1 : ZMod 2).val : ℕ) : ℤ) *
          (hammingNorm (∏ i ∈ s, x i) : ℤ) := by
      refine Finset.dvd_sum fun s hs ↦ ?_
      have hne : s ≠ t := (Finset.mem_erase.mp hs).1
      have hfil := Finset.mem_filter.mp (Finset.mem_erase.mp hs).2
      have hsub : s ⊆ t := Finset.mem_powerset.mp hfil.1
      have hsc_lt : s.card < r := hcard ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hs_pos : 1 ≤ s.card := hfil.2.card_pos
      have hdvd_sZ : (2 : ℤ) ^ (m - s.card + 1) ∣ (hammingNorm (∏ j ∈ s, x j) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (ih s.card hsc_lt s x rfl hs_pos (by omega)
          fun j hj ↦ hx j (hsub hj))
      have h2s : (2 : ℤ) ^ (s.card - 1) ∣ (-2 : ℤ) ^ (s.card - 1) := by
        rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, mul_pow]; exact dvd_mul_left _ _
      have hmul := mul_dvd_mul h2s hdvd_sZ
      rw [← pow_add, show (s.card - 1) + (m - s.card + 1) = m by omega] at hmul
      rwa [show ((∏ i ∈ s, (1 : ZMod 2).val : ℕ) : ℤ) = 1 by simp [ZMod.val_one], mul_one]
    have hterm := (Int.dvd_add_left hproper).mp hsum_dvd
    rw [hcard, show ((∏ i ∈ t, (1 : ZMod 2).val : ℕ) : ℤ) = 1 by simp [ZMod.val_one],
      mul_one] at hterm
    have hnat : 2 ^ m ∣ 2 ^ (r - 1) * hammingNorm (∏ j ∈ t, x j) := by
      rw [← Int.natCast_dvd_natCast]; push_cast
      have hneg : (-2 : ℤ) ^ (r - 1) = (-1 : ℤ) ^ (r - 1) * (2 : ℤ) ^ (r - 1) := by
        rw [← mul_pow]; norm_num
      rw [hneg, mul_assoc] at hterm; obtain ⟨q, hq⟩ := hterm
      refine ⟨(-1 : ℤ) ^ (r - 1) * q, ?_⟩
      calc (2 : ℤ) ^ (r - 1) * ↑(hammingNorm (∏ j ∈ t, x j))
          = (-1 : ℤ) ^ (r - 1) * ((-1 : ℤ) ^ (r - 1) *
              ((2 : ℤ) ^ (r - 1) * ↑(hammingNorm (∏ i ∈ t, x i)))) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ = (2 : ℤ) ^ m * ((-1 : ℤ) ^ (r - 1) * q) := by rw [hq]; ring
    rw [show m = (r - 1) + (m - r + 1) by omega, pow_add] at hnat
    exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) (r - 1))).mp hnat

/-- Divisibility implication (`eqn_12`): if $C$ is $2^m$-divisible and $1 \le i \le m$, then for any
$x_1, \dots, x_i \in C$, $2^{m - i + 1} \mid w_H(x_1 * \dots * x_i)$. -/
theorem isDivisible_pow_two_prod_dvd {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {m : ℕ} (hC : C.IsDivisible (2 ^ m))
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (x : Fin i → (ι → ZMod 2)) (hx : ∀ j, x j ∈ C) :
    2 ^ (m - i + 1) ∣ hammingNorm (∏ j, x j) :=
  isDivisible_pow_two_finset_prod_dvd hC i Finset.univ x (Finset.card_fin i) hi1 him
    fun j _ ↦ hx j

end SchurProductsAndInclusionExclusion

end Papers.arxiv_2601_08568
