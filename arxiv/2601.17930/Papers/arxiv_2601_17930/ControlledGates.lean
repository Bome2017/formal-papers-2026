module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Falco, Daniela Falco-Pomares,
   Hermann G. Matthies, "A Rigorous and Self--Contained Proof of the Grover--Rudolph State
   Preparation Algorithm", arXiv:2601.17930 (v2), https://arxiv.org/abs/2601.17930. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17930.QuantumRegisters
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.NoncommProd

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Selective and Controlled One-Qubit Operations, Rotations, and CNOT Decomposition

Formalization of selective and pattern-controlled one-qubit unitaries, real rotation and Pauli
gates, branch-diagonal active-register operators, and the pattern-controlled decomposition of
multi-qubit CNOT gates from Sections 2.3, 2.4, and 6.1 of Falco, Falco-Pomares, and Matthies,
*A Rigorous and Self-Contained Proof of the Grover-Rudolph State Preparation Algorithm*
(`arXiv:2601.17930v2`).

## Main declarations

- **Selective & controlled one-qubit operations** (Section 2.3): `otherQubit`, `controlBits`,
  `combineQubit`, `selectiveGate`, `controlledGate`, `controlledGate_mem_unitaryGroup`,
  `prod_controlledGate_eq_sum`, `prod_controlledGate_apply`, `univ_prod_controlledGate_apply`,
  `prod_controlledGate_mem_unitaryGroup`, `univ_prod_controlledGate_mem_unitaryGroup`.
- **Single-qubit rotation & Pauli gates** (Sections 2.4 & 6.1): `rotMat`, `ryMat`,
  `pauliXMatC`, `pauliYMatC`, `rotMat_eq_ryMat`, `ryMat_zero`, `ryMat_add`,
  `exp_neg_I_half_smul_pauliYMatC`, `pauliXMatC_mul_self`, `pauliXMatC_mul_ryMat`,
  `pauliXMatC_pow_mul_ryMat`, `rotMat_mem_unitaryGroup`, `ryMat_mem_unitaryGroup`,
  `pauliXMatC_mem_unitaryGroup`, `pauliYMatC_mem_unitaryGroup`.
- **Multi-qubit CNOT & branch-diagonal calculus** (Section 6.1): `cnotBitPerm`, `cnotGate`,
  `cnotGate_apply_of_ne`, `cnotGate_mul_self_of_ne`, `cnotGate_mem_unitaryGroup_of_ne`,
  `cnotGate_mulVec_compKet`, `cnotGate_eq_prod_controlled_pauliX`,
  `cnotGate_add_two_eq_prod_controlled_pauliX`, `branchOp`, `branchOp_mul`,
  `singleQubitEmbed_zero_eq_branchOp`, `cnotGate_eq_branchOp`.

## Source correspondence

- `arXiv:2601.17930v2`:
  - Section 2.3 (Selective and controlled one-qubit operations): `otherQubit`, `controlBits`,
    `combineQubit`, `selectiveGate`, `controlledGate`, `controlledGate_mem_unitaryGroup`,
    `prod_controlledGate_apply`, `prod_controlledGate_mem_unitaryGroup`.
  - Section 2.4 (Rotation primitives and amplitude encoding objective): `rotMat`,
    `rotMat_mem_unitaryGroup`.
  - Section 6.1 (Dictionary gates and CNOT decomposition): `ryMat`, `pauliXMatC`, `pauliYMatC`,
    `rotMat_eq_ryMat`, `ryMat_zero`, `ryMat_add`, `exp_neg_I_half_smul_pauliYMatC`,
    `pauliXMatC_mul_self`, `pauliXMatC_mul_ryMat`, `pauliXMatC_pow_mul_ryMat`,
    `ryMat_mem_unitaryGroup`, `pauliXMatC_mem_unitaryGroup`, `pauliYMatC_mem_unitaryGroup`,
    `cnotGate`, `cnotGate_mul_self_of_ne`, `cnotGate_mem_unitaryGroup_of_ne`,
    `cnotGate_eq_prod_controlled_pauliX`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Function Matrix

namespace Papers.arxiv_2601_17930

/-! ### 1. Selective and Controlled One-Qubit Operations -/

section SelectiveAndControlledGates

/-- Injection of the `n - 1` remaining qubit positions into `Fin n` skipping `ℓ`. -/
def otherQubit {n : ℕ} (ℓ : Fin n) (k : Fin (n - 1)) : Fin n :=
  ((ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm).succAbove k).cast (Nat.sub_add_cancel ℓ.pos)

/-- Definitional expansion of `otherQubit`. -/
theorem otherQubit_def {n : ℕ} (ℓ : Fin n) (k : Fin (n - 1)) :
    otherQubit ℓ k =
      ((ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm).succAbove k).cast (Nat.sub_add_cancel ℓ.pos) :=
  rfl

/-- `otherQubit ℓ k` never equals `ℓ`. -/
@[simp] theorem otherQubit_ne {n : ℕ} (ℓ : Fin n) (k : Fin (n - 1)) :
    otherQubit ℓ k ≠ ℓ := by
  intro h
  have h' : (ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm).succAbove k =
      ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm := by
    ext; simpa [otherQubit_def] using congrArg Fin.val h
  exact Fin.succAbove_ne _ _ h'

/-- `otherQubit ℓ` is injective. -/
theorem otherQubit_injective {n : ℕ} (ℓ : Fin n) : Function.Injective (otherQubit ℓ) := by
  intro k₁ k₂ h
  apply Fin.succAbove_right_injective (p := ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm)
  ext; simpa [otherQubit_def] using congrArg Fin.val h

/-- Every qubit `j : Fin n` is either `ℓ` or `otherQubit ℓ k` for some `k : Fin (n - 1)`. -/
theorem eq_self_or_eq_otherQubit {n : ℕ} (ℓ j : Fin n) :
    j = ℓ ∨ ∃ k : Fin (n - 1), j = otherQubit ℓ k := by
  rcases Fin.eq_self_or_eq_succAbove (ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm)
      (j.cast (Nat.sub_add_cancel ℓ.pos).symm) with h | ⟨k, hk⟩
  · left; ext; simpa using congrArg Fin.val h
  · right; refine ⟨k, ?_⟩; ext; simpa [otherQubit_def] using congrArg Fin.val hk

/-- When `ℓ = 0`, `otherQubit ⟨0, hn⟩ k` is `⟨k.1 + 1, by omega⟩`. -/
@[simp] theorem otherQubit_zero {n : ℕ} (hn : 0 < n) (k : Fin (n - 1)) :
    otherQubit ⟨0, hn⟩ k = ⟨k.1 + 1, by omega⟩ := by
  ext; have hcast : (⟨0, hn⟩ : Fin n).cast (Nat.sub_add_cancel hn).symm = 0 := rfl
  simp [otherQubit_def, hcast]

/-- Extract the `(n - 1)`-bit control substring on all qubits other than `ℓ`. -/
def controlBits {n : ℕ} (ℓ : Fin n) (x : Fin n → Fin 2) : Fin (n - 1) → Fin 2 :=
  fun k ↦ x (otherQubit ℓ k)

/-- Definitional expansion of `controlBits`. -/
theorem controlBits_def {n : ℕ} (ℓ : Fin n) (x : Fin n → Fin 2) :
    controlBits ℓ x = fun k ↦ x (otherQubit ℓ k) := rfl

/-- Entrywise evaluation of `controlBits`. -/
@[simp, grind =] theorem controlBits_apply {n : ℕ} (ℓ : Fin n) (x : Fin n → Fin 2)
    (k : Fin (n - 1)) :
    controlBits ℓ x k = x (otherQubit ℓ k) := rfl

/-- Two bitstrings have equal `controlBits ℓ` iff they agree on all qubits `j ≠ ℓ`. -/
theorem controlBits_eq_iff {n : ℕ} (ℓ : Fin n) (x y : Fin n → Fin 2) :
    controlBits ℓ x = controlBits ℓ y ↔ ∀ j : Fin n, j ≠ ℓ → x j = y j := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ funext fun k ↦ h (otherQubit ℓ k) (otherQubit_ne ℓ k)⟩
  rcases eq_self_or_eq_otherQubit ℓ j with rfl | ⟨k, rfl⟩
  · exact False.elim (hj rfl)
  · exact congrFun h k

/-- Extensionality for $n$-bitstrings in terms of qubit `ℓ` and `controlBits ℓ`. -/
theorem eq_of_controlBits_eq_of_apply_eq {n : ℕ} (ℓ : Fin n) {x y : Fin n → Fin 2}
    (hc : controlBits ℓ x = controlBits ℓ y) (hℓ : x ℓ = y ℓ) : x = y := by
  funext j
  rcases eq_or_ne j ℓ with rfl | hj
  · exact hℓ
  · exact (controlBits_eq_iff ℓ x y).mp hc j hj

/-- Insert target bit `b` at position `ℓ` into a control bitstring `z : Fin (n - 1) → Fin 2`. -/
def combineQubit {n : ℕ} (ℓ : Fin n) (b : Fin 2) (z : Fin (n - 1) → Fin 2) : Fin n → Fin 2 :=
  fun j ↦
    (Fin.insertNth (α := fun _ ↦ Fin 2) (ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm) b z)
      (j.cast (Nat.sub_add_cancel ℓ.pos).symm)

/-- Definitional expansion of `combineQubit`. -/
theorem combineQubit_def {n : ℕ} (ℓ : Fin n) (b : Fin 2) (z : Fin (n - 1) → Fin 2) :
    combineQubit ℓ b z =
      fun j ↦
        (Fin.insertNth (α := fun _ ↦ Fin 2) (ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm) b z)
          (j.cast (Nat.sub_add_cancel ℓ.pos).symm) := rfl

/-- Evaluating `combineQubit ℓ b z` at `ℓ` returns `b`. -/
@[simp] theorem combineQubit_self {n : ℕ} (ℓ : Fin n) (b : Fin 2) (z : Fin (n - 1) → Fin 2) :
    combineQubit ℓ b z ℓ = b := by
  rw [combineQubit_def]
  exact Fin.insertNth_apply_same (α := fun _ ↦ Fin 2)
    (ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm) b z

/-- `controlBits ℓ` of `combineQubit ℓ b z` returns `z`. -/
@[simp]
theorem controlBits_combineQubit {n : ℕ} (ℓ : Fin n) (b : Fin 2) (z : Fin (n - 1) → Fin 2) :
    controlBits ℓ (combineQubit ℓ b z) = z := by
  ext k
  have hcast :
      (otherQubit ℓ k).cast (Nat.sub_add_cancel ℓ.pos).symm =
        (ℓ.cast (Nat.sub_add_cancel ℓ.pos).symm).succAbove k := by
    ext; simp [otherQubit_def]
  simp only [controlBits_apply, combineQubit_def, hcast, Fin.insertNth_apply_succAbove]

/-- Reassembling `x ℓ` and `controlBits ℓ x` via `combineQubit` recovers `x`. -/
@[simp]
theorem combineQubit_apply_controlBits {n : ℕ} (ℓ : Fin n) (x : Fin n → Fin 2) :
    combineQubit ℓ (x ℓ) (controlBits ℓ x) = x :=
  eq_of_controlBits_eq_of_apply_eq ℓ (controlBits_combineQubit ℓ _ _) (combineQubit_self ℓ _ _)

private theorem sum_fiber_controlBits {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (f : (Fin n → Fin 2) → ℂ) (hf : ∀ y, controlBits ℓ y ≠ z → f y = 0) :
    ∑ y : Fin n → Fin 2, f y = ∑ b : Fin 2, f (combineQubit ℓ b z) := by
  classical
  let s : Finset (Fin n → Fin 2) := Finset.univ.image (fun b : Fin 2 ↦ combineQubit ℓ b z)
  have hsub : ∑ y : Fin n → Fin 2, f y = ∑ y ∈ s, f y := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun y _ hy ↦ ?_).symm
    refine hf y fun hctrl ↦ hy (Finset.mem_image.mpr ⟨y ℓ, Finset.mem_univ _, ?_⟩)
    rw [← hctrl, combineQubit_apply_controlBits]
  rw [hsub, Finset.sum_image]
  intro b₁ _ b₂ _ h; simpa using congrFun h ℓ

/-- Selective (rank-one branch-supported) operator
$\mathrm{C}_{\mathbf{z}}^{(\ell)}(U) := |z_1\cdots z_{\ell-1}\rangle\langle z_1\cdots z_{\ell-1}|
\otimes U \otimes |z_{\ell+1}\cdots z_n\rangle\langle z_{\ell+1}\cdots z_n|$. -/
def selectiveGate {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : QubitMatrix n :=
  Matrix.of fun x y ↦
    if controlBits ℓ x = z ∧ controlBits ℓ y = z then U (x ℓ) (y ℓ) else 0

/-- Definitional expansion of `selectiveGate`. -/
theorem selectiveGate_def {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    selectiveGate ℓ z U =
      Matrix.of fun x y ↦
        if controlBits ℓ x = z ∧ controlBits ℓ y = z then U (x ℓ) (y ℓ) else 0 := rfl

/-- Entrywise evaluation of `selectiveGate`. -/
@[simp, grind =]
theorem selectiveGate_apply {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin n → Fin 2) :
    selectiveGate ℓ z U x y =
      if controlBits ℓ x = z ∧ controlBits ℓ y = z then U (x ℓ) (y ℓ) else 0 := rfl

/-- Conjugate transpose of `selectiveGate`. -/
@[simp]
theorem selectiveGate_conjTranspose {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (selectiveGate ℓ z U)ᴴ = selectiveGate ℓ z Uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, selectiveGate_apply, RCLike.star_def]
  by_cases h : controlBits ℓ x = z ∧ controlBits ℓ y = z
  · simp [h]
  · simp [h, and_comm]

/-- Product of two `selectiveGate` operators on the same branch `z`. -/
theorem selectiveGate_mul_same {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    selectiveGate ℓ z U * selectiveGate ℓ z V = selectiveGate ℓ z (U * V) := by
  ext x w; rw [Matrix.mul_apply, selectiveGate_apply]
  by_cases hxw : controlBits ℓ x = z ∧ controlBits ℓ w = z
  · rw [ite_eq_left hxw, sum_fiber_controlBits ℓ z]
    · simp [hxw, Matrix.mul_apply]
    · intro y hy; simp [hy]
  · rw [ite_eq_right hxw]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp only [selectiveGate_apply]
    split_ifs with h1 h2
    · exact False.elim (hxw ⟨h1.1, h2.2⟩)
    · simp
    · simp
    · simp

/-- Orthogonality of `selectiveGate` operators on distinct control patterns `z₁ ≠ z₂`. -/
theorem selectiveGate_mul_of_ne {n : ℕ} (ℓ : Fin n) {z₁ z₂ : Fin (n - 1) → Fin 2}
    (hz : z₁ ≠ z₂) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    selectiveGate ℓ z₁ U * selectiveGate ℓ z₂ V = 0 := by
  ext x w; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  simp only [selectiveGate_apply]
  split_ifs with h1 h2
  · exact False.elim (hz (h1.2.symm.trans h2.1))
  · simp
  · simp
  · simp

private theorem sum_selectiveGate_mul {n : ℕ} (ℓ : Fin n)
    (s t : Finset (Fin (n - 1) → Fin 2))
    (f g : (Fin (n - 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ z ∈ s, selectiveGate ℓ z (f z)) * (∑ w ∈ t, selectiveGate ℓ w (g w)) =
      ∑ z ∈ s ∩ t, selectiveGate ℓ z (f z * g z) := by
  classical
  rw [Matrix.sum_mul]
  have hrow : ∀ z ∈ s,
      selectiveGate ℓ z (f z) * (∑ w ∈ t, selectiveGate ℓ w (g w)) =
        if z ∈ t then selectiveGate ℓ z (f z * g z) else 0 := by
    intro z _; rw [Matrix.mul_sum]
    by_cases hzt : z ∈ t
    · rw [ite_eq_left hzt, Finset.sum_eq_single z]
      · exact selectiveGate_mul_same ℓ z (f z) (g z)
      · intro w _ hw; exact selectiveGate_mul_of_ne ℓ hw.symm (f z) (g w)
      · intro hnot; exact False.elim (hnot hzt)
    · rw [ite_eq_right hzt]
      exact Finset.sum_eq_zero fun w hw ↦
        selectiveGate_mul_of_ne ℓ (by intro heq; rw [← heq] at hw; exact hzt hw) (f z) (g w)
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter]; congr 1

/-- Summing `selectiveGate ℓ z U` over all control patterns `z` yields `singleQubitEmbed ℓ U`. -/
theorem sum_selectiveGate_eq_singleQubitEmbed {n : ℕ} (ℓ : Fin n)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ z : Fin (n - 1) → Fin 2, selectiveGate ℓ z U = singleQubitEmbed ℓ U := by
  ext x y; rw [Matrix.sum_apply, singleQubitEmbed_apply]
  have hiff : (∀ j, j ≠ ℓ → x j = y j) ↔ controlBits ℓ x = controlBits ℓ y :=
    (controlBits_eq_iff ℓ x y).symm
  by_cases hxy : controlBits ℓ x = controlBits ℓ y
  · rw [ite_eq_left (hiff.mpr hxy)]; simp [hxy, eq_comm]
  · rw [ite_eq_right (mt hiff.mp hxy)]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp only [selectiveGate_apply]; split_ifs with hz
    · exact False.elim (hxy (hz.1.trans hz.2.symm))
    · rfl

/-- Resolution of the identity for selective branch projectors:
$\sum_{\mathbf{z}} \mathrm{C}_{\mathbf{z}}^{(\ell)}(I_2) = I_{2^n}$. -/
theorem sum_selectiveGate_one {n : ℕ} (ℓ : Fin n) :
    ∑ z : Fin (n - 1) → Fin 2, selectiveGate ℓ z 1 = 1 := by
  rw [sum_selectiveGate_eq_singleQubitEmbed, singleQubitEmbed_one]

/-- Controlled one-qubit gate
$\mathrm{CC}_{\mathbf{z}}^{(\ell)}(U) := \mathrm{C}_{\mathbf{z}}^{(\ell)}(U) +
\sum_{\mathbf{z}' \ne \mathbf{z}} \mathrm{C}_{\mathbf{z}'}^{(\ell)}(I_2)$
acting as $U$ on qubit $\ell$ when the remaining qubits match $\mathbf{z}$, and as the identity
otherwise. -/
def controlledGate {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : QubitMatrix n :=
  selectiveGate ℓ z U + ∑ z' ∈ Finset.univ.erase z, selectiveGate ℓ z' 1

/-- Definitional expansion of `controlledGate`. -/
theorem controlledGate_def {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    controlledGate ℓ z U =
      selectiveGate ℓ z U + ∑ z' ∈ Finset.univ.erase z, selectiveGate ℓ z' 1 := rfl

/-- Entrywise evaluation of `controlledGate`. -/
theorem controlledGate_apply {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin n → Fin 2) :
    controlledGate ℓ z U x y =
      if controlBits ℓ x = controlBits ℓ y then
        if controlBits ℓ x = z then U (x ℓ) (y ℓ)
        else if x ℓ = y ℓ then 1 else 0
      else 0 := by
  rw [controlledGate_def, Matrix.add_apply, Matrix.sum_apply, selectiveGate_apply]
  by_cases hxy : controlBits ℓ x = controlBits ℓ y
  · rw [ite_eq_left hxy]
    by_cases hxz : controlBits ℓ x = z
    · rw [ite_eq_left hxz, ite_eq_left ⟨hxz, hxy ▸ hxz⟩]
      have hsum : (∑ z' ∈ Finset.univ.erase z, selectiveGate ℓ z' 1 x y) = 0 := by
        refine Finset.sum_eq_zero fun z' hz' ↦ ?_
        rw [selectiveGate_apply, ite_eq_right]
        intro h; exact (Finset.mem_erase.mp hz').1 (h.1.symm.trans hxz)
      rw [hsum, add_zero]
    · rw [ite_eq_right hxz, ite_eq_right (fun h ↦ hxz h.1), zero_add]
      have hmem : controlBits ℓ x ∈ Finset.univ.erase z :=
        Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (controlBits ℓ x)]
      · simp [hxy, Matrix.one_apply]
      · intro z' _ hz'; rw [selectiveGate_apply, ite_eq_right]; intro h; exact hz' h.1.symm
      · intro hnot; exact False.elim (hnot hmem)
  · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy (h.1.trans h.2.symm)), zero_add]
    refine Finset.sum_eq_zero fun z' _ ↦ ?_
    rw [selectiveGate_apply, ite_eq_right]; intro h; exact hxy (h.1.trans h.2.symm)

/-- Controlled identity gate equals the identity matrix:
$\mathrm{CC}_{\mathbf{z}}^{(\ell)}(I_2) = I_{2^n}$. -/
@[simp]
theorem controlledGate_one {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2) :
    controlledGate ℓ z 1 = 1 := by
  rw [controlledGate_def, Finset.add_sum_erase Finset.univ (fun z' ↦ selectiveGate ℓ z' 1)
    (Finset.mem_univ z), sum_selectiveGate_one]

/-- Conjugate transpose of `controlledGate`:
$\bigl(\mathrm{CC}_{\mathbf{z}}^{(\ell)}(U)\bigr)^\dagger =
\mathrm{CC}_{\mathbf{z}}^{(\ell)}(U^\dagger)$. -/
@[simp]
theorem controlledGate_conjTranspose {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (controlledGate ℓ z U)ᴴ = controlledGate ℓ z Uᴴ := by
  rw [controlledGate_def, controlledGate_def, Matrix.conjTranspose_add,
    selectiveGate_conjTranspose, Matrix.conjTranspose_sum]
  congr 1; refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [selectiveGate_conjTranspose, Matrix.conjTranspose_one]

/-- Multiplication of controlled gates on the same control pattern `z`:
$\mathrm{CC}_{\mathbf{z}}^{(\ell)}(U) \, \mathrm{CC}_{\mathbf{z}}^{(\ell)}(V) =
\mathrm{CC}_{\mathbf{z}}^{(\ell)}(U V)$. -/
theorem controlledGate_mul_same {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    controlledGate ℓ z U * controlledGate ℓ z V = controlledGate ℓ z (U * V) := by
  rw [controlledGate_def, controlledGate_def, controlledGate_def,
    ← Finset.sum_singleton (fun w ↦ selectiveGate ℓ w U) z,
    ← Finset.sum_singleton (fun w ↦ selectiveGate ℓ w V) z,
    ← Finset.sum_singleton (fun w ↦ selectiveGate ℓ w (U * V)) z,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    sum_selectiveGate_mul, sum_selectiveGate_mul, sum_selectiveGate_mul, sum_selectiveGate_mul]
  have hi1 : ({z} ∩ Finset.univ.erase z : Finset (Fin (n - 1) → Fin 2)) = ∅ := by simp
  have hi2 : (Finset.univ.erase z ∩ {z} : Finset (Fin (n - 1) → Fin 2)) = ∅ := by simp
  simp [hi1, hi2]

/-- Multiplication of controlled gates on distinct control patterns `z₁ ≠ z₂`. -/
theorem controlledGate_mul_of_ne {n : ℕ} (ℓ : Fin n) {z₁ z₂ : Fin (n - 1) → Fin 2}
    (hz : z₁ ≠ z₂) (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    controlledGate ℓ z₁ U₁ * controlledGate ℓ z₂ U₂ =
      selectiveGate ℓ z₁ U₁ + selectiveGate ℓ z₂ U₂ +
        ∑ z' ∈ (Finset.univ.erase z₁).erase z₂, selectiveGate ℓ z' 1 := by
  rw [controlledGate_def, controlledGate_def,
    ← Finset.sum_singleton (fun w ↦ selectiveGate ℓ w U₁) z₁,
    ← Finset.sum_singleton (fun w ↦ selectiveGate ℓ w U₂) z₂,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    sum_selectiveGate_mul, sum_selectiveGate_mul, sum_selectiveGate_mul, sum_selectiveGate_mul]
  have hi1 : ({z₁} ∩ {z₂} : Finset (Fin (n - 1) → Fin 2)) = ∅ :=
    Finset.singleton_inter_of_notMem (by simp [hz])
  have hi2 : ({z₁} ∩ Finset.univ.erase z₂ : Finset (Fin (n - 1) → Fin 2)) = {z₁} :=
    Finset.singleton_inter_of_mem (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩)
  have hi3 : (Finset.univ.erase z₁ ∩ {z₂} : Finset (Fin (n - 1) → Fin 2)) = {z₂} := by
    rw [Finset.inter_comm]
    exact Finset.singleton_inter_of_mem (Finset.mem_erase.mpr ⟨hz.symm, Finset.mem_univ _⟩)
  have hi4 :
      (Finset.univ.erase z₁ ∩ Finset.univ.erase z₂ : Finset (Fin (n - 1) → Fin 2)) =
        (Finset.univ.erase z₁).erase z₂ := by ext z; simp [and_comm]
  rw [hi1, hi2, hi3, hi4]; simp [add_assoc]

/-- Controlled one-qubit gates on distinct control patterns commute. -/
theorem commute_controlledGate_of_ne {n : ℕ} (ℓ : Fin n) {z₁ z₂ : Fin (n - 1) → Fin 2}
    (hz : z₁ ≠ z₂) (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (controlledGate ℓ z₁ U₁) (controlledGate ℓ z₂ U₂) := by
  have herase : (Finset.univ.erase z₁).erase z₂ = (Finset.univ.erase z₂).erase z₁ := by
    ext z; simp [and_comm]
  rw [Commute, SemiconjBy, controlledGate_mul_of_ne ℓ hz, controlledGate_mul_of_ne ℓ hz.symm,
    herase, add_comm (selectiveGate ℓ z₁ U₁)]

/-- Pairwise commutativity of `controlledGate ℓ z (U z)` over any `Finset` of control patterns. -/
theorem pairwise_commute_controlledGate {n : ℕ} (ℓ : Fin n)
    (U : (Fin (n - 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (s : Finset (Fin (n - 1) → Fin 2)) :
    (s : Set (Fin (n - 1) → Fin 2)).Pairwise (Commute on fun z ↦ controlledGate ℓ z (U z)) :=
  fun _ _ _ _ hz ↦ commute_controlledGate_of_ne ℓ hz _ _

/-- `controlledGate` preserves unitarity: if $U \in \mathrm{U}(2)$, then
$\mathrm{CC}_{\mathbf{z}}^{(\ell)}(U) \in \mathrm{U}(2^n)$. -/
theorem controlledGate_mem_unitaryGroup {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    controlledGate ℓ z U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [controlledGate_conjTranspose, controlledGate_mul_same, hU, controlledGate_one]

/-- Sum decomposition of a product of controlled gates over a subset
$s \subseteq \mathbb{Z}_2^{n-1}$:
$\prod_{z \in s} \mathrm{CC}_z^{(\ell)}(U_z) = \sum_{z \in s} \mathrm{C}_z^{(\ell)}(U_z) +
\sum_{z' \notin s} \mathrm{C}_{z'}^{(\ell)}(I_2)$. -/
theorem prod_controlledGate_eq_sum {n : ℕ} (ℓ : Fin n)
    (s : Finset (Fin (n - 1) → Fin 2)) (U : (Fin (n - 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : (s : Set (Fin (n - 1) → Fin 2)).Pairwise
      (Commute on fun z ↦ controlledGate ℓ z (U z))) :
    s.noncommProd (fun z ↦ controlledGate ℓ z (U z)) hcomm =
      (∑ z ∈ s, selectiveGate ℓ z (U z)) +
        ∑ z' ∈ Finset.univ \ s, selectiveGate ℓ z' 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_selectiveGate_one]
  | @insert z₀ s hz₀ ih =>
    have hcomm' : (s : Set (Fin (n - 1) → Fin 2)).Pairwise
        (Commute on fun z ↦ controlledGate ℓ z (U z)) :=
      hcomm.mono (Finset.subset_insert z₀ s)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hz₀, ih hcomm', controlledGate_def,
      ← Finset.sum_singleton (fun w ↦ selectiveGate ℓ w (U w)) z₀,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      sum_selectiveGate_mul, sum_selectiveGate_mul, sum_selectiveGate_mul, sum_selectiveGate_mul]
    have hi1 : ({z₀} ∩ s : Finset (Fin (n - 1) → Fin 2)) = ∅ :=
      Finset.singleton_inter_of_notMem hz₀
    have hi2 : ({z₀} ∩ (Finset.univ \ s) : Finset (Fin (n - 1) → Fin 2)) = {z₀} :=
      Finset.singleton_inter_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z₀, hz₀⟩)
    have hi3 : (Finset.univ.erase z₀ ∩ s : Finset (Fin (n - 1) → Fin 2)) = s := by
      ext z; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun heq ↦ hz₀ (heq ▸ h), trivial⟩, h⟩⟩
    have hi4 :
        (Finset.univ.erase z₀ ∩ (Finset.univ \ s) : Finset (Fin (n - 1) → Fin 2)) =
          Finset.univ \ insert z₀ s := by
      ext z; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_insert, not_or]; tauto
    rw [hi1, hi2, hi3, hi4, Finset.sum_insert hz₀]
    simp only [Finset.sum_empty, Finset.sum_singleton, mul_one, one_mul, zero_add]; abel

/-- Entrywise evaluation of a product of controlled gates over
`s : Finset (Fin (n - 1) → Fin 2)`. -/
theorem prod_controlledGate_apply {n : ℕ} (ℓ : Fin n)
    (s : Finset (Fin (n - 1) → Fin 2)) (U : (Fin (n - 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : (s : Set (Fin (n - 1) → Fin 2)).Pairwise
      (Commute on fun z ↦ controlledGate ℓ z (U z)))
    (x y : Fin n → Fin 2) :
    (s.noncommProd (fun z ↦ controlledGate ℓ z (U z)) hcomm) x y =
      if controlBits ℓ x = controlBits ℓ y then
        if controlBits ℓ x ∈ s then U (controlBits ℓ x) (x ℓ) (y ℓ)
        else if x ℓ = y ℓ then 1 else 0
      else 0 := by
  rw [prod_controlledGate_eq_sum ℓ s U hcomm, Matrix.add_apply, Matrix.sum_apply,
    Matrix.sum_apply]
  by_cases hxy : controlBits ℓ x = controlBits ℓ y
  · rw [ite_eq_left hxy]
    by_cases hxs : controlBits ℓ x ∈ s
    · rw [ite_eq_left hxs, Finset.sum_eq_single (controlBits ℓ x)]
      · have hrem : (∑ z' ∈ Finset.univ \ s, selectiveGate ℓ z' 1 x y) = 0 := by
          refine Finset.sum_eq_zero fun z' hz' ↦ ?_
          rw [selectiveGate_apply, ite_eq_right]
          intro h; exact (Finset.mem_sdiff.mp hz').2 (h.1 ▸ hxs)
        rw [selectiveGate_apply, ite_eq_left ⟨rfl, hxy.symm⟩, hrem, add_zero]
      · intro z _ hz; rw [selectiveGate_apply, ite_eq_right]; intro h; exact hz h.1.symm
      · intro hnot; exact False.elim (hnot hxs)
    · rw [ite_eq_right hxs]
      have hfirst : (∑ z ∈ s, selectiveGate ℓ z (U z) x y) = 0 := by
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        rw [selectiveGate_apply, ite_eq_right]; intro h; exact hxs (h.1 ▸ hz)
      rw [hfirst, zero_add, Finset.sum_eq_single (controlBits ℓ x)]
      · simp [hxy, Matrix.one_apply]
      · intro z' _ hz'; rw [selectiveGate_apply, ite_eq_right]; intro h; exact hz' h.1.symm
      · intro hnot; exact False.elim (hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxs⟩))
  · rw [ite_eq_right hxy]
    have h1 : (∑ z ∈ s, selectiveGate ℓ z (U z) x y) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [selectiveGate_apply, ite_eq_right]; intro h; exact hxy (h.1.trans h.2.symm)
    have h2 : (∑ z' ∈ Finset.univ \ s, selectiveGate ℓ z' 1 x y) = 0 := by
      refine Finset.sum_eq_zero fun z' _ ↦ ?_
      rw [selectiveGate_apply, ite_eq_right]; intro h; exact hxy (h.1.trans h.2.symm)
    rw [h1, h2, add_zero]

/-- Entrywise evaluation of the full product of controlled gates over all $2^{n-1}$ patterns. -/
theorem univ_prod_controlledGate_apply {n : ℕ} (ℓ : Fin n)
    (U : (Fin (n - 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : ((Finset.univ : Finset (Fin (n - 1) → Fin 2)) :
      Set (Fin (n - 1) → Fin 2)).Pairwise (Commute on fun z ↦ controlledGate ℓ z (U z)))
    (x y : Fin n → Fin 2) :
    (Finset.univ.noncommProd (fun z ↦ controlledGate ℓ z (U z)) hcomm) x y =
      if controlBits ℓ x = controlBits ℓ y then U (controlBits ℓ x) (x ℓ) (y ℓ) else 0 := by
  rw [prod_controlledGate_apply]; simp

/-- A product of unitary controlled one-qubit gates is unitary. -/
theorem prod_controlledGate_mem_unitaryGroup {n : ℕ} (ℓ : Fin n)
    (s : Finset (Fin (n - 1) → Fin 2)) (U : (Fin (n - 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : (s : Set (Fin (n - 1) → Fin 2)).Pairwise
      (Commute on fun z ↦ controlledGate ℓ z (U z)))
    (hU : ∀ z ∈ s, U z ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    s.noncommProd (fun z ↦ controlledGate ℓ z (U z)) hcomm ∈
      Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  Finset.noncommProd_induction s (fun z ↦ controlledGate ℓ z (U z)) hcomm
    (fun M ↦ M ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _)
    (fun z hz ↦ controlledGate_mem_unitaryGroup ℓ z (hU z hz))

/-- Full product of unitary controlled one-qubit gates over all $2^{n-1}$ patterns is unitary. -/
theorem univ_prod_controlledGate_mem_unitaryGroup {n : ℕ} (ℓ : Fin n)
    (U : (Fin (n - 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : ((Finset.univ : Finset (Fin (n - 1) → Fin 2)) :
      Set (Fin (n - 1) → Fin 2)).Pairwise (Commute on fun z ↦ controlledGate ℓ z (U z)))
    (hU : ∀ z, U z ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Finset.univ.noncommProd (fun z ↦ controlledGate ℓ z (U z)) hcomm ∈
      Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  prod_controlledGate_mem_unitaryGroup ℓ Finset.univ U hcomm fun z _ ↦ hU z

end SelectiveAndControlledGates

/-! ### 2. Single-Qubit Rotation and Pauli Gates -/

section SingleQubitGates

/-- Real single-qubit rotation matrix
$R(\alpha) := \begin{pmatrix} \cos\alpha & -\sin\alpha \\ \sin\alpha & \cos\alpha \end{pmatrix}$.
-/
noncomputable def rotMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => (Real.cos α : ℂ) | 0, 1 => -(Real.sin α : ℂ)
    | 1, 0 => (Real.sin α : ℂ) | 1, 1 => (Real.cos α : ℂ)

/-- Definitional expansion of `rotMat`. -/
theorem rotMat_def (α : ℝ) :
    rotMat α = Matrix.of fun
      | 0, 0 => (Real.cos α : ℂ) | 0, 1 => -(Real.sin α : ℂ)
      | 1, 0 => (Real.sin α : ℂ) | 1, 1 => (Real.cos α : ℂ) := rfl

/-- The `(0, 0)` entry of `rotMat α` equals `cos α`. -/
@[simp, grind =] theorem rotMat_apply_zero_zero (α : ℝ) : rotMat α 0 0 = Real.cos α := rfl

/-- The `(0, 1)` entry of `rotMat α` equals `-sin α`. -/
@[simp, grind =] theorem rotMat_apply_zero_one (α : ℝ) : rotMat α 0 1 = -Real.sin α := rfl

/-- The `(1, 0)` entry of `rotMat α` equals `sin α`. -/
@[simp, grind =] theorem rotMat_apply_one_zero (α : ℝ) : rotMat α 1 0 = Real.sin α := rfl

/-- The `(1, 1)` entry of `rotMat α` equals `cos α`. -/
@[simp, grind =] theorem rotMat_apply_one_one (α : ℝ) : rotMat α 1 1 = Real.cos α := rfl

/-- Standard $y$-rotation gate
$R_y(\alpha) = \begin{pmatrix} \cos(\alpha/2) & -\sin(\alpha/2) \\
\sin(\alpha/2) & \cos(\alpha/2) \end{pmatrix}$. -/
noncomputable def ryMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => (Real.cos (α / 2) : ℂ) | 0, 1 => -(Real.sin (α / 2) : ℂ)
    | 1, 0 => (Real.sin (α / 2) : ℂ) | 1, 1 => (Real.cos (α / 2) : ℂ)

/-- Definitional expansion of `ryMat`. -/
theorem ryMat_def (α : ℝ) :
    ryMat α = Matrix.of fun
      | 0, 0 => (Real.cos (α / 2) : ℂ) | 0, 1 => -(Real.sin (α / 2) : ℂ)
      | 1, 0 => (Real.sin (α / 2) : ℂ) | 1, 1 => (Real.cos (α / 2) : ℂ) := rfl

/-- The `(0, 0)` entry of `ryMat α` equals `cos (α / 2)`. -/
@[simp, grind =] theorem ryMat_apply_zero_zero (α : ℝ) : ryMat α 0 0 = Real.cos (α / 2) := rfl

/-- The `(0, 1)` entry of `ryMat α` equals `-sin (α / 2)`. -/
@[simp, grind =] theorem ryMat_apply_zero_one (α : ℝ) : ryMat α 0 1 = -Real.sin (α / 2) := rfl

/-- The `(1, 0)` entry of `ryMat α` equals `sin (α / 2)`. -/
@[simp, grind =] theorem ryMat_apply_one_zero (α : ℝ) : ryMat α 1 0 = Real.sin (α / 2) := rfl

/-- The `(1, 1)` entry of `ryMat α` equals `cos (α / 2)`. -/
@[simp, grind =] theorem ryMat_apply_one_one (α : ℝ) : ryMat α 1 1 = Real.cos (α / 2) := rfl

/-- Identification $R(\alpha) = R_y(2\alpha)$. -/
theorem rotMat_eq_ryMat (α : ℝ) : rotMat α = ryMat (2 * α) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_div_cancel_left₀ α two_ne_zero]

/-- Identification $R_y(\alpha) = R(\alpha / 2)$. -/
theorem ryMat_eq_rotMat (α : ℝ) : ryMat α = rotMat (α / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- $R_y(0) = I_2$. -/
@[simp] theorem ryMat_zero : ryMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- $R(0) = I_2$. -/
@[simp] theorem rotMat_zero : rotMat 0 = 1 := by rw [rotMat_eq_ryMat, mul_zero, ryMat_zero]

/-- Group homomorphism law $R_y(\alpha + \beta) = R_y(\alpha) R_y(\beta)$. -/
theorem ryMat_add (α β : ℝ) : ryMat (α + β) = ryMat α * ryMat β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_div, Real.cos_add, Real.sin_add] <;> ring

/-- Group homomorphism law $R(\alpha + \beta) = R(\alpha) R(\beta)$. -/
theorem rotMat_add (α β : ℝ) : rotMat (α + β) = rotMat α * rotMat β := by
  rw [rotMat_eq_ryMat, rotMat_eq_ryMat, rotMat_eq_ryMat, mul_add, ryMat_add]

/-- Conjugate transpose of `ryMat α` equals `ryMat (-α)`. -/
@[simp]
theorem ryMat_conjTranspose (α : ℝ) : (ryMat α)ᴴ = ryMat (-α) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, neg_div]

/-- Conjugate transpose of `rotMat α` equals `rotMat (-α)`. -/
@[simp]
theorem rotMat_conjTranspose (α : ℝ) : (rotMat α)ᴴ = rotMat (-α) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- `ryMat α` belongs to the $2 \times 2$ unitary group $\mathrm{U}(2)$. -/
theorem ryMat_mem_unitaryGroup (α : ℝ) : ryMat α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ryMat_conjTranspose, ← ryMat_add,
    add_neg_cancel, ryMat_zero]

/-- `rotMat α` belongs to the $2 \times 2$ unitary group $\mathrm{U}(2)$. -/
theorem rotMat_mem_unitaryGroup (α : ℝ) : rotMat α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [rotMat_eq_ryMat]; exact ryMat_mem_unitaryGroup (2 * α)

/-- Complex single-qubit Pauli-$X$ gate matrix
$X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliXMat.map Complex.ofReal

/-- Definitional expansion of `pauliXMatC`. -/
theorem pauliXMatC_def : pauliXMatC = QuantumInformation.pauliXMat.map Complex.ofReal := rfl

/-- The `(0, 0)` entry of `pauliXMatC` equals `0`. -/
@[simp, grind =] theorem pauliXMatC_apply_zero_zero : pauliXMatC 0 0 = 0 := by simp [pauliXMatC_def]

/-- The `(0, 1)` entry of `pauliXMatC` equals `1`. -/
@[simp, grind =] theorem pauliXMatC_apply_zero_one : pauliXMatC 0 1 = 1 := by simp [pauliXMatC_def]

/-- The `(1, 0)` entry of `pauliXMatC` equals `1`. -/
@[simp, grind =] theorem pauliXMatC_apply_one_zero : pauliXMatC 1 0 = 1 := by simp [pauliXMatC_def]

/-- The `(1, 1)` entry of `pauliXMatC` equals `0`. -/
@[simp, grind =] theorem pauliXMatC_apply_one_one : pauliXMatC 1 1 = 0 := by simp [pauliXMatC_def]

/-- `pauliXMatC` is Hermitian. -/
@[simp] theorem pauliXMatC_conjTranspose : pauliXMatCᴴ = pauliXMatC := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `pauliXMatC` is an involution: $X \cdot X = I_2$. -/
@[simp] theorem pauliXMatC_mul_self : pauliXMatC * pauliXMatC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `pauliXMatC ^ 2 = 1`. -/
@[simp] theorem pauliXMatC_sq : pauliXMatC ^ 2 = 1 := by
  rw [sq, pauliXMatC_mul_self]

/-- Parity reduction for powers of `pauliXMatC`: `pauliXMatC ^ k = pauliXMatC ^ (k % 2)`. -/
theorem pauliXMatC_pow_mod_two (k : ℕ) : pauliXMatC ^ k = pauliXMatC ^ (k % 2) := by
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, pauliXMatC_sq, one_pow, one_mul]

/-- `pauliXMatC` belongs to $\mathrm{U}(2)$. -/
theorem pauliXMatC_mem_unitaryGroup : pauliXMatC ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliXMatC_conjTranspose,
    pauliXMatC_mul_self]

/-- Complex single-qubit Pauli-$Y$ gate matrix
$Y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
noncomputable def pauliYMatC : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliYMat

/-- Definitional expansion of `pauliYMatC`. -/
theorem pauliYMatC_def : pauliYMatC = QuantumInformation.pauliYMat := rfl

/-- The `(0, 0)` entry of `pauliYMatC` equals `0`. -/
@[simp, grind =] theorem pauliYMatC_apply_zero_zero : pauliYMatC 0 0 = 0 :=
  QuantumInformation.pauliYMat_apply_zero_zero

/-- The `(0, 1)` entry of `pauliYMatC` equals `-i`. -/
@[simp, grind =] theorem pauliYMatC_apply_zero_one : pauliYMatC 0 1 = -Complex.I :=
  QuantumInformation.pauliYMat_apply_zero_one

/-- The `(1, 0)` entry of `pauliYMatC` equals `i`. -/
@[simp, grind =] theorem pauliYMatC_apply_one_zero : pauliYMatC 1 0 = Complex.I :=
  QuantumInformation.pauliYMat_apply_one_zero

/-- The `(1, 1)` entry of `pauliYMatC` equals `0`. -/
@[simp, grind =] theorem pauliYMatC_apply_one_one : pauliYMatC 1 1 = 0 :=
  QuantumInformation.pauliYMat_apply_one_one

/-- `pauliYMatC` is Hermitian. -/
@[simp] theorem pauliYMatC_conjTranspose : pauliYMatCᴴ = pauliYMatC :=
  QuantumInformation.pauliYMat_conjTranspose

/-- `pauliYMatC` is an involution: $Y \cdot Y = I_2$. -/
@[simp] theorem pauliYMatC_mul_self : pauliYMatC * pauliYMatC = 1 :=
  QuantumInformation.pauliYMat_mul_self

/-- `pauliYMatC` belongs to $\mathrm{U}(2)$. -/
theorem pauliYMatC_mem_unitaryGroup : pauliYMatC ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliYMatC_conjTranspose,
    pauliYMatC_mul_self]

/-- Matrix exponential realization of $R_y(\alpha)$ (Section 6.1):
$\exp\!\bigl(-\frac{i\alpha}{2} Y\bigr) = R_y(\alpha)$. -/
theorem exp_neg_I_half_smul_pauliYMatC (α : ℝ) :
    NormedSpace.exp ((-Complex.I * ((α / 2 : ℝ) : ℂ)) • pauliYMatC) = ryMat α := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hs2 : s ^ 2 = (2 : ℂ)⁻¹ := by
    dsimp [s]
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun | 0, 0 => s | 0, 1 => s | 1, 0 => s * Complex.I | 1, 1 => -s * Complex.I
  let V : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun | 0, 0 => s | 0, 1 => -s * Complex.I | 1, 0 => s | 1, 1 => s * Complex.I
  have hUV : U * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (2 : ℂ) * hs2
    · linear_combination (2 : ℂ) * hs2 - 2 * s ^ 2 * hI2
  have hVU : V * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (2 : ℂ) * hs2 - s ^ 2 * hI2
    · linear_combination s ^ 2 * hI2
    · linear_combination s ^ 2 * hI2
    · linear_combination (2 : ℂ) * hs2 - s ^ 2 * hI2
  let instInv : Invertible U := ⟨V, hVU, hUV⟩
  have hUinv : U⁻¹ = V := Matrix.inv_eq_right_inv hUV
  let θ : ℂ := ((α / 2 : ℝ) : ℂ)
  let d : Fin 2 → ℂ := ![-Complex.I * θ, Complex.I * θ]
  have hconj : (-Complex.I * θ) • pauliYMatC = U * Matrix.diagonal d * U⁻¹ := by
    rw [hUinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, V, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    · linear_combination (-2 * θ * Complex.I ^ 2 : ℂ) * hs2
    · linear_combination (2 * θ * Complex.I ^ 2 : ℂ) * hs2
  rw [show (-Complex.I * ((α / 2 : ℝ) : ℂ)) • pauliYMatC = (-Complex.I * θ) • pauliYMatC from rfl,
    hconj, Matrix.exp_conj (U := U) (hy := ⟨⟨U, V, hUV, hVU⟩, rfl⟩),
    Matrix.exp_diagonal, hUinv]
  have hexp_eval : ∀ i : Fin 2, NormedSpace.exp d i = Complex.exp (d i) := by
    intro i
    have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ • d ^ n)) := by
      simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℚ) d
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ)]
    dsimp only
    rw [Pi.tsum_apply hsum, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℚ)]
    rfl
  have hexp0 : NormedSpace.exp d 0 = Complex.cos θ - Complex.sin θ * Complex.I := by
    rw [hexp_eval 0]
    change Complex.exp (-Complex.I * θ) = _
    rw [show -Complex.I * θ = (-θ) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  have hexp1 : NormedSpace.exp d 1 = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [hexp_eval 1]
    change Complex.exp (Complex.I * θ) = _
    rw [mul_comm, Complex.exp_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [U, V, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply,
      ryMat_apply_zero_zero, ryMat_apply_zero_one, ryMat_apply_one_zero, ryMat_apply_one_one,
      Complex.ofReal_cos, Complex.ofReal_sin, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add]
  · rw [hexp0, hexp1]
    dsimp [θ]; push_cast
    linear_combination (2 * Complex.cos ((α : ℂ) / 2)) * hs2
  · rw [hexp0, hexp1]
    dsimp [θ]; push_cast
    linear_combination (2 * Complex.sin ((α : ℂ) / 2) * Complex.I ^ 2 : ℂ) * hs2 +
      Complex.sin ((α : ℂ) / 2) * hI2
  · rw [hexp0, hexp1]
    dsimp [θ]; push_cast
    linear_combination (-2 * Complex.sin ((α : ℂ) / 2) * Complex.I ^ 2 : ℂ) * hs2 -
      Complex.sin ((α : ℂ) / 2) * hI2
  · rw [hexp0, hexp1]
    dsimp [θ]; push_cast
    linear_combination (-2 * Complex.cos ((α : ℂ) / 2) * Complex.I ^ 2 : ℂ) * hs2 -
      Complex.cos ((α : ℂ) / 2) * hI2

/-- Conjugation of $R_y(\alpha)$ by Pauli-$X$: $X R_y(\alpha) X = R_y(-\alpha)$. -/
theorem pauliXMatC_mul_ryMat_mul_pauliXMatC (α : ℝ) :
    pauliXMatC * ryMat α * pauliXMatC = ryMat (-α) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div]

/-- Commutation of Pauli-$X$ past $R_y(\alpha)$: $X R_y(\alpha) = R_y(-\alpha) X$. -/
theorem pauliXMatC_mul_ryMat (α : ℝ) : pauliXMatC * ryMat α = ryMat (-α) * pauliXMatC := by
  calc
    pauliXMatC * ryMat α
        = pauliXMatC * ryMat α * (pauliXMatC * pauliXMatC) := by rw [pauliXMatC_mul_self, mul_one]
    _ = (pauliXMatC * ryMat α * pauliXMatC) * pauliXMatC := by simp only [Matrix.mul_assoc]
    _ = ryMat (-α) * pauliXMatC := by rw [pauliXMatC_mul_ryMat_mul_pauliXMatC]

/-- Commutation of $X^k$ past $R_y(\alpha)$: $X^k R_y(\alpha) = R_y((-1)^k \alpha) X^k$. -/
theorem pauliXMatC_pow_mul_ryMat (k : ℕ) (α : ℝ) :
    pauliXMatC ^ k * ryMat α = ryMat ((-1 : ℝ) ^ k * α) * pauliXMatC ^ k := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, pauliXMatC_mul_ryMat, ← Matrix.mul_assoc, ih (-α),
      Matrix.mul_assoc, ← pow_succ, show (-1 : ℝ) ^ k * -α = (-1 : ℝ) ^ (k + 1) * α by ring]

/-- Reverse commutation of $R_y(\alpha)$ past $X^k$:
$R_y(\alpha) X^k = X^k R_y((-1)^k \alpha)$. -/
theorem ryMat_mul_pauliXMatC_pow (k : ℕ) (α : ℝ) :
    ryMat α * pauliXMatC ^ k = pauliXMatC ^ k * ryMat ((-1 : ℝ) ^ k * α) := by
  rw [pauliXMatC_pow_mul_ryMat, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]

end SingleQubitGates

/-! ### 3. Multi-Qubit CNOT Gate, Pattern-Controlled Decomposition, and Branch Calculus -/

section CnotDecomposition

/-- Bitstring bijection for $\mathrm{CNOT}(c \to t)$: flips bit `t` iff bit `c` equals `1`. -/
def cnotBitPerm {j : ℕ} (c t : Fin j) (y : Fin j → Fin 2) : Fin j → Fin 2 :=
  Function.update y t (y t + y c)

/-- Definitional expansion of `cnotBitPerm`. -/
theorem cnotBitPerm_def {j : ℕ} (c t : Fin j) (y : Fin j → Fin 2) :
    cnotBitPerm c t y = Function.update y t (y t + y c) := rfl

/-- Evaluating `cnotBitPerm c t y` at target `t` gives `y t + y c`. -/
@[simp, grind =]
theorem cnotBitPerm_self {j : ℕ} (c t : Fin j) (y : Fin j → Fin 2) :
    cnotBitPerm c t y t = y t + y c := by simp [cnotBitPerm_def]

/-- Evaluating `cnotBitPerm c t y` at `i ≠ t` leaves `y i` unchanged. -/
theorem cnotBitPerm_ne {j : ℕ} {c t i : Fin j} (hit : i ≠ t) (y : Fin j → Fin 2) :
    cnotBitPerm c t y i = y i := by simp [cnotBitPerm_def, hit]

private theorem fin2_add_add_self (a b : Fin 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> decide

/-- When `c ≠ t`, `cnotBitPerm c t` is an involution on bitstrings. -/
theorem cnotBitPerm_involutive {j : ℕ} {c t : Fin j} (hct : c ≠ t) :
    Function.Involutive (cnotBitPerm c t) := by
  intro y; ext i
  rcases eq_or_ne i t with rfl | hit
  · rw [cnotBitPerm_self, cnotBitPerm_self, cnotBitPerm_ne hct, fin2_add_add_self]
  · rw [cnotBitPerm_ne hit, cnotBitPerm_ne hit]

/-- Standard two-qubit controlled-NOT gate $\mathrm{CNOT}(c \to t) \in \mathrm{QubitMatrix}\,j$
with control qubit $c$ and target qubit $t$. -/
def cnotGate (j : ℕ) (c t : Fin j) : QubitMatrix j :=
  Matrix.of fun x y ↦ if x = cnotBitPerm c t y then 1 else 0

/-- Definitional expansion of `cnotGate`. -/
theorem cnotGate_def (j : ℕ) (c t : Fin j) :
    cnotGate j c t = Matrix.of fun x y ↦ if x = cnotBitPerm c t y then 1 else 0 := rfl

/-- Entrywise evaluation of `cnotGate`. -/
@[simp, grind =]
theorem cnotGate_apply (j : ℕ) (c t : Fin j) (x y : Fin j → Fin 2) :
    cnotGate j c t x y = if x = cnotBitPerm c t y then 1 else 0 := rfl

/-- Entrywise characterization of `cnotGate j c t` for distinct control and target qubits
`c ≠ t`. -/
theorem cnotGate_apply_of_ne {j : ℕ} {c t : Fin j} (hct : c ≠ t) (x y : Fin j → Fin 2) :
    cnotGate j c t x y =
      if ∀ i : Fin j, i ≠ t → x i = y i then
        if x c = 1 then pauliXMatC (x t) (y t)
        else if x t = y t then 1 else 0
      else 0 := by
  rw [cnotGate_apply]
  have heq :
      (x = cnotBitPerm c t y) ↔
        (∀ i : Fin j, i ≠ t → x i = y i) ∧ x t = y t + x c := by
    rw [funext_iff]
    refine ⟨fun h ↦ ⟨fun i hit ↦ ?_, ?_⟩, fun ⟨hi, ht⟩ i ↦ ?_⟩
    · simpa [cnotBitPerm_ne hit] using h i
    · have hc : x c = y c := by simpa [cnotBitPerm_ne hct] using h c
      simpa [hc] using h t
    · rcases eq_or_ne i t with rfl | hit
      · have hc : x c = y c := hi c hct; simpa [hc] using ht
      · simpa [cnotBitPerm_ne hit] using hi i hit
  by_cases hi : ∀ i : Fin j, i ≠ t → x i = y i
  · rw [ite_eq_left hi]
    obtain hxc | hxc : x c = 0 ∨ x c = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
    · have hnot1 : x c ≠ 1 := by rw [hxc]; decide
      rw [ite_eq_right hnot1]
      by_cases hxt : x t = y t
      · rw [ite_eq_left hxt, ite_eq_left (heq.mpr ⟨hi, by simp [hxc, hxt]⟩)]
      · rw [ite_eq_right hxt, ite_eq_right (fun h ↦ hxt (by simpa [hxc] using (heq.mp h).2))]
    · rw [ite_eq_left hxc]
      have hpauli : pauliXMatC (x t) (y t) = if x t = y t + 1 then (1 : ℂ) else 0 := by
        obtain h1 | h1 : x t = 0 ∨ x t = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
        · obtain h2 | h2 : y t = 0 ∨ y t = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
          · simp [h1, h2]
          · simp [h1, h2]
        · obtain h2 | h2 : y t = 0 ∨ y t = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
          · simp [h1, h2]
          · simp [h1, h2]
      rw [hpauli]
      by_cases hxt : x t = y t + 1
      · rw [ite_eq_left hxt, ite_eq_left (heq.mpr ⟨hi, hxc ▸ hxt⟩)]
      · rw [ite_eq_right hxt, ite_eq_right (fun h ↦ hxt (hxc ▸ (heq.mp h).2))]
  · rw [ite_eq_right (fun h ↦ hi (heq.mp h).1), ite_eq_right hi]

/-- For `c ≠ t`, `cnotGate j c t` is Hermitian. -/
theorem cnotGate_conjTranspose_of_ne {j : ℕ} {c t : Fin j} (hct : c ≠ t) :
    (cnotGate j c t)ᴴ = cnotGate j c t := by
  ext x y; rw [Matrix.conjTranspose_apply, cnotGate_apply, cnotGate_apply]
  by_cases h : y = cnotBitPerm c t x
  · have h' : x = cnotBitPerm c t y := by rw [h, cnotBitPerm_involutive hct]
    rw [ite_eq_left h, ite_eq_left h', star_one]
  · have h' : x ≠ cnotBitPerm c t y := fun hx ↦ h (by rw [hx, cnotBitPerm_involutive hct])
    rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- For `c ≠ t`, `cnotGate j c t` is an involution: $\mathrm{CNOT}(c \to t)^2 = I_{2^j}$. -/
theorem cnotGate_mul_self_of_ne {j : ℕ} {c t : Fin j} (hct : c ≠ t) :
    cnotGate j c t * cnotGate j c t = 1 := by
  ext x z; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (cnotBitPerm c t z)]
  · rw [cnotGate_apply, cnotGate_apply, ite_eq_left rfl, mul_one, cnotBitPerm_involutive hct]
  · intro y _ hy; rw [cnotGate_apply, cnotGate_apply, ite_eq_right hy, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- For `c ≠ t`, `cnotGate j c t` belongs to the unitary group $\mathrm{U}(2^j)$. -/
theorem cnotGate_mem_unitaryGroup_of_ne {j : ℕ} {c t : Fin j} (hct : c ≠ t) :
    cnotGate j c t ∈ Matrix.unitaryGroup (Fin j → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    cnotGate_conjTranspose_of_ne hct, cnotGate_mul_self_of_ne hct]

/-- Action of `cnotGate j c t` on computational basis vector `compKet y`. -/
theorem cnotGate_mulVec_compKet (j : ℕ) (c t : Fin j) (y : Fin j → Fin 2) :
    cnotGate j c t *ᵥ (compKet y).ofLp = (compKet (cnotBitPerm c t y)).ofLp := by
  ext x; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · simp
  · intro w _ hw; simp [hw]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ y))

private theorem noncommProd_image_of_injective {ι α M : Type*} [DecidableEq α] [Monoid M]
    (s : Finset ι) (f : ι → α) (hf : Function.Injective f) (g : α → M)
    (hcomm : ((s.image f : Finset α) : Set α).Pairwise (Commute on g)) :
    (s.image f).noncommProd g hcomm =
      s.noncommProd (g ∘ f) (fun _ hx _ hy hxy ↦
        hcomm (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy) (hf.ne hxy)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_congr (Finset.image_empty f) (fun _ _ ↦ rfl) hcomm]
    exact (Finset.noncommProd_empty g (by simp)).trans
      (Finset.noncommProd_empty (g ∘ f) (by simp)).symm
  | @insert a s ha ih =>
    have hfa : f a ∉ s.image f := by
      intro hmem; obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hmem; exact ha (hf hab ▸ hb)
    have hcomm' : ((s.image f : Finset α) : Set α).Pairwise (Commute on g) :=
      hcomm.mono (Finset.image_subset_image (Finset.subset_insert a s))
    have hcomm_ins :
        ((insert (f a) (s.image f) : Finset α) : Set α).Pairwise (Commute on g) := by
      simpa only [Finset.image_insert] using hcomm
    rw [Finset.noncommProd_congr (Finset.image_insert f a s) (fun _ _ ↦ rfl) hcomm]
    have h1 := Finset.noncommProd_insert_of_notMem (s.image f) (f a) g hcomm_ins hfa
    have h2 := Finset.noncommProd_insert_of_notMem s a (g ∘ f)
      (fun x hx y hy hxy ↦
        hcomm (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy) (hf.ne hxy)) ha
    rw [h1, h2, ih hcomm']
    rfl

/-- Injectivity of inserting `1` at control coordinate `r` into a `(j - 2)`-bit word. -/
theorem insertNth_cast_injective {j : ℕ} (hj : 2 ≤ j) (r : Fin (j - 1)) :
    Function.Injective (fun u : Fin (j - 2) → Fin 2 ↦
      (Fin.insertNth (n := j - 2) (α := fun _ ↦ Fin 2)
        ⟨r.1, by have := r.isLt; omega⟩ (1 : Fin 2) u) ∘
        Fin.cast (m := (j - 2) + 1) (n := j - 1) (by omega)) := by
  have hr : r.1 < j - 1 := r.isLt
  intro u₁ u₂ h
  have h' :
      Fin.insertNth (n := j - 2) (α := fun _ ↦ Fin 2) ⟨r.1, by omega⟩ (1 : Fin 2) u₁ =
        Fin.insertNth (n := j - 2) (α := fun _ ↦ Fin 2) ⟨r.1, by omega⟩ (1 : Fin 2) u₂ := by
    funext k
    have hk := congrFun h (k.cast (by omega))
    simpa [Function.comp_apply] using hk
  exact Fin.insertNth_right_injective (α := fun _ ↦ Fin 2) (p := ⟨r.1, by omega⟩) (1 : Fin 2) h'

private theorem mem_image_insertNth_cast_iff {j : ℕ} (hj : 2 ≤ j) (r : Fin (j - 1))
    (z : Fin (j - 1) → Fin 2) :
    z ∈ Finset.univ.image (fun u : Fin (j - 2) → Fin 2 ↦
      (Fin.insertNth (n := j - 2) (α := fun _ ↦ Fin 2)
        ⟨r.1, by have := r.isLt; omega⟩ (1 : Fin 2) u) ∘
        Fin.cast (m := (j - 2) + 1) (n := j - 1) (by omega)) ↔ z r = 1 := by
  have hr : r.1 < j - 1 := r.isLt
  rw [Finset.mem_image]
  refine ⟨fun ⟨u, _, hu⟩ ↦ ?_, fun hzr ↦ ?_⟩
  · have hval := congrFun hu r
    have hcast : Fin.cast (m := (j - 2) + 1) (n := j - 1) (by omega) r =
        (⟨r.1, by omega⟩ : Fin ((j - 2) + 1)) := by ext; rfl
    simpa [hcast] using hval.symm
  · let z' : Fin ((j - 2) + 1) → Fin 2 :=
      z ∘ Fin.cast (m := j - 1) (n := (j - 2) + 1) (by omega)
    refine ⟨Fin.removeNth ⟨r.1, by omega⟩ z', Finset.mem_univ _, ?_⟩
    have hz'r : z' ⟨r.1, by omega⟩ = 1 := hzr
    funext k
    have hself := congrFun
      (Fin.insertNth_self_removeNth (α := fun _ ↦ Fin 2) ⟨r.1, by omega⟩ z')
      (Fin.cast (m := (j - 2) + 1) (n := j - 1) (by omega) k)
    rw [hz'r] at hself; exact hself

/-- Decomposition of $\mathrm{CNOT}(q_{r+1} \to q_1)$ into a product of $2^{j-2}$ fully
pattern-controlled $X$ gates on the active $j$-qubit register. -/
theorem cnotGate_eq_prod_controlled_pauliX {j : ℕ} (hj : 2 ≤ j) (r : Fin (j - 1)) :
    cnotGate j ⟨r.1 + 1, by omega⟩ ⟨0, by omega⟩ =
      Finset.univ.noncommProd
        (fun u : Fin (j - 2) → Fin 2 ↦
          controlledGate ⟨0, by omega⟩
            ((Fin.insertNth (n := j - 2) (α := fun _ ↦ Fin 2)
              ⟨r.1, by have := r.isLt; omega⟩ (1 : Fin 2) u) ∘
              Fin.cast (m := (j - 2) + 1) (n := j - 1) (by omega))
            pauliXMatC)
        (fun _ _ _ _ hne ↦ commute_controlledGate_of_ne ⟨0, by omega⟩
          (fun heq ↦ hne (insertNth_cast_injective hj r heq)) _ _) := by
  have hr : r.1 < j - 1 := r.isLt
  let f : (Fin (j - 2) → Fin 2) → (Fin (j - 1) → Fin 2) :=
    fun u ↦ (Fin.insertNth (n := j - 2) (α := fun _ ↦ Fin 2)
      ⟨r.1, by omega⟩ (1 : Fin 2) u) ∘ Fin.cast (m := (j - 2) + 1) (n := j - 1) (by omega)
  have hcommImg :
      ((Finset.univ.image f : Finset (Fin (j - 1) → Fin 2)) :
        Set (Fin (j - 1) → Fin 2)).Pairwise
          (Commute on fun z ↦ controlledGate ⟨0, by omega⟩ z pauliXMatC) :=
    pairwise_commute_controlledGate ⟨0, by omega⟩ (fun _ ↦ pauliXMatC) (Finset.univ.image f)
  have hprod :
      Finset.univ.noncommProd
          (fun u : Fin (j - 2) → Fin 2 ↦ controlledGate ⟨0, by omega⟩ (f u) pauliXMatC)
          (fun _ _ _ _ hne ↦ commute_controlledGate_of_ne ⟨0, by omega⟩
            (fun heq ↦ hne (insertNth_cast_injective hj r heq)) _ _) =
        (Finset.univ.image f).noncommProd
          (fun z ↦ controlledGate ⟨0, by omega⟩ z pauliXMatC) hcommImg :=
    (noncommProd_image_of_injective Finset.univ f (insertNth_cast_injective hj r)
      (fun z ↦ controlledGate ⟨0, by omega⟩ z pauliXMatC) hcommImg).symm
  rw [hprod]; ext x y
  have hct : (⟨r.1 + 1, by omega⟩ : Fin j) ≠ ⟨0, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  rw [cnotGate_apply_of_ne hct, prod_controlledGate_apply]
  have hctrl_iff :
      (∀ i : Fin j, i ≠ ⟨0, by omega⟩ → x i = y i) ↔
        controlBits ⟨0, by omega⟩ x = controlBits ⟨0, by omega⟩ y :=
    (controlBits_eq_iff ⟨0, by omega⟩ x y).symm
  have hmem_iff :
      controlBits ⟨0, by omega⟩ x ∈ Finset.univ.image f ↔ x ⟨r.1 + 1, by omega⟩ = 1 := by
    have h0 := mem_image_insertNth_cast_iff hj r (controlBits ⟨0, by omega⟩ x)
    change controlBits ⟨0, by omega⟩ x ∈ Finset.univ.image f ↔
      controlBits ⟨0, by omega⟩ x r = 1 at h0
    rw [controlBits_apply, otherQubit_zero] at h0
    exact h0
  by_cases hctrl : controlBits ⟨0, by omega⟩ x = controlBits ⟨0, by omega⟩ y
  · rw [ite_eq_left (hctrl_iff.mpr hctrl), ite_eq_left hctrl]
    by_cases hxr : x ⟨r.1 + 1, by omega⟩ = 1
    · rw [ite_eq_left hxr, ite_eq_left (hmem_iff.mpr hxr)]
    · rw [ite_eq_right hxr, ite_eq_right (mt hmem_iff.mp hxr)]
  · rw [ite_eq_right (mt hctrl_iff.mp hctrl), ite_eq_right hctrl]

/-- Cast-free form of the CNOT pattern-controlled decomposition for an active register of size
`m + 2`. -/
theorem cnotGate_add_two_eq_prod_controlled_pauliX (m : ℕ) (r : Fin (m + 1)) :
    cnotGate (m + 2) ⟨r.1 + 1, by omega⟩ ⟨0, by omega⟩ =
      Finset.univ.noncommProd
        (fun u : Fin m → Fin 2 ↦
          controlledGate ⟨0, by omega⟩
            (Fin.insertNth (α := fun _ ↦ Fin 2) r (1 : Fin 2) u) pauliXMatC)
        (fun _ _ _ _ hne ↦ commute_controlledGate_of_ne ⟨0, by omega⟩
          (fun heq ↦ hne (Fin.insertNth_right_injective
            (α := fun _ ↦ Fin 2) (p := r) (1 : Fin 2) heq)) _ _) := by
  rw [cnotGate_eq_prod_controlled_pauliX (j := m + 2) (by omega) r]
  refine Finset.noncommProd_congr rfl (fun u _ ↦ ?_) _
  rfl

/-- Branch-diagonal operator on an `(m + 1)`-qubit register whose target qubit is qubit `0` and
whose `m` control qubits are `controlBits 0 x`, applying `F (controlBits 0 x)` on each branch. -/
def branchOp {m : ℕ} (F : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    QubitMatrix (m + 1) :=
  Matrix.of fun x y ↦
    if controlBits (0 : Fin (m + 1)) x = controlBits (0 : Fin (m + 1)) y then
      F (controlBits (0 : Fin (m + 1)) x) (x 0) (y 0)
    else 0

/-- Definitional expansion of `branchOp`. -/
theorem branchOp_def {m : ℕ} (F : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    branchOp F =
      Matrix.of fun x y ↦
        if controlBits (0 : Fin (m + 1)) x = controlBits (0 : Fin (m + 1)) y then
          F (controlBits (0 : Fin (m + 1)) x) (x 0) (y 0)
        else 0 := rfl

/-- Entrywise evaluation of `branchOp`. -/
@[simp, grind =]
theorem branchOp_apply {m : ℕ} (F : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Fin (m + 1) → Fin 2) :
    branchOp F x y =
      if controlBits (0 : Fin (m + 1)) x = controlBits (0 : Fin (m + 1)) y then
        F (controlBits (0 : Fin (m + 1)) x) (x 0) (y 0)
      else 0 := rfl

/-- `branchOp` sends the constant identity family to the identity matrix. -/
@[simp]
theorem branchOp_one (m : ℕ) :
    branchOp (fun _ : Fin m → Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  rw [branchOp_apply]
  by_cases h : controlBits (0 : Fin (m + 1)) x = controlBits (0 : Fin (m + 1)) y
  · rw [ite_eq_left h]
    by_cases hx0 : x 0 = y 0
    · have hxy : x = y := eq_of_controlBits_eq_of_apply_eq 0 h hx0
      rw [hx0, hxy, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hx0, Matrix.one_apply_ne (fun hxy ↦ hx0 (congrFun hxy 0))]
  · rw [ite_eq_right h, Matrix.one_apply_ne (fun hxy ↦ h (congrArg (controlBits 0) hxy))]

/-- Multiplication of `branchOp` operators reduces to branchwise $2 \times 2$ matrix
multiplication. -/
@[simp]
theorem branchOp_mul {m : ℕ} (F G : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    branchOp F * branchOp G = branchOp (fun u ↦ F u * G u) := by
  ext x w
  rw [Matrix.mul_apply, branchOp_apply]
  by_cases hxw : controlBits (0 : Fin (m + 1)) x = controlBits (0 : Fin (m + 1)) w
  · rw [ite_eq_left hxw, sum_fiber_controlBits (0 : Fin (m + 1)) (controlBits (0 : Fin (m + 1)) x)]
    · simp only [branchOp_apply, controlBits_combineQubit, combineQubit_self, ↓reduceIte, hxw,
        Matrix.mul_apply]
    · intro y hy
      simp [hy.symm]
  · rw [ite_eq_right hxw]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp only [branchOp_apply]
    split_ifs with h1 h2
    · exact False.elim (hxw (h1.trans h2))
    · simp
    · simp
    · simp

/-- Single-qubit embedding on target qubit `0` is a constant `branchOp`. -/
theorem singleQubitEmbed_zero_eq_branchOp {m : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitEmbed (0 : Fin (m + 1)) U = branchOp (fun _ : Fin m → Fin 2 ↦ U) := by
  ext x y
  rw [singleQubitEmbed_apply, branchOp_apply]
  simp only [controlBits_eq_iff]

/-- Multi-qubit CNOT targeting qubit `0` from control qubit `r + 1` as a `branchOp`. -/
theorem cnotGate_eq_branchOp {m : ℕ} (r : Fin m) :
    cnotGate (m + 1) ⟨r.1 + 1, by omega⟩ 0 =
      branchOp (fun u : Fin m → Fin 2 ↦ pauliXMatC ^ (u r).1) := by
  ext x y
  have hct : (⟨r.1 + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  rw [cnotGate_apply_of_ne hct, branchOp_apply]
  by_cases hxy : controlBits (0 : Fin (m + 1)) x = controlBits (0 : Fin (m + 1)) y
  · rw [ite_eq_left ((controlBits_eq_iff 0 x y).mp hxy), ite_eq_left hxy]
    have hur : controlBits (0 : Fin (m + 1)) x r = x ⟨r.1 + 1, by omega⟩ := by
      rw [controlBits_apply]
      congr 1
    rw [hur]
    obtain hxr | hxr : x ⟨r.1 + 1, by omega⟩ = 0 ∨ x ⟨r.1 + 1, by omega⟩ = 1 := by
      rw [Fin.ext_iff, Fin.ext_iff]; omega
    · have hne1 : x ⟨r.1 + 1, by omega⟩ ≠ 1 := by rw [hxr]; decide
      rw [ite_eq_right hne1, hxr, Fin.val_zero, pow_zero]
      by_cases hx0 : x 0 = y 0
      · rw [ite_eq_left hx0, hx0, Matrix.one_apply_eq]
      · rw [ite_eq_right hx0, Matrix.one_apply_ne hx0]
    · rw [ite_eq_left hxr, hxr, Fin.val_one, pow_one]
  · rw [ite_eq_right (mt (controlBits_eq_iff 0 x y).mpr hxy), ite_eq_right hxy]

/-- Full product of controlled gates on target qubit `0` as a `branchOp`. -/
theorem univ_prod_controlledGate_zero_eq_branchOp {m : ℕ}
    (U : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : ((Finset.univ : Finset (Fin m → Fin 2)) :
      Set (Fin m → Fin 2)).Pairwise
        (Commute on fun z ↦ controlledGate (0 : Fin (m + 1)) z (U z))) :
    Finset.univ.noncommProd (fun z ↦ controlledGate (0 : Fin (m + 1)) z (U z)) hcomm =
      branchOp U := by
  ext x y
  rw [univ_prod_controlledGate_apply, branchOp_apply]

end CnotDecomposition

end Papers.arxiv_2601_17930
