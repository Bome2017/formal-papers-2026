module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "The Quantum Walk
   Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order",
   arXiv:2604.01507 (v1), https://arxiv.org/abs/2604.01507. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01507.Preliminaries

import Mathlib.Data.ZMod.Basic

/-!
# Fourier Block Decomposition of the Circulant Quantum Walk

Formalizes the unitary block-diagonalization of the coined Grover quantum walk operator on a
circulant graph over `ZMod p` under the extended discrete Fourier transform under standard Lean
axioms:

1. **Extended discrete Fourier transform**: `extDFTMatrix` (`F ⊗ I`) and its right and left
   unitarity identities `extDFTMatrix_mul_conjTranspose` and `conjTranspose_mul_extDFTMatrix`.
2. **Fourier shift and walk blocks**: `shiftBlock`, Hermitian involution properties
   `shiftBlock_conjTranspose` and `shiftBlock_mul_self`, local quantum walk blocks `walkBlock`, and
   unitarity `walkBlock_unitary`.
3. **Block-diagonalization and characteristic polynomial factorization**: `blockDiagWalk`,
   unitary conjugation `extDFTMatrix_conj_circulantQuantumWalk`, and characteristic polynomial
   factorizations `charpoly_circulantQuantumWalk_eq_prod` and
   `quantumWalkCharPoly_circulantGraph_eq_prod`.

## Source correspondence

Corresponds to Section 3 (Lemma 3.1) of `arXiv:2604.01507v1`:
- Extended DFT `F ⊗ I`: `extDFTMatrix`, `extDFTMatrix_mul_conjTranspose`,
  `conjTranspose_mul_extDFTMatrix`.
- Fourier shift blocks `S^(j)` and walk blocks `U_G^(j)`: `shiftBlock`, `shiftBlock_conjTranspose`,
  `shiftBlock_mul_self`, `walkBlock`, `walkBlock_unitary`.
- Unitary block decomposition (Lemma 3.1): `blockDiagWalk`,
  `extDFTMatrix_conj_circulantQuantumWalk`, `charpoly_circulantQuantumWalk_eq_prod`,
  `quantumWalkCharPoly_circulantGraph_eq_prod`.
-/

@[expose] public section

open Finset Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2604_01507

/-! ### 1. Extended Discrete Fourier Transform -/

section ExtendedDFT

/-- The extended discrete Fourier transform matrix `F ⊗ I` acting on `ZMod p × S`. -/
noncomputable def extDFTMatrix (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    Matrix (ZMod p × S) (ZMod p × S) ℂ :=
  Matrix.of fun p₁ p₂ ↦ if p₁.2 = p₂.2 then dftMatrix p p₁.1 p₂.1 else 0

/-- Definitional unfolding of `extDFTMatrix`. -/
theorem extDFTMatrix_def (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    extDFTMatrix p S =
      Matrix.of fun p₁ p₂ ↦ if p₁.2 = p₂.2 then dftMatrix p p₁.1 p₂.1 else 0 :=
  rfl

/-- Entrywise evaluation of `extDFTMatrix`. -/
@[simp, grind =]
theorem extDFTMatrix_apply (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (p₁ p₂ : ZMod p × S) :
    extDFTMatrix p S p₁ p₂ = if p₁.2 = p₂.2 then dftMatrix p p₁.1 p₂.1 else 0 :=
  rfl

/-- Right unitarity of the extended discrete Fourier transform:
`extDFTMatrix p S * (extDFTMatrix p S)ᴴ = 1`. -/
theorem extDFTMatrix_mul_conjTranspose (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    extDFTMatrix p S * (extDFTMatrix p S)ᴴ = 1 := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hterm : ∀ (u : ZMod p) (s : S),
      extDFTMatrix p S p₁ (u, s) * (extDFTMatrix p S)ᴴ (u, s) p₂ =
        if p₁.2 = s ∧ p₂.2 = s then dftMatrix p p₁.1 u * (dftMatrix p)ᴴ u p₂.1 else 0 := by
    intro u s
    rw [Matrix.conjTranspose_apply, extDFTMatrix_apply, extDFTMatrix_apply]
    by_cases h1 : p₁.2 = s <;> by_cases h2 : p₂.2 = s <;> simp [h1, h2]
  simp_rw [hterm]
  by_cases h12 : p₁.2 = p₂.2
  · have hsum_s : (∑ u : ZMod p, ∑ s : S,
        if p₁.2 = s ∧ p₂.2 = s then dftMatrix p p₁.1 u * (dftMatrix p)ᴴ u p₂.1 else 0) =
        ∑ u : ZMod p, dftMatrix p p₁.1 u * (dftMatrix p)ᴴ u p₂.1 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single p₁.2
        (fun s _ hs ↦ ite_eq_right fun ⟨a, _⟩ ↦ hs a.symm)
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left ⟨rfl, h12.symm⟩]
    rw [hsum_s, ← Matrix.mul_apply, dftMatrix_mul_conjTranspose, Matrix.one_apply]
    have hp_iff : p₁ = p₂ ↔ p₁.1 = p₂.1 :=
      ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h h12⟩
    by_cases hj : p₁.1 = p₂.1
    · rw [ite_eq_left hj, ite_eq_left (hp_iff.mpr hj)]
    · rw [ite_eq_right hj, ite_eq_right (fun h ↦ hj (hp_iff.mp h))]
  · have hp' : p₁ ≠ p₂ := fun h ↦ h12 (congrArg Prod.snd h)
    rw [ite_eq_right hp']
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    exact ite_eq_right fun ⟨a, b⟩ ↦ h12 (a.trans b.symm)

/-- Left unitarity of the extended discrete Fourier transform:
`(extDFTMatrix p S)ᴴ * extDFTMatrix p S = 1`. -/
theorem conjTranspose_mul_extDFTMatrix (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    (extDFTMatrix p S)ᴴ * extDFTMatrix p S = 1 := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hterm : ∀ (j : ZMod p) (s : S),
      (extDFTMatrix p S)ᴴ p₁ (j, s) * extDFTMatrix p S (j, s) p₂ =
        if p₁.2 = s ∧ p₂.2 = s then (dftMatrix p)ᴴ p₁.1 j * dftMatrix p j p₂.1 else 0 := by
    intro j s
    rw [Matrix.conjTranspose_apply, extDFTMatrix_apply, extDFTMatrix_apply]
    by_cases h1 : p₁.2 = s <;> by_cases h2 : p₂.2 = s
    · rw [ite_eq_left h1.symm, ite_eq_left h2.symm, ite_eq_left ⟨h1, h2⟩,
        Matrix.conjTranspose_apply]
    · rw [ite_eq_left h1.symm, ite_eq_right (fun h ↦ h2 h.symm),
        ite_eq_right (fun ⟨_, b⟩ ↦ h2 b), mul_zero]
    · rw [ite_eq_right (fun h ↦ h1 h.symm), ite_eq_left h2.symm,
        ite_eq_right (fun ⟨a, _⟩ ↦ h1 a), star_zero, zero_mul]
    · rw [ite_eq_right (fun h ↦ h1 h.symm), ite_eq_right (fun h ↦ h2 h.symm),
        ite_eq_right (fun ⟨a, _⟩ ↦ h1 a), star_zero, zero_mul]
  simp_rw [hterm]
  by_cases h12 : p₁.2 = p₂.2
  · have hsum_s : (∑ j : ZMod p, ∑ s : S,
        if p₁.2 = s ∧ p₂.2 = s then (dftMatrix p)ᴴ p₁.1 j * dftMatrix p j p₂.1 else 0) =
        ∑ j : ZMod p, (dftMatrix p)ᴴ p₁.1 j * dftMatrix p j p₂.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single p₁.2
        (fun s _ hs ↦ ite_eq_right fun ⟨a, _⟩ ↦ hs a.symm)
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left ⟨rfl, h12.symm⟩]
    rw [hsum_s, ← Matrix.mul_apply, conjTranspose_mul_dftMatrix, Matrix.one_apply]
    have hp_iff : p₁ = p₂ ↔ p₁.1 = p₂.1 :=
      ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h h12⟩
    by_cases hu : p₁.1 = p₂.1
    · rw [ite_eq_left hu, ite_eq_left (hp_iff.mpr hu)]
    · rw [ite_eq_right hu, ite_eq_right (fun h ↦ hu (hp_iff.mp h))]
  · have hp' : p₁ ≠ p₂ := fun h ↦ h12 (congrArg Prod.snd h)
    rw [ite_eq_right hp']
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    exact ite_eq_right fun ⟨a, b⟩ ↦ h12 (a.trans b.symm)

end ExtendedDFT

/-! ### 2. Fourier Shift Blocks and Quantum Walk Blocks -/

section WalkBlocks

private lemma star_stdAddChar (p : ℕ) [NeZero p] (x : ZMod p) :
    star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, RCLike.star_def, ← Circle.coe_inv_eq_conj]
  have hinv : (ZMod.toCircle x)⁻¹ = ZMod.toCircle (-x) :=
    inv_eq_of_mul_eq_one_right (by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])
  rw [hinv]

/-- The `j`-th Fourier shift block `S^(j)` on `S`, sending `|s⟩ ↦ exp (2π i j s / p) |-s⟩`. -/
noncomputable def shiftBlock (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) :
    Matrix S S ℂ :=
  Matrix.of fun s' s ↦ if s'.1 = -s.1 then ZMod.stdAddChar (j * s.1) else 0

/-- Definitional unfolding of `shiftBlock`. -/
theorem shiftBlock_def (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) :
    shiftBlock p S j =
      Matrix.of fun s' s ↦ if s'.1 = -s.1 then ZMod.stdAddChar (j * s.1) else 0 :=
  rfl

/-- Entrywise evaluation of `shiftBlock`. -/
@[simp, grind =]
theorem shiftBlock_apply (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) (s' s : S) :
    shiftBlock p S j s' s = if s'.1 = -s.1 then ZMod.stdAddChar (j * s.1) else 0 :=
  rfl

/-- When `S` is closed under negation, `shiftBlock p S j` is Hermitian. -/
theorem shiftBlock_conjTranspose {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) :
    (shiftBlock p S j)ᴴ = shiftBlock p S j := by
  ext s' s
  rw [Matrix.conjTranspose_apply, shiftBlock_apply, shiftBlock_apply]
  by_cases h : s'.1 = -s.1
  · have hs : s = ⟨-s'.1, hSymm s'.1 s'.2⟩ := Subtype.ext (neg_eq_iff_eq_neg.mpr h).symm
    have h' : s.1 = -s'.1 := congrArg Subtype.val hs
    rw [ite_eq_left h, ite_eq_left h', star_stdAddChar, h', mul_neg]
  · have h' : s.1 ≠ -s'.1 := fun hp ↦ h (neg_eq_iff_eq_neg.mp hp.symm)
    rw [ite_eq_right h', ite_eq_right h, star_zero]

/-- When `S` is closed under negation, `shiftBlock p S j` squares to the identity. -/
theorem shiftBlock_mul_self {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) :
    shiftBlock p S j * shiftBlock p S j = 1 := by
  ext s' s
  rw [Matrix.mul_apply, Matrix.one_apply]
  let t₀ : S := ⟨-s.1, hSymm s.1 s.2⟩
  have hsum : (∑ t : S, shiftBlock p S j s' t * shiftBlock p S j t s) =
      shiftBlock p S j s' t₀ * shiftBlock p S j t₀ s := by
    refine Finset.sum_eq_single t₀ (fun t _ ht ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hne : t.1 ≠ -s.1 := fun h ↦ ht (Subtype.ext h)
    rw [shiftBlock_apply p S j t s, ite_eq_right hne, mul_zero]
  rw [hsum, shiftBlock_apply, shiftBlock_apply, ite_eq_left (rfl : t₀.1 = -s.1)]
  have hiff : s'.1 = -t₀.1 ↔ s' = s := by
    simp only [t₀, neg_neg]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  by_cases h : s' = s
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, ← AddChar.map_add_eq_mul]
    simp [t₀]
  · rw [ite_eq_right (fun hp ↦ h (hiff.mp hp)), ite_eq_right h, zero_mul]

/-- The `j`-th Fourier quantum walk block `U_G^(j) = S^(j) * C_loc` on `S`. -/
noncomputable def walkBlock (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) :
    Matrix S S ℂ :=
  shiftBlock p S j * groverCoinMatrix p S

/-- Definitional unfolding of `walkBlock`. -/
theorem walkBlock_def (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) :
    walkBlock p S j = shiftBlock p S j * groverCoinMatrix p S :=
  rfl

/-- Entrywise evaluation of `walkBlock`. -/
@[simp, grind =]
theorem walkBlock_apply (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) (s' s : S) :
    walkBlock p S j s' s = ∑ t : S, shiftBlock p S j s' t * groverCoinMatrix p S t s := by
  rw [walkBlock_def, Matrix.mul_apply]

private lemma groverCoinMatrix_conjTranspose (p : ℕ) (S : Finset (ZMod p)) :
    (groverCoinMatrix p S)ᴴ = groverCoinMatrix p S := by
  ext s' s
  rw [Matrix.conjTranspose_apply, groverCoinMatrix_apply, groverCoinMatrix_apply, star_sub,
    star_div₀]
  by_cases h : s' = s
  · rw [ite_eq_left h.symm, ite_eq_left h]
    simp
  · rw [ite_eq_right (fun hp ↦ h hp.symm), ite_eq_right h]
    simp

private lemma groverCoinMatrix_mul_self (p : ℕ) (S : Finset (ZMod p)) (hSne : S.Nonempty) :
    groverCoinMatrix p S * groverCoinMatrix p S = 1 := by
  ext s₁ s₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
  have hterm : ∀ s : S, groverCoinMatrix p S s₁ s * groverCoinMatrix p S s s₂ =
      4 / (S.card : ℂ) ^ 2 - (if s₁ = s then 2 / (S.card : ℂ) else 0) -
        (if s = s₂ then 2 / (S.card : ℂ) else 0) +
        (if s₁ = s ∧ s = s₂ then 1 else 0) := by
    intro s
    rw [groverCoinMatrix_apply, groverCoinMatrix_apply]
    by_cases h1 : s₁ = s <;> by_cases h2 : s = s₂
    · simp_rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]
      ring
    · have h12 : ¬ (s₁ = s ∧ s = s₂) := fun h ↦ h2 h.2
      simp_rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h12]
      ring
    · have h12 : ¬ (s₁ = s ∧ s = s₂) := fun h ↦ h1 h.1
      simp_rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h12]
      ring
    · have h12 : ¬ (s₁ = s ∧ s = s₂) := fun h ↦ h1 h.1
      simp_rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hlast : (∑ x : S, if s₁ = x ∧ x = s₂ then (1 : ℂ) else 0) =
      if s₁ = s₂ then 1 else 0 := by
    by_cases h12 : s₁ = s₂
    · subst h12
      rw [ite_eq_left rfl, Finset.sum_eq_single s₁
        (fun x _ hx ↦ ite_eq_right fun ⟨h, _⟩ ↦ hx h.symm)
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left (And.intro rfl rfl)]
    · rw [ite_eq_right h12]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      exact ite_eq_right fun ⟨a, b⟩ ↦ h12 (a.trans b)
  rw [hlast]
  have hzero : (S.card : ℂ) * (4 / (S.card : ℂ) ^ 2) - 2 / (S.card : ℂ) - 2 / (S.card : ℂ) = 0 := by
    field_simp
    ring
  rw [hzero, zero_add]

/-- Each Fourier quantum walk block `walkBlock p S j` is unitary when `S` is nonempty,
symmetric, and loopless. -/
theorem walkBlock_unitary {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hSne : S.Nonempty) (j : ZMod p) :
    walkBlock p S j * (walkBlock p S j)ᴴ = 1 ∧
      (walkBlock p S j)ᴴ * walkBlock p S j = 1 := by
  have hconj : (walkBlock p S j)ᴴ = groverCoinMatrix p S * shiftBlock p S j := by
    rw [walkBlock_def, Matrix.conjTranspose_mul, groverCoinMatrix_conjTranspose,
      shiftBlock_conjTranspose hS.2]
  refine ⟨?_, ?_⟩
  · calc walkBlock p S j * (walkBlock p S j)ᴴ
        = (shiftBlock p S j * groverCoinMatrix p S) *
            (groverCoinMatrix p S * shiftBlock p S j) := by rw [hconj, walkBlock_def]
      _ = shiftBlock p S j * (groverCoinMatrix p S * groverCoinMatrix p S) *
            shiftBlock p S j := by simp only [Matrix.mul_assoc]
      _ = shiftBlock p S j * 1 * shiftBlock p S j := by
            rw [groverCoinMatrix_mul_self p S hSne]
      _ = shiftBlock p S j * shiftBlock p S j := by rw [Matrix.mul_one]
      _ = 1 := shiftBlock_mul_self hS.2 j
  · calc (walkBlock p S j)ᴴ * walkBlock p S j
        = (groverCoinMatrix p S * shiftBlock p S j) *
            (shiftBlock p S j * groverCoinMatrix p S) := by rw [hconj, walkBlock_def]
      _ = groverCoinMatrix p S * (shiftBlock p S j * shiftBlock p S j) *
            groverCoinMatrix p S := by simp only [Matrix.mul_assoc]
      _ = groverCoinMatrix p S * 1 * groverCoinMatrix p S := by
            rw [shiftBlock_mul_self hS.2 j]
      _ = groverCoinMatrix p S * groverCoinMatrix p S := by rw [Matrix.mul_one]
      _ = 1 := groverCoinMatrix_mul_self p S hSne

end WalkBlocks

/-! ### 3. Block-Diagonal Quantum Walk and Characteristic Polynomial Factorization -/

section BlockDecomposition

/-- The block-diagonal quantum walk operator `⨁ j, U_G^(j)` on `ZMod p × S`. -/
noncomputable def blockDiagWalk (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    Matrix (ZMod p × S) (ZMod p × S) ℂ :=
  Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then walkBlock p S p₁.1 p₁.2 p₂.2 else 0

/-- Definitional unfolding of `blockDiagWalk`. -/
theorem blockDiagWalk_def (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    blockDiagWalk p S =
      Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then walkBlock p S p₁.1 p₁.2 p₂.2 else 0 :=
  rfl

/-- Entrywise evaluation of `blockDiagWalk`. -/
@[simp, grind =]
theorem blockDiagWalk_apply (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (p₁ p₂ : ZMod p × S) :
    blockDiagWalk p S p₁ p₂ = if p₁.1 = p₂.1 then walkBlock p S p₁.1 p₁.2 p₂.2 else 0 :=
  rfl

private noncomputable def blockDiagShift (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    Matrix (ZMod p × S) (ZMod p × S) ℂ :=
  Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then shiftBlock p S p₁.1 p₁.2 p₂.2 else 0

private lemma extDFTMatrix_conjTranspose_apply (p : ℕ) [NeZero p] (S : Finset (ZMod p))
    (u : ZMod p) (t : S) (p₂ : ZMod p × S) :
    (extDFTMatrix p S)ᴴ (u, t) p₂ = if t = p₂.2 then (dftMatrix p)ᴴ u p₂.1 else 0 := by
  rw [Matrix.conjTranspose_apply, extDFTMatrix_apply]
  by_cases h : t = p₂.2
  · rw [ite_eq_left h.symm, ite_eq_left h, Matrix.conjTranspose_apply]
  · rw [ite_eq_right (fun hp ↦ h hp.symm), ite_eq_right h, star_zero]

private lemma extDFTMatrix_mul_circulantShiftMatrix_mul_conjTranspose {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) :
    extDFTMatrix p S * circulantShiftMatrix p S * (extDFTMatrix p S)ᴴ = blockDiagShift p S := by
  ext p₁ p₂
  have hleft : ∀ q₂ : ZMod p × S,
      (extDFTMatrix p S * circulantShiftMatrix p S) p₁ q₂ =
        if p₁.2.1 = -q₂.2.1 then dftMatrix p p₁.1 (q₂.1 + q₂.2.1) else 0 := by
    intro q₂
    rw [Matrix.mul_apply]
    let q₁ : ZMod p × S := (q₂.1 + q₂.2.1, p₁.2)
    have hsum : (∑ c : ZMod p × S, extDFTMatrix p S p₁ c * circulantShiftMatrix p S c q₂) =
        extDFTMatrix p S p₁ q₁ * circulantShiftMatrix p S q₁ q₂ := by
      refine Finset.sum_eq_single q₁ (fun c _ hc ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      by_cases hc2 : p₁.2 = c.2
      · have hc1 : c.1 ≠ q₂.1 + q₂.2.1 := fun h ↦ hc (Prod.ext h hc2.symm)
        have hne : ¬ (c.1 = q₂.1 + q₂.2.1 ∧ c.2.1 = -q₂.2.1) := fun ⟨h, _⟩ ↦ hc1 h
        rw [circulantShiftMatrix_apply, ite_eq_right hne, mul_zero]
      · rw [extDFTMatrix_apply, ite_eq_right hc2, zero_mul]
    rw [hsum, extDFTMatrix_apply, ite_eq_left (rfl : p₁.2 = q₁.2), circulantShiftMatrix_apply]
    by_cases hneg : p₁.2.1 = -q₂.2.1
    · have hboth : q₁.1 = q₂.1 + q₂.2.1 ∧ q₁.2.1 = -q₂.2.1 := ⟨rfl, hneg⟩
      rw [ite_eq_left hboth, ite_eq_left hneg, mul_one]
    · have hnboth : ¬ (q₁.1 = q₂.1 + q₂.2.1 ∧ q₁.2.1 = -q₂.2.1) := fun ⟨_, h⟩ ↦ hneg h
      rw [ite_eq_right hnboth, ite_eq_right hneg, mul_zero]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hleft, extDFTMatrix_conjTranspose_apply]
  have hinner : ∀ u₂ : ZMod p,
      (∑ t₂ : S, (if p₁.2.1 = -t₂.1 then dftMatrix p p₁.1 (u₂ + t₂.1) else 0) *
        (if t₂ = p₂.2 then (dftMatrix p)ᴴ u₂ p₂.1 else 0)) =
      if p₁.2.1 = -p₂.2.1 then
        dftMatrix p p₁.1 (u₂ + p₂.2.1) * (dftMatrix p)ᴴ u₂ p₂.1
      else 0 := by
    intro u₂
    rw [Finset.sum_eq_single p₂.2
      (fun t₂ _ ht ↦ by rw [ite_eq_right ht, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hneg : p₁.2.1 = -p₂.2.1
    · rw [ite_eq_left hneg, ite_eq_left (rfl : p₂.2 = p₂.2), ite_eq_left hneg]
    · rw [ite_eq_right hneg, ite_eq_right hneg, zero_mul]
  simp_rw [hinner]
  by_cases hneg : p₁.2.1 = -p₂.2.1
  · have hs1 : p₁.2 = ⟨-p₂.2.1, hS.2 p₂.2.1 p₂.2.2⟩ := Subtype.ext hneg
    simp_rw [ite_eq_left hneg]
    have hterm : ∀ u₂ : ZMod p,
        dftMatrix p p₁.1 (u₂ + p₂.2.1) * (dftMatrix p)ᴴ u₂ p₂.1 =
          ZMod.stdAddChar (p₁.1 * p₂.2.1) * (dftMatrix p p₁.1 u₂ * (dftMatrix p)ᴴ u₂ p₂.1) := by
      intro u₂
      rw [dftMatrix_apply, dftMatrix_apply, mul_add, AddChar.map_add_eq_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← Matrix.mul_apply, dftMatrix_mul_conjTranspose,
      Matrix.one_apply]
    by_cases hj : p₁.1 = p₂.1
    · rw [ite_eq_left hj, mul_one, blockDiagShift, Matrix.of_apply, ite_eq_left hj,
        shiftBlock_apply, ite_eq_left (congrArg Subtype.val hs1)]
    · rw [ite_eq_right hj, mul_zero, blockDiagShift, Matrix.of_apply, ite_eq_right hj]
  · simp_rw [ite_eq_right hneg, Finset.sum_const_zero]
    rw [blockDiagShift, Matrix.of_apply]
    by_cases hj : p₁.1 = p₂.1
    · rw [ite_eq_left hj, shiftBlock_apply, ite_eq_right hneg]
    · rw [ite_eq_right hj]

private lemma extDFTMatrix_mul_blockCoinMatrix_mul_conjTranspose (p : ℕ) [NeZero p]
    (S : Finset (ZMod p)) :
    extDFTMatrix p S * blockCoinMatrix p S * (extDFTMatrix p S)ᴴ = blockCoinMatrix p S := by
  ext p₁ p₂
  have hleft : ∀ q₂ : ZMod p × S,
      (extDFTMatrix p S * blockCoinMatrix p S) p₁ q₂ =
        dftMatrix p p₁.1 q₂.1 * groverCoinMatrix p S p₁.2 q₂.2 := by
    intro q₂
    rw [Matrix.mul_apply]
    let q₁ : ZMod p × S := (q₂.1, p₁.2)
    have hsum : (∑ c : ZMod p × S, extDFTMatrix p S p₁ c * blockCoinMatrix p S c q₂) =
        extDFTMatrix p S p₁ q₁ * blockCoinMatrix p S q₁ q₂ := by
      refine Finset.sum_eq_single q₁ (fun c _ hc ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      by_cases hc2 : p₁.2 = c.2
      · have hc1 : c.1 ≠ q₂.1 := fun h ↦ hc (Prod.ext h hc2.symm)
        rw [blockCoinMatrix_apply, ite_eq_right hc1, mul_zero]
      · rw [extDFTMatrix_apply, ite_eq_right hc2, zero_mul]
    rw [hsum, extDFTMatrix_apply, ite_eq_left (rfl : p₁.2 = q₁.2), blockCoinMatrix_apply,
      ite_eq_left (rfl : q₁.1 = q₂.1)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hleft, extDFTMatrix_conjTranspose_apply]
  have hinner : ∀ u₂ : ZMod p,
      (∑ t₂ : S, dftMatrix p p₁.1 u₂ * groverCoinMatrix p S p₁.2 t₂ *
        (if t₂ = p₂.2 then (dftMatrix p)ᴴ u₂ p₂.1 else 0)) =
      groverCoinMatrix p S p₁.2 p₂.2 * (dftMatrix p p₁.1 u₂ * (dftMatrix p)ᴴ u₂ p₂.1) := by
    intro u₂
    rw [Finset.sum_eq_single p₂.2
      (fun t₂ _ ht ↦ by rw [ite_eq_right ht, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left (rfl : p₂.2 = p₂.2)]
    ring
  simp_rw [hinner, ← Finset.mul_sum, ← Matrix.mul_apply, dftMatrix_mul_conjTranspose,
    Matrix.one_apply, blockCoinMatrix_apply]
  by_cases hj : p₁.1 = p₂.1
  · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
  · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]

private lemma blockDiagShift_mul_blockCoinMatrix (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    blockDiagShift p S * blockCoinMatrix p S = blockDiagWalk p S := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagWalk_apply]
  have hsum_u : (∑ u : ZMod p, ∑ t : S,
      blockDiagShift p S p₁ (u, t) * blockCoinMatrix p S (u, t) p₂) =
      ∑ t : S, shiftBlock p S p₁.1 p₁.2 t * blockCoinMatrix p S (p₁.1, t) p₂ := by
    rw [Finset.sum_eq_single p₁.1
      (fun u _ hu ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [blockDiagShift, Matrix.of_apply, ite_eq_right hu.symm, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [blockDiagShift, Matrix.of_apply, ite_eq_left (rfl : p₁.1 = p₁.1)]
  rw [hsum_u]
  by_cases hj : p₁.1 = p₂.1
  · rw [ite_eq_left hj, walkBlock_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [blockCoinMatrix_apply, ite_eq_left hj]
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [blockCoinMatrix_apply, ite_eq_right hj, mul_zero]

/-- **Block Decomposition**: conjugation by the extended DFT `extDFTMatrix p S` block-diagonalizes
`circulantQuantumWalk p S` into `blockDiagWalk p S`. -/
theorem extDFTMatrix_conj_circulantQuantumWalk {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) :
    extDFTMatrix p S * circulantQuantumWalk p S * (extDFTMatrix p S)ᴴ = blockDiagWalk p S := by
  calc extDFTMatrix p S * circulantQuantumWalk p S * (extDFTMatrix p S)ᴴ
      = extDFTMatrix p S * (circulantShiftMatrix p S * blockCoinMatrix p S) *
          (extDFTMatrix p S)ᴴ := by rw [circulantQuantumWalk_def]
    _ = extDFTMatrix p S * (circulantShiftMatrix p S * (1 * blockCoinMatrix p S)) *
          (extDFTMatrix p S)ᴴ := by rw [Matrix.one_mul]
    _ = extDFTMatrix p S * (circulantShiftMatrix p S *
          (((extDFTMatrix p S)ᴴ * extDFTMatrix p S) * blockCoinMatrix p S)) *
          (extDFTMatrix p S)ᴴ := by rw [conjTranspose_mul_extDFTMatrix]
    _ = (extDFTMatrix p S * circulantShiftMatrix p S * (extDFTMatrix p S)ᴴ) *
          (extDFTMatrix p S * blockCoinMatrix p S * (extDFTMatrix p S)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = blockDiagShift p S * blockCoinMatrix p S := by
          rw [extDFTMatrix_mul_circulantShiftMatrix_mul_conjTranspose hS,
            extDFTMatrix_mul_blockCoinMatrix_mul_conjTranspose]
    _ = blockDiagWalk p S := blockDiagShift_mul_blockCoinMatrix p S

/-- The characteristic polynomial of `circulantQuantumWalk p S` factors as the product of the
characteristic polynomials of the Fourier walk blocks `walkBlock p S j`. -/
theorem charpoly_circulantQuantumWalk_eq_prod {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) :
    (circulantQuantumWalk p S).charpoly = ∏ j : ZMod p, (walkBlock p S j).charpoly := by
  have hunit_conj :
      (circulantQuantumWalk p S).charpoly = (blockDiagWalk p S).charpoly := by
    calc (circulantQuantumWalk p S).charpoly
        = (1 * circulantQuantumWalk p S).charpoly := by rw [Matrix.one_mul]
      _ = ((extDFTMatrix p S)ᴴ * extDFTMatrix p S * circulantQuantumWalk p S).charpoly := by
            rw [conjTranspose_mul_extDFTMatrix]
      _ = ((extDFTMatrix p S)ᴴ * (extDFTMatrix p S * circulantQuantumWalk p S)).charpoly := by
            rw [Matrix.mul_assoc]
      _ = (extDFTMatrix p S * circulantQuantumWalk p S * (extDFTMatrix p S)ᴴ).charpoly :=
            Matrix.charpoly_mul_comm _ _
      _ = (blockDiagWalk p S).charpoly := by rw [extDFTMatrix_conj_circulantQuantumWalk hS]
  rw [hunit_conj]
  let b : ZMod p × S → ℕ := fun x ↦ x.1.val
  have hbt : (blockDiagWalk p S).BlockTriangular b := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h ↦ ne_of_lt hxy (congrArg ZMod.val h.symm)
    rw [blockDiagWalk_apply, ite_eq_right hne]
  rw [hbt.charpoly]
  have hsub : Finset.image b Finset.univ ⊆
      Finset.image (ZMod.val : ZMod p → ℕ) Finset.univ := by
    intro a ha
    rw [Finset.mem_image] at ha ⊢
    rcases ha with ⟨x, _, rfl⟩
    exact ⟨x.1, Finset.mem_univ _, rfl⟩
  have hprod_sub :
      (∏ a ∈ Finset.image b Finset.univ, ((blockDiagWalk p S).toSquareBlock b a).charpoly) =
      ∏ a ∈ Finset.image (ZMod.val : ZMod p → ℕ) Finset.univ,
        ((blockDiagWalk p S).toSquareBlock b a).charpoly := by
    refine Finset.prod_subset hsub fun a _ ha ↦ ?_
    have hempty : IsEmpty { x : ZMod p × S // b x = a } :=
      ⟨fun x ↦ ha (Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, x.2⟩)⟩
    exact Matrix.charpoly_isEmpty
  rw [hprod_sub, Finset.prod_image (fun j₁ _ j₂ _ h ↦ ZMod.val_injective p h)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let e : S ≃ { x : ZMod p × S // b x = j.val } :=
    { toFun := fun s ↦ ⟨(j, s), rfl⟩
      invFun := fun x ↦ x.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Prod.ext (ZMod.val_injective p x.2.symm) rfl) }
  have hblock : ((blockDiagWalk p S).toSquareBlock b j.val).reindex e.symm e.symm =
      walkBlock p S j := by
    ext s₁ s₂
    change blockDiagWalk p S (j, s₁) (j, s₂) = walkBlock p S j s₁ s₂
    rw [blockDiagWalk_apply, ite_eq_left rfl]
  rw [← hblock, Matrix.charpoly_reindex]

/-- The quantum walk characteristic polynomial of `SimpleGraph.circulantGraph (S : Set (ZMod p))`
factors as the product of the characteristic polynomials of the Fourier walk blocks
`walkBlock p S j`. -/
theorem quantumWalkCharPoly_circulantGraph_eq_prod {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) :
    quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) =
      ∏ j : ZMod p, (walkBlock p S j).charpoly := by
  rw [← charpoly_circulantQuantumWalk_eq hS, charpoly_circulantQuantumWalk_eq_prod hS]

end BlockDecomposition

end Papers.arxiv_2604_01507
