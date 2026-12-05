module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caden Young, "Sharp Exponential Asymptotics
   for Normal Sign Matrices", arXiv:2607.15294, https://arxiv.org/abs/2607.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_15294.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetric-Skew Decomposition and the Mod-4 Linear Filter

This module formalizes the symmetric-skew decomposition, binary type-pattern encoding bijection,
and the modulo-4 linear filter bounding the number of normal sign matrices with a prescribed
type pattern under standard Lean axioms (`arXiv:2607.15294`):

* Decomposition `M = symmPart n M + skewPart n M`, commutator identity
  `M * Mᵀ - Mᵀ * M = 2 • (skewPart n M * symmPart n M - symmPart n M * skewPart n M)`, and the
  equivalence `isNormalMatrix_iff_commute_symmPart_skewPart`.
* Bijection `codeEquivSignMatrix` between binary triples `(t, x, z)` and `{±1}^{n × n}`, together
  with entrywise formulas for `symmPart` and `skewPart` of `signMatrixOfCode t x z`.
* Off-diagonal commutator expansion, mismatch set `mismatchSet t p`, exact integer normality
  equation, modulo-4 congruence, impossibility when `(mismatchSet t p).card` is odd, homogeneous
  linear filter system `linearFilterForm`, `filterMatrix`, `filterRank`, fiberwise upper bound
  `card_normalSignMatrix_filter_typePattern_le`, and summed rank bound
  `card_normalSignMatrixFinset_le_sum_filterRank`.

## Source correspondence
* `normal_sign_matrices_arxiv_zero_one.tex`, Sections 2 and 3 (`arXiv:2607.15294`).
-/

public section

namespace Papers.arxiv_2607_15294

open scoped Matrix

private theorem zmod2_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Symmetric-skew decomposition and binary encoding -/

/-- The symmetric part `(1 / 2) • (M + Mᵀ)` of an `n × n` real matrix `M`. -/
noncomputable def symmPart (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Definitional unfolding of `symmPart`. -/
theorem symmPart_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    symmPart n M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

/-- Entrywise evaluation of `symmPart`. -/
@[simp]
theorem symmPart_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symmPart n M i j = (1 / 2 : ℝ) * (M i j + M j i) := by simp [symmPart_def]

/-- The skew-symmetric part `(1 / 2) • (M - Mᵀ)` of an `n × n` real matrix `M`. -/
noncomputable def skewPart (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

/-- Definitional unfolding of `skewPart`. -/
theorem skewPart_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    skewPart n M = (1 / 2 : ℝ) • (M - Mᵀ) := by rfl

/-- Entrywise evaluation of `skewPart`. -/
@[simp]
theorem skewPart_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    skewPart n M i j = (1 / 2 : ℝ) * (M i j - M j i) := by simp [skewPart_def]

/-- The symmetric part `symmPart n M` is symmetric. -/
theorem isSymm_symmPart (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (symmPart n M).IsSymm := by ext i j; simp [add_comm]

/-- Transposing `skewPart n M` negates it. -/
@[simp]
theorem transpose_skewPart (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (skewPart n M)ᵀ = -skewPart n M := by ext i j; simp; ring

/-- Every diagonal entry of `skewPart n M` vanishes. -/
theorem skewPart_diag (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    skewPart n M i i = 0 := by simp

/-- Reconstructing `M` as the sum of its symmetric and skew-symmetric parts. -/
@[simp]
theorem symmPart_add_skewPart (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    symmPart n M + skewPart n M = M := by ext i j; simp; ring

/-- Reconstructing `Mᵀ` as the difference of the symmetric and skew-symmetric parts of `M`. -/
@[simp]
theorem symmPart_sub_skewPart (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    symmPart n M - skewPart n M = Mᵀ := by ext i j; simp; ring

/-- Expressing `M * Mᵀ - Mᵀ * M` as twice the commutator of `skewPart n M` and `symmPart n M`. -/
theorem mul_transpose_sub_transpose_mul_eq (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    M * Mᵀ - Mᵀ * M =
      (2 : ℝ) • (skewPart n M * symmPart n M - symmPart n M * skewPart n M) := by
  let A := symmPart n M
  let B := skewPart n M
  have hM : M = A + B := (symmPart_add_skewPart n M).symm
  have hMt : Mᵀ = A - B := (symmPart_sub_skewPart n M).symm
  have hexp : M * Mᵀ - Mᵀ * M = (A + B) * (A - B) - (A - B) * (A + B) := by
    conv_lhs => rw [hMt, hM]
  rw [hexp]; simp only [mul_sub, add_mul, sub_mul, mul_add]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- A real `n × n` matrix `M` is normal if and only if its symmetric and skew-symmetric parts
commute. -/
theorem isNormalMatrix_iff_commute_symmPart_skewPart {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsNormalMatrix M ↔ symmPart n M * skewPart n M = skewPart n M * symmPart n M := by
  rw [isNormalMatrix_iff, ← sub_eq_zero, mul_transpose_sub_transpose_mul_eq]
  constructor
  · intro h
    have hsub : skewPart n M * symmPart n M - symmPart n M * skewPart n M = 0 := by
      ext i j
      have hij : (2 : ℝ) * (skewPart n M * symmPart n M - symmPart n M * skewPart n M) i j = 0 :=
        by simpa using congr_fun₂ h i j
      exact (mul_eq_zero.mp hij).resolve_left two_ne_zero
    exact (sub_eq_zero.mp hsub).symm
  · intro h; rw [h.symm, sub_self, smul_zero]

/-- The binary upper-triangular sign vector extracted from a real matrix `M`. -/
noncomputable def upperSignOf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : UpperPair n → ZMod 2 :=
  fun p ↦ @ite _ (M p.1.1 p.1.2 = 1) (Classical.propDecidable _) 0 1

/-- Definitional unfolding of `upperSignOf`. -/
theorem upperSignOf_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    [∀ p : UpperPair n, Decidable (M p.1.1 p.1.2 = 1)] :
    upperSignOf M = fun p ↦ if M p.1.1 p.1.2 = 1 then 0 else 1 := by ext p; simp [upperSignOf]

/-- Evaluation of `upperSignOf` at an upper pair `p`. -/
@[simp]
theorem upperSignOf_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : UpperPair n)
    [Decidable (M p.1.1 p.1.2 = 1)] :
    upperSignOf M p = if M p.1.1 p.1.2 = 1 then 0 else 1 := by simp [upperSignOf]

/-- Extracting `upperSignOf` from `signMatrixOfCode t x z` over `ℝ` recovers `x`. -/
@[simp]
theorem upperSignOf_signMatrixOfCode {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) :
    upperSignOf (signMatrixOfCode (R := ℝ) t x z) = x := by
  classical
  ext p; rw [upperSignOf_apply, signMatrixOfCode_of_lt t x z p.2]
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases zmod2_eq_zero_or_one (x p) with hx | hx <;> simp [hx, hne]

/-- The binary diagonal sign vector extracted from a real matrix `M`. -/
noncomputable def diagSignOf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Fin n → ZMod 2 :=
  fun i ↦ @ite _ (M i i = 1) (Classical.propDecidable _) 0 1

/-- Definitional unfolding of `diagSignOf`. -/
theorem diagSignOf_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    [∀ i : Fin n, Decidable (M i i = 1)] :
    diagSignOf M = fun i ↦ if M i i = 1 then 0 else 1 := by ext i; simp [diagSignOf]

/-- Evaluation of `diagSignOf` at index `i`. -/
@[simp]
theorem diagSignOf_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    [Decidable (M i i = 1)] :
    diagSignOf M i = if M i i = 1 then 0 else 1 := by simp [diagSignOf]

/-- Extracting `diagSignOf` from `signMatrixOfCode t x z` over `ℝ` recovers `z`. -/
@[simp]
theorem diagSignOf_signMatrixOfCode {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) :
    diagSignOf (signMatrixOfCode (R := ℝ) t x z) = z := by
  classical
  ext i; rw [diagSignOf_apply, signMatrixOfCode_diag]
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases zmod2_eq_zero_or_one (z i) with hz | hz <;> simp [hz, hne]

/-- Reconstructing any real sign matrix from `(typePatternOf M, upperSignOf M, diagSignOf M)`. -/
theorem signMatrixOfCode_extract {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSignMatrix M) :
    signMatrixOfCode (R := ℝ) (typePatternOf M) (upperSignOf M) (diagSignOf M) = M := by
  classical
  rw [isSignMatrix_iff] at hM
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [signMatrixOfCode_of_lt _ _ _ hlt, upperSignOf_apply]
    rcases hM i j with hij | hij <;> simp [hij, hne]
  · rw [signMatrixOfCode_diag, diagSignOf_apply]
    rcases hM i i with hii | hii <;> simp [hii, hne]
  · rw [signMatrixOfCode_of_gt _ _ _ hgt, zmod2Sign_add, upperSignOf_apply, typePatternOf_apply]
    rcases hM j i with hji | hji <;> rcases hM i j with hij | hij <;>
      simp [hji, hij, hne, hne.symm]

/-- Bijection between binary encoding triples `(t, x, z)` and `n × n` real sign matrices. -/
noncomputable def codeEquivSignMatrix (n : ℕ) :
    ((UpperPair n → ZMod 2) × (UpperPair n → ZMod 2) × (Fin n → ZMod 2)) ≃
      {M : Matrix (Fin n) (Fin n) ℝ // IsSignMatrix M} where
  toFun txz := ⟨signMatrixOfCode (R := ℝ) txz.1 txz.2.1 txz.2.2,
    isSignMatrix_signMatrixOfCode txz.1 txz.2.1 txz.2.2⟩
  invFun M := (typePatternOf M.1, upperSignOf M.1, diagSignOf M.1)
  left_inv := fun ⟨_, _, _⟩ ↦ by simp
  right_inv M := Subtype.ext (signMatrixOfCode_extract M.2)

/-- Every real sign matrix admits a unique binary encoding `(t, x, z)`, with
`t = typePatternOf M`. -/
theorem existsUnique_code_of_isSignMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSignMatrix M) :
    ∃! txz : (UpperPair n → ZMod 2) × (UpperPair n → ZMod 2) × (Fin n → ZMod 2),
      signMatrixOfCode (R := ℝ) txz.1 txz.2.1 txz.2.2 = M := by
  refine ⟨(typePatternOf M, upperSignOf M, diagSignOf M), signMatrixOfCode_extract hM, ?_⟩
  rintro ⟨t, x, z⟩ rfl; simp

/-- Diagonal entry of `symmPart n (signMatrixOfCode t x z)`. -/
theorem symmPart_signMatrixOfCode_diag {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) (i : Fin n) :
    symmPart n (signMatrixOfCode (R := ℝ) t x z) i i = zmod2Sign (z i) := by
  simp [symmPart_apply]; ring

/-- Off-diagonal entry of `symmPart n (signMatrixOfCode t x z)`. -/
theorem symmPart_signMatrixOfCode_of_ne {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) {i j : Fin n} (hij : i ≠ j) :
    symmPart n (signMatrixOfCode (R := ℝ) t x z) i j =
      if offDiagLookup t i j = 0 then zmod2Sign (offDiagLookup x i j) else 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [symmPart_apply, signMatrixOfCode_of_lt t x z hlt, signMatrixOfCode_of_gt t x z hlt,
      offDiagLookup_of_lt t hlt, offDiagLookup_of_lt x hlt, zmod2Sign_add]
    rcases zmod2_eq_zero_or_one (t ⟨(i, j), hlt⟩) with ht | ht
    · simp [ht]; ring
    · simp [ht]
  · rw [symmPart_apply, signMatrixOfCode_of_gt t x z hgt, signMatrixOfCode_of_lt t x z hgt,
      offDiagLookup_of_gt t hgt, offDiagLookup_of_gt x hgt, zmod2Sign_add]
    rcases zmod2_eq_zero_or_one (t ⟨(j, i), hgt⟩) with ht | ht
    · simp [ht]; ring
    · simp [ht]

/-- Strict upper-triangular entry of `symmPart n (signMatrixOfCode t x z)`. -/
theorem symmPart_signMatrixOfCode_of_lt {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) {i j : Fin n} (h : i < j) :
    symmPart n (signMatrixOfCode (R := ℝ) t x z) i j =
      if t ⟨(i, j), h⟩ = 0 then zmod2Sign (x ⟨(i, j), h⟩) else 0 := by
  rw [symmPart_signMatrixOfCode_of_ne t x z h.ne, offDiagLookup_of_lt t h, offDiagLookup_of_lt x h]

/-- Strict upper-triangular entry of `skewPart n (signMatrixOfCode t x z)`. -/
theorem skewPart_signMatrixOfCode_of_lt {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) {i j : Fin n} (h : i < j) :
    skewPart n (signMatrixOfCode (R := ℝ) t x z) i j =
      if t ⟨(i, j), h⟩ = 1 then zmod2Sign (x ⟨(i, j), h⟩) else 0 := by
  rw [skewPart_apply, signMatrixOfCode_of_lt t x z h, signMatrixOfCode_of_gt t x z h, zmod2Sign_add]
  rcases zmod2_eq_zero_or_one (t ⟨(i, j), h⟩) with ht | ht
  · simp [ht]
  · simp [ht]; ring

/-- Strict lower-triangular entry of `skewPart n (signMatrixOfCode t x z)`. -/
theorem skewPart_signMatrixOfCode_of_gt {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) {i j : Fin n} (h : j < i) :
    skewPart n (signMatrixOfCode (R := ℝ) t x z) i j =
      if t ⟨(j, i), h⟩ = 1 then -zmod2Sign (x ⟨(j, i), h⟩) else 0 := by
  have htr := congr_fun₂ (transpose_skewPart n (signMatrixOfCode (R := ℝ) t x z)) j i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at htr
  rw [htr, skewPart_signMatrixOfCode_of_lt t x z h]; split_ifs <;> ring

/-- Off-diagonal entry of `skewPart n (signMatrixOfCode t x z)` expressed via an orientation bit. -/
theorem skewPart_signMatrixOfCode_of_ne {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) {i j : Fin n} (hij : i ≠ j) :
    skewPart n (signMatrixOfCode (R := ℝ) t x z) i j =
      if offDiagLookup t i j = 1 then
        zmod2Sign ((if i < j then 0 else 1) + offDiagLookup x i j)
      else 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [skewPart_signMatrixOfCode_of_lt t x z hlt, offDiagLookup_of_lt t hlt,
      offDiagLookup_of_lt x hlt]; simp [hlt]
  · have hni : ¬i < j := lt_asymm hgt
    rw [skewPart_signMatrixOfCode_of_gt t x z hgt, offDiagLookup_of_gt t hgt,
      offDiagLookup_of_gt x hgt]; simp [hni, zmod2Sign_add]

/-! ## Off-diagonal commutator expansion and the mod-4 linear filter -/

/-- Expansion of the `(i, j)` commutator entry of `symmPart n M` and `skewPart n M` separating
off-diagonal indices `k ≠ i, j` from the diagonal terms. -/
theorem comm_symmPart_skewPart_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : UpperPair n) :
    (symmPart n M * skewPart n M - skewPart n M * symmPart n M) p.1.1 p.1.2 =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ p.1.1 ∧ k ≠ p.1.2),
        (symmPart n M p.1.1 k * skewPart n M k p.1.2 -
          skewPart n M p.1.1 k * symmPart n M k p.1.2)) +
      (symmPart n M p.1.1 p.1.1 - symmPart n M p.1.2 p.1.2) *
        skewPart n M p.1.1 p.1.2 := by
  let A := symmPart n M; let B := skewPart n M
  let f : Fin n → ℝ := fun k ↦ A p.1.1 k * B k p.1.2 - B p.1.1 k * A k p.1.2
  have hlhs : (A * B - B * A) p.1.1 p.1.2 = ∑ k : Fin n, f k := by
    simp [f, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  have hpij : p.1.1 ≠ p.1.2 := p.2.ne
  have hfilter : Finset.univ.filter (fun k : Fin n ↦ k ≠ p.1.1 ∧ k ≠ p.1.2) =
      (Finset.univ.erase p.1.1).erase p.1.2 := by ext k; simp [and_comm]
  rw [hlhs, hfilter, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpij.symm, Finset.mem_univ _⟩)]
  have hfi : f p.1.1 = A p.1.1 p.1.1 * B p.1.1 p.1.2 := by simp [f, B]
  have hfj : f p.1.2 = -B p.1.1 p.1.2 * A p.1.2 p.1.2 := by simp [f, B]
  rw [hfi, hfj]; ring

/-- The mismatch index set `{k ≠ i, j : t_{ik} ≠ t_{jk}}` associated with type pattern `t` and
strict upper pair `p = (i, j)`. -/
def mismatchSet {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦
    k ≠ p.1.1 ∧ k ≠ p.1.2 ∧ offDiagLookup t p.1.1 k ≠ offDiagLookup t p.1.2 k

/-- Definitional unfolding of `mismatchSet`. -/
theorem mismatchSet_def {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n) :
    mismatchSet t p =
      Finset.univ.filter fun k : Fin n ↦
        k ≠ p.1.1 ∧ k ≠ p.1.2 ∧ offDiagLookup t p.1.1 k ≠ offDiagLookup t p.1.2 k := by rfl

/-- Membership characterization for `mismatchSet t p`. -/
@[simp]
theorem mem_mismatchSet_iff {n : ℕ} {t : UpperPair n → ZMod 2} {p : UpperPair n} {k : Fin n} :
    k ∈ mismatchSet t p ↔
      k ≠ p.1.1 ∧ k ≠ p.1.2 ∧ offDiagLookup t p.1.1 k ≠ offDiagLookup t p.1.2 k := by
  simp [mismatchSet_def]

/-- Off-diagonal commutator summands vanish whenever `t_{ik} = t_{jk}`. -/
theorem comm_summand_eq_zero_of_type_eq {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) (p : UpperPair n) {k : Fin n}
    (hki : k ≠ p.1.1) (hkj : k ≠ p.1.2)
    (ht : offDiagLookup t p.1.1 k = offDiagLookup t p.1.2 k) :
    symmPart n (signMatrixOfCode (R := ℝ) t x z) p.1.1 k *
        skewPart n (signMatrixOfCode (R := ℝ) t x z) k p.1.2 -
      skewPart n (signMatrixOfCode (R := ℝ) t x z) p.1.1 k *
        symmPart n (signMatrixOfCode (R := ℝ) t x z) k p.1.2 = 0 := by
  rw [symmPart_signMatrixOfCode_of_ne t x z hki.symm, skewPart_signMatrixOfCode_of_ne t x z hkj,
    skewPart_signMatrixOfCode_of_ne t x z hki.symm, symmPart_signMatrixOfCode_of_ne t x z hkj,
    offDiagLookup_comm t k p.1.2, ← ht]
  rcases zmod2_eq_zero_or_one (offDiagLookup t p.1.1 k) with h | h <;> simp [h]

/-- The binary sign exponent `a_k ∈ 𝔽₂` depending only on `t`, `p`, and `k` in the commutator
summand for `k ∈ mismatchSet t p`. -/
def mismatchPhase {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n) (k : Fin n) : ZMod 2 :=
  if offDiagLookup t p.1.1 k = 0 then if k < p.1.2 then 0 else 1
  else 1 + if p.1.1 < k then 0 else 1

/-- Definitional unfolding of `mismatchPhase`. -/
theorem mismatchPhase_def {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n) (k : Fin n) :
    mismatchPhase t p k =
      if offDiagLookup t p.1.1 k = 0 then if k < p.1.2 then 0 else 1
      else 1 + if p.1.1 < k then 0 else 1 := by rfl

private theorem comm_summand_eq_zmod2Sign_of_mem_mismatchSet {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) (p : UpperPair n) {k : Fin n}
    (hk : k ∈ mismatchSet t p) :
    symmPart n (signMatrixOfCode (R := ℝ) t x z) p.1.1 k *
        skewPart n (signMatrixOfCode (R := ℝ) t x z) k p.1.2 -
      skewPart n (signMatrixOfCode (R := ℝ) t x z) p.1.1 k *
        symmPart n (signMatrixOfCode (R := ℝ) t x z) k p.1.2 =
      zmod2Sign (R := ℝ)
        ((offDiagLookup x p.1.1 k + offDiagLookup x p.1.2 k) + mismatchPhase t p k) := by
  rcases mem_mismatchSet_iff.mp hk with ⟨hki, hkj, hne⟩
  rw [symmPart_signMatrixOfCode_of_ne t x z hki.symm, skewPart_signMatrixOfCode_of_ne t x z hkj,
    skewPart_signMatrixOfCode_of_ne t x z hki.symm, symmPart_signMatrixOfCode_of_ne t x z hkj,
    offDiagLookup_comm t k p.1.2, offDiagLookup_comm x k p.1.2, mismatchPhase_def]
  rcases zmod2_eq_zero_or_one (offDiagLookup t p.1.1 k) with hti | hti <;>
    rcases zmod2_eq_zero_or_one (offDiagLookup t p.1.2 k) with htj | htj
  · exact absurd (hti.trans htj.symm) hne
  · simp only [hti, htj, zero_ne_one, ↓reduceIte, one_ne_zero, zero_mul, sub_zero]
    rw [zmod2Sign_add, zmod2Sign_add, zmod2Sign_add]; ring
  · simp only [hti, htj, one_ne_zero, ↓reduceIte, zero_ne_one, mul_zero, zero_sub]
    rw [zmod2Sign_add, zmod2Sign_add, zmod2Sign_add, zmod2Sign_add, zmod2Sign_one]; ring
  · exact absurd (hti.trans htj.symm) hne

private theorem intCast_zmod2Sign (u : ZMod 2) :
    ((zmod2Sign (R := ℤ) u : ℤ) : ℝ) = zmod2Sign (R := ℝ) u := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> simp

/-- Exact integer normality equation at `p = (i, j)` satisfied whenever `signMatrixOfCode t x z`
is a normal real sign matrix. -/
theorem integer_normality_eq {n : ℕ} {t x : UpperPair n → ZMod 2} {z : Fin n → ZMod 2}
    (hnorm : IsNormalMatrix (signMatrixOfCode (R := ℝ) t x z)) (p : UpperPair n) :
    (∑ k ∈ mismatchSet t p,
        zmod2Sign (R := ℤ)
          ((offDiagLookup x p.1.1 k + offDiagLookup x p.1.2 k) + mismatchPhase t p k)) +
      ((t p).val : ℤ) *
        (zmod2Sign (R := ℤ) (z p.1.1) - zmod2Sign (R := ℤ) (z p.1.2)) *
        zmod2Sign (R := ℤ) (x p) = 0 := by
  let M := signMatrixOfCode (R := ℝ) t x z
  have hcomm0 : (symmPart n M * skewPart n M - skewPart n M * symmPart n M) p.1.1 p.1.2 = 0 := by
    rw [sub_eq_zero.mpr (isNormalMatrix_iff_commute_symmPart_skewPart.mp hnorm), Matrix.zero_apply]
  rw [comm_symmPart_skewPart_apply M p] at hcomm0
  have hsum :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ p.1.1 ∧ k ≠ p.1.2),
        (symmPart n M p.1.1 k * skewPart n M k p.1.2 -
          skewPart n M p.1.1 k * symmPart n M k p.1.2)) =
      ∑ k ∈ mismatchSet t p,
        zmod2Sign (R := ℝ)
          ((offDiagLookup x p.1.1 k + offDiagLookup x p.1.2 k) + mismatchPhase t p k) := by
    have hsub : mismatchSet t p ⊆ Finset.univ.filter (fun k : Fin n ↦ k ≠ p.1.1 ∧ k ≠ p.1.2) :=
      fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, (mem_mismatchSet_iff.mp hk).1,
        (mem_mismatchSet_iff.mp hk).2.1⟩
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun k hk ↦ comm_summand_eq_zmod2Sign_of_mem_mismatchSet t x z p hk
    · intro k hk hnot
      rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2⟩
      exact comm_summand_eq_zero_of_type_eq t x z p h1 h2
        (by_contra fun hne ↦ hnot (mem_mismatchSet_iff.mpr ⟨h1, h2, hne⟩))
  have hdiag :
      (symmPart n M p.1.1 p.1.1 - symmPart n M p.1.2 p.1.2) * skewPart n M p.1.1 p.1.2 =
        ((t p).val : ℝ) *
          (zmod2Sign (R := ℝ) (z p.1.1) - zmod2Sign (R := ℝ) (z p.1.2)) *
          zmod2Sign (R := ℝ) (x p) := by
    rw [symmPart_signMatrixOfCode_diag, symmPart_signMatrixOfCode_diag,
      skewPart_signMatrixOfCode_of_lt t x z p.2]
    have hval1 : (1 : ZMod 2).val = 1 := by decide
    rcases zmod2_eq_zero_or_one (t p) with ht | ht <;> simp [ht, hval1]
  rw [hsum, hdiag] at hcomm0
  apply Int.cast_injective (α := ℝ); push_cast; simp_rw [intCast_zmod2Sign]; simpa using hcomm0

/-- Exact integer identity `(-1)^u = 1 - 2 * u.val` for `u : ZMod 2`. -/
theorem zmod2Sign_int_eq (u : ZMod 2) :
    zmod2Sign (R := ℤ) u = 1 - 2 * (u.val : ℤ) := by
  have hval1 : (1 : ZMod 2).val = 1 := by decide
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> simp [hval1]

/-- Modulo-4 congruence `(-1)^u ≡ 1 - 2 * u.val (mod 4)` for `u : ZMod 2`. -/
theorem zmod2Sign_modEq_four (u : ZMod 2) :
    zmod2Sign (R := ℤ) u ≡ 1 - 2 * (u.val : ℤ) [ZMOD 4] := by rw [zmod2Sign_int_eq]

private def twoMulZMod4 : ZMod 2 →+ ZMod 4 where
  toFun u := 2 * (u.val : ZMod 4)
  map_zero' := by decide
  map_add' u v := by fin_cases u <;> fin_cases v <;> decide

private theorem twoMulZMod4_injective : Function.Injective twoMulZMod4 := by
  intro u v
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> rcases zmod2_eq_zero_or_one v with rfl | rfl
  · intro _; rfl
  · intro h; exact absurd h (by decide)
  · intro h; exact absurd h (by decide)
  · intro _; rfl

private theorem neg_twoMulZMod4 (u : ZMod 2) : -twoMulZMod4 u = twoMulZMod4 u := by
  fin_cases u <;> decide

private theorem castHom_twoMulZMod4 (u : ZMod 2) :
    ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (twoMulZMod4 u) = 0 := by
  fin_cases u <;> decide

private theorem intCast_zmod2Sign_zmod4 (u : ZMod 2) :
    ((zmod2Sign (R := ℤ) u : ℤ) : ZMod 4) = 1 - twoMulZMod4 u := by
  rw [zmod2Sign_int_eq]; fin_cases u <;> decide

private theorem diag_term_zmod4 (tp zi zj xp : ZMod 2) :
    ((((tp.val : ℤ) * (zmod2Sign (R := ℤ) zi - zmod2Sign (R := ℤ) zj) *
        zmod2Sign (R := ℤ) xp : ℤ)) : ZMod 4) =
      twoMulZMod4 (tp * (zi + zj)) := by
  rw [zmod2Sign_int_eq zi, zmod2Sign_int_eq zj, zmod2Sign_int_eq xp]
  fin_cases tp <;> fin_cases zi <;> fin_cases zj <;> fin_cases xp <;> decide

/-- Modulo-4 congruence deduced from `integer_normality_eq` for a normal encoded sign matrix. -/
theorem normality_modEq_four {n : ℕ} {t x : UpperPair n → ZMod 2} {z : Fin n → ZMod 2}
    (hnorm : IsNormalMatrix (signMatrixOfCode (R := ℝ) t x z)) (p : UpperPair n) :
    ((mismatchSet t p).card : ℤ) -
      2 * (∑ k ∈ mismatchSet t p,
        (((offDiagLookup x p.1.1 k + offDiagLookup x p.1.2 k).val : ℤ) +
          (mismatchPhase t p k).val)) +
      2 * (t p).val * ((z p.1.1).val + (z p.1.2).val) ≡ 0 [ZMOD 4] := by
  change _ ≡ 0 [ZMOD (4 : ℕ)]
  rw [← ZMod.intCast_eq_intCast_iff]
  have hint := congr_arg (Int.cast : ℤ → ZMod 4) (integer_normality_eq hnorm p)
  simp only [Int.cast_add, Int.cast_sum, Int.cast_zero, intCast_zmod2Sign_zmod4,
    diag_term_zmod4] at hint
  have hval_add : ∀ u v : ZMod 2,
      (2 : ZMod 4) * ((u.val : ZMod 4) + v.val) = twoMulZMod4 (u + v) := by
    intro u v; fin_cases u <;> fin_cases v <;> decide
  have hval_mul : ∀ tp zi zj : ZMod 2,
      (2 : ZMod 4) * (tp.val : ZMod 4) * ((zi.val : ZMod 4) + zj.val) =
        twoMulZMod4 (tp * (zi + zj)) := by
    intro tp zi zj; fin_cases tp <;> fin_cases zi <;> fin_cases zj <;> decide
  push_cast
  rw [Finset.mul_sum]
  simp_rw [hval_add, hval_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at hint
  exact hint

/-- The homogeneous `𝔽₂`-linear filter form associated with type pattern `t` and pair `p`. -/
def linearFilterForm {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n)
    (xz : (UpperPair n → ZMod 2) × (Fin n → ZMod 2)) : ZMod 2 :=
  (∑ k ∈ Finset.univ.filter
      (fun k : Fin n ↦ k ≠ p.1.1 ∧ k ≠ p.1.2 ∧
        offDiagLookup t p.1.1 k ≠ offDiagLookup t p.1.2 k),
    (offDiagLookup xz.1 p.1.1 k + offDiagLookup xz.1 p.1.2 k)) +
  t p * (xz.2 p.1.1 + xz.2 p.1.2)

/-- Definitional unfolding of `linearFilterForm`. -/
theorem linearFilterForm_def {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n) :
    linearFilterForm t p = fun xz ↦
      (∑ k ∈ Finset.univ.filter
          (fun k : Fin n ↦ k ≠ p.1.1 ∧ k ≠ p.1.2 ∧
            offDiagLookup t p.1.1 k ≠ offDiagLookup t p.1.2 k),
        (offDiagLookup xz.1 p.1.1 k + offDiagLookup xz.1 p.1.2 k)) +
      t p * (xz.2 p.1.1 + xz.2 p.1.2) := by rfl

/-- Evaluation of `linearFilterForm`. -/
@[simp]
theorem linearFilterForm_apply {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n)
    (xz : (UpperPair n → ZMod 2) × (Fin n → ZMod 2)) :
    linearFilterForm t p xz =
      (∑ k ∈ Finset.univ.filter
          (fun k : Fin n ↦ k ≠ p.1.1 ∧ k ≠ p.1.2 ∧
            offDiagLookup t p.1.1 k ≠ offDiagLookup t p.1.2 k),
        (offDiagLookup xz.1 p.1.1 k + offDiagLookup xz.1 p.1.2 k)) +
      t p * (xz.2 p.1.1 + xz.2 p.1.2) := by rfl

private theorem normality_zmod4_linearFilterForm {n : ℕ}
    {t x : UpperPair n → ZMod 2} {z : Fin n → ZMod 2}
    (hnorm : IsNormalMatrix (signMatrixOfCode (R := ℝ) t x z)) (p : UpperPair n) :
    ((mismatchSet t p).card : ZMod 4) + twoMulZMod4 (linearFilterForm t p (x, z)) +
      twoMulZMod4 (∑ k ∈ mismatchSet t p, mismatchPhase t p k) = 0 := by
  have hint := congr_arg (Int.cast : ℤ → ZMod 4) (integer_normality_eq hnorm p)
  simp only [Int.cast_add, Int.cast_sum, Int.cast_zero, intCast_zmod2Sign_zmod4,
    diag_term_zmod4] at hint
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, sub_eq_add_neg, ← map_sum,
    neg_twoMulZMod4, Finset.sum_add_distrib, map_add] at hint
  have hlff :
      twoMulZMod4 (linearFilterForm t p (x, z)) =
        twoMulZMod4 (∑ k ∈ mismatchSet t p, (offDiagLookup x p.1.1 k + offDiagLookup x p.1.2 k)) +
          twoMulZMod4 (t p * (z p.1.1 + z p.1.2)) := by
    rw [← map_add, linearFilterForm_apply, mismatchSet_def]
  linear_combination hint + hlff

/-- If `(mismatchSet t p).card` is odd for some strict upper pair `p`, then no sign assignment
`(x, z)` produces a normal sign matrix with type pattern `t`. -/
theorem not_isNormalMatrix_signMatrixOfCode_of_odd_card_mismatchSet {n : ℕ}
    {t : UpperPair n → ZMod 2} {p : UpperPair n} (hodd : Odd (mismatchSet t p).card)
    (x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) :
    ¬IsNormalMatrix (signMatrixOfCode (R := ℝ) t x z) := by
  intro hnorm
  have h4 := normality_zmod4_linearFilterForm hnorm p
  rcases hodd with ⟨m, hm⟩
  have hm4 : ((mismatchSet t p).card : ZMod 4) = 2 * (m : ZMod 4) + 1 := by
    rw [hm]; push_cast; ring
  rw [hm4, add_assoc (2 * (m : ZMod 4) + 1), ← map_add] at h4
  have hmod2 := congr_arg (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) h4
  rw [map_add, castHom_twoMulZMod4, add_zero, map_add, map_mul, map_one, map_zero] at hmod2
  have h20 : ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) 2 = 0 := by decide
  rw [h20, zero_mul, zero_add] at hmod2
  exact one_ne_zero hmod2

/-- `linearFilterForm t p` bundled as a `ZMod 2`-linear functional. -/
def linearFilterLinearMap {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n) :
    ((UpperPair n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] ZMod 2 where
  toFun := linearFilterForm t p
  map_add' xz₁ xz₂ := by
    simp only [linearFilterForm_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      offDiagLookup_add]
    have hsum : ∀ s : Finset (Fin n),
        (∑ k ∈ s, ((offDiagLookup xz₁.1 p.1.1 k + offDiagLookup xz₂.1 p.1.1 k) +
          (offDiagLookup xz₁.1 p.1.2 k + offDiagLookup xz₂.1 p.1.2 k))) =
        (∑ k ∈ s, (offDiagLookup xz₁.1 p.1.1 k + offDiagLookup xz₁.1 p.1.2 k)) +
          ∑ k ∈ s, (offDiagLookup xz₂.1 p.1.1 k + offDiagLookup xz₂.1 p.1.2 k) := by
      intro s; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  map_smul' c xz := by
    simp only [linearFilterForm_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      offDiagLookup_smul, smul_eq_mul, RingHom.id_apply]
    have hsum : ∀ s : Finset (Fin n),
        (∑ k ∈ s, (c * offDiagLookup xz.1 p.1.1 k + c * offDiagLookup xz.1 p.1.2 k)) =
        c * ∑ k ∈ s, (offDiagLookup xz.1 p.1.1 k + offDiagLookup xz.1 p.1.2 k) := by
      intro s; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring

/-- Definitional unfolding of `linearFilterLinearMap` on its underlying function. -/
theorem linearFilterLinearMap_def {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n) :
    (linearFilterLinearMap t p : _ → ZMod 2) = linearFilterForm t p := by rfl

/-- Applying `linearFilterLinearMap t p` evaluates `linearFilterForm t p`. -/
@[simp]
theorem linearFilterLinearMap_apply {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n)
    (xz : (UpperPair n → ZMod 2) × (Fin n → ZMod 2)) :
    linearFilterLinearMap t p xz = linearFilterForm t p xz := by rfl

/-- The `UpperPair n × (UpperPair n ⊕ Fin n)` coefficient matrix over `𝔽₂` whose rows represent
the linear forms `linearFilterForm t p`. -/
def filterMatrix {n : ℕ} (t : UpperPair n → ZMod 2) :
    Matrix (UpperPair n) (UpperPair n ⊕ Fin n) (ZMod 2) :=
  Matrix.of fun p col ↦
    match col with
    | Sum.inl q => linearFilterForm t p (Pi.single q 1, 0)
    | Sum.inr a => linearFilterForm t p (0, Pi.single a 1)

/-- Definitional unfolding of `filterMatrix`. -/
theorem filterMatrix_def {n : ℕ} (t : UpperPair n → ZMod 2) :
    filterMatrix t = Matrix.of fun p col ↦
      match col with
      | Sum.inl q => linearFilterForm t p (Pi.single q 1, 0)
      | Sum.inr a => linearFilterForm t p (0, Pi.single a 1) := by rfl

/-- Evaluation of `filterMatrix` on a left-summand column via `linearFilterForm`. -/
theorem filterMatrix_apply_inl {n : ℕ} (t : UpperPair n → ZMod 2) (p q : UpperPair n) :
    filterMatrix t p (Sum.inl q) = linearFilterForm t p (Pi.single q 1, 0) := by rfl

/-- Evaluation of `filterMatrix` on a right-summand column via `linearFilterForm`. -/
theorem filterMatrix_apply_inr {n : ℕ} (t : UpperPair n → ZMod 2)
    (p : UpperPair n) (a : Fin n) :
    filterMatrix t p (Sum.inr a) = linearFilterForm t p (0, Pi.single a 1) := by rfl

private theorem prod_basis_decomp {n : ℕ} (x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) :
    (x, z) =
      (∑ q : UpperPair n, x q • (Pi.single q (1 : ZMod 2), (0 : Fin n → ZMod 2))) +
        (∑ a : Fin n, z a • ((0 : UpperPair n → ZMod 2), Pi.single a (1 : ZMod 2))) := by
  refine Prod.ext ?_ ?_
  · ext q; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · ext a; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Matrix-vector multiplication by `filterMatrix t` evaluates `linearFilterForm t` on `(x, z)`. -/
@[simp]
theorem filterMatrix_mulVec_elim {n : ℕ} (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) :
    filterMatrix t *ᵥ Sum.elim x z = fun p ↦ linearFilterForm t p (x, z) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    filterMatrix_apply_inl, filterMatrix_apply_inr, ← linearFilterLinearMap_apply]
  conv_rhs => rw [prod_basis_decomp x z]
  rw [map_add, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  · exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- The `𝔽₂`-rank `r(t)` of the system of linear filter forms for type pattern `t`. -/
noncomputable def filterRank {n : ℕ} (t : UpperPair n → ZMod 2) : ℕ :=
  (filterMatrix t).rank

/-- Definitional unfolding of `filterRank`. -/
theorem filterRank_def {n : ℕ} (t : UpperPair n → ZMod 2) :
    filterRank t = (filterMatrix t).rank := by rfl

/-- `filterRank t` equals the `𝔽₂`-dimension of the span of `{linearFilterLinearMap t p}`. -/
theorem filterRank_eq_finrank_span {n : ℕ} (t : UpperPair n → ZMod 2) :
    filterRank t =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (linearFilterLinearMap t))) := by
  rw [filterRank_def, Matrix.rank_eq_finrank_span_row]
  let rowToDual :
      ((UpperPair n ⊕ Fin n) → ZMod 2) ≃ₗ[ZMod 2]
        (((UpperPair n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun r ↦
        { toFun := fun xz ↦ r ⬝ᵥ Sum.elim xz.1 xz.2
          map_add' := fun xz₁ xz₂ ↦ by
            have h : Sum.elim (xz₁ + xz₂).1 (xz₁ + xz₂).2 =
                Sum.elim xz₁.1 xz₁.2 + Sum.elim xz₂.1 xz₂.2 := by ext col; cases col <;> rfl
            rw [h, dotProduct_add]
          map_smul' := fun c xz ↦ by
            have h : Sum.elim (c • xz).1 (c • xz).2 = c • Sum.elim xz.1 xz.2 := by
              ext col; cases col <;> rfl
            rw [h, dotProduct_smul, RingHom.id_apply] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_dotProduct _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ smul_dotProduct _ _ _
      invFun := fun φ col ↦
        match col with
        | Sum.inl q => φ (Pi.single q 1, 0)
        | Sum.inr a => φ (0, Pi.single a 1)
      left_inv := fun r ↦ by
        ext col; cases col <;>
          simp [dotProduct, Fintype.sum_sum_type, Pi.single_apply, mul_ite]
      right_inv := fun φ ↦ LinearMap.ext fun ⟨x, z⟩ ↦ by
        change (∑ col, (match col with
          | Sum.inl q => φ (Pi.single q 1, 0)
          | Sum.inr a => φ (0, Pi.single a 1)) * Sum.elim x z col) = φ (x, z)
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        conv_rhs => rw [prod_basis_decomp x z]
        rw [map_add, map_sum, map_sum]
        congr 1
        · exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
        · exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul, mul_comm] }
  have himg :
      (rowToDual : _ →ₗ[ZMod 2] _) '' Set.range (filterMatrix t).row =
        Set.range (linearFilterLinearMap t) := by
    rw [← Set.range_comp]
    refine congr_arg Set.range (funext fun p ↦ LinearMap.ext fun ⟨x, z⟩ ↦ ?_)
    exact congr_fun (filterMatrix_mulVec_elim t x z) p
  rw [← LinearEquiv.finrank_map_eq rowToDual, Submodule.map_span, himg]

/-- The filter rank `filterRank t` is at most the number of `(x, z)` variables `n.choose 2 + n`. -/
theorem filterRank_le_card {n : ℕ} (t : UpperPair n → ZMod 2) :
    filterRank t ≤ Nat.choose n 2 + n := by
  rw [filterRank_def]
  refine (Matrix.rank_le_card_width (filterMatrix t)).trans_eq ?_
  simp [Fintype.card_sum]

/-- Any two normal sign encodings `(x, z)` and `(x₀, z₀)` sharing the same type pattern `t`
have equal image under `filterMatrix t`. -/
theorem filterMatrix_mulVec_eq_of_isNormalMatrix {n : ℕ} {t x x₀ : UpperPair n → ZMod 2}
    {z z₀ : Fin n → ZMod 2}
    (hx : IsNormalMatrix (signMatrixOfCode (R := ℝ) t x z))
    (hx₀ : IsNormalMatrix (signMatrixOfCode (R := ℝ) t x₀ z₀)) :
    filterMatrix t *ᵥ Sum.elim x z = filterMatrix t *ᵥ Sum.elim x₀ z₀ := by
  rw [filterMatrix_mulVec_elim, filterMatrix_mulVec_elim]
  ext p
  apply twoMulZMod4_injective
  have h1 := normality_zmod4_linearFilterForm hx p
  have h2 := normality_zmod4_linearFilterForm hx₀ p
  linear_combination h1 - h2

/-- The difference between any two normal sign encodings `(x, z)` and `(x₀, z₀)` sharing the same
type pattern `t` lies in the right kernel of `filterMatrix t`. -/
theorem sub_elim_mem_ker_filterMatrix_of_isNormalMatrix {n : ℕ} {t x x₀ : UpperPair n → ZMod 2}
    {z z₀ : Fin n → ZMod 2}
    (hx : IsNormalMatrix (signMatrixOfCode (R := ℝ) t x z))
    (hx₀ : IsNormalMatrix (signMatrixOfCode (R := ℝ) t x₀ z₀)) :
    Sum.elim (x - x₀) (z - z₀) ∈ LinearMap.ker (Matrix.mulVecLin (filterMatrix t)) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hsub : Sum.elim (x - x₀) (z - z₀) = Sum.elim x z - Sum.elim x₀ z₀ := by
    ext col; cases col <;> rfl
  rw [hsub, Matrix.mulVec_sub, filterMatrix_mulVec_eq_of_isNormalMatrix hx hx₀, sub_self]

private theorem natCard_ker_mulVecLin_filterMatrix {n : ℕ} (t : UpperPair n → ZMod 2) :
    Nat.card (LinearMap.ker (Matrix.mulVecLin (filterMatrix t))) =
      2 ^ (Nat.choose n 2 + n - filterRank t) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (filterMatrix t))
  rw [Module.finrank_pi, Fintype.card_sum, card_upperPair, Fintype.card_fin,
    Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, ← filterRank_def] at hrn
  omega

/-- For any fixed type pattern `t`, the number of normal `n × n` real sign matrices with
`typePatternOf M = t` is at most `2 ^ (n.choose 2 + n - filterRank t)`. -/
theorem card_normalSignMatrix_filter_typePattern_le {n : ℕ} (t : UpperPair n → ZMod 2) :
    ((normalSignMatrixFinset n).filter fun M ↦ typePatternOf M = t).card ≤
      2 ^ (Nat.choose n 2 + n - filterRank t) := by
  classical
  set S := (normalSignMatrixFinset n).filter fun M ↦ typePatternOf M = t
  rcases S.eq_empty_or_nonempty with hS | ⟨M₀, hM₀⟩
  · rw [hS, Finset.card_empty]
    exact Nat.zero_le _
  · rcases Finset.mem_filter.mp hM₀ with ⟨hM₀_mem, ht₀⟩
    rcases mem_normalSignMatrixFinset_iff.mp hM₀_mem with ⟨hM₀_sign, hM₀_norm⟩
    have hM₀_code_norm :
        IsNormalMatrix (signMatrixOfCode (R := ℝ) t (upperSignOf M₀) (diagSignOf M₀)) := by
      rwa [← ht₀, signMatrixOfCode_extract hM₀_sign]
    rw [← natCard_ker_mulVecLin_filterMatrix t, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun M ↦ if hM : M ∈ S then
        ⟨Sum.elim (upperSignOf M - upperSignOf M₀) (diagSignOf M - diagSignOf M₀), by
          rcases Finset.mem_filter.mp hM with ⟨hM_mem, htM⟩
          rcases mem_normalSignMatrixFinset_iff.mp hM_mem with ⟨hM_sign, hM_norm⟩
          have hM_code_norm :
              IsNormalMatrix (signMatrixOfCode (R := ℝ) t (upperSignOf M) (diagSignOf M)) := by
            rwa [← htM, signMatrixOfCode_extract hM_sign]
          exact sub_elim_mem_ker_filterMatrix_of_isNormalMatrix hM_code_norm hM₀_code_norm⟩
      else 0)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro M₁ hM₁ M₂ hM₂ heq
    have hM₁' : M₁ ∈ S := hM₁
    have hM₂' : M₂ ∈ S := hM₂
    simp only [hM₁', hM₂', ↓reduceDIte, Subtype.mk.injEq] at heq
    have hx_eq : upperSignOf M₁ = upperSignOf M₂ :=
      sub_left_injective (funext fun q ↦ congr_fun heq (Sum.inl q))
    have hz_eq : diagSignOf M₁ = diagSignOf M₂ :=
      sub_left_injective (funext fun a ↦ congr_fun heq (Sum.inr a))
    rcases Finset.mem_filter.mp hM₁' with ⟨hM₁_mem, ht₁⟩
    rcases Finset.mem_filter.mp hM₂' with ⟨hM₂_mem, ht₂⟩
    rw [← signMatrixOfCode_extract (mem_normalSignMatrixFinset_iff.mp hM₁_mem).1,
      ← signMatrixOfCode_extract (mem_normalSignMatrixFinset_iff.mp hM₂_mem).1,
      ht₁, ht₂, hx_eq, hz_eq]

/-- Summing the fiberwise mod-4 linear filter bound over all type patterns bounds the total number
of normal `n × n` sign matrices by `2 ^ (n.choose 2 + n) * ∑ t, 2 ^ (-filterRank t)`. -/
theorem card_normalSignMatrixFinset_le_sum_filterRank (n : ℕ) :
    ((normalSignMatrixFinset n).card : ℝ) ≤
      (2 : ℝ) ^ (Nat.choose n 2 + n) *
        ∑ t : UpperPair n → ZMod 2, (2 : ℝ) ^ (-(filterRank t : ℤ)) := by
  have hpart : (normalSignMatrixFinset n).card =
      ∑ t : UpperPair n → ZMod 2,
        ((normalSignMatrixFinset n).filter fun M ↦ typePatternOf M = t).card :=
    Finset.card_eq_sum_card_fiberwise fun M _ ↦ Finset.mem_univ (typePatternOf M)
  have hnat : (normalSignMatrixFinset n).card ≤
      ∑ t : UpperPair n → ZMod 2, 2 ^ (Nat.choose n 2 + n - filterRank t) := by
    rw [hpart]
    exact Finset.sum_le_sum fun t _ ↦ card_normalSignMatrix_filter_typePattern_le t
  refine (Nat.cast_le.mpr hnat).trans_eq ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hle := filterRank_le_card t
  have hexp : ((Nat.choose n 2 + n - filterRank t : ℕ) : ℤ) =
      (Nat.choose n 2 + n : ℕ) + -(filterRank t : ℤ) := by omega
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_natCast]

end Papers.arxiv_2607_15294
