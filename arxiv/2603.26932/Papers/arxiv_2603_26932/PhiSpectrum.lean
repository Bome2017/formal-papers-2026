module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Signed Permutation Isomorphism, `Φ`-Spectrum, and Walk Matrix (`arXiv:2603.26932v1`, §1.1.1)

This module formalizes the foundational definitions and algebraic identities of Section 1.1.1 of
Nikita Lvov and Alexander Van Werde, *On the satisfaction frequency of spectral characterization
conditions* (`arXiv:2603.26932v1`), under standard Lean axioms.

## Main declarations

- `IsSignVector`: `{±1}`-valued integer vectors `d : Fin n → ℤ`.
- `IsSignedPermMatrix`, `isSignedPermMatrix_iff_transpose_mul_self`: signed permutation matrices
  `S = P D` and their characterization as orthogonal integer matrices (`Sᵀ * S = 1`).
- `AreSignedPermIsomorphic`, `AreSignedPermIsomorphicLiteral`: signed-permutation isomorphism of
  matrix-vector pairs `(M, ζ)` and `(N, η)` (`N = S * M * Sᵀ ∧ S *ᵥ ζ = η`), together with the
  literal compiled variant (`S *ᵥ ζ = ζ`).
- `exists_permMatrix_conj_of_nonneg`: equivalence of signed and unsigned permutation conjugacy for
  entrywise nonnegative integer matrices.
- `bivariateCharPoly`, `adjugateQuadForm`, `bivariateCharPoly_eq_charpoly_sub_adjugate`: the
  bivariate characteristic polynomial `Φ_{M, ζ}(λ, t) = det(λ I - M - t ζ ζᵀ)` and its rank-one
  determinant expansion `charpoly M (λ) - t (ζᵀ adj(λ I - M) ζ)`.
- `charpoly_eq_of_bivariateCharPoly_eq`, `adjugateQuadForm_eq_of_bivariateCharPoly_eq`,
  `bivariateCharPoly_eq_of_areSignedPermIsomorphic`: spectral extraction and signed-permutation
  invariance of `bivariateCharPoly`.
- `IsCharacterizedByPhiSpectrum`, `IsCharacterizedByPhiSpectrumLiteral`: characterization of a
  pair `(M, ζ)` by its `Φ`-spectrum up to signed permutation.
- `walkMatrix`, `int_squarefree_iff_forall_prime_not_sq_dvd`: the walk matrix
  `W = [ζ, M ζ, ..., M^{n-1} ζ]` and the prime-square non-divisibility criterion for `Squarefree`.

## Source correspondence

- Definition 1.1 (`\label{def: IsomorphicSignedSpectrum}`, `main.tex` lines 78–82): `IsSignVector`,
  `IsSignedPermMatrix`, `AreSignedPermIsomorphic`, `AreSignedPermIsomorphicLiteral`.
- Nonnegative adjacency-matrix conjugacy remark (`main.tex` line 83):
  `exists_permMatrix_conj_of_nonneg`.
- Definition 1.2 (`\label{def: CharacterizedPhi}`, Eq. `\label{eq:BraveActor}`, `main.tex`
  lines 86–93): `bivariateCharPoly`, `IsCharacterizedByPhiSpectrum`,
  `IsCharacterizedByPhiSpectrumLiteral`.
- Walk matrix and square-free integer criterion (`main.tex` lines 100–102): `walkMatrix`,
  `int_squarefree_iff_forall_prime_not_sq_dvd`.

## Formalization notes

In `arXiv:2603.26932v1`, Definition 1.1 (`main.tex` line 80) writes `S ζ = ζ` in place of the
intended `S ζ = η` (cf. `main.tex` line 175, which writes `η = Q ζ`). Both the repaired relation
`AreSignedPermIsomorphic` (`S *ᵥ ζ = η`) and the literal compiled relation
`AreSignedPermIsomorphicLiteral` (`S *ᵥ ζ = ζ`) are formalized here; the `{0, 1}` counterexample
to the literal statement is verified in `WalkCharacterization.lean` and documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_26932

open scoped Matrix

/-! ## 1. Signed Permutation Matrices and Isomorphism -/

/-- A vector `d : Fin n → ℤ` is a sign vector if every entry is `1` or `-1`. -/
def IsSignVector {n : ℕ} (d : Fin n → ℤ) : Prop :=
  ∀ i, d i = 1 ∨ d i = -1

lemma isSignVector_def {n : ℕ} (d : Fin n → ℤ) :
    IsSignVector d ↔ ∀ i, d i = 1 ∨ d i = -1 := by
  rfl

@[simp, grind =]
lemma isSignVector_iff {n : ℕ} {d : Fin n → ℤ} :
    IsSignVector d ↔ ∀ i, d i = 1 ∨ d i = -1 := by
  rfl

lemma IsSignVector.mul_self {n : ℕ} {d : Fin n → ℤ} (hd : IsSignVector d) (i : Fin n) :
    d i * d i = 1 := by
  rcases hd i with h | h <;> simp [h]

lemma IsSignVector.sq_eq_one {n : ℕ} {d : Fin n → ℤ} (hd : IsSignVector d) (i : Fin n) :
    d i ^ 2 = 1 := by
  rw [sq, hd.mul_self i]

lemma isSignVector_one {n : ℕ} : IsSignVector (1 : Fin n → ℤ) := by
  exact fun _ ↦ Or.inl rfl

lemma IsSignVector.mul {n : ℕ} {d₁ d₂ : Fin n → ℤ}
    (hd₁ : IsSignVector d₁) (hd₂ : IsSignVector d₂) : IsSignVector (d₁ * d₂) := by
  intro i
  rcases hd₁ i with h₁ | h₁ <;> rcases hd₂ i with h₂ | h₂ <;> simp [h₁, h₂]

lemma IsSignVector.comp {n m : ℕ} {d : Fin n → ℤ} (hd : IsSignVector d) (f : Fin m → Fin n) :
    IsSignVector (d ∘ f) := by
  exact fun i ↦ hd (f i)

/-- A signed permutation matrix is an `n × n` integer matrix of the form `S = P * D` where `P` is a
permutation matrix and `D` is a diagonal matrix with `±1` entries. -/
def IsSignedPermMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℤ),
    IsSignVector d ∧ S = σ.permMatrix ℤ * Matrix.diagonal d

lemma isSignedPermMatrix_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) :
    IsSignedPermMatrix S ↔
      ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℤ),
        IsSignVector d ∧ S = σ.permMatrix ℤ * Matrix.diagonal d := by
  rfl

@[simp, grind =]
lemma isSignedPermMatrix_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} :
    IsSignedPermMatrix S ↔
      ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℤ),
        IsSignVector d ∧ S = σ.permMatrix ℤ * Matrix.diagonal d := by
  rfl

lemma isSignedPermMatrix_one {n : ℕ} : IsSignedPermMatrix (1 : Matrix (Fin n) (Fin n) ℤ) := by
  exact ⟨1, 1, isSignVector_one, by simp⟩

private lemma permMatrix_mul_transpose_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℤ * (σ.permMatrix ℤ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private lemma transpose_permMatrix_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix ℤ)ᵀ * σ.permMatrix ℤ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

lemma IsSignedPermMatrix.transpose_mul_self {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsSignedPermMatrix S) : Sᵀ * S = 1 := by
  rcases hS with ⟨σ, d, hd, rfl⟩
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (σ.permMatrix ℤ)ᵀ, transpose_permMatrix_mul_self, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hd.mul_self i]
  · simp [hij]

lemma IsSignedPermMatrix.mul_transpose_self {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsSignedPermMatrix S) : S * Sᵀ = 1 := by
  exact mul_eq_one_comm.mp hS.transpose_mul_self

lemma IsSignedPermMatrix.det_eq_one_or_neg_one {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsSignedPermMatrix S) : S.det = 1 ∨ S.det = -1 := by
  have hdet : S.det * S.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congr_arg Matrix.det hS.transpose_mul_self
  exact Int.eq_one_or_neg_one_of_mul_eq_one hdet

lemma IsSignedPermMatrix.map_ratCast_mul_transpose {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsSignedPermMatrix S) :
    S.map (Int.castRingHom ℚ) * (S.map (Int.castRingHom ℚ))ᵀ = 1 := by
  rw [← Matrix.transpose_map, ← Matrix.map_mul, hS.mul_transpose_self]
  exact Matrix.map_one _ (map_zero _) (map_one _)

lemma IsSignedPermMatrix.transpose_mul_map_ratCast {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsSignedPermMatrix S) :
    (S.map (Int.castRingHom ℚ))ᵀ * S.map (Int.castRingHom ℚ) = 1 := by
  exact mul_eq_one_comm.mp hS.map_ratCast_mul_transpose

private lemma exists_unique_pm_one_of_sum_sq_eq_one {n : ℕ} {a : Fin n → ℤ}
    (hsum : ∑ j : Fin n, a j * a j = 1) :
    ∃ j₀ : Fin n, (a j₀ = 1 ∨ a j₀ = -1) ∧ ∀ j : Fin n, j ≠ j₀ → a j = 0 := by
  have hex : ∃ j₀ : Fin n, a j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hsum
  rcases hex with ⟨j₀, hj₀⟩
  have hsq_ge : 1 ≤ a j₀ * a j₀ := by
    have : 0 < a j₀ * a j₀ := mul_self_pos.mpr hj₀
    omega
  have hrest : ∑ j ∈ Finset.univ.erase j₀, a j * a j = 1 - a j₀ * a j₀ := by
    have := Finset.add_sum_erase Finset.univ (fun j ↦ a j * a j) (Finset.mem_univ j₀)
    omega
  have hnonneg : ∀ j ∈ Finset.univ.erase j₀, 0 ≤ a j * a j :=
    fun j _ ↦ mul_self_nonneg (a j)
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, a j * a j :=
    Finset.sum_nonneg hnonneg
  have hsq_eq : a j₀ * a j₀ = 1 := by omega
  have hrest_zero : ∑ j ∈ Finset.univ.erase j₀, a j * a j = 0 := by omega
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrest_zero
  refine ⟨j₀, Int.eq_one_or_neg_one_of_mul_eq_one hsq_eq, fun j hj ↦ ?_⟩
  have := hall_zero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  exact mul_self_eq_zero.mp this

/-- An integer matrix is a signed permutation matrix if and only if it is orthogonal
(`Sᵀ * S = 1`). -/
theorem isSignedPermMatrix_iff_transpose_mul_self {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) :
    IsSignedPermMatrix S ↔ Sᵀ * S = 1 := by
  refine ⟨IsSignedPermMatrix.transpose_mul_self, fun hSTS ↦ ?_⟩
  have hSST : S * Sᵀ = 1 := mul_eq_one_comm.mp hSTS
  have hrow : ∀ i : Fin n,
      ∃ j₀ : Fin n, (S i j₀ = 1 ∨ S i j₀ = -1) ∧ ∀ j : Fin n, j ≠ j₀ → S i j = 0 := by
    intro i
    apply exists_unique_pm_one_of_sum_sq_eq_one
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hSST i) i
  choose f hf_sign hf_zero using hrow
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hfeq
    by_contra hne
    have hcol : ∑ i : Fin n, S i (f i₁) * S i (f i₁) = 1 := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hSTS (f i₁)) (f i₁)
    have h1 : S i₁ (f i₁) * S i₁ (f i₁) = 1 := by
      rcases hf_sign i₁ with h | h <;> simp [h]
    have h2 : S i₂ (f i₁) * S i₂ (f i₁) = 1 := by
      rw [hfeq]; rcases hf_sign i₂ with h | h <;> simp [h]
    have hle : S i₁ (f i₁) * S i₁ (f i₁) + S i₂ (f i₁) * S i₂ (f i₁) ≤
        ∑ i : Fin n, S i (f i₁) * S i (f i₁) := by
      simpa [Finset.sum_pair hne] using
        Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ S i (f i₁) * S i (f i₁))
          (s := {i₁, i₂}) (Finset.subset_univ _) (fun i _ _ ↦ mul_self_nonneg _)
    omega
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let d : Fin n → ℤ := fun j ↦ S (σ.symm j) j
  have hd : IsSignVector d := by
    intro j
    have hj : f (σ.symm j) = j := σ.apply_symm_apply j
    simpa [d, hj] using hf_sign (σ.symm j)
  refine ⟨σ, d, hd, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  have hperm : (σ.permMatrix ℤ) i j = if σ i = j then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [hperm]
  by_cases hij : σ i = j
  · subst hij; simp [d]
  · have hfj : j ≠ f i := fun h ↦ hij h.symm
    simp [hij, hf_zero i j hfj]

/-- An integer matrix is a signed permutation matrix if and only if `S * Sᵀ = 1`. -/
theorem isSignedPermMatrix_iff_mul_transpose_self {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) :
    IsSignedPermMatrix S ↔ S * Sᵀ = 1 := by
  rw [isSignedPermMatrix_iff_transpose_mul_self, mul_eq_one_comm]

lemma IsSignedPermMatrix.transpose {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsSignedPermMatrix S) : IsSignedPermMatrix Sᵀ := by
  rw [isSignedPermMatrix_iff_transpose_mul_self, Matrix.transpose_transpose]
  exact hS.mul_transpose_self

lemma IsSignedPermMatrix.mul {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsSignedPermMatrix S₁) (h₂ : IsSignedPermMatrix S₂) :
    IsSignedPermMatrix (S₁ * S₂) := by
  rw [isSignedPermMatrix_iff_transpose_mul_self, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc S₁ᵀ, h₁.transpose_mul_self, Matrix.one_mul, h₂.transpose_mul_self]

/-- Two matrix-vector pairs `(M, ζ)` and `(N, η)` over `ℤ` are isomorphic up to signed permutation
if there exists a signed permutation matrix `S` such that `N = S * M * Sᵀ` and `S *ᵥ ζ = η`. -/
def AreSignedPermIsomorphic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ)
    (N : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ) : Prop :=
  ∃ S : Matrix (Fin n) (Fin n) ℤ, IsSignedPermMatrix S ∧ N = S * M * Sᵀ ∧ S *ᵥ ζ = η

lemma areSignedPermIsomorphic_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ)
    (N : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ) :
    AreSignedPermIsomorphic M ζ N η ↔
      ∃ S : Matrix (Fin n) (Fin n) ℤ,
        IsSignedPermMatrix S ∧ N = S * M * Sᵀ ∧ S *ᵥ ζ = η := by
  rfl

@[simp, grind =]
lemma areSignedPermIsomorphic_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {ζ : Fin n → ℤ}
    {N : Matrix (Fin n) (Fin n) ℤ} {η : Fin n → ℤ} :
    AreSignedPermIsomorphic M ζ N η ↔
      ∃ S : Matrix (Fin n) (Fin n) ℤ,
        IsSignedPermMatrix S ∧ N = S * M * Sᵀ ∧ S *ᵥ ζ = η := by
  rfl

lemma AreSignedPermIsomorphic.refl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    AreSignedPermIsomorphic M ζ M ζ := by
  exact ⟨1, isSignedPermMatrix_one, by simp, by simp⟩

lemma AreSignedPermIsomorphic.symm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ} {ζ η : Fin n → ℤ}
    (h : AreSignedPermIsomorphic M ζ N η) : AreSignedPermIsomorphic N η M ζ := by
  rcases h with ⟨S, hS, rfl, rfl⟩
  refine ⟨Sᵀ, hS.transpose, ?_, ?_⟩
  · calc M = 1 * M * 1 := by simp
      _ = (Sᵀ * S) * M * (Sᵀ * S) := by rw [hS.transpose_mul_self]
      _ = Sᵀ * (S * M * Sᵀ) * Sᵀᵀ := by simp [Matrix.mul_assoc]
  · rw [Matrix.mulVec_mulVec, hS.transpose_mul_self, Matrix.one_mulVec]

lemma AreSignedPermIsomorphic.trans {n : ℕ} {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℤ}
    {ζ₁ ζ₂ ζ₃ : Fin n → ℤ} (h₁₂ : AreSignedPermIsomorphic M₁ ζ₁ M₂ ζ₂)
    (h₂₃ : AreSignedPermIsomorphic M₂ ζ₂ M₃ ζ₃) :
    AreSignedPermIsomorphic M₁ ζ₁ M₃ ζ₃ := by
  rcases h₁₂ with ⟨S₁, hS₁, rfl, rfl⟩
  rcases h₂₃ with ⟨S₂, hS₂, rfl, rfl⟩
  refine ⟨S₂ * S₁, hS₂.mul hS₁, ?_, ?_⟩
  · simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [Matrix.mulVec_mulVec]

/-- Literal variant of signed-permutation isomorphism requiring `S *ᵥ ζ = ζ` in place of
`S *ᵥ ζ = η`, preserved to state and verify the counterexample to the unedited statement. -/
def AreSignedPermIsomorphicLiteral {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ)
    (N : Matrix (Fin n) (Fin n) ℤ) (_η : Fin n → ℤ) : Prop :=
  ∃ S : Matrix (Fin n) (Fin n) ℤ, IsSignedPermMatrix S ∧ N = S * M * Sᵀ ∧ S *ᵥ ζ = ζ

lemma areSignedPermIsomorphicLiteral_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ)
    (N : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ) :
    AreSignedPermIsomorphicLiteral M ζ N η ↔
      ∃ S : Matrix (Fin n) (Fin n) ℤ,
        IsSignedPermMatrix S ∧ N = S * M * Sᵀ ∧ S *ᵥ ζ = ζ := by
  rfl

@[simp, grind =]
lemma areSignedPermIsomorphicLiteral_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {ζ : Fin n → ℤ}
    {N : Matrix (Fin n) (Fin n) ℤ} {η : Fin n → ℤ} :
    AreSignedPermIsomorphicLiteral M ζ N η ↔
      ∃ S : Matrix (Fin n) (Fin n) ℤ,
        IsSignedPermMatrix S ∧ N = S * M * Sᵀ ∧ S *ᵥ ζ = ζ := by
  rfl

private lemma sign_mul_eq_self_of_nonneg {s x : ℤ} (hs : s = 1 ∨ s = -1)
    (hx : 0 ≤ x) (hsx : 0 ≤ s * x) : s * x = x := by
  rcases hs with rfl | rfl
  · simp
  · omega

/-- Two entrywise nonnegative integer matrices are conjugate by a signed permutation matrix if and
only if they are conjugate by an unsigned permutation matrix. -/
theorem exists_permMatrix_conj_of_nonneg {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j) :
    (∃ S : Matrix (Fin n) (Fin n) ℤ, IsSignedPermMatrix S ∧ N = S * M * Sᵀ) ↔
      ∃ σ : Equiv.Perm (Fin n), N = σ.permMatrix ℤ * M * (σ.permMatrix ℤ)ᵀ := by
  refine ⟨fun ⟨S, hS, hconj⟩ ↦ ?_, fun ⟨σ, hconj⟩ ↦ ?_⟩
  · rcases hS with ⟨σ, d, hd, rfl⟩
    refine ⟨σ, ?_⟩
    have hentry : ∀ (D : Fin n → ℤ),
        ∀ i j, (σ.permMatrix ℤ * Matrix.diagonal D * M *
          (σ.permMatrix ℤ * Matrix.diagonal D)ᵀ) i j =
            (D (σ i) * D (σ j)) * M (σ i) (σ j) := by
      intro D i j
      have hrow : ∀ x k, (σ.permMatrix ℤ * Matrix.diagonal D) x k =
          if σ x = k then D (σ x) else 0 := by
        intro x k
        rw [Matrix.mul_diagonal]
        simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq]
        split_ifs with h <;> simp [h]
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply, hrow]
      rw [Finset.sum_eq_single (σ j)]
      · simp only [↓reduceIte, Matrix.mul_apply, hrow]
        rw [Finset.sum_eq_single (σ i)]
        · simp only [↓reduceIte]; ring
        · intro b _ hb; simp [Ne.symm hb]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · intro b _ hb; simp [Ne.symm hb]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    ext i j
    have hNij : N i j = (d (σ i) * d (σ j)) * M (σ i) (σ j) := by
      rw [hconj, hentry d i j]
    have hPij : (σ.permMatrix ℤ * M * (σ.permMatrix ℤ)ᵀ) i j = M (σ i) (σ j) := by
      simpa using hentry 1 i j
    rw [hPij, hNij]
    have hsign : d (σ i) * d (σ j) = 1 ∨ d (σ i) * d (σ j) = -1 := by
      rcases hd (σ i) with hi | hi <;> rcases hd (σ j) with hj | hj <;> simp [hi, hj]
    exact sign_mul_eq_self_of_nonneg hsign (hM (σ i) (σ j)) (hNij ▸ hN i j)
  · exact ⟨σ.permMatrix ℤ, ⟨σ, 1, isSignVector_one, by simp⟩, hconj⟩

/-! ## 2. Bivariate Characteristic Polynomial and `Φ`-Spectrum -/

/-- The bivariate characteristic polynomial `Φ_{M, ζ}(λ, t) = det(λ I - M - t ζ ζᵀ)` of an integer
matrix-vector pair `(M, ζ)`, represented in `Polynomial (Polynomial ℤ)` with outer variable
`λ = X` and inner variable `t = C X`. -/
noncomputable def bivariateCharPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    Polynomial (Polynomial ℤ) :=
  let ι : ℤ →+* Polynomial (Polynomial ℤ) :=
    (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ)).comp
      (Polynomial.C : ℤ →+* Polynomial ℤ)
  ((Polynomial.X : Polynomial (Polynomial ℤ)) •
      (1 : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℤ))) -
    M.map ι -
    Polynomial.C (Polynomial.X : Polynomial ℤ) • (Matrix.vecMulVec ζ ζ).map ι).det

lemma bivariateCharPoly_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    bivariateCharPoly M ζ =
      ((Polynomial.X : Polynomial (Polynomial ℤ)) •
          (1 : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℤ))) -
        M.map ((Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ)).comp
          (Polynomial.C : ℤ →+* Polynomial ℤ)) -
        Polynomial.C (Polynomial.X : Polynomial ℤ) •
          (Matrix.vecMulVec ζ ζ).map
            ((Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ)).comp
              (Polynomial.C : ℤ →+* Polynomial ℤ))).det := by
  rfl

/-- The quadratic form `ζᵀ adj(λ I - M) ζ` in `ℤ[λ]`, appearing as the negative `t`-coefficient
of `bivariateCharPoly M ζ`. -/
noncomputable def adjugateQuadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    Polynomial ℤ :=
  (fun i ↦ Polynomial.C (ζ i)) ⬝ᵥ (M.charmatrix.adjugate *ᵥ fun i ↦ Polynomial.C (ζ i))

lemma adjugateQuadForm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    adjugateQuadForm M ζ =
      (fun i ↦ Polynomial.C (ζ i)) ⬝ᵥ (M.charmatrix.adjugate *ᵥ fun i ↦ Polynomial.C (ζ i)) := by
  rfl

/-- Exact rank-one determinant expansion of `bivariateCharPoly`:
`Φ_{M, ζ}(λ, t) = charpoly M (λ) - t * (ζᵀ adj(λ I - M) ζ)`. -/
theorem bivariateCharPoly_eq_charpoly_sub_adjugate {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    bivariateCharPoly M ζ =
      M.charpoly.map Polynomial.C -
        Polynomial.C (Polynomial.X : Polynomial ℤ) * (adjugateQuadForm M ζ).map Polynomial.C := by
  let D := Polynomial (Polynomial ℤ)
  let K := FractionRing D
  let liftL : Polynomial ℤ →+* D := Polynomial.mapRingHom Polynomial.C
  let ι : ℤ →+* D :=
    (Polynomial.C : Polynomial ℤ →+* D).comp (Polynomial.C : ℤ →+* Polynomial ℤ)
  have hlift_X : liftL Polynomial.X = Polynomial.X := by
    change Polynomial.map Polynomial.C Polynomial.X = Polynomial.X
    exact Polynomial.map_X Polynomial.C
  have hlift_C : ∀ z : ℤ, liftL (Polynomial.C z) = Polynomial.C (Polynomial.C z) := by
    intro z
    change Polynomial.map Polynomial.C (Polynomial.C z) = Polynomial.C (Polynomial.C z)
    exact Polynomial.map_C Polynomial.C
  let A : Matrix (Fin n) (Fin n) D := liftL.mapMatrix M.charmatrix
  have hA_eq : (Polynomial.X : D) • (1 : Matrix (Fin n) (Fin n) D) - M.map ι = A := by
    ext i j : 2
    by_cases hij : i = j
    · subst hij; simp [A, ι, Matrix.charmatrix, hlift_X]
    · simp [A, ι, Matrix.charmatrix, hij]
  let u : Fin n → D := fun i ↦
    -(Polynomial.C (Polynomial.X : Polynomial ℤ)) * Polynomial.C (Polynomial.C (ζ i))
  let v : Fin n → D := fun j ↦ Polynomial.C (Polynomial.C (ζ j))
  have hmat : (Polynomial.X : D) • (1 : Matrix (Fin n) (Fin n) D) - M.map ι -
      Polynomial.C (Polynomial.X : Polynomial ℤ) • (Matrix.vecMulVec ζ ζ).map ι =
        A + Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) v := by
    rw [hA_eq, sub_eq_add_neg]
    congr 1
    ext i j : 2
    simp [u, v, ι, Matrix.vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  have hAdet : A.det = liftL M.charpoly := by
    rw [Matrix.charpoly, RingHom.map_det]
  have hAdet_ne : A.det ≠ 0 := by
    rw [hAdet]
    exact (M.charpoly_monic.map Polynomial.C).ne_zero
  apply IsFractionRing.injective D K
  let φK : D →+* K := algebraMap D K
  have hAK_det : (φK.mapMatrix A).det = φK A.det := (RingHom.map_det φK A).symm
  have hAK_unit : IsUnit (φK.mapMatrix A).det := by
    rw [hAK_det]
    exact IsUnit.mk0 _ fun h0 ↦
      hAdet_ne (IsFractionRing.injective D K (h0.trans (map_zero φK).symm))
  have hlhs : φK (bivariateCharPoly M ζ) =
      (φK.mapMatrix A +
        Matrix.replicateCol (Fin 1) (φK ∘ u) * Matrix.replicateRow (Fin 1) (φK ∘ v)).det := by
    rw [bivariateCharPoly_def, hmat, RingHom.map_det φK]
    congr 1
    ext i j : 2
    simp [Matrix.mul_apply]
  have hdet_lem :=
    Matrix.det_add_replicateCol_mul_replicateRow (ι := Fin 1) hAK_unit (φK ∘ u) (φK ∘ v)
  have hrep : (1 + Matrix.replicateRow (Fin 1) (φK ∘ v) * (φK.mapMatrix A)⁻¹ *
      Matrix.replicateCol (Fin 1) (φK ∘ u)).det =
        1 + (φK ∘ v) ⬝ᵥ ((φK.mapMatrix A)⁻¹ *ᵥ (φK ∘ u)) := by
    have hcol : Matrix.replicateRow (Fin 1) (φK ∘ v) * (φK.mapMatrix A)⁻¹ *
        Matrix.replicateCol (Fin 1) (φK ∘ u) =
          Matrix.replicateRow (Fin 1) (φK ∘ v) *
            Matrix.replicateCol (Fin 1) ((φK.mapMatrix A)⁻¹ *ᵥ (φK ∘ u)) := by
      rw [Matrix.mul_assoc]; rfl
    rw [hcol, Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.replicateRow_mul_replicateCol_apply]
  refine ((hlhs.trans hdet_lem).trans (congr_arg ((φK.mapMatrix A).det * ·) hrep)).trans ?_
  rw [mul_add, mul_one]
  have hadjK : (φK.mapMatrix A).det • (φK.mapMatrix A)⁻¹ = φK.mapMatrix A.adjugate := by
    calc (φK.mapMatrix A).det • (φK.mapMatrix A)⁻¹
        = (φK.mapMatrix A)⁻¹ * ((φK.mapMatrix A).det • 1) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (φK.mapMatrix A)⁻¹ * ((φK.mapMatrix A) * (φK.mapMatrix A).adjugate) := by
            rw [Matrix.mul_adjugate]
      _ = ((φK.mapMatrix A)⁻¹ * (φK.mapMatrix A)) * (φK.mapMatrix A).adjugate := by
            rw [Matrix.mul_assoc]
      _ = φK.mapMatrix A.adjugate := by
            rw [Matrix.nonsing_inv_mul _ hAK_unit, Matrix.one_mul, RingHom.map_adjugate]
  have hdot : (φK.mapMatrix A).det * ((φK ∘ v) ⬝ᵥ ((φK.mapMatrix A)⁻¹ *ᵥ (φK ∘ u))) =
      (φK ∘ v) ⬝ᵥ (φK.mapMatrix A.adjugate *ᵥ (φK ∘ u)) := by
    rw [← hadjK, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hdot, hAK_det]
  have hadj_A : A.adjugate = liftL.mapMatrix M.charmatrix.adjugate :=
    (RingHom.map_adjugate liftL M.charmatrix).symm
  have hrhs_D : A.det + v ⬝ᵥ (A.adjugate *ᵥ u) =
      M.charpoly.map Polynomial.C -
        Polynomial.C (Polynomial.X : Polynomial ℤ) * (adjugateQuadForm M ζ).map Polynomial.C := by
    rw [hAdet, hadj_A]
    have hvu : v ⬝ᵥ (liftL.mapMatrix M.charmatrix.adjugate *ᵥ u) =
        -(Polynomial.C (Polynomial.X : Polynomial ℤ) * liftL (adjugateQuadForm M ζ)) := by
      simp only [adjugateQuadForm, dotProduct, Matrix.mulVec, u, v, RingHom.mapMatrix_apply,
        Matrix.map_apply, map_sum, map_mul, hlift_C]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ∑ j : Fin n, liftL (M.charmatrix.adjugate i j) *
          (-Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.C (Polynomial.C (ζ j))) =
            -Polynomial.C (Polynomial.X : Polynomial ℤ) * ∑ j : Fin n,
              liftL (M.charmatrix.adjugate i j) * Polynomial.C (Polynomial.C (ζ j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hinner]
      ring
    rw [hvu, sub_eq_add_neg]
    rfl
  rw [← hrhs_D, map_add]
  congr 1
  simp [dotProduct, Matrix.mulVec, φK]

/-- Equality of bivariate characteristic polynomials implies equality of univariate characteristic
polynomials (`t = 0` specialization). -/
theorem charpoly_eq_of_bivariateCharPoly_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    {ζ η : Fin n → ℤ} (h : bivariateCharPoly M ζ = bivariateCharPoly N η) :
    M.charpoly = N.charpoly := by
  let evalT0 : Polynomial (Polynomial ℤ) →+* Polynomial ℤ :=
    Polynomial.mapRingHom (Polynomial.evalRingHom 0)
  have hid : (Polynomial.evalRingHom (0 : ℤ)).comp Polynomial.C = RingHom.id ℤ := by ext; simp
  have heval : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ),
      evalT0 (bivariateCharPoly A x) = A.charpoly := by
    intro A x
    rw [bivariateCharPoly_eq_charpoly_sub_adjugate, map_sub, map_mul]
    have h1 : evalT0 (A.charpoly.map Polynomial.C) = A.charpoly := by
      change Polynomial.map (Polynomial.evalRingHom 0) (A.charpoly.map Polynomial.C) = A.charpoly
      rw [Polynomial.map_map, hid, Polynomial.map_id]
    have h2 : evalT0 (Polynomial.C Polynomial.X) = 0 := by
      change Polynomial.map (Polynomial.evalRingHom 0) (Polynomial.C Polynomial.X) = 0
      simp
    rw [h1, h2, zero_mul, sub_zero]
  rw [← heval M ζ, ← heval N η, h]

/-- Equality of bivariate characteristic polynomials implies equality of the adjugate quadratic
forms `ζᵀ adj(λ I - M) ζ = ηᵀ adj(λ I - N) η`. -/
theorem adjugateQuadForm_eq_of_bivariateCharPoly_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    {ζ η : Fin n → ℤ} (h : bivariateCharPoly M ζ = bivariateCharPoly N η) :
    adjugateQuadForm M ζ = adjugateQuadForm N η := by
  have hcp := charpoly_eq_of_bivariateCharPoly_eq h
  let evalT1 : Polynomial (Polynomial ℤ) →+* Polynomial ℤ :=
    Polynomial.mapRingHom (Polynomial.evalRingHom 1)
  have hid : (Polynomial.evalRingHom (1 : ℤ)).comp Polynomial.C = RingHom.id ℤ := by ext; simp
  have hmapC : ∀ p : Polynomial ℤ, evalT1 (p.map Polynomial.C) = p := by
    intro p
    change Polynomial.map (Polynomial.evalRingHom 1) (p.map Polynomial.C) = p
    rw [Polynomial.map_map, hid, Polynomial.map_id]
  have heval : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ),
      A.charpoly - evalT1 (bivariateCharPoly A x) = adjugateQuadForm A x := by
    intro A x
    rw [bivariateCharPoly_eq_charpoly_sub_adjugate, map_sub, map_mul,
      hmapC A.charpoly, hmapC (adjugateQuadForm A x)]
    have h2 : evalT1 (Polynomial.C Polynomial.X) = 1 := by
      change Polynomial.map (Polynomial.evalRingHom 1) (Polynomial.C Polynomial.X) = 1
      simp
    rw [h2, one_mul, sub_sub_cancel]
  rw [← heval M ζ, ← heval N η, hcp, h]

/-- Signed-permutation isomorphic pairs have identical bivariate characteristic polynomials. -/
theorem bivariateCharPoly_eq_of_areSignedPermIsomorphic {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℤ} {ζ η : Fin n → ℤ}
    (h : AreSignedPermIsomorphic M ζ N η) :
    bivariateCharPoly M ζ = bivariateCharPoly N η := by
  rcases h with ⟨S, hS, rfl, rfl⟩
  let ι : ℤ →+* Polynomial (Polynomial ℤ) :=
    (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ)).comp
      (Polynomial.C : ℤ →+* Polynomial ℤ)
  let S' : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℤ)) := S.map ι
  have hSS' : S' * S'ᵀ = 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hS.mul_transpose_self]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hvec : Matrix.vecMulVec (S *ᵥ ζ) (S *ᵥ ζ) = S * Matrix.vecMulVec ζ ζ * Sᵀ := by
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_left_comm, mul_comm]
  have hconj : (Polynomial.X : Polynomial (Polynomial ℤ)) •
        (1 : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℤ))) -
      (S * M * Sᵀ).map ι -
      Polynomial.C (Polynomial.X : Polynomial ℤ) • (Matrix.vecMulVec (S *ᵥ ζ) (S *ᵥ ζ)).map ι =
        S' * ((Polynomial.X : Polynomial (Polynomial ℤ)) •
            (1 : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℤ))) -
          M.map ι -
          Polynomial.C (Polynomial.X : Polynomial ℤ) • (Matrix.vecMulVec ζ ζ).map ι) * S'ᵀ := by
    rw [hvec]
    simp only [Matrix.map_mul, Matrix.transpose_map, S']
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS']
    · simp [Matrix.mul_assoc]
  rw [bivariateCharPoly_def, bivariateCharPoly_def]
  change ((Polynomial.X : Polynomial (Polynomial ℤ)) • 1 - M.map ι -
      Polynomial.C (Polynomial.X : Polynomial ℤ) • (Matrix.vecMulVec ζ ζ).map ι).det =
    ((Polynomial.X : Polynomial (Polynomial ℤ)) • 1 - (S * M * Sᵀ).map ι -
      Polynomial.C (Polynomial.X : Polynomial ℤ) • (Matrix.vecMulVec (S *ᵥ ζ) (S *ᵥ ζ)).map ι).det
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul S' S'ᵀ,
    hSS', Matrix.det_one, one_mul]

/-- A matrix-vector pair `(M, ζ)` is characterized by its `Φ`-spectrum up to signed permutation if
every symmetric integer matrix `N` and integer vector `η` with the same bivariate characteristic
polynomial is signed-permutation isomorphic to `(M, ζ)`. -/
def IsCharacterizedByPhiSpectrum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) : Prop :=
  ∀ (N : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ),
    N.IsSymm → bivariateCharPoly M ζ = bivariateCharPoly N η →
      AreSignedPermIsomorphic M ζ N η

lemma isCharacterizedByPhiSpectrum_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    IsCharacterizedByPhiSpectrum M ζ ↔
      ∀ (N : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ),
        N.IsSymm → bivariateCharPoly M ζ = bivariateCharPoly N η →
          AreSignedPermIsomorphic M ζ N η := by
  rfl

@[simp, grind =]
lemma isCharacterizedByPhiSpectrum_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {ζ : Fin n → ℤ} :
    IsCharacterizedByPhiSpectrum M ζ ↔
      ∀ (N : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ),
        N.IsSymm → bivariateCharPoly M ζ = bivariateCharPoly N η →
          AreSignedPermIsomorphic M ζ N η := by
  rfl

/-- Literal variant of `IsCharacterizedByPhiSpectrum` using `AreSignedPermIsomorphicLiteral`
(`S *ᵥ ζ = ζ`), preserved to formalize the counterexample to the unedited statement. -/
def IsCharacterizedByPhiSpectrumLiteral {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) : Prop :=
  ∀ (N : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ),
    N.IsSymm → bivariateCharPoly M ζ = bivariateCharPoly N η →
      AreSignedPermIsomorphicLiteral M ζ N η

lemma isCharacterizedByPhiSpectrumLiteral_def {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    IsCharacterizedByPhiSpectrumLiteral M ζ ↔
      ∀ (N : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ),
        N.IsSymm → bivariateCharPoly M ζ = bivariateCharPoly N η →
          AreSignedPermIsomorphicLiteral M ζ N η := by
  rfl

@[simp, grind =]
lemma isCharacterizedByPhiSpectrumLiteral_iff {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} {ζ : Fin n → ℤ} :
    IsCharacterizedByPhiSpectrumLiteral M ζ ↔
      ∀ (N : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ),
        N.IsSymm → bivariateCharPoly M ζ = bivariateCharPoly N η →
          AreSignedPermIsomorphicLiteral M ζ N η := by
  rfl

/-! ## 3. Walk Matrix and Square-Free Integers -/

/-- The walk matrix `W = [ζ, M ζ, ..., M^{n-1} ζ]` of a square matrix `M` and vector `ζ` over a
semiring `R`, whose `j`-th column is `(M ^ j) *ᵥ ζ`. -/
def walkMatrix {R : Type*} [Semiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (ζ : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ((M ^ (j : ℕ)) *ᵥ ζ) i

lemma walkMatrix_def {R : Type*} [Semiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (ζ : Fin n → R) :
    walkMatrix M ζ = Matrix.of fun (i j : Fin n) ↦ ((M ^ (j : ℕ)) *ᵥ ζ) i := by
  rfl

@[simp]
lemma walkMatrix_apply {R : Type*} [Semiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (ζ : Fin n → R) (i j : Fin n) :
    walkMatrix M ζ i j = ((M ^ (j : ℕ)) *ᵥ ζ) i := by
  rfl

lemma walkMatrix_col {R : Type*} [Semiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (ζ : Fin n → R) (j : Fin n) :
    (fun i ↦ walkMatrix M ζ i j) = (M ^ (j : ℕ)) *ᵥ ζ := by
  rfl

lemma walkMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (ζ : Fin n → R) :
    (walkMatrix M ζ).map f = walkMatrix (M.map f) (f ∘ ζ) := by
  ext i j
  simp only [Matrix.map_apply, walkMatrix_apply]
  have hpow : (M.map f) ^ (j : ℕ) = (M ^ (j : ℕ)).map f :=
    (RingHom.map_pow f.mapMatrix M (j : ℕ)).symm
  rw [hpow]
  simp [Matrix.mulVec, dotProduct]

/-- An integer `d` is square-free if and only if `p ^ 2` does not divide `d` for every prime
natural number `p`. -/
theorem int_squarefree_iff_forall_prime_not_sq_dvd (d : ℤ) :
    Squarefree d ↔ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ d) := by
  refine ⟨fun hd p hp hdiv ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [sq] at hdiv
    have hu : IsUnit (p : ℤ) := hd (p : ℤ) hdiv
    exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)
  · by_contra hnu
    have hgt : 1 < x.natAbs := by
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_mul, zero_dvd_iff] at hx
        subst hx
        exact h 2 Nat.prime_two (dvd_zero _)
      have h1 : x.natAbs ≠ 1 := fun h1 ↦ hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
      omega
    let p := x.natAbs.minFac
    have hp : p.Prime := Nat.minFac_prime (ne_of_gt hgt)
    have hpdvd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.minFac_dvd x.natAbs)
    exact h p hp (dvd_trans (pow_two (p : ℤ) ▸ mul_dvd_mul hpdvd hpdvd) hx)

end Papers.arxiv_2603_26932
