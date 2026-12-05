module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "On wall-crossing coordinates
   in Cerf theory", arXiv:2601.07776v1, https://arxiv.org/abs/2601.07776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVariety.BraidVariety
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Explicit Pinning Matrices and Longest-Element Lifts

This module formalizes positive braid words, the explicit pinning matrices `xᵢ(z)`, `Bᵢ(z)`,
`Pᵢ(z)`, and `sᵢ = Pᵢ(0)` in `SLₙ`, the braid-group homomorphism `σᵢ ↦ Pᵢ(0)`, and the leftmost
Morse differential lifts of `w₀ ∈ Sₙ` (`P_{w₀}(0)` vs. `Example 2.1` and unsigned `W₀`).

## Main definitions

* `Papers.arxiv_2601_07776.PositiveBraidWord`: a positive braid word `β = σ_{i₁} ⋯ σ_{iₗ}` on
  `n` strands (`Fin (n - 1)` indices, 0-indexed).
* `Papers.arxiv_2601_07776.complementaryIndex`: for a crossing index `i : Fin (n - 1)`, the
  complementary index `i* = n - (i.val + 1)`.
* `Papers.arxiv_2601_07776.pinningX`, `pinningB`, `pinningP`, `pinningS`: elementary pinning
  matrices `xᵢ(z)`, `Bᵢ(z)`, `Pᵢ(z)`, and `sᵢ = Pᵢ(0)`, with `SLₙ` lifts `pinningXSL`,
  `pinningBSL`, `pinningPSL`, `pinningSSL`.
* `Papers.arxiv_2601_07776.longestPinningP`, `longestDiffEx21`, `longestUnsigned`: the
  canonical pinning lift `∂₀ = P_{w₀}(0)` with `(P_{w₀}(0))_{w₀(c), c} = (-1)^{n-1-c}`, the
  `Example 2.1` differential `(-1)^c e_{w₀(c)}`, and unsigned `W₀`.

## Main results

* `Papers.arxiv_2601_07776.det_pinningX`, `det_pinningB`, `det_pinningP`,
  `det_longestPinningP`: unit determinant over any commutative ring.
* `Papers.arxiv_2601_07776.pinningSSLHom`: homomorphism `BraidGroup n →* SLₙ(R)` via
  `σᵢ ↦ Pᵢ(0)`.
* `Papers.arxiv_2601_07776.pinningP_mul_pinningB`, `pinningS_mul_pinningX_neg`:
  `Pᵢ(z) Bᵢ(z) = 1` and `sᵢ · xᵢ(-z) = Pᵢ(z)`.
* `Papers.arxiv_2601_07776.longestPinningP_eq_smul_longestDiffEx21`: sign relation
  `P_{w₀}(0) = (-1)^{n-1} · ∂₀^{Ex2.1}`.

## Source correspondence

* Section 2.1 (`1_Coordinates.tex`, Example 2.1, `ex:leftmost_differential`): initial Morse
  complex and leftmost differential `∂₀` (with sign reconciliation against `P_{w₀}(0)`).
* Section 2.2 (`1_Coordinates.tex`, eqs. (2.1)–(2.3), `eq:pinning1`, `eq:B_is_inverseP`):
  pinning matrices `xᵢ(z)`, `Bᵢ(z)`, `Pᵢ(z)`.
* Section 2.3 (`1_Coordinates.tex`, eqs. (2.4)–(2.7)): `sᵢ = Pᵢ(0)` and `sᵢ xᵢ(-z) = Pᵢ(z)`.
-/

public section

namespace Papers.arxiv_2601_07776

open Matrix TauCeti

universe u

/-! ### Positive braid words and complementary strand indices -/

/-- A positive braid word `β = σ_{i₁} ⋯ σ_{iₗ}` on `n` strands, encoded as a list of elementary
generator indices `Fin (n - 1)` (0-indexed; generator `i` corresponds to 1-indexed `σ_{i+1}`). -/
abbrev PositiveBraidWord (n : ℕ) : Type := List (Fin (n - 1))

/-- The evaluation homomorphism sending a positive braid word on `n` strands to its element in
`TauCeti.BraidGroup n`. -/
def toBraidGroup {n : ℕ} (β : PositiveBraidWord n) : BraidGroup n :=
  (β.map BraidGroup.sigma).prod

@[simp]
theorem toBraidGroup_nil (n : ℕ) : toBraidGroup ([] : PositiveBraidWord n) = 1 := by
  simp [toBraidGroup]

@[simp]
theorem toBraidGroup_cons {n : ℕ} (i : Fin (n - 1)) (β : PositiveBraidWord n) :
    toBraidGroup (i :: β) = BraidGroup.sigma i * toBraidGroup β := by
  simp [toBraidGroup]

/-- The lower strand index `i : Fin n` of the `i`-th elementary braid generator `Fin (n - 1)`. -/
@[expose] def lowerStrand {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

/-- The upper strand index `i + 1 : Fin n` of the `i`-th elementary braid generator
`Fin (n - 1)`. -/
@[expose] def upperStrand {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

@[simp]
theorem val_lowerStrand {n : ℕ} (i : Fin (n - 1)) : (lowerStrand i : ℕ) = i.val := by
  rfl

@[simp]
theorem val_upperStrand {n : ℕ} (i : Fin (n - 1)) : (upperStrand i : ℕ) = i.val + 1 := by
  rfl

theorem lowerStrand_lt_upperStrand {n : ℕ} (i : Fin (n - 1)) : lowerStrand i < upperStrand i := by
  simp [Fin.lt_def]

theorem lowerStrand_ne_upperStrand {n : ℕ} (i : Fin (n - 1)) : lowerStrand i ≠ upperStrand i :=
  (lowerStrand_lt_upperStrand i).ne

/-- The complementary strand index `i* = n - (i.val + 1)` in `ℕ`. -/
@[expose] def complementaryIndex {n : ℕ} (i : Fin (n - 1)) : ℕ :=
  n - (i.val + 1)

theorem complementaryIndex_def {n : ℕ} (i : Fin (n - 1)) :
    complementaryIndex i = n - (i.val + 1) := by
  rfl

theorem one_le_complementaryIndex {n : ℕ} (i : Fin (n - 1)) : 1 ≤ complementaryIndex i := by
  have := i.isLt
  rw [complementaryIndex_def]
  omega

theorem complementaryIndex_le {n : ℕ} (i : Fin (n - 1)) : complementaryIndex i ≤ n := by
  rw [complementaryIndex_def]
  omega

theorem complementaryIndex_lt {n : ℕ} (i : Fin (n - 1)) : complementaryIndex i < n := by
  rw [complementaryIndex_def]
  omega

theorem add_complementaryIndex {n : ℕ} (i : Fin (n - 1)) :
    (i.val + 1) + complementaryIndex i = n := by
  have := i.isLt
  rw [complementaryIndex_def]
  omega

/-! ### Explicit pinning matrices `xᵢ(z)`, `Bᵢ(z)`, `Pᵢ(z)`, and `sᵢ` -/

section PinningMatrices

variable (R : Type u) [CommRing R]

/-- The unipotent upper-triangular pinning matrix `xᵢ(z) = I + z E_{i, i+1}` in `Mat_{n × n}(R)`,
whose `(i, i+1)`-entry (0-indexed `(lowerStrand i, upperStrand i)`) is `z`. -/
def pinningX (n : ℕ) (i : Fin (n - 1)) (z : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transvection (lowerStrand i) (upperStrand i) z

/-- The pinning matrix `Bᵢ(z)` in `Mat_{n × n}(R)`, agreeing with the identity outside the
`2 × 2` block at `{i, i+1}`, where it equals `[[z, -1], [1, 0]]`, defined via the canonical
`PaperLib` carrier `BraidVariety.braidGeneratorMatrix`. -/
def pinningB (n : ℕ) (i : Fin (n - 1)) (z : R) : Matrix (Fin n) (Fin n) R :=
  _root_.BraidVariety.braidGeneratorMatrix (R := R) i z

/-- Definitional bridge identifying `pinningB` with `BraidVariety.braidGeneratorMatrix`. -/
theorem pinningB_eq_braidGeneratorMatrix (n : ℕ) (i : Fin (n - 1)) (z : R) :
    pinningB R n i z = _root_.BraidVariety.braidGeneratorMatrix (R := R) i z := by
  rw [pinningB]

/-- The pinning matrix `Pᵢ(z) = Bᵢ(z)⁻¹` in `Mat_{n × n}(R)`, agreeing with the identity outside
the `2 × 2` block at `{i, i+1}`, where it equals `[[0, 1], [-1, z]]`. -/
def pinningP (n : ℕ) (i : Fin (n - 1)) (z : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦
    if r = lowerStrand i ∧ c = lowerStrand i then 0
    else if r = lowerStrand i ∧ c = upperStrand i then 1
    else if r = upperStrand i ∧ c = lowerStrand i then -1
    else if r = upperStrand i ∧ c = upperStrand i then z
    else (1 : Matrix (Fin n) (Fin n) R) r c

/-- The signed simple reflection lift `sᵢ = Pᵢ(0)` in `Mat_{n × n}(R)`, with `2 × 2` block
`[[0, 1], [-1, 0]]` at `{i, i+1}`. -/
def pinningS (n : ℕ) (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  pinningP R n i 0

theorem pinningS_def (n : ℕ) (i : Fin (n - 1)) : pinningS R n i = pinningP R n i 0 := by
  rw [pinningS]

variable {R}

@[simp]
theorem pinningX_apply (n : ℕ) (i : Fin (n - 1)) (z : R) (r c : Fin n) :
    pinningX R n i z r c =
      (1 : Matrix (Fin n) (Fin n) R) r c +
        if r = lowerStrand i ∧ c = upperStrand i then z else 0 := by
  simp only [pinningX, Matrix.transvection, Matrix.add_apply, Matrix.single_apply, eq_comm]

theorem pinningX_isUpperUnitriangular (n : ℕ) (i : Fin (n - 1)) (z : R) :
    (pinningX R n i z).IsUpperUnitriangular := by
  refine (Matrix.isUpperUnitriangular_def _).mpr ⟨fun r c hcr ↦ ?_, fun r ↦ ?_⟩
  · have hlt := lowerStrand_lt_upperStrand i
    have hne1 : r ≠ c := hcr.ne'
    have hne2 : ¬ (r = lowerStrand i ∧ c = upperStrand i) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hlt hcr
    simp [pinningX_apply, hne1, hne2]
  · have hne := lowerStrand_ne_upperStrand i
    have hne2 : ¬ (r = lowerStrand i ∧ r = upperStrand i) := fun ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)
    simp [pinningX_apply, hne2]

@[simp]
theorem det_pinningX (n : ℕ) (i : Fin (n - 1)) (z : R) :
    (pinningX R n i z).det = 1 :=
  (pinningX_isUpperUnitriangular n i z).det_eq_one

@[simp]
theorem pinningB_apply (n : ℕ) (i : Fin (n - 1)) (z : R) (r c : Fin n) :
    pinningB R n i z r c =
      if r = lowerStrand i ∧ c = lowerStrand i then z
      else if r = lowerStrand i ∧ c = upperStrand i then -1
      else if r = upperStrand i ∧ c = lowerStrand i then 1
      else if r = upperStrand i ∧ c = upperStrand i then 0
      else (1 : Matrix (Fin n) (Fin n) R) r c := by
  have hs : BraidGroup.strand i = lowerStrand i := Fin.ext (by simp)
  have hu : BraidGroup.strandSucc i = upperStrand i := Fin.ext (by simp)
  rw [pinningB_eq_braidGeneratorMatrix, _root_.BraidVariety.braidGeneratorMatrix_def,
    Matrix.of_apply, hs, hu, Matrix.one_apply]

@[simp]
theorem pinningP_apply (n : ℕ) (i : Fin (n - 1)) (z : R) (r c : Fin n) :
    pinningP R n i z r c =
      if r = lowerStrand i ∧ c = lowerStrand i then 0
      else if r = lowerStrand i ∧ c = upperStrand i then 1
      else if r = upperStrand i ∧ c = lowerStrand i then -1
      else if r = upperStrand i ∧ c = upperStrand i then z
      else (1 : Matrix (Fin n) (Fin n) R) r c := by
  rw [pinningP]; rfl

/-- Helper for multiplying two matrices supported on the `2 × 2` block `{a, b}` (`a ≠ b`)
and equal to the identity whenever either index lies outside `{a, b}`. -/
private theorem twoBlock_mul_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (A B : Matrix (Fin n) (Fin n) R)
    (hA : ∀ r c, (r ≠ a ∧ r ≠ b) ∨ (c ≠ a ∧ c ≠ b) → A r c = (1 : Matrix (Fin n) (Fin n) R) r c)
    (hB : ∀ r c, (r ≠ a ∧ r ≠ b) ∨ (c ≠ a ∧ c ≠ b) → B r c = (1 : Matrix (Fin n) (Fin n) R) r c)
    (r c : Fin n) :
    (A * B) r c =
      if (r = a ∨ r = b) ∧ (c = a ∨ c = b) then A r a * B a c + A r b * B b c
      else (1 : Matrix (Fin n) (Fin n) R) r c := by
  split_ifs with hrc
  · rw [Matrix.mul_apply, Finset.sum_eq_add a b hab
      (fun k _ hk ↦ by
        rw [hA r k (Or.inr hk), Matrix.one_apply_ne, zero_mul]
        rcases hrc with ⟨rfl | rfl, _⟩
        · exact hk.1.symm
        · exact hk.2.symm)
      (by simp) (by simp)]
  · rw [not_and_or, not_or, not_or] at hrc
    rcases hrc with hr | hc
    · rw [Matrix.mul_apply, Finset.sum_eq_single r
        (fun k _ hkr ↦ by rw [hA r k (Or.inl hr), Matrix.one_apply_ne hkr.symm, zero_mul])
        (by simp), hA r r (Or.inl hr), Matrix.one_apply_eq, one_mul, hB r c (Or.inl hr)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single c
        (fun k _ hkc ↦ by rw [hB k c (Or.inr hc), Matrix.one_apply_ne hkc, mul_zero])
        (by simp), hB c c (Or.inr hc), Matrix.one_apply_eq, mul_one, hA r c (Or.inr hc)]

/-- `Pᵢ(z) * Bᵢ(z) = 1` over any commutative ring. -/
@[simp]
theorem pinningP_mul_pinningB (n : ℕ) (i : Fin (n - 1)) (z : R) :
    pinningP R n i z * pinningB R n i z = 1 := by
  have hlu := lowerStrand_ne_upperStrand i
  ext r c
  rw [twoBlock_mul_apply hlu _ _
    (fun r c h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [pinningP_apply, h1, h2])
    (fun r c h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [pinningB_apply, h1, h2])]
  split_ifs with hrc
  · rcases hrc with ⟨hr | hr, hc | hc⟩ <;> subst hr <;> subst hc <;>
      simp [pinningP_apply, pinningB_apply, hlu, hlu.symm]
  · rfl

/-- `Bᵢ(z) * Pᵢ(z) = 1` over any commutative ring. -/
@[simp]
theorem pinningB_mul_pinningP (n : ℕ) (i : Fin (n - 1)) (z : R) :
    pinningB R n i z * pinningP R n i z = 1 := by
  have hlu := lowerStrand_ne_upperStrand i
  ext r c
  rw [twoBlock_mul_apply hlu _ _
    (fun r c h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [pinningB_apply, h1, h2])
    (fun r c h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [pinningP_apply, h1, h2])]
  split_ifs with hrc
  · rcases hrc with ⟨hr | hr, hc | hc⟩ <;> subst hr <;> subst hc <;>
      simp [pinningP_apply, pinningB_apply, hlu, hlu.symm]
  · rfl

/-- Combined handleslide and crossing relation `sᵢ · xᵢ(-z) = Pᵢ(z)`. -/
theorem pinningS_mul_pinningX_neg (n : ℕ) (i : Fin (n - 1)) (z : R) :
    pinningS R n i * pinningX R n i (-z) = pinningP R n i z := by
  have hlu := lowerStrand_ne_upperStrand i
  ext r c
  rw [pinningS_def, twoBlock_mul_apply hlu _ _
    (fun r c h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [pinningP_apply, h1, h2])
    (fun r c h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp [pinningX_apply, h1]
      · simp [pinningX_apply, h2])]
  split_ifs with hrc
  · rcases hrc with ⟨hr | hr, hc | hc⟩ <;> subst hr <;> subst hc <;>
      simp [pinningP_apply, pinningX_apply, hlu, hlu.symm]
  · rw [not_and_or, not_or, not_or] at hrc
    rcases hrc with ⟨hr1, hr2⟩ | ⟨hc1, hc2⟩
    · simp [pinningP_apply, hr1, hr2]
    · simp [pinningP_apply, hc1, hc2]

/-- `Bᵢ(z)` decomposes as `xᵢ(z) * Bᵢ(0)`, showing `det Bᵢ(z) = 1`. -/
theorem pinningB_eq_mul_pinningX (n : ℕ) (i : Fin (n - 1)) (z : R) :
    pinningB R n i z = pinningX R n i z * pinningB R n i 0 := by
  have hlu := lowerStrand_ne_upperStrand i
  ext r c
  rw [twoBlock_mul_apply hlu _ _
    (fun r c h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp [pinningX_apply, h1]
      · simp [pinningX_apply, h2])
    (fun r c h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [pinningB_apply, h1, h2])]
  split_ifs with hrc
  · rcases hrc with ⟨hr | hr, hc | hc⟩ <;> subst hr <;> subst hc <;>
      simp [pinningB_apply, pinningX_apply, hlu, hlu.symm]
  · rw [not_and_or, not_or, not_or] at hrc
    rcases hrc with ⟨hr1, hr2⟩ | ⟨hc1, hc2⟩
    · simp [pinningB_apply, hr1, hr2]
    · simp [pinningB_apply, hc1, hc2]

@[simp]
theorem det_pinningB (n : ℕ) (i : Fin (n - 1)) (z : R) :
    (pinningB R n i z).det = 1 := by
  rw [pinningB]
  exact _root_.BraidVariety.det_braidGeneratorMatrix i z

theorem det_pinningB_zero (n : ℕ) (i : Fin (n - 1)) :
    (pinningB R n i 0).det = 1 :=
  det_pinningB n i 0

@[simp]
theorem det_pinningP (n : ℕ) (i : Fin (n - 1)) (z : R) :
    (pinningP R n i z).det = 1 := by
  have h := congrArg Matrix.det (pinningP_mul_pinningB (R := R) n i z)
  rw [det_mul, det_pinningB, mul_one, det_one] at h
  exact h

@[simp]
theorem det_pinningS (n : ℕ) (i : Fin (n - 1)) :
    (pinningS R n i).det = 1 :=
  det_pinningP n i 0

variable (R)

/-- `xᵢ(z)` as an element of `SLₙ(R)`. -/
def pinningXSL (n : ℕ) (i : Fin (n - 1)) (z : R) : SpecialLinearGroup (Fin n) R :=
  ⟨pinningX R n i z, det_pinningX n i z⟩

/-- `Bᵢ(z)` as an element of `SLₙ(R)`. -/
def pinningBSL (n : ℕ) (i : Fin (n - 1)) (z : R) : SpecialLinearGroup (Fin n) R :=
  ⟨pinningB R n i z, det_pinningB n i z⟩

/-- `Pᵢ(z)` as an element of `SLₙ(R)`. -/
def pinningPSL (n : ℕ) (i : Fin (n - 1)) (z : R) : SpecialLinearGroup (Fin n) R :=
  ⟨pinningP R n i z, det_pinningP n i z⟩

variable {R}

@[simp]
theorem coe_pinningXSL (n : ℕ) (i : Fin (n - 1)) (z : R) :
    (pinningXSL R n i z : Matrix (Fin n) (Fin n) R) = pinningX R n i z := by
  rw [pinningXSL]

@[simp]
theorem coe_pinningBSL (n : ℕ) (i : Fin (n - 1)) (z : R) :
    (pinningBSL R n i z : Matrix (Fin n) (Fin n) R) = pinningB R n i z := by
  rw [pinningBSL]

@[simp]
theorem coe_pinningPSL (n : ℕ) (i : Fin (n - 1)) (z : R) :
    (pinningPSL R n i z : Matrix (Fin n) (Fin n) R) = pinningP R n i z := by
  rw [pinningPSL]

@[simp]
theorem pinningS_apply (n : ℕ) (i : Fin (n - 1)) (r c : Fin n) :
    pinningS R n i r c =
      if r = lowerStrand i ∧ c = upperStrand i then 1
      else if r = upperStrand i ∧ c = lowerStrand i then -1
      else if r = c ∧ r ≠ lowerStrand i ∧ r ≠ upperStrand i then 1
      else 0 := by
  have hlu := lowerStrand_ne_upperStrand i
  rw [pinningS_def, pinningP_apply]
  by_cases hr1 : r = lowerStrand i
  · subst hr1
    by_cases hc1 : c = lowerStrand i
    · subst hc1; simp [hlu]
    · by_cases hc2 : c = upperStrand i
      · subst hc2; simp [hlu.symm]
      · simp [hc1, Ne.symm hc1, hc2]
  · by_cases hr2 : r = upperStrand i
    · subst hr2
      by_cases hc1 : c = lowerStrand i
      · subst hc1; simp [hlu.symm]
      · by_cases hc2 : c = upperStrand i
        · subst hc2; simp [hlu.symm]
        · simp [hr1, hc1, hc2, Ne.symm hc2]
    · by_cases hrc : r = c
      · subst hrc; simp [hr1, hr2]
      · simp [hr1, hr2, hrc]

theorem pinningS_mul_apply {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin n) (Fin n) R) (r c : Fin n) :
    (pinningS R n i * M) r c =
      if r = lowerStrand i then M (upperStrand i) c
      else if r = upperStrand i then -M (lowerStrand i) c
      else M r c := by
  have hlu := lowerStrand_ne_upperStrand i
  rw [Matrix.mul_apply]
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single (upperStrand i)]
    · simp [h1]
    · intro k _ hk; simp [h1, hk, hlu]
    · simp
  · rw [Finset.sum_eq_single (lowerStrand i)]
    · simp [h2, hlu.symm]
    · intro k _ hk; simp [h2, hk, hlu.symm]
    · simp
  · rw [Finset.sum_eq_single r]
    · simp [h1, h2]
    · intro k _ hk; simp [h1, h2, hk.symm]
    · simp

theorem mul_pinningS_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin (n - 1)) (r c : Fin n) :
    (M * pinningS R n i) r c =
      if c = lowerStrand i then -M r (upperStrand i)
      else if c = upperStrand i then M r (lowerStrand i)
      else M r c := by
  have hlu := lowerStrand_ne_upperStrand i
  rw [Matrix.mul_apply]
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single (upperStrand i)]
    · simp [h1, hlu.symm]
    · intro k _ hk; simp [h1, hk, hlu]
    · simp
  · rw [Finset.sum_eq_single (lowerStrand i)]
    · simp [h2]
    · intro k _ hk; simp [h2, hk, hlu.symm]
    · simp
  · rw [Finset.sum_eq_single c]
    · simp [h1, h2]
    · intro k _ hk; simp [h1, h2, hk]
    · simp

theorem pinningS_mul_pinningS_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    pinningS R n i * pinningS R n j = pinningS R n j * pinningS R n i := by
  have h1 : lowerStrand i ≠ lowerStrand j := by
    simp only [ne_eq, Fin.ext_iff, val_lowerStrand]; omega
  have h2 : lowerStrand i ≠ upperStrand j := by
    simp only [ne_eq, Fin.ext_iff, val_lowerStrand, val_upperStrand]; omega
  have h3 : upperStrand i ≠ lowerStrand j := by
    simp only [ne_eq, Fin.ext_iff, val_lowerStrand, val_upperStrand]; omega
  have h4 : upperStrand i ≠ upperStrand j := by
    simp only [ne_eq, Fin.ext_iff, val_upperStrand]; omega
  have hi := lowerStrand_ne_upperStrand i
  have hj := lowerStrand_ne_upperStrand j
  ext r c
  rw [pinningS_mul_apply, pinningS_mul_apply]
  by_cases r1 : r = lowerStrand i
  · subst r1
    by_cases hc : c = upperStrand i
    · subst hc; simp [h1, h2, h3, h4]
    · simp [h1, h2, h3, h4, hi, hc, Ne.symm hc]
  · by_cases r2 : r = upperStrand i
    · subst r2
      by_cases hc : c = lowerStrand i
      · subst hc; simp [h1, h2, h3, h4, hi.symm]
      · simp [h1, h2, h3, h4, hi.symm, hc, Ne.symm hc]
    · by_cases r3 : r = lowerStrand j
      · subst r3
        by_cases hc : c = upperStrand j
        · subst hc; simp [h1.symm, h2.symm, h3.symm, h4.symm]
        · simp [h1.symm, h2.symm, h3.symm, h4.symm, hj, hc, Ne.symm hc]
      · by_cases r4 : r = upperStrand j
        · subst r4
          by_cases hc : c = lowerStrand j
          · subst hc; simp [h1.symm, h2.symm, h3.symm, h4.symm, hj.symm]
          · simp [h1.symm, h2.symm, h3.symm, h4.symm, hj.symm, hc, Ne.symm hc]
        · by_cases hrc : r = c
          · subst hrc; simp [r1, r2, r3, r4]
          · simp [r1, r2, r3, r4, hrc]

private theorem pinningS_braid_aux {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 1 = j.val) :
    pinningS R n i * pinningS R n j * pinningS R n i =
      pinningS R n j * pinningS R n i * pinningS R n j := by
  have huj : upperStrand i = lowerStrand j := by
    ext; simp [hij]
  have ha : lowerStrand i ≠ lowerStrand j := by
    rw [← huj]; exact lowerStrand_ne_upperStrand i
  have hb : lowerStrand i ≠ upperStrand j := by
    simp only [ne_eq, Fin.ext_iff, val_lowerStrand, val_upperStrand]; omega
  have hc' : lowerStrand j ≠ upperStrand j := lowerStrand_ne_upperStrand j
  ext r c
  simp only [Matrix.mul_assoc, pinningS_mul_apply]
  by_cases hr1 : r = lowerStrand i
  · subst hr1
    by_cases hc1 : c = upperStrand j
    · subst hc1; simp [huj, ha, hb, hb.symm, hc'.symm]
    · by_cases hc2 : c = lowerStrand j
      · subst hc2; simp [huj, ha, hb, hb.symm, hc', hc'.symm]
      · simp [huj, ha, hb, hb.symm, hc', hc'.symm, hc1, Ne.symm hc1, hc2]
  · by_cases hr2 : r = lowerStrand j
    · subst hr2
      by_cases hc1 : c = lowerStrand j
      · subst hc1; simp [huj, ha, ha.symm, hb, hb.symm, hc', hc'.symm]
      · simp [huj, ha, ha.symm, hb, hb.symm, hc'.symm, hc1]
    · by_cases hr3 : r = upperStrand j
      · subst hr3
        by_cases hc1 : c = lowerStrand i
        · subst hc1; simp [huj, ha, ha.symm, hb, hb.symm, hc'.symm]
        · simp [huj, ha, ha.symm, hb, hb.symm, hc'.symm, hc1, Ne.symm hc1]
      · by_cases hrc : r = c
        · subst hrc; simp [huj, hr1, hr2, hr3]
        · simp [huj, hr1, hr2, hr3, hrc]

theorem pinningS_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    pinningS R n i * pinningS R n j * pinningS R n i =
      pinningS R n j * pinningS R n i * pinningS R n j := by
  rcases h with hij | hji
  · exact pinningS_braid_aux hij
  · exact (pinningS_braid_aux hji).symm

variable (R) in
/-- `sᵢ = Pᵢ(0)` as an element of `SLₙ(R)`. -/
def pinningSSL (n : ℕ) (i : Fin (n - 1)) : SpecialLinearGroup (Fin n) R :=
  ⟨pinningS R n i, det_pinningS n i⟩

variable (R) in
/-- Group homomorphism `BraidGroup n →* SLₙ(R)` sending `σᵢ ↦ Pᵢ(0)` (so `P_{w₀}(0)` is
well-defined independently of the reduced word for `w₀`). -/
noncomputable def pinningSSLHom (n : ℕ) : BraidGroup n →* SpecialLinearGroup (Fin n) R :=
  BraidGroup.lift (fun i ↦ pinningSSL R n i)
    (fun h ↦ Subtype.ext (pinningS_mul_pinningS_comm h))
    (fun h ↦ Subtype.ext (pinningS_braid h))

@[simp]
theorem pinningSSLHom_sigma (n : ℕ) (i : Fin (n - 1)) :
    pinningSSLHom R n (BraidGroup.sigma i) = pinningSSL R n i :=
  BraidGroup.lift_sigma _ _ _ i

end PinningMatrices

/-! ### Leftmost Morse differential `∂₀ = P_{w₀}(0)`, `Example 2.1`, and unsigned `W₀` -/

section LongestElement

variable (R : Type u) [CommRing R]

/-- The unsigned permutation matrix `W₀` of the longest element `w₀ = Fin.revPerm` in `Sₙ`,
with `(W₀)_{r, c} = 1` if `r = Fin.rev c` and `0` otherwise. -/
def longestUnsigned (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if r = Fin.rev c then 1 else 0

/-- The canonical pinning lift `P_{w₀}(0)` of `w₀` in `SLₙ(R)` (`1_Coordinates.tex`, eq. (2.7)),
sending `e_c` to `(-1)^{n-1-c} e_{w₀(c)}`. -/
def longestPinningP (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if r = Fin.rev c then (-1 : R) ^ (n - 1 - c.val) else 0

/-- The leftmost Morse differential `∂₀^{Ex2.1}` written literally in `Example 2.1`
(`1_Coordinates.tex:11`), sending `e_c` (1-indexed `c + 1`) to `(-1)^c e_{w₀(c)}`. It equals
`(-1)^{n-1} · P_{w₀}(0)` (they agree for odd `n` and differ by `-1` for even `n`). -/
def longestDiffEx21 (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if r = Fin.rev c then (-1 : R) ^ c.val else 0

variable {R}

@[simp]
theorem longestUnsigned_apply (n : ℕ) (r c : Fin n) :
    longestUnsigned R n r c = if r = Fin.rev c then 1 else 0 := by
  rw [longestUnsigned]; rfl

@[simp]
theorem longestPinningP_apply (n : ℕ) (r c : Fin n) :
    longestPinningP R n r c = if r = Fin.rev c then (-1 : R) ^ (n - 1 - c.val) else 0 := by
  rw [longestPinningP]; rfl

@[simp]
theorem longestDiffEx21_apply (n : ℕ) (r c : Fin n) :
    longestDiffEx21 R n r c = if r = Fin.rev c then (-1 : R) ^ c.val else 0 := by
  rw [longestDiffEx21]; rfl

theorem longestPinningP_eq_smul_longestDiffEx21 (n : ℕ) :
    longestPinningP R n = (-1 : R) ^ (n - 1) • longestDiffEx21 R n := by
  ext r c
  simp only [longestPinningP_apply, Matrix.smul_apply, smul_eq_mul, longestDiffEx21_apply]
  split_ifs with h
  · have hsum : (n - 1 - c.val) + c.val = n - 1 := Nat.sub_add_cancel (by omega)
    rw [← hsum, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · simp

theorem longestUnsigned_eq_permMatrix (n : ℕ) :
    longestUnsigned R n = (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix R := by
  ext r c
  simp only [longestUnsigned_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply]
  congr 1
  exact propext ⟨fun h ↦ by simp [h], fun h ↦ by
    simp only [Option.mem_def, Option.some.injEq, Fin.revPerm_apply] at h
    rw [← h, Fin.rev_rev]⟩

theorem longestPinningP_eq_mul_diagonal (n : ℕ) :
    longestPinningP R n =
      longestUnsigned R n * Matrix.diagonal fun c : Fin n ↦ (-1 : R) ^ (n - 1 - c.val) := by
  ext r c
  simp [Matrix.mul_diagonal]

theorem longestDiffEx21_eq_mul_diagonal (n : ℕ) :
    longestDiffEx21 R n =
      longestUnsigned R n * Matrix.diagonal fun c : Fin n ↦ (-1 : R) ^ c.val := by
  ext r c
  simp [Matrix.mul_diagonal]

theorem mul_longestUnsigned_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (r : Fin m)
    (c : Fin n) : (M * longestUnsigned R n) r c = M r (Fin.rev c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev c)]
  · simp
  · intro k _ hk
    simp [longestUnsigned_apply, hk]
  · simp

theorem mul_longestPinningP_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (r : Fin m)
    (c : Fin n) :
    (M * longestPinningP R n) r c = (-1 : R) ^ (n - 1 - c.val) * M r (Fin.rev c) := by
  rw [longestPinningP_eq_mul_diagonal, ← Matrix.mul_assoc, Matrix.mul_diagonal,
    mul_longestUnsigned_apply, mul_comm]

theorem mul_longestDiffEx21_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (r : Fin m)
    (c : Fin n) : (M * longestDiffEx21 R n) r c = (-1 : R) ^ c.val * M r (Fin.rev c) := by
  rw [longestDiffEx21_eq_mul_diagonal, ← Matrix.mul_assoc, Matrix.mul_diagonal,
    mul_longestUnsigned_apply, mul_comm]

@[simp]
theorem longestUnsigned_mul_longestUnsigned (n : ℕ) :
    longestUnsigned R n * longestUnsigned R n = 1 := by
  ext r c
  simp [mul_longestUnsigned_apply, Matrix.one_apply]

@[simp]
theorem det_longestUnsigned (n : ℕ) :
    (longestUnsigned R n).det = (-1 : R) ^ n.choose 2 := by
  rw [longestUnsigned_eq_permMatrix, Matrix.det_permutation, Fin.sign_revPerm]
  simp

@[simp]
theorem det_longestPinningP (n : ℕ) :
    (longestPinningP R n).det = 1 := by
  rw [longestPinningP_eq_mul_diagonal, det_mul, det_longestUnsigned, Matrix.det_diagonal]
  have hsum : (∑ c : Fin n, (n - 1 - c.val)) = n.choose 2 := by
    have hbij : (∑ c : Fin n, (n - 1 - c.val)) = ∑ c : Fin n, c.val := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun c ↦ ?_
      have hc := c.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hbij, Fin.sum_univ_eq_sum_range (fun i ↦ i) n, Finset.sum_range_id, Nat.choose_two_right]
  rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_add, ← two_mul, pow_mul]
  norm_num

@[simp]
theorem det_longestDiffEx21 (n : ℕ) :
    (longestDiffEx21 R n).det = 1 := by
  rw [longestDiffEx21_eq_mul_diagonal, det_mul, det_longestUnsigned, Matrix.det_diagonal]
  have hsum : (∑ c : Fin n, c.val) = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, Finset.sum_range_id, Nat.choose_two_right]
  rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_add, ← two_mul, pow_mul]
  norm_num

variable (R) in
/-- `P_{w₀}(0)` as an element of `SLₙ(R)`. -/
def longestPinningPSL (n : ℕ) : SpecialLinearGroup (Fin n) R :=
  ⟨longestPinningP R n, det_longestPinningP n⟩

@[simp]
theorem coe_longestPinningPSL (n : ℕ) :
    (longestPinningPSL R n : Matrix (Fin n) (Fin n) R) = longestPinningP R n := by
  rw [longestPinningPSL]

end LongestElement

end Papers.arxiv_2601_07776
