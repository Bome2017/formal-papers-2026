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

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Normal Sign and Zero-One Matrices

This module defines the core matrix, combinatorial, and probabilistic carriers for studying
normal sign matrices in `{±1}^{n × n}` and normal zero-one matrices in `{0, 1}^{n × n}` under
standard Lean axioms (`arXiv:2607.15294`):

* Matrix normality (`IsNormalMatrix`), sign matrices (`IsSignMatrix`, `signMatrixFinset`,
  `normalSignMatrixFinset`), zero-one matrices (`IsZeroOneMatrix`, `zeroOneMatrixFinset`,
  `normalZeroOneMatrixFinset`), uniform and independent Rademacher matrix measures
  (`uniformSignMatrixMeasure`, `rademacherMatrixMeasure`, `normalSignProb`,
  `uniformZeroOneMatrixMeasure`, `normalZeroOneProb`), and the affine map `M = 2U - J`
  (`allOnesMatrix`, `zeroOneToSign`).
* Strict upper-triangular index pairs (`UpperPair`), symmetric off-diagonal lookup
  (`offDiagLookup`), binary sign characters (`zmod2Sign`), and the binary encoding `(t, x, z)`
  (`signMatrixOfCode`, `typePatternOf`).
* Commuting pairs of symmetric matrices over `𝔽₂` (`commutingSymmPairsFinset`,
  `commutingSymmPairsCount`).

## Source correspondence
* `normal_sign_matrices_arxiv_zero_one.tex`, Sections 1, 2, 4, and 7 (`arXiv:2607.15294`).
-/

public section

namespace Papers.arxiv_2607_15294

open scoped Matrix

/-- Scoped `Fact (Nat.Prime 2)` instance enabling `Field (ZMod 2)` within the paper namespace. -/
scoped instance fact_prime_two : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

private theorem zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Normal, sign, and zero-one matrices -/

/-- A square matrix `M` is normal in the transpose sense if `M * Mᵀ = Mᵀ * M`. -/
def IsNormalMatrix {n R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    (M : Matrix n n R) : Prop :=
  M * Mᵀ = Mᵀ * M

/-- Definitional unfolding of `IsNormalMatrix`. -/
theorem isNormalMatrix_def {n R : Type*} [Fintype n] [Mul R] [AddCommMonoid R] :
    IsNormalMatrix (n := n) (R := R) = fun M ↦ M * Mᵀ = Mᵀ * M := by
  rfl

/-- Characterization of transpose-normality by commutation of `M` and `Mᵀ`. -/
@[simp]
theorem isNormalMatrix_iff {n R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    {M : Matrix n n R} :
    IsNormalMatrix M ↔ M * Mᵀ = Mᵀ * M := by
  rfl

/-- Over a ring with trivial star operation (such as `ℝ` or `ℤ`), transpose-normality
coincides with `IsStarNormal`. -/
theorem isNormalMatrix_iff_isStarNormal {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    [Star R] [TrivialStar R] {M : Matrix n n R} :
    IsNormalMatrix M ↔ IsStarNormal M := by
  have hstar : star M = Mᵀ := by
    ext i j
    simp [Matrix.star_apply]
  constructor
  · intro h
    refine ⟨?_⟩
    rw [hstar]
    exact h.symm
  · intro h
    have hcomm := h.star_comm_self
    rw [hstar] at hcomm
    exact hcomm.symm

/-- Every symmetric matrix is normal. -/
theorem isNormalMatrix_of_isSymm {n R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    {M : Matrix n n R} (h : M.IsSymm) : IsNormalMatrix M := by
  rw [isNormalMatrix_iff, h.eq]

/-- A matrix `M` is a sign matrix if every entry is `1` or `-1`. -/
def IsSignMatrix {n R : Type*} [One R] [Neg R] (M : Matrix n n R) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- Definitional unfolding of `IsSignMatrix`. -/
theorem isSignMatrix_def {n R : Type*} [One R] [Neg R] :
    IsSignMatrix (n := n) (R := R) = fun M ↦ ∀ i j, M i j = 1 ∨ M i j = -1 := by
  rfl

/-- Entrywise characterization of `IsSignMatrix`. -/
@[simp]
theorem isSignMatrix_iff {n R : Type*} [One R] [Neg R] {M : Matrix n n R} :
    IsSignMatrix M ↔ ∀ i j, M i j = 1 ∨ M i j = -1 := by
  rfl

private theorem signMatrix_map_injective (n : ℕ) :
    Function.Injective (fun b : Fin n → Fin n → ZMod 2 ↦
      Matrix.of fun i j ↦ if b i j = 0 then (1 : ℝ) else -1) := by
  intro b₁ b₂ h
  funext i j
  have hij : (if b₁ i j = 0 then (1 : ℝ) else -1) = if b₂ i j = 0 then (1 : ℝ) else -1 :=
    congr_fun₂ h i j
  have h1 : (1 : ℝ) ≠ -1 := by norm_num
  rcases zmod2_cases (b₁ i j) with h₁ | h₁ <;> rcases zmod2_cases (b₂ i j) with h₂ | h₂
  · exact h₁.trans h₂.symm
  · rw [h₁, h₂] at hij
    simp only [↓reduceIte, one_ne_zero] at hij
    exact absurd hij h1
  · rw [h₁, h₂] at hij
    simp only [↓reduceIte, one_ne_zero] at hij
    exact absurd hij.symm h1
  · exact h₁.trans h₂.symm

/-- The finite set of all `n × n` real sign matrices in `{±1}^{n × n}`. -/
noncomputable def signMatrixFinset (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℝ) :=
  (Finset.univ : Finset (Fin n → Fin n → ZMod 2)).map
    ⟨fun b ↦ Matrix.of fun i j ↦ if b i j = 0 then (1 : ℝ) else -1,
      signMatrix_map_injective n⟩

/-- Characterization of `signMatrixFinset` as the image of binary arrays. -/
theorem signMatrixFinset_def (n : ℕ) [DecidableEq (Matrix (Fin n) (Fin n) ℝ)] :
    signMatrixFinset n =
      (Finset.univ : Finset (Fin n → Fin n → ZMod 2)).image
        (fun b ↦ Matrix.of fun i j ↦ if b i j = 0 then (1 : ℝ) else -1) := by
  rw [signMatrixFinset, Finset.map_eq_image]
  rfl

/-- Membership in `signMatrixFinset n` is equivalent to `IsSignMatrix`. -/
@[simp]
theorem mem_signMatrixFinset_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ signMatrixFinset n ↔ IsSignMatrix M := by
  classical
  rw [signMatrixFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨b, -, rfl⟩ i j
    by_cases h : b i j = 0 <;> simp [h]
  · intro hM
    refine ⟨fun i j ↦ if M i j = 1 then 0 else 1, Finset.mem_univ _, ?_⟩
    ext i j
    rcases hM i j with hij | hij
    · simp [hij]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [hij, hne]

/-- There are `2 ^ (n ^ 2)` real `n × n` sign matrices. -/
@[simp]
theorem card_signMatrixFinset (n : ℕ) :
    (signMatrixFinset n).card = 2 ^ (n ^ 2) := by
  rw [signMatrixFinset, Finset.card_map, Finset.card_univ]
  simp [← pow_mul, sq]

/-- The finite set of all normal `n × n` real sign matrices. -/
noncomputable def normalSignMatrixFinset (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℝ) :=
  @Finset.filter _ (fun M ↦ M * Mᵀ = Mᵀ * M) (Classical.decPred _) (signMatrixFinset n)

/-- Unfolding of `normalSignMatrixFinset` as a `Finset.filter`. -/
theorem normalSignMatrixFinset_def (n : ℕ)
    [DecidablePred fun M : Matrix (Fin n) (Fin n) ℝ ↦ M * Mᵀ = Mᵀ * M] :
    normalSignMatrixFinset n = (signMatrixFinset n).filter fun M ↦ M * Mᵀ = Mᵀ * M := by
  ext M
  simp [normalSignMatrixFinset]

/-- Membership in `normalSignMatrixFinset n` characterizes normal sign matrices. -/
@[simp]
theorem mem_normalSignMatrixFinset_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ normalSignMatrixFinset n ↔ IsSignMatrix M ∧ IsNormalMatrix M := by
  simp [normalSignMatrixFinset]

/-- A matrix `U` is a zero-one matrix if every entry is `0` or `1`. -/
def IsZeroOneMatrix {n R : Type*} [Zero R] [One R] (U : Matrix n n R) : Prop :=
  ∀ i j, U i j = 0 ∨ U i j = 1

/-- Definitional unfolding of `IsZeroOneMatrix`. -/
theorem isZeroOneMatrix_def {n R : Type*} [Zero R] [One R] :
    IsZeroOneMatrix (n := n) (R := R) = fun U ↦ ∀ i j, U i j = 0 ∨ U i j = 1 := by
  rfl

/-- Entrywise characterization of `IsZeroOneMatrix`. -/
@[simp]
theorem isZeroOneMatrix_iff {n R : Type*} [Zero R] [One R] {U : Matrix n n R} :
    IsZeroOneMatrix U ↔ ∀ i j, U i j = 0 ∨ U i j = 1 := by
  rfl

private theorem zeroOneMatrix_map_injective (n : ℕ) :
    Function.Injective (fun b : Fin n → Fin n → ZMod 2 ↦
      Matrix.of fun i j ↦ if b i j = 0 then (0 : ℝ) else 1) := by
  intro b₁ b₂ h
  funext i j
  have hij : (if b₁ i j = 0 then (0 : ℝ) else 1) = if b₂ i j = 0 then (0 : ℝ) else 1 :=
    congr_fun₂ h i j
  rcases zmod2_cases (b₁ i j) with h₁ | h₁ <;> rcases zmod2_cases (b₂ i j) with h₂ | h₂ <;>
    simp_all

/-- The finite set of all `n × n` real zero-one matrices in `{0, 1}^{n × n}`. -/
noncomputable def zeroOneMatrixFinset (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℝ) :=
  (Finset.univ : Finset (Fin n → Fin n → ZMod 2)).map
    ⟨fun b ↦ Matrix.of fun i j ↦ if b i j = 0 then (0 : ℝ) else 1,
      zeroOneMatrix_map_injective n⟩

/-- Characterization of `zeroOneMatrixFinset` as the image of binary arrays. -/
theorem zeroOneMatrixFinset_def (n : ℕ) [DecidableEq (Matrix (Fin n) (Fin n) ℝ)] :
    zeroOneMatrixFinset n =
      (Finset.univ : Finset (Fin n → Fin n → ZMod 2)).image
        (fun b ↦ Matrix.of fun i j ↦ if b i j = 0 then (0 : ℝ) else 1) := by
  rw [zeroOneMatrixFinset, Finset.map_eq_image]
  rfl

/-- Membership in `zeroOneMatrixFinset n` is equivalent to `IsZeroOneMatrix`. -/
@[simp]
theorem mem_zeroOneMatrixFinset_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} :
    U ∈ zeroOneMatrixFinset n ↔ IsZeroOneMatrix U := by
  classical
  rw [zeroOneMatrixFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨b, -, rfl⟩ i j
    by_cases h : b i j = 0 <;> simp [h]
  · intro hU
    refine ⟨fun i j ↦ if U i j = 0 then 0 else 1, Finset.mem_univ _, ?_⟩
    ext i j
    rcases hU i j with hij | hij <;> simp [hij]

/-- There are `2 ^ (n ^ 2)` real `n × n` zero-one matrices. -/
@[simp]
theorem card_zeroOneMatrixFinset (n : ℕ) :
    (zeroOneMatrixFinset n).card = 2 ^ (n ^ 2) := by
  rw [zeroOneMatrixFinset, Finset.card_map, Finset.card_univ]
  simp [← pow_mul, sq]

/-- The finite set of all normal `n × n` real zero-one matrices. -/
noncomputable def normalZeroOneMatrixFinset (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℝ) :=
  @Finset.filter _ (fun U ↦ U * Uᵀ = Uᵀ * U) (Classical.decPred _) (zeroOneMatrixFinset n)

/-- Unfolding of `normalZeroOneMatrixFinset` as a `Finset.filter`. -/
theorem normalZeroOneMatrixFinset_def (n : ℕ)
    [DecidablePred fun U : Matrix (Fin n) (Fin n) ℝ ↦ U * Uᵀ = Uᵀ * U] :
    normalZeroOneMatrixFinset n = (zeroOneMatrixFinset n).filter fun U ↦ U * Uᵀ = Uᵀ * U := by
  ext U
  simp [normalZeroOneMatrixFinset]

/-- Membership in `normalZeroOneMatrixFinset n` characterizes normal zero-one matrices. -/
@[simp]
theorem mem_normalZeroOneMatrixFinset_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} :
    U ∈ normalZeroOneMatrixFinset n ↔ IsZeroOneMatrix U ∧ IsNormalMatrix U := by
  simp [normalZeroOneMatrixFinset]

/-! ## Uniform and Rademacher random matrix models -/

/-- The uniform probability measure on `{±1}^{n × n}`. -/
noncomputable def uniformSignMatrixMeasure (n : ℕ) :
    MeasureTheory.Measure (Matrix (Fin n) (Fin n) ℝ) :=
  MeasureTheory.Measure.uniformOfFinset (signMatrixFinset n)

/-- Definitional unfolding of `uniformSignMatrixMeasure`. -/
theorem uniformSignMatrixMeasure_def (n : ℕ) :
    uniformSignMatrixMeasure n = MeasureTheory.Measure.uniformOfFinset (signMatrixFinset n) := by
  rfl

/-- The law of an `n × n` real matrix with independent Rademacher entries. -/
noncomputable def rademacherMatrixMeasure (n : ℕ) :
    MeasureTheory.Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (MeasureTheory.Measure.pi fun _ : Fin n × Fin n ↦
    TauCeti.Probability.rademacherMeasure).map (fun f ↦ Matrix.of fun i j ↦ f (i, j))

/-- Definitional unfolding of `rademacherMatrixMeasure`. -/
theorem rademacherMatrixMeasure_def (n : ℕ) :
    rademacherMatrixMeasure n =
      (MeasureTheory.Measure.pi fun _ : Fin n × Fin n ↦
        TauCeti.Probability.rademacherMeasure).map (fun f ↦ Matrix.of fun i j ↦ f (i, j)) := by
  rfl

/-- The probability that a uniformly random `n × n` sign matrix is normal. -/
noncomputable def normalSignProb (n : ℕ) : ℝ :=
  (uniformSignMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal

/-- Definitional unfolding of `normalSignProb`. -/
theorem normalSignProb_def (n : ℕ) :
    normalSignProb n = (uniformSignMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal := by
  rfl

/-- Exact counting formula for `normalSignProb n`. -/
theorem normalSignProb_eq_card_div (n : ℕ) :
    normalSignProb n = ((normalSignMatrixFinset n).card : ℝ) / (2 : ℝ) ^ (n ^ 2) := by
  rw [normalSignProb_def, uniformSignMatrixMeasure_def,
    MeasureTheory.Measure.uniformOfFinset_apply, card_signMatrixFinset, ENNReal.toReal_div,
    ENNReal.toReal_natCast]
  congr 1
  simp

/-- The uniform probability measure on `{0, 1}^{n × n}`. -/
noncomputable def uniformZeroOneMatrixMeasure (n : ℕ) :
    MeasureTheory.Measure (Matrix (Fin n) (Fin n) ℝ) :=
  MeasureTheory.Measure.uniformOfFinset (zeroOneMatrixFinset n)

/-- Definitional unfolding of `uniformZeroOneMatrixMeasure`. -/
theorem uniformZeroOneMatrixMeasure_def (n : ℕ) :
    uniformZeroOneMatrixMeasure n =
      MeasureTheory.Measure.uniformOfFinset (zeroOneMatrixFinset n) := by
  rfl

/-- The probability that a uniformly random `n × n` zero-one matrix is normal. -/
noncomputable def normalZeroOneProb (n : ℕ) : ℝ :=
  (uniformZeroOneMatrixMeasure n {U | U * Uᵀ = Uᵀ * U}).toReal

/-- Definitional unfolding of `normalZeroOneProb`. -/
theorem normalZeroOneProb_def (n : ℕ) :
    normalZeroOneProb n = (uniformZeroOneMatrixMeasure n {U | U * Uᵀ = Uᵀ * U}).toReal := by
  rfl

/-- Exact counting formula for `normalZeroOneProb n`. -/
theorem normalZeroOneProb_eq_card_div (n : ℕ) :
    normalZeroOneProb n = ((normalZeroOneMatrixFinset n).card : ℝ) / (2 : ℝ) ^ (n ^ 2) := by
  rw [normalZeroOneProb_def, uniformZeroOneMatrixMeasure_def,
    MeasureTheory.Measure.uniformOfFinset_apply, card_zeroOneMatrixFinset, ENNReal.toReal_div,
    ENNReal.toReal_natCast]
  congr 1
  simp

/-- The square matrix whose entries are all `1`. -/
def allOnesMatrix (n : Type*) (R : Type*) [One R] : Matrix n n R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (n : Type*) (R : Type*) [One R] :
    allOnesMatrix n R = Matrix.of fun _ _ ↦ 1 := by
  rfl

/-- Every entry of `allOnesMatrix` is `1`. -/
@[simp]
theorem allOnesMatrix_apply (n : Type*) (R : Type*) [One R] (i j : n) :
    allOnesMatrix n R i j = 1 := by
  rfl

/-- The all-ones matrix is invariant under transpose. -/
@[simp]
theorem transpose_allOnesMatrix (n : Type*) (R : Type*) [One R] :
    (allOnesMatrix n R)ᵀ = allOnesMatrix n R := by
  ext i j
  simp

/-- The affine map `U ↦ 2U - J` sending zero-one matrices to sign matrices. -/
def zeroOneToSign {n R : Type*} [Ring R] (U : Matrix n n R) : Matrix n n R :=
  (2 : R) • U - allOnesMatrix n R

/-- Definitional unfolding of `zeroOneToSign`. -/
theorem zeroOneToSign_def {n R : Type*} [Ring R] (U : Matrix n n R) :
    zeroOneToSign U = (2 : R) • U - allOnesMatrix n R := by
  rfl

/-- Entrywise evaluation of `zeroOneToSign`. -/
@[simp]
theorem zeroOneToSign_apply {n R : Type*} [Ring R] (U : Matrix n n R) (i j : n) :
    zeroOneToSign U i j = 2 * U i j - 1 := by
  simp [zeroOneToSign]

/-! ## Binary type-pattern encoding -/

/-- Strictly ordered index pairs `(i, j)` with `i < j` in `Fin n`. -/
abbrev UpperPair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- The number of strict upper-triangular index pairs in `Fin n` is `n.choose 2`. -/
@[simp]
theorem card_upperPair (n : ℕ) :
    Fintype.card (UpperPair n) = Nat.choose n 2 := by
  rw [← Finset.card_univ]
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = Nat.choose n 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_bij (fun (p : UpperPair n) _ ↦ ({p.1.1, p.1.2} : Finset (Fin n)))
    ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair p.2.ne⟩
  · intro p _ q _ hpq
    ext : 1
    have hp1 : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) := by
      rw [← hpq]; exact Finset.mem_insert_self _ _
    have hp2 : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) := by
      rw [← hpq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    have h1 : p.1.1 = q.1.1 := by
      rcases hp1 with h1 | h1
      · exact h1
      · rcases hp2 with h2 | h2
        · exact absurd (lt_trans (h2 ▸ p.2) (h1 ▸ q.2)) (lt_irrefl _)
        · exact absurd (h1.trans h2.symm) p.2.ne
    have h2 : p.1.2 = q.1.2 := by
      rcases hp2 with h2 | h2
      · exact absurd (h1.trans h2.symm) p.2.ne
      · exact h2
    exact Prod.ext h1 h2
  · intro s hs
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
    rcases hs.2 with ⟨x, y, hxy, rfl⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨⟨(x, y), hlt⟩, Finset.mem_univ _, rfl⟩
    · refine ⟨⟨(y, x), hgt⟩, Finset.mem_univ _, ?_⟩
      exact Finset.pair_comm y x

/-- Symmetric off-diagonal lookup extending a function on `UpperPair n` to `Fin n → Fin n → α`
with zero on the diagonal. -/
def offDiagLookup {n : ℕ} {α : Type*} [Zero α] (f : UpperPair n → α) (a b : Fin n) : α :=
  if hlt : a < b then f ⟨(a, b), hlt⟩ else if hgt : b < a then f ⟨(b, a), hgt⟩ else 0

/-- Definitional unfolding of `offDiagLookup`. -/
theorem offDiagLookup_def {n : ℕ} {α : Type*} [Zero α] (f : UpperPair n → α) (a b : Fin n) :
    offDiagLookup f a b =
      if hlt : a < b then f ⟨(a, b), hlt⟩ else if hgt : b < a then f ⟨(b, a), hgt⟩ else 0 := by
  rfl

/-- Evaluation of `offDiagLookup` when `a < b`. -/
@[simp]
theorem offDiagLookup_of_lt {n : ℕ} {α : Type*} [Zero α] (f : UpperPair n → α)
    {a b : Fin n} (h : a < b) :
    offDiagLookup f a b = f ⟨(a, b), h⟩ := by
  simp [offDiagLookup_def, h]

/-- Evaluation of `offDiagLookup` when `b < a`. -/
@[simp]
theorem offDiagLookup_of_gt {n : ℕ} {α : Type*} [Zero α] (f : UpperPair n → α)
    {a b : Fin n} (h : b < a) :
    offDiagLookup f a b = f ⟨(b, a), h⟩ := by
  have hna : ¬a < b := lt_asymm h
  simp [offDiagLookup_def, hna, h]

/-- Evaluation of `offDiagLookup` on diagonal entries. -/
@[simp]
theorem offDiagLookup_self {n : ℕ} {α : Type*} [Zero α] (f : UpperPair n → α) (a : Fin n) :
    offDiagLookup f a a = 0 := by
  simp [offDiagLookup_def]

/-- Symmetry of `offDiagLookup` in its two index arguments. -/
theorem offDiagLookup_comm {n : ℕ} {α : Type*} [Zero α] (f : UpperPair n → α) (a b : Fin n) :
    offDiagLookup f a b = offDiagLookup f b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [offDiagLookup_of_lt f h, offDiagLookup_of_gt f h]
  · rfl
  · rw [offDiagLookup_of_gt f h, offDiagLookup_of_lt f h]

/-- Evaluating `offDiagLookup` on the coordinates of `p : UpperPair n` recovers `f p`. -/
@[simp]
theorem offDiagLookup_upperPair {n : ℕ} {α : Type*} [Zero α]
    (f : UpperPair n → α) (p : UpperPair n) :
    offDiagLookup f p.1.1 p.1.2 = f p :=
  offDiagLookup_of_lt f p.2

/-- Evaluating `offDiagLookup` on the swapped coordinates of `p : UpperPair n` recovers `f p`. -/
@[simp]
theorem offDiagLookup_upperPair_swap {n : ℕ} {α : Type*} [Zero α]
    (f : UpperPair n → α) (p : UpperPair n) :
    offDiagLookup f p.1.2 p.1.1 = f p :=
  offDiagLookup_of_gt f p.2

/-- `offDiagLookup` maps the zero function to `0`. -/
@[simp]
theorem offDiagLookup_zero {n : ℕ} {α : Type*} [Zero α] (a b : Fin n) :
    offDiagLookup (0 : UpperPair n → α) a b = 0 := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

/-- `offDiagLookup` preserves pointwise addition. -/
theorem offDiagLookup_add {n : ℕ} {α : Type*} [AddZeroClass α]
    (f g : UpperPair n → α) (a b : Fin n) :
    offDiagLookup (f + g) a b = offDiagLookup f a b + offDiagLookup g a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

/-- `offDiagLookup` preserves scalar multiplication. -/
theorem offDiagLookup_smul {n : ℕ} {R α : Type*} [Zero α] [SMulZeroClass R α]
    (c : R) (f : UpperPair n → α) (a b : Fin n) :
    offDiagLookup (c • f) a b = c • offDiagLookup f a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

/-- The binary sign character `(-1)^u` sending `0 : ZMod 2` to `1` and `1 : ZMod 2` to `-1`. -/
def zmod2Sign {R : Type*} [Ring R] (u : ZMod 2) : R :=
  if u = 0 then 1 else -1

/-- Definitional unfolding of `zmod2Sign`. -/
theorem zmod2Sign_def {R : Type*} [Ring R] (u : ZMod 2) :
    zmod2Sign (R := R) u = if u = 0 then 1 else -1 := by
  rfl

/-- `zmod2Sign` maps `0` to `1`. -/
@[simp]
theorem zmod2Sign_zero {R : Type*} [Ring R] :
    zmod2Sign (0 : ZMod 2) = (1 : R) := by
  rfl

/-- `zmod2Sign` maps `1` to `-1`. -/
@[simp]
theorem zmod2Sign_one {R : Type*} [Ring R] :
    zmod2Sign (1 : ZMod 2) = (-1 : R) := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmod2Sign, h1]

/-- `zmod2Sign` converts addition in `ZMod 2` into multiplication in `R`. -/
theorem zmod2Sign_add {R : Type*} [Ring R] (u v : ZMod 2) :
    zmod2Sign (R := R) (u + v) = zmod2Sign u * zmod2Sign v := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]
    simp

/-- `zmod2Sign u` equals `(-1) ^ u.val`. -/
theorem zmod2Sign_eq_pow_val {R : Type*} [Ring R] (u : ZMod 2) :
    zmod2Sign (R := R) u = (-1 : R) ^ u.val := by
  have hval1 : (1 : ZMod 2).val = 1 := by decide
  rcases zmod2_cases u with rfl | rfl
  · simp
  · simp [hval1]

/-- Every value of `zmod2Sign` is `1` or `-1`. -/
theorem zmod2Sign_dichotomy {R : Type*} [Ring R] (u : ZMod 2) :
    zmod2Sign (R := R) u = 1 ∨ zmod2Sign (R := R) u = -1 := by
  rcases zmod2_cases u with rfl | rfl <;> simp

/-- The sign matrix encoded by type pattern `t`, upper signs `x`, and diagonal signs `z`. -/
def signMatrixOfCode {n : ℕ} {R : Type*} [Ring R]
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if h : i < j then zmod2Sign (x ⟨(i, j), h⟩)
    else if h' : j < i then zmod2Sign (x ⟨(j, i), h'⟩ + t ⟨(j, i), h'⟩)
    else zmod2Sign (z i)

/-- Definitional unfolding of `signMatrixOfCode`. -/
theorem signMatrixOfCode_def {n : ℕ} {R : Type*} [Ring R]
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) :
    signMatrixOfCode (R := R) t x z =
      Matrix.of fun i j ↦
        if h : i < j then zmod2Sign (x ⟨(i, j), h⟩)
        else if h' : j < i then zmod2Sign (x ⟨(j, i), h'⟩ + t ⟨(j, i), h'⟩)
        else zmod2Sign (z i) := by
  rfl

/-- Entrywise formula for `signMatrixOfCode`. -/
theorem signMatrixOfCode_apply {n : ℕ} {R : Type*} [Ring R]
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) (i j : Fin n) :
    signMatrixOfCode (R := R) t x z i j =
      if h : i < j then zmod2Sign (x ⟨(i, j), h⟩)
      else if h' : j < i then zmod2Sign (x ⟨(j, i), h'⟩ + t ⟨(j, i), h'⟩)
      else zmod2Sign (z i) := by
  rfl

/-- Upper-triangular entry of `signMatrixOfCode`. -/
@[simp]
theorem signMatrixOfCode_of_lt {n : ℕ} {R : Type*} [Ring R]
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) {i j : Fin n} (h : i < j) :
    signMatrixOfCode (R := R) t x z i j = zmod2Sign (x ⟨(i, j), h⟩) := by
  simp [signMatrixOfCode_apply, h]

/-- Lower-triangular entry of `signMatrixOfCode`. -/
@[simp]
theorem signMatrixOfCode_of_gt {n : ℕ} {R : Type*} [Ring R]
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) {i j : Fin n} (h : j < i) :
    signMatrixOfCode (R := R) t x z i j = zmod2Sign (x ⟨(j, i), h⟩ + t ⟨(j, i), h⟩) := by
  have hni : ¬i < j := lt_asymm h
  simp [signMatrixOfCode_apply, hni, h]

/-- Diagonal entry of `signMatrixOfCode`. -/
@[simp]
theorem signMatrixOfCode_diag {n : ℕ} {R : Type*} [Ring R]
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) (i : Fin n) :
    signMatrixOfCode (R := R) t x z i i = zmod2Sign (z i) := by
  simp [signMatrixOfCode_apply]

/-- Every matrix produced by `signMatrixOfCode` is a sign matrix. -/
theorem isSignMatrix_signMatrixOfCode {n : ℕ} {R : Type*} [Ring R]
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) :
    IsSignMatrix (signMatrixOfCode (R := R) t x z) := by
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [signMatrixOfCode_of_lt t x z h]
    exact zmod2Sign_dichotomy _
  · rw [signMatrixOfCode_diag]
    exact zmod2Sign_dichotomy _
  · rw [signMatrixOfCode_of_gt t x z h]
    exact zmod2Sign_dichotomy _

/-- The binary type pattern of a real matrix `M`, recording whether off-diagonal entries match. -/
noncomputable def typePatternOf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : UpperPair n → ZMod 2 :=
  fun p ↦ @ite _ (M p.1.1 p.1.2 = M p.1.2 p.1.1) (Classical.propDecidable _) 0 1

/-- Unfolding of `typePatternOf`. -/
theorem typePatternOf_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    [∀ p : UpperPair n, Decidable (M p.1.1 p.1.2 = M p.1.2 p.1.1)] :
    typePatternOf M = fun p ↦ if M p.1.1 p.1.2 = M p.1.2 p.1.1 then 0 else 1 := by
  ext p
  simp [typePatternOf]

/-- Evaluation of `typePatternOf` at an upper pair `p`. -/
@[simp]
theorem typePatternOf_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : UpperPair n)
    [Decidable (M p.1.1 p.1.2 = M p.1.2 p.1.1)] :
    typePatternOf M p = if M p.1.1 p.1.2 = M p.1.2 p.1.1 then 0 else 1 := by
  simp [typePatternOf]

/-- Extracting the type pattern of `signMatrixOfCode t x z` over `ℝ` recovers `t`. -/
@[simp]
theorem typePatternOf_signMatrixOfCode {n : ℕ}
    (t x : UpperPair n → ZMod 2) (z : Fin n → ZMod 2) :
    typePatternOf (signMatrixOfCode (R := ℝ) t x z) = t := by
  classical
  ext p
  rw [typePatternOf_apply, signMatrixOfCode_of_lt t x z p.2, signMatrixOfCode_of_gt t x z p.2]
  have h1 : (1 : ℝ) ≠ -1 := by norm_num
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (x p) with hx | hx <;> rcases zmod2_cases (t p) with ht | ht
  · rw [hx, ht]; simp
  · rw [hx, ht]; simp [h1]
  · rw [hx, ht]; simp
  · rw [hx, ht, h11]; simp [h1.symm]

/-! ## Commuting symmetric matrix pairs over `𝔽₂` -/

/-- The finite set of commuting pairs `(X, Y)` of `n × n` symmetric matrices over `𝔽₂`. -/
def commutingSymmPairsFinset (n : ℕ) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
  Finset.univ.filter fun XY ↦ XY.1.IsSymm ∧ XY.2.IsSymm ∧ XY.1 * XY.2 = XY.2 * XY.1

/-- Definitional unfolding of `commutingSymmPairsFinset`. -/
theorem commutingSymmPairsFinset_def (n : ℕ) :
    commutingSymmPairsFinset n =
      Finset.univ.filter fun XY ↦ XY.1.IsSymm ∧ XY.2.IsSymm ∧ XY.1 * XY.2 = XY.2 * XY.1 := by
  rfl

/-- Membership in `commutingSymmPairsFinset n`. -/
@[simp]
theorem mem_commutingSymmPairsFinset_iff {n : ℕ}
    {XY : Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)} :
    XY ∈ commutingSymmPairsFinset n ↔
      XY.1.IsSymm ∧ XY.2.IsSymm ∧ XY.1 * XY.2 = XY.2 * XY.1 := by
  simp [commutingSymmPairsFinset]

/-- The number `C_n` of commuting pairs of `n × n` symmetric matrices over `𝔽₂`. -/
def commutingSymmPairsCount (n : ℕ) : ℕ :=
  (commutingSymmPairsFinset n).card

/-- Definitional unfolding of `commutingSymmPairsCount`. -/
theorem commutingSymmPairsCount_def (n : ℕ) :
    commutingSymmPairsCount n = (commutingSymmPairsFinset n).card := by
  rfl

end Papers.arxiv_2607_15294
