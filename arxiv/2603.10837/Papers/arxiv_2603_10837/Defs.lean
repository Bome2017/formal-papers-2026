module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliann Geraci, Alexander B. Kunin,
   Alexandra Seceleanu, "Adjoints of Morphisms of Neural Codes", arXiv:2603.10837,
   https://arxiv.org/abs/2603.10837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Core Definitions for Combinatorial Neural Codes and Morphisms

Core types and definitions for combinatorial neural codes, binary vectors over `BoolSemifield`,
neural ideals and neural rings via `MvPolynomial.vanishingIdeal`, canonical forms, trunks, roots,
code morphisms, completions, canonical adjoints, Boolean matrix factorizations, and neuron
triviality/redundancy/deletion, formalized in Lean with standard Lean axioms.

## Main declarations

* `boolVecOrderIsoFinset`, `vecSupportEquiv`, `vecProd`, `NeuralCode`, `matrixCode`,
  `RepresentsCode`, `f2MatrixRepresentsCode`, `boolSemifield_zero_ne_one`,
  `boolSemifield_compl_def`: Boolean semiring helpers on `BoolSemifield`,
  binary vectors, combinatorial codes, and binary matrix representations.
* `pseudoMonomial`, `separator`, `codeVecSet`, `vanishingIdeal`, `zeroLocusCode`,
  `canonicalForm`, `NeuralRing`, `coordFunc`: pseudomonomials, separators, vanishing ideals via
  `MvPolynomial.vanishingIdeal`, canonical forms, and neural rings.
* `trunk`, `simpleTrunk`, `IsTrunk`, `trunkGens`, `codeRoot`, `relRoot`, `neuronRoot`:
  trunks, generators, roots, and rooted/free predicates.
* `CodeMorphism`, `CodeIso`, `CodesIso`, `CodeLE`, `nonemptyTrunks`, `trunkNum`, `defect`:
  morphisms of codes, isomorphisms, the preorder on codes, trunk counts, and defect.
* `IsIntersectionComplete`, `IsUnionComplete`, `intersectionCompletion`, `unionCompletion`,
  `canonicalAdjoint`, `IsBMF`, `IsFactor`: completions, canonical adjoints, and BMFs.
* `IsTrivialNeuron`, `IsRedundantTo`, `IsRedundantNeuron`, `IsSimplyRedundantNeuron`, `IsReduced`,
  `deleteNeuron`, `deleteNeuronMorphism`: triviality, redundancy, and neuron deletion.

## Source correspondence

Corresponds to the definitions in Sections 2, 3, 4.1, 5.2, and 5.4 of `arXiv:2603.10837v1`.
-/

namespace Papers.arxiv_2603_10837

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Boolean semiring helpers and binary vectors -/

@[expose] public section

/-- A combinatorial neural code on `n` neurons is a finite collection of subsets of `Fin n`. -/
abbrev NeuralCode (n : ℕ) := Finset (Finset (Fin n))

/-- Scoped Boolean complement on `BoolSemifield`. -/
scoped instance instComplBoolSemifield : Compl BoolSemifield := ⟨fun a ↦ ⟨!a.val⟩⟩

end

public section

open scoped Papers.arxiv_2603_10837

theorem boolSemifield_zero_ne_one : (0 : BoolSemifield) ≠ 1 := by decide

theorem boolSemifield_compl_def (a : BoolSemifield) : aᶜ = ⟨!a.val⟩ := rfl

@[scoped simp] theorem boolSemifield_compl_zero : (0 : BoolSemifield)ᶜ = 1 := rfl

@[scoped simp] theorem boolSemifield_compl_one : (1 : BoolSemifield)ᶜ = 0 := rfl

@[scoped simp] theorem boolSemifield_compl_eq_one_iff (a : BoolSemifield) :
    aᶜ = 1 ↔ a = 0 := by rcases a with ⟨_ | _⟩ <;> decide

@[scoped simp] theorem boolSemifield_compl_eq_zero_iff (a : BoolSemifield) :
    aᶜ = 0 ↔ a = 1 := by rcases a with ⟨_ | _⟩ <;> decide

@[scoped simp] theorem boolSemifield_le_iff_toBool (a b : BoolSemifield) :
    a ≤ b ↔ (a.val = true → b.val = true) := Bool.le_iff_imp

@[scoped simp] theorem boolSemifield_val_eq_true_iff (a : BoolSemifield) :
    a.val = true ↔ a = 1 := by rcases a with ⟨_ | _⟩ <;> decide

@[scoped simp] theorem boolSemifield_val_eq_false_iff (a : BoolSemifield) :
    a.val = false ↔ a = 0 := by rcases a with ⟨_ | _⟩ <;> decide

@[scoped simp] theorem boolSemifield_add_eq_one_iff (a b : BoolSemifield) :
    a + b = 1 ↔ a = 1 ∨ b = 1 := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide

@[scoped simp] theorem boolSemifield_mul_eq_one_iff (a b : BoolSemifield) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide

@[scoped simp] theorem boolSemifield_add_eq_zero_iff (a b : BoolSemifield) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide

@[scoped simp] theorem boolSemifield_mul_eq_zero_iff (a b : BoolSemifield) :
    a * b = 0 ↔ a = 0 ∨ b = 0 := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide

@[scoped simp] theorem boolSemifield_sum_eq_one_iff {ι : Type*} {s : Finset ι}
    {f : ι → BoolSemifield} : (∑ i ∈ s, f i) = 1 ↔ ∃ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

@[scoped simp] theorem boolSemifield_prod_eq_one_iff {ι : Type*} {s : Finset ι}
    {f : ι → BoolSemifield} : (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.prod_insert hx, ih]

/-- Support of a Boolean vector `x : Fin n → BoolSemifield`. -/
def boolVecSupport {n : ℕ} (x : Fin n → BoolSemifield) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ x i = 1)

/-- Characteristic Boolean vector of a subset `σ ⊆ Fin n`. -/
def codewordBoolVec {n : ℕ} (σ : Finset (Fin n)) : Fin n → BoolSemifield :=
  fun i ↦ if i ∈ σ then 1 else 0

theorem boolVecSupport_def {n : ℕ} (x : Fin n → BoolSemifield) :
    boolVecSupport x = Finset.univ.filter (fun i ↦ x i = 1) := by rw [boolVecSupport]

@[simp] theorem mem_boolVecSupport_iff {n : ℕ} (x : Fin n → BoolSemifield) (i : Fin n) :
    i ∈ boolVecSupport x ↔ x i = 1 := by simp [boolVecSupport]

@[simp] theorem codewordBoolVec_apply {n : ℕ} (σ : Finset (Fin n)) (i : Fin n) :
    codewordBoolVec σ i = if i ∈ σ then 1 else 0 := by rw [codewordBoolVec]

@[simp] theorem boolVecSupport_codewordBoolVec {n : ℕ} (σ : Finset (Fin n)) :
    boolVecSupport (codewordBoolVec σ) = σ := by ext i; simp

@[simp] theorem codewordBoolVec_boolVecSupport {n : ℕ} (x : Fin n → BoolSemifield) :
    codewordBoolVec (boolVecSupport x) = x := by
  ext i; rcases BoolSemifield.eq_zero_or_eq_one (x i) with h | h <;> simp [h]

theorem boolVec_le_iff_support_subset {n : ℕ} {x y : Fin n → BoolSemifield} :
    x ≤ y ↔ boolVecSupport x ⊆ boolVecSupport y := by
  simp only [Pi.le_def, boolSemifield_le_iff_toBool, boolSemifield_val_eq_true_iff,
    Finset.subset_iff, mem_boolVecSupport_iff]

/-- Order isomorphism between `Fin n → BoolSemifield` and `Finset (Fin n)`. -/
def boolVecOrderIsoFinset (n : ℕ) : (Fin n → BoolSemifield) ≃o Finset (Fin n) :=
  ⟨⟨boolVecSupport, codewordBoolVec, codewordBoolVec_boolVecSupport,
    boolVecSupport_codewordBoolVec⟩, boolVec_le_iff_support_subset.symm⟩

@[simp] theorem boolVecOrderIsoFinset_apply {n : ℕ} (x : Fin n → BoolSemifield) :
    boolVecOrderIsoFinset n x = boolVecSupport x := by rw [boolVecOrderIsoFinset]; rfl

@[simp] theorem boolVecOrderIsoFinset_symm_apply {n : ℕ} (σ : Finset (Fin n)) :
    (boolVecOrderIsoFinset n).symm σ = codewordBoolVec σ := by rw [boolVecOrderIsoFinset]; rfl

/-- Support of an `F₂`-valued binary vector `c : Fin n → ZMod 2`. -/
def vecSupport {n : ℕ} (c : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ c i = 1)

/-- Characteristic `F₂`-valued binary vector of a subset `σ ⊆ Fin n`. -/
def codewordVec {n : ℕ} (σ : Finset (Fin n)) : Fin n → ZMod 2 := fun i ↦ if i ∈ σ then 1 else 0

@[simp] theorem mem_vecSupport_iff {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) :
    i ∈ vecSupport c ↔ c i = 1 := by simp [vecSupport]

@[simp] theorem codewordVec_apply {n : ℕ} (σ : Finset (Fin n)) (i : Fin n) :
    codewordVec σ i = if i ∈ σ then 1 else 0 := by rw [codewordVec]

@[simp] theorem vecSupport_codewordVec {n : ℕ} (σ : Finset (Fin n)) :
    vecSupport (codewordVec σ) = σ := by ext i; simp

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem codewordVec_vecSupport {n : ℕ} (c : Fin n → ZMod 2) :
    codewordVec (vecSupport c) = c := by
  ext i; rcases zmod2_eq_zero_or_one (c i) with h | h <;> simp [h]

/-- Equivalence between `Fin n → ZMod 2` and `Finset (Fin n)`. -/
def vecSupportEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) :=
  ⟨vecSupport, codewordVec, codewordVec_vecSupport, vecSupport_codewordVec⟩

@[simp] theorem vecSupportEquiv_apply {n : ℕ} (c : Fin n → ZMod 2) :
    vecSupportEquiv n c = vecSupport c := by rw [vecSupportEquiv]; rfl

@[simp] theorem vecSupportEquiv_symm_apply {n : ℕ} (σ : Finset (Fin n)) :
    (vecSupportEquiv n).symm σ = codewordVec σ := by rw [vecSupportEquiv]; rfl

/-- Monomial product `c^σ = ∏ i ∈ σ, c i` indexed by a subset `σ ⊆ Fin n`. -/
def vecProd {R : Type*} [CommMonoid R] {n : ℕ} (c : Fin n → R) (σ : Finset (Fin n)) : R :=
  ∏ i ∈ σ, c i

theorem vecProd_def {R : Type*} [CommMonoid R] {n : ℕ} (c : Fin n → R) (σ : Finset (Fin n)) :
    vecProd c σ = ∏ i ∈ σ, c i := by rw [vecProd]

@[simp] theorem vecProd_codewordBoolVec_eq_one_iff {n : ℕ} (c σ : Finset (Fin n)) :
    vecProd (codewordBoolVec c) σ = 1 ↔ σ ⊆ c := by simp [vecProd, Finset.subset_iff]

@[simp] theorem vecProd_codewordVec {n : ℕ} (c σ : Finset (Fin n)) :
    vecProd (codewordVec c) σ = if σ ⊆ c then 1 else 0 := by
  classical
  induction σ using Finset.induction_on with
  | empty => simp [vecProd]
  | @insert x s hx ih =>
    rw [vecProd, Finset.prod_insert hx, ← vecProd, ih, codewordVec_apply]
    by_cases hxc : x ∈ c <;> by_cases hsc : s ⊆ c <;> simp [hxc, hsc, Finset.insert_subset_iff]

/-- The code represented by the rows of a `BoolSemifield` matrix. -/
def matrixCode {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) : NeuralCode n :=
  Finset.univ.image (fun i ↦ boolVecSupport (M i))

theorem matrixCode_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) :
    matrixCode M = Finset.univ.image (fun i ↦ boolVecSupport (M i)) := by rw [matrixCode]

@[simp] theorem mem_matrixCode_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) BoolSemifield}
    {c : Finset (Fin n)} : c ∈ matrixCode M ↔ ∃ row : Fin m, boolVecSupport (M row) = c := by
  simp [matrixCode]

/-- A `BoolSemifield` matrix `M` represents `C` if `C` is the set of supports of its rows. -/
def RepresentsCode {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) (C : NeuralCode n) :
    Prop := matrixCode M = C

theorem representsCode_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) (C : NeuralCode n) :
    RepresentsCode M C = (matrixCode M = C) := by rw [RepresentsCode]

theorem representsCode_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) BoolSemifield} {C : NeuralCode n} :
    RepresentsCode M C ↔ matrixCode M = C := by rw [RepresentsCode]

/-- A `ZMod 2` matrix `M` represents `C` if `C` is the set of supports of its rows. -/
def f2MatrixRepresentsCode {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : NeuralCode n) : Prop := Finset.univ.image (fun i ↦ vecSupport (M i)) = C

theorem f2MatrixRepresentsCode_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {C : NeuralCode n} :
    f2MatrixRepresentsCode M C ↔ Finset.univ.image (fun i ↦ vecSupport (M i)) = C := by
  rw [f2MatrixRepresentsCode]

theorem mem_code_iff_exists_row {m n : ℕ} {M : Matrix (Fin m) (Fin n) BoolSemifield}
    {C : NeuralCode n} (hM : RepresentsCode M C) {c : Finset (Fin n)} :
    c ∈ C ↔ ∃ row : Fin m, boolVecSupport (M row) = c := by
  rw [← hM, mem_matrixCode_iff]

theorem mem_code_iff_exists_f2Row {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {C : NeuralCode n} (hM : f2MatrixRepresentsCode M C) {c : Finset (Fin n)} :
    c ∈ C ↔ ∃ row : Fin m, vecSupport (M row) = c := by
  rw [f2MatrixRepresentsCode] at hM; rw [← hM]; simp

/-! ### Coordinate ring, pseudomonomials, canonical form, and neural ring -/

/-- The positive monomial `x^σ = ∏ i ∈ σ, X i` over `ZMod 2`. -/
noncomputable def monomialOfSet {n : ℕ} (σ : Finset (Fin n)) : MvPolynomial (Fin n) (ZMod 2) :=
  ∏ i ∈ σ, MvPolynomial.X i

/-- The negative monomial `(1 - x)^τ = ∏ i ∈ τ, (1 - X i)` over `ZMod 2`. -/
noncomputable def complMonomialOfSet {n : ℕ} (τ : Finset (Fin n)) :
    MvPolynomial (Fin n) (ZMod 2) := ∏ i ∈ τ, (1 - MvPolynomial.X i)

/-- The pseudomonomial `x^σ (1 - x)^τ` over `ZMod 2`. -/
noncomputable def pseudoMonomial {n : ℕ} (σ τ : Finset (Fin n)) :
    MvPolynomial (Fin n) (ZMod 2) := monomialOfSet σ * complMonomialOfSet τ

theorem monomialOfSet_def {n : ℕ} (σ : Finset (Fin n)) :
    monomialOfSet σ = ∏ i ∈ σ, MvPolynomial.X i := by rw [monomialOfSet]

theorem complMonomialOfSet_def {n : ℕ} (τ : Finset (Fin n)) :
    complMonomialOfSet τ = ∏ i ∈ τ, (1 - MvPolynomial.X i) := by rw [complMonomialOfSet]

theorem pseudoMonomial_def {n : ℕ} (σ τ : Finset (Fin n)) :
    pseudoMonomial σ τ = monomialOfSet σ * complMonomialOfSet τ := by rw [pseudoMonomial]

@[simp] theorem eval_monomialOfSet {n : ℕ} (σ : Finset (Fin n)) (v : Fin n → ZMod 2) :
    MvPolynomial.eval v (monomialOfSet σ) = vecProd v σ := by simp [monomialOfSet, vecProd]

@[simp] theorem eval_complMonomialOfSet {n : ℕ} (τ c : Finset (Fin n)) :
    MvPolynomial.eval (codewordVec c) (complMonomialOfSet τ) = if Disjoint c τ then 1 else 0 := by
  classical
  rw [complMonomialOfSet, map_prod]
  induction τ using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, ih]; simp only [map_sub, map_one, MvPolynomial.eval_X,
      codewordVec_apply, Finset.disjoint_insert_right]
    by_cases hxc : x ∈ c <;> by_cases hds : Disjoint c s <;> simp [hxc, hds]

@[simp] theorem eval_pseudoMonomial {n : ℕ} (σ τ c : Finset (Fin n)) :
    MvPolynomial.eval (codewordVec c) (pseudoMonomial σ τ) =
      if σ ⊆ c ∧ Disjoint c τ then 1 else 0 := by
  rw [pseudoMonomial, map_mul, eval_monomialOfSet, eval_complMonomialOfSet, vecProd_codewordVec]
  by_cases h1 : σ ⊆ c <;> by_cases h2 : Disjoint c τ <;> simp [h1, h2]

/-- A polynomial is a pseudomonomial if it equals `x^σ (1 - x)^τ` for some `σ, τ`. -/
def IsPseudoMonomial {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) : Prop :=
  ∃ σ τ, p = pseudoMonomial σ τ

theorem isPseudoMonomial_iff {n : ℕ} {p : MvPolynomial (Fin n) (ZMod 2)} :
    IsPseudoMonomial p ↔ ∃ σ τ, p = pseudoMonomial σ τ := by rw [IsPseudoMonomial]

/-- A pseudomonomial is squarefree if it equals `x^σ (1 - x)^τ` with `Disjoint σ τ`. -/
def IsSquarefreePseudoMonomial {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) : Prop :=
  ∃ σ τ, Disjoint σ τ ∧ p = pseudoMonomial σ τ

theorem isSquarefreePseudoMonomial_iff {n : ℕ} {p : MvPolynomial (Fin n) (ZMod 2)} :
    IsSquarefreePseudoMonomial p ↔ ∃ σ τ, Disjoint σ τ ∧ p = pseudoMonomial σ τ := by
  rw [IsSquarefreePseudoMonomial]

theorem isSquarefreePseudoMonomial_pseudoMonomial {n : ℕ} {σ τ : Finset (Fin n)}
    (h : Disjoint σ τ) : IsSquarefreePseudoMonomial (pseudoMonomial σ τ) :=
  isSquarefreePseudoMonomial_iff.mpr ⟨σ, τ, h, rfl⟩

/-- Separator `sep(p, q) = {i | x_i (1 - x_i) ∣ p * q}` of two polynomials. -/
noncomputable def separator {n : ℕ} (p q : MvPolynomial (Fin n) (ZMod 2)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i ↦ MvPolynomial.X i * (1 - MvPolynomial.X i) ∣ p * q)

@[simp] theorem mem_separator_iff {n : ℕ} {p q : MvPolynomial (Fin n) (ZMod 2)} {i : Fin n} :
    i ∈ separator p q ↔ MvPolynomial.X i * (1 - MvPolynomial.X i) ∣ p * q := by
  classical
  simp [separator]

/-- The set of `ZMod 2`-vectors corresponding to codewords of `C`. -/
def codeVecSet {n : ℕ} (C : NeuralCode n) : Set (Fin n → ZMod 2) :=
  codewordVec '' (C : Set (Finset (Fin n)))

@[simp] theorem mem_codeVecSet_iff {n : ℕ} {C : NeuralCode n} {v : Fin n → ZMod 2} :
    v ∈ codeVecSet C ↔ vecSupport v ∈ C := by
  refine ⟨?_, fun hv ↦ ⟨vecSupport v, hv, codewordVec_vecSupport v⟩⟩
  rintro ⟨c, hc, rfl⟩; simpa using hc

/-- The vanishing ideal `I_C` of `C`, defined via `MvPolynomial.vanishingIdeal`. -/
noncomputable def vanishingIdeal {n : ℕ} (C : NeuralCode n) :
    Ideal (MvPolynomial (Fin n) (ZMod 2)) :=
  MvPolynomial.vanishingIdeal (ZMod 2) (codeVecSet C)

theorem vanishingIdeal_def {n : ℕ} (C : NeuralCode n) :
    vanishingIdeal C = MvPolynomial.vanishingIdeal (ZMod 2) (codeVecSet C) := by
  rw [vanishingIdeal]

@[simp] theorem mem_vanishingIdeal_iff {n : ℕ} {C : NeuralCode n}
    {f : MvPolynomial (Fin n) (ZMod 2)} :
    f ∈ vanishingIdeal C ↔ ∀ c ∈ C, MvPolynomial.eval (codewordVec c) f = 0 := by
  rw [vanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h c hc
    have ha := h (codewordVec c) ⟨c, hc, rfl⟩
    simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self] using ha
  · rintro h _ ⟨c, hc, rfl⟩
    simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self] using h c hc

/-- The neural code cut out by a set of polynomials in `ZMod 2[x₁, …, xₙ]` via
`MvPolynomial.zeroLocus`. -/
noncomputable def zeroLocusCode {n : ℕ} (S : Set (MvPolynomial (Fin n) (ZMod 2))) :
    NeuralCode n := by
  classical
  exact Finset.univ.filter (fun c ↦
    codewordVec c ∈ MvPolynomial.zeroLocus (ZMod 2) (Ideal.span S))

@[simp] theorem mem_zeroLocusCode_iff {n : ℕ} {S : Set (MvPolynomial (Fin n) (ZMod 2))}
    {c : Finset (Fin n)} :
    c ∈ zeroLocusCode S ↔ ∀ p ∈ S, MvPolynomial.eval (codewordVec c) p = 0 := by
  classical
  simp [zeroLocusCode, MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def,
    Algebra.algebraMap_self]

/-- The canonical form `CF(I_C)` of divisibility-minimal squarefree pseudomonomials in `I_C`. -/
noncomputable def canonicalForm {n : ℕ} (C : NeuralCode n) :
    Finset (MvPolynomial (Fin n) (ZMod 2)) := by
  classical
  exact (((Finset.univ ×ˢ Finset.univ).filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
    Disjoint p.1 p.2)).image (fun p ↦ pseudoMonomial p.1 p.2)).filter (fun p ↦
    p ∈ vanishingIdeal C ∧ ∀ q, IsSquarefreePseudoMonomial q → q ∈ vanishingIdeal C → q ∣ p → p ∣ q)

@[simp] theorem mem_canonicalForm_iff {n : ℕ} {C : NeuralCode n}
    {p : MvPolynomial (Fin n) (ZMod 2)} :
    p ∈ canonicalForm C ↔ IsSquarefreePseudoMonomial p ∧ p ∈ vanishingIdeal C ∧
        ∀ q, IsSquarefreePseudoMonomial q → q ∈ vanishingIdeal C → q ∣ p → p ∣ q := by
  classical
  rw [canonicalForm, Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    IsSquarefreePseudoMonomial]
  exact ⟨fun ⟨⟨⟨σ, τ⟩, hd, hp⟩, hm, hmin⟩ ↦ ⟨⟨σ, τ, hd, hp.symm⟩, hm, hmin⟩,
    fun ⟨⟨σ, τ, hd, hp⟩, hm, hmin⟩ ↦ ⟨⟨⟨σ, τ⟩, hd, hp.symm⟩, hm, hmin⟩⟩

/-- The neural ring `R_C = F₂[x₁, …, xₙ] / I_C` of a code `C`. -/
abbrev NeuralRing {n : ℕ} (C : NeuralCode n) :=
  MvPolynomial (Fin n) (ZMod 2) ⧸ vanishingIdeal C

/-- Quotient projection `F₂[x₁, …, xₙ] →+* R_C`. -/
noncomputable def neuralRingMk {n : ℕ} (C : NeuralCode n) :
    MvPolynomial (Fin n) (ZMod 2) →+* NeuralRing C := Ideal.Quotient.mk (vanishingIdeal C)

theorem neuralRingMk_def {n : ℕ} (C : NeuralCode n) :
    neuralRingMk C = Ideal.Quotient.mk (vanishingIdeal C) := by rw [neuralRingMk]

/-- The `i`-th coordinate function in the neural ring `R_C`. -/
noncomputable def coordFunc {n : ℕ} (C : NeuralCode n) (i : Fin n) : NeuralRing C :=
  neuralRingMk C (MvPolynomial.X i)

theorem coordFunc_def {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    coordFunc C i = neuralRingMk C (MvPolynomial.X i) := by rw [coordFunc]

/-! ### Trunks, generators, and roots -/

/-- The trunk `Tk_C(τ) = {σ ∈ C | τ ⊆ σ}` of a subset `τ ⊆ Fin n` in `C`. -/
def trunk {n : ℕ} (C : NeuralCode n) (τ : Finset (Fin n)) : NeuralCode n :=
  C.filter (fun σ ↦ τ ⊆ σ)

/-- The trunk `Tk_C(τ)` for an arbitrary finite set of natural-number indices `τ ⊆ ℕ`. -/
def trunkNat {n : ℕ} (C : NeuralCode n) (τ : Finset ℕ) : NeuralCode n :=
  C.filter (fun σ ↦ ∀ i ∈ τ, ∃ hi : i < n, ⟨i, hi⟩ ∈ σ)

@[simp] theorem mem_trunk_iff {n : ℕ} {C : NeuralCode n} {τ σ : Finset (Fin n)} :
    σ ∈ trunk C τ ↔ σ ∈ C ∧ τ ⊆ σ := by simp [trunk]

@[simp] theorem mem_trunkNat_iff {n : ℕ} {C : NeuralCode n} {τ : Finset ℕ} {σ : Finset (Fin n)} :
    σ ∈ trunkNat C τ ↔ σ ∈ C ∧ ∀ i ∈ τ, ∃ hi : i < n, ⟨i, hi⟩ ∈ σ := by simp [trunkNat]

/-- The simple trunk `Tk_C({i})` associated to neuron `i`. -/
def simpleTrunk {n : ℕ} (C : NeuralCode n) (i : Fin n) : NeuralCode n := trunk C {i}

theorem simpleTrunk_def {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    simpleTrunk C i = trunk C {i} := by rw [simpleTrunk]

@[simp] theorem mem_simpleTrunk_iff {n : ℕ} {C : NeuralCode n} {i : Fin n} {σ : Finset (Fin n)} :
    σ ∈ simpleTrunk C i ↔ σ ∈ C ∧ i ∈ σ := by simp [simpleTrunk]

/-- Predicate asserting that `T` is a simple trunk of `C`. -/
def IsSimpleTrunk {n : ℕ} (C : NeuralCode n) (T : NeuralCode n) : Prop :=
  ∃ i : Fin n, T = simpleTrunk C i

theorem isSimpleTrunk_iff {n : ℕ} {C T : NeuralCode n} :
    IsSimpleTrunk C T ↔ ∃ i : Fin n, T = simpleTrunk C i := by rw [IsSimpleTrunk]

/-- Predicate asserting that `T` is a trunk of `C` (including `∅`). -/
def IsTrunk {n : ℕ} (C : NeuralCode n) (T : NeuralCode n) : Prop :=
  T = ∅ ∨ ∃ τ : Finset (Fin n), T = trunk C τ

theorem isTrunk_iff {n : ℕ} {C T : NeuralCode n} :
    IsTrunk C T ↔ T = ∅ ∨ ∃ τ : Finset (Fin n), T = trunk C τ := by rw [IsTrunk]

/-- The set of generators `gens(T) = {τ | T = Tk_C(τ)}` for nonempty trunks, and `∅` for `∅`. -/
def trunkGens {n : ℕ} (C T : NeuralCode n) : Finset (Finset (Fin n)) :=
  if T = ∅ then ∅ else Finset.univ.filter (fun τ ↦ T = trunk C τ)

theorem trunkGens_def {n : ℕ} (C T : NeuralCode n) :
    trunkGens C T = if T = ∅ then ∅ else Finset.univ.filter (fun τ ↦ T = trunk C τ) := by
  rw [trunkGens]

@[simp] theorem trunkGens_empty {n : ℕ} (C : NeuralCode n) : trunkGens C ∅ = ∅ := by
  simp [trunkGens]

theorem mem_trunkGens_iff {n : ℕ} {C T : NeuralCode n} {τ : Finset (Fin n)} (hne : T.Nonempty) :
    τ ∈ trunkGens C T ↔ T = trunk C τ := by simp [trunkGens, hne.ne_empty]

/-- The root `√S = ⋂_{σ ∈ S} σ` (with `√∅ = Finset.univ`). -/
def codeRoot {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ ∀ σ ∈ S, i ∈ σ)

@[simp] theorem mem_codeRoot_iff {n : ℕ} {S : Finset (Finset (Fin n))} {i : Fin n} :
    i ∈ codeRoot S ↔ ∀ σ ∈ S, i ∈ σ := by simp [codeRoot]

/-- The root of `σ` relative to `C`, `√[C]{σ} = √(Tk_C(σ))`. -/
def relRoot {n : ℕ} (C : NeuralCode n) (σ : Finset (Fin n)) : Finset (Fin n) :=
  codeRoot (trunk C σ)

theorem relRoot_def {n : ℕ} (C : NeuralCode n) (σ : Finset (Fin n)) :
    relRoot C σ = codeRoot (trunk C σ) := by rw [relRoot]

/-- The root of neuron `i` relative to `C`, `√[C]{i} = √(Tk_C({i}))`. -/
def neuronRoot {n : ℕ} (C : NeuralCode n) (i : Fin n) : Finset (Fin n) := relRoot C {i}

theorem neuronRoot_def {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    neuronRoot C i = codeRoot (simpleTrunk C i) := by rw [neuronRoot, relRoot, simpleTrunk]

/-- A trunk `T` of `C` is rooted if `√T ∈ C`. -/
def IsRootedTrunk {n : ℕ} (C T : NeuralCode n) : Prop := IsTrunk C T ∧ codeRoot T ∈ C

theorem isRootedTrunk_iff {n : ℕ} {C T : NeuralCode n} :
    IsRootedTrunk C T ↔ IsTrunk C T ∧ codeRoot T ∈ C := by rw [IsRootedTrunk]

/-- A trunk `T` of `C` is free if `√T ∉ C`. -/
def IsFreeTrunk {n : ℕ} (C T : NeuralCode n) : Prop := IsTrunk C T ∧ codeRoot T ∉ C

theorem isFreeTrunk_iff {n : ℕ} {C T : NeuralCode n} :
    IsFreeTrunk C T ↔ IsTrunk C T ∧ codeRoot T ∉ C := by rw [IsFreeTrunk]

/-- A neuron `i` is rooted in `C` if `√[C]{i} ∈ C`. -/
def IsRootedNeuron {n : ℕ} (C : NeuralCode n) (i : Fin n) : Prop := neuronRoot C i ∈ C

/-- A neuron `i` is free in `C` if `√[C]{i} ∉ C`. -/
def IsFreeNeuron {n : ℕ} (C : NeuralCode n) (i : Fin n) : Prop := neuronRoot C i ∉ C

@[simp] theorem isRootedNeuron_iff {n : ℕ} {C : NeuralCode n} {i : Fin n} :
    IsRootedNeuron C i ↔ neuronRoot C i ∈ C := Iff.rfl

@[simp] theorem isFreeNeuron_iff {n : ℕ} {C : NeuralCode n} {i : Fin n} :
    IsFreeNeuron C i ↔ neuronRoot C i ∉ C := Iff.rfl

/-! ### Morphisms, isomorphisms, PCode, completions, BMFs, and reduction -/

/-- A morphism of combinatorial codes `f : C → D` is a function whose preimage sends every
trunk of `D` to a trunk of `C`. -/
structure CodeMorphism {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r) where
  /-- Underlying function between codewords. -/
  toFun : C → D
  /-- Trunk preimage condition. -/
  preimage_isTrunk : ∀ T : NeuralCode r, IsTrunk D T →
    IsTrunk C (C.filter (fun c ↦ ∃ hc : c ∈ C, (toFun ⟨c, hc⟩).1 ∈ T))

instance instCoeFunCodeMorphism {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r) :
    CoeFun (CodeMorphism C D) (fun _ ↦ C → D) := ⟨CodeMorphism.toFun⟩

/-- An isomorphism between two neural codes `C` and `D`. -/
structure CodeIso {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r) where
  /-- Forward morphism. -/
  toMorphism : CodeMorphism C D
  /-- Inverse morphism. -/
  invMorphism : CodeMorphism D C
  /-- Left inverse identity. -/
  left_inv : ∀ c : C, invMorphism (toMorphism c) = c
  /-- Right inverse identity. -/
  right_inv : ∀ d : D, toMorphism (invMorphism d) = d

instance instCoeFunCodeIso {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r) :
    CoeFun (CodeIso C D) (fun _ ↦ C → D) := ⟨fun e c ↦ e.toMorphism c⟩

/-- Two codes `C` and `D` are isomorphic if there exists a `CodeIso C D`. -/
def CodesIso {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r) : Prop := Nonempty (CodeIso C D)

theorem codesIso_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} :
    CodesIso C D ↔ Nonempty (CodeIso C D) := by rw [CodesIso]

/-- Preorder relation `D ≤ C` given by existence of a surjective morphism `C → D`. -/
def CodeLE {r n : ℕ} (D : NeuralCode r) (C : NeuralCode n) : Prop :=
  ∃ f : CodeMorphism C D, Function.Surjective f

theorem codeLE_iff {r n : ℕ} {D : NeuralCode r} {C : NeuralCode n} :
    CodeLE D C ↔ ∃ f : CodeMorphism C D, Function.Surjective f := by rw [CodeLE]

/-- The finite set of nonempty trunks of `C`. -/
def nonemptyTrunks {n : ℕ} (C : NeuralCode n) : Finset (NeuralCode n) :=
  (Finset.univ.image (trunk C)).erase ∅

theorem nonemptyTrunks_def {n : ℕ} (C : NeuralCode n) :
    nonemptyTrunks C = (Finset.univ.image (trunk C)).erase ∅ := by rw [nonemptyTrunks]

/-- The number of nonempty trunks `t(C) = |T(C)|`. -/
def trunkNum {n : ℕ} (C : NeuralCode n) : ℕ := (nonemptyTrunks C).card

theorem trunkNum_def {n : ℕ} (C : NeuralCode n) : trunkNum C = (nonemptyTrunks C).card := by
  rw [trunkNum]

/-- The defect `d(C) = t(C) - |C|` of a code `C`. -/
def defect {n : ℕ} (C : NeuralCode n) : ℕ := trunkNum C - C.card

theorem defect_def {n : ℕ} (C : NeuralCode n) : defect C = trunkNum C - C.card := by rw [defect]

/-- A code `C` is intersection-complete if it is closed under pairwise intersections. -/
def IsIntersectionComplete {n : ℕ} (C : NeuralCode n) : Prop :=
  ∀ ⦃σ⦄, σ ∈ C → ∀ ⦃τ⦄, τ ∈ C → σ ∩ τ ∈ C

theorem isIntersectionComplete_iff {n : ℕ} {C : NeuralCode n} :
    IsIntersectionComplete C ↔ ∀ ⦃σ⦄, σ ∈ C → ∀ ⦃τ⦄, τ ∈ C → σ ∩ τ ∈ C := by
  rw [IsIntersectionComplete]

/-- A code `C` is union-complete if it is closed under pairwise unions. -/
def IsUnionComplete {n : ℕ} (C : NeuralCode n) : Prop :=
  ∀ ⦃σ⦄, σ ∈ C → ∀ ⦃τ⦄, τ ∈ C → σ ∪ τ ∈ C

theorem isUnionComplete_iff {n : ℕ} {C : NeuralCode n} :
    IsUnionComplete C ↔ ∀ ⦃σ⦄, σ ∈ C → ∀ ⦃τ⦄, τ ∈ C → σ ∪ τ ∈ C := by
  rw [IsUnionComplete]

/-- The intersection completion of `C`: closure of `C` under nonempty intersections. -/
def intersectionCompletion {n : ℕ} (C : NeuralCode n) : NeuralCode n :=
  (C.powerset.erase ∅).image codeRoot

theorem mem_intersectionCompletion_iff {n : ℕ} {C : NeuralCode n} {σ : Finset (Fin n)} :
    σ ∈ intersectionCompletion C ↔
      ∃ S : Finset (Finset (Fin n)), S ⊆ C ∧ S.Nonempty ∧ codeRoot S = σ := by
  rw [intersectionCompletion]
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_powerset,
    ne_eq, ← Finset.nonempty_iff_ne_empty]
  exact ⟨fun ⟨S, ⟨hne, hS⟩, h⟩ ↦ ⟨S, hS, hne, h⟩, fun ⟨S, hS, hne, h⟩ ↦ ⟨S, ⟨hne, hS⟩, h⟩⟩

/-- The union completion of `C`: closure of `C` under nonempty unions. -/
def unionCompletion {n : ℕ} (C : NeuralCode n) : NeuralCode n :=
  (C.powerset.erase ∅).image (fun S ↦ S.biUnion id)

theorem mem_unionCompletion_iff {n : ℕ} {C : NeuralCode n} {σ : Finset (Fin n)} :
    σ ∈ unionCompletion C ↔
      ∃ S : Finset (Finset (Fin n)), S ⊆ C ∧ S.Nonempty ∧ S.biUnion id = σ := by
  rw [unionCompletion]
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_powerset,
    ne_eq, ← Finset.nonempty_iff_ne_empty]
  exact ⟨fun ⟨S, ⟨hne, hS⟩, h⟩ ↦ ⟨S, hS, hne, h⟩, fun ⟨S, hS, hne, h⟩ ↦ ⟨S, ⟨hne, hS⟩, h⟩⟩

/-- Preimage of a subset `S ⊆ 2^[r]` under a morphism `f : C → D`. -/
def CodeMorphism.preimage {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (S : NeuralCode r) : NeuralCode n :=
  C.filter (fun c ↦ ∃ hc : c ∈ C, (f ⟨c, hc⟩).1 ∈ S)

@[simp] theorem CodeMorphism.mem_preimage_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} {S : NeuralCode r} {c : Finset (Fin n)} :
    c ∈ f.preimage S ↔ ∃ hc : c ∈ C, (f ⟨c, hc⟩).1 ∈ S :=
  Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The canonical adjoint `fᵀ : D → 2^[n]` of a morphism `f : C → D`. -/
def canonicalAdjoint {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) : D → Finset (Fin n) :=
  fun d ↦ d.1.biUnion (fun j ↦ codeRoot (f.preimage (simpleTrunk D j)))

theorem canonicalAdjoint_def {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) (d : D) :
    canonicalAdjoint f d = d.1.biUnion (fun j ↦ codeRoot (f.preimage (simpleTrunk D j))) := by
  rw [canonicalAdjoint]

/-- A morphism `f : C → D` is a Boolean Matrix Factorization (BMF) if it is surjective and
`fᵀ(f(c)) = c` for every `c ∈ C`. -/
def IsBMF {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k} (f : CodeMorphism C D) : Prop :=
  Function.Surjective f ∧ ∀ c : C, canonicalAdjoint f (f c) = c.1

theorem isBMF_iff {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k} {f : CodeMorphism C D} :
    IsBMF f ↔ Function.Surjective f ∧ ∀ c : C, canonicalAdjoint f (f c) = c.1 := by
  rw [IsBMF]

/-- `D` is a factor of `C` if there exists a BMF `C → D`. -/
def IsFactor {k n : ℕ} (D : NeuralCode k) (C : NeuralCode n) : Prop :=
  ∃ f : CodeMorphism C D, IsBMF f

theorem isFactor_iff {k n : ℕ} {D : NeuralCode k} {C : NeuralCode n} :
    IsFactor D C ↔ ∃ f : CodeMorphism C D, IsBMF f := by rw [IsFactor]

/-- Neuron `i` is trivial in `C` if `Tk_C({i}) = ∅`. -/
def IsTrivialNeuron {n : ℕ} (C : NeuralCode n) (i : Fin n) : Prop := simpleTrunk C i = ∅

theorem isTrivialNeuron_iff {n : ℕ} {C : NeuralCode n} {i : Fin n} :
    IsTrivialNeuron C i ↔ simpleTrunk C i = ∅ := by rw [IsTrivialNeuron]

/-- Neuron `i` is redundant to `σ ⊆ Fin n \ {i}` in `C` if `Tk_C({i}) = Tk_C(σ)`. -/
def IsRedundantTo {n : ℕ} (C : NeuralCode n) (i : Fin n) (σ : Finset (Fin n)) : Prop :=
  i ∉ σ ∧ simpleTrunk C i = trunk C σ

theorem isRedundantTo_iff {n : ℕ} {C : NeuralCode n} {i : Fin n} {σ : Finset (Fin n)} :
    IsRedundantTo C i σ ↔ i ∉ σ ∧ simpleTrunk C i = trunk C σ := by rw [IsRedundantTo]

/-- Neuron `i` is redundant in `C` if it is redundant to some `σ`. -/
def IsRedundantNeuron {n : ℕ} (C : NeuralCode n) (i : Fin n) : Prop :=
  ∃ σ : Finset (Fin n), IsRedundantTo C i σ

theorem isRedundantNeuron_iff {n : ℕ} {C : NeuralCode n} {i : Fin n} :
    IsRedundantNeuron C i ↔ ∃ σ : Finset (Fin n), IsRedundantTo C i σ := by rw [IsRedundantNeuron]

/-- Neuron `i` is simply redundant in `C` if it is redundant to a set of size at most `1`. -/
def IsSimplyRedundantNeuron {n : ℕ} (C : NeuralCode n) (i : Fin n) : Prop :=
  ∃ σ : Finset (Fin n), σ.card ≤ 1 ∧ IsRedundantTo C i σ

theorem isSimplyRedundantNeuron_iff {n : ℕ} {C : NeuralCode n} {i : Fin n} :
    IsSimplyRedundantNeuron C i ↔ ∃ σ : Finset (Fin n), σ.card ≤ 1 ∧ IsRedundantTo C i σ := by
  rw [IsSimplyRedundantNeuron]

/-- A code `C` is reduced if it has no trivial neurons and no redundant neurons. -/
def IsReduced {n : ℕ} (C : NeuralCode n) : Prop :=
  (∀ i : Fin n, ¬ IsTrivialNeuron C i) ∧ (∀ i : Fin n, ¬ IsRedundantNeuron C i)

theorem isReduced_iff {n : ℕ} {C : NeuralCode n} :
    IsReduced C ↔ (∀ i : Fin n, ¬ IsTrivialNeuron C i) ∧ (∀ i : Fin n, ¬ IsRedundantNeuron C i) :=
  by rw [IsReduced]

/-- Delete neuron `i` from a codeword `c : Finset (Fin (n + 1))`. -/
def deleteNeuronWord {n : ℕ} (i : Fin (n + 1)) (c : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ i.succAbove j ∈ c)

@[simp] theorem mem_deleteNeuronWord_iff {n : ℕ} (i : Fin (n + 1)) (c : Finset (Fin (n + 1)))
    (j : Fin n) : j ∈ deleteNeuronWord i c ↔ i.succAbove j ∈ c := by simp [deleteNeuronWord]

/-- Delete neuron `i` from a neural code `C : NeuralCode (n + 1)`. -/
def deleteNeuron {n : ℕ} (C : NeuralCode (n + 1)) (i : Fin (n + 1)) : NeuralCode n :=
  C.image (deleteNeuronWord i)

theorem deleteNeuron_def {n : ℕ} (C : NeuralCode (n + 1)) (i : Fin (n + 1)) :
    deleteNeuron C i = C.image (deleteNeuronWord i) := by rw [deleteNeuron]

@[simp] theorem mem_deleteNeuron_iff {n : ℕ} {C : NeuralCode (n + 1)} {i : Fin (n + 1)}
    {d : Finset (Fin n)} : d ∈ deleteNeuron C i ↔ ∃ c ∈ C, deleteNeuronWord i c = d := by
  simp [deleteNeuron]

/-- The surjective deletion morphism `C → deleteNeuron C i`. -/
def deleteNeuronMorphism {n : ℕ} (C : NeuralCode (n + 1)) (i : Fin (n + 1)) :
    CodeMorphism C (deleteNeuron C i) :=
  let f : C → deleteNeuron C i :=
    fun c ↦ ⟨deleteNeuronWord i c.1, mem_deleteNeuron_iff.mpr ⟨c.1, c.2, rfl⟩⟩
  have hf : ∀ T, IsTrunk (deleteNeuron C i) T →
      IsTrunk C (C.filter (fun c ↦ ∃ hc : c ∈ C, (f ⟨c, hc⟩).1 ∈ T)) := by
    classical
    intro T hT
    rcases hT with rfl | ⟨τ, rfl⟩
    · refine Or.inl ?_; ext c; simp
    · refine Or.inr ⟨τ.image i.succAbove, ?_⟩
      ext c; simp only [Finset.mem_filter, mem_trunk_iff, mem_deleteNeuron_iff,
        Finset.image_subset_iff, f]
      exact ⟨fun ⟨hc, _, _, hsub⟩ ↦ ⟨hc, fun x hx ↦ (mem_deleteNeuronWord_iff i c x).mp (hsub hx)⟩,
        fun ⟨hc, hsub⟩ ↦ ⟨hc, hc, ⟨c, hc, rfl⟩,
          fun x hx ↦ (mem_deleteNeuronWord_iff i c x).mpr (hsub x hx)⟩⟩
  ⟨f, hf⟩

@[simp] theorem deleteNeuronMorphism_apply {n : ℕ} (C : NeuralCode (n + 1)) (i : Fin (n + 1))
    (c : C) : (deleteNeuronMorphism C i c).1 = deleteNeuronWord i c.1 := by
  rw [deleteNeuronMorphism]

end

end Papers.arxiv_2603_10837
