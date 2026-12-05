module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Xu, "Three Quantum Latin Squares of
   Order 6 with Cardinalities 13, 15, and 17", arXiv:2605.15540,
   https://arxiv.org/abs/2605.15540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Design.QuantumLatinSquare.Basic
public import PaperLib.Combinatorics.Design.QuantumLatinSquare.Cardinality
public import PaperLib.Combinatorics.Design.QuantumLatinSquare.Constructions

/-!
# Section 1: Quantum Latin Squares and Order-6 Preliminaries

Foundational definitions from Section 1 of Zhipeng Xu, "Three Quantum Latin Squares of Order 6
with Cardinalities 13, 15, and 17" (`arXiv:2605.15540`), together with shared order-6 Euclidean,
direct-sum, and coordinate-plane Hadamard infrastructure for the cardinality-13, cardinality-15,
and cardinality-17 constructions.

## Main declarations

- `IsQLS`, `isQLS_def`, `isQLS_iff`, `isQLS_of_orthonormal`,
  `isQLS_iff_exists_orthonormalBasis`, `IsQLS.norm_eq_one`: unbundled predicate for quantum
  Latin squares of order `n` and orthonormal-basis characterizations.
- `QLS`, `qls_def`, `QLS.ofOrthonormal`, `QLS.ofOrthonormal_apply`, `QLS.isQLS`, `QLS.norm_eq_one`:
  bundled quantum Latin squares of order `n`.
- `PhaseSim`, `phaseSim_def`, `phaseSim_iff`, `phaseSim_refl`, `phaseSim_symm`,
  `phaseSim_trans`: global phase equivalence relation on `EuclideanSpace ℂ (Fin n)`.
- `qlsCard`, `qlsCard_def`, `qlsCard_eq_card_image`: cardinality of a quantum Latin square
  counted up to global phase.
- `ket6`, `ket6_def`, `ket6_apply`, `norm_ket6`, `inner_ket6`, `pVec`, `pVec_def`, `pVec_apply`,
  `norm_pVec`, `qVec`, `qVec_def`, `qVec_apply`, `norm_qVec`, `inner_pVec_qVec`,
  `inner_qVec_pVec`, `vec6`, `vec6_def`, `vec6_apply`, `vec6_eq_iff`: computational basis,
  coordinate-plane Hadamard pairs, and six-coordinate vectors in `EuclideanSpace ℂ (Fin 6)`.
- `orthonormal_uv_split`: orthonormality criterion for `4 + 2` orthogonal direct-sum
  decompositions of `EuclideanSpace ℂ (Fin 6)`.
- `CoordAtom6`, `atomVec6`, `atomVec6_def`, `atomVec6_inl`, `atomVec6_inr_true`,
  `atomVec6_inr_false`, `atomBlock6`, `atomBlock6_def`, `atomBlock6_inl`, `atomBlock6_inr`,
  `IsValidAtom6`, `instDecidablePredIsValidAtom6`, `isValidAtom6_def`, `isValidAtom6_inl`,
  `isValidAtom6_inr`, `AreCompatibleAtoms6`, `instDecidableAreCompatibleAtoms6`,
  `areCompatibleAtoms6_def`, `orthonormal_atomVec6`, `pairwise_not_phaseEquiv_atomVec6`,
  `qlsCard_eq_of_atomCodes`: algebraic coding of computational basis vectors and coordinate-plane
  Hadamard pairs in order `6`, with decidable row/column orthonormality and exact cardinality
  determination.

## Source correspondence

- `arXiv:2605.15540`, Section 1 (`Definitions and background`):
  - Quantum Latin square of order `n` (`\mathrm{QLS}(n)`): `IsQLS`, `QLS`.
  - Global phase equivalence (`\ket{u} \sim \ket{v}`): `PhaseSim`.
  - Cardinality of a quantum Latin square (`\mathrm{card}(\Phi)`): `qlsCard`,
    `qlsCard_eq_card_image`.
- `arXiv:2605.15540`, shared infrastructure for Sections 2--4:
  - Order-6 computational basis and coordinate-plane Hadamard vectors: `ket6`, `pVec`, `qVec`,
    `vec6`.
  - Orthogonal `4 + 2` direct-sum basis assembly: `orthonormal_uv_split`.
  - Coordinate-plane Hadamard atom calculus: `CoordAtom6`, `atomVec6`, `atomBlock6`,
    `IsValidAtom6`, `AreCompatibleAtoms6`, `orthonormal_atomVec6`,
    `pairwise_not_phaseEquiv_atomVec6`, `qlsCard_eq_of_atomCodes`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15540

open PaperLib
open PaperLib.QuantumLatinSquare

/-! ### Quantum Latin squares, global phase equivalence, and cardinality -/

section QuantumLatinSquareAPI

/-- An `n × n` array `Φ` in `EuclideanSpace ℂ (Fin n)` is a quantum Latin square
(`\mathrm{QLS}(n)`) when every row and every column of `Φ` is an orthonormal family spanning
`EuclideanSpace ℂ (Fin n)`. -/
def IsQLS (n : ℕ) (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)) : Prop :=
  IsQuantumLatinSquare Φ

/-- Definitional unfolding of `IsQLS`. -/
lemma isQLS_def (n : ℕ) (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)) :
    IsQLS n Φ ↔ IsQuantumLatinSquare Φ :=
  Iff.rfl

/-- Characterization of `IsQLS` in terms of row and column orthonormality and spanning. -/
@[simp, grind =]
lemma isQLS_iff {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)} :
    IsQLS n Φ ↔
      (∀ i, Orthonormal ℂ (Φ i) ∧ Submodule.span ℂ (Set.range (Φ i)) = ⊤) ∧
        (∀ j, Orthonormal ℂ (fun i ↦ Φ i j) ∧
          Submodule.span ℂ (Set.range (fun i ↦ Φ i j)) = ⊤) :=
  isQuantumLatinSquare_iff

/-- Construct `IsQLS n Φ` from row and column orthonormality alone. -/
theorem isQLS_of_orthonormal {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hrow : ∀ i, Orthonormal ℂ (Φ i)) (hcol : ∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) :
    IsQLS n Φ :=
  isQuantumLatinSquare_of_orthonormal hrow hcol

/-- An `n × n` array `Φ` in `EuclideanSpace ℂ (Fin n)` satisfies `IsQLS n Φ` if and only if
every row and every column is the underlying family of an orthonormal basis of
`EuclideanSpace ℂ (Fin n)`. -/
theorem isQLS_iff_exists_orthonormalBasis {n : ℕ}
    {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)} :
    IsQLS n Φ ↔
      (∀ i, ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)), ⇑b = Φ i) ∧
        (∀ j, ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
          ⇑b = fun i ↦ Φ i j) :=
  isQuantumLatinSquare_iff_exists_orthonormalBasis

/-- Every entry of a quantum Latin square has unit norm. -/
theorem IsQLS.norm_eq_one {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQLS n Φ) (i j : Fin n) : ‖Φ i j‖ = 1 :=
  IsQuantumLatinSquare.norm_eq_one hΦ i j

/-- A bundled quantum Latin square of order `n` (`\mathrm{QLS}(n)`). -/
abbrev QLS (n : ℕ) : Type :=
  QuantumLatinSquare n

/-- Definitional unfolding of `QLS`. -/
lemma qls_def (n : ℕ) : QLS n = QuantumLatinSquare n :=
  rfl

namespace QLS

/-- Construct a bundled `QLS n` from an `n × n` array whose rows and columns are orthonormal
families. -/
def ofOrthonormal {n : ℕ} (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n))
    (hrow : ∀ i, Orthonormal ℂ (Φ i)) (hcol : ∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) :
    QLS n :=
  QuantumLatinSquare.ofOrthonormal Φ hrow hcol

/-- Evaluating `QLS.ofOrthonormal Φ hrow hcol` at `(i, j)` returns `Φ i j`. -/
@[simp, grind =]
lemma ofOrthonormal_apply {n : ℕ} (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n))
    (hrow : ∀ i, Orthonormal ℂ (Φ i)) (hcol : ∀ j, Orthonormal ℂ (fun i ↦ Φ i j))
    (i j : Fin n) :
    ofOrthonormal Φ hrow hcol i j = Φ i j :=
  QuantumLatinSquare.ofOrthonormal_apply Φ hrow hcol i j

/-- The underlying array of a bundled `QLS n` satisfies `IsQLS n`. -/
theorem isQLS {n : ℕ} (Φ : QLS n) : IsQLS n Φ :=
  QuantumLatinSquare.isQuantumLatinSquare Φ

/-- Every entry of a bundled `QLS n` has unit norm. -/
theorem norm_eq_one {n : ℕ} (Φ : QLS n) (i j : Fin n) : ‖Φ i j‖ = 1 :=
  QuantumLatinSquare.norm_eq_one Φ i j

end QLS

/-- Two vectors `u` and `v` in `EuclideanSpace ℂ (Fin n)` are equivalent up to a global phase
when `u = \exp(i \theta) \cdot v` for some `θ : ℝ`. -/
def PhaseSim {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) : Prop :=
  PhaseEquiv u v

/-- Definitional unfolding of `PhaseSim`. -/
lemma phaseSim_def {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    PhaseSim u v ↔ PhaseEquiv u v :=
  Iff.rfl

/-- Characterization of `PhaseSim` in terms of an explicit real phase angle. -/
@[simp, grind =]
lemma phaseSim_iff {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)} :
    PhaseSim u v ↔ ∃ θ : ℝ, u = Complex.exp ((θ : ℂ) * Complex.I) • v :=
  phaseEquiv_iff

/-- Global phase similarity `PhaseSim` is reflexive. -/
@[refl]
lemma phaseSim_refl {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) : PhaseSim u u :=
  phaseEquiv_refl u

/-- Global phase similarity `PhaseSim` is symmetric. -/
@[symm]
lemma phaseSim_symm {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)} (h : PhaseSim u v) :
    PhaseSim v u :=
  phaseEquiv_symm h

/-- Global phase similarity `PhaseSim` is transitive. -/
@[trans]
lemma phaseSim_trans {n : ℕ} {u v w : EuclideanSpace ℂ (Fin n)}
    (h₁ : PhaseSim u v) (h₂ : PhaseSim v w) : PhaseSim u w :=
  phaseEquiv_trans h₁ h₂

/-- The cardinality of a quantum Latin square `Φ`, counted as the number of distinct entries up
to global phase. -/
noncomputable def qlsCard {n : ℕ} (Φ : QLS n) : ℕ :=
  Φ.card

/-- Definitional unfolding of `qlsCard`. -/
lemma qlsCard_def {n : ℕ} (Φ : QLS n) :
    qlsCard Φ = Φ.card :=
  rfl

/-- The cardinality `qlsCard Φ` equals the cardinality of the image of `Fin n × Fin n` in the
global-phase quotient. -/
theorem qlsCard_eq_card_image {n : ℕ} (Φ : QLS n)
    [DecidableEq (Quotient (phaseSetoid (EuclideanSpace ℂ (Fin n))))] :
    qlsCard Φ =
      ((Finset.univ : Finset (Fin n × Fin n)).image
        fun p ↦ Quotient.mk (phaseSetoid (EuclideanSpace ℂ (Fin n))) (Φ p.1 p.2)).card := by
  rw [qlsCard_def, QuantumLatinSquare.card_def]
  congr 1
  ext q
  simp [QuantumLatinSquare.mem_phaseClasses_iff, Prod.exists]

end QuantumLatinSquareAPI

/-! ### Order-6 basis vectors, Hadamard pairs, and coordinate constructors -/

section Order6Vectors

/-- The `i`-th computational basis vector `\ket{i}` of `EuclideanSpace ℂ (Fin 6)`. -/
noncomputable def ket6 (i : Fin 6) : EuclideanSpace ℂ (Fin 6) :=
  EuclideanSpace.single i (1 : ℂ)

/-- Definitional unfolding of `ket6`. -/
lemma ket6_def (i : Fin 6) :
    ket6 i = EuclideanSpace.single i (1 : ℂ) :=
  rfl

/-- Coordinate evaluation of `ket6 i` at index `k`. -/
@[simp, grind =]
lemma ket6_apply (i k : Fin 6) :
    ket6 i k = if k = i then 1 else 0 := by
  simp [ket6]

/-- Every computational basis vector `ket6 i` has unit norm. -/
@[simp]
theorem norm_ket6 (i : Fin 6) : ‖ket6 i‖ = 1 := by
  simp [ket6]

/-- The inner product of computational basis vectors `ket6 i` and `ket6 j` is the Kronecker
delta `if i = j then 1 else 0`. -/
@[simp]
theorem inner_ket6 (i j : Fin 6) :
    inner ℂ (ket6 i) (ket6 j) = if i = j then 1 else 0 := by
  simpa [ket6] using
    orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (ι := Fin 6) (𝕜 := ℂ)) i j

/-- The `+` coordinate-plane Hadamard vector `(\ket{i} + \ket{j}) / \sqrt{2}` in
`EuclideanSpace ℂ (Fin 6)`. -/
noncomputable def pVec (i j : Fin 6) : EuclideanSpace ℂ (Fin 6) :=
  hadamardPlus 6 i j

/-- Definitional unfolding of `pVec`. -/
lemma pVec_def (i j : Fin 6) :
    pVec i j = hadamardPlus 6 i j :=
  rfl

/-- Coordinate evaluation of `pVec i j` at index `k`. -/
@[simp, grind =]
lemma pVec_apply (i j k : Fin 6) :
    pVec i j k =
      (if k = i then (Real.sqrt 2 : ℂ)⁻¹ else 0) +
        (if k = j then (Real.sqrt 2 : ℂ)⁻¹ else 0) :=
  hadamardPlus_apply 6 i j k

/-- When `i ≠ j`, `pVec i j` has unit norm. -/
theorem norm_pVec {i j : Fin 6} (hij : i ≠ j) : ‖pVec i j‖ = 1 :=
  norm_hadamardPlus hij

/-- The `-` coordinate-plane Hadamard vector `(\ket{i} - \ket{j}) / \sqrt{2}` in
`EuclideanSpace ℂ (Fin 6)`. -/
noncomputable def qVec (i j : Fin 6) : EuclideanSpace ℂ (Fin 6) :=
  hadamardMinus 6 i j

/-- Definitional unfolding of `qVec`. -/
lemma qVec_def (i j : Fin 6) :
    qVec i j = hadamardMinus 6 i j :=
  rfl

/-- Coordinate evaluation of `qVec i j` at index `k`. -/
@[simp, grind =]
lemma qVec_apply (i j k : Fin 6) :
    qVec i j k =
      (if k = i then (Real.sqrt 2 : ℂ)⁻¹ else 0) -
        (if k = j then (Real.sqrt 2 : ℂ)⁻¹ else 0) :=
  hadamardMinus_apply 6 i j k

/-- When `i ≠ j`, `qVec i j` has unit norm. -/
theorem norm_qVec {i j : Fin 6} (hij : i ≠ j) : ‖qVec i j‖ = 1 :=
  norm_hadamardMinus hij

/-- When `i ≠ j`, `pVec i j` and `qVec i j` are orthogonal. -/
theorem inner_pVec_qVec {i j : Fin 6} (hij : i ≠ j) :
    inner ℂ (pVec i j) (qVec i j) = 0 :=
  inner_hadamardPlus_hadamardMinus hij

/-- When `i ≠ j`, `qVec i j` and `pVec i j` are orthogonal. -/
theorem inner_qVec_pVec {i j : Fin 6} (hij : i ≠ j) :
    inner ℂ (qVec i j) (pVec i j) = 0 :=
  inner_hadamardMinus_hadamardPlus hij

/-- Construct a vector in `EuclideanSpace ℂ (Fin 6)` from its six complex coordinates. -/
noncomputable def vec6 (c₀ c₁ c₂ c₃ c₄ c₅ : ℂ) : EuclideanSpace ℂ (Fin 6) :=
  WithLp.toLp 2 ![c₀, c₁, c₂, c₃, c₄, c₅]

/-- Definitional unfolding of `vec6`. -/
lemma vec6_def (c₀ c₁ c₂ c₃ c₄ c₅ : ℂ) :
    vec6 c₀ c₁ c₂ c₃ c₄ c₅ = WithLp.toLp 2 ![c₀, c₁, c₂, c₃, c₄, c₅] :=
  rfl

/-- Coordinate evaluation of `vec6 c₀ c₁ c₂ c₃ c₄ c₅` at index `k : Fin 6`. -/
@[simp, grind =]
lemma vec6_apply (c₀ c₁ c₂ c₃ c₄ c₅ : ℂ) :
    ∀ k : Fin 6, vec6 c₀ c₁ c₂ c₃ c₄ c₅ k = match k with
      | 0 => c₀
      | 1 => c₁
      | 2 => c₂
      | 3 => c₃
      | 4 => c₄
      | 5 => c₅
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl

/-- Two vectors built with `vec6` are equal if and only if all six coordinates agree. -/
theorem vec6_eq_iff {c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ : ℂ} :
    vec6 c₀ c₁ c₂ c₃ c₄ c₅ = vec6 d₀ d₁ d₂ d₃ d₄ d₅ ↔
      c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ ∧ c₄ = d₄ ∧ c₅ = d₅ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hk : ∀ k : Fin 6, vec6 c₀ c₁ c₂ c₃ c₄ c₅ k = vec6 d₀ d₁ d₂ d₃ d₄ d₅ k :=
      fun k ↦ congrArg (fun v : EuclideanSpace ℂ (Fin 6) ↦ v k) h
    exact ⟨by simpa using hk 0, by simpa using hk 1, by simpa using hk 2,
      by simpa using hk 3, by simpa using hk 4, by simpa using hk 5⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

end Order6Vectors

/-! ### Orthogonal direct-sum decomposition for order 6 -/

section DirectSumSplit

/-- Given an orthonormal family `u : Fin 4 → EuclideanSpace ℂ (Fin 6)` supported on
`{0, 1, 2, 3}` and an orthonormal family `w : Fin 2 → EuclideanSpace ℂ (Fin 6)` supported on
`{4, 5}`, any `v : Fin 6 → EuclideanSpace ℂ (Fin 6)` reindexing `Sum.elim u w` along an
equivalence `e : Fin 6 ≃ Fin 4 ⊕ Fin 2` is an orthonormal family. -/
theorem orthonormal_uv_split {u : Fin 4 → EuclideanSpace ℂ (Fin 6)}
    {w : Fin 2 → EuclideanSpace ℂ (Fin 6)} {v : Fin 6 → EuclideanSpace ℂ (Fin 6)}
    (hu : Orthonormal ℂ u) (hw : Orthonormal ℂ w)
    (huSupp : ∀ i : Fin 4, ∀ k : Fin 6, k ∉ ({0, 1, 2, 3} : Finset (Fin 6)) → u i k = 0)
    (hwSupp : ∀ j : Fin 2, ∀ k : Fin 6, k ∉ ({4, 5} : Finset (Fin 6)) → w j k = 0)
    (e : Fin 6 ≃ Fin 4 ⊕ Fin 2) (hv : ∀ a, v a = Sum.elim u w (e a)) :
    Orthonormal ℂ v := by
  let block : Fin 6 → Finset (Fin 6) := fun a ↦
    match e a with
    | Sum.inl _ => {0, 1, 2, 3}
    | Sum.inr _ => {4, 5}
  refine orthonormal_of_disjoint_blocks block ?_ ?_ ?_
  · intro a k hk
    rw [hv a]
    cases he : e a with
    | inl i =>
      simp only [block, he] at hk
      exact huSupp i k hk
    | inr j =>
      simp only [block, he] at hk
      exact hwSupp j k hk
  · intro a b hab
    have heab : e a ≠ e b := fun h ↦ hab (e.injective h)
    cases hea : e a with
    | inl i₁ =>
      cases heb : e b with
      | inl i₂ =>
        have hi : i₁ ≠ i₂ := fun h ↦ heab (by simp [hea, heb, h])
        exact Or.inr (by simpa [hv a, hv b, hea, heb] using hu.inner_eq_zero hi)
      | inr j₂ =>
        exact Or.inl (by simp [block, hea, heb])
    | inr j₁ =>
      cases heb : e b with
      | inl i₂ =>
        exact Or.inl (by simp [block, hea, heb])
      | inr j₂ =>
        have hj : j₁ ≠ j₂ := fun h ↦ heab (by simp [hea, heb, h])
        exact Or.inr (by simpa [hv a, hv b, hea, heb] using hw.inner_eq_zero hj)
  · intro a
    rw [hv a]
    cases e a with
    | inl i => exact hu.norm_eq_one i
    | inr j => exact hw.norm_eq_one j

end DirectSumSplit

/-! ### Algebraic coding of coordinate-plane Hadamard atoms in order 6 -/

section CoordAtoms

/-- Algebraic code for computational basis vectors (`Sum.inl k`) and coordinate-plane Hadamard
pair vectors (`Sum.inr ((i, j), true)` for `+` and `Sum.inr ((i, j), false)` for `-`) in
dimension `6`. -/
abbrev CoordAtom6 := Fin 6 ⊕ ((Fin 6 × Fin 6) × Bool)

/-- Map a coordinate-plane atom `c : CoordAtom6` to its unit vector in
`EuclideanSpace ℂ (Fin 6)`: `Sum.inl k` maps to `ket6 k`, `Sum.inr ((i, j), true)` maps to
`pVec i j`, and `Sum.inr ((i, j), false)` maps to `qVec i j`. -/
noncomputable def atomVec6 : CoordAtom6 → EuclideanSpace ℂ (Fin 6)
  | Sum.inl k => ket6 k
  | Sum.inr ((i, j), true) => pVec i j
  | Sum.inr ((i, j), false) => qVec i j

/-- Definitional unfolding of `atomVec6`. -/
lemma atomVec6_def (c : CoordAtom6) :
    atomVec6 c = match c with
      | Sum.inl k => ket6 k
      | Sum.inr ((i, j), true) => pVec i j
      | Sum.inr ((i, j), false) => qVec i j :=
  rfl

/-- Evaluation of `atomVec6` on a computational basis atom `Sum.inl k`. -/
@[simp, grind =]
lemma atomVec6_inl (k : Fin 6) :
    atomVec6 (Sum.inl k) = ket6 k :=
  rfl

/-- Evaluation of `atomVec6` on a `+` Hadamard-pair atom `Sum.inr ((i, j), true)`. -/
@[simp, grind =]
lemma atomVec6_inr_true (i j : Fin 6) :
    atomVec6 (Sum.inr ((i, j), true)) = pVec i j :=
  rfl

/-- Evaluation of `atomVec6` on a `-` Hadamard-pair atom `Sum.inr ((i, j), false)`. -/
@[simp, grind =]
lemma atomVec6_inr_false (i j : Fin 6) :
    atomVec6 (Sum.inr ((i, j), false)) = qVec i j :=
  rfl

/-- The coordinate support block of an atom `c : CoordAtom6` as a `Finset (Fin 6)`. -/
def atomBlock6 : CoordAtom6 → Finset (Fin 6)
  | Sum.inl k => {k}
  | Sum.inr ((i, j), _) => {i, j}

/-- Definitional unfolding of `atomBlock6`. -/
lemma atomBlock6_def (c : CoordAtom6) :
    atomBlock6 c = match c with
      | Sum.inl k => {k}
      | Sum.inr ((i, j), _) => {i, j} :=
  rfl

/-- The coordinate support block of `Sum.inl k` is `{k}`. -/
@[simp]
lemma atomBlock6_inl (k : Fin 6) :
    atomBlock6 (Sum.inl k) = {k} :=
  rfl

/-- The coordinate support block of `Sum.inr ((i, j), b)` is `{i, j}`. -/
@[simp]
lemma atomBlock6_inr (i j : Fin 6) (b : Bool) :
    atomBlock6 (Sum.inr ((i, j), b)) = {i, j} :=
  rfl

/-- Validity predicate for coordinate-plane atoms: computational basis atoms are always valid,
and Hadamard-pair coordinate indices `(i, j)` must satisfy `i < j`. -/
def IsValidAtom6 : CoordAtom6 → Prop
  | Sum.inl _ => True
  | Sum.inr ((i, j), _) => i < j

/-- Definitional unfolding of `IsValidAtom6`. -/
lemma isValidAtom6_def (c : CoordAtom6) :
    IsValidAtom6 c ↔ match c with
      | Sum.inl _ => True
      | Sum.inr ((i, j), _) => i < j :=
  Iff.rfl

/-- Every computational basis atom `Sum.inl k` is valid. -/
@[simp]
lemma isValidAtom6_inl (k : Fin 6) : IsValidAtom6 (Sum.inl k) :=
  trivial

/-- A coordinate-plane Hadamard atom `Sum.inr ((i, j), b)` is valid if and only if `i < j`. -/
@[simp]
lemma isValidAtom6_inr (i j : Fin 6) (b : Bool) :
    IsValidAtom6 (Sum.inr ((i, j), b)) ↔ i < j :=
  Iff.rfl

/-- Decidability of `IsValidAtom6`. -/
instance instDecidablePredIsValidAtom6 : DecidablePred IsValidAtom6
  | Sum.inl _ => isTrue trivial
  | Sum.inr ((i, j), _) => inferInstanceAs (Decidable (i < j))

/-- Two coordinate-plane atoms are compatible when their coordinate support blocks are disjoint
or they are the `+` and `-` Hadamard vectors on the same coordinate pair `(i, j)`. -/
def AreCompatibleAtoms6 (c₁ c₂ : CoordAtom6) : Prop :=
  Disjoint (atomBlock6 c₁) (atomBlock6 c₂) ∨
    ∃ i j b₁ b₂, c₁ = Sum.inr ((i, j), b₁) ∧ c₂ = Sum.inr ((i, j), b₂) ∧ b₁ ≠ b₂

/-- Definitional unfolding of `AreCompatibleAtoms6`. -/
lemma areCompatibleAtoms6_def (c₁ c₂ : CoordAtom6) :
    AreCompatibleAtoms6 c₁ c₂ ↔
      Disjoint (atomBlock6 c₁) (atomBlock6 c₂) ∨
        ∃ i j b₁ b₂, c₁ = Sum.inr ((i, j), b₁) ∧ c₂ = Sum.inr ((i, j), b₂) ∧ b₁ ≠ b₂ :=
  Iff.rfl

/-- Decidability of `AreCompatibleAtoms6`. -/
instance instDecidableAreCompatibleAtoms6 (c₁ c₂ : CoordAtom6) :
    Decidable (AreCompatibleAtoms6 c₁ c₂) :=
  match c₁, c₂ with
  | Sum.inl k₁, Sum.inl k₂ =>
      decidable_of_iff (k₁ ≠ k₂) (by simp [AreCompatibleAtoms6])
  | Sum.inl k, Sum.inr ((i, j), _) =>
      decidable_of_iff (k ≠ i ∧ k ≠ j) (by simp [AreCompatibleAtoms6])
  | Sum.inr ((i, j), _), Sum.inl k =>
      decidable_of_iff (k ≠ i ∧ k ≠ j) (by simp [AreCompatibleAtoms6])
  | Sum.inr ((i₁, j₁), b₁), Sum.inr ((i₂, j₂), b₂) =>
      decidable_of_iff
        ((i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂) ∨ (i₁ = i₂ ∧ j₁ = j₂ ∧ b₁ ≠ b₂))
        (by
          simp only [AreCompatibleAtoms6, atomBlock6_inr, Finset.disjoint_insert_left,
            Finset.mem_insert, Finset.mem_singleton, not_or, Finset.disjoint_singleton_left,
            Sum.inr.injEq, Prod.mk.injEq]
          constructor
          · rintro (h | ⟨rfl, rfl, hb⟩)
            · exact Or.inl ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
            · exact Or.inr ⟨i₁, j₁, b₁, b₂, ⟨⟨rfl, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, hb⟩
          · rintro (h | ⟨i, j, b₁', b₂', ⟨⟨rfl, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, hb⟩)
            · exact Or.inl ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
            · exact Or.inr ⟨rfl, rfl, hb⟩)

/-- A family `fun a ↦ atomVec6 (f a)` indexed by `Fin 6` is orthonormal whenever every atom
`f a` is valid and every pair of distinct indices has compatible atoms. -/
theorem orthonormal_atomVec6 {f : Fin 6 → CoordAtom6}
    (hvalid : ∀ a, IsValidAtom6 (f a))
    (hcompat : ∀ a b, a ≠ b → AreCompatibleAtoms6 (f a) (f b)) :
    Orthonormal ℂ (fun a ↦ atomVec6 (f a)) := by
  refine orthonormal_of_disjoint_blocks (fun a ↦ atomBlock6 (f a)) ?_ ?_ ?_
  · intro a k hk
    rcases hc : f a with m | ⟨⟨i, j⟩, b⟩
    · simp only [hc, atomBlock6_inl, Finset.mem_singleton] at hk
      simp [hk]
    · simp only [hc, atomBlock6_inr, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      cases b <;> simp [hk.1, hk.2]
  · intro a b hab
    rcases hcompat a b hab with hdisj | ⟨i, j, b₁, b₂, ha, hb, hne⟩
    · exact Or.inl hdisj
    · refine Or.inr ?_
      have hij : i ≠ j := ne_of_lt (by simpa [ha] using hvalid a)
      rw [ha, hb]
      cases b₁ <;> cases b₂
      · exact absurd rfl hne
      · exact inner_qVec_pVec hij
      · exact inner_pVec_qVec hij
      · exact absurd rfl hne
  · intro a
    have hv := hvalid a
    rcases hc : f a with m | ⟨⟨i, j⟩, b⟩
    · simp
    · rw [hc, isValidAtom6_inr] at hv
      have hij : i ≠ j := ne_of_lt hv
      cases b
      · simp [norm_qVec hij]
      · simp [norm_pVec hij]

private lemma not_phaseEquiv_atomVec6_of_ne {c₁ c₂ : CoordAtom6}
    (h₁ : IsValidAtom6 c₁) (h₂ : IsValidAtom6 c₂) (hne : c₁ ≠ c₂) :
    ¬ PhaseEquiv (atomVec6 c₁) (atomVec6 c₂) := by
  rcases c₁ with k₁ | ⟨⟨i₁, j₁⟩, b₁⟩ <;> rcases c₂ with k₂ | ⟨⟨i₂, j₂⟩, b₂⟩
  · have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
    exact not_phaseEquiv_of_inner_eq_zero (norm_ket6 k₂) (by simp [inner_ket6, hk])
  · have hij : i₂ ≠ j₂ := ne_of_lt h₂
    cases b₂
    · exact not_phaseEquiv_single_hadamardMinus hij
    · exact not_phaseEquiv_single_hadamardPlus hij
  · have hij : i₁ ≠ j₁ := ne_of_lt h₁
    cases b₁
    · exact not_phaseEquiv_hadamardMinus_single hij
    · exact not_phaseEquiv_hadamardPlus_single hij
  · rcases eq_or_ne (i₁, j₁) (i₂, j₂) with hp | hp
    · cases hp
      have hij : i₁ ≠ j₁ := ne_of_lt h₁
      cases b₁ <;> cases b₂
      · exact absurd rfl hne
      · exact not_phaseEquiv_hadamardMinus_hadamardPlus hij
      · exact not_phaseEquiv_hadamardPlus_hadamardMinus hij
      · exact absurd rfl hne
    · cases b₁ <;> cases b₂
      · exact not_phaseEquiv_hadamardMinus_hadamardMinus h₁ h₂ hp
      · exact not_phaseEquiv_hadamardMinus_hadamardPlus_of_ne h₁ h₂ hp
      · exact not_phaseEquiv_hadamardPlus_hadamardMinus_of_ne h₁ h₂ hp
      · exact not_phaseEquiv_hadamardPlus_hadamardPlus h₁ h₂ hp

/-- An injective family `g : Fin m → CoordAtom6` of valid atoms maps to pairwise globally
phase-inequivalent vectors `atomVec6 (g a)`. -/
theorem pairwise_not_phaseEquiv_atomVec6 {m : ℕ} {g : Fin m → CoordAtom6}
    (hvalid : ∀ a, IsValidAtom6 (g a)) (hinj : Function.Injective g) :
    Pairwise fun a b ↦ ¬ PhaseEquiv (atomVec6 (g a)) (atomVec6 (g b)) :=
  fun _ _ hab ↦ not_phaseEquiv_atomVec6_of_ne (hvalid _) (hvalid _) (hinj.ne hab)

/-- If every entry `Φ i j` of a `QLS 6` equals `atomVec6 (grid i j)` and the entries of `grid`
coincide as a set with an injective `m`-element family `list` of valid atoms, then
`qlsCard Φ = m`. -/
theorem qlsCard_eq_of_atomCodes {m : ℕ} (Φ : QLS 6) (grid : Fin 6 → Fin 6 → CoordAtom6)
    (list : Fin m → CoordAtom6) (hgrid : ∀ i j, Φ i j = atomVec6 (grid i j))
    (hvalid : ∀ a, IsValidAtom6 (list a)) (hinj : Function.Injective list)
    (hcover : ∀ i j, ∃ a, grid i j = list a) (hmem : ∀ a, ∃ i j, grid i j = list a) :
    qlsCard Φ = m := by
  rw [qlsCard_def]
  refine QuantumLatinSquare.card_eq_of_list Φ (fun a ↦ atomVec6 (list a)) ?_ ?_
    (pairwise_not_phaseEquiv_atomVec6 hvalid hinj)
  · intro i j
    obtain ⟨a, ha⟩ := hcover i j
    exact ⟨a, by rw [hgrid i j, ha]⟩
  · intro a
    obtain ⟨i, j, hij⟩ := hmem a
    exact ⟨i, j, by rw [hgrid i j, hij]⟩

end CoordAtoms

end Papers.arxiv_2605_15540
