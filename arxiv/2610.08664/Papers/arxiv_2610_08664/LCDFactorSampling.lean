module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Coding.HollowCodeMass
public import PaperLib.InformationTheory.Coding.LCDCodeMass
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import PaperLib.Algebra.BigOperators.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Code Counting Restatements, the LCD Factor, and Uniform LCD Sampling

Formalizes Sections 2.2, 3.1.1, and 3.3.1 of Albrecht–Benčina–Lai (`arXiv:2610.08664v1`):

1. **Code and generator-matrix sets (§2.2)**: `CodeSet`, `HollowCodeSet`, `TypedHollowCodeSet`,
   `LCDCodeSet`, `FullRankMat`, `HollowMatSet`, `TypedHollowMatSet`, the $\mathrm{GL}_k$-fiber
   bijection `fiberEquivGL`, uniform distributions `unifFullRankPMF`, `hollowMatPMF`, and
   `typedHollowMatPMF`, and paper-faithful counting restatements `prop_count_lcd*` and
   `prop_count_hollow*`.
2. **The LCD factor and erratum (§3.1.1)**: `lcdFactor`, `lcdProb`, duality symmetry, the four
   exact product regimes, the unconditional bound `1 / 2 ≤ lcdProb K n k`, the sharp criterion
   `lcdFactor_le_lcdProb_iff` (`↔ ¬ (n = 2 ∧ k = 1 ∧ IsSquare (-1 : K))`), and the `ZMod 5`
   counterexample at `(n, k) = (2, 1)` (`2 / 3 < 3 / 4`). All proofs use standard Lean axioms.

## Source correspondence & errata

* `self-orthogonal.tex` (`arXiv:2610.08664v1`):
  `\label{sec:prelim:codes}`, `\label{prop:count:lcd}`, `\label{prop:count:hollow}`,
  `\label{lem:prob-hull}`, `\label{def:lcd-factor}`, `\label{cor:prob-hull}`.
* **Erratum**: `\label{lem:prob-hull}` and `\label{cor:prob-hull}` omit $(1 - q^{-k})$ in the
  $k$ odd, $n$ even regime; at $(n, k) = (2, 1)$ with $-1 \in K$ a square (e.g. `ZMod 5`),
  $p_{2,1,q}^0 = \frac{q-1}{q+1} < \gamma_q$ (`2 / 3 < 3 / 4`). Both the sharp criterion and
  the unconditional bound `1 / 2 ≤ lcdProb` are proved below.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open Matrix Submodule
open scoped Matrix BigOperators ENNReal NNReal
open TauCeti (LinearCode)

/-! ### 1. Code Sets, Full-Rank Generator Matrices, and Uniform Distributions -/

section CodeAndMatrixSets

/-- The finset $\mathcal{X}_{n,k,q}$ of all $[n, k]$-linear codes in $K^n$. -/
def CodeSet (K : Type*) [Field K] [Fintype K] (n k : ℕ) : Finset (Submodule K (Fin n → K)) :=
  by classical exact Finset.univ.filter fun C ↦ Module.finrank K C = k

/-- Membership characterization for `CodeSet`. -/
@[simp] theorem mem_codeSet {K : Type*} [Field K] [Fintype K] {n k : ℕ}
    {C : Submodule K (Fin n → K)} : C ∈ CodeSet K n k ↔ Module.finrank K C = k := by
  classical simp [CodeSet]

/-- The finset $\mathcal{X}_{n,k,q}^h$ of $[n, k]$-linear codes in $K^n$ with hull dimension
$h$. -/
def HollowCodeSet (K : Type*) [Field K] [Fintype K] (n k h : ℕ) :
    Finset (Submodule K (Fin n → K)) := by
  classical
  exact Finset.univ.filter fun C ↦ Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h

/-- Membership characterization for `HollowCodeSet`. -/
@[simp] theorem mem_hollowCodeSet {K : Type*} [Field K] [Fintype K] {n k h : ℕ}
    {C : Submodule K (Fin n → K)} : C ∈ HollowCodeSet K n k h ↔
      Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h := by
  classical simp [HollowCodeSet]

/-- The finset $\mathcal{X}_{n,k,q}^{\chi, h}$ of $[n, k]$-linear codes in $K^n$ with hull
dimension $h$ and Euclidean square class $\chi$. -/
def TypedHollowCodeSet (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)] (n k h : ℕ)
    (χ : ℤ) : Finset (Submodule K (Fin n → K)) := by
  classical exact Finset.univ.filter fun C ↦
    Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h ∧ C.euclideanSquareClass = χ

/-- Membership characterization for `TypedHollowCodeSet`. -/
@[simp] theorem mem_typedHollowCodeSet {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)]
    {n k h : ℕ} {χ : ℤ} {C : Submodule K (Fin n → K)} : C ∈ TypedHollowCodeSet K n k h χ ↔
      Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h ∧
        C.euclideanSquareClass = χ := by
  classical simp [TypedHollowCodeSet]

/-- The finset $\mathcal{X}_{n,k,q}^0$ of all $[n, k]$-linear LCD codes in $K^n$. -/
def LCDCodeSet (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    Finset (Submodule K (Fin n → K)) :=
  by classical exact Finset.univ.filter fun C ↦ Module.finrank K C = k ∧ C.IsLCD

/-- Membership characterization for `LCDCodeSet`. -/
@[simp] theorem mem_lcdCodeSet {K : Type*} [Field K] [Fintype K] {n k : ℕ}
    {C : Submodule K (Fin n → K)} : C ∈ LCDCodeSet K n k ↔ Module.finrank K C = k ∧ C.IsLCD := by
  classical simp [LCDCodeSet]

/-- `LCDCodeSet K n k` coincides with `HollowCodeSet K n k 0`. -/
theorem lcdCodeSet_eq_hollowCodeSet_zero (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    LCDCodeSet K n k = HollowCodeSet K n k 0 := by
  ext C; simp [Submodule.finrank_eq_zero, Submodule.euclideanHull_eq_bot_iff_isLCD]

/-- Self-orthogonal codes ($h = k$) have square class $+1$, so `TypedHollowCodeSet K n k k (-1)`
is empty. -/
theorem typedHollowCodeSet_selfOrthogonal_neg_one_eq_empty (K : Type*) [Field K] [Fintype K]
    [Invertible (2 : K)] (n k : ℕ) : TypedHollowCodeSet K n k k (-1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro C hC
  rcases mem_typedHollowCodeSet.mp hC with ⟨hdim, hhull, hχ⟩
  have h1 := Submodule.euclideanSquareClass_of_isSelfOrthogonal
    (Submodule.euclideanHull_eq_self_iff_isSelfOrthogonal.mp
      (Submodule.eq_of_le_of_finrank_eq C.euclideanHull_le_self (hhull.trans hdim.symm)))
  omega

/-- The subtype of full-row-rank $k \times n$ matrices over $K$. -/
abbrev FullRankMat (K : Type*) [Field K] (n k : ℕ) : Type _ :=
  {A : Matrix (Fin k) (Fin n) K // LinearIndependent K A.row}

/-- The subtype of full-row-rank $k \times n$ matrices generating an $h$-hollow code. -/
abbrev HollowMatSet (K : Type*) [Field K] (n k h : ℕ) : Type _ :=
  {A : Matrix (Fin k) (Fin n) K //
    LinearIndependent K A.row ∧ Module.finrank K A.generatedBy.euclideanHull = h}

/-- The subtype of full-row-rank $k \times n$ matrices generating an $h$-hollow code of square
class $\chi$. -/
abbrev TypedHollowMatSet (K : Type*) [Field K] [Finite K] [Invertible (2 : K)] (n k h : ℕ)
    (χ : ℤ) : Type _ :=
  {A : Matrix (Fin k) (Fin n) K // LinearIndependent K A.row ∧
    Module.finrank K A.generatedBy.euclideanHull = h ∧ A.generatedBy.euclideanSquareClass = χ}

/-- The finset of full-row-rank $k \times n$ matrices over $K$. -/
def fullRankMatFinset (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    Finset (Matrix (Fin k) (Fin n) K) :=
  by classical exact Finset.univ.filter fun A ↦ LinearIndependent K A.row

/-- Membership characterization for `fullRankMatFinset`. -/
@[simp] theorem mem_fullRankMatFinset {K : Type*} [Field K] [Fintype K] {n k : ℕ}
    {A : Matrix (Fin k) (Fin n) K} : A ∈ fullRankMatFinset K n k ↔ LinearIndependent K A.row := by
  classical simp [fullRankMatFinset]

/-- The finset of full-row-rank $k \times n$ matrices generating an $h$-hollow code. -/
def hollowMatFinset (K : Type*) [Field K] [Fintype K] (n k h : ℕ) :
    Finset (Matrix (Fin k) (Fin n) K) := by
  classical
  exact Finset.univ.filter fun A ↦
    LinearIndependent K A.row ∧ Module.finrank K A.generatedBy.euclideanHull = h

/-- Membership characterization for `hollowMatFinset`. -/
@[simp] theorem mem_hollowMatFinset {K : Type*} [Field K] [Fintype K] {n k h : ℕ}
    {A : Matrix (Fin k) (Fin n) K} : A ∈ hollowMatFinset K n k h ↔
      LinearIndependent K A.row ∧ Module.finrank K A.generatedBy.euclideanHull = h := by
  classical simp [hollowMatFinset]

/-- The finset of full-row-rank $k \times n$ matrices generating an $h$-hollow code of square
class $\chi$. -/
def typedHollowMatFinset (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)] (n k h : ℕ)
    (χ : ℤ) : Finset (Matrix (Fin k) (Fin n) K) := by
  classical exact Finset.univ.filter fun A ↦ LinearIndependent K A.row ∧
    Module.finrank K A.generatedBy.euclideanHull = h ∧ A.generatedBy.euclideanSquareClass = χ

/-- Membership characterization for `typedHollowMatFinset`. -/
@[simp] theorem mem_typedHollowMatFinset {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)]
    {n k h : ℕ} {χ : ℤ} {A : Matrix (Fin k) (Fin n) K} :
    A ∈ typedHollowMatFinset K n k h χ ↔ LinearIndependent K A.row ∧
      Module.finrank K A.generatedBy.euclideanHull = h ∧
        A.generatedBy.euclideanSquareClass = χ := by
  classical simp [typedHollowMatFinset]

private lemma card_filter_natCard {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {a : α // P a} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Cardinality comparison between `CodeSet` and `Nat.card`. -/
theorem card_codeSet_eq_natCard (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    (CodeSet K n k).card = Nat.card {C : Submodule K (Fin n → K) // Module.finrank K C = k} := by
  classical rw [CodeSet, Finset.filter_congr_decidable, card_filter_natCard]

/-- Cardinality comparison between `LCDCodeSet` and `Nat.card`. -/
theorem card_lcdCodeSet_eq_natCard (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    (LCDCodeSet K n k).card =
      Nat.card {C : Submodule K (Fin n → K) // Module.finrank K C = k ∧ C.IsLCD} := by
  classical rw [LCDCodeSet, Finset.filter_congr_decidable, card_filter_natCard]

/-- Cardinality comparison between `HollowCodeSet` and `Nat.card`. -/
theorem card_hollowCodeSet_eq_natCard (K : Type*) [Field K] [Fintype K] (n k h : ℕ) :
    (HollowCodeSet K n k h).card = Nat.card {C : Submodule K (Fin n → K) //
      Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h} := by
  classical rw [HollowCodeSet, Finset.filter_congr_decidable, card_filter_natCard]

/-- Cardinality comparison between `TypedHollowCodeSet` and `Nat.card`. -/
theorem card_typedHollowCodeSet_eq_natCard (K : Type*) [Field K] [Fintype K]
    [Invertible (2 : K)] (n k h : ℕ) (χ : ℤ) :
    (TypedHollowCodeSet K n k h χ).card = Nat.card {C : Submodule K (Fin n → K) //
      Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h ∧
        C.euclideanSquareClass = χ} := by
  classical rw [TypedHollowCodeSet, Finset.filter_congr_decidable, card_filter_natCard]

/-- Cardinality comparison between `fullRankMatFinset` and `Nat.card (FullRankMat K n k)`. -/
theorem card_fullRankMatFinset_eq_natCard (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    (fullRankMatFinset K n k).card = Nat.card (FullRankMat K n k) := by
  classical rw [fullRankMatFinset, Finset.filter_congr_decidable, card_filter_natCard]

/-- Cardinality comparison between `hollowMatFinset` and `Nat.card (HollowMatSet K n k h)`. -/
theorem card_hollowMatFinset_eq_natCard (K : Type*) [Field K] [Fintype K] (n k h : ℕ) :
    (hollowMatFinset K n k h).card = Nat.card (HollowMatSet K n k h) := by
  classical rw [hollowMatFinset, Finset.filter_congr_decidable, card_filter_natCard]

/-- Cardinality comparison between `typedHollowMatFinset` and `Nat.card` of `TypedHollowMatSet`. -/
theorem card_typedHollowMatFinset_eq_natCard (K : Type*) [Field K] [Fintype K]
    [Invertible (2 : K)] (n k h : ℕ) (χ : ℤ) :
    (typedHollowMatFinset K n k h χ).card = Nat.card (TypedHollowMatSet K n k h χ) := by
  classical rw [typedHollowMatFinset, Finset.filter_congr_decidable, card_filter_natCard]

private lemma finrank_generatedBy_of_linearIndependent {K : Type*} [Field K] {n k : ℕ}
    {A : Matrix (Fin k) (Fin n) K} (hli : LinearIndependent K A.row) :
    Module.finrank K A.generatedBy = k := by
  simpa using (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy A) hli).symm

private lemma row_mul_eq_vecMul {K : Type*} [CommRing K] {k m n : ℕ}
    (M : Matrix (Fin k) (Fin m) K) (G : Matrix (Fin m) (Fin n) K) (i : Fin k) :
    (M * G).row i = M.row i ᵥ* G := by
  ext j; simp [Matrix.row, Matrix.mul_apply, Matrix.vecMul_eq_sum]

private lemma changeBasis_mul {K : Type*} [Field K] {n k : ℕ} {C : Submodule K (Fin n → K)}
    (G G' : Matrix (Fin k) (Fin n) K) (hG : G.generatedBy = C) (hliG : LinearIndependent K G.row)
    (hG' : ∀ i, G'.row i ∈ C) :
    let e := ((LinearCode.isGeneratorMatrix_def C G).mpr hG).encodingEquiv hliG
    (Matrix.of fun i ↦ (e.symm ⟨G'.row i, hG' i⟩ : Fin k → K)) * G = G' := by
  intro e; ext i j
  have hv := ((LinearCode.isGeneratorMatrix_def C G).mpr hG).coe_encodingEquiv_apply hliG
    (e.symm ⟨G'.row i, hG' i⟩)
  change (e (e.symm ⟨G'.row i, hG' i⟩) : Fin n → K) = _ at hv
  simpa [Matrix.mul_apply, Matrix.vecMul_eq_sum] using (congrFun hv j).symm

/-- For every $[n, k]$-linear code $C$, the fiber of full-row-rank $k \times n$ generator matrices
of $C$ is in explicit bijection with $\mathrm{GL}_k(K)$. -/
def fiberEquivGL {K : Type*} [Field K] {n k : ℕ} (C : Submodule K (Fin n → K))
    (hC : Module.finrank K C = k) :
    GL (Fin k) K ≃ {A : FullRankMat K n k // A.1.generatedBy = C} := by
  classical
  let G₀_ex := LinearCode.exists_isGeneratorMatrix C
  let σ : Fin k ≃ Fin (Module.finrank K C) := finCongr hC.symm
  let G₀ : Matrix (Fin k) (Fin n) K := G₀_ex.choose.submatrix σ id
  have hG₀_gen : G₀.generatedBy = C := by
    change (G₀_ex.choose.submatrix σ id).generatedBy = C
    rw [Matrix.generatedBy_submatrix_rows_eq_of_surjective _ _ σ.surjective]
    exact (LinearCode.isGeneratorMatrix_def C _).mp G₀_ex.choose_spec.1
  have hG₀_li : LinearIndependent K G₀.row := G₀_ex.choose_spec.2.comp _ σ.injective
  let e₀ := ((LinearCode.isGeneratorMatrix_def C G₀).mpr hG₀_gen).encodingEquiv hG₀_li
  have hcancel : ∀ {G : Matrix (Fin k) (Fin n) K} (_ : LinearIndependent K G.row)
      {M N : Matrix (Fin k) (Fin k) K}, M * G = N * G → M = N := fun hli M N hMN ↦ by
    ext i j; have hi := congrArg (fun X : Matrix (Fin k) (Fin n) K ↦ X.row i) hMN
    rw [row_mul_eq_vecMul, row_mul_eq_vecMul] at hi
    exact congrFun (Matrix.vecMul_injective_iff.mpr hli hi) j
  have hgen_mul : ∀ U : GL (Fin k) K, ((U : Matrix (Fin k) (Fin k) K) * G₀).generatedBy = C :=
    fun U ↦ by rw [Matrix.generatedBy_mul_eq_of_isUnit _ _ ⟨U, rfl⟩, hG₀_gen]
  have hmem : ∀ {G : Matrix (Fin k) (Fin n) K}, G.generatedBy = C → ∀ i, G.row i ∈ C :=
    fun {G} hG i ↦ by have h := Matrix.row_mem_generatedBy G i; rwa [hG] at h
  exact
    { toFun := fun U ↦ ⟨⟨(U : Matrix (Fin k) (Fin k) K) * G₀,
        Matrix.vecMul_injective_iff.mp fun a b hab ↦ by
          have h1 : (a ᵥ* (U : Matrix (Fin k) (Fin k) K)) ᵥ* G₀ =
              (b ᵥ* (U : Matrix (Fin k) (Fin k) K)) ᵥ* G₀ := by
            simpa [Matrix.vecMul_vecMul] using hab
          simpa [Matrix.vecMul_vecMul] using congrArg (· ᵥ* (U⁻¹ : Matrix (Fin k) (Fin k) K))
            (Matrix.vecMul_injective_iff.mpr hG₀_li h1)⟩, hgen_mul U⟩
      invFun := fun A ↦
        let eA := ((LinearCode.isGeneratorMatrix_def C A.1.1).mpr A.2).encodingEquiv A.1.2
        let U := Matrix.of fun i ↦ (e₀.symm ⟨A.1.1.row i, hmem A.2 i⟩ : Fin k → K)
        let V := Matrix.of fun i ↦ (eA.symm ⟨G₀.row i, hmem hG₀_gen i⟩ : Fin k → K)
        have hUG : U * G₀ = A.1.1 := changeBasis_mul G₀ A.1.1 hG₀_gen hG₀_li (hmem A.2)
        have hVA : V * A.1.1 = G₀ := changeBasis_mul A.1.1 G₀ A.2 A.1.2 (hmem hG₀_gen)
        ⟨U, V, hcancel A.1.2 (by rw [Matrix.mul_assoc, hVA, hUG, Matrix.one_mul]),
          hcancel hG₀_li (by rw [Matrix.mul_assoc, hUG, hVA, Matrix.one_mul])⟩
      left_inv := fun U ↦ Units.ext <| hcancel hG₀_li <|
        changeBasis_mul G₀ _ hG₀_gen hG₀_li (hmem (hgen_mul U))
      right_inv := fun A ↦ Subtype.ext <| Subtype.ext <|
        changeBasis_mul G₀ A.1.1 hG₀_gen hG₀_li (hmem A.2) }

private lemma natCard_fullRankMat_filter {K : Type*} [Field K] {n k : ℕ}
    (P : Submodule K (Fin n → K) → Prop) :
    Nat.card {A : FullRankMat K n k // P A.1.generatedBy} =
      Nat.card {C : Submodule K (Fin n → K) // Module.finrank K C = k ∧ P C} *
        Nat.card (GL (Fin k) K) := by
  let S := {C : Submodule K (Fin n → K) // Module.finrank K C = k ∧ P C}
  have hsig : {A : FullRankMat K n k // P A.1.generatedBy} ≃
      Σ C : S, {A : FullRankMat K n k // A.1.generatedBy = C.1} :=
    ⟨fun A ↦ ⟨⟨A.1.1.generatedBy, finrank_generatedBy_of_linearIndependent A.1.2, A.2⟩,
        ⟨A.1, rfl⟩⟩,
      fun ⟨C, A⟩ ↦ ⟨A.1, by have h := C.2.2; rwa [← A.2] at h⟩,
      fun _ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, hA⟩⟩ ↦ by dsimp at hA; subst hA; rfl⟩
  have hprod : (Σ C : S, {A : FullRankMat K n k // A.1.generatedBy = C.1}) ≃
      S × GL (Fin k) K := Equiv.sigmaEquivProdOfEquiv fun C ↦ (fiberEquivGL C.1 C.2.1).symm
  rw [Nat.card_congr hsig, Nat.card_congr hprod, Nat.card_prod]

/-- Total number of full-row-rank $k \times n$ matrices over $K$. -/
theorem natCard_fullRankMat_eq_card_codeSet_mul_card_GL (K : Type*) [Field K] [Fintype K]
    (n k : ℕ) :
    Nat.card (FullRankMat K n k) = (CodeSet K n k).card * Nat.card (GL (Fin k) K) := by
  rw [Nat.card_congr (⟨fun A ↦ ⟨A, trivial⟩, (·.1), fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      FullRankMat K n k ≃ {A : FullRankMat K n k // True}),
    natCard_fullRankMat_filter (P := fun _ ↦ True),
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ ⟨(·.1), fun h ↦ ⟨h, trivial⟩⟩),
    card_codeSet_eq_natCard]

/-- Number of full-row-rank $k \times n$ matrices generating an LCD code. -/
theorem natCard_lcdMat_eq_card_lcdCodeSet_mul_card_GL (K : Type*) [Field K] [Fintype K]
    (n k : ℕ) : Nat.card {A : FullRankMat K n k // A.1.generatedBy.IsLCD} =
      (LCDCodeSet K n k).card * Nat.card (GL (Fin k) K) := by
  rw [natCard_fullRankMat_filter (P := fun C ↦ C.IsLCD), card_lcdCodeSet_eq_natCard]

/-- Number of full-row-rank $k \times n$ matrices generating an $h$-hollow code. -/
theorem natCard_hollowMatSet_eq_card_hollowCodeSet_mul_card_GL (K : Type*) [Field K] [Fintype K]
    (n k h : ℕ) :
    Nat.card (HollowMatSet K n k h) = (HollowCodeSet K n k h).card * Nat.card (GL (Fin k) K) := by
  rw [Nat.card_congr (⟨fun A ↦ ⟨⟨A.1, A.2.1⟩, A.2.2⟩, fun A ↦ ⟨A.1.1, A.1.2, A.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : HollowMatSet K n k h ≃
      {A : FullRankMat K n k // Module.finrank K A.1.generatedBy.euclideanHull = h}),
    natCard_fullRankMat_filter (P := fun C ↦ Module.finrank K C.euclideanHull = h),
    card_hollowCodeSet_eq_natCard]

/-- Number of full-row-rank $k \times n$ matrices generating an $h$-hollow code of square class
$\chi$. -/
theorem natCard_typedHollowMatSet_eq_card_typedHollowCodeSet_mul_card_GL (K : Type*) [Field K]
    [Fintype K] [Invertible (2 : K)] (n k h : ℕ) (χ : ℤ) :
    Nat.card (TypedHollowMatSet K n k h χ) =
      (TypedHollowCodeSet K n k h χ).card * Nat.card (GL (Fin k) K) := by
  rw [Nat.card_congr (⟨fun A ↦ ⟨⟨A.1, A.2.1⟩, A.2.2⟩, fun A ↦ ⟨A.1.1, A.1.2, A.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : TypedHollowMatSet K n k h χ ≃ {A : FullRankMat K n k //
      Module.finrank K A.1.generatedBy.euclideanHull = h ∧
        A.1.generatedBy.euclideanSquareClass = χ}),
    natCard_fullRankMat_filter
      (P := fun C ↦ Module.finrank K C.euclideanHull = h ∧ C.euclideanSquareClass = χ),
    card_typedHollowCodeSet_eq_natCard]

/-- Explicit product formula for the number of full-row-rank $k \times n$ matrices over $K$. -/
theorem natCard_fullRankMat_eq_prod (K : Type*) [Field K] [Finite K] (n k : ℕ) :
    Nat.card (FullRankMat K n k) = ∏ i ∈ Finset.range k, (Nat.card K ^ n - Nat.card K ^ i) := by
  cases nonempty_fintype K
  rcases le_or_gt k n with hkn | hnk
  · have hcard := card_linearIndependent (K := K) (V := Fin n → K) (k := k)
      (by simpa [Module.finrank_fin_fun] using hkn)
    have heqv : FullRankMat K n k ≃ {s : Fin k → (Fin n → K) // LinearIndependent K s} :=
      Equiv.refl _
    rw [Nat.card_congr heqv, hcard, Module.finrank_fin_fun, ← Nat.card_eq_fintype_card,
      Fin.prod_univ_eq_prod_range (fun j ↦ Nat.card K ^ n - Nat.card K ^ j) k]
  · have hemp : IsEmpty (FullRankMat K n k) := ⟨fun A ↦ by
      have hle := A.2.fintype_card_le_finrank
      rw [Fintype.card_fin, Module.finrank_fin_fun] at hle; omega⟩
    rw [Nat.card_of_isEmpty]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (Nat.sub_self (Nat.card K ^ n))).symm

/-- Rational product formula for `(Nat.card (FullRankMat K n k) : ℚ)` when $k \le n$. -/
theorem natCard_fullRankMat_cast_rat (K : Type*) [Field K] [Finite K] {n k : ℕ} (hk : k ≤ n) :
    (Nat.card (FullRankMat K n k) : ℚ) = (Nat.card K : ℚ) ^ (k * n) *
      ∏ i ∈ Finset.range k, (1 - (Nat.card K : ℚ) ^ (-((n - i : ℕ) : ℤ))) := by
  have hq0 : (Nat.card K : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos (α := K).ne'
  rw [natCard_fullRankMat_eq_prod, Nat.cast_prod]
  have hterm : ∀ i ∈ Finset.range k, ((Nat.card K ^ n - Nat.card K ^ i : ℕ) : ℚ) =
      (Nat.card K : ℚ) ^ n * (1 - (Nat.card K : ℚ) ^ (-((n - i : ℕ) : ℤ))) := fun i hi ↦ by
    have hin : i ≤ n := (Finset.mem_range.mp hi).le.trans hk
    rw [Nat.cast_sub (Nat.pow_le_pow_right Nat.card_pos hin), Nat.cast_pow, Nat.cast_pow,
      _root_.zpow_neg, zpow_natCast]
    field_simp [hq0]; rw [sub_mul, mul_sub, mul_one, ← pow_add, ← pow_add, Nat.add_sub_of_le hin]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← pow_mul, mul_comm n k]

/-- When $k \le n$, `fullRankMatFinset K n k` is nonempty. -/
theorem nonempty_fullRankMatFinset {K : Type*} [Field K] [Fintype K] {n k : ℕ} (hk : k ≤ n) :
    (fullRankMatFinset K n k).Nonempty := by
  rw [← Finset.card_pos, card_fullRankMatFinset_eq_natCard, natCard_fullRankMat_eq_prod]
  exact Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt <| Nat.pow_lt_pow_right
    (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)
    (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)

private lemma map_generatedBy_uniformFinset_filter {K : Type*} [Field K] [Finite K] {n k : ℕ}
    (P : Submodule K (Fin n → K) → Prop) (S : Finset (Matrix (Fin k) (Fin n) K))
    (hS_mem : ∀ A, A ∈ S ↔ LinearIndependent K A.row ∧ P A.generatedBy) (hS_ne : S.Nonempty)
    (Cset : Finset (Submodule K (Fin n → K)))
    (hC_mem : ∀ C, C ∈ Cset ↔ Module.finrank K C = k ∧ P C) (hC_ne : Cset.Nonempty) :
    (PMF.uniformFinset S hS_ne).map Matrix.generatedBy = PMF.uniformFinset Cset hC_ne := by
  classical
  have hS_card : S.card = Cset.card * Nat.card (GL (Fin k) K) := by
    let e1 : S ≃ {A : FullRankMat K n k // P A.1.generatedBy} :=
      ⟨fun A ↦ ⟨⟨A.1, ((hS_mem _).mp A.2).1⟩, ((hS_mem _).mp A.2).2⟩,
        fun A ↦ ⟨A.1.1, (hS_mem _).mpr ⟨A.1.2, A.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e2 : Cset ≃ {C : Submodule K (Fin n → K) // Module.finrank K C = k ∧ P C} :=
      ⟨fun C ↦ ⟨C.1, (hC_mem _).mp C.2⟩, fun C ↦ ⟨C.1, (hC_mem _).mpr C.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e1,
      natCard_fullRankMat_filter, ← Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hfib : ∀ C ∈ Cset, (S.filter fun A ↦ A.generatedBy = C).card = Nat.card (GL (Fin k) K) :=
    fun C hC ↦ by
      have hC' := (hC_mem C).mp hC
      let heqv : S.filter (fun A ↦ A.generatedBy = C) ≃
          {A : FullRankMat K n k // A.1.generatedBy = C} :=
        ⟨fun A ↦ ⟨⟨A.1, ((hS_mem _).mp (Finset.mem_filter.mp A.2).1).1⟩,
            (Finset.mem_filter.mp A.2).2⟩,
          fun A ↦ ⟨A.1.1, Finset.mem_filter.mpr
            ⟨(hS_mem _).mpr ⟨A.1.2, by have h := hC'.2; rwa [← A.2] at h⟩, A.2⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heqv,
        Nat.card_congr (fiberEquivGL C hC'.1).symm]
  ext C
  rw [PMF.map_apply, PMF.uniformFinset_apply, tsum_eq_sum (s := S) fun A hA ↦
    by simp [PMF.uniformFinset_apply_of_notMem hS_ne hA]]
  have hsum : (∑ A ∈ S, if C = A.generatedBy then (PMF.uniformFinset S hS_ne) A else 0) =
      ((S.filter fun A ↦ A.generatedBy = C).card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    by_cases hAC : C = A.generatedBy <;>
      simp [hAC, eq_comm, PMF.uniformFinset_apply_of_mem hS_ne hA]
  change (∑ b ∈ S, if C = b.generatedBy then (PMF.uniformFinset S hS_ne) b else 0) = _
  rw [hsum]
  by_cases hC : C ∈ Cset
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hC), hfib C hC, hS_card, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hC_ne).ne'))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _), mul_one]
  · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hC)]
    have hemp : S.filter (fun A ↦ A.generatedBy = C) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun A hA ↦ by rcases Finset.mem_filter.mp hA with ⟨hAS, rfl⟩; exact hC ((hC_mem _).mpr
        ⟨finrank_generatedBy_of_linearIndependent ((hS_mem _).mp hAS).1, ((hS_mem _).mp hAS).2⟩)
    simp [hemp]

/-- Uniform distribution $\mathsf{U}_{n,k,q}$ on full-row-rank $k \times n$ matrices over $K$. -/
def unifFullRankPMF (K : Type*) [Field K] [Fintype K] (n k : ℕ) (hk : k ≤ n) :
    PMF (Matrix (Fin k) (Fin n) K) :=
  PMF.uniformFinset (fullRankMatFinset K n k) (nonempty_fullRankMatFinset hk)

/-- Definitional expansion of `unifFullRankPMF`. -/
theorem unifFullRankPMF_def (K : Type*) [Field K] [Fintype K] (n k : ℕ) (hk : k ≤ n) :
    unifFullRankPMF K n k hk =
      PMF.uniformFinset (fullRankMatFinset K n k) (nonempty_fullRankMatFinset hk) :=
  unifFullRankPMF.eq_def K n k hk

/-- Evaluation of `unifFullRankPMF` on a full-row-rank matrix. -/
@[simp] theorem unifFullRankPMF_apply_of_mem {K : Type*} [Field K] [Fintype K] {n k : ℕ}
    (hk : k ≤ n) {A : Matrix (Fin k) (Fin n) K} (hA : LinearIndependent K A.row) :
    unifFullRankPMF K n k hk A = ((fullRankMatFinset K n k).card : ℝ≥0∞)⁻¹ := by
  rw [unifFullRankPMF_def, PMF.uniformFinset_apply_of_mem _ (mem_fullRankMatFinset.mpr hA)]

/-- Evaluation of `unifFullRankPMF` outside `fullRankMatFinset`. -/
@[simp] theorem unifFullRankPMF_apply_of_notMem {K : Type*} [Field K] [Fintype K] {n k : ℕ}
    (hk : k ≤ n) {A : Matrix (Fin k) (Fin n) K} (hA : ¬ LinearIndependent K A.row) :
    unifFullRankPMF K n k hk A = 0 := by
  rw [unifFullRankPMF_def, PMF.uniformFinset_apply_of_notMem _ (mt mem_fullRankMatFinset.mp hA)]

/-- Support of `unifFullRankPMF`. -/
@[simp] theorem support_unifFullRankPMF (K : Type*) [Field K] [Fintype K] (n k : ℕ) (hk : k ≤ n) :
    (unifFullRankPMF K n k hk).support = (fullRankMatFinset K n k : Set _) := by
  rw [unifFullRankPMF_def, PMF.support_uniformFinset]

/-- Pushing `unifFullRankPMF` forward under `Matrix.generatedBy` gives uniform on `CodeSet`. -/
theorem map_generatedBy_unifFullRankPMF (K : Type*) [Field K] [Fintype K] (n k : ℕ)
    (hk : k ≤ n) (hCne : (CodeSet K n k).Nonempty) : (unifFullRankPMF K n k hk).map
      Matrix.generatedBy = PMF.uniformFinset (CodeSet K n k) hCne := by
  rw [unifFullRankPMF_def]; exact map_generatedBy_uniformFinset_filter (fun _ ↦ True)
    (fullRankMatFinset K n k) (fun _ ↦ by simp) (nonempty_fullRankMatFinset hk) _
    (fun _ ↦ by simp) hCne

/-- Nonemptiness of `hollowMatFinset` from `Nonempty (HollowMatSet K n k h)`. -/
theorem nonempty_hollowMatFinset {K : Type*} [Field K] [Fintype K] {n k h : ℕ}
    (hne : Nonempty (HollowMatSet K n k h)) : (hollowMatFinset K n k h).Nonempty :=
  ⟨hne.some.1, mem_hollowMatFinset.mpr hne.some.2⟩

/-- Uniform distribution $\mathcal{D}_{n,k,q}^h$ on full-row-rank $k \times n$ matrices
generating an $h$-hollow code over $K$. -/
def hollowMatPMF (K : Type*) [Field K] [Fintype K] (n k h : ℕ)
    (hne : Nonempty (HollowMatSet K n k h)) : PMF (Matrix (Fin k) (Fin n) K) :=
  PMF.uniformFinset (hollowMatFinset K n k h) (nonempty_hollowMatFinset hne)

/-- Definitional expansion of `hollowMatPMF`. -/
theorem hollowMatPMF_def (K : Type*) [Field K] [Fintype K] (n k h : ℕ)
    (hne : Nonempty (HollowMatSet K n k h)) : hollowMatPMF K n k h hne =
      PMF.uniformFinset (hollowMatFinset K n k h) (nonempty_hollowMatFinset hne) :=
  hollowMatPMF.eq_def K n k h hne

/-- Evaluation of `hollowMatPMF` on a matrix in `hollowMatFinset`. -/
@[simp] theorem hollowMatPMF_apply_of_mem {K : Type*} [Field K] [Fintype K] {n k h : ℕ}
    (hne : Nonempty (HollowMatSet K n k h)) {A : Matrix (Fin k) (Fin n) K}
    (hA : LinearIndependent K A.row ∧ Module.finrank K A.generatedBy.euclideanHull = h) :
    hollowMatPMF K n k h hne A = ((hollowMatFinset K n k h).card : ℝ≥0∞)⁻¹ := by
  rw [hollowMatPMF_def, PMF.uniformFinset_apply_of_mem _ (mem_hollowMatFinset.mpr hA)]

/-- Evaluation of `hollowMatPMF` outside `hollowMatFinset`. -/
@[simp] theorem hollowMatPMF_apply_of_notMem {K : Type*} [Field K] [Fintype K] {n k h : ℕ}
    (hne : Nonempty (HollowMatSet K n k h)) {A : Matrix (Fin k) (Fin n) K}
    (hA : ¬ (LinearIndependent K A.row ∧ Module.finrank K A.generatedBy.euclideanHull = h)) :
    hollowMatPMF K n k h hne A = 0 := by
  rw [hollowMatPMF_def, PMF.uniformFinset_apply_of_notMem _ (mt mem_hollowMatFinset.mp hA)]

/-- Support of `hollowMatPMF`. -/
@[simp] theorem support_hollowMatPMF (K : Type*) [Field K] [Fintype K] (n k h : ℕ)
    (hne : Nonempty (HollowMatSet K n k h)) :
    (hollowMatPMF K n k h hne).support = (hollowMatFinset K n k h : Set _) := by
  rw [hollowMatPMF_def, PMF.support_uniformFinset]

/-- Pushing `hollowMatPMF` forward under `Matrix.generatedBy` gives uniform on `HollowCodeSet`. -/
theorem map_generatedBy_hollowMatPMF (K : Type*) [Field K] [Fintype K] (n k h : ℕ)
    (hne : Nonempty (HollowMatSet K n k h)) (hCne : (HollowCodeSet K n k h).Nonempty) :
    (hollowMatPMF K n k h hne).map Matrix.generatedBy =
      PMF.uniformFinset (HollowCodeSet K n k h) hCne := by
  rw [hollowMatPMF_def]; exact map_generatedBy_uniformFinset_filter
    (fun C ↦ Module.finrank K C.euclideanHull = h) (hollowMatFinset K n k h) (fun _ ↦ by simp)
    (nonempty_hollowMatFinset hne) _ (fun _ ↦ by simp) hCne

/-- Nonemptiness of `typedHollowMatFinset` from `Nonempty (TypedHollowMatSet K n k h χ)`. -/
theorem nonempty_typedHollowMatFinset {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)]
    {n k h : ℕ} {χ : ℤ} (hne : Nonempty (TypedHollowMatSet K n k h χ)) :
    (typedHollowMatFinset K n k h χ).Nonempty :=
  ⟨hne.some.1, mem_typedHollowMatFinset.mpr hne.some.2⟩

/-- Uniform distribution $\mathcal{D}_{n,k,q}^{\chi, h}$ on full-row-rank $k \times n$ matrices
generating an $h$-hollow code of square class $\chi$ over $K$. -/
def typedHollowMatPMF (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)] (n k h : ℕ)
    (χ : ℤ) (hne : Nonempty (TypedHollowMatSet K n k h χ)) : PMF (Matrix (Fin k) (Fin n) K) :=
  PMF.uniformFinset (typedHollowMatFinset K n k h χ) (nonempty_typedHollowMatFinset hne)

/-- Definitional expansion of `typedHollowMatPMF`. -/
theorem typedHollowMatPMF_def (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)] (n k h : ℕ)
    (χ : ℤ) (hne : Nonempty (TypedHollowMatSet K n k h χ)) : typedHollowMatPMF K n k h χ hne =
      PMF.uniformFinset (typedHollowMatFinset K n k h χ) (nonempty_typedHollowMatFinset hne) :=
  typedHollowMatPMF.eq_def K n k h χ hne

/-- Evaluation of `typedHollowMatPMF` on a matrix in `typedHollowMatFinset`. -/
@[simp] theorem typedHollowMatPMF_apply_of_mem {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {n k h : ℕ} {χ : ℤ} (hne : Nonempty (TypedHollowMatSet K n k h χ))
    {A : Matrix (Fin k) (Fin n) K} (hA : LinearIndependent K A.row ∧
      Module.finrank K A.generatedBy.euclideanHull = h ∧ A.generatedBy.euclideanSquareClass = χ) :
    typedHollowMatPMF K n k h χ hne A = ((typedHollowMatFinset K n k h χ).card : ℝ≥0∞)⁻¹ := by
  rw [typedHollowMatPMF_def, PMF.uniformFinset_apply_of_mem _ (mem_typedHollowMatFinset.mpr hA)]

/-- Evaluation of `typedHollowMatPMF` outside `typedHollowMatFinset`. -/
@[simp] theorem typedHollowMatPMF_apply_of_notMem {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {n k h : ℕ} {χ : ℤ} (hne : Nonempty (TypedHollowMatSet K n k h χ))
    {A : Matrix (Fin k) (Fin n) K} (hA : ¬ (LinearIndependent K A.row ∧
      Module.finrank K A.generatedBy.euclideanHull = h ∧
        A.generatedBy.euclideanSquareClass = χ)) :
    typedHollowMatPMF K n k h χ hne A = 0 := by
  rw [typedHollowMatPMF_def,
    PMF.uniformFinset_apply_of_notMem _ (mt mem_typedHollowMatFinset.mp hA)]

/-- Support of `typedHollowMatPMF`. -/
@[simp] theorem support_typedHollowMatPMF (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    (n k h : ℕ) (χ : ℤ) (hne : Nonempty (TypedHollowMatSet K n k h χ)) :
    (typedHollowMatPMF K n k h χ hne).support = (typedHollowMatFinset K n k h χ : Set _) := by
  rw [typedHollowMatPMF_def, PMF.support_uniformFinset]

/-- Pushing `typedHollowMatPMF` forward under `Matrix.generatedBy` gives uniform on
`TypedHollowCodeSet`. -/
theorem map_generatedBy_typedHollowMatPMF (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    (n k h : ℕ) (χ : ℤ) (hne : Nonempty (TypedHollowMatSet K n k h χ))
    (hCne : (TypedHollowCodeSet K n k h χ).Nonempty) :
    (typedHollowMatPMF K n k h χ hne).map Matrix.generatedBy =
      PMF.uniformFinset (TypedHollowCodeSet K n k h χ) hCne := by
  rw [typedHollowMatPMF_def]; exact map_generatedBy_uniformFinset_filter
    (fun C ↦ Module.finrank K C.euclideanHull = h ∧ C.euclideanSquareClass = χ)
    (typedHollowMatFinset K n k h χ) (fun _ ↦ by simp) (nonempty_typedHollowMatFinset hne) _
    (fun _ ↦ by simp) hCne

/-- Partition of `HollowCodeSet K n k h` by Euclidean square class $\chi \in \{1, -1\}$. -/
theorem prop_count_hollow_partition (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    (n k h : ℕ) : Disjoint (TypedHollowCodeSet K n k h 1) (TypedHollowCodeSet K n k h (-1)) ∧
      HollowCodeSet K n k h = TypedHollowCodeSet K n k h 1 ∪ TypedHollowCodeSet K n k h (-1) := by
  refine ⟨Finset.disjoint_left.mpr fun C h1 hm1 ↦ ?_, Finset.ext fun C ↦ ?_⟩
  · have := (mem_typedHollowCodeSet.mp h1).2.2; have := (mem_typedHollowCodeSet.mp hm1).2.2
    omega
  · simp only [mem_hollowCodeSet, Finset.mem_union, mem_typedHollowCodeSet]
    exact ⟨fun ⟨hk, hh⟩ ↦ (Submodule.euclideanSquareClass_eq_one_or_neg_one C).elim
      (fun h1 ↦ Or.inl ⟨hk, hh, h1⟩) (fun hm1 ↦ Or.inr ⟨hk, hh, hm1⟩),
      fun hC ↦ hC.elim (fun ⟨hk, hh, _⟩ ↦ ⟨hk, hh⟩) (fun ⟨hk, hh, _⟩ ↦ ⟨hk, hh⟩)⟩

/-- Restatement of the Carlet–Mesnager–Tang–Qi typed LCD mass formula (`prop:count:lcd`). -/
theorem prop_count_lcd_typed (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : k ≤ n) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) :
    ((TypedHollowCodeSet K n k 0 χ).card : ℚ) =
      Submodule.lcdTypedMass (Nat.card K) (quadraticChar K (-1)) n k χ := by
  rw [card_typedHollowCodeSet_eq_natCard, Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    by rw [Submodule.finrank_eq_zero, Submodule.euclideanHull_eq_bot_iff_isLCD])]
  simpa using Submodule.natCard_isLCD_and_euclideanSquareClass_eq (K := K) (ι := Fin n) (k := k)
    (by simpa using hk) hχ

/-- Restatement of the Carlet–Mesnager–Tang–Qi total LCD mass formula (`prop:count:lcd`). -/
theorem prop_count_lcd (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    {n k : ℕ} (hk : k ≤ n) : ((LCDCodeSet K n k).card : ℚ) =
      Submodule.lcdMass (Nat.card K) (quadraticChar K (-1)) n k := by
  rw [card_lcdCodeSet_eq_natCard]
  simpa using Submodule.natCard_isLCD_eq (K := K) (ι := Fin n) (k := k) (by simpa using hk)

/-- Restatement of the Li–Shi–Ling typed hollow mass formula (`prop:count:hollow`). -/
theorem prop_count_hollow_typed (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (hkn : k ≤ n - h) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) : ((TypedHollowCodeSet K n k h χ).card : ℚ) =
      Submodule.hollowTypedMass (Nat.card K) (quadraticChar K (-1)) n k h χ := by
  rw [card_typedHollowCodeSet_eq_natCard]
  simpa using Submodule.natCard_finrank_hull_and_squareClass_eq (K := K) (ι := Fin n) hhk
    (by simpa using hkn) hχ

/-- Restatement of the Li–Shi–Ling total hollow mass formula (`prop:count:hollow`). -/
theorem prop_count_hollow (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    {n k h : ℕ} (hhk : h ≤ k) (hkn : k ≤ n - h) : ((HollowCodeSet K n k h).card : ℚ) =
      Submodule.hollowMass (Nat.card K) (quadraticChar K (-1)) n k h := by
  rw [card_hollowCodeSet_eq_natCard]
  simpa using Submodule.natCard_finrank_hull_eq (K := K) (ι := Fin n) hhk (by simpa using hkn)

end CodeAndMatrixSets

/-! ### 2. The LCD Factor and Erratum -/

section LCDFactorAndErratum

/-- The LCD factor $\gamma_q = 1 - \frac{1}{q - 1}$ (`def:lcd-factor`). -/
def lcdFactor (q : ℕ) : ℚ := 1 - 1 / ((q : ℚ) - 1)

/-- Definitional expansion of `lcdFactor`. -/
theorem lcdFactor_def (q : ℕ) : lcdFactor q = 1 - 1 / ((q : ℚ) - 1) := lcdFactor.eq_def q

/-- The probability $p_{n,k,q}^0 = |\mathcal{X}_{n,k,q}^0| / |\mathcal{X}_{n,k,q}|$ that a
uniformly random $[n, k]$-linear code over $K$ is LCD. -/
def lcdProb (K : Type*) [Field K] [Fintype K] (n k : ℕ) : ℚ :=
  ((LCDCodeSet K n k).card : ℚ) / ((CodeSet K n k).card : ℚ)

/-- Definitional expansion of `lcdProb`. -/
theorem lcdProb_def (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    lcdProb K n k = ((LCDCodeSet K n k).card : ℚ) / ((CodeSet K n k).card : ℚ) :=
  lcdProb.eq_def K n k

/-- The code probability `lcdProb K n k` equals the fraction of full-row-rank $k \times n$
matrices satisfying $\det(A A^{\mathsf{T}}) \neq 0$. -/
theorem lcdProb_eq_matrix_prob (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    (Nat.card {A : FullRankMat K n k // (A.1 * A.1ᵀ).det ≠ 0} : ℚ) /
        (Nat.card (FullRankMat K n k) : ℚ) = lcdProb K n k := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun A ↦
      (Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero A.2).symm),
    natCard_lcdMat_eq_card_lcdCodeSet_mul_card_GL,
    natCard_fullRankMat_eq_card_codeSet_mul_card_GL, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast (Nat.card_pos (α := GL (Fin k) K)).ne'),
    lcdProb_def]

/-- Probability under `unifFullRankPMF K n k hk` that $\det(A A^{\mathsf{T}}) \neq 0$ equals
`(lcdProb K n k : ℝ)`. -/
theorem lcdProb_eq_unifFullRankPMF (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {n k : ℕ} (hk : k ≤ n) :
    ∑ A : Matrix (Fin k) (Fin n) K with (A * Aᵀ).det ≠ 0, (unifFullRankPMF K n k hk A).toReal =
      (lcdProb K n k : ℝ) := by
  classical
  have hsum : ∑ A : Matrix (Fin k) (Fin n) K with (A * Aᵀ).det ≠ 0,
      (unifFullRankPMF K n k hk A).toReal =
      ((Finset.univ.filter fun A : Matrix (Fin k) (Fin n) K ↦ (A * Aᵀ).det ≠ 0).card : ℝ) *
        ((fullRankMatFinset K n k).card : ℝ)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hli := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD A).mp
      (Finset.mem_filter.mp hA).2 |>.1
    rw [unifFullRankPMF_apply_of_mem hk hli, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have heqv : {A : Matrix (Fin k) (Fin n) K // (A * Aᵀ).det ≠ 0} ≃
      {A : FullRankMat K n k // (A.1 * A.1ᵀ).det ≠ 0} :=
    ⟨fun A ↦ ⟨⟨A.1, (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD A.1).mp
      A.2 |>.1⟩, A.2⟩, fun A ↦ ⟨A.1.1, A.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hsum, show (Finset.univ.filter fun A : Matrix (Fin k) (Fin n) K ↦ (A * Aᵀ).det ≠ 0).card =
      Nat.card {A : FullRankMat K n k // (A.1 * A.1ᵀ).det ≠ 0} by
      rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype],
    card_fullRankMatFinset_eq_natCard, ← div_eq_mul_inv, ← lcdProb_eq_matrix_prob K n k]
  push_cast; rfl

/-- Duality symmetry for LCD code probability: `lcdProb K n (n - k) = lcdProb K n k` for
$k \le n$. -/
theorem lcdProb_sub_eq (K : Type*) [Field K] [Fintype K] {n k : ℕ} (hk : k ≤ n) :
    lcdProb K n (n - k) = lcdProb K n k := by
  have hdual : ∀ C : Submodule K (Fin n → K),
      Module.finrank K C.euclideanDual = n - Module.finrank K C := fun C ↦ by
    have hsum := C.finrank_add_finrank_euclideanDual; rw [Fintype.card_fin] at hsum; omega
  let heqvC : {C : Submodule K (Fin n → K) // Module.finrank K C = n - k} ≃
      {C : Submodule K (Fin n → K) // Module.finrank K C = k} :=
    ⟨fun C ↦ ⟨C.1.euclideanDual, by
      have hle := C.1.finrank_le; rw [Module.finrank_fin_fun] at hle; rw [hdual, C.2]; omega⟩,
      fun C ↦ ⟨C.1.euclideanDual, by rw [hdual, C.2]⟩,
      fun C ↦ Subtype.ext C.1.euclideanDual_euclideanDual,
      fun C ↦ Subtype.ext C.1.euclideanDual_euclideanDual⟩
  let heqvL : {C : Submodule K (Fin n → K) // Module.finrank K C = n - k ∧ C.IsLCD} ≃
      {C : Submodule K (Fin n → K) // Module.finrank K C = k ∧ C.IsLCD} :=
    ⟨fun C ↦ ⟨C.1.euclideanDual, by rw [hdual, C.2.1]; omega,
        Submodule.isLCD_euclideanDual_iff.mpr C.2.2⟩,
      fun C ↦ ⟨C.1.euclideanDual, by rw [hdual, C.2.1],
        Submodule.isLCD_euclideanDual_iff.mpr C.2.2⟩,
      fun C ↦ Subtype.ext C.1.euclideanDual_euclideanDual,
      fun C ↦ Subtype.ext C.1.euclideanDual_euclideanDual⟩
  rw [lcdProb_def, lcdProb_def, card_lcdCodeSet_eq_natCard, card_codeSet_eq_natCard,
    card_lcdCodeSet_eq_natCard, card_codeSet_eq_natCard,
    Nat.card_congr heqvL, Nat.card_congr heqvC]

/-- Every $0$-dimensional code is LCD, so `lcdProb K n 0 = 1`. -/
@[simp] theorem lcdProb_zero_right (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    lcdProb K n 0 = 1 := by
  have heq : LCDCodeSet K n 0 = CodeSet K n 0 := by
    ext C; simp only [mem_lcdCodeSet, mem_codeSet, Submodule.finrank_eq_zero,
      and_iff_left_iff_imp]; rintro rfl; exact Submodule.isLCD_bot
  have hpos : ((CodeSet K n 0).card : ℚ) ≠ 0 := by
    rw [card_codeSet_eq_natCard, Submodule.natCard_finrank_eq (F := K) (V := Fin n → K) 0,
      Module.finrank_fin_fun, qBinom_zero_right]; norm_num
  rw [lcdProb_def, heq, div_self hpos]

/-- The ambient code $K^n$ is LCD, so `lcdProb K n n = 1`. -/
@[simp] theorem lcdProb_self (K : Type*) [Field K] [Fintype K] (n : ℕ) : lcdProb K n n = 1 := by
  rw [← lcdProb_sub_eq K (Nat.le_refl n), Nat.sub_self, lcdProb_zero_right]

private lemma card_codeSet_eq_qBinom (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    ((CodeSet K n k).card : ℚ) = qBinom (Nat.card K : ℚ) n k := by
  rw [card_codeSet_eq_natCard, Submodule.natCard_finrank_eq (F := K) (V := Fin n → K) k,
    Module.finrank_fin_fun]
  simpa using RingHom.map_qBinom (Nat.castRingHom ℚ) (Nat.card K) n k

private def zprod (q : ℚ) (r : ℕ) (f : ℕ → ℕ) : ℚ :=
  ∏ i ∈ Finset.range r, (1 - q ^ (-((f i : ℕ) : ℤ)))

private lemma one_sub_zpow_pos_le_one {x : ℚ} (hx : 1 < x) {m : ℕ} (hm : 1 ≤ m) :
    0 < 1 - x ^ (-(m : ℤ)) ∧ 1 - x ^ (-(m : ℤ)) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hz_pos : 0 < x ^ (-(m : ℤ)) := by rw [_root_.zpow_neg, zpow_natCast]; positivity
  have hz_lt : x ^ (-(m : ℤ)) < 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_lt_one_iff₀]; exact Or.inr (one_lt_pow₀ hx (by omega))
  exact ⟨sub_pos.mpr hz_lt, sub_le_self 1 hz_pos.le⟩

private lemma zprod_ne_zero {x : ℚ} (hx : 1 < x) (r : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ Finset.range r, 1 ≤ f i) : zprod x r f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi ↦ (one_sub_zpow_pos_le_one hx (hf i hi)).1.ne'

private lemma zprod_congr {x : ℚ} {r : ℕ} {f g : ℕ → ℕ} (h : ∀ j ∈ Finset.range r, f j = g j) :
    zprod x r f = zprod x r g := Finset.prod_congr rfl fun j hj ↦ by rw [h j hj]

private lemma zprod_succ (x : ℚ) (r : ℕ) (f : ℕ → ℕ) :
    zprod x (r + 1) f = zprod x r f * (1 - x ^ (-((f r : ℕ) : ℤ))) := Finset.prod_range_succ _ r

private lemma zprod_succ' (x : ℚ) (r : ℕ) (f : ℕ → ℕ) :
    zprod x (r + 1) f = (1 - x ^ (-((f 0 : ℕ) : ℤ))) * zprod x r (fun i ↦ f (i + 1)) := by
  rw [zprod, Finset.prod_range_succ', mul_comm]; rfl

private lemma zprod_two_mul (x : ℚ) (r : ℕ) (f : ℕ → ℕ) :
    zprod x (2 * r) f = zprod x r (fun j ↦ f (2 * j)) * zprod x r (fun j ↦ f (2 * j + 1)) := by
  induction r with
  | zero => simp [zprod]
  | succ r ih => rw [Nat.mul_succ, zprod_succ, zprod_succ, ih, zprod_succ, zprod_succ]; ac_rfl

private lemma zprod_div_eq_prod (x : ℚ) (r : ℕ) (f g : ℕ → ℕ) :
    zprod x r f / zprod x r g =
      ∏ i ∈ Finset.range r, (1 - x ^ (-((f i : ℕ) : ℤ))) / (1 - x ^ (-((g i : ℕ) : ℤ))) := by
  rw [zprod, zprod, ← Finset.prod_div_distrib]

private lemma zprod_ratio_split {x c : ℚ} (hx : 1 < x) (hc : c ≠ 0) {r₁ r₂ : ℕ}
    (fA fB fC fD fE fF : ℕ → ℕ) (hA : ∀ j ∈ Finset.range r₁, 1 ≤ fA j)
    (hB : ∀ j ∈ Finset.range r₁, 1 ≤ fB j) (hC : ∀ j ∈ Finset.range r₂, 1 ≤ fC j)
    (hD : ∀ j ∈ Finset.range r₂, 1 ≤ fD j) (hAE : ∀ j ∈ Finset.range r₁, fA j = fE j)
    (hBF : ∀ j ∈ Finset.range r₁, fB j = fF j) :
    (c * (zprod x r₁ fA / zprod x r₁ fB)) /
      (c * ((zprod x r₂ fC * zprod x r₁ fE) / (zprod x r₂ fD * zprod x r₁ fF))) =
      zprod x r₂ fD / zprod x r₂ fC := by
  have h1 := zprod_ne_zero hx r₁ fA hA; have h2 := zprod_ne_zero hx r₁ fB hB
  have h3 := zprod_ne_zero hx r₂ fC hC; have h4 := zprod_ne_zero hx r₂ fD hD
  rw [← zprod_congr hAE, ← zprod_congr hBF]; field_simp

private lemma zprod_ratio_split_oe {x c F₀ : ℚ} (hx : 1 < x) (hc : c ≠ 0) {m₀ n₀ : ℕ}
    (hm0 : 1 ≤ m₀) (hn0 : 1 ≤ n₀) {r : ℕ} (fA fB fC fD fE fF : ℕ → ℕ)
    (hA : ∀ j ∈ Finset.range r, 1 ≤ fA j) (hB : ∀ j ∈ Finset.range r, 1 ≤ fB j)
    (hC : ∀ j ∈ Finset.range r, 1 ≤ fC j) (hD : ∀ j ∈ Finset.range r, 1 ≤ fD j)
    (hAE : ∀ j ∈ Finset.range r, fA j = fE j) (hBF : ∀ j ∈ Finset.range r, fB j = fF j) :
    (c * F₀ * (zprod x r fA / zprod x r fB)) /
      (c * (((1 - x ^ (-(m₀ : ℤ))) * zprod x r fC * zprod x r fE) /
        ((1 - x ^ (-(n₀ : ℤ))) * zprod x r fD * zprod x r fF))) =
      (F₀ / (1 - x ^ (-(m₀ : ℤ)))) * (1 - x ^ (-(n₀ : ℤ))) * (zprod x r fD / zprod x r fC) := by
  have hE0 := (one_sub_zpow_pos_le_one hx hm0).1.ne'
  have hG0 := (one_sub_zpow_pos_le_one hx hn0).1.ne'
  have h1 := zprod_ne_zero hx r fA hA; have h2 := zprod_ne_zero hx r fB hB
  have h3 := zprod_ne_zero hx r fC hC; have h4 := zprod_ne_zero hx r fD hD
  rw [← zprod_congr hAE, ← zprod_congr hBF]; field_simp

private lemma qBinom_eq_pow_mul_zprod {x : ℚ} (hx : 1 < x) : ∀ {n k : ℕ}, k ≤ n →
    qBinom x n k = x ^ (k * (n - k)) * (zprod x k (n - ·) / zprod x k (· + 1))
  | _, 0, _ => by simp [zprod]
  | n, k + 1, hk => by
    have hx0 : x ≠ 0 := by linarith
    have hxk1 : x ^ (k + 1) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hx (by omega)).ne'
    have hden := zprod_ne_zero hx k (· + 1) fun _ _ ↦ by omega
    have h1 := (one_sub_zpow_pos_le_one hx (by omega : 1 ≤ k + 1)).1.ne'
    have hq1 : x ^ (n - k) ≠ 0 := pow_ne_zero _ hx0
    have hq2 : x ^ (k + 1) ≠ 0 := pow_ne_zero _ hx0
    have hstep := qBinom_mul_pow_sub_one_ring x n k; rw [← eq_div_iff hxk1] at hstep
    rw [hstep, qBinom_eq_pow_mul_zprod hx (Nat.le_of_succ_le hk), zprod_succ, zprod_succ,
      show (zprod x k (n - ·) * (1 - x ^ (-((n - k : ℕ) : ℤ)))) /
          (zprod x k (· + 1) * (1 - x ^ (-((k + 1 : ℕ) : ℤ)))) =
          (zprod x k (n - ·) / zprod x k (· + 1)) *
            ((1 - x ^ (-((n - k : ℕ) : ℤ))) / (1 - x ^ (-((k + 1 : ℕ) : ℤ)))) by
          field_simp [hden, h1],
      show (1 - x ^ (-((n - k : ℕ) : ℤ))) / (1 - x ^ (-((k + 1 : ℕ) : ℤ))) =
          ((x ^ (n - k) - 1) / (x ^ (k + 1) - 1)) * (x ^ (k + 1) / x ^ (n - k)) by
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          field_simp [hxk1, hq1, hq2],
      show x ^ (k * (n - k)) = x ^ ((k + 1) * (n - (k + 1))) * (x ^ (k + 1) / x ^ (n - k)) by
          rw [mul_div_assoc', eq_div_iff hq1, ← pow_add, ← pow_add,
            show (k + 1) * (n - (k + 1)) + (k + 1) = k * (n - k) + (n - k) by
              zify [hk, show k ≤ n by omega]; ring]]
    ring

private lemma qBinom_sq_eq_pow_mul_zprod {x : ℚ} (hx : 1 < x) {M R : ℕ} (hRM : R ≤ M) :
    qBinom (x ^ 2) M R = x ^ (2 * R * (M - R)) *
      (zprod x R (fun j ↦ 2 * (M - j)) / zprod x R (fun j ↦ 2 * (j + 1))) := by
  have hz (m : ℕ) : (x ^ 2) ^ (-(m : ℤ)) = x ^ (-((2 * m : ℕ) : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← pow_mul, mul_comm]
  rw [qBinom_eq_pow_mul_zprod (one_lt_pow₀ hx (by omega)) hRM, ← pow_mul,
    show 2 * (R * (M - R)) = 2 * R * (M - R) by ring]
  simp only [zprod, hz]

private lemma lcdMass_div_qBinom_odd_odd {q m r : ℕ} {ε : ℤ} (hq : 3 ≤ q) (hrm : r ≤ m) :
    Submodule.lcdMass q ε (2 * m + 1) (2 * r + 1) / qBinom (q : ℚ) (2 * m + 1) (2 * r + 1) =
      ∏ i ∈ Finset.range (r + 1), (1 - (q : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) /
        (1 - (q : ℚ) ^ (-((2 * m + 1 - 2 * i : ℕ) : ℤ))) := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  rw [Submodule.lcdMass_def]
  simp only [show ¬ (2 * m + 1 < 2 * r + 1) by omega, show (2 * r + 1) % 2 = 1 by omega,
    show (2 * m + 1) % 2 = 1 by omega, one_ne_zero, and_false, and_true, ↓reduceIte,
    show (2 * m + 1 - 1) / 2 = m by omega, show (2 * r + 1 - 1) / 2 = r by omega,
    qBinom_sq_eq_pow_mul_zprod hq1 hrm,
    qBinom_eq_pow_mul_zprod hq1 (by omega : 2 * r + 1 ≤ 2 * m + 1)]
  have hexp : (2 * r + 1 + 1) * (2 * m + 1 - (2 * r + 1)) / 2 + 2 * r * (m - r) =
      (2 * r + 1) * (2 * m + 1 - (2 * r + 1)) := by
    rw [show 2 * m + 1 - (2 * r + 1) = 2 * (m - r) by omega,
      show (2 * r + 1 + 1) * (2 * (m - r)) = 2 * (2 * (r + 1) * (m - r)) by ring,
      Nat.mul_div_right _ (by omega)]; ring
  rw [← mul_assoc, ← pow_add, hexp, zprod_succ, zprod_two_mul, zprod_succ, zprod_two_mul,
    show zprod (q : ℚ) r (fun j ↦ 2 * m + 1 - 2 * j) * zprod (q : ℚ) r
        (fun j ↦ 2 * m + 1 - (2 * j + 1)) * (1 - (q : ℚ) ^ (-((2 * m + 1 - 2 * r : ℕ) : ℤ))) =
      zprod (q : ℚ) (r + 1) (fun j ↦ 2 * m + 1 - 2 * j) *
        zprod (q : ℚ) r (fun j ↦ 2 * m + 1 - (2 * j + 1)) by rw [zprod_succ]; ring,
    show zprod (q : ℚ) r (fun j ↦ 2 * j + 1) * zprod (q : ℚ) r (fun j ↦ 2 * j + 1 + 1) *
        (1 - (q : ℚ) ^ (-((2 * r + 1 : ℕ) : ℤ))) = zprod (q : ℚ) (r + 1) (fun j ↦ 2 * j + 1) *
        zprod (q : ℚ) r (fun j ↦ 2 * j + 1 + 1) by rw [zprod_succ]; ring, ← zprod_div_eq_prod]
  exact zprod_ratio_split hq1 (pow_ne_zero _ (by linarith)) _ _ _ _ _ _
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)
    (fun j hj ↦ by have := Finset.mem_range.mp hj; omega) (fun _ _ ↦ by omega)
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)

private lemma lcdMass_div_qBinom_even_odd {q m r : ℕ} {ε : ℤ} (hq : 3 ≤ q) (hrm : r ≤ m) :
    Submodule.lcdMass q ε (2 * m + 1) (2 * r) / qBinom (q : ℚ) (2 * m + 1) (2 * r) =
      ∏ i ∈ Finset.range r, (1 - (q : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) /
        (1 - (q : ℚ) ^ (-((2 * m + 1 - 2 * i : ℕ) : ℤ))) := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hkn : 2 * r ≤ 2 * m + 1 := by omega
  rw [Submodule.lcdMass_def]
  simp only [show ¬ (2 * m + 1 < 2 * r) by omega, show (2 * r) % 2 = 0 by omega,
    show (2 * m + 1) % 2 = 1 by omega, zero_ne_one, false_and, and_self, ↓reduceIte,
    show (2 * m + 1 - 1) / 2 = m by omega, show (2 * r) / 2 = r by omega,
    qBinom_sq_eq_pow_mul_zprod hq1 hrm, qBinom_eq_pow_mul_zprod hq1 hkn]
  have hexp : 2 * r * (2 * m + 1 - 2 * r + 1) / 2 + 2 * r * (m - r) =
      2 * r * (2 * m + 1 - 2 * r) := by
    rw [show 2 * m + 1 - 2 * r + 1 = 2 * (m - r + 1) by omega,
      show 2 * r * (2 * (m - r + 1)) = 2 * (2 * r * (m - r + 1)) by ring,
      Nat.mul_div_right _ (by omega)]; zify [hrm, hkn]; ring
  rw [← mul_assoc, ← pow_add, hexp, zprod_two_mul, zprod_two_mul, ← zprod_div_eq_prod]
  exact zprod_ratio_split hq1 (pow_ne_zero _ (by linarith)) _ _ _ _ _ _
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)

private lemma lcdMass_div_qBinom_even_even {q m r : ℕ} {ε : ℤ} (hq : 3 ≤ q) (hrm : r ≤ m) :
    Submodule.lcdMass q ε (2 * m) (2 * r) / qBinom (q : ℚ) (2 * m) (2 * r) =
      ∏ i ∈ Finset.range r, (1 - (q : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) /
        (1 - (q : ℚ) ^ (-((2 * m - 2 * i - 1 : ℕ) : ℤ))) := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hkn : 2 * r ≤ 2 * m := by omega
  rw [Submodule.lcdMass_def]
  simp only [show ¬ (2 * m < 2 * r) by omega, show (2 * r) % 2 = 0 by omega,
    show (2 * m) % 2 = 0 by omega, zero_ne_one, false_and, and_false, ↓reduceIte,
    show (2 * m) / 2 = m by omega, show (2 * r) / 2 = r by omega,
    qBinom_sq_eq_pow_mul_zprod hq1 hrm, qBinom_eq_pow_mul_zprod hq1 hkn]
  have hexp : 2 * r * (2 * m - 2 * r) / 2 + 2 * r * (m - r) = 2 * r * (2 * m - 2 * r) := by
    rw [show 2 * m - 2 * r = 2 * (m - r) by omega,
      show 2 * r * (2 * (m - r)) = 2 * (2 * r * (m - r)) by ring, Nat.mul_div_right _ (by omega)]
    ring
  rw [← mul_assoc, ← pow_add, hexp, zprod_two_mul, zprod_two_mul,
    mul_comm (zprod (q : ℚ) r (fun j ↦ 2 * m - 2 * j)), ← zprod_div_eq_prod,
    ← zprod_congr (f := fun j ↦ 2 * m - 2 * j - 1) (g := fun j ↦ 2 * m - (2 * j + 1))
      fun _ _ ↦ by omega]
  exact zprod_ratio_split hq1 (pow_ne_zero _ (by linarith)) _ _ _ _ _ _
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)

private lemma lcdMass_div_qBinom_odd_even {q m r : ℕ} {ε : ℤ} (hq : 3 ≤ q) (hm1 : 1 ≤ m)
    (hrm : r ≤ m - 1) :
    Submodule.lcdMass q ε (2 * m) (2 * r + 1) / qBinom (q : ℚ) (2 * m) (2 * r + 1) =
      ((1 - (ε : ℚ) ^ m * (q : ℚ) ^ (-(m : ℤ))) / (1 - (q : ℚ) ^ (-((2 * m : ℕ) : ℤ)))) *
        (1 - (q : ℚ) ^ (-((2 * r + 1 : ℕ) : ℤ))) * ∏ i ∈ Finset.range r,
          (1 - (q : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) /
            (1 - (q : ℚ) ^ (-((2 * m - 2 * i - 1 : ℕ) : ℤ))) := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℚ) ≠ 0 := by linarith
  have hkn : 2 * r + 1 ≤ 2 * m := by omega
  rw [Submodule.lcdMass_def]
  simp only [show ¬ (2 * m < 2 * r + 1) by omega, show (2 * r + 1) % 2 = 1 by omega,
    show (2 * m) % 2 = 0 by omega, and_self, ↓reduceIte, show (2 * m) / 2 = m by omega,
    show (2 * r + 1 - 1) / 2 = r by omega,
    qBinom_sq_eq_pow_mul_zprod hq1 hrm, qBinom_eq_pow_mul_zprod hq1 hkn]
  have hsplit : (q : ℚ) ^ m - (ε : ℚ) ^ m =
      (q : ℚ) ^ m * (1 - (ε : ℚ) ^ m * (q : ℚ) ^ (-(m : ℤ))) := by
    rw [_root_.zpow_neg, zpow_natCast]; field_simp [pow_ne_zero m hq0]
  have hexp : ((2 * r + 1) * (2 * m - (2 * r + 1)) - 1) / 2 + m + 2 * r * (m - 1 - r) =
      (2 * r + 1) * (2 * m - (2 * r + 1)) := by
    rw [show (2 * r + 1) * (2 * m - (2 * r + 1)) - 1 = 2 * (2 * r * (m - r - 1) + m - 1) by
        rw [show 2 * m - (2 * r + 1) = 2 * (m - r - 1) + 1 by omega]; ring_nf; omega,
      Nat.mul_div_right _ (by omega)]
    zify [hm1, show r ≤ m by omega, show r + 1 ≤ m by omega, show 1 ≤ m - r by omega, hrm, hkn,
      show 1 ≤ 2 * r * (m - r - 1) + m by omega]; ring
  have hpow : (q : ℚ) ^ (((2 * r + 1) * (2 * m - (2 * r + 1)) - 1) / 2) * (q : ℚ) ^ m *
      (q : ℚ) ^ (2 * r * (m - 1 - r)) = (q : ℚ) ^ ((2 * r + 1) * (2 * m - (2 * r + 1))) := by
    rw [← pow_add, ← pow_add, hexp]
  set F₀ := 1 - (ε : ℚ) ^ m * (q : ℚ) ^ (-(m : ℤ))
  set R := zprod (q : ℚ) r (fun j ↦ 2 * (m - 1 - j)) / zprod (q : ℚ) r (fun j ↦ 2 * (j + 1))
  rw [hsplit, show (q : ℚ) ^ (((2 * r + 1) * (2 * m - (2 * r + 1)) - 1) / 2) *
        ((q : ℚ) ^ m * F₀) * ((q : ℚ) ^ (2 * r * (m - 1 - r)) * R) =
      (q : ℚ) ^ ((2 * r + 1) * (2 * m - (2 * r + 1))) * F₀ * R by linear_combination F₀ * R * hpow,
    zprod_succ', Nat.sub_zero, zprod_two_mul, zprod_succ, zprod_two_mul,
    show (1 - (q : ℚ) ^ (-((2 * m : ℕ) : ℤ))) * (zprod (q : ℚ) r (fun j ↦ 2 * m - (2 * j + 1)) *
        zprod (q : ℚ) r (fun j ↦ 2 * m - (2 * j + 1 + 1))) =
      (1 - (q : ℚ) ^ (-((2 * m : ℕ) : ℤ))) * zprod (q : ℚ) r (fun j ↦ 2 * m - 2 * j - 1) *
        zprod (q : ℚ) r (fun j ↦ 2 * m - (2 * j + 1 + 1)) by
      rw [zprod_congr (g := fun j ↦ 2 * m - 2 * j - 1) fun _ _ ↦ by omega]; ring,
    show zprod (q : ℚ) r (fun j ↦ 2 * j + 1) * zprod (q : ℚ) r (fun j ↦ 2 * j + 1 + 1) *
        (1 - (q : ℚ) ^ (-((2 * r + 1 : ℕ) : ℤ))) =
      (1 - (q : ℚ) ^ (-((2 * r + 1 : ℕ) : ℤ))) * zprod (q : ℚ) r (fun j ↦ 2 * j + 1) *
        zprod (q : ℚ) r (fun j ↦ 2 * j + 1 + 1) by ring, ← zprod_div_eq_prod]
  exact zprod_ratio_split_oe hq1 (pow_ne_zero _ hq0) (by omega) (by omega) _ _ _ _ _ _
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)
    (fun j hj ↦ by have := (Finset.mem_range.mp hj).trans_le hrm; omega) (fun _ _ ↦ by omega)

/-- Exact product formula for `lcdProb K n k` when $0 < k \le n / 2$ with $k$ odd and $n$ odd. -/
theorem lcdProb_eq_prod_odd_odd (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) (hk_odd : k % 2 = 1) (hn_odd : n % 2 = 1) :
    lcdProb K n k = ∏ i ∈ Finset.range ((k + 1) / 2),
      (1 - (Nat.card K : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) /
        (1 - (Nat.card K : ℚ) ^ (-((n - 2 * i : ℕ) : ℤ))) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [lcdProb_def, prop_count_lcd K (by omega), card_codeSet_eq_qBinom]
  simpa [show (2 * r + 1 + 1) / 2 = r + 1 by omega] using
    lcdMass_div_qBinom_odd_odd (FiniteField.three_le_natCard (K := K)) (by omega : r ≤ m)

/-- Exact product formula for `lcdProb K n k` when $0 < k \le n / 2$ with $k$ even and $n$ odd. -/
theorem lcdProb_eq_prod_even_odd (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) (hk_even : k % 2 = 0) (hn_odd : n % 2 = 1) :
    lcdProb K n k = ∏ i ∈ Finset.range (k / 2),
      (1 - (Nat.card K : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) /
        (1 - (Nat.card K : ℚ) ^ (-((n - 2 * i : ℕ) : ℤ))) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [lcdProb_def, prop_count_lcd K (by omega), card_codeSet_eq_qBinom]
  simpa [show 2 * r / 2 = r by omega] using
    lcdMass_div_qBinom_even_odd (FiniteField.three_le_natCard (K := K)) (by omega : r ≤ m)

/-- Exact product formula for `lcdProb K n k` when $0 < k \le n / 2$ with $k$ even and $n$
even. -/
theorem lcdProb_eq_prod_even_even (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) (hk_even : k % 2 = 0) (hn_even : n % 2 = 0) :
    lcdProb K n k = ∏ i ∈ Finset.range (k / 2),
      (1 - (Nat.card K : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) /
        (1 - (Nat.card K : ℚ) ^ (-((n - 2 * i - 1 : ℕ) : ℤ))) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rw [lcdProb_def, prop_count_lcd K (by omega), card_codeSet_eq_qBinom]
  simpa [show 2 * r / 2 = r by omega] using
    lcdMass_div_qBinom_even_even (FiniteField.three_le_natCard (K := K)) (by omega : r ≤ m)

/-- Exact product formula for `lcdProb K n k` when $0 < k \le n / 2$ with $k$ odd and $n$
even, restoring the $(1 - q^{-k})$ factor omitted in `self-orthogonal.tex`. -/
theorem lcdProb_eq_prod_odd_even (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n)
    (hk_odd : k % 2 = 1) (hn_even : n % 2 = 0) :
    lcdProb K n k =
      ((1 - (quadraticChar K (-1) : ℚ) ^ (n / 2) * (Nat.card K : ℚ) ^ (-((n / 2 : ℕ) : ℤ))) /
          (1 - (Nat.card K : ℚ) ^ (-(n : ℤ)))) *
        (1 - (Nat.card K : ℚ) ^ (-(k : ℤ))) * ∏ i ∈ Finset.range ((k - 1) / 2),
          (1 - (Nat.card K : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) /
            (1 - (Nat.card K : ℚ) ^ (-((n - 2 * i - 1 : ℕ) : ℤ))) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rw [lcdProb_def, prop_count_lcd K (by omega), card_codeSet_eq_qBinom]
  simpa [show 2 * m / 2 = m by omega, show (2 * r + 1 - 1) / 2 = r by omega] using
    lcdMass_div_qBinom_odd_even (FiniteField.three_le_natCard (K := K))
      (ε := quadraticChar K (-1)) (by omega : 1 ≤ m) (by omega : r ≤ m - 1)

private lemma sum_odd_zpow_mul {q : ℚ} (hq : 1 < q) : ∀ t : ℕ,
    (q ^ 2 - 1) * ∑ i ∈ Finset.range t, q ^ (-((2 * i + 1 : ℕ) : ℤ)) =
      q * (1 - q ^ (-((2 * t : ℕ) : ℤ)))
  | 0 => by simp
  | t + 1 => by
    rw [Finset.sum_range_succ, mul_add, sum_odd_zpow_mul hq t, _root_.zpow_neg, _root_.zpow_neg,
      _root_.zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
      show 2 * (t + 1) = (2 * t + 1) + 1 by omega, pow_succ q (2 * t + 1), pow_succ q (2 * t)]
    field_simp [(by linarith : q ≠ 0)]; ring

private lemma one_sub_q_div_q_sq_sub_one_le_prod_odd {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    1 - (q : ℚ) / ((q : ℚ) ^ 2 - 1) ≤
      ∏ i ∈ Finset.range t, (1 - (q : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hw := Finset.one_sub_sum_le_prod_one_sub (s := Finset.range t)
    (a := fun i ↦ (q : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) (fun _ _ ↦ by positivity)
    fun i _ ↦ le_of_lt (by linarith [(one_sub_zpow_pos_le_one hq1 (by omega : 1 ≤ 2 * i + 1)).1])
  have hsum : ∑ i ∈ Finset.range t, (q : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ)) ≤
      (q : ℚ) / ((q : ℚ) ^ 2 - 1) := by
    rw [le_div_iff₀' (by nlinarith : (0 : ℚ) < (q : ℚ) ^ 2 - 1), sum_odd_zpow_mul hq1 t]
    exact mul_le_of_le_one_right (by linarith) (sub_le_self 1 (by positivity))
  linarith

private lemma lcdFactor_le_one_sub_q_div {q : ℕ} (hq : 3 ≤ q) :
    lcdFactor q ≤ 1 - (q : ℚ) / ((q : ℚ) ^ 2 - 1) := by
  rw [lcdFactor_def]; have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast hq
  rw [sub_le_sub_iff_left, div_le_div_iff₀ (by nlinarith) (by linarith)]
  have hid : ((q : ℚ) ^ 2 - 1) - (q : ℚ) * ((q : ℚ) - 1) = (q : ℚ) - 1 := by ring
  linarith

/-- For $2 \le q$, the LCD factor satisfies $\gamma_q < 1$. -/
theorem lcdFactor_lt_one {q : ℕ} (hq : 2 ≤ q) : lcdFactor q < 1 := by
  rw [lcdFactor_def]; have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
  linarith [div_pos (one_pos (α := ℚ)) (by linarith : (0 : ℚ) < (q : ℚ) - 1)]

/-- For $3 \le q$, the LCD factor satisfies $\frac{1}{2} \le \gamma_q$. -/
theorem one_half_le_lcdFactor {q : ℕ} (hq : 3 ≤ q) : (1 / 2 : ℚ) ≤ lcdFactor q := by
  rw [lcdFactor_def]; have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast hq
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) (by linarith : 2 ≤ (q : ℚ) - 1)]

private lemma prod_div_ge_prod_num {q : ℚ} (hq : 1 < q) (r : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i ∈ Finset.range r, 1 ≤ f i) (hg : ∀ i ∈ Finset.range r, 1 ≤ g i) :
    ∏ i ∈ Finset.range r, (1 - q ^ (-((f i : ℕ) : ℤ))) ≤
      ∏ i ∈ Finset.range r, (1 - q ^ (-((f i : ℕ) : ℤ))) / (1 - q ^ (-((g i : ℕ) : ℤ))) :=
  Finset.prod_le_prod₀ (fun i hi ↦ (one_sub_zpow_pos_le_one hq (hf i hi)).1.le) fun i hi ↦
    (le_div_iff₀ (one_sub_zpow_pos_le_one hq (hg i hi)).1).mpr
      (mul_le_of_le_one_right (one_sub_zpow_pos_le_one hq (hf i hi)).1.le
        (one_sub_zpow_pos_le_one hq (hg i hi)).2)

private lemma lcdFactor_le_prod_odd_div {q : ℕ} (hq : 3 ≤ q) (r : ℕ) (g : ℕ → ℕ)
    (hg : ∀ i ∈ Finset.range r, 1 ≤ g i) :
    lcdFactor q ≤ ∏ i ∈ Finset.range r,
      (1 - (q : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) / (1 - (q : ℚ) ^ (-((g i : ℕ) : ℤ))) :=
  (lcdFactor_le_one_sub_q_div hq).trans ((one_sub_q_div_q_sq_sub_one_le_prod_odd hq r).trans
    (prod_div_ge_prod_num (by exact_mod_cast (by omega : 1 < q)) r _ g (fun _ _ ↦ by omega) hg))

/-- Exact evaluation of `lcdProb K 2 1` when $-1 \in K$ is a square: $p_{2,1,q}^0 =
\frac{q-1}{q+1} < \gamma_q$ and $\frac{1}{2} \le p_{2,1,q}^0$. -/
theorem lcdProb_two_one_of_isSquare_neg_one (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    (hsq : IsSquare (-1 : K)) :
    lcdProb K 2 1 = ((Nat.card K : ℚ) - 1) / ((Nat.card K : ℚ) + 1) ∧
      lcdProb K 2 1 < lcdFactor (Nat.card K) ∧ (1 / 2 : ℚ) ≤ lcdProb K 2 1 := by
  classical
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hodd := FiniteField.odd_card_of_char_ne_two
    fun h ↦ not_ringChar_dvd_of_invertible (R := K) (t := 2) h.dvd
  have hmod4 := FiniteField.isSquare_neg_one_iff.mp hsq
  rw [← Nat.card_eq_fintype_card] at hodd hmod4
  have hq5 : (5 : ℚ) ≤ Nat.card K := by exact_mod_cast (by omega : 5 ≤ Nat.card K)
  have hq0 : (Nat.card K : ℚ) ≠ 0 := by linarith
  have hq2m1 : (Nat.card K : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hchar : quadraticChar K (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
  have hprod := lcdProb_eq_prod_odd_even K (n := 2) (k := 1)
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.div_self (by omega : 0 < 2), Nat.sub_self, Nat.zero_div, Finset.range_zero,
    Finset.prod_empty, mul_one, pow_one, hchar, Int.cast_one, one_mul, Nat.cast_ofNat] at hprod
  have heq : lcdProb K 2 1 = ((Nat.card K : ℚ) - 1) / ((Nat.card K : ℚ) + 1) := by
    rw [hprod, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, pow_one]
    field_simp [hq0, hq2m1]; ring
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, lcdFactor_def, lt_sub_iff_add_lt, div_add_div _ _ (by linarith) (by linarith),
      div_lt_one (mul_pos (by linarith) (by linarith))]
    have hid : ((Nat.card K : ℚ) + 1) * ((Nat.card K : ℚ) - 1) - (((Nat.card K : ℚ) - 1) *
        ((Nat.card K : ℚ) - 1) + ((Nat.card K : ℚ) + 1) * 1) = (Nat.card K : ℚ) - 3 := by ring
    linarith
  · rw [heq, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith

/-- Exact evaluation of `lcdProb K 2 1` when $-1 \in K$ is not a square: $p_{2,1,q}^0 = 1$. -/
theorem lcdProb_two_one_of_not_isSquare_neg_one (K : Type*) [Field K] [Fintype K]
    [Invertible (2 : K)] (hsq : ¬ IsSquare (-1 : K)) : lcdProb K 2 1 = 1 := by
  classical
  have hq3' : (3 : ℚ) ≤ Nat.card K := by exact_mod_cast FiniteField.three_le_natCard (K := K)
  have hq0 : (Nat.card K : ℚ) ≠ 0 := by linarith
  have hq2m1 : (Nat.card K : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hchar : quadraticChar K (-1) = -1 :=
    (quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)).resolve_left
      (mt (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mp hsq)
  have hprod := lcdProb_eq_prod_odd_even K (n := 2) (k := 1)
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.div_self (by omega : 0 < 2), Nat.sub_self, Nat.zero_div, Finset.range_zero,
    Finset.prod_empty, mul_one, pow_one, hchar, Int.cast_neg, Int.cast_one,
    Nat.cast_ofNat] at hprod
  rw [hprod, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, pow_one]
  field_simp [hq0, hq2m1]; ring

private lemma sign_pow_pm_one {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (m : ℕ) : ε ^ m = 1 ∨ ε ^ m = -1 := by
  rcases hε with rfl | rfl <;> [exact Or.inl (one_pow m); exact neg_one_pow_eq_or ℤ m]

private lemma lcdProb_odd_even_ge_lcdFactor (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) (hk_odd : k % 2 = 1) (hn_even : n % 2 = 0)
    (hne : ¬ (n = 2 ∧ k = 1 ∧ IsSquare (-1 : K))) : lcdFactor (Nat.card K) ≤ lcdProb K n k := by
  classical
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hq1 : (1 : ℚ) < Nat.card K := by exact_mod_cast (by omega : 1 < Nat.card K)
  have hq3' : (3 : ℚ) ≤ Nat.card K := by exact_mod_cast hq3
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rw [lcdProb_eq_prod_odd_even K hk0 hk hk_odd hn_even]
  simp only [show 2 * m / 2 = m by omega, show (2 * r + 1 - 1) / 2 = r by omega]
  have hodd_ge : 1 - (Nat.card K : ℚ) / ((Nat.card K : ℚ) ^ 2 - 1) ≤
      (1 - (Nat.card K : ℚ) ^ (-((2 * r + 1 : ℕ) : ℤ))) *
        ∏ i ∈ Finset.range r, (1 - (Nat.card K : ℚ) ^ (-((2 * i + 1 : ℕ) : ℤ))) /
          (1 - (Nat.card K : ℚ) ^ (-((2 * m - 2 * i - 1 : ℕ) : ℤ))) :=
    (one_sub_q_div_q_sq_sub_one_le_prod_odd hq3 (r + 1)).trans <| by
      rw [Finset.prod_range_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (prod_div_ge_prod_num hq1 r _ _ (fun _ _ ↦ by omega)
        fun i hi ↦ by have := Finset.mem_range.mp hi; omega)
        (one_sub_zpow_pos_le_one hq1 (by omega)).1.le
  have hnonneg2 : 0 ≤ 1 - (Nat.card K : ℚ) / ((Nat.card K : ℚ) ^ 2 - 1) := by
    rw [sub_nonneg, div_le_one (by nlinarith)]; nlinarith
  have hz_m := one_sub_zpow_pos_le_one hq1 (by omega : 1 ≤ m)
  have hden_eq : 1 - (Nat.card K : ℚ) ^ (-((2 * m : ℕ) : ℤ)) =
      (1 - (Nat.card K : ℚ) ^ (-(m : ℤ))) * (1 + (Nat.card K : ℚ) ^ (-(m : ℤ))) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast,
      show 2 * m = m * 2 by ring, pow_mul]; ring
  rcases sign_pow_pm_one (quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K)))) m with
    hm_pos | hm_neg
  · have hm2 : 2 ≤ m := by
      by_contra hm_lt; obtain ⟨rfl, rfl⟩ : m = 1 ∧ r = 0 := ⟨by omega, by omega⟩
      simp only [pow_one] at hm_pos; exact hne
        ⟨rfl, rfl, (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mp hm_pos⟩
    have hm_pos' : ((quadraticChar K (-1) : ℚ) ^ m) = 1 := by exact_mod_cast hm_pos
    have hqm : ((Nat.card K : ℚ) ^ m)⁻¹ ≤ ((Nat.card K : ℚ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1.le hm2)
    have hpref : (Nat.card K : ℚ) ^ 2 / ((Nat.card K : ℚ) ^ 2 + 1) ≤
        (1 - (quadraticChar K (-1) : ℚ) ^ m * (Nat.card K : ℚ) ^ (-(m : ℤ))) /
          (1 - (Nat.card K : ℚ) ^ (-((2 * m : ℕ) : ℤ))) := by
      rw [hm_pos', one_mul, hden_eq, div_mul_cancel_left₀ hz_m.1.ne', _root_.zpow_neg,
        zpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity)
          (by positivity : (0 : ℚ) < 1 + ((Nat.card K : ℚ) ^ m)⁻¹)]
      calc (Nat.card K : ℚ) ^ 2 * (1 + ((Nat.card K : ℚ) ^ m)⁻¹)
          ≤ (Nat.card K : ℚ) ^ 2 * (1 + ((Nat.card K : ℚ) ^ 2)⁻¹) := by nlinarith
        _ = 1 * ((Nat.card K : ℚ) ^ 2 + 1) := by field_simp [(by linarith : (Nat.card K : ℚ) ≠ 0)]
    have hge_fac : lcdFactor (Nat.card K) ≤
        ((Nat.card K : ℚ) ^ 2 / ((Nat.card K : ℚ) ^ 2 + 1)) *
          (1 - (Nat.card K : ℚ) / ((Nat.card K : ℚ) ^ 2 - 1)) := by
      rw [lcdFactor_def, one_sub_div (by nlinarith : (Nat.card K : ℚ) ^ 2 - 1 ≠ 0),
        one_sub_div (by linarith : (Nat.card K : ℚ) - 1 ≠ 0), div_mul_div_comm,
        div_le_div_iff₀ (by linarith) (mul_pos (by positivity) (by nlinarith))]
      have hid : (Nat.card K : ℚ) ^ 2 * ((Nat.card K : ℚ) ^ 2 - 1 - Nat.card K) *
          ((Nat.card K : ℚ) - 1) - ((Nat.card K : ℚ) - 1 - 1) *
          (((Nat.card K : ℚ) ^ 2 + 1) * ((Nat.card K : ℚ) ^ 2 - 1)) =
          ((Nat.card K : ℚ) + 2) * ((Nat.card K : ℚ) - 1) := by ring
      have hpos : (0 : ℚ) < ((Nat.card K : ℚ) + 2) * ((Nat.card K : ℚ) - 1) :=
        mul_pos (by linarith) (by linarith)
      linarith
    exact hge_fac.trans <| by
      simpa only [mul_assoc] using
        mul_le_mul hpref hodd_ge hnonneg2 ((by positivity : (0 : ℚ) ≤ _).trans hpref)
  · have hm_neg' : ((quadraticChar K (-1) : ℚ) ^ m) = -1 := by exact_mod_cast hm_neg
    have hpref : 1 ≤ (1 - (quadraticChar K (-1) : ℚ) ^ m * (Nat.card K : ℚ) ^ (-(m : ℤ))) /
          (1 - (Nat.card K : ℚ) ^ (-((2 * m : ℕ) : ℤ))) := by
      rw [hm_neg', neg_one_mul, sub_neg_eq_add, hden_eq,
        div_mul_cancel_right₀ (by positivity : (0 : ℚ) < 1 + _).ne']
      exact (one_le_inv₀ hz_m.1).mpr hz_m.2
    calc lcdFactor (Nat.card K) ≤ 1 - (Nat.card K : ℚ) / ((Nat.card K : ℚ) ^ 2 - 1) :=
          lcdFactor_le_one_sub_q_div hq3
      _ = 1 * _ := (one_mul _).symm
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul hpref hodd_ge hnonneg2 (zero_le_one.trans hpref)

private lemma lcdFactor_le_lcdProb_of_le_half (K : Type*) [Field K] [Fintype K]
    [Invertible (2 : K)] {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n)
    (hne : ¬ (n = 2 ∧ k = 1 ∧ IsSquare (-1 : K))) : lcdFactor (Nat.card K) ≤ lcdProb K n k := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn_even | hn_odd
  · rw [lcdProb_eq_prod_even_even K hk0 hk hk_even hn_even]
    exact lcdFactor_le_prod_odd_div hq3 (k / 2) _
      fun i hi ↦ by have := Finset.mem_range.mp hi; omega
  · rw [lcdProb_eq_prod_even_odd K hk0 hk hk_even hn_odd]
    exact lcdFactor_le_prod_odd_div hq3 (k / 2) _
      fun i hi ↦ by have := Finset.mem_range.mp hi; omega
  · exact lcdProb_odd_even_ge_lcdFactor K hk0 hk hk_odd hn_even hne
  · rw [lcdProb_eq_prod_odd_odd K hk0 hk hk_odd hn_odd]
    exact lcdFactor_le_prod_odd_div hq3 ((k + 1) / 2) _
      fun i hi ↦ by have := Finset.mem_range.mp hi; omega

/-- Sharp characterization of `lem:prob-hull`: for $k \le n$ and $2 \in K^\times$,
$\gamma_q \le p_{n,k,q}^0$ holds if and only if $(n, k, -1 \text{ a square})$ is not the sole
anomalous case $(2, 1, \mathrm{True})$. -/
theorem lcdFactor_le_lcdProb_iff (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    {n k : ℕ} (hk : k ≤ n) :
    lcdFactor (Nat.card K) ≤ lcdProb K n k ↔ ¬ (n = 2 ∧ k = 1 ∧ IsSquare (-1 : K)) := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  constructor
  · rintro hle ⟨rfl, rfl, hsq⟩
    exact (not_le_of_gt (lcdProb_two_one_of_isSquare_neg_one K hsq).2.1) hle
  · intro hne
    by_cases hk0 : k = 0
    · subst hk0; rw [lcdProb_zero_right]; exact (lcdFactor_lt_one (by omega)).le
    · by_cases hkn : k = n
      · subst hkn; rw [lcdProb_self]; exact (lcdFactor_lt_one (by omega)).le
      · by_cases hhalf : 2 * k ≤ n
        · exact lcdFactor_le_lcdProb_of_le_half K (Nat.pos_of_ne_zero hk0) hhalf hne
        · rw [← lcdProb_sub_eq K hk]; exact lcdFactor_le_lcdProb_of_le_half K (by omega)
            (by omega) fun ⟨hn2, hsub1, hsq⟩ ↦ hne ⟨hn2, by omega, hsq⟩

/-- Unconditional lower bound (`lem:prob-hull`, second claim): for all $0 \le k \le n$ and
$2 \in K^\times$, $\frac{1}{2} \le p_{n,k,q}^0$. -/
theorem one_half_le_lcdProb (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    {n k : ℕ} (hk : k ≤ n) : (1 / 2 : ℚ) ≤ lcdProb K n k := by
  by_cases hbad : n = 2 ∧ k = 1 ∧ IsSquare (-1 : K)
  · rcases hbad with ⟨rfl, rfl, hsq⟩; exact (lcdProb_two_one_of_isSquare_neg_one K hsq).2.2
  · exact (one_half_le_lcdFactor (FiniteField.three_le_natCard (K := K))).trans
      ((lcdFactor_le_lcdProb_iff K hk).mpr hbad)

/-- Corrected `lem:prob-hull`: away from $(n, k) = (2, 1)$ with $-1$ a square in $K$, the fraction
of LCD codes is at least $\gamma_q$. -/
theorem lem_prob_hull_corrected (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    {n k : ℕ} (hk : k ≤ n) (hne : ¬ (n = 2 ∧ k = 1 ∧ IsSquare (-1 : K))) :
    lcdFactor (Nat.card K) ≤ ((LCDCodeSet K n k).card : ℚ) / ((CodeSet K n k).card : ℚ) := by
  rw [← lcdProb_def]; exact (lcdFactor_le_lcdProb_iff K hk).mpr hne

/-- Corrected `cor:prob-hull`: away from $(n, k) = (2, 1)$ with $-1$ a square in $K$, the fraction
of full-row-rank $k \times n$ matrices satisfying $\det(A A^{\mathsf{T}}) \neq 0$ is at least
$\gamma_q$. -/
theorem cor_prob_hull_corrected (K : Type*) [Field K] [Finite K] [Invertible (2 : K)]
    {n k : ℕ} (hk : k ≤ n) (hne : ¬ (n = 2 ∧ k = 1 ∧ IsSquare (-1 : K))) :
    lcdFactor (Nat.card K) ≤
      (Nat.card {A : FullRankMat K n k // (A.1 * A.1ᵀ).det ≠ 0} : ℚ) /
        (Nat.card (FullRankMat K n k) : ℚ) := by
  cases nonempty_fintype K; rw [lcdProb_eq_matrix_prob]
  exact (lcdFactor_le_lcdProb_iff K hk).mpr hne

/-- Distribution form of corrected `cor:prob-hull` under `unifFullRankPMF K n k hk`. -/
theorem cor_prob_hull_unifFullRankPMF_corrected (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : k ≤ n) (hne : ¬ (n = 2 ∧ k = 1 ∧ IsSquare (-1 : K))) :
    (lcdFactor (Nat.card K) : ℝ) ≤ ∑ A : Matrix (Fin k) (Fin n) K with (A * Aᵀ).det ≠ 0,
      (unifFullRankPMF K n k hk A).toReal := by
  rw [lcdProb_eq_unifFullRankPMF K hk]; exact_mod_cast (lcdFactor_le_lcdProb_iff K hk).mpr hne

/-- Explicit counterexample to the unrestricted `lem:prob-hull` / `cor:prob-hull` statement over
$K = \mathbb{F}_5$ at $(n, k) = (2, 1)$: $p_{2,1,5}^0 = \frac{2}{3} < \frac{3}{4} = \gamma_5$. -/
theorem erratum_lem_prob_hull_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    lcdProb (ZMod 5) 2 1 = 2 / 3 ∧ lcdFactor 5 = 3 / 4 ∧ lcdProb (ZMod 5) 2 1 < lcdFactor 5 ∧
      (Nat.card {A : FullRankMat (ZMod 5) 2 1 // (A.1 * A.1ᵀ).det ≠ 0} : ℚ) /
          (Nat.card (FullRankMat (ZMod 5) 2 1) : ℚ) = 2 / 3 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  have h21 := (lcdProb_two_one_of_isSquare_neg_one (ZMod 5) ⟨2, by decide⟩).1
  rw [Nat.card_zmod] at h21
  have hp : lcdProb (ZMod 5) 2 1 = 2 / 3 := by rw [h21]; norm_num
  have hf : lcdFactor 5 = 3 / 4 := by rw [lcdFactor_def]; norm_num
  have hmat := lcdProb_eq_matrix_prob (ZMod 5) 2 1; rw [hp] at hmat
  exact ⟨hp, hf, by linarith, hmat⟩

end LCDFactorAndErratum

end Papers.arxiv_2610_08664

end

