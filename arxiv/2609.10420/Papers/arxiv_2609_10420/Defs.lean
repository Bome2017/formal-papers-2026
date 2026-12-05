module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Junyu Ren,
   "Pierce-Birkhoff conjecture is false", arXiv:2609.10420, https://arxiv.org/abs/2609.10420.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

/-!
# Core Definitions for the Counterexample to the Pierce–Birkhoff Conjecture

This module defines semialgebraic partitions, semialgebraic splines, piecewise quadratic
semialgebraic splines, finite lattice combinations of polynomials, the Pierce–Birkhoff conjecture,
the 30-dimensional space `SpaceV` of pairs of `5 × 5` real symmetric matrices, the 40 defining
quadratic forms `quadForm`, their pointwise minimum `minForm`, and the piecewise quadratic
counterexample function `counterexampleFn`.

## Main declarations

* `Papers.arxiv_2609_10420.IsSemialgebraicPartition`: finite partition of `σ → ℝ` into
  semialgebraic sets.
* `Papers.arxiv_2609_10420.IsSemialgebraicSpline`: continuous piecewise polynomial function on a
  finite semialgebraic partition.
* `Papers.arxiv_2609_10420.IsPiecewiseQuadraticSpline`: continuous piecewise quadratic function on
  a finite semialgebraic partition.
* `Papers.arxiv_2609_10420.IsPolyLatticeCombination`: finite max-min lattice combination of
  multivariate polynomials.
* `Papers.arxiv_2609_10420.PierceBirkhoffConjecture`: the Pierce–Birkhoff conjecture in dimension
  `n`.
* `Papers.arxiv_2609_10420.Sym5`, `Papers.arxiv_2609_10420.SpaceV`: the 30-dimensional space
  `S²(ℝ⁵) × S²(ℝ⁵)` and its linear equivalence `coordEquivV` with `Fin 30 → ℝ`.
* `Papers.arxiv_2609_10420.quadForm`, `Papers.arxiv_2609_10420.minForm`,
  `Papers.arxiv_2609_10420.counterexampleFn`: the 40 quadratic forms `q_{ij,±}`, their minimum
  `h(X, Y)`, and the 30-dimensional counterexample function `f(X, Y)`.

## Source correspondence

* Introduction (Equations `(1)`–`(3)` and Conjecture 1) of `arXiv:2609.10420`.
* Section 1 (Equation `(4)`) of `arXiv:2609.10420`.
-/

@[expose] public section

noncomputable section

open Function MvPolynomial Set

namespace Papers.arxiv_2609_10420

/-! ### Semialgebraic splines, lattice combinations, and the Pierce–Birkhoff conjecture -/

/-- A finite collection `P : Fin r → Set (σ → ℝ)` is a *semialgebraic partition* of `σ → ℝ` if each
piece is semialgebraic (`TauCeti.IsSemialgebraic`), the pieces are pairwise disjoint, and their
union is the entire space. -/
def IsSemialgebraicPartition {σ : Type*} (r : ℕ) (P : Fin r → Set (σ → ℝ)) : Prop :=
  (∀ i, TauCeti.IsSemialgebraic (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ

/-- Definitional expansion of `IsSemialgebraicPartition`. -/
theorem isSemialgebraicPartition_def {σ : Type*} {r : ℕ} {P : Fin r → Set (σ → ℝ)} :
    IsSemialgebraicPartition r P ↔
      (∀ i, TauCeti.IsSemialgebraic (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ :=
  Iff.rfl

/-- Every point of `σ → ℝ` belongs to a unique piece of a semialgebraic partition. -/
theorem IsSemialgebraicPartition.existsUnique_mem {σ : Type*} {r : ℕ} {P : Fin r → Set (σ → ℝ)}
    (hP : IsSemialgebraicPartition r P) (x : σ → ℝ) : ∃! i, x ∈ P i := by
  have hx : x ∈ ⋃ i, P i := hP.2.2.symm ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.mp (hP.2.1 hji) hj hi

/-- A function `f : (σ → ℝ) → ℝ` is a *semialgebraic spline* if it is continuous and agrees with
some polynomial `g i` on each piece `P i` of a finite semialgebraic partition of `σ → ℝ`. -/
def IsSemialgebraicSpline {σ : Type*} (f : (σ → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ (r : ℕ) (P : Fin r → Set (σ → ℝ)) (g : Fin r → MvPolynomial σ ℝ),
    IsSemialgebraicPartition r P ∧ ∀ i x, x ∈ P i → f x = MvPolynomial.eval x (g i)

/-- Definitional expansion of `IsSemialgebraicSpline`. -/
theorem isSemialgebraicSpline_def {σ : Type*} {f : (σ → ℝ) → ℝ} :
    IsSemialgebraicSpline f ↔
      Continuous f ∧ ∃ (r : ℕ) (P : Fin r → Set (σ → ℝ)) (g : Fin r → MvPolynomial σ ℝ),
        IsSemialgebraicPartition r P ∧ ∀ i x, x ∈ P i → f x = MvPolynomial.eval x (g i) :=
  Iff.rfl

/-- On a semialgebraic partition, piecewise agreement `∀ i x, x ∈ P i → f x = eval x (g i)` is
equivalent to the indicator-sum decomposition `f x = ∑ i, (P i).indicator (eval · (g i)) x`. -/
theorem IsSemialgebraicPartition.piecewise_eq_iff_indicator_sum {σ : Type*} {r : ℕ}
    {P : Fin r → Set (σ → ℝ)} (hP : IsSemialgebraicPartition r P)
    (g : Fin r → MvPolynomial σ ℝ) (f : (σ → ℝ) → ℝ) :
    (∀ i x, x ∈ P i → f x = MvPolynomial.eval x (g i)) ↔
      ∀ x, f x = ∑ i, (P i).indicator (fun y ↦ MvPolynomial.eval y (g i)) x := by
  refine ⟨fun h x ↦ ?_, fun h i x hx ↦ ?_⟩
  · obtain ⟨i₀, hi₀, huniq⟩ := hP.existsUnique_mem x
    rw [Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hi₀, h i₀ x hi₀]
    · intro j _ hji
      rw [Set.indicator_of_notMem (fun hj ↦ hji (huniq j hj))]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  · rw [h x, Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hx]
    · intro j _ hji
      have hj : x ∉ P j := fun hj ↦ Set.disjoint_left.mp (hP.2.1 hji) hj hx
      rw [Set.indicator_of_notMem hj]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

/-- A function `f : (σ → ℝ) → ℝ` is a *piecewise quadratic semialgebraic spline* if it is
continuous and agrees with a polynomial of total degree at most `2` on each piece of a finite
semialgebraic partition. -/
def IsPiecewiseQuadraticSpline {σ : Type*} (f : (σ → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ (r : ℕ) (P : Fin r → Set (σ → ℝ)) (g : Fin r → MvPolynomial σ ℝ),
    IsSemialgebraicPartition r P ∧ (∀ i, (g i).totalDegree ≤ 2) ∧
      ∀ i x, x ∈ P i → f x = MvPolynomial.eval x (g i)

/-- Every piecewise quadratic semialgebraic spline is a semialgebraic spline. -/
theorem IsPiecewiseQuadraticSpline.isSemialgebraicSpline {σ : Type*} {f : (σ → ℝ) → ℝ}
    (hf : IsPiecewiseQuadraticSpline f) : IsSemialgebraicSpline f :=
  let ⟨hcont, r, P, g, hP, _, hfg⟩ := hf
  ⟨hcont, r, P, g, hP, hfg⟩

/-- A function `f : (σ → ℝ) → ℝ` is a *finite lattice combination of polynomials* if it can be
expressed as `f(x) = max_{i} min_{j} P_{ij}(x)` for a nonempty finite grid of multivariate
polynomials `P : Fin (p + 1) → Fin (q + 1) → MvPolynomial σ ℝ`. -/
def IsPolyLatticeCombination {σ : Type*} (f : (σ → ℝ) → ℝ) : Prop :=
  ∃ (p q : ℕ) (P : Fin (p + 1) → Fin (q + 1) → MvPolynomial σ ℝ),
    ∀ x, f x = ⨆ i, ⨅ j, MvPolynomial.eval x (P i j)

/-- Definitional expansion of `IsPolyLatticeCombination`. -/
theorem isPolyLatticeCombination_def {σ : Type*} {f : (σ → ℝ) → ℝ} :
    IsPolyLatticeCombination f ↔
      ∃ (p q : ℕ) (P : Fin (p + 1) → Fin (q + 1) → MvPolynomial σ ℝ),
        ∀ x, f x = ⨆ i, ⨅ j, MvPolynomial.eval x (P i j) :=
  Iff.rfl

/-- Every polynomial function is a finite lattice combination of polynomials. -/
theorem isPolyLatticeCombination_eval {σ : Type*} (g : MvPolynomial σ ℝ) :
    IsPolyLatticeCombination (fun x ↦ MvPolynomial.eval x g) :=
  ⟨0, 0, fun _ _ ↦ g, fun x ↦ by simp⟩

/-- The *Pierce–Birkhoff conjecture* in dimension `n`: every continuous semialgebraic spline on
`Fin n → ℝ` is a finite lattice combination of polynomials. -/
def PierceBirkhoffConjecture (n : ℕ) : Prop :=
  ∀ f : (Fin n → ℝ) → ℝ, IsSemialgebraicSpline f → IsPolyLatticeCombination f

/-- The full Pierce–Birkhoff conjecture across all finite dimensions `n : ℕ`. -/
def FullPierceBirkhoffConjecture : Prop :=
  ∀ n : ℕ, PierceBirkhoffConjecture n

/-! ### The 30-dimensional symmetric-matrix pair space -/

/-- The 15-dimensional space `S²(ℝ⁵)` of `5 × 5` real symmetric matrices, realized via Mathlib's
self-adjoint submodule `selfAdjoint.submodule ℝ (Matrix (Fin 5) (Fin 5) ℝ)`. -/
abbrev Sym5 : Type := selfAdjoint.submodule ℝ (Matrix (Fin 5) (Fin 5) ℝ)

/-- The 30-dimensional vector space `𝕍 = S²(ℝ⁵) × S²(ℝ⁵)` of pairs of `5 × 5` real symmetric
matrices. -/
abbrev SpaceV : Type := Sym5 × Sym5

/-- Canonical equivalence between the doubled upper-triangular index set
`TauCeti.upperTriangle 5 ⊕ TauCeti.upperTriangle 5` and `Fin 30`. -/
def symPairIndexEquiv : TauCeti.upperTriangle 5 ⊕ TauCeti.upperTriangle 5 ≃ Fin 30 :=
  (Fintype.equivFin _).trans (finCongr (by
    rw [Fintype.card_sum, TauCeti.card_upperTriangle]))

/-- Auxiliary linear equivalence identifying `(α ⊕ β → ℝ)` with `(α → ℝ) × (β → ℝ)`. -/
def sumFunLinearEquiv (α β : Type*) :
    (α ⊕ β → ℝ) ≃ₗ[ℝ] (α → ℝ) × (β → ℝ) where
  toEquiv := Equiv.sumArrowEquivProdArrow α β ℝ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate linear equivalence `coordEquivV : SpaceV ≃ₗ[ℝ] (Fin 30 → ℝ)` induced by the
upper-triangular coordinates `TauCeti.symmetricCoordinates 5` on each symmetric matrix factor. -/
def coordEquivV : SpaceV ≃ₗ[ℝ] (Fin 30 → ℝ) :=
  (((TauCeti.symmetricCoordinates 5).toLinearEquiv.prodCongr
      (TauCeti.symmetricCoordinates 5).toLinearEquiv).trans
    (sumFunLinearEquiv (TauCeti.upperTriangle 5) (TauCeti.upperTriangle 5)).symm).trans
    (LinearEquiv.funCongrLeft ℝ ℝ symPairIndexEquiv.symm)

@[simp]
theorem coordEquivV_apply (z : SpaceV) (k : Fin 30) :
    coordEquivV z k = match symPairIndexEquiv.symm k with
      | Sum.inl ij => (z.1 : Matrix (Fin 5) (Fin 5) ℝ) ij.1.1 ij.1.2
      | Sum.inr ij => (z.2 : Matrix (Fin 5) (Fin 5) ℝ) ij.1.1 ij.1.2 := by
  simp only [coordEquivV, sumFunLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply]
  cases symPairIndexEquiv.symm k <;> simp [Equiv.sumArrowEquivProdArrow]

/-- `SpaceV` has real dimension `30`. -/
theorem finrank_spaceV : Module.finrank ℝ SpaceV = 30 := by
  rw [Module.finrank_prod, TauCeti.finrank_symmetricMatrix]

/-! ### The 40 quadratic forms and the counterexample function -/

/-- Ordered off-diagonal index pairs `(i, j)` in `Fin 5 × Fin 5` with `i ≠ j`. -/
abbrev OffDiagPair : Type := {ij : Fin 5 × Fin 5 // ij.1 ≠ ij.2}

/-- Index type for the `5 · 4 · 2 = 40` homogeneous quadratic forms `q_{ij,±}`. -/
abbrev FormIndex : Type := OffDiagPair × Bool

/-- `FormIndex` is nonempty (for example `((0, 1), true)`). -/
instance instNonemptyFormIndex : Nonempty FormIndex :=
  ⟨(⟨(0, 1), by decide⟩, true)⟩

/-- There are `40` defining quadratic forms `q_{ij,±}`. -/
theorem card_formIndex : Fintype.card FormIndex = 40 := by
  have hpair : Fintype.card OffDiagPair = 20 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
    have hdiag : Fintype.card {ij : Fin 5 × Fin 5 // ij.1 = ij.2} = 5 := by
      refine Fintype.card_congr
        (Equiv.mk (fun x : {ij : Fin 5 × Fin 5 // ij.1 = ij.2} ↦ x.1.1)
          (fun i ↦ ⟨(i, i), rfl⟩)
          (fun ⟨⟨i, j⟩, hij⟩ ↦ Subtype.ext (Prod.ext rfl hij))
          (fun _ ↦ rfl))
    rw [hdiag]
  rw [Fintype.card_prod, hpair, Fintype.card_bool]

/-- The matrix product `P = X * Y` associated to a pair `z = (X, Y) : SpaceV`. -/
def prodMat (z : SpaceV) : Matrix (Fin 5) (Fin 5) ℝ :=
  (z.1 : Matrix (Fin 5) (Fin 5) ℝ) * (z.2 : Matrix (Fin 5) (Fin 5) ℝ)

/-- Definitional expansion of `prodMat`. -/
theorem prodMat_def (z : SpaceV) :
    prodMat z = (z.1 : Matrix (Fin 5) (Fin 5) ℝ) * (z.2 : Matrix (Fin 5) (Fin 5) ℝ) :=
  rfl

/-- Positive-sign quadratic form `q_{ij,+}(X, Y) = P_{ii} + 4 P_{ij}` where `P = X * Y`. -/
def quadFormPos (i j : Fin 5) (z : SpaceV) : ℝ :=
  prodMat z i i + 4 * prodMat z i j

/-- Definitional expansion of `quadFormPos`. -/
theorem quadFormPos_def (i j : Fin 5) (z : SpaceV) :
    quadFormPos i j z = prodMat z i i + 4 * prodMat z i j :=
  rfl

/-- Negative-sign quadratic form `q_{ij,-}(X, Y) = P_{ii} - 4 P_{ij}` where `P = X * Y`. -/
def quadFormNeg (i j : Fin 5) (z : SpaceV) : ℝ :=
  prodMat z i i - 4 * prodMat z i j

/-- Definitional expansion of `quadFormNeg`. -/
theorem quadFormNeg_def (i j : Fin 5) (z : SpaceV) :
    quadFormNeg i j z = prodMat z i i - 4 * prodMat z i j :=
  rfl

/-- The `40` homogeneous quadratic forms `q_{ij,±}(X, Y) = P_{ii} ± 4 P_{ij}` indexed by
`idx : FormIndex`. -/
def quadForm (idx : FormIndex) (z : SpaceV) : ℝ :=
  let P := prodMat z
  P idx.1.1.1 idx.1.1.1 + (if idx.2 then (4 : ℝ) else (-4 : ℝ)) * P idx.1.1.1 idx.1.1.2

/-- Definitional expansion of `quadForm`. -/
theorem quadForm_def (idx : FormIndex) (z : SpaceV) :
    quadForm idx z =
      prodMat z idx.1.1.1 idx.1.1.1 +
        (if idx.2 then (4 : ℝ) else (-4 : ℝ)) * prodMat z idx.1.1.1 idx.1.1.2 :=
  rfl

@[simp]
theorem quadForm_true (ij : OffDiagPair) (z : SpaceV) :
    quadForm (ij, true) z = quadFormPos ij.1.1 ij.1.2 z := by
  simp [quadForm, quadFormPos]

@[simp]
theorem quadForm_false (ij : OffDiagPair) (z : SpaceV) :
    quadForm (ij, false) z = quadFormNeg ij.1.1 ij.1.2 z := by
  simp [quadForm, quadFormNeg, sub_eq_add_neg]

/-- The pointwise minimum `h(X, Y) = min_{i ≠ j, ±} q_{ij,±}(X, Y)` of the 40 quadratic forms. -/
def minForm (z : SpaceV) : ℝ :=
  ⨅ idx : FormIndex, quadForm idx z

/-- Definitional expansion of `minForm`. -/
theorem minForm_def (z : SpaceV) :
    minForm z = ⨅ idx : FormIndex, quadForm idx z :=
  rfl

/-- `minForm z ≤ quadForm idx z` for every index `idx`. -/
theorem minForm_le (z : SpaceV) (idx : FormIndex) : minForm z ≤ quadForm idx z :=
  ciInf_le (Set.toFinite _).bddBelow idx

/-- `c < minForm z` if and only if `c < quadForm idx z` for every index `idx`. -/
theorem lt_minForm_iff {c : ℝ} {z : SpaceV} :
    c < minForm z ↔ ∀ idx : FormIndex, c < quadForm idx z := by
  rw [minForm_def, Finite.lt_ciInf_iff]

/-- `minForm z ≤ c` if and only if `quadForm idx z ≤ c` for some index `idx`. -/
theorem minForm_le_iff {c : ℝ} {z : SpaceV} :
    minForm z ≤ c ↔ ∃ idx : FormIndex, quadForm idx z ≤ c := by
  rw [minForm_def, Finite.ciInf_le_iff]

/-- The 30-dimensional counterexample function `f : SpaceV → ℝ`:
`f(X, Y) = h(X, Y)` when `h(X, Y) > 0` and `det X > 0`, and `0` otherwise. -/
def counterexampleFn (z : SpaceV) : ℝ :=
  if 0 < minForm z ∧ 0 < (z.1 : Matrix (Fin 5) (Fin 5) ℝ).det then minForm z else 0

/-- Definitional expansion of `counterexampleFn`. -/
theorem counterexampleFn_def (z : SpaceV) :
    counterexampleFn z =
      if 0 < minForm z ∧ 0 < (z.1 : Matrix (Fin 5) (Fin 5) ℝ).det then minForm z else 0 :=
  rfl

/-- Coordinate realization of `counterexampleFn` on `Fin 30 → ℝ`. -/
def counterexampleCoordFn : (Fin 30 → ℝ) → ℝ :=
  counterexampleFn ∘ coordEquivV.symm

@[simp]
theorem counterexampleCoordFn_apply (x : Fin 30 → ℝ) :
    counterexampleCoordFn x = counterexampleFn (coordEquivV.symm x) :=
  rfl

/-- Evaluating `counterexampleCoordFn` at `coordEquivV z` recovers `counterexampleFn z`. -/
theorem counterexampleCoordFn_coordEquivV (z : SpaceV) :
    counterexampleCoordFn (coordEquivV z) = counterexampleFn z := by
  simp [counterexampleCoordFn]

end Papers.arxiv_2609_10420
