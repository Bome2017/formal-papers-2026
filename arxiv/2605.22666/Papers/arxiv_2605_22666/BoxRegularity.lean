module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Balázs Szegedy,
"Holographic functions and neural networks", arXiv:2605.22666 (v1),
https://arxiv.org/abs/2605.22666. Original paper copyright (c) 2026 Balázs Szegedy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.UniformOn
public import TauCeti.Order.Partition.Finpartition
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Set.Finite.Range
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Simultaneous Box Regularity for Bounded Product Arrays

This module formalizes the simultaneous weak box regularity lemma and the box regularity
theorem for `[0, 1]`-valued `k`-arrays tested against product boxes under possibly distinct
coordinate probability measures on a finite carrier.

## Main declarations

* `MeasureTheory.boxIntegralProd` and `MeasureTheory.boxNormProd`: the integral of a
  `k`-array over a product box `A 0 ×ˢ ... ×ˢ A (k - 1)` and the box norm (supremum of absolute
  box integrals).
* `MeasureTheory.prodCondExp`: conditional expectation on product cells of a finite partition of
  the carrier, using value `0` on cells of product measure zero.
* `MeasureTheory.prodCondExp_l2_sub_eq`: weighted `L²` Pythagoras identity under partition
  refinement.
* `MeasureTheory.exists_finpartition_le_card_le_of_boxes` and
  `MeasureTheory.exists_refinement_prodCondExp_energy_add_sq_lt`: refinement along a product box
  and strict Cauchy--Schwarz energy gain.
* `MeasureTheory.weakBoxBound` and
  `MeasureTheory.exists_finpartition_le_boxNormProd_sub_prodCondExp_le`: simultaneous weak box
  regularity refining a given initial partition `P₀` into at most
  `M₀ * 2 ^ (k * ⌈t * η⁻¹ ^ 2⌉₊)` parts.
* `MeasureTheory.boxRegularityBound` and `MeasureTheory.exists_partition_stepArray_box_approx`:
  box regularity on `Fin n` producing a step array approximation with `[0, 1]`-valued weights
  on at most `2 ^ (k * ⌈t * η⁻¹ ^ 2⌉₊)` parts.
* `MeasureTheory.boxRegularity_benchmark_fin4`: concrete intended-domain instantiation on
  `Fin 2 → Fin 4` with distinct coordinate probability measures.

## Source correspondence

Formalized from Balázs Szegedy, *"Holographic functions and neural networks"*,
arXiv:2605.22666v1 (`holoarxiv.tex`):

* Section 6: box norm, conditional expectation, energy increment,
  and Lemma `\label{lem:weak-box}` (`exists_finpartition_le_boxNormProd_sub_prodCondExp_le`).
* Section 3: box regularity theorem
  (`exists_partition_stepArray_box_approx`) and its proof from `\label{lem:weak-box}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace MeasureTheory

section BoxNorm

/-- The integral of a function `h : (Fin k → X) → ℝ` over a product box `A 0 × ... × A (k - 1)`
with respect to the product measure `Measure.pi μ`. -/
def boxIntegralProd {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : Fin k → Measure X) (h : (Fin k → X) → ℝ) (A : Fin k → Set X) : ℝ :=
  ∫ x : Fin k → X,
    h x * (∏ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) (x j)) ∂(Measure.pi μ)

/-- Unfolding lemma for `boxIntegralProd`. -/
theorem boxIntegralProd_def {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : Fin k → Measure X) (h : (Fin k → X) → ℝ) (A : Fin k → Set X) :
    boxIntegralProd μ h A =
      ∫ x : Fin k → X,
        h x * (∏ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) (x j)) ∂(Measure.pi μ) := by
  rw [boxIntegralProd]

private theorem prod_indicator_one_eq_pi_indicator {X : Type*} {k : ℕ}
    (A : Fin k → Set X) (x : Fin k → X) :
    (∏ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) (x j)) =
      (Set.univ.pi A).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  by_cases hx : x ∈ Set.univ.pi A
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx j (Set.mem_univ j)) _
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)

/-- A product box integral equals the set integral over the product box `Set.univ.pi A`. -/
theorem boxIntegralProd_eq_setIntegral {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X) (h : (Fin k → X) → ℝ)
    (A : Fin k → Set X) :
    boxIntegralProd μ h A = ∫ x in Set.univ.pi A, h x ∂(Measure.pi μ) := by
  rw [boxIntegralProd_def, ← integral_indicator (MeasurableSet.univ_pi fun _ ↦
    MeasurableSet.of_discrete)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp_rw [prod_indicator_one_eq_pi_indicator]
  by_cases hx : x ∈ Set.univ.pi A
  · simp [hx]
  · simp [hx]

/-- On a finite discrete space with coordinate probability measures, `boxIntegralProd` unfolds to
a weighted finite sum over `Fin k → X`. -/
theorem boxIntegralProd_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] (h : (Fin k → X) → ℝ) (A : Fin k → Set X) :
    boxIntegralProd μ h A =
      ∑ x : Fin k → X, (∏ j : Fin k, (μ j).real {x j}) *
        (h x * ∏ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) (x j)) := by
  rw [boxIntegralProd_def, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

/-- Linearity of `boxIntegralProd` under subtraction on a finite discrete probability space. -/
theorem boxIntegralProd_sub {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] (h₁ h₂ : (Fin k → X) → ℝ) (A : Fin k → Set X) :
    boxIntegralProd μ (fun x ↦ h₁ x - h₂ x) A =
      boxIntegralProd μ h₁ A - boxIntegralProd μ h₂ A := by
  simp only [boxIntegralProd_def, sub_mul]
  exact integral_sub Integrable.of_finite Integrable.of_finite

/-- The box norm of a function `h : (Fin k → X) → ℝ` with respect to product measure
`Measure.pi μ`: the supremum of `|boxIntegralProd μ h A|` over all product boxes `A`. -/
def boxNormProd {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : Fin k → Measure X) (h : (Fin k → X) → ℝ) : ℝ :=
  sSup (Set.range fun A : Fin k → Set X ↦ |boxIntegralProd μ h A|)

/-- Unfolding lemma for `boxNormProd`. -/
theorem boxNormProd_def {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : Fin k → Measure X) (h : (Fin k → X) → ℝ) :
    boxNormProd μ h = sSup (Set.range fun A : Fin k → Set X ↦ |boxIntegralProd μ h A|) := by
  rw [boxNormProd]

/-- Every absolute product box integral is at most the box norm. -/
theorem abs_boxIntegralProd_le_boxNormProd {X : Type*} [Finite X] [MeasurableSpace X] {k : ℕ}
    (μ : Fin k → Measure X) (h : (Fin k → X) → ℝ) (A : Fin k → Set X) :
    |boxIntegralProd μ h A| ≤ boxNormProd μ h := by
  rw [boxNormProd_def]
  exact le_csSup (Set.finite_range _).bddAbove ⟨A, rfl⟩

/-- The box norm is nonnegative. -/
theorem boxNormProd_nonneg {X : Type*} [Finite X] [MeasurableSpace X] {k : ℕ}
    (μ : Fin k → Measure X) (h : (Fin k → X) → ℝ) :
    0 ≤ boxNormProd μ h :=
  (abs_nonneg _).trans (abs_boxIntegralProd_le_boxNormProd μ h fun _ ↦ ∅)

/-- The box norm is at most `η` if and only if every product box integral has absolute value at
most `η`. -/
theorem boxNormProd_le_iff {X : Type*} [Finite X] [MeasurableSpace X] {k : ℕ}
    (μ : Fin k → Measure X) (h : (Fin k → X) → ℝ) {η : ℝ} :
    boxNormProd μ h ≤ η ↔ ∀ A : Fin k → Set X, |boxIntegralProd μ h A| ≤ η := by
  rw [boxNormProd_def, csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _),
    Set.forall_mem_range]

/-- Any strict lower bound on `boxNormProd μ h` is exceeded by some product box integral in
absolute value. -/
theorem exists_lt_abs_boxIntegralProd_of_boxNormProd_gt {X : Type*} [Finite X] [MeasurableSpace X]
    {k : ℕ} (μ : Fin k → Measure X) (h : (Fin k → X) → ℝ) {η : ℝ} (hη : η < boxNormProd μ h) :
    ∃ A : Fin k → Set X, η < |boxIntegralProd μ h A| := by
  rw [boxNormProd_def, lt_csSup_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)] at hη
  obtain ⟨_, ⟨A, rfl⟩, hA⟩ := hη
  exact ⟨A, hA⟩

end BoxNorm

section CondExpAndEnergy

/-- Conditional expectation of `h : (Fin k → X) → ℝ` with respect to the product partition of
`P` and product measure `Measure.pi μ`, defined as the set average over the product cell
containing `x` (and `0` on measure-zero cells). -/
def prodCondExp {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] {k : ℕ}
    (μ : Fin k → Measure X) (P : Finpartition (Finset.univ : Finset X))
    (h : (Fin k → X) → ℝ) (x : Fin k → X) : ℝ :=
  ⨍ y in Set.univ.pi (fun j ↦ (P.part (x j) : Set X)), h y ∂(Measure.pi μ)

/-- Unfolding lemma for `prodCondExp`. -/
theorem prodCondExp_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] {k : ℕ}
    (μ : Fin k → Measure X) (P : Finpartition (Finset.univ : Finset X))
    (h : (Fin k → X) → ℝ) (x : Fin k → X) :
    prodCondExp μ P h x =
      ⨍ y in Set.univ.pi (fun j ↦ (P.part (x j) : Set X)), h y ∂(Measure.pi μ) := by
  rw [prodCondExp]

/-- Evaluation of `prodCondExp` on a point whose coordinates lie in the respective parts of a
tuple `u : Fin k → P.parts`. -/
theorem prodCondExp_apply_of_mem {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    {k : ℕ} (μ : Fin k → Measure X) (P : Finpartition (Finset.univ : Finset X))
    (h : (Fin k → X) → ℝ) {u : Fin k → P.parts} {x : Fin k → X}
    (hx : ∀ j, x j ∈ (u j : Finset X)) :
    prodCondExp μ P h x =
      ⨍ y in Set.univ.pi (fun j ↦ ((u j : Finset X) : Set X)), h y ∂(Measure.pi μ) := by
  have hpart : (fun j ↦ (P.part (x j) : Set X)) = fun j ↦ ((u j : Finset X) : Set X) := by
    ext j y
    rw [P.part_eq_of_mem (u j).2 (hx j)]
  rw [prodCondExp_def, hpart]

/-- `prodCondExp` is constant on each product cell of `P`. -/
theorem prodCondExp_eq_of_forall_part_eq {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X)
    (P : Finpartition (Finset.univ : Finset X)) (h : (Fin k → X) → ℝ) {x y : Fin k → X}
    (hxy : ∀ j, P.part (x j) = P.part (y j)) :
    prodCondExp μ P h x = prodCondExp μ P h y := by
  have hpart : (fun j ↦ (P.part (x j) : Set X)) = fun j ↦ (P.part (y j) : Set X) := by
    funext j
    rw [hxy j]
  rw [prodCondExp_def, prodCondExp_def, hpart]

private theorem setAverage_mem_Icc {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Set Ω)
    {f : Ω → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ⨍ x in s, f x ∂ν ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨average_nonneg fun x ↦ (hf x).1, ?_⟩
  let one : Ω → ℝ := fun _ ↦ 1
  have hfInt : IntegrableOn f s ν := IntegrableOn.of_finite (Set.toFinite _)
  have honeInt : IntegrableOn one s ν := IntegrableOn.of_finite (Set.toFinite _)
  have hsub : 0 ≤ ⨍ x in s, (one - f) x ∂ν :=
    average_nonneg fun x ↦ sub_nonneg.mpr (hf x).2
  rw [setAverage_sub honeInt hfInt] at hsub
  have hone : (⨍ x in s, one x ∂ν) ≤ 1 := by
    by_cases hs : ν s = 0
    · rw [setAverage_eq]
      simp [measureReal_def, hs]
    · exact le_of_eq (setAverage_const hs (measure_ne_top _ _) (1 : ℝ))
  dsimp only [one] at hsub hone
  linarith

/-- If `h` takes values in `[0, 1]`, then `prodCondExp μ P h` also takes values in `[0, 1]`. -/
theorem prodCondExp_mem_Icc {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X) [∀ j, IsProbabilityMeasure (μ j)]
    (P : Finpartition (Finset.univ : Finset X)) {h : (Fin k → X) → ℝ}
    (hh : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → X) :
    prodCondExp μ P h x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [prodCondExp_def]
  exact setAverage_mem_Icc (Measure.pi μ) _ hh

private theorem integral_eq_sum_pi_cells {X ι : Type*} [Finite X] [Fintype ι] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X) [∀ j, IsProbabilityMeasure (μ j)]
    {T : ι → Set X} (hdisj : Pairwise (Function.onFun Disjoint T)) (hcover : ⋃ a, T a = Set.univ)
    (φ : (Fin k → X) → ℝ) :
    ∫ x : Fin k → X, φ x ∂(Measure.pi μ) =
      ∑ u : Fin k → ι, ∫ x in Set.univ.pi (fun j ↦ T (u j)), φ x ∂(Measure.pi μ) := by
  let cell : (Fin k → ι) → Set (Fin k → X) := fun u ↦ Set.univ.pi (fun j ↦ T (u j))
  have hmeas : ∀ u : Fin k → ι, MeasurableSet (cell u) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hdisjCell : Pairwise (Function.onFun Disjoint cell) := by
    intro u v huv
    rw [Function.ne_iff] at huv
    obtain ⟨j, hj⟩ := huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hxu hxv
    exact Set.disjoint_left.1 (hdisj hj) (hxu j (Set.mem_univ j)) (hxv j (Set.mem_univ j))
  have huniv : ⋃ u : Fin k → ι, cell u = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hex : ∀ j : Fin k, ∃ a : ι, x j ∈ T a := fun j ↦ by
      have hx : x j ∈ ⋃ a, T a := hcover ▸ Set.mem_univ (x j)
      exact Set.mem_iUnion.1 hx
    choose u hu using hex
    exact Set.mem_iUnion.2 ⟨u, fun j _ ↦ hu j⟩
  rw [← setIntegral_univ, ← huniv]
  exact integral_iUnion_fintype hmeas hdisjCell fun _ ↦ IntegrableOn.of_finite (Set.toFinite _)

/-- Any `P`-cell-constant function has the same `Measure.pi μ`-inner product with
`prodCondExp μ P h` as with `h`. -/
theorem integral_mul_prodCondExp_eq {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X) [∀ j, IsProbabilityMeasure (μ j)]
    (P : Finpartition (Finset.univ : Finset X)) {f : (Fin k → X) → ℝ}
    (hf : ∀ x y, (∀ j, P.part (x j) = P.part (y j)) → f x = f y) (h : (Fin k → X) → ℝ) :
    ∫ x : Fin k → X, f x * prodCondExp μ P h x ∂(Measure.pi μ) =
      ∫ x : Fin k → X, f x * h x ∂(Measure.pi μ) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun p : P.parts ↦ ((p : Finset X) : Set X)) := by
    intro p q hpq
    exact Finset.disjoint_coe.2 (P.disjoint p.2 q.2 (Subtype.coe_injective.ne hpq))
  have hcover : ⋃ p : P.parts, ((p : Finset X) : Set X) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    exact Set.mem_iUnion.2 ⟨⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩,
      P.mem_part (Finset.mem_univ x)⟩
  rw [integral_eq_sum_pi_cells μ hdisj hcover, integral_eq_sum_pi_cells μ hdisj hcover]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hex : ∀ j : Fin k, ∃ xj : X, xj ∈ (u j : Finset X) := fun j ↦
    P.nonempty_of_mem_parts (u j).2
  choose x₀ hx₀ using hex
  let B : Set (Fin k → X) := Set.univ.pi fun j ↦ ((u j : Finset X) : Set X)
  have hBmeas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hfx : ∀ x ∈ B, f x = f x₀ := fun x hx ↦ hf x x₀ fun j ↦ by
    rw [P.part_eq_of_mem (u j).2 (hx j (Set.mem_univ j)), P.part_eq_of_mem (u j).2 (hx₀ j)]
  calc
    ∫ x in B, f x * prodCondExp μ P h x ∂(Measure.pi μ)
        = ∫ _x in B, f x₀ * ⨍ y in B, h y ∂(Measure.pi μ) ∂(Measure.pi μ) := by
      refine setIntegral_congr_fun hBmeas fun x hx ↦ ?_
      rw [hfx x hx, prodCondExp_apply_of_mem μ P h fun j ↦ hx j (Set.mem_univ j)]
    _ = f x₀ * ∫ _x in B, ⨍ y in B, h y ∂(Measure.pi μ) ∂(Measure.pi μ) :=
      integral_const_mul _ _
    _ = f x₀ * ∫ y in B, h y ∂(Measure.pi μ) := by
      rw [setIntegral_setAverage]
    _ = ∫ y in B, f x₀ * h y ∂(Measure.pi μ) :=
      (integral_const_mul _ _).symm
    _ = ∫ y in B, f y * h y ∂(Measure.pi μ) := by
      refine setIntegral_congr_fun hBmeas fun y hy ↦ ?_
      rw [hfx y hy]

/-- Orthogonality under refinement `Q ≤ P`: pairing `prodCondExp μ P h` with
`prodCondExp μ Q h` equals the squared `L²` norm of `prodCondExp μ P h`. -/
theorem integral_prodCondExp_mul_prodCondExp_of_le {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] {P Q : Finpartition (Finset.univ : Finset X)}
    (hQP : Q ≤ P) (h : (Fin k → X) → ℝ) :
    ∫ x : Fin k → X, prodCondExp μ P h x * prodCondExp μ Q h x ∂(Measure.pi μ) =
      ∫ x : Fin k → X, prodCondExp μ P h x ^ 2 ∂(Measure.pi μ) := by
  have hQconst : ∀ x y : Fin k → X, (∀ j, Q.part (x j) = Q.part (y j)) →
      prodCondExp μ P h x = prodCondExp μ P h y := by
    intro x y hxy
    exact prodCondExp_eq_of_forall_part_eq μ P h fun j ↦
      Finpartition.part_eq_part_of_le hQP (hxy j)
  have hPconst : ∀ x y : Fin k → X, (∀ j, P.part (x j) = P.part (y j)) →
      prodCondExp μ P h x = prodCondExp μ P h y :=
    fun _ _ hxy ↦ prodCondExp_eq_of_forall_part_eq μ P h hxy
  rw [integral_mul_prodCondExp_eq μ Q hQconst h, ← integral_mul_prodCondExp_eq μ P hPconst h]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-- Weighted `L²(Measure.pi μ)` Pythagoras identity under partition refinement `Q ≤ P`. -/
theorem prodCondExp_l2_sub_eq {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X) [∀ j, IsProbabilityMeasure (μ j)]
    {P Q : Finpartition (Finset.univ : Finset X)} (hQP : Q ≤ P) (h : (Fin k → X) → ℝ) :
    ∫ x : Fin k → X, (prodCondExp μ Q h x - prodCondExp μ P h x) ^ 2 ∂(Measure.pi μ) =
      (∫ x : Fin k → X, prodCondExp μ Q h x ^ 2 ∂(Measure.pi μ)) -
        (∫ x : Fin k → X, prodCondExp μ P h x ^ 2 ∂(Measure.pi μ)) := by
  have h1 : Integrable (fun x : Fin k → X ↦ prodCondExp μ Q h x ^ 2) (Measure.pi μ) :=
    Integrable.of_finite
  have h2 : Integrable (fun x : Fin k → X ↦ 2 * (prodCondExp μ P h x * prodCondExp μ Q h x))
      (Measure.pi μ) := Integrable.of_finite
  have h3 : Integrable (fun x : Fin k → X ↦ prodCondExp μ P h x ^ 2) (Measure.pi μ) :=
    Integrable.of_finite
  have hexp :
      (fun x : Fin k → X ↦ (prodCondExp μ Q h x - prodCondExp μ P h x) ^ 2) =
        fun x ↦ (prodCondExp μ Q h x ^ 2 -
          2 * (prodCondExp μ P h x * prodCondExp μ Q h x)) + prodCondExp μ P h x ^ 2 := by
    ext x
    ring
  rw [hexp, integral_add (Integrable.of_finite) h3, integral_sub h1 h2, integral_const_mul,
    integral_prodCondExp_mul_prodCondExp_of_le μ hQP h]
  ring

/-- The `L²(Measure.pi μ)` norm squared of `prodCondExp` is monotone under refinement. -/
theorem integral_prodCondExp_sq_mono {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {k : ℕ} (μ : Fin k → Measure X) [∀ j, IsProbabilityMeasure (μ j)]
    {P Q : Finpartition (Finset.univ : Finset X)} (hQP : Q ≤ P) (h : (Fin k → X) → ℝ) :
    ∫ x : Fin k → X, prodCondExp μ P h x ^ 2 ∂(Measure.pi μ) ≤
      ∫ x : Fin k → X, prodCondExp μ Q h x ^ 2 ∂(Measure.pi μ) := by
  have hnonneg :
      0 ≤ ∫ x : Fin k → X, (prodCondExp μ Q h x - prodCondExp μ P h x) ^ 2 ∂(Measure.pi μ) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [prodCondExp_l2_sub_eq μ hQP h] at hnonneg
  linarith

/-- Refining a finite partition `P` along a family of `k` sets `A : Fin k → Set X` yields a
refinement `Q ≤ P` with at most `2 ^ k * P.parts.card` parts such that every `A j` is a union of
parts of `Q`. -/
theorem exists_finpartition_le_card_le_of_boxes {X : Type*} [Fintype X] [DecidableEq X]
    {k : ℕ} (P : Finpartition (Finset.univ : Finset X)) (A : Fin k → Set X) :
    ∃ Q : Finpartition (Finset.univ : Finset X),
      Q ≤ P ∧ Q.parts.card ≤ 2 ^ k * P.parts.card ∧
        ∀ j : Fin k, ∀ q ∈ Q.parts, (q : Set X) ⊆ A j ∨ Disjoint (q : Set X) (A j) := by
  classical
  let F : Finset (Finset X) := Finset.univ.image fun j : Fin k ↦ (A j).toFinset
  let Q : Finpartition (Finset.univ : Finset X) := P ⊓ Finpartition.atomise Finset.univ F
  have hFcard : F.card ≤ k :=
    Finset.card_image_le.trans_eq (Finset.card_fin k)
  refine ⟨Q, inf_le_left, ?_, fun j q hq ↦ ?_⟩
  · calc
      Q.parts.card ≤ P.parts.card * 2 ^ F.card :=
        Finpartition.card_parts_inf_atomise_le P F
      _ ≤ P.parts.card * 2 ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hFcard)
      _ = 2 ^ k * P.parts.card := mul_comm _ _
  · have hmemF : (A j).toFinset ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rcases Finpartition.subset_or_disjoint_of_mem_inf_atomise hq hmemF with hsub | hdisj
    · left
      intro x hx
      simpa using hsub hx
    · right
      rw [Set.disjoint_left]
      intro x hxq hxA
      exact Finset.disjoint_left.1 hdisj hxq (by simpa using hxA)

private theorem sq_integral_mul_le_integral_sq_mul_integral_sq {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (f g : Ω → ℝ) :
    (∫ x, f x * g x ∂ν) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) * (∫ x, g x ^ 2 ∂ν) := by
  let _ := Fintype.ofFinite Ω
  have hfg : Integrable (fun x ↦ f x * g x) ν := Integrable.of_finite
  have hf2 : Integrable (fun x ↦ f x ^ 2) ν := Integrable.of_finite
  have hg2 : Integrable (fun x ↦ g x ^ 2) ν := Integrable.of_finite
  rw [integral_fintype hfg, integral_fintype hf2, integral_fintype hg2]
  simp_rw [smul_eq_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun x ↦ Real.sqrt (ν.real {x}) * f x) (fun x ↦ Real.sqrt (ν.real {x}) * g x)
  have h1 : (∑ x : Ω, (Real.sqrt (ν.real {x}) * f x) * (Real.sqrt (ν.real {x}) * g x)) =
      ∑ x : Ω, ν.real {x} * (f x * g x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc
      (Real.sqrt (ν.real {x}) * f x) * (Real.sqrt (ν.real {x}) * g x)
          = (Real.sqrt (ν.real {x}) * Real.sqrt (ν.real {x})) * (f x * g x) := by ring
      _ = ν.real {x} * (f x * g x) := by rw [Real.mul_self_sqrt measureReal_nonneg]
  have h2 : (∑ x : Ω, (Real.sqrt (ν.real {x}) * f x) ^ 2) =
      ∑ x : Ω, ν.real {x} * f x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc
      (Real.sqrt (ν.real {x}) * f x) ^ 2
          = (Real.sqrt (ν.real {x}) * Real.sqrt (ν.real {x})) * f x ^ 2 := by ring
      _ = ν.real {x} * f x ^ 2 := by rw [Real.mul_self_sqrt measureReal_nonneg]
  have h3 : (∑ x : Ω, (Real.sqrt (ν.real {x}) * g x) ^ 2) =
      ∑ x : Ω, ν.real {x} * g x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc
      (Real.sqrt (ν.real {x}) * g x) ^ 2
          = (Real.sqrt (ν.real {x}) * Real.sqrt (ν.real {x})) * g x ^ 2 := by ring
      _ = ν.real {x} * g x ^ 2 := by rw [Real.mul_self_sqrt measureReal_nonneg]
  rwa [h1, h2, h3] at hcs

/-- The total `L²(Measure.pi μ)` energy of the conditional expectations of a family
`h : Fin t → (Fin k → X) → ℝ` with respect to partition `P`. -/
def prodCondExpEnergy {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] {k t : ℕ}
    (μ : Fin k → Measure X) (P : Finpartition (Finset.univ : Finset X))
    (h : Fin t → (Fin k → X) → ℝ) : ℝ :=
  ∑ i : Fin t, ∫ x : Fin k → X, prodCondExp μ P (h i) x ^ 2 ∂(Measure.pi μ)

/-- Unfolding lemma for `prodCondExpEnergy`. -/
theorem prodCondExpEnergy_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    {k t : ℕ} (μ : Fin k → Measure X) (P : Finpartition (Finset.univ : Finset X))
    (h : Fin t → (Fin k → X) → ℝ) :
    prodCondExpEnergy μ P h =
      ∑ i : Fin t, ∫ x : Fin k → X, prodCondExp μ P (h i) x ^ 2 ∂(Measure.pi μ) := by
  rw [prodCondExpEnergy]

/-- Total conditional-expectation energy is nonnegative. -/
theorem prodCondExpEnergy_nonneg {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    {k t : ℕ} (μ : Fin k → Measure X) (P : Finpartition (Finset.univ : Finset X))
    (h : Fin t → (Fin k → X) → ℝ) :
    0 ≤ prodCondExpEnergy μ P h :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- For `[0, 1]`-valued arrays `h : Fin t → (Fin k → X) → ℝ`, the total energy is at most `t`. -/
theorem prodCondExpEnergy_le {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {k t : ℕ} (μ : Fin k → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] (P : Finpartition (Finset.univ : Finset X))
    {h : Fin t → (Fin k → X) → ℝ} (hh : ∀ i x, h i x ∈ Set.Icc (0 : ℝ) 1) :
    prodCondExpEnergy μ P h ≤ t := by
  rw [prodCondExpEnergy_def]
  calc
    (∑ i : Fin t, ∫ x : Fin k → X, prodCondExp μ P (h i) x ^ 2 ∂(Measure.pi μ))
        ≤ ∑ _i : Fin t, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        (∫ x : Fin k → X, prodCondExp μ P (h i) x ^ 2 ∂(Measure.pi μ))
            ≤ ∫ _x : Fin k → X, (1 : ℝ) ∂(Measure.pi μ) := by
          refine integral_mono Integrable.of_finite (integrable_const 1) fun x ↦ ?_
          have hmem := prodCondExp_mem_Icc μ P (hh i) x
          nlinarith [hmem.1, hmem.2]
        _ = 1 := by simp
    _ = t := by simp

private theorem boxIndicator_const_of_parts {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    {Q : Finpartition (Finset.univ : Finset X)} {A : Fin k → Set X}
    (hAQ : ∀ j : Fin k, ∀ q ∈ Q.parts, (q : Set X) ⊆ A j ∨ Disjoint (q : Set X) (A j))
    {x y : Fin k → X} (hxy : ∀ j, Q.part (x j) = Q.part (y j)) :
    (∏ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) (x j)) =
      (∏ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) (y j)) := by
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hxQ : x j ∈ Q.part (x j) := Q.mem_part (Finset.mem_univ (x j))
  have hyQ : y j ∈ Q.part (x j) := (hxy j) ▸ Q.mem_part (Finset.mem_univ (y j))
  rcases hAQ j (Q.part (x j)) (Q.part_mem.2 (Finset.mem_univ (x j))) with hsub | hdisj
  · rw [Set.indicator_of_mem (hsub hxQ), Set.indicator_of_mem (hsub hyQ)]
  · rw [Set.indicator_of_notMem (Set.disjoint_left.1 hdisj hxQ),
      Set.indicator_of_notMem (Set.disjoint_left.1 hdisj hyQ)]

/-- **Single-step energy increment.** If `boxIntegralProd` of the residual
`h i₀ - prodCondExp μ P (h i₀)` on a box `A` exceeds `η ≥ 0` in absolute value, then refining
`P` along `A` yields `Q ≤ P` with `Q.parts.card ≤ 2 ^ k * P.parts.card` and total energy strictly
more than `η ^ 2` larger. -/
theorem exists_refinement_prodCondExp_energy_add_sq_lt {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {k t : ℕ} (μ : Fin k → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] (P : Finpartition (Finset.univ : Finset X))
    (h : Fin t → (Fin k → X) → ℝ) {η : ℝ} (hη : 0 ≤ η) (i₀ : Fin t) (A : Fin k → Set X)
    (hbad : η < |boxIntegralProd μ (fun x ↦ h i₀ x - prodCondExp μ P (h i₀) x) A|) :
    ∃ Q : Finpartition (Finset.univ : Finset X),
      Q ≤ P ∧ Q.parts.card ≤ 2 ^ k * P.parts.card ∧
        prodCondExpEnergy μ P h + η ^ 2 < prodCondExpEnergy μ Q h := by
  obtain ⟨Q, hQP, hQcard, hAQ⟩ := exists_finpartition_le_card_le_of_boxes P A
  let φ : (Fin k → X) → ℝ := fun x ↦ ∏ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) (x j)
  have hφconst : ∀ x y, (∀ j, Q.part (x j) = Q.part (y j)) → φ x = φ y :=
    fun _ _ hxy ↦ boxIndicator_const_of_parts hAQ hxy
  have hpair :
      ∫ x : Fin k → X, (prodCondExp μ Q (h i₀) x - prodCondExp μ P (h i₀) x) * φ x ∂(Measure.pi μ) =
        boxIntegralProd μ (fun x ↦ h i₀ x - prodCondExp μ P (h i₀) x) A := by
    simp_rw [sub_mul]
    rw [integral_sub Integrable.of_finite Integrable.of_finite]
    have hmul : ∀ f : (Fin k → X) → ℝ,
        (fun x ↦ f x * φ x) = fun x ↦ φ x * f x := fun f ↦ by ext x; ring
    rw [hmul, integral_mul_prodCondExp_eq μ Q hφconst (h i₀)]
    simp_rw [mul_comm (φ _)]
    rw [← integral_sub Integrable.of_finite Integrable.of_finite, boxIntegralProd_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [φ]
    ring
  have hφsq : ∫ x : Fin k → X, φ x ^ 2 ∂(Measure.pi μ) ≤ 1 := by
    calc
      (∫ x : Fin k → X, φ x ^ 2 ∂(Measure.pi μ))
          ≤ ∫ _x : Fin k → X, (1 : ℝ) ∂(Measure.pi μ) := by
        refine integral_mono Integrable.of_finite (integrable_const 1) fun x ↦ ?_
        have h01 : φ x = 0 ∨ φ x = 1 := by
          dsimp only [φ]
          rw [prod_indicator_one_eq_pi_indicator]
          by_cases hx : x ∈ Set.univ.pi A
          · right; exact Set.indicator_of_mem hx _
          · left; exact Set.indicator_of_notMem hx _
        rcases h01 with h0 | h1
        · simp [h0]
        · simp [h1]
      _ = 1 := by simp
  have hsq : η ^ 2 < (boxIntegralProd μ (fun x ↦ h i₀ x - prodCondExp μ P (h i₀) x) A) ^ 2 := by
    simpa only [sq_abs] using
      sq_lt_sq' (by linarith [abs_nonneg (boxIntegralProd μ
        (fun x ↦ h i₀ x - prodCondExp μ P (h i₀) x) A)]) hbad
  have hgain :
      η ^ 2 < ∫ x : Fin k → X,
        (prodCondExp μ Q (h i₀) x - prodCondExp μ P (h i₀) x) ^ 2 ∂(Measure.pi μ) := by
    have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq (Measure.pi μ)
      (fun x ↦ prodCondExp μ Q (h i₀) x - prodCondExp μ P (h i₀) x) φ
    rw [hpair] at hcs
    have hle :
        (∫ x : Fin k → X,
          (prodCondExp μ Q (h i₀) x - prodCondExp μ P (h i₀) x) ^ 2 ∂(Measure.pi μ)) *
            (∫ x : Fin k → X, φ x ^ 2 ∂(Measure.pi μ)) ≤
          (∫ x : Fin k → X,
            (prodCondExp μ Q (h i₀) x - prodCondExp μ P (h i₀) x) ^ 2 ∂(Measure.pi μ)) * 1 :=
      mul_le_mul_of_nonneg_left hφsq (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [mul_one] at hle
    exact hsq.trans_le (hcs.trans hle)
  have hinc0 :
      ∫ x : Fin k → X, prodCondExp μ P (h i₀) x ^ 2 ∂(Measure.pi μ) + η ^ 2 <
        ∫ x : Fin k → X, prodCondExp μ Q (h i₀) x ^ 2 ∂(Measure.pi μ) := by
    rw [prodCondExp_l2_sub_eq μ hQP (h i₀)] at hgain
    linarith
  refine ⟨Q, hQP, hQcard, ?_⟩
  rw [prodCondExpEnergy_def, prodCondExpEnergy_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest :
      (∑ i ∈ Finset.univ.erase i₀,
          ∫ x : Fin k → X, prodCondExp μ P (h i) x ^ 2 ∂(Measure.pi μ)) ≤
        ∑ i ∈ Finset.univ.erase i₀,
          ∫ x : Fin k → X, prodCondExp μ Q (h i) x ^ 2 ∂(Measure.pi μ) :=
    Finset.sum_le_sum fun i _ ↦ integral_prodCondExp_sq_mono μ hQP (h i)
  linarith

end CondExpAndEnergy

section WeakBoxRegularity

/-- Explicit partition-size bound in the simultaneous weak box regularity lemma:
`M₀ * 2 ^ (k * ⌈t * η⁻¹ ^ 2⌉₊)`. -/
def weakBoxBound (k t : ℕ) (η : ℝ) (M₀ : ℕ) : ℕ :=
  M₀ * 2 ^ (k * ⌈(t : ℝ) * η⁻¹ ^ 2⌉₊)

private theorem exists_finpartition_boxNormProd_le_or_energy_add_mul_sq_lt
    {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {k t : ℕ} (μ : Fin k → Measure X) [∀ j, IsProbabilityMeasure (μ j)]
    (h : Fin t → (Fin k → X) → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∀ (m : ℕ) (P : Finpartition (Finset.univ : Finset X)),
      ∃ Q : Finpartition (Finset.univ : Finset X),
        Q ≤ P ∧ Q.parts.card ≤ (2 ^ k) ^ (m + 1) * P.parts.card ∧
          ((∀ i : Fin t, boxNormProd μ (fun x ↦ h i x - prodCondExp μ Q (h i) x) ≤ η) ∨
            prodCondExpEnergy μ P h + ((m + 1 : ℕ) : ℝ) * η ^ 2 <
              prodCondExpEnergy μ Q h) := by
  intro m
  induction m with
  | zero =>
      intro P
      by_cases hgood :
          ∀ i : Fin t, boxNormProd μ (fun x ↦ h i x - prodCondExp μ P (h i) x) ≤ η
      · refine ⟨P, le_rfl, ?_, Or.inl hgood⟩
        exact Nat.le_mul_of_pos_left _ (by positivity)
      · push Not at hgood
        obtain ⟨i₀, hi₀⟩ := hgood
        obtain ⟨A, hA⟩ := exists_lt_abs_boxIntegralProd_of_boxNormProd_gt μ _ hi₀
        obtain ⟨Q, hQP, hQcard, hQenergy⟩ :=
          exists_refinement_prodCondExp_energy_add_sq_lt μ P h hη i₀ A hA
        exact ⟨Q, hQP, by simpa using hQcard, Or.inr (by simpa using hQenergy)⟩
  | succ m ih =>
      intro P
      by_cases hgood :
          ∀ i : Fin t, boxNormProd μ (fun x ↦ h i x - prodCondExp μ P (h i) x) ≤ η
      · refine ⟨P, le_rfl, ?_, Or.inl hgood⟩
        exact Nat.le_mul_of_pos_left _ (by positivity)
      · push Not at hgood
        obtain ⟨i₀, hi₀⟩ := hgood
        obtain ⟨A, hA⟩ := exists_lt_abs_boxIntegralProd_of_boxNormProd_gt μ _ hi₀
        obtain ⟨Q, hQP, hQcard_step, hQenergy⟩ :=
          exists_refinement_prodCondExp_energy_add_sq_lt μ P h hη i₀ A hA
        obtain ⟨R, hRQ, hRcard, hRdichotomy⟩ := ih Q
        have hRbound : R.parts.card ≤ (2 ^ k) ^ (m + 1 + 1) * P.parts.card := by
          calc
            R.parts.card ≤ (2 ^ k) ^ (m + 1) * Q.parts.card := hRcard
            _ ≤ (2 ^ k) ^ (m + 1) * (2 ^ k * P.parts.card) :=
              Nat.mul_le_mul_left _ hQcard_step
            _ = (2 ^ k) ^ (m + 1 + 1) * P.parts.card := by ring
        rcases hRdichotomy with hRgood | hRenergy
        · exact ⟨R, hRQ.trans hQP, hRbound, Or.inl hRgood⟩
        · refine ⟨R, hRQ.trans hQP, hRbound, Or.inr ?_⟩
          calc
            prodCondExpEnergy μ P h + ((m + 1 + 1 : ℕ) : ℝ) * η ^ 2
                = ((m + 1 : ℕ) : ℝ) * η ^ 2 + (prodCondExpEnergy μ P h + η ^ 2) := by
                  push_cast; ring
            _ < ((m + 1 : ℕ) : ℝ) * η ^ 2 + prodCondExpEnergy μ Q h :=
              add_lt_add_right hQenergy _
            _ = prodCondExpEnergy μ Q h + ((m + 1 : ℕ) : ℝ) * η ^ 2 := by ring
            _ < prodCondExpEnergy μ R h := hRenergy

/-- **Simultaneous weak box regularity.** Given `[0, 1]`-valued `k`-arrays `h 0, ..., h (t - 1)`
on `X`, product probability measure `Measure.pi μ`, and an initial partition `P₀` with at most
`M₀` parts, there is a refinement `P ≤ P₀` into at most `weakBoxBound k t η M₀` parts whose
conditional expectations approximate every `h i` within `η` in `boxNormProd`. -/
theorem exists_finpartition_le_boxNormProd_sub_prodCondExp_le
    {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (k t : ℕ) {η : ℝ} (hη : 0 < η) (M₀ : ℕ)
    (μ : Fin k → Measure X) [∀ j, IsProbabilityMeasure (μ j)]
    (h : Fin t → (Fin k → X) → ℝ) (hh : ∀ i x, h i x ∈ Set.Icc (0 : ℝ) 1)
    (P₀ : Finpartition (Finset.univ : Finset X)) (hM₀ : P₀.parts.card ≤ M₀) :
    ∃ P : Finpartition (Finset.univ : Finset X),
      P ≤ P₀ ∧
        P.parts.card ≤ weakBoxBound k t η M₀ ∧
        ∀ i : Fin t, boxNormProd μ (fun x ↦ h i x - prodCondExp μ P (h i) x) ≤ η := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨P₀, le_rfl, ?_, fun i ↦ Fin.elim0 i⟩
    simpa [weakBoxBound] using hM₀
  · let N : ℕ := ⌈(t : ℝ) * η⁻¹ ^ 2⌉₊
    have hpos : 0 < (t : ℝ) * η⁻¹ ^ 2 := by positivity
    have hceil : (t : ℝ) * η⁻¹ ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hN1 : 1 ≤ N := by
      have hNpos : 0 < N := by exact_mod_cast hpos.trans_le hceil
      omega
    have hNsub : N - 1 + 1 = N := Nat.sub_add_cancel hN1
    obtain ⟨P, hPP₀, hPcard, hgood | henergy⟩ :=
      exists_finpartition_boxNormProd_le_or_energy_add_mul_sq_lt μ h hη.le (N - 1) P₀
    · refine ⟨P, hPP₀, ?_, hgood⟩
      calc
        P.parts.card ≤ (2 ^ k) ^ (N - 1 + 1) * P₀.parts.card := hPcard
        _ = (2 ^ k) ^ N * P₀.parts.card := by rw [hNsub]
        _ ≤ (2 ^ k) ^ N * M₀ := Nat.mul_le_mul_left _ hM₀
        _ = weakBoxBound k t η M₀ := by
          rw [weakBoxBound, ← pow_mul, mul_comm]
    · have hE0 : 0 ≤ prodCondExpEnergy μ P₀ h := prodCondExpEnergy_nonneg μ P₀ h
      have hEt : prodCondExpEnergy μ P h ≤ t := prodCondExpEnergy_le μ P hh
      have hNeta : (t : ℝ) ≤ ((N - 1 + 1 : ℕ) : ℝ) * η ^ 2 := by
        calc
          (t : ℝ) = ((t : ℝ) * η⁻¹ ^ 2) * η ^ 2 := by field_simp
          _ ≤ (N : ℝ) * η ^ 2 := mul_le_mul_of_nonneg_right hceil (sq_nonneg η)
          _ = ((N - 1 + 1 : ℕ) : ℝ) * η ^ 2 := by rw [hNsub]
      linarith

end WeakBoxRegularity

section BoxRegularity

/-- Explicit partition-size bound in the box regularity theorem: `2 ^ (k * ⌈t * η⁻¹ ^ 2⌉₊)`. -/
def boxRegularityBound (k t : ℕ) (η : ℝ) : ℕ :=
  2 ^ (k * ⌈(t : ℝ) * η⁻¹ ^ 2⌉₊)

private theorem boxIntegralProd_prodCondExp_eq_sum_step {n m : ℕ} (k : ℕ)
    (μ : Fin k → Measure (Fin n)) [∀ j, IsProbabilityMeasure (μ j)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) (e : P.parts ≃ Fin m)
    (T : Fin m → Finset (Fin n)) (hT : ∀ a : Fin m, T a = (e.symm a : Finset (Fin n)))
    (g : (Fin k → Fin n) → ℝ)
    (W : (Fin k → Fin m) → ℝ)
    (hW : ∀ u : Fin k → Fin m,
      W u = ⨍ y in Set.univ.pi (fun j ↦ (T (u j) : Set (Fin n))), g y ∂(Measure.pi μ))
    (A : Fin k → Set (Fin n)) :
    boxIntegralProd μ (prodCondExp μ P g) A =
      ∑ u : Fin k → Fin m, W u * ∏ j : Fin k, (μ j).real (A j ∩ (T (u j) : Set (Fin n))) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun a : Fin m ↦ (T a : Set (Fin n))) := by
    intro a b hab
    rw [Function.onFun, hT a, hT b]
    exact Finset.disjoint_coe.2
      (P.disjoint (e.symm a).2 (e.symm b).2 (Subtype.coe_injective.ne (e.symm.injective.ne hab)))
  have hcover : ⋃ a : Fin m, (T a : Set (Fin n)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    refine Set.mem_iUnion.2 ⟨e ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩, ?_⟩
    rw [hT, e.symm_apply_apply]
    exact P.mem_part (Finset.mem_univ x)
  rw [boxIntegralProd_def, integral_eq_sum_pi_cells μ hdisj hcover]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let cell : Set (Fin k → Fin n) := Set.univ.pi fun j ↦ (T (u j) : Set (Fin n))
  have hcellMeas : MeasurableSet cell := MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hcond : ∀ s ∈ cell, prodCondExp μ P g s = W u := fun s hs ↦ by
    have hsmem : ∀ j, s j ∈ (e.symm (u j) : Finset (Fin n)) := fun j ↦ by
      have hj := hs j (Set.mem_univ j)
      rwa [Finset.mem_coe, hT (u j)] at hj
    rw [prodCondExp_apply_of_mem μ P g hsmem, hW u]
    simp only [hT]
  calc
    ∫ s in cell,
        prodCondExp μ P g s * (∏ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) (s j))
          ∂(Measure.pi μ)
        = ∫ s in cell,
            W u * (Set.univ.pi A).indicator (fun _ ↦ (1 : ℝ)) s ∂(Measure.pi μ) := by
      refine setIntegral_congr_fun hcellMeas fun s hs ↦ ?_
      rw [hcond s hs, prod_indicator_one_eq_pi_indicator]
    _ = W u * ∫ s in cell, (Set.univ.pi A).indicator (fun _ ↦ (1 : ℝ)) s ∂(Measure.pi μ) :=
      integral_const_mul _ _
    _ = W u * (Measure.pi μ).real (cell ∩ Set.univ.pi A) := by
      rw [setIntegral_indicator (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
      simp [measureReal_def]
    _ = W u * ∏ j : Fin k, (μ j).real (A j ∩ (T (u j) : Set (Fin n))) := by
      congr 1
      have hinter :
          cell ∩ Set.univ.pi A = Set.univ.pi fun j ↦ A j ∩ (T (u j) : Set (Fin n)) := by
        ext s
        simp only [cell, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
        exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h2 j, h1 j⟩, fun h ↦ ⟨fun j ↦ (h j).2, fun j ↦ (h j).1⟩⟩
      rw [hinter, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      rfl

/-- **Box regularity lemma on `Fin n`.** For any `k, t : ℕ`, `η > 0`, coordinate probability
measures `μ 0, ..., μ (k - 1)` on `Fin n`, and `[0, 1]`-valued arrays `g 0, ..., g (t - 1)`,
there exist `m` with `1 ≤ m ≤ boxRegularityBound k t η`, a partition `T : Fin m → Finset (Fin n)`
of `Finset.univ`, and `[0, 1]`-valued step arrays `W : Fin t → (Fin k → Fin m) → ℝ` whose
product-box integrals approximate those of `g` within `η` uniformly over all product boxes. -/
theorem exists_partition_stepArray_box_approx
    {n : ℕ} (k t : ℕ) {η : ℝ} (hη : 0 < η)
    (μ : Fin k → Measure (Fin n)) [∀ j, IsProbabilityMeasure (μ j)]
    (g : Fin t → (Fin k → Fin n) → ℝ) (hg : ∀ i s, g i s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (m : ℕ) (T : Fin m → Finset (Fin n)) (W : Fin t → (Fin k → Fin m) → ℝ),
      (1 ≤ m ∧ m ≤ boxRegularityBound k t η) ∧
        Pairwise (Function.onFun Disjoint T) ∧
        Finset.univ.biUnion T = Finset.univ ∧
        (∀ i u, W i u ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ (i : Fin t) (A : Fin k → Set (Fin n)),
          |(∫ s : Fin k → Fin n,
              g i s * (∏ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) (s j))
                ∂(Measure.pi μ)) -
            ∑ u : Fin k → Fin m,
              W i u * ∏ j : Fin k, (μ j).real (A j ∩ (T (u j) : Set (Fin n)))| ≤ η := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨1, fun _ ↦ ∅, fun i _ ↦ g i Fin.elim0, ⟨le_rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp [boxRegularityBound]
      · intro a b hab
        exact absurd (Subsingleton.elim a b) hab
      · ext x
        exact Fin.elim0 x
      · intro i _
        exact hg i Fin.elim0
      · intro i A
        have hzero :
            (∫ s : Fin 0 → Fin 0,
                g i s * (∏ j : Fin 0, (A j).indicator (fun _ ↦ (1 : ℝ)) (s j))
                  ∂(Measure.pi μ)) -
              ∑ u : Fin 0 → Fin 1,
                g i Fin.elim0 *
                  ∏ j : Fin 0, (μ j).real (A j ∩ ((∅ : Finset (Fin 0)) : Set (Fin 0))) = 0 := by
          have hint :
              ∫ s : Fin 0 → Fin 0,
                  g i s * (∏ j : Fin 0, (A j).indicator (fun _ ↦ (1 : ℝ)) (s j))
                    ∂(Measure.pi μ) = g i Fin.elim0 := by
            rw [integral_fintype Integrable.of_finite]
            have hsingle : (Measure.pi μ).real {Fin.elim0} = 1 := by
              rw [measureReal_def, Measure.pi_singleton, Finset.univ_eq_empty, Finset.prod_empty,
                ENNReal.toReal_one]
            simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
              Finset.prod_empty, mul_one, smul_eq_mul]
            rw [Subsingleton.elim (default : Fin 0 → Fin 0) Fin.elim0, hsingle, one_mul]
          rw [hint]
          simp
        dsimp only
        rw [hzero, abs_zero]
        exact hη.le
    · exfalso
      have hμ0 : (μ ⟨0, hk⟩) Set.univ = 1 := measure_univ
      have huniv0 : (Set.univ : Set (Fin 0)) = ∅ := Set.univ_eq_empty_iff.2 Fin.isEmpty
      rw [huniv0, measure_empty] at hμ0
      exact zero_ne_one hμ0
  · let P₀ : Finpartition (Finset.univ : Finset (Fin n)) := ⊤
    have hP₀card : P₀.parts.card ≤ 1 :=
      Finset.card_le_one.2 (Finpartition.parts_top_subsingleton _)
    obtain ⟨P, -, hPcard, hPnorm⟩ :=
      exists_finpartition_le_boxNormProd_sub_prodCondExp_le k t hη 1 μ g hg P₀ hP₀card
    let m : ℕ := P.parts.card
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hunivNe : (Finset.univ : Finset (Fin n)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    have hm1 : 1 ≤ m := Finset.card_pos.2 (P.parts_nonempty hunivNe)
    have hmBound : m ≤ boxRegularityBound k t η := by
      simpa [weakBoxBound, boxRegularityBound] using hPcard
    let e : P.parts ≃ Fin m := P.parts.equivFin
    let T : Fin m → Finset (Fin n) := fun a ↦ (e.symm a : Finset (Fin n))
    let W : Fin t → (Fin k → Fin m) → ℝ := fun i u ↦
      ⨍ y in Set.univ.pi (fun j ↦ (T (u j) : Set (Fin n))), g i y ∂(Measure.pi μ)
    refine ⟨m, T, W, ⟨hm1, hmBound⟩, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact P.disjoint (e.symm a).2 (e.symm b).2
        (Subtype.coe_injective.ne (e.symm.injective.ne hab))
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      refine ⟨e ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩, ?_⟩
      dsimp only [T]
      rw [e.symm_apply_apply]
      exact P.mem_part (Finset.mem_univ x)
    · intro i u
      exact setAverage_mem_Icc (Measure.pi μ) _ (hg i)
    · intro i A
      have hstep := boxIntegralProd_prodCondExp_eq_sum_step k μ P e T (fun _ ↦ rfl) (g i) (W i)
        (fun _ ↦ rfl) A
      rw [← hstep, ← boxIntegralProd_def μ (g i) A, ← boxIntegralProd_sub]
      exact (abs_boxIntegralProd_le_boxNormProd μ _ A).trans (hPnorm i)

end BoxRegularity

section Benchmark

/-- Non-vacuity benchmark instantiating box regularity on `Fin 2 → Fin 4` (`n = 4, k = 2, t = 1`)
with distinct coordinate probability measures and a non-constant `[0, 1]`-valued array. -/
theorem boxRegularity_benchmark_fin4 :
    let μ : Fin 2 → Measure (Fin 4) :=
      ![ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)),
        ProbabilityTheory.uniformOn ({0, 1} : Set (Fin 4))]
    let g : Fin 1 → (Fin 2 → Fin 4) → ℝ := fun _ s ↦ if s 0 = s 1 then 1 else 0
    (g 0 (fun _ ↦ 0) ≠ g 0 ![0, 1]) ∧
      ∃ (m : ℕ) (T : Fin m → Finset (Fin 4)) (W : Fin 1 → (Fin 2 → Fin m) → ℝ),
        (1 ≤ m ∧ m ≤ boxRegularityBound 2 1 (1 / 2)) ∧
          Pairwise (Function.onFun Disjoint T) ∧
          Finset.univ.biUnion T = Finset.univ ∧
          (∀ i u, W i u ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ (i : Fin 1) (A : Fin 2 → Set (Fin 4)),
            |(∫ s : Fin 2 → Fin 4,
                g i s * (∏ j : Fin 2, (A j).indicator (fun _ ↦ (1 : ℝ)) (s j))
                  ∂(Measure.pi μ)) -
              ∑ u : Fin 2 → Fin m,
                W i u * ∏ j : Fin 2, (μ j).real (A j ∩ (T (u j) : Set (Fin 4)))| ≤ 1 / 2 := by
  intro μ g
  have : ∀ j : Fin 2, IsProbabilityMeasure (μ j) := fun j ↦ by
    fin_cases j
    · change IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)))
      infer_instance
    · change IsProbabilityMeasure (ProbabilityTheory.uniformOn ({0, 1} : Set (Fin 4)))
      exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
        ⟨0, by simp⟩
  have hg : ∀ i s, g i s ∈ Set.Icc (0 : ℝ) 1 := fun _ s ↦ by
    dsimp only [g]
    split_ifs <;> norm_num
  refine ⟨?_, exists_partition_stepArray_box_approx 2 1 (by norm_num) μ g hg⟩
  dsimp only [g]
  norm_num

end Benchmark

end MeasureTheory
