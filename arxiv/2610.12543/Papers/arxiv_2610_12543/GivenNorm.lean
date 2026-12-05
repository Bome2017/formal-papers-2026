module

/-
Source paper attribution (adapted work):
  Title: "On m-fullness in number fields"
  Authors: Michiel Horikx, Marta Pieropan
  Source: arXiv:2610.12543v1, https://arxiv.org/abs/2610.12543v1
  Copyright © 2026 Michiel Horikx, Marta Pieropan.
  License: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
    no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Papers.arxiv_2610_12543.PolytopeVolume
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.Algebra.Group.Pointwise.Set.Card
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Splitting
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Units
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.RealPlace

/-!
# Principal Ideal Generators of Bounded Weil Height in Number Fields

For an algebraic number field `K` with ring of integers `𝓞 K`, signature `(r₁, r₂)`, torsion unit
subgroup `μ_K = NumberField.Units.torsion K`, and regulator `R_K = NumberField.Units.regulator K`,
we formalize under standard Lean axioms the archimedean formula for the relative multiplicative
Weil height on `𝓞 K`, the product-norm lower bound `Ideal.absNorm (Ideal.span {α}) ≤ H(α)`, and
the asymptotic count `principalGeneratorHeightCount K I x` of generators `α ∈ 𝓞 K` of a nonzero
principal ideal `I` satisfying `Height.mulHeight₁ (α : K) ≤ x`.

Fixing a generator `α₀` of `I`, the generators of `I` form a single `(𝓞 K)ˣ`-orbit `u ↦ u * α₀`.
Projecting logarithmic archimedean valuations away from a distinguished infinite place `w₀`
identifies the height condition `H(u * α₀) ≤ x` (for `x ≥ N(I)`) with membership of a shifted
unit-lattice vector `ξ₀ + logEmbedding K u` in the subset-sum polytope
`MeasureTheory.indexedSubsetSumPolytope {w // w ≠ w₀} (log x) (log N(I))`. When `r₁ + r₂ = 1`,
every generator of `I` has height equal to `N(I)` and the count equals `|μ_K|` for all `x ≥ N(I)`.
When `r₁ + r₂ ≥ 2`, coset-uniform lattice-point counting in `indexedSubsetSumPolytope` yields the
main term `|μ_K| * subsetSumPolyEval (r₁ + r₂ - 1) (log x) (log N(I)) / R_K` with uniform error
`O_K((max 1 (log x)) ^ (r₁ + r₂ - 2))` across all principal ideals `I` and `x ≥ N(I)` (and
`O_K((log x) ^ (r₁ + r₂ - 2))` for `x ≥ max N(I) 2`).

We also formalize the literal norm-fiber counting functions `fixedAbsNormHeightCount` and
`fixedAlgebraNormHeightCount` and evaluate them on `GaussianField = ℚ(i)` at the split prime norm
`5 = N(2 + i) = N(2 - i)`, illustrating the distinction between counting generators of a fixed
principal ideal and counting algebraic integers of a fixed norm.

## Main declarations

- `NumberField.mulHeight₁_coe_ringOfIntegers`, `NumberField.logHeight₁_coe_ringOfIntegers`:
  archimedean product and sum formulas for the relative Weil height on `𝓞 K`.
- `NumberField.prod_infinitePlace_pow_mult_eq_absNorm`,
  `NumberField.sum_mult_mul_log_eq_log_absNorm`,
  `NumberField.absNorm_span_singleton_le_mulHeight₁`: archimedean product-norm identity and norm
  lower bound on `Height.mulHeight₁` for nonzero algebraic integers.
- `NumberField.mulHeight₁_coe_le_iff_prod_le`, `NumberField.mulHeight₁_coe_le_iff_sum_log_le`,
  `NumberField.mulHeight₁_coe_le_iff_forall_finset_sum_log_le`: nonempty subset-product and
  subset-sum characterizations of `H(α) ≤ x` on `𝓞 K \ {0}`.
- `NumberField.principalGeneratorHeightCount`, `NumberField.fixedAbsNormHeightCount`,
  `NumberField.fixedAlgebraNormHeightCount`: Northcott-guarded counting functions for generators of
  a given ideal vs. elements of a given ideal or algebra norm.
- `NumberField.principalGeneratorHeightCount_eq_torsion_of_add_eq_one`,
  `NumberField.mulHeight₁_unit_mul_le_iff_mem_indexedSubsetSumPolytope`,
  `NumberField.exists_abs_principalGeneratorHeightCount_sub_le_max`,
  `NumberField.exists_abs_principalGeneratorHeightCount_sub_le`,
  `NumberField.isBigO_principalGeneratorHeightCount_sub`,
  `NumberField.principalGeneratorHeightCount_one`: exact rank-zero evaluation, coset-uniform
  asymptotic formula for `r₁ + r₂ ≥ 2`, and unit-group specialization `I = 1`.
- `NumberField.GaussianField`, `NumberField.exists_ne_isPrincipal_absNorm_eq_gaussian`,
  `NumberField.fixedAbsNormHeightCount_gaussianPrimePos_eq_eight`,
  `NumberField.fixedAlgebraNormHeightCount_gaussianPrimePos_eq_eight`,
  `NumberField.RealQuadraticTwo`,
  `NumberField.two_le_nrRealPlaces_add_nrComplexPlaces_realQuadraticTwo`: concrete instantiations on
  `ℚ(i)` and `ℚ(√2)`.

## Source correspondence

Formalizes Section 4 of Michiel Horikx and Marta Pieropan, *On `m`-fullness in number fields*,
`arXiv:2610.12543v1`:
- Section 1 (`H(α)` formula on `𝓞_K`) and `\label{sec:notation}`:
  `mulHeight₁_coe_ringOfIntegers`, `prod_infinitePlace_pow_mult_eq_absNorm`,
  `sum_mult_mul_log_eq_log_absNorm`, `absNorm_span_singleton_le_mulHeight₁`,
  `mulHeight₁_coe_le_iff_prod_le`, `mulHeight₁_coe_le_iff_sum_log_le`.
- `\label{prop:integers of given norm}` (repaired generator-count formulation and `I = 𝓞_K`
  specialization):
  `principalGeneratorHeightCount`, `principalGeneratorHeightCount_eq_torsion_of_add_eq_one`,
  `mulHeight₁_unit_mul_le_iff_mem_indexedSubsetSumPolytope`,
  `exists_abs_principalGeneratorHeightCount_sub_le_max`,
  `exists_abs_principalGeneratorHeightCount_sub_le`,
  `isBigO_principalGeneratorHeightCount_sub`, `principalGeneratorHeightCount_one`,
  `exists_abs_ncard_units_mulHeight₁_le_sub_le`.

Note on Proposition 7 (`arXiv:2610.12543v1`, `\label{prop:integers of given norm}`): when a
rational prime splits into distinct principal ideals (for example `5 = (2 + i)(2 - i)` in
`K = ℚ(i)`, where `r₁ + r₂ = 1` and `#μ_K = 4`), distinct principal ideals share the same norm
(`exists_ne_isPrincipal_absNorm_eq_gaussian`), and both norm-fiber counts equal `8 ≠ 4 = #μ_K` for
all `x ≥ 5` (`fixedAbsNormHeightCount_gaussianPrimePos_eq_eight`,
`fixedAlgebraNormHeightCount_gaussianPrimePos_eq_eight`). Counting generators `α ∈ 𝓞_K` of a fixed
nonzero principal ideal `I` (`Ideal.span {α} = I`, `principalGeneratorHeightCount K I x`) restores a
single `(𝓞 K)ˣ`-coset (`principalGeneratorHeightCount_gaussianPrimePos_eq_four`) and partitions
nonzero `m`-full elements cleanly by the principal ideal `α 𝓞_K` they generate. Moreover, when
`r₁ + r₂ ≥ 3` and `I = 𝓞_K` (`N(I) = 1`), evaluating `(log x) ^ (r₁ + r₂ - 2)` at `x = 1` vanishes
while the generator count equals `#μ_K ≥ 2`; we therefore provide both the all-`x ≥ N(I)` bound
with `max 1 (log x)` and the `x ≥ max N(I) 2` bound with `log x`.
-/

public section

open Asymptotics Filter Finset Function Ideal MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem Set
open scoped NumberField Pointwise nonZeroDivisors

-- Infinite places carry no computable equality; matching Mathlib's `regulator` convention supplies
-- `Fintype` and `MeasureSpace` instances on `{w : InfinitePlace K // w ≠ w₀}`.
attribute [local instance 10] Classical.propDecidable

namespace Papers.arxiv_2610_12543

/-! ### 1. Weil Height, Archimedean Product-Norm Identity, and Subset-Sum Bounds on `𝓞 K` -/

section WeilHeight

variable {K : Type*} [Field K] [NumberField K]

private theorem finitePlace_coe_le_one (α : 𝓞 K) (v : FinitePlace K) : v (α : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal α

private theorem finprod_finitePlace_max_coe_one (α : 𝓞 K) :
    ∏ᶠ v : FinitePlace K, max (v (α : K)) 1 = 1 :=
  finprod_eq_one_of_forall_eq_one fun v ↦ max_eq_right (finitePlace_coe_le_one α v)

/-- For an algebraic integer `α ∈ 𝓞 K`, the relative multiplicative Weil height equals the product
over all infinite places `v` of `max 1 (v α ^ v.mult)`. -/
theorem mulHeight₁_coe_ringOfIntegers (α : 𝓞 K) :
    Height.mulHeight₁ (α : K) = ∏ v : InfinitePlace K, max 1 (v (α : K) ^ v.mult) := by
  rw [NumberField.mulHeight₁_eq, finprod_finitePlace_max_coe_one, mul_one]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rcases le_total (v (α : K)) 1 with hv | hv
  · rw [max_eq_right hv, one_pow, max_eq_left (pow_le_one₀ (apply_nonneg v _) hv)]
  · rw [max_eq_left hv, max_eq_right (one_le_pow₀ hv)]

/-- For an algebraic integer `α ∈ 𝓞 K`, the relative logarithmic Weil height equals the sum over
all infinite places `v` of `Real.log (max 1 (v α ^ v.mult))`. -/
theorem logHeight₁_coe_ringOfIntegers (α : 𝓞 K) :
    Height.logHeight₁ (α : K) =
      ∑ v : InfinitePlace K, Real.log (max 1 (v (α : K) ^ v.mult)) := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, mulHeight₁_coe_ringOfIntegers,
    Real.log_prod fun v _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne']

/-- For a nonzero algebraic integer `α ∈ 𝓞 K`, the product of `v α ^ v.mult` over all infinite
places `v` equals the ideal norm `Ideal.absNorm (Ideal.span {α})`. -/
theorem prod_infinitePlace_pow_mult_eq_absNorm {α : 𝓞 K} (hα : α ≠ 0) :
    (∏ v : InfinitePlace K, v (α : K) ^ v.mult) = (Ideal.absNorm (Ideal.span {α}) : ℝ) := by
  have hcoe : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα
  have hprod := NumberField.prod_abs_eq_one hcoe
  rw [NumberField.FinitePlace.prod_eq_inv_abs_norm_int hα, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast, ← Ideal.absNorm_span_singleton] at hprod
  have hnorm_ne : (Ideal.absNorm (Ideal.span {α}) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hα
  exact (mul_inv_eq_one₀ hnorm_ne).mp hprod

/-- Logarithmic product-norm identity for a nonzero algebraic integer `α ∈ 𝓞 K`: the weighted sum
of `Real.log (v α)` over all infinite places equals `Real.log (Ideal.absNorm (Ideal.span {α}))`. -/
theorem sum_mult_mul_log_eq_log_absNorm {α : 𝓞 K} (hα : α ≠ 0) :
    ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v (α : K)) =
      Real.log (Ideal.absNorm (Ideal.span {α}) : ℝ) := by
  have hcoe : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα
  rw [← prod_infinitePlace_pow_mult_eq_absNorm hα,
    Real.log_prod fun v _ ↦ pow_ne_zero _ (InfinitePlace.pos_iff.mpr hcoe).ne']
  exact Finset.sum_congr rfl fun v _ ↦ (Real.log_pow _ _).symm

/-- The norm of the principal ideal generated by a nonzero algebraic integer `α ∈ 𝓞 K` is at most
its relative multiplicative Weil height. -/
theorem absNorm_span_singleton_le_mulHeight₁ {α : 𝓞 K} (hα : α ≠ 0) :
    (Ideal.absNorm (Ideal.span {α}) : ℝ) ≤ Height.mulHeight₁ (α : K) := by
  rw [← prod_infinitePlace_pow_mult_eq_absNorm hα, mulHeight₁_coe_ringOfIntegers]
  exact Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg v _) _) fun _ _ ↦ le_max_right 1 _

/-- For a nonzero algebraic integer `α ∈ 𝓞 K`, `Height.mulHeight₁ (α : K) ≤ x` holds if and only
if every nonempty finite set `S` of infinite places satisfies `∏ v ∈ S, v α ^ v.mult ≤ x`. -/
theorem mulHeight₁_coe_le_iff_prod_le {α : 𝓞 K} (hα : α ≠ 0) {x : ℝ} :
    Height.mulHeight₁ (α : K) ≤ x ↔
      ∀ S : Finset (InfinitePlace K), S.Nonempty → ∏ v ∈ S, v (α : K) ^ v.mult ≤ x := by
  rw [mulHeight₁_coe_ringOfIntegers]
  refine ⟨fun h S _ ↦ ?_, fun h ↦ ?_⟩
  · have hsub : ∏ v ∈ S, v (α : K) ^ v.mult ≤ ∏ v ∈ S, max 1 (v (α : K) ^ v.mult) :=
      Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg v _) _) fun _ _ ↦ le_max_right 1 _
    have hcompl : 1 ≤ ∏ v ∈ Sᶜ, max 1 (v (α : K) ^ v.mult) :=
      calc (1 : ℝ) = ∏ _v ∈ Sᶜ, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ v ∈ Sᶜ, max 1 (v (α : K) ^ v.mult) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun _ _ ↦ le_max_left 1 _
    have hmul : ∏ v ∈ S, max 1 (v (α : K) ^ v.mult) ≤
        ∏ v : InfinitePlace K, max 1 (v (α : K) ^ v.mult) := by
      rw [← Finset.prod_mul_prod_compl S]
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left 1 _)) hcompl
    exact (hsub.trans hmul).trans h
  · let Spos : Finset (InfinitePlace K) := Finset.univ.filter fun v ↦ 1 ≤ v (α : K) ^ v.mult
    have hsplit : (∏ v : InfinitePlace K, max 1 (v (α : K) ^ v.mult)) =
        ∏ v ∈ Spos, v (α : K) ^ v.mult := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v ↦ 1 ≤ v (α : K) ^ v.mult)]
      have h1 : (∏ v ∈ Spos, max 1 (v (α : K) ^ v.mult)) = ∏ v ∈ Spos, v (α : K) ^ v.mult :=
        Finset.prod_congr rfl fun v hv ↦ max_eq_right (Finset.mem_filter.mp hv).2
      have h2 : (∏ v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ ¬ 1 ≤ v (α : K) ^ v.mult),
          max 1 (v (α : K) ^ v.mult)) = 1 :=
        Finset.prod_eq_one fun v hv ↦ max_eq_left (not_le.mp (Finset.mem_filter.mp hv).2).le
      rw [h1, h2, mul_one]
    rw [hsplit]
    by_cases hSpos : Spos.Nonempty
    · exact h Spos hSpos
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSpos, Finset.prod_empty]
      have huniv := prod_infinitePlace_pow_mult_eq_absNorm hα ▸ h Finset.univ Finset.univ_nonempty
      have hpos : 1 ≤ Ideal.absNorm (Ideal.span {α}) := Nat.one_le_iff_ne_zero.mpr <|
        Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hα)
      exact (Nat.one_le_cast.mpr hpos).trans huniv

/-- For a nonzero algebraic integer `α ∈ 𝓞 K` and `0 < x`, `Height.mulHeight₁ (α : K) ≤ x` holds
if and only if every nonempty finite set `S` of infinite places satisfies
`∑ v ∈ S, v.mult * Real.log (v α) ≤ Real.log x`. -/
theorem mulHeight₁_coe_le_iff_sum_log_le {α : 𝓞 K} (hα : α ≠ 0) {x : ℝ} (hx : 0 < x) :
    Height.mulHeight₁ (α : K) ≤ x ↔
      ∀ S : Finset (InfinitePlace K), S.Nonempty →
        ∑ v ∈ S, (v.mult : ℝ) * Real.log (v (α : K)) ≤ Real.log x := by
  have hcoe : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα
  rw [mulHeight₁_coe_le_iff_prod_le hα]
  refine forall₂_congr fun S _ ↦ ?_
  have hpos : 0 < ∏ v ∈ S, v (α : K) ^ v.mult :=
    Finset.prod_pos fun v _ ↦ pow_pos (InfinitePlace.pos_iff.mpr hcoe) _
  rw [← Real.log_le_log_iff hpos hx,
    Real.log_prod fun v _ ↦ pow_ne_zero _ (InfinitePlace.pos_iff.mpr hcoe).ne']
  simp_rw [Real.log_pow]

/-- All-subsets logarithmic characterization of `Height.mulHeight₁ (α : K) ≤ x` for nonzero
`α ∈ 𝓞 K` and `0 < x`, including `S = ∅` (`0 ≤ Real.log x`, i.e., `1 ≤ x`). -/
theorem mulHeight₁_coe_le_iff_forall_finset_sum_log_le {α : 𝓞 K} (hα : α ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    Height.mulHeight₁ (α : K) ≤ x ↔
      ∀ S : Finset (InfinitePlace K),
        ∑ v ∈ S, (v.mult : ℝ) * Real.log (v (α : K)) ≤ Real.log x := by
  rw [mulHeight₁_coe_le_iff_sum_log_le hα hx]
  refine ⟨fun h S ↦ ?_, fun h S _ ↦ h S⟩
  by_cases hS : S.Nonempty
  · exact h S hS
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    have huniv := sum_mult_mul_log_eq_log_absNorm hα ▸ h Finset.univ Finset.univ_nonempty
    have hpos : 1 ≤ Ideal.absNorm (Ideal.span {α}) := Nat.one_le_iff_ne_zero.mpr <|
      Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hα)
    exact (Real.log_nonneg (Nat.one_le_cast.mpr hpos)).trans huniv
end WeilHeight

/-! ### 2. Principal Generator Count and Fixed-Norm Fiber Counts -/

section CountingDefs
variable (K : Type*) [Field K] [NumberField K]

/-- Number of generators `α ∈ 𝓞 K` of a nonzero ideal `I ∈ (Ideal (𝓞 K))⁰` with relative
multiplicative Weil height at most `x`. -/
noncomputable def principalGeneratorHeightCount (I : (Ideal (𝓞 K))⁰) (x : ℝ) : ℕ :=
  ({α : 𝓞 K | Ideal.span {α} = (I : Ideal (𝓞 K)) ∧ Height.mulHeight₁ (α : K) ≤ x}).ncard
theorem principalGeneratorHeightCount_def (I : (Ideal (𝓞 K))⁰) (x : ℝ) :
    principalGeneratorHeightCount K I x =
      ({α : 𝓞 K | Ideal.span {α} = (I : Ideal (𝓞 K)) ∧ Height.mulHeight₁ (α : K) ≤ x}).ncard := by
  unfold principalGeneratorHeightCount; rfl
/-- Northcott finiteness for the set of generators of `I` of Weil height at most `x`. -/
theorem finite_principalGeneratorHeightSet (I : (Ideal (𝓞 K))⁰) (x : ℝ) :
    {α : 𝓞 K | Ideal.span {α} = (I : Ideal (𝓞 K)) ∧ Height.mulHeight₁ (α : K) ≤ x}.Finite :=
  ((NumberField.finite_setOfPred_mulHeight₁_le K x).preimage
    RingOfIntegers.coe_injective.injOn).subset fun _ h ↦ h.2

/-- Number of algebraic integers `α ∈ 𝓞 K` with ideal norm `Ideal.absNorm (Ideal.span {α}) = n`
and relative multiplicative Weil height at most `x`. -/
noncomputable def fixedAbsNormHeightCount (n : ℕ) (x : ℝ) : ℕ :=
  ({α : 𝓞 K | Ideal.absNorm (Ideal.span {α}) = n ∧ Height.mulHeight₁ (α : K) ≤ x}).ncard
theorem fixedAbsNormHeightCount_def (n : ℕ) (x : ℝ) :
    fixedAbsNormHeightCount K n x =
      ({α : 𝓞 K | Ideal.absNorm (Ideal.span {α}) = n ∧ Height.mulHeight₁ (α : K) ≤ x}).ncard := by
  unfold fixedAbsNormHeightCount; rfl
/-- Northcott finiteness for the set of algebraic integers in `𝓞 K` of ideal norm `n` and Weil
height at most `x`. -/
theorem finite_fixedAbsNormHeightSet (n : ℕ) (x : ℝ) :
    {α : 𝓞 K | Ideal.absNorm (Ideal.span {α}) = n ∧ Height.mulHeight₁ (α : K) ≤ x}.Finite :=
  ((NumberField.finite_setOfPred_mulHeight₁_le K x).preimage
    RingOfIntegers.coe_injective.injOn).subset fun _ h ↦ h.2

/-- Number of algebraic integers `α ∈ 𝓞 K` with signed algebra norm `Algebra.norm ℤ α = n` and
relative multiplicative Weil height at most `x`. -/
noncomputable def fixedAlgebraNormHeightCount (n : ℕ) (x : ℝ) : ℕ :=
  ({α : 𝓞 K | Algebra.norm ℤ α = (n : ℤ) ∧ Height.mulHeight₁ (α : K) ≤ x}).ncard
theorem fixedAlgebraNormHeightCount_def (n : ℕ) (x : ℝ) :
    fixedAlgebraNormHeightCount K n x =
      ({α : 𝓞 K | Algebra.norm ℤ α = (n : ℤ) ∧ Height.mulHeight₁ (α : K) ≤ x}).ncard := by
  unfold fixedAlgebraNormHeightCount; rfl
/-- Northcott finiteness for the set of algebraic integers in `𝓞 K` of signed algebra norm `n`
and Weil height at most `x`. -/
theorem finite_fixedAlgebraNormHeightSet (n : ℕ) (x : ℝ) :
    {α : 𝓞 K | Algebra.norm ℤ α = (n : ℤ) ∧ Height.mulHeight₁ (α : K) ≤ x}.Finite :=
  ((NumberField.finite_setOfPred_mulHeight₁_le K x).preimage
    RingOfIntegers.coe_injective.injOn).subset fun _ h ↦ h.2

variable {K}

omit [NumberField K] in
private theorem coe_ideal_ne_bot (I : (Ideal (𝓞 K))⁰) : (I : Ideal (𝓞 K)) ≠ ⊥ := by
  simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero I.2

private theorem one_le_absNorm_coe (I : (Ideal (𝓞 K))⁰) :
    1 ≤ Ideal.absNorm (I : Ideal (𝓞 K)) :=
  Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (coe_ideal_ne_bot I))

/-- A non-principal ideal has zero generators of height at most `x`. -/
theorem principalGeneratorHeightCount_eq_zero_of_not_isPrincipal {I : (Ideal (𝓞 K))⁰}
    (hI : ¬ (I : Ideal (𝓞 K)).IsPrincipal) (x : ℝ) :
    principalGeneratorHeightCount K I x = 0 := by
  have hemp :
      {α : 𝓞 K | Ideal.span {α} = (I : Ideal (𝓞 K)) ∧ Height.mulHeight₁ (α : K) ≤ x} = ∅ := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hspan _ ↦ hI ⟨α, by rw [Ideal.submodule_span_eq, hspan]⟩
  rw [principalGeneratorHeightCount_def, hemp, Set.ncard_empty]

/-- When `x < Ideal.absNorm I`, no generator of `I` has Weil height at most `x`. -/
theorem principalGeneratorHeightCount_eq_zero_of_lt (I : (Ideal (𝓞 K))⁰) {x : ℝ}
    (hx : x < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) :
    principalGeneratorHeightCount K I x = 0 := by
  have hemp :
      {α : 𝓞 K | Ideal.span {α} = (I : Ideal (𝓞 K)) ∧ Height.mulHeight₁ (α : K) ≤ x} = ∅ := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hspan hle
    have hα : α ≠ 0 := by rintro rfl; exact coe_ideal_ne_bot I (by simpa using hspan.symm)
    have hnorm : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ Height.mulHeight₁ (α : K) :=
      hspan ▸ absNorm_span_singleton_le_mulHeight₁ hα
    linarith
  rw [principalGeneratorHeightCount_def, hemp, Set.ncard_empty]

/-- Monotonicity of `principalGeneratorHeightCount K I` in the height bound. -/
theorem principalGeneratorHeightCount_mono (I : (Ideal (𝓞 K))⁰) {x y : ℝ} (hxy : x ≤ y) :
    principalGeneratorHeightCount K I x ≤ principalGeneratorHeightCount K I y :=
  Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2.trans hxy⟩) (finite_principalGeneratorHeightSet K I y)

/-- Every generator of `I` has ideal norm `Ideal.absNorm I`, so `principalGeneratorHeightCount`
is bounded above by `fixedAbsNormHeightCount`. -/
theorem principalGeneratorHeightCount_le_fixedAbsNormHeightCount (I : (Ideal (𝓞 K))⁰) (x : ℝ) :
    principalGeneratorHeightCount K I x ≤
      fixedAbsNormHeightCount K (Ideal.absNorm (I : Ideal (𝓞 K))) x :=
  Set.ncard_le_ncard (fun _ h ↦ ⟨congrArg Ideal.absNorm h.1, h.2⟩)
    (finite_fixedAbsNormHeightSet K _ x)
end CountingDefs

/-! ### 3. Subset-Sum Polytope Reduction and Asymptotics for Principal Ideal Generators -/

section GeneratorAsymptotics
variable {K : Type*} [Field K] [NumberField K]

private theorem card_infinitePlace_ne_w₀ :
    Fintype.card {w : InfinitePlace K // w ≠ w₀} = nrRealPlaces K + nrComplexPlaces K - 1 := by
  have hw₀ : Fintype.card {x : InfinitePlace K // x = w₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨w₀, rfl⟩, fun y ↦ Subtype.ext y.2⟩
  rw [Fintype.card_subtype_compl, hw₀, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

omit [NumberField K] in
private theorem span_unit_mul_eq {I : (Ideal (𝓞 K))⁰} {α₀ : 𝓞 K}
    (hα₀ : Ideal.span {α₀} = (I : Ideal (𝓞 K))) (u : (𝓞 K)ˣ) :
    Ideal.span {(u : 𝓞 K) * α₀} = (I : Ideal (𝓞 K)) := by
  rw [← hα₀, Ideal.span_singleton_eq_span_singleton]
  exact ⟨u⁻¹, by simp [mul_comm]⟩

omit [NumberField K] in
private theorem gen_ne_zero_of_span_eq {I : (Ideal (𝓞 K))⁰} {α₀ : 𝓞 K}
    (hα₀ : Ideal.span {α₀} = (I : Ideal (𝓞 K))) : α₀ ≠ 0 := by
  rintro rfl; exact coe_ideal_ne_bot I (by simpa using hα₀.symm)

private theorem principalGeneratorHeightCount_eq_ncard_units {I : (Ideal (𝓞 K))⁰} {α₀ : 𝓞 K}
    (hα₀ : Ideal.span {α₀} = (I : Ideal (𝓞 K))) (x : ℝ) :
    principalGeneratorHeightCount K I x =
      ({u : (𝓞 K)ˣ | Height.mulHeight₁ (((u : 𝓞 K) * α₀ : 𝓞 K) : K) ≤ x}).ncard := by
  let g : (𝓞 K)ˣ → 𝓞 K := fun u ↦ (u : 𝓞 K) * α₀
  have hg_inj : Function.Injective g :=
    (mul_left_injective₀ (gen_ne_zero_of_span_eq hα₀)).comp _root_.Units.val_injective
  have himg : g '' {u : (𝓞 K)ˣ | Height.mulHeight₁ (((u : 𝓞 K) * α₀ : 𝓞 K) : K) ≤ x} =
      {α : 𝓞 K | Ideal.span {α} = (I : Ideal (𝓞 K)) ∧ Height.mulHeight₁ (α : K) ≤ x} := by
    ext α; simp only [g, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, hu, hα⟩ ↦ hα ▸ ⟨span_unit_mul_eq hα₀ u, hu⟩, fun ⟨hspan, hle⟩ ↦ ?_⟩
    rw [← hα₀, Ideal.span_singleton_eq_span_singleton] at hspan
    obtain ⟨u, hu⟩ := hspan
    have hmul : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α₀ = α := by
      calc ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α₀ = ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (α * u) := by rw [hu]
        _ = α * ((u : 𝓞 K) * (u⁻¹ : (𝓞 K)ˣ)) := by ring
        _ = α := by simp
    exact ⟨u⁻¹, hmul.symm ▸ hle, hmul⟩
  rw [principalGeneratorHeightCount_def, ← himg, Set.ncard_image_of_injective _ hg_inj]

/-- When `nrRealPlaces K + nrComplexPlaces K = 1`, every nonzero algebraic integer `α ∈ 𝓞 K` has
relative multiplicative Weil height equal to `Ideal.absNorm (Ideal.span {α})`. -/
theorem mulHeight₁_coe_eq_absNorm_of_add_eq_one
    (hr : nrRealPlaces K + nrComplexPlaces K = 1) {α : 𝓞 K} (hα : α ≠ 0) :
    Height.mulHeight₁ (α : K) = (Ideal.absNorm (Ideal.span {α}) : ℝ) := by
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr]
  have hsub : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  let v₀ : InfinitePlace K := dirichletUnitTheorem.w₀
  have huniv : (Finset.univ : Finset (InfinitePlace K)) = {v₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ v₀, fun v _ ↦ Subsingleton.elim v v₀⟩
  have hprod := prod_infinitePlace_pow_mult_eq_absNorm hα
  rw [huniv, Finset.prod_singleton] at hprod
  have h1 : (1 : ℝ) ≤ Ideal.absNorm (Ideal.span {α}) := Nat.one_le_cast.mpr <|
    Nat.one_le_iff_ne_zero.mpr <|
      Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hα)
  rw [mulHeight₁_coe_ringOfIntegers, huniv, Finset.prod_singleton, hprod, max_eq_right h1]

/-- In a number field with `nrRealPlaces K + nrComplexPlaces K = 1`, every nonzero principal ideal
`I` has exactly `Nat.card (NumberField.Units.torsion K)` generators of Weil height at most `x`
whenever `Ideal.absNorm I ≤ x`. -/
theorem principalGeneratorHeightCount_eq_torsion_of_add_eq_one
    (hr : nrRealPlaces K + nrComplexPlaces K = 1)
    {I : (Ideal (𝓞 K))⁰} (hI : (I : Ideal (𝓞 K)).IsPrincipal)
    {x : ℝ} (hx : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x) :
    principalGeneratorHeightCount K I x = Nat.card (NumberField.Units.torsion K) := by
  obtain ⟨α₀, hα₀'⟩ := hI.principal
  rw [Ideal.submodule_span_eq] at hα₀'
  have hα₀ : Ideal.span {α₀} = (I : Ideal (𝓞 K)) := hα₀'.symm
  rw [principalGeneratorHeightCount_eq_ncard_units hα₀]
  have huniv : {u : (𝓞 K)ˣ | Height.mulHeight₁ (((u : 𝓞 K) * α₀ : 𝓞 K) : K) ≤ x} = Set.univ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hne : (u : 𝓞 K) * α₀ ≠ 0 := mul_ne_zero u.ne_zero (gen_ne_zero_of_span_eq hα₀)
    rw [mulHeight₁_coe_eq_absNorm_of_add_eq_one hr hne, span_unit_mul_eq hα₀ u]
    exact hx
  have hrank : NumberField.Units.rank K = 0 := by
    have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = NumberField.Units.rank K := by
      simpa using Fintype.card_congr (NumberField.Units.equivFinRank K).symm
    rw [← hcard, card_infinitePlace_ne_w₀, hr]
  have htop : NumberField.Units.torsion K = ⊤ :=
    TauCeti.NumberField.Units.torsion_eq_top_of_rank_eq_zero hrank
  let e : (𝓞 K)ˣ ≃ NumberField.Units.torsion K :=
    ⟨fun u ↦ ⟨u, htop ▸ Subgroup.mem_top u⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [huniv, Set.ncard_univ, Nat.card_congr e]

/-- Exact logarithmic characterization of `H(u * α₀) ≤ x` for a generator `α₀` of `I` and
`Ideal.absNorm I ≤ x`: the shifted unit-lattice vector `ξ₀ + logEmbedding K u` belongs to
`MeasureTheory.indexedSubsetSumPolytope {w // w ≠ w₀} (Real.log x) (Real.log (Ideal.absNorm I))`. -/
theorem mulHeight₁_unit_mul_le_iff_mem_indexedSubsetSumPolytope
    {I : (Ideal (𝓞 K))⁰} {α₀ : 𝓞 K} (hα₀ : Ideal.span {α₀} = (I : Ideal (𝓞 K)))
    {x : ℝ} (hx : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x) (u : (𝓞 K)ˣ) :
    Height.mulHeight₁ (((u : 𝓞 K) * α₀ : 𝓞 K) : K) ≤ x ↔
      (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ (w.1.mult : ℝ) * Real.log (w.1 (α₀ : K))) +
        logEmbedding K (Additive.ofMul u) ∈
        indexedSubsetSumPolytope {w : InfinitePlace K // w ≠ w₀}
          (Real.log x) (Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) := by
  have hα₀_ne : α₀ ≠ 0 := gen_ne_zero_of_span_eq hα₀
  set β : 𝓞 K := (u : 𝓞 K) * α₀
  have hβ_ne : β ≠ 0 := mul_ne_zero u.ne_zero hα₀_ne
  have h1N : (1 : ℝ) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := Nat.one_le_cast.mpr (one_le_absNorm_coe I)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (h1N.trans hx)
  set b : ℝ := Real.log x
  set c : ℝ := Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)
  have hc0 : 0 ≤ c := Real.log_nonneg h1N
  have hcb : c ≤ b := Real.log_le_log (lt_of_lt_of_le zero_lt_one h1N) hx
  have hb0 : 0 ≤ b := hc0.trans hcb
  set y : logSpace K :=
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ (w.1.mult : ℝ) * Real.log (w.1 (α₀ : K))) +
      logEmbedding K (Additive.ofMul u)
  let a : InfinitePlace K → ℝ := fun v ↦ (v.mult : ℝ) * Real.log (v (β : K))
  have hay : ∀ w : {w : InfinitePlace K // w ≠ w₀}, a w.1 = y w := fun w ↦ by
    have hu_ne : w.1 (((u : 𝓞 K) : K)) ≠ 0 := by
      simpa only [← RingOfIntegers.coe_eq_algebraMap] using
        (NumberField.Units.pos_at_place u w.1).ne'
    have hα_ne : w.1 (α₀ : K) ≠ 0 :=
      (InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hα₀_ne)).ne'
    have hcoe_mul : (β : K) = ((u : 𝓞 K) : K) * (α₀ : K) := by
      simp only [β, RingOfIntegers.coe_eq_algebraMap, map_mul]
    dsimp only [a, y]
    rw [Pi.add_apply, logEmbedding_component, hcoe_mul, map_mul, Real.log_mul hu_ne hα_ne]
    ring
  have hasum : ∑ v : InfinitePlace K, a v = c := by
    dsimp only [a, c]; rw [sum_mult_mul_log_eq_log_absNorm hβ_ne, span_unit_mul_eq hα₀ u]
  let emb : {w : InfinitePlace K // w ≠ w₀} ↪ InfinitePlace K :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have hsum_map (T : Finset {w : InfinitePlace K // w ≠ w₀}) :
      ∑ v ∈ T.map emb, a v = ∑ w ∈ T, y w := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun w _ ↦ hay w
  rw [mulHeight₁_coe_le_iff_forall_finset_sum_log_le hβ_ne hx_pos,
    mem_indexedSubsetSumPolytope_iff]
  refine ⟨fun h T _ ↦ ?_, fun h S ↦ ?_⟩
  · have hupper : ∑ w ∈ T, y w ≤ b := hsum_map T ▸ h (T.map emb)
    have hlower : c - b ≤ ∑ w ∈ T, y w := by
      have htot := Finset.sum_add_sum_compl (T.map emb) a
      rw [hasum, hsum_map T] at htot
      linarith [h (T.map emb)ᶜ]
    exact ⟨hlower, hupper⟩
  · change ∑ v ∈ S, a v ≤ b
    by_cases hw₀ : w₀ ∈ S
    · let T : Finset {w : InfinitePlace K // w ≠ w₀} := Finset.univ.filter fun w ↦ w.1 ∈ Sᶜ
      have hmap : T.map emb = Sᶜ := by
        ext v; simp only [T, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨w, _, hwS, hwv⟩ ↦ hwv ▸ hwS,
          fun hvS ↦ ⟨v, fun hvw ↦ Finset.mem_compl.mp hvS (hvw ▸ hw₀), hvS, rfl⟩⟩
      have htot := Finset.sum_add_sum_compl S a
      rw [hasum, ← hmap, hsum_map T] at htot
      have hsumS : ∑ v ∈ S, a v = c - ∑ w ∈ T, y w := by linarith
      rw [hsumS]
      by_cases hT : T.Nonempty
      · linarith [(h T hT).1]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, sub_zero]; exact hcb
    · let T : Finset {w : InfinitePlace K // w ≠ w₀} := Finset.univ.filter fun w ↦ w.1 ∈ S
      have hmap : T.map emb = S := by
        ext v; simp only [T, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨w, _, hwS, hwv⟩ ↦ hwv ▸ hwS, fun hvS ↦ ⟨v, fun hvw ↦ hw₀ (hvw ▸ hvS), hvS, rfl⟩⟩
      rw [← hmap, hsum_map T]
      by_cases hT : T.Nonempty
      · exact (h T hT).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]; exact hb0

private theorem ncard_units_preimage_eq_torsion_mul
    {S : Set (dirichletUnitTheorem.logSpace K)}
    (hU_fin : {u : (𝓞 K)ˣ | logEmbedding K (Additive.ofMul u) ∈ S}.Finite) :
    ({u : (𝓞 K)ˣ | logEmbedding K (Additive.ofMul u) ∈ S}).ncard =
      Nat.card (torsion K) *
        (S ∩ (unitLattice K : Set (dirichletUnitTheorem.logSpace K))).ncard := by
  let f : (𝓞 K)ˣ → dirichletUnitTheorem.logSpace K := fun u ↦ logEmbedding K (Additive.ofMul u)
  let U : Set (𝓞 K)ˣ := {u : (𝓞 K)ˣ | f u ∈ S}
  let L : Set (dirichletUnitTheorem.logSpace K) :=
    S ∩ (unitLattice K : Set (dirichletUnitTheorem.logSpace K))
  have himg : f '' U = L := by
    ext y; simp only [U, L, f, Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
      TauCeti.NumberField.Units.mem_unitLattice_iff]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨hy ▸ hu, u, hy⟩, fun ⟨hyS, u, hu⟩ ↦ ⟨u, hu ▸ hyS, hu⟩⟩
  have hL_fin : L.Finite := himg ▸ hU_fin.image f
  have hmaps : Set.MapsTo f U L := fun u hu ↦
    ⟨hu, TauCeti.NumberField.Units.logEmbedding_mem_unitLattice (Additive.ofMul u)⟩
  have hfib : ∀ y ∈ L, ({u ∈ U | f u = y}).ncard = Nat.card (torsion K) := fun y hy ↦ by
    obtain ⟨u₀, hu₀⟩ := TauCeti.NumberField.Units.mem_unitLattice_iff.mp hy.2
    let e : torsion K ≃ {u : (𝓞 K)ˣ // u ∈ U ∧ f u = y} :=
      { toFun := fun ζ ↦ ⟨ζ.1 * u₀, by
          have hfζ : f (ζ.1 * u₀) = y := by
            change logEmbedding K (Additive.ofMul (ζ.1 * u₀)) = y
            rw [ofMul_mul, map_add, logEmbedding_eq_zero_iff.mpr ζ.2, zero_add, hu₀]
          exact ⟨show f (ζ.1 * u₀) ∈ S from hfζ ▸ hy.1, hfζ⟩⟩
        invFun := fun u ↦ ⟨u.1 * u₀⁻¹, by
          rw [← logEmbedding_eq_zero_iff, ofMul_mul, ofMul_inv, map_add, map_neg,
            show logEmbedding K (Additive.ofMul u.1) = y from u.2.2, hu₀, add_neg_cancel]⟩
        left_inv := fun ζ ↦ by ext; simp
        right_inv := fun u ↦ by ext; simp }
    exact (Nat.card_coe_set_eq _).symm.trans (Nat.card_congr e).symm
  have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := hU_fin.toFinset)
    (t := hL_fin.toFinset)
    (fun u hu ↦ hL_fin.mem_toFinset.mpr (hmaps (hU_fin.mem_toFinset.mp hu)))
  rw [← Set.ncard_eq_toFinset_card U hU_fin] at hcard
  have hsum : ∑ y ∈ hL_fin.toFinset, #{u ∈ hU_fin.toFinset | f u = y} =
      ∑ _y ∈ hL_fin.toFinset, Nat.card (torsion K) :=
    Finset.sum_congr rfl fun y hy ↦ by
      have hset : (↑({u ∈ hU_fin.toFinset | f u = y}) : Set (𝓞 K)ˣ) = {u ∈ U | f u = y} := by
        ext u; simp [U, f, hU_fin.mem_toFinset]
      rw [← Set.ncard_coe_finset, hset, hfib y (hL_fin.mem_toFinset.mp hy)]
  rw [hcard, hsum, Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card L hL_fin]

private theorem covolume_unitLattice_eq_regulator :
    ZLattice.covolume (NumberField.Units.unitLattice K) MeasureTheory.volume =
      NumberField.Units.regulator K := by
  rw [NumberField.Units.regulator_eq_regOfFamily_fundSystem,
    NumberField.Units.regOfFamily_of_isMaxRank (NumberField.Units.isMaxRank_fundSystem K),
    NumberField.Units.basisOfIsMaxRank_fundSystem,
    (NumberField.Units.basisUnitLattice K).ofZLatticeBasis_span ℝ]

omit [NumberField K] in
private theorem isPrincipal_one_ideal : ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).IsPrincipal :=
  ⟨1, by
    rw [Ideal.submodule_span_eq, Submonoid.coe_one, Ideal.one_eq_top, Ideal.span_singleton_one]⟩

variable (K)

/-- Uniform principal-generator height count across all nonzero principal ideals `I` and all
`x ≥ Ideal.absNorm I` when `2 ≤ nrRealPlaces K + nrComplexPlaces K`. -/
theorem exists_abs_principalGeneratorHeightCount_sub_le_max
    (hr : 2 ≤ nrRealPlaces K + nrComplexPlaces K) :
    ∃ C > (0 : ℝ), ∀ (I : (Ideal (𝓞 K))⁰), (I : Ideal (𝓞 K)).IsPrincipal →
      ∀ {x : ℝ}, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x →
        |(principalGeneratorHeightCount K I x : ℝ) -
            (Nat.card (NumberField.Units.torsion K) : ℝ) *
              subsetSumPolyEval
                (nrRealPlaces K + nrComplexPlaces K - 1)
                (Real.log x) (Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) /
              NumberField.Units.regulator K| ≤
          C * (max 1 (Real.log x)) ^ (nrRealPlaces K + nrComplexPlaces K - 2) := by
  obtain ⟨A, hApos, hlat⟩ :=
    exists_abs_ncard_indexedSubsetSumPolytope_inter_vadd_sub_le
      (NumberField.Units.unitLattice K)
  have htors_pos : (0 : ℝ) < Nat.card (NumberField.Units.torsion K) :=
    Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)
  refine ⟨(Nat.card (NumberField.Units.torsion K) : ℝ) * A, mul_pos htors_pos hApos,
    fun I hI {x} hx ↦ ?_⟩
  obtain ⟨α₀, hα₀'⟩ := hI.principal
  rw [Ideal.submodule_span_eq] at hα₀'
  have hα₀ : Ideal.span {α₀} = (I : Ideal (𝓞 K)) := hα₀'.symm
  set ξ₀ : dirichletUnitTheorem.logSpace K := fun w ↦ (w.1.mult : ℝ) * Real.log (w.1 (α₀ : K))
  set b : ℝ := Real.log x
  set c : ℝ := Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)
  have h1N : (1 : ℝ) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := Nat.one_le_cast.mpr (one_le_absNorm_coe I)
  have hc0 : 0 ≤ c := Real.log_nonneg h1N
  have hcb : c ≤ b := Real.log_le_log (lt_of_lt_of_le zero_lt_one h1N) hx
  let P : Set (dirichletUnitTheorem.logSpace K) :=
    indexedSubsetSumPolytope {w : InfinitePlace K // w ≠ w₀} b c
  let S : Set (dirichletUnitTheorem.logSpace K) := (-ξ₀) +ᵥ P
  let L : Set (dirichletUnitTheorem.logSpace K) := NumberField.Units.unitLattice K
  have hset : {u : (𝓞 K)ˣ | Height.mulHeight₁ (((u : 𝓞 K) * α₀ : 𝓞 K) : K) ≤ x} =
      {u : (𝓞 K)ˣ | logEmbedding K (Additive.ofMul u) ∈ S} := by
    ext u; simp only [Set.mem_ofPred_eq]
    rw [mulHeight₁_unit_mul_le_iff_mem_indexedSubsetSumPolytope hα₀ hx]
    simp only [S, P, b, c, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    exact Iff.rfl
  have hU_fin : {u : (𝓞 K)ˣ | logEmbedding K (Additive.ofMul u) ∈ S}.Finite := by
    rw [← hset]
    have hinj : Function.Injective (fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) * α₀ : 𝓞 K)) :=
      (mul_left_injective₀ (gen_ne_zero_of_span_eq hα₀)).comp _root_.Units.val_injective
    exact ((NumberField.finite_setOfPred_mulHeight₁_le K x).preimage
      RingOfIntegers.coe_injective.injOn).preimage hinj.injOn
  have hvadd : (S ∩ L).ncard = (P ∩ (ξ₀ +ᵥ L)).ncard := by
    rw [← Set.ncard_vadd_set ξ₀ (S ∩ L), Set.vadd_set_inter, vadd_neg_vadd]
  have hcount : (principalGeneratorHeightCount K I x : ℝ) =
      (Nat.card (NumberField.Units.torsion K) : ℝ) * ((P ∩ (ξ₀ +ᵥ L)).ncard : ℝ) := by
    rw [principalGeneratorHeightCount_eq_ncard_units hα₀, hset,
      ncard_units_preimage_eq_torsion_mul hU_fin, hvadd, Nat.cast_mul]
  have hexp : Fintype.card {w : InfinitePlace K // w ≠ w₀} =
      (nrRealPlaces K + nrComplexPlaces K - 2) + 1 := by
    rw [card_infinitePlace_ne_w₀]; omega
  have hcard1 : (nrRealPlaces K + nrComplexPlaces K - 2) + 1 =
      nrRealPlaces K + nrComplexPlaces K - 1 := by omega
  have hkey := hlat ξ₀ hc0 hcb
  rw [hexp, Nat.add_sub_cancel, hcard1, covolume_unitLattice_eq_regulator] at hkey
  rw [hcount]
  have hrew : (Nat.card (NumberField.Units.torsion K) : ℝ) * ((P ∩ (ξ₀ +ᵥ L)).ncard : ℝ) -
      (Nat.card (NumberField.Units.torsion K) : ℝ) *
        subsetSumPolyEval (nrRealPlaces K + nrComplexPlaces K - 1) b c /
        NumberField.Units.regulator K =
      (Nat.card (NumberField.Units.torsion K) : ℝ) *
        (((P ∩ (ξ₀ +ᵥ L)).ncard : ℝ) -
          subsetSumPolyEval (nrRealPlaces K + nrComplexPlaces K - 1) b c /
            NumberField.Units.regulator K) := by ring
  rw [hrew, abs_mul, abs_of_pos htors_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left hkey htors_pos.le

/-- Asymptotic principal-generator height count uniform across all nonzero principal ideals `I`
and all `x ≥ max (Ideal.absNorm I) 2` when `2 ≤ nrRealPlaces K + nrComplexPlaces K`. -/
theorem exists_abs_principalGeneratorHeightCount_sub_le
    (hr : 2 ≤ nrRealPlaces K + nrComplexPlaces K) :
    ∃ C > (0 : ℝ), ∀ (I : (Ideal (𝓞 K))⁰), (I : Ideal (𝓞 K)).IsPrincipal →
      ∀ {x : ℝ}, max (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) 2 ≤ x →
        |(principalGeneratorHeightCount K I x : ℝ) -
            (Nat.card (NumberField.Units.torsion K) : ℝ) *
              subsetSumPolyEval
                (nrRealPlaces K + nrComplexPlaces K - 1)
                (Real.log x) (Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) /
              NumberField.Units.regulator K| ≤
          C * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_abs_principalGeneratorHeightCount_sub_le_max K hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let κ : ℝ := max 1 (Real.log 2)⁻¹
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let d : ℕ := nrRealPlaces K + nrComplexPlaces K - 2
  refine ⟨C₀ * κ ^ d, by positivity, fun I hI {x} hx ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (le_of_max_le_right hx)
  have hmax : max 1 (Real.log x) ≤ κ * Real.log x := by
    refine max_le ?_ (le_mul_of_one_le_left (hlog2.le.trans hlog_ge) (le_max_left _ _))
    calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
      _ ≤ κ * Real.log x := mul_le_mul (le_max_right _ _) hlog_ge hlog2.le hκ.le
  calc |(principalGeneratorHeightCount K I x : ℝ) -
          (Nat.card (NumberField.Units.torsion K) : ℝ) *
            subsetSumPolyEval
              (nrRealPlaces K + nrComplexPlaces K - 1)
              (Real.log x) (Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) /
            NumberField.Units.regulator K|
      ≤ C₀ * (max 1 (Real.log x)) ^ d := hbound I hI (le_of_max_le_left hx)
    _ ≤ C₀ * (κ * Real.log x) ^ d := by gcongr
    _ = C₀ * κ ^ d * (Real.log x) ^ d := by rw [mul_pow, mul_assoc]

variable {K} in
/-- `=O[Filter.atTop]` asymptotic formulation for `principalGeneratorHeightCount K I` on a fixed
nonzero principal ideal `I` when `2 ≤ nrRealPlaces K + nrComplexPlaces K`. -/
theorem isBigO_principalGeneratorHeightCount_sub
    (hr : 2 ≤ nrRealPlaces K + nrComplexPlaces K)
    {I : (Ideal (𝓞 K))⁰} (hI : (I : Ideal (𝓞 K)).IsPrincipal) :
    (fun x : ℝ ↦ (principalGeneratorHeightCount K I x : ℝ) -
        (Nat.card (NumberField.Units.torsion K) : ℝ) *
          subsetSumPolyEval
            (nrRealPlaces K + nrComplexPlaces K - 1)
            (Real.log x) (Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) /
          NumberField.Units.regulator K) =O[Filter.atTop]
      fun x : ℝ ↦ (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 2) := by
  obtain ⟨C, -, hC⟩ := exists_abs_principalGeneratorHeightCount_sub_le K hr
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) 2)]
    with x hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [le_of_max_le_right hx])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog _)]
  exact hC I hI hx

/-- Specializing `principalGeneratorHeightCount` to `I = 1` (`𝓞 K`) recovers the unit-counting
function `{u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ x}.ncard`. -/
@[simp]
theorem principalGeneratorHeightCount_one (x : ℝ) :
    principalGeneratorHeightCount K 1 x =
      ({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ x}).ncard := by
  have hspan : Ideal.span {(1 : 𝓞 K)} = ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
    rw [Submonoid.coe_one, Ideal.one_eq_top, Ideal.span_singleton_one]
  rw [principalGeneratorHeightCount_eq_ncard_units hspan x]
  simp only [mul_one]

variable {K} in
/-- Unit-group specialization at `I = 1` when `nrRealPlaces K + nrComplexPlaces K = 1`: for every
`1 ≤ x`, there are exactly `Nat.card (NumberField.Units.torsion K)` units of height at most `x`. -/
theorem ncard_units_mulHeight₁_le_eq_torsion_of_add_eq_one
    (hr : nrRealPlaces K + nrComplexPlaces K = 1) {x : ℝ} (hx : 1 ≤ x) :
    ({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ x}).ncard =
      Nat.card (NumberField.Units.torsion K) := by
  rw [← principalGeneratorHeightCount_one K x]
  refine principalGeneratorHeightCount_eq_torsion_of_add_eq_one hr isPrincipal_one_ideal ?_
  simpa only [Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one] using hx

/-- Unit-group specialization at `I = 1` (`𝓞 K`) when `2 ≤ nrRealPlaces K + nrComplexPlaces K`,
expressing the leading constant via `subsetSumPolyEval (nrRealPlaces K + nrComplexPlaces K - 1) 1 0`
and `NumberField.Units.regulator K`. -/
theorem exists_abs_ncard_units_mulHeight₁_le_sub_le
    (hr : 2 ≤ nrRealPlaces K + nrComplexPlaces K) :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 2 ≤ x →
      |(({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ x}).ncard : ℝ) -
          (Nat.card (NumberField.Units.torsion K) : ℝ) *
            subsetSumPolyEval
              (nrRealPlaces K + nrComplexPlaces K - 1) 1 0 /
            NumberField.Units.regulator K *
            (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 1)| ≤
        C * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_principalGeneratorHeightCount_sub_le K hr
  refine ⟨C, hC, fun {x} hx ↦ ?_⟩
  have hmax : max (Ideal.absNorm ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) 2 ≤ x := by
    simpa only [Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one,
      max_eq_right (by norm_num : (1 : ℝ) ≤ 2)] using hx
  have hspec := hbound 1 isPrincipal_one_ideal hmax
  have heval : subsetSumPolyEval (nrRealPlaces K + nrComplexPlaces K - 1)
      (Real.log x) 0 =
      (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
        subsetSumPolyEval (nrRealPlaces K + nrComplexPlaces K - 1) 1 0 := by
    simpa only [mul_one, mul_zero] using
      subsetSumPolyEval_smul
        (nrRealPlaces K + nrComplexPlaces K - 1) (Real.log x) 1 0
  rw [principalGeneratorHeightCount_one, Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top,
    Nat.cast_one, Real.log_one, heval] at hspec
  convert hspec using 2
  ring

end GeneratorAsymptotics

/-! ### 4. Concrete Instantiations on `ℚ(i)` and `ℚ(√2)` -/

section ConcreteExamples

/-- `-1` is not an integer square, supplying the `NumberField` instance on `GaussianField`. -/
instance instFactNotIsSquareNegOne : Fact (¬ IsSquare (-1 : ℤ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩
/-- Rational quadratic-algebra presentation `ℚ(i) = QuadraticAlgebra ℚ (-1) 0` of the Gaussian
rationals. -/
abbrev GaussianField : Type := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0

private noncomputable def gaussianI : 𝓞 GaussianField :=
  integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -1))
private theorem minpoly_gaussianI : minpoly ℤ gaussianI = Polynomial.X ^ 2 + 1 := by
  rw [gaussianI, QuadraticAlgebra.minpoly_integralSqrt_omega, map_neg, map_one, sub_neg_eq_add]
private theorem adjoin_gaussianI : Algebra.adjoin ℚ {(gaussianI : GaussianField)} = ⊤ :=
  QuadraticAlgebra.adjoin_integralSqrt_omega (d := -1)

/-- The Gaussian field `ℚ(i)` has `nrRealPlaces + nrComplexPlaces = 1` (`0 + 1 = 1`). -/
theorem nrRealPlaces_add_nrComplexPlaces_gaussianField :
    nrRealPlaces GaussianField + nrComplexPlaces GaussianField = 1 := by
  rw [TauCeti.NumberField.GaussianRationals.nrRealPlaces_eq_zero minpoly_gaussianI,
    TauCeti.NumberField.GaussianRationals.nrComplexPlaces_eq_one minpoly_gaussianI
      adjoin_gaussianI]
/-- The torsion unit subgroup of `𝓞 GaussianField` has order `4` (`{±1, ±i}`). -/
theorem card_torsion_gaussianField : Nat.card (NumberField.Units.torsion GaussianField) = 4 :=
  TauCeti.NumberField.GaussianRationals.torsionOrder_eq_four minpoly_gaussianI adjoin_gaussianI

private theorem mem_nonZeroDivisors_of_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    {J : Ideal R} (hJ : J ≠ ⊥) : J ∈ (Ideal R)⁰ := by
  rw [mem_nonZeroDivisors_iff_right]; intro A hAJ
  obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff J).mp hJ
  rw [Submodule.zero_eq_bot] at hAJ ⊢
  refine (Submodule.eq_bot_iff A).mpr fun a ha ↦ ?_
  have hab : a * b = 0 := Ideal.mem_bot.mp (hAJ ▸ Ideal.mul_mem_mul ha hbJ)
  exact (mul_eq_zero.mp hab).resolve_right hb0

/-- The split Gaussian prime ideal `(2 + i)` in `(Ideal (𝓞 GaussianField))⁰`. -/
noncomputable def gaussianPrimePos : (Ideal (𝓞 GaussianField))⁰ :=
  ⟨Ideal.span {2 + gaussianI}, mem_nonZeroDivisors_of_ne_bot fun h ↦ by
    have h5 := TauCeti.NumberField.GaussianRationals.absNorm_span_two_add
      minpoly_gaussianI adjoin_gaussianI
    simp [h] at h5⟩
/-- The conjugate split Gaussian prime ideal `(2 - i)` in `(Ideal (𝓞 GaussianField))⁰`. -/
noncomputable def gaussianPrimeNeg : (Ideal (𝓞 GaussianField))⁰ :=
  ⟨Ideal.span {2 - gaussianI}, mem_nonZeroDivisors_of_ne_bot fun h ↦ by
    have h5 := TauCeti.NumberField.GaussianRationals.absNorm_span_two_sub
      minpoly_gaussianI adjoin_gaussianI
    simp [h] at h5⟩

/-- `gaussianPrimePos` is a principal ideal of `𝓞 GaussianField`. -/
theorem isPrincipal_gaussianPrimePos : (gaussianPrimePos : Ideal (𝓞 GaussianField)).IsPrincipal :=
  ⟨2 + gaussianI, rfl⟩
/-- `gaussianPrimeNeg` is a principal ideal of `𝓞 GaussianField`. -/
theorem isPrincipal_gaussianPrimeNeg : (gaussianPrimeNeg : Ideal (𝓞 GaussianField)).IsPrincipal :=
  ⟨2 - gaussianI, rfl⟩
/-- `gaussianPrimePos` has ideal norm `5`. -/
@[simp] theorem absNorm_gaussianPrimePos :
    Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField)) = 5 :=
  TauCeti.NumberField.GaussianRationals.absNorm_span_two_add minpoly_gaussianI adjoin_gaussianI
/-- `gaussianPrimeNeg` has ideal norm `5`. -/
@[simp] theorem absNorm_gaussianPrimeNeg :
    Ideal.absNorm (gaussianPrimeNeg : Ideal (𝓞 GaussianField)) = 5 :=
  TauCeti.NumberField.GaussianRationals.absNorm_span_two_sub minpoly_gaussianI adjoin_gaussianI
/-- The principal ideals `(2 + i)` and `(2 - i)` of `𝓞 GaussianField` are distinct. -/
theorem gaussianPrimePos_ne_gaussianPrimeNeg : gaussianPrimePos ≠ gaussianPrimeNeg :=
  Subtype.coe_ne_coe.mp <|
    TauCeti.NumberField.GaussianRationals.span_two_add_ne_span_two_sub minpoly_gaussianI

/-- In `𝓞 GaussianField`, there exist two distinct nonzero principal ideals with equal ideal norm,
showing that principal ideals are not uniquely determined by their norm. -/
theorem exists_ne_isPrincipal_absNorm_eq_gaussian :
    ∃ I₁ I₂ : (Ideal (𝓞 GaussianField))⁰,
      I₁ ≠ I₂ ∧ (I₁ : Ideal (𝓞 GaussianField)).IsPrincipal ∧
        (I₂ : Ideal (𝓞 GaussianField)).IsPrincipal ∧
        Ideal.absNorm (I₁ : Ideal (𝓞 GaussianField)) =
          Ideal.absNorm (I₂ : Ideal (𝓞 GaussianField)) :=
  ⟨gaussianPrimePos, gaussianPrimeNeg, gaussianPrimePos_ne_gaussianPrimeNeg,
    isPrincipal_gaussianPrimePos, isPrincipal_gaussianPrimeNeg,
    absNorm_gaussianPrimePos.trans absNorm_gaussianPrimeNeg.symm⟩

/-- For every `x ≥ 5`, `gaussianPrimePos` has exactly `4 = |μ_{ℚ(i)}|` generators of Weil height
at most `x`. -/
theorem principalGeneratorHeightCount_gaussianPrimePos_eq_four {x : ℝ}
    (hx : (Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField)) : ℝ) ≤ x) :
    principalGeneratorHeightCount GaussianField gaussianPrimePos x = 4 :=
  (principalGeneratorHeightCount_eq_torsion_of_add_eq_one
    nrRealPlaces_add_nrComplexPlaces_gaussianField isPrincipal_gaussianPrimePos hx).trans
    card_torsion_gaussianField

/-- In `GaussianField = ℚ(i)`, every algebraic integer has nonnegative algebra norm, so
`fixedAlgebraNormHeightCount` and `fixedAbsNormHeightCount` coincide for all `n` and `x`. -/
theorem fixedAlgebraNormHeightCount_gaussianField_eq (n : ℕ) (x : ℝ) :
    fixedAlgebraNormHeightCount GaussianField n x = fixedAbsNormHeightCount GaussianField n x := by
  rw [fixedAlgebraNormHeightCount_def, fixedAbsNormHeightCount_def]; congr 1; ext α
  refine and_congr_left fun _ ↦ ?_
  have hnn : 0 ≤ Algebra.norm ℤ α := by
    rcases eq_or_ne α 0 with rfl | hα
    · simp
    · have hpos : 0 < Algebra.norm ℚ (α : GaussianField) :=
        NumberField.norm_pos_of_radicand_neg
          (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -1))
          adjoin_gaussianI (by norm_num) (RingOfIntegers.coe_ne_zero_iff.mpr hα)
      rw [← Algebra.coe_norm_int] at hpos; exact_mod_cast hpos.le
  rw [Ideal.absNorm_span_singleton, ← Int.natCast_inj, Int.natAbs_of_nonneg hnn]

/-- For every `x ≥ Ideal.absNorm gaussianPrimePos` (`x ≥ 5`), there are `8` Gaussian integers of
ideal norm `5` and Weil height at most `x` (`4` from `(2 + i)` and `4` from `(2 - i)`). -/
theorem fixedAbsNormHeightCount_gaussianPrimePos_eq_eight {x : ℝ}
    (hx : (Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField)) : ℝ) ≤ x) :
    fixedAbsNormHeightCount GaussianField
        (Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField))) x = 8 := by
  let S₁ : Set (𝓞 GaussianField) :=
    {α | Ideal.span {α} = (gaussianPrimePos : Ideal (𝓞 GaussianField)) ∧
      Height.mulHeight₁ (α : GaussianField) ≤ x}
  let S₂ : Set (𝓞 GaussianField) :=
    {α | Ideal.span {α} = (gaussianPrimeNeg : Ideal (𝓞 GaussianField)) ∧
      Height.mulHeight₁ (α : GaussianField) ≤ x}
  have hunion : {α : 𝓞 GaussianField |
        Ideal.absNorm (Ideal.span {α}) =
          Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField)) ∧
          Height.mulHeight₁ (α : GaussianField) ≤ x} = S₁ ∪ S₂ := by
    ext α; simp only [S₁, S₂, absNorm_gaussianPrimePos, Set.mem_ofPred_eq, Set.mem_union,
      TauCeti.NumberField.GaussianRationals.absNorm_eq_five_iff minpoly_gaussianI adjoin_gaussianI]
    exact ⟨fun ⟨h, hx'⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, hx'⟩) (fun h2 ↦ Or.inr ⟨h2, hx'⟩),
      fun h ↦ h.elim (fun ⟨h1, hx'⟩ ↦ ⟨Or.inl h1, hx'⟩) (fun ⟨h2, hx'⟩ ↦ ⟨Or.inr h2, hx'⟩)⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun α h1 h2 ↦
    TauCeti.NumberField.GaussianRationals.span_two_add_ne_span_two_sub minpoly_gaussianI
      (h1.1.symm.trans h2.1)
  have hx' : (Ideal.absNorm (gaussianPrimeNeg : Ideal (𝓞 GaussianField)) : ℝ) ≤ x := by
    rwa [absNorm_gaussianPrimeNeg, ← absNorm_gaussianPrimePos]
  have hc1 : S₁.ncard = 4 := principalGeneratorHeightCount_gaussianPrimePos_eq_four hx
  have hc2 : S₂.ncard = 4 :=
    (principalGeneratorHeightCount_eq_torsion_of_add_eq_one
      nrRealPlaces_add_nrComplexPlaces_gaussianField isPrincipal_gaussianPrimeNeg hx').trans
      card_torsion_gaussianField
  rw [fixedAbsNormHeightCount_def, hunion,
    Set.ncard_union_eq hdisj (finite_principalGeneratorHeightSet _ _ _)
      (finite_principalGeneratorHeightSet _ _ _), hc1, hc2]

/-- For every `x ≥ Ideal.absNorm gaussianPrimePos` (`x ≥ 5`), there are `8` Gaussian integers of
signed algebra norm `5` and Weil height at most `x`. -/
theorem fixedAlgebraNormHeightCount_gaussianPrimePos_eq_eight {x : ℝ}
    (hx : (Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField)) : ℝ) ≤ x) :
    fixedAlgebraNormHeightCount GaussianField
        (Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField))) x = 8 := by
  rw [fixedAlgebraNormHeightCount_gaussianField_eq]
  exact fixedAbsNormHeightCount_gaussianPrimePos_eq_eight hx

/-- On `GaussianField = ℚ(i)` (`r₁ + r₂ = 1`), `fixedAbsNormHeightCount` at the nonzero principal
ideal `gaussianPrimePos` does not equal `|μ_{ℚ(i)}|` for any `x ≥ N(gaussianPrimePos)`. -/
theorem fixedAbsNormHeightCount_gaussianPrimePos_ne_torsion {x : ℝ}
    (hx : (Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField)) : ℝ) ≤ x) :
    fixedAbsNormHeightCount GaussianField
        (Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField))) x ≠
      Nat.card (NumberField.Units.torsion GaussianField) := by
  rw [fixedAbsNormHeightCount_gaussianPrimePos_eq_eight hx, card_torsion_gaussianField]; decide

/-- On `GaussianField = ℚ(i)` (`r₁ + r₂ = 1`), `fixedAlgebraNormHeightCount` at the nonzero
principal ideal `gaussianPrimePos` does not equal `|μ_{ℚ(i)}|` for any `x ≥ N(gaussianPrimePos)`. -/
theorem fixedAlgebraNormHeightCount_gaussianPrimePos_ne_torsion {x : ℝ}
    (hx : (Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField)) : ℝ) ≤ x) :
    fixedAlgebraNormHeightCount GaussianField
        (Ideal.absNorm (gaussianPrimePos : Ideal (𝓞 GaussianField))) x ≠
      Nat.card (NumberField.Units.torsion GaussianField) := by
  rw [fixedAlgebraNormHeightCount_gaussianPrimePos_eq_eight hx, card_torsion_gaussianField]; decide

/-- `2` is not an integer square, supplying the `NumberField` instance on `RealQuadraticTwo`. -/
instance instFactNotIsSquareTwo : Fact (¬ IsSquare (2 : ℤ)) :=
  ⟨by
    rintro ⟨r, hr⟩
    have hlo : -2 ≤ r := by nlinarith
    have hhi : r ≤ 2 := by nlinarith
    interval_cases r <;> omega⟩
/-- Concrete real quadratic field `ℚ(√2) = QuadraticAlgebra ℚ 2 0` witnessing the positive-unit-rank
regime `2 ≤ nrRealPlaces K + nrComplexPlaces K`. -/
abbrev RealQuadraticTwo : Type := QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0

/-- The real quadratic field `ℚ(√2)` satisfies `2 ≤ nrRealPlaces + nrComplexPlaces`, witnessing
the hypothesis of `exists_abs_principalGeneratorHeightCount_sub_le`. -/
theorem two_le_nrRealPlaces_add_nrComplexPlaces_realQuadraticTwo :
    2 ≤ nrRealPlaces RealQuadraticTwo + nrComplexPlaces RealQuadraticTwo := by
  let θ : 𝓞 RealQuadraticTwo := integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 2))
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 - 2 := by
    simpa only [map_ofNat] using QuadraticAlgebra.minpoly_integralSqrt_omega (d := 2)
  have hgen : Algebra.adjoin ℚ {(θ : RealQuadraticTwo)} = ⊤ :=
    QuadraticAlgebra.adjoin_integralSqrt_omega (d := 2)
  have hrank : NumberField.Units.rank RealQuadraticTwo = 1 :=
    TauCeti.NumberField.Sqrt2.units_rank_eq_one hmin hgen
  have hcard : Fintype.card {w : InfinitePlace RealQuadraticTwo // w ≠ w₀} =
      NumberField.Units.rank RealQuadraticTwo := by
    simpa using Fintype.card_congr (NumberField.Units.equivFinRank RealQuadraticTwo).symm
  rw [card_infinitePlace_ne_w₀, hrank] at hcard; omega
end ConcreteExamples
end Papers.arxiv_2610_12543
