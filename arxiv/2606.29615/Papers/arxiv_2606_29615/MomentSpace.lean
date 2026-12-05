module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia de la Cerda, "A Characterization of
   the Cumulants as Continuous Moment-Based Statistics", arXiv:2606.29615,
   https://arxiv.org/abs/2606.29615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2606_29615.Defs

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The Truncated Hamburger Moment Problem and Interior of the Moment Space

This module formalizes Section 3 ("The Hamburger Moment Problem") of Sofia de la Cerda's
characterization of the cumulants (`arXiv:2606.29615`):

1. **Truncated Hamburger bridge for `momentSet`**: characterizes membership in `momentSet P n` on
   an atomless standard Borel probability space via `IsTruncatedHamburgerMoment` and positive
   semidefinite Hankel extensions of size `(n / 2 + 2) × (n / 2 + 2)`, matching the one-parameter
   (odd `n`) and two-parameter (even `n`) criterion.
2. **Length-two moment sequences and Gaussian realization**: proves `u 0 ^ 2 ≤ u 1` from
   nonnegativity of variance and shows sufficiency via `gaussianReal (u 0) ⟨u 1 - u 0 ^ 2, _⟩`,
   alongside the explicit order-4 extension `(3 x₁ x₂ - 2 x₁³, 3 x₂² - 2 x₁⁴)` whose `3 × 3`
   Hankel matrix has determinant `2 (x₂ - x₁²)³`.
3. **Neighborhood of `(1!, ..., n!)`**: proves that the factorial moment tuple (realized by
   `expMeasure 1`) lies in the interior of `momentSet P n`, using the strict positivity of the
   factorial Hankel leading principal minors `∏ m < p, (m!)²` and Sylvester's criterion.

## Main declarations

- `Papers.arxiv_2606_29615.isTruncatedHamburgerMoment_extendSeq_of_mem_momentSet`
- `Papers.arxiv_2606_29615.mem_momentSet_iff_isTruncatedHamburgerMoment`
- `Papers.arxiv_2606_29615.mem_momentSet_iff_exists_posSemidef`
- `Papers.arxiv_2606_29615.mem_momentSet_iff_exists_fin_posSemidef`
- `Papers.arxiv_2606_29615.leadingPrincipalMinor_two_hankelMatrix`
- `Papers.arxiv_2606_29615.moment_two_sub_sq_moment_one_eq_variance`
- `Papers.arxiv_2606_29615.momentTuple_in_momentSet_variance_nonneg`
- `Papers.arxiv_2606_29615.sq_le_of_mem_momentSet_two`
- `Papers.arxiv_2606_29615.gaussian2Seq`, `Papers.arxiv_2606_29615.gaussianMoments2Hankel`
- `Papers.arxiv_2606_29615.det_hankelMatrix_gaussian2`
- `Papers.arxiv_2606_29615.posDef_hankelMatrix_gaussian2`
- `Papers.arxiv_2606_29615.posSemidef_hankelMatrix_gaussian2`
- `Papers.arxiv_2606_29615.gaussianReal_realizes_two_tuple`
- `Papers.arxiv_2606_29615.mem_momentSet_two_iff`
- `Papers.arxiv_2606_29615.momentTuple_id_expMeasure_one`
- `Papers.arxiv_2606_29615.factorialTuple_mem_momentSet`
- `Papers.arxiv_2606_29615.exists_open_nhd_factorialTuple_subset_momentSet`
- `Papers.arxiv_2606_29615.factorialTuple_mem_interior_momentSet`
- `Papers.arxiv_2606_29615.interior_momentSet_nonempty`

## Source correspondence

- `main.tex` (`arXiv:2606.29615`, Section 3, lines 147–187).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2606_29615

section MomentSetCharacterization

/-- Every tuple in `momentSet P n` extends via `extendSeq` to a truncated Hamburger moment
sequence of order `n`, witnessed by the pushforward law `P.map X`. -/
theorem isTruncatedHamburgerMoment_extendSeq_of_mem_momentSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ momentSet P n) :
    IsTruncatedHamburgerMoment n (extendSeq u) := by
  obtain ⟨X, hX, rfl⟩ := (mem_momentSet_iff.mp hu)
  have hmeas : AEMeasurable X P := hX.aemeasurable
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hmeas).mpr inferInstance
  refine ⟨P.map X, hprob, ?_, fun ℓ hℓ1 hℓn ↦ ?_⟩
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas).mpr hX
  · have hm : (∫ t : ℝ, t ^ ℓ ∂P.map X) = moment id ℓ (P.map X) := by
      rw [moment_def]
      rfl
    rw [hm, moment_id_map hmeas ℓ, extendSeq_momentTuple X hℓ1 hℓn]

/-- On an atomless standard Borel probability space `(Ω, P)`, `u ∈ momentSet P n` if and only if
`extendSeq u` is a truncated Hamburger moment sequence of order `n`. -/
theorem mem_momentSet_iff_isTruncatedHamburgerMoment {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {n : ℕ} {u : Fin n → ℝ} :
    u ∈ momentSet P n ↔ IsTruncatedHamburgerMoment n (extendSeq u) := by
  refine ⟨isTruncatedHamburgerMoment_extendSeq_of_mem_momentSet, fun hu ↦ ?_⟩
  obtain ⟨X, _, hX, _, _, hmom, _⟩ :=
    exists_indepFun_memLp_of_isTruncatedHamburgerMoment P hu hu
  refine mem_momentSet_iff.mpr ⟨X, hX, ?_⟩
  ext i
  rw [momentTuple_apply]
  have hm : moment X (i.1 + 1) P = ∫ ω, X ω ^ (i.1 + 1) ∂P := by
    rw [moment_def]
    rfl
  rw [hm, hmom (i.1 + 1) (Nat.succ_pos _) i.isLt, extendSeq_apply]

/-- Truncated Hamburger Hankel-matrix characterization of `momentSet P n` on an atomless standard
Borel probability space. -/
theorem mem_momentSet_iff_exists_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {n : ℕ} {u : Fin n → ℝ} :
    u ∈ momentSet P n ↔
      ∃ s : ℕ → ℝ, s 0 = 1 ∧ (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → s ℓ = extendSeq u ℓ) ∧
        (hankelMatrix s (n / 2 + 2)).PosSemidef := by
  rw [mem_momentSet_iff_isTruncatedHamburgerMoment P,
    isTruncatedHamburgerMoment_iff_exists_posSemidef]

/-- Explicit even/odd finite-extension Hankel criterion for `momentSet P n`: two real extension
parameters when `n` is even and one real parameter when `n` is odd. -/
theorem mem_momentSet_iff_exists_fin_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {n : ℕ} {u : Fin n → ℝ} :
    u ∈ momentSet P n ↔
      if n % 2 = 0 then
        ∃ y z : ℝ,
          (hankelMatrix
            (fun ℓ ↦ if ℓ = 0 then 1 else if ℓ ≤ n then extendSeq u ℓ
              else if ℓ = n + 1 then y else z) (n / 2 + 2)).PosSemidef
      else
        ∃ y : ℝ,
          (hankelMatrix
            (fun ℓ ↦ if ℓ = 0 then 1 else if ℓ ≤ n then extendSeq u ℓ else y)
            (n / 2 + 2)).PosSemidef := by
  rw [mem_momentSet_iff_isTruncatedHamburgerMoment P,
    isTruncatedHamburgerMoment_iff_exists_fin_posSemidef]

/-- The `2 × 2` leading principal minor of a Hankel matrix with `s 0 = 1` equals `s 2 - s 1 ^ 2`.
-/
theorem leadingPrincipalMinor_two_hankelMatrix {s : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hs0 : s 0 = 1) :
    (hankelMatrix s N).leadingPrincipalMinor hN = s 2 - s 1 ^ 2 := by
  rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two]
  simp only [Matrix.leadingPrincipalSubmatrix_apply, hankelMatrix_apply, Fin.val_castLE,
    Fin.val_zero, Fin.val_one, add_zero, zero_add, Nat.reduceAdd, hs0, one_mul, sq]

/-- For `X ∈ L²(P)` on a probability space, `E[X²] - E[X]²` equals the variance `Var[X; P]`. -/
theorem moment_two_sub_sq_moment_one_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    moment X 2 P - moment X 1 P ^ 2 = Var[X; P] := by
  have hv := variance_eq_sub hX
  rw [moment_def, moment_one]
  exact hv.symm

/-- Nonnegativity of variance forces `u 0 ^ 2 ≤ u 1` for every tuple `u ∈ momentSet P n` with
`2 ≤ n`. -/
theorem momentTuple_in_momentSet_variance_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {u : Fin n → ℝ}
    (hu : u ∈ momentSet P n) :
    u ⟨0, by omega⟩ ^ 2 ≤ u ⟨1, by omega⟩ := by
  obtain ⟨X, hX, rfl⟩ := (mem_momentSet_iff.mp hu)
  have hX2 : MemLp X 2 P := hX.mono_exponent (by exact_mod_cast hn)
  have hvar : 0 ≤ Var[X; P] := variance_nonneg X P
  rw [← moment_two_sub_sq_moment_one_eq_variance hX2] at hvar
  simp only [momentTuple_apply, Nat.zero_add, Nat.reduceAdd]
  linarith

/-- Specialization of `momentTuple_in_momentSet_variance_nonneg` to `n = 2`. -/
theorem sq_le_of_mem_momentSet_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Fin 2 → ℝ} (hu : u ∈ momentSet P 2) :
    u 0 ^ 2 ≤ u 1 :=
  momentTuple_in_momentSet_variance_nonneg (by omega) hu

end MomentSetCharacterization

section LengthTwoAndGaussian

/-- Order-4 sequence `(1, x₁, x₂, 3 x₁ x₂ - 2 x₁³, 3 x₂² - 2 x₁⁴, 0, ...)` matching the first
four moments of `gaussianReal x₁ (x₂ - x₁²)`. -/
def gaussian2Seq (x₁ x₂ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x₁
  | 2 => x₂
  | 3 => 3 * x₁ * x₂ - 2 * x₁ ^ 3
  | 4 => 3 * x₂ ^ 2 - 2 * x₁ ^ 4
  | _ + 5 => 0

/-- Definitional unfolding of `gaussian2Seq`. -/
theorem gaussian2Seq_def (x₁ x₂ : ℝ) (k : ℕ) :
    gaussian2Seq x₁ x₂ k = match k with
      | 0 => 1
      | 1 => x₁
      | 2 => x₂
      | 3 => 3 * x₁ * x₂ - 2 * x₁ ^ 3
      | 4 => 3 * x₂ ^ 2 - 2 * x₁ ^ 4
      | _ + 5 => 0 := by rfl

/-- Zeroth entry of `gaussian2Seq x₁ x₂` is `1`. -/
@[simp, grind =] theorem gaussian2Seq_zero (x₁ x₂ : ℝ) : gaussian2Seq x₁ x₂ 0 = 1 := by rfl
/-- First entry of `gaussian2Seq x₁ x₂` is `x₁`. -/
@[simp, grind =] theorem gaussian2Seq_one (x₁ x₂ : ℝ) : gaussian2Seq x₁ x₂ 1 = x₁ := by rfl
/-- Second entry of `gaussian2Seq x₁ x₂` is `x₂`. -/
@[simp, grind =] theorem gaussian2Seq_two (x₁ x₂ : ℝ) : gaussian2Seq x₁ x₂ 2 = x₂ := by rfl
/-- Third entry of `gaussian2Seq x₁ x₂` is `3 * x₁ * x₂ - 2 * x₁ ^ 3`. -/
@[simp, grind =] theorem gaussian2Seq_three (x₁ x₂ : ℝ) :
    gaussian2Seq x₁ x₂ 3 = 3 * x₁ * x₂ - 2 * x₁ ^ 3 := by rfl
/-- Fourth entry of `gaussian2Seq x₁ x₂` is `3 * x₂ ^ 2 - 2 * x₁ ^ 4`. -/
@[simp, grind =] theorem gaussian2Seq_four (x₁ x₂ : ℝ) :
    gaussian2Seq x₁ x₂ 4 = 3 * x₂ ^ 2 - 2 * x₁ ^ 4 := by rfl
/-- Higher entries of `gaussian2Seq x₁ x₂` vanish. -/
@[simp, grind =] theorem gaussian2Seq_add_five (x₁ x₂ : ℝ) (k : ℕ) :
    gaussian2Seq x₁ x₂ (k + 5) = 0 := by rfl

/-- The `3 × 3` Hankel matrix of the Gaussian order-4 sequence `gaussian2Seq x₁ x₂`. -/
def gaussianMoments2Hankel (x₁ x₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  hankelMatrix (gaussian2Seq x₁ x₂) 3

/-- Definitional unfolding of `gaussianMoments2Hankel`. -/
theorem gaussianMoments2Hankel_def (x₁ x₂ : ℝ) :
    gaussianMoments2Hankel x₁ x₂ = hankelMatrix (gaussian2Seq x₁ x₂) 3 := by rfl

/-- Entrywise evaluation of `gaussianMoments2Hankel`. -/
@[simp, grind =]
theorem gaussianMoments2Hankel_apply (x₁ x₂ : ℝ) (i j : Fin 3) :
    gaussianMoments2Hankel x₁ x₂ i j = gaussian2Seq x₁ x₂ (i.1 + j.1) := by rfl

/-- Exact determinant identity for the `3 × 3` Gaussian Hankel extension:
`det H_3 = 2 (x₂ - x₁²)³`. -/
theorem det_hankelMatrix_gaussian2 (x₁ x₂ : ℝ) :
    (hankelMatrix (gaussian2Seq x₁ x₂) 3).det = 2 * (x₂ - x₁ ^ 2) ^ 3 := by
  rw [Matrix.det_fin_three]
  simp only [hankelMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, add_zero,
    Nat.reduceAdd, gaussian2Seq_zero, gaussian2Seq_one, gaussian2Seq_two, gaussian2Seq_three,
    gaussian2Seq_four]
  ring

/-- When `x₁ ^ 2 < x₂`, the `3 × 3` Gaussian Hankel extension is strictly positive definite,
proved via Sylvester's leading-minor criterion. -/
theorem posDef_hankelMatrix_gaussian2 {x₁ x₂ : ℝ} (h : x₁ ^ 2 < x₂) :
    (hankelMatrix (gaussian2Seq x₁ x₂) 3).PosDef := by
  rw [(isHermitian_hankelMatrix _ 3).posDef_iff_leadingPrincipalMinor_pos]
  intro p hp
  interval_cases p
  · simp [Matrix.leadingPrincipalMinor_zero]
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one]
    simp [Matrix.leadingPrincipalSubmatrix_apply, hankelMatrix_apply]
  · rw [leadingPrincipalMinor_two_hankelMatrix (by omega) (gaussian2Seq_zero x₁ x₂)]
    simp only [gaussian2Seq_two, gaussian2Seq_one]
    linarith
  · rw [Matrix.leadingPrincipalMinor_self, det_hankelMatrix_gaussian2]
    have hpos : 0 < x₂ - x₁ ^ 2 := sub_pos.mpr h
    positivity

/-- When `x₁ ^ 2 ≤ x₂`, the `3 × 3` Gaussian Hankel extension is positive semidefinite. -/
theorem posSemidef_hankelMatrix_gaussian2 {x₁ x₂ : ℝ} (h : x₁ ^ 2 ≤ x₂) :
    (hankelMatrix (gaussian2Seq x₁ x₂) 3).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_hankelMatrix _ 3) fun v ↦ ?_
  have hquad : star v ⬝ᵥ hankelMatrix (gaussian2Seq x₁ x₂) 3 *ᵥ v =
      (v 0 + x₁ * v 1 + x₂ * v 2) ^ 2 + (x₂ - x₁ ^ 2) * (v 1 + 2 * x₁ * v 2) ^ 2 +
        2 * (x₂ - x₁ ^ 2) ^ 2 * v 2 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, hankelMatrix_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, add_zero, Nat.reduceAdd,
      gaussian2Seq_zero, gaussian2Seq_one, gaussian2Seq_two, gaussian2Seq_three,
      gaussian2Seq_four]
    ring
  rw [hquad]
  have hnn : 0 ≤ x₂ - x₁ ^ 2 := sub_nonneg.mpr h
  positivity

private lemma moment_id_one_gaussianReal (m : ℝ) (v : ℝ≥0) :
    moment id 1 (gaussianReal m v) = m := by
  simp only [moment_one, id_eq, integral_id_gaussianReal]

private lemma moment_id_two_gaussianReal (m : ℝ) (v : ℝ≥0) :
    moment id 2 (gaussianReal m v) = (v : ℝ) + m ^ 2 := by
  rw [moment_def]
  exact TauCeti.Probability.integral_sq_gaussianReal m v

private lemma moment_id_three_gaussianReal (m : ℝ) (v : ℝ≥0) :
    moment id 3 (gaussianReal m v) = 3 * m * (v : ℝ) + m ^ 3 := by
  let μ := gaussianReal m v
  have hmem : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) μ :=
    memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
  have hi1 : Integrable (fun x : ℝ ↦ x ^ 1) μ := integrable_pow_of_memLp hmem (by omega)
  have hi2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_pow_of_memLp hmem (by omega)
  have hi3 : Integrable (fun x : ℝ ↦ x ^ 3) μ := integrable_pow_of_memLp hmem (by omega)
  have hi32 : Integrable (fun x : ℝ ↦ x ^ 3 - 3 * m * x ^ 2) μ := hi3.sub (hi2.const_mul _)
  have hi10 : Integrable (fun x : ℝ ↦ 3 * m ^ 2 * x ^ 1 - m ^ 3) μ :=
    (hi1.const_mul _).sub (integrable_const _)
  have hcm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 1
  simp only [centralMoment, Nat.reduceMul, Nat.reduceAdd, Pi.sub_apply, Pi.pow_apply, id_eq,
    integral_id_gaussianReal] at hcm
  have ha : ∫ x : ℝ, (x ^ 3 - 3 * m * x ^ 2) ∂μ =
      (∫ x : ℝ, x ^ 3 ∂μ) - 3 * m * ∫ x : ℝ, x ^ 2 ∂μ := by
    rw [integral_sub hi3 (hi2.const_mul _), integral_const_mul]
  have hb : ∫ x : ℝ, (3 * m ^ 2 * x ^ 1 - m ^ 3) ∂μ =
      3 * m ^ 2 * (∫ x : ℝ, x ^ 1 ∂μ) - m ^ 3 := by
    rw [integral_sub (hi1.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsum : ∫ x : ℝ, (x - m) ^ 3 ∂μ =
      (∫ x : ℝ, (x ^ 3 - 3 * m * x ^ 2) ∂μ) +
        ∫ x : ℝ, (3 * m ^ 2 * x ^ 1 - m ^ 3) ∂μ := by
    rw [← integral_add hi32 hi10]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hm1 : ∫ x : ℝ, x ^ 1 ∂μ = m := by
    simp [μ]
  have hm2 : ∫ x : ℝ, x ^ 2 ∂μ = (v : ℝ) + m ^ 2 :=
    TauCeti.Probability.integral_sq_gaussianReal m v
  rw [hsum, ha, hb, hm1, hm2] at hcm
  rw [moment_def]
  change ∫ x : ℝ, x ^ 3 ∂μ = 3 * m * (v : ℝ) + m ^ 3
  linarith

private lemma moment_id_four_gaussianReal (m : ℝ) (v : ℝ≥0) :
    moment id 4 (gaussianReal m v) = 3 * (v : ℝ) ^ 2 + 6 * m ^ 2 * (v : ℝ) + m ^ 4 := by
  let μ := gaussianReal m v
  have hmem : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) μ :=
    memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
  have hi1 : Integrable (fun x : ℝ ↦ x ^ 1) μ := integrable_pow_of_memLp hmem (by omega)
  have hi2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_pow_of_memLp hmem (by omega)
  have hi3 : Integrable (fun x : ℝ ↦ x ^ 3) μ := integrable_pow_of_memLp hmem (by omega)
  have hi4 : Integrable (fun x : ℝ ↦ x ^ 4) μ := integrable_pow_of_memLp hmem (by omega)
  have hi43 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * m * x ^ 3) μ := hi4.sub (hi3.const_mul _)
  have hi21 : Integrable (fun x : ℝ ↦ 6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x ^ 1) μ :=
    (hi2.const_mul _).sub (hi1.const_mul _)
  have hi4321 :
      Integrable (fun x : ℝ ↦ (x ^ 4 - 4 * m * x ^ 3) + (6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x ^ 1))
        μ :=
    hi43.add hi21
  have hcm := TauCeti.Probability.integral_sub_pow_four_gaussianReal m v
  have ha : ∫ x : ℝ, (x ^ 4 - 4 * m * x ^ 3) ∂μ =
      (∫ x : ℝ, x ^ 4 ∂μ) - 4 * m * ∫ x : ℝ, x ^ 3 ∂μ := by
    rw [integral_sub hi4 (hi3.const_mul _), integral_const_mul]
  have hb : ∫ x : ℝ, (6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x ^ 1) ∂μ =
      6 * m ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ) - 4 * m ^ 3 * ∫ x : ℝ, x ^ 1 ∂μ := by
    rw [integral_sub (hi2.const_mul _) (hi1.const_mul _), integral_const_mul,
      integral_const_mul]
  have hab : ∫ x : ℝ, ((x ^ 4 - 4 * m * x ^ 3) + (6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x ^ 1)) ∂μ =
      (∫ x : ℝ, (x ^ 4 - 4 * m * x ^ 3) ∂μ) +
        ∫ x : ℝ, (6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x ^ 1) ∂μ :=
    integral_add hi43 hi21
  have hsum : ∫ x : ℝ, (x - m) ^ 4 ∂μ =
      (∫ x : ℝ, ((x ^ 4 - 4 * m * x ^ 3) + (6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x ^ 1)) ∂μ) +
        m ^ 4 := by
    have hc : ∫ _ : ℝ, (m ^ 4 : ℝ) ∂μ = m ^ 4 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hc, ← integral_add hi4321 (integrable_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hm1 : ∫ x : ℝ, x ^ 1 ∂μ = m := by
    simp [μ]
  have hm2 : ∫ x : ℝ, x ^ 2 ∂μ = (v : ℝ) + m ^ 2 :=
    TauCeti.Probability.integral_sq_gaussianReal m v
  have hm3 : ∫ x : ℝ, x ^ 3 ∂μ = 3 * m * (v : ℝ) + m ^ 3 := by
    simpa [μ, moment_def] using moment_id_three_gaussianReal m v
  rw [hsum, hab, ha, hb, hm1, hm2, hm3] at hcm
  rw [moment_def]
  change ∫ x : ℝ, x ^ 4 ∂μ = 3 * (v : ℝ) ^ 2 + 6 * m ^ 2 * (v : ℝ) + m ^ 4
  linarith

/-- Whenever `x₁ ^ 2 ≤ x₂`, the Gaussian measure `gaussianReal x₁ ⟨x₂ - x₁ ^ 2, _⟩` lies in
`L⁴` and realizes `(x₁, x₂, 3 x₁ x₂ - 2 x₁³, 3 x₂² - 2 x₁⁴)` as its first four raw moments. -/
theorem gaussianReal_realizes_two_tuple {x₁ x₂ : ℝ} (h : x₁ ^ 2 ≤ x₂) :
    let μ := gaussianReal x₁ (⟨x₂ - x₁ ^ 2, sub_nonneg.mpr h⟩ : ℝ≥0)
    MemLp (id : ℝ → ℝ) 4 μ ∧
      moment id 1 μ = x₁ ∧
      moment id 2 μ = x₂ ∧
      moment id 3 μ = 3 * x₁ * x₂ - 2 * x₁ ^ 3 ∧
      moment id 4 μ = 3 * x₂ ^ 2 - 2 * x₁ ^ 4 := by
  intro μ
  let v : ℝ≥0 := ⟨x₂ - x₁ ^ 2, sub_nonneg.mpr h⟩
  have hv : (v : ℝ) = x₂ - x₁ ^ 2 := rfl
  refine ⟨memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top,
    moment_id_one_gaussianReal x₁ v, ?_, ?_, ?_⟩
  · change moment id 2 (gaussianReal x₁ v) = x₂
    rw [moment_id_two_gaussianReal, hv]
    ring
  · change moment id 3 (gaussianReal x₁ v) = 3 * x₁ * x₂ - 2 * x₁ ^ 3
    rw [moment_id_three_gaussianReal, hv]
    ring
  · change moment id 4 (gaussianReal x₁ v) = 3 * x₂ ^ 2 - 2 * x₁ ^ 4
    rw [moment_id_four_gaussianReal, hv]
    ring

/-- Explicit characterization of the two-dimensional moment space `momentSet P 2` on an atomless
standard Borel probability space: `(u 0, u 1) ∈ momentSet P 2 ↔ u 0 ^ 2 ≤ u 1`. -/
theorem mem_momentSet_two_iff {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P] {u : Fin 2 → ℝ} :
    u ∈ momentSet P 2 ↔ u 0 ^ 2 ≤ u 1 := by
  refine ⟨sq_le_of_mem_momentSet_two, fun h ↦ ?_⟩
  rw [mem_momentSet_iff_isTruncatedHamburgerMoment]
  let v : ℝ≥0 := ⟨u 1 - u 0 ^ 2, sub_nonneg.mpr h⟩
  let μ : Measure ℝ := gaussianReal (u 0) v
  have hprob : IsProbabilityMeasure μ := instIsProbabilityMeasureGaussianReal (u 0) v
  obtain ⟨hmem4, hm1, hm2, _, _⟩ := gaussianReal_realizes_two_tuple h
  refine ⟨μ, hprob, hmem4.mono_exponent (by norm_num), fun ℓ hℓ1 hℓ2 ↦ ?_⟩
  interval_cases ℓ
  · have h1 : (∫ t : ℝ, t ^ 1 ∂μ) = u 0 := by
      simpa [μ, v, moment_def] using hm1
    rw [h1]
    exact (extendSeq_apply u 0).symm
  · have h2 : (∫ t : ℝ, t ^ 2 ∂μ) = u 1 := by
      simpa [μ, v, moment_def] using hm2
    rw [h2]
    exact (extendSeq_apply u 1).symm

end LengthTwoAndGaussian

section FactorialNeighborhood

/-- The standard exponential distribution `expMeasure 1` realizes `factorialTuple n`. -/
theorem momentTuple_id_expMeasure_one (n : ℕ) :
    momentTuple (expMeasure (1 : ℝ)) n id = factorialTuple n := by
  ext i
  rw [momentTuple_apply, factorialTuple_apply, moment_def]
  change ∫ x : ℝ, x ^ (i.1 + 1) ∂expMeasure (1 : ℝ) = ((i.1 + 1).factorial : ℝ)
  rw [TauCeti.Probability.integral_pow_expMeasure one_pos (i.1 + 1), one_pow, div_one]

/-- On an atomless standard Borel probability space, `factorialTuple n` lies in `momentSet P n`.
-/
theorem factorialTuple_mem_momentSet {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P] (n : ℕ) :
    factorialTuple n ∈ momentSet P n := by
  rw [mem_momentSet_iff_isTruncatedHamburgerMoment]
  obtain ⟨μ, hprob, hmem, hmom⟩ := exists_truncatedHamburger_witness.1 n
  refine ⟨μ, hprob, hmem, fun ℓ h1 hln ↦ ?_⟩
  rw [hmom ℓ h1 hln, extendSeq_factorialTuple h1 hln]

private def factorialExtSeq {n : ℕ} (u : Fin n → ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 1 else if ℓ ≤ n then extendSeq u ℓ else (ℓ.factorial : ℝ)

private lemma factorialExtSeq_zero {n : ℕ} (u : Fin n → ℝ) :
    factorialExtSeq u 0 = 1 := by
  simp [factorialExtSeq]

private lemma factorialExtSeq_of_le {n : ℕ} (u : Fin n → ℝ) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hn : ℓ ≤ n) :
    factorialExtSeq u ℓ = extendSeq u ℓ := by
  simp [factorialExtSeq, show ℓ ≠ 0 by omega, hn]

private lemma factorialExtSeq_factorialTuple (n ℓ : ℕ) :
    factorialExtSeq (factorialTuple n) ℓ = (ℓ.factorial : ℝ) := by
  by_cases h0 : ℓ = 0
  · subst h0
    simp [factorialExtSeq]
  · by_cases hn : ℓ ≤ n
    · simp [factorialExtSeq, h0, hn, extendSeq_factorialTuple (Nat.pos_of_ne_zero h0) hn]
    · simp [factorialExtSeq, h0, hn]

private lemma continuous_factorialExtSeq_eval (n ℓ : ℕ) :
    Continuous (fun u : Fin n → ℝ ↦ factorialExtSeq u ℓ) := by
  by_cases h0 : ℓ = 0
  · have heq : (fun u : Fin n → ℝ ↦ factorialExtSeq u ℓ) = fun _ ↦ (1 : ℝ) := by
      funext u
      subst h0
      exact factorialExtSeq_zero u
    rw [heq]
    exact continuous_const
  · by_cases hn : ℓ ≤ n
    · have heq : (fun u : Fin n → ℝ ↦ factorialExtSeq u ℓ) = fun u ↦ extendSeq u ℓ := by
        funext u
        exact factorialExtSeq_of_le u (Nat.pos_of_ne_zero h0) hn
      rw [heq]
      exact continuous_extendSeq_eval n ℓ
    · have heq : (fun u : Fin n → ℝ ↦ factorialExtSeq u ℓ) = fun _ ↦ (ℓ.factorial : ℝ) := by
        funext u
        simp [factorialExtSeq, h0, hn]
      rw [heq]
      exact continuous_const

private lemma continuous_hankelMatrix_factorialExtSeq (n N : ℕ) :
    Continuous (fun u : Fin n → ℝ ↦ hankelMatrix (factorialExtSeq u) N) :=
  continuous_matrix fun i j ↦ continuous_factorialExtSeq_eval n (i.1 + j.1)

/-- Main result of Section 3: `momentSet P n` contains an open neighborhood of
`factorialTuple n = (1!, ..., n!)`. -/
theorem exists_open_nhd_factorialTuple_subset_momentSet {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    (n : ℕ) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ factorialTuple n ∈ U ∧ U ⊆ momentSet P n := by
  let N : ℕ := n / 2 + 2
  let minor : {p : ℕ // p ≤ N} → (Fin n → ℝ) → ℝ :=
    fun p u ↦ (hankelMatrix (factorialExtSeq u) N).leadingPrincipalMinor p.2
  let U : Set (Fin n → ℝ) := ⋂ p : {p : ℕ // p ≤ N}, minor p ⁻¹' Set.Ioi 0
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun p ↦
    isOpen_Ioi.preimage ((Matrix.continuous_leadingPrincipalMinor p.2).comp
      (continuous_hankelMatrix_factorialExtSeq n N))
  have hfact_eq : hankelMatrix (factorialExtSeq (factorialTuple n)) N =
      hankelMatrix (fun ℓ ↦ (ℓ.factorial : ℝ)) N :=
    hankelMatrix_congr fun ℓ _ ↦ factorialExtSeq_factorialTuple n ℓ
  have hU_mem : factorialTuple n ∈ U := by
    refine Set.mem_iInter.mpr fun p ↦ ?_
    simp only [Set.mem_preimage, Set.mem_Ioi, minor]
    rw [hfact_eq, Matrix.leadingPrincipalMinor_def,
      leadingPrincipalSubmatrix_hankelMatrix _ p.2, det_hankelMatrix_factorial]
    exact Finset.prod_pos fun m _ ↦ sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m.1))
  have hU_sub : U ⊆ momentSet P n := by
    intro u hu
    have hPD : (hankelMatrix (factorialExtSeq u) N).PosDef := by
      rw [(isHermitian_hankelMatrix _ N).posDef_iff_leadingPrincipalMinor_pos]
      intro p hp
      exact Set.mem_iInter.mp hu ⟨p, hp⟩
    rw [mem_momentSet_iff_exists_posSemidef P]
    exact ⟨factorialExtSeq u, factorialExtSeq_zero u,
      fun ℓ h1 hln ↦ factorialExtSeq_of_le u h1 hln, hPD.posSemidef⟩
  exact ⟨U, hU_open, hU_mem, hU_sub⟩

/-- `factorialTuple n` lies in the topological interior of `momentSet P n`. -/
theorem factorialTuple_mem_interior_momentSet {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    (n : ℕ) :
    factorialTuple n ∈ interior (momentSet P n) := by
  obtain ⟨U, hU_open, hU_mem, hU_sub⟩ := exists_open_nhd_factorialTuple_subset_momentSet P n
  exact interior_maximal hU_sub hU_open hU_mem

/-- The moment space `momentSet P n` has nonempty interior on every atomless standard Borel
probability space. -/
theorem interior_momentSet_nonempty {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P] (n : ℕ) :
    (interior (momentSet P n)).Nonempty :=
  ⟨factorialTuple n, factorialTuple_mem_interior_momentSet P n⟩

end FactorialNeighborhood

end Papers.arxiv_2606_29615
