module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Loe, Longxiu Huang, Deanna Needell,
   "A Geometric View of Adaptive Cross Approximation via Exterior Algebra", arXiv:2609.17947,
   https://arxiv.org/abs/2609.17947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17947.WeightedExterior

import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Normalized Pivot Determinant Bounds for Adaptive Cross Approximation

This module establishes universal upper bounds and coordinate-concentration lower bounds on the
determinant of the normalized pivot cross-Gram block `normalizedPivotBlock σ u v I J`.

## Main declarations

- `abs_det_crossGram_le_one`, `abs_det_normalizedPivotBlock_le_one`:
  universal upper bound `|det S̄| ≤ 1` via exterior-algebraic Cauchy--Schwarz and Hadamard--Gram.
- `abs_det_normalizedPivotBlock_eq_one_of_orthonormal`:
  sharpness of `|det S̄| ≤ 1` for mutually `σ`-orthonormal selected frames.
- `denomDiagBound`, `denomOffBound`, `denomMargin`:
  diagonal lower bound `d(μ, ν)`, off-diagonal upper bound `b(μ, ν, r)`, and Gershgorin margin
  `δ = d(μ, ν) - (k - 1) b(μ, ν, r)`.
- `abs_det_crossGram_ge_of_concentration`, `abs_det_normalizedPivotBlock_ge_of_concentration`:
  Gershgorin-disk lower bound `δ^k ≤ |det S̄|` under distinct-coordinate concentration.
- `exists_denom_lower_bound_witness`, `exists_normalizedPivotBlock_lower_bound_witness`:
  concrete non-degenerate witnesses showing joint satisfiability of all concentration hypotheses
  with strictly positive Gershgorin margin.

## Source correspondence

Formalizes Section 2.4 (`sec:denom_det`, including `lem:simple_denom_det_bound` and
`lem:denom_lower_bound`) of `arXiv:2609.17947` under standard Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_17947

open scoped BigOperators ExteriorAlgebra Matrix

public section

section UpperBound

private lemma weightedBladeNorm_ιMulti_le_one {r k : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q)
    (uhat : Fin k → Fin r → ℝ) (hu : ∀ a, weightedNorm σ (uhat a) = 1) :
    weightedBladeNorm σ k (_root_.exteriorPower.ιMulti ℝ k uhat) ≤ 1 := by
  have hsq : weightedBladeNormSq σ k (_root_.exteriorPower.ιMulti ℝ k uhat) ≤ 1 := by
    calc
      weightedBladeNormSq σ k (_root_.exteriorPower.ιMulti ℝ k uhat)
          ≤ ∏ a : Fin k, weightedNormSq σ (uhat a) :=
            weightedBladeNormSq_ιMulti_le_prod hσ uhat
      _ = ∏ _a : Fin k, (1 : ℝ) := by
            refine Finset.prod_congr rfl fun a _ ↦ ?_
            rw [← weightedNorm_sq hσ (uhat a), hu a, one_pow]
      _ = 1 := Finset.prod_const_one
  rw [weightedBladeNorm_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt hsq

/-- Universal upper bound on the determinant of a normalized cross-Gram matrix:
if `∀ q, 0 ≤ σ q` and `‖û_a‖_σ = ‖v̂_b‖_σ = 1`, then `|det [⟨û_a, v̂_b⟩_σ]| ≤ 1`. -/
theorem abs_det_crossGram_le_one {r k : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q)
    (uhat vhat : Fin k → Fin r → ℝ)
    (hu : ∀ a, weightedNorm σ (uhat a) = 1) (hv : ∀ b, weightedNorm σ (vhat b) = 1) :
    |(Matrix.of fun a b ↦ weightedInner σ (uhat a) (vhat b)).det| ≤ 1 := by
  rw [← weightedBladeInner_ιMulti_eq_det]
  calc
    |weightedBladeInner σ k
        (_root_.exteriorPower.ιMulti ℝ k uhat) (_root_.exteriorPower.ιMulti ℝ k vhat)|
        ≤ weightedBladeNorm σ k (_root_.exteriorPower.ιMulti ℝ k uhat) *
          weightedBladeNorm σ k (_root_.exteriorPower.ιMulti ℝ k vhat) :=
          abs_weightedBladeInner_le hσ k _ _
    _ ≤ 1 * 1 :=
          mul_le_mul (weightedBladeNorm_ιMulti_le_one hσ uhat hu)
            (weightedBladeNorm_ιMulti_le_one hσ vhat hv)
            (weightedBladeNorm_nonneg σ k _) zero_le_one
    _ = 1 := one_mul 1

/-- Universal upper bound on the normalized pivot determinant:
for every normalized pivot block `S̄`, `|det S̄| ≤ 1`. -/
theorem abs_det_normalizedPivotBlock_le_one {n m r k : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m)
    (huI : ∀ a, weightedNorm σ (u (I a)) ≠ 0) (hvJ : ∀ b, weightedNorm σ (v (J b)) ≠ 0) :
    |(normalizedPivotBlock σ u v I J).det| ≤ 1 := by
  rw [normalizedPivotBlock_def]
  exact abs_det_crossGram_le_one hσ
    (fun a ↦ normalizedVec σ (u (I a))) (fun b ↦ normalizedVec σ (v (J b)))
    (fun a ↦ weightedNorm_normalizedVec σ (huI a))
    (fun b ↦ weightedNorm_normalizedVec σ (hvJ b))

/-- Sharpness of the upper bound `|det S̄| ≤ 1`: when the normalized selected rows and columns
are mutually `σ`-orthonormal (`cos ∠_σ(u_{i_a}, v_{j_b}) = δ_{ab}`), `|det S̄| = 1`. -/
theorem abs_det_normalizedPivotBlock_eq_one_of_orthonormal {n m r k : ℕ} (σ : Fin r → ℝ)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m)
    (horth : ∀ a b : Fin k, weightedCos σ (u (I a)) (v (J b)) = if a = b then 1 else 0) :
    |(normalizedPivotBlock σ u v I J).det| = 1 := by
  have hmat : normalizedPivotBlock σ u v I J = 1 := by
    ext a b
    simp [normalizedPivotBlock_apply, horth, Matrix.one_apply]
  rw [hmat, Matrix.det_one, abs_one]

end UpperBound

section ConcentrationLowerBound

/-- Diagonal lower bound `d(μ, ν) = √(μν) - √((1 - μ)(1 - ν))` for concentrated unit vectors. -/
@[expose] noncomputable def denomDiagBound (μ ν : ℝ) : ℝ :=
  Real.sqrt (μ * ν) - Real.sqrt ((1 - μ) * (1 - ν))

/-- Definitional expansion of `denomDiagBound`. -/
theorem denomDiagBound_def (μ ν : ℝ) :
    denomDiagBound μ ν = Real.sqrt (μ * ν) - Real.sqrt ((1 - μ) * (1 - ν)) := rfl

/-- Off-diagonal entry bound `b(μ, ν, r)` for unit vectors concentrated on distinct
coordinates in `ℝ^r`. -/
@[expose] noncomputable def denomOffBound (μ ν : ℝ) (r : ℕ) : ℝ :=
  Real.sqrt ((1 - ν) / ((r : ℝ) - 1)) + Real.sqrt ((1 - μ) / ((r : ℝ) - 1)) +
    (((r : ℝ) - 2) / ((r : ℝ) - 1)) * Real.sqrt ((1 - μ) * (1 - ν))

/-- Definitional expansion of `denomOffBound`. -/
theorem denomOffBound_def (μ ν : ℝ) (r : ℕ) :
    denomOffBound μ ν r =
      Real.sqrt ((1 - ν) / ((r : ℝ) - 1)) + Real.sqrt ((1 - μ) / ((r : ℝ) - 1)) +
        (((r : ℝ) - 2) / ((r : ℝ) - 1)) * Real.sqrt ((1 - μ) * (1 - ν)) := rfl

/-- Gershgorin dominance margin `δ = d(μ, ν) - (k - 1) b(μ, ν, r)`. -/
@[expose] noncomputable def denomMargin (μ ν : ℝ) (r k : ℕ) : ℝ :=
  denomDiagBound μ ν - ((k : ℝ) - 1) * denomOffBound μ ν r

/-- Definitional expansion of `denomMargin`. -/
theorem denomMargin_def (μ ν : ℝ) (r k : ℕ) :
    denomMargin μ ν r k = denomDiagBound μ ν - ((k : ℝ) - 1) * denomOffBound μ ν r := rfl

private lemma sum_sq_weighted_coord_eq_one {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q)
    {uhat : Fin r → ℝ} (hu : weightedNorm σ uhat = 1) :
    (∑ q : Fin r, (Real.sqrt (σ q) * uhat q) ^ 2) = 1 := by
  have h1 : (∑ q : Fin r, (Real.sqrt (σ q) * uhat q) ^ 2) = weightedNormSq σ uhat := by
    rw [weightedNormSq_eq_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hσ q)]
  rw [h1, ← weightedNorm_sq hσ uhat, hu, one_pow]

private lemma weightedInner_eq_sum_weighted_coord {r : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) (uhat vhat : Fin r → ℝ) :
    weightedInner σ uhat vhat =
      ∑ q : Fin r, (Real.sqrt (σ q) * uhat q) * (Real.sqrt (σ q) * vhat q) := by
  rw [weightedInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  calc
    σ q * uhat q * vhat q = (Real.sqrt (σ q) * Real.sqrt (σ q)) * uhat q * vhat q := by
      rw [Real.mul_self_sqrt (hσ q)]
    _ = (Real.sqrt (σ q) * uhat q) * (Real.sqrt (σ q) * vhat q) := by ring

private lemma abs_weightedInner_self_ge_denomDiagBound {r : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) {uhat vhat : Fin r → ℝ}
    (hu : weightedNorm σ uhat = 1) (hv : weightedNorm σ vhat = 1)
    {μ ν : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (q₀ : Fin r) (huq : μ ≤ σ q₀ * uhat q₀ ^ 2) (hvq : ν ≤ σ q₀ * vhat q₀ ^ 2) :
    denomDiagBound μ ν ≤ |weightedInner σ uhat vhat| := by
  let x : Fin r → ℝ := fun q ↦ Real.sqrt (σ q) * uhat q
  let y : Fin r → ℝ := fun q ↦ Real.sqrt (σ q) * vhat q
  have hx_sum : (∑ q : Fin r, x q ^ 2) = 1 := sum_sq_weighted_coord_eq_one hσ hu
  have hy_sum : (∑ q : Fin r, y q ^ 2) = 1 := sum_sq_weighted_coord_eq_one hσ hv
  have hxq₀ : μ ≤ x q₀ ^ 2 := by
    dsimp [x]
    rwa [mul_pow, Real.sq_sqrt (hσ q₀)]
  have hyq₀ : ν ≤ y q₀ ^ 2 := by
    dsimp [y]
    rwa [mul_pow, Real.sq_sqrt (hσ q₀)]
  have hx_erase : (∑ q ∈ Finset.univ.erase q₀, x q ^ 2) ≤ 1 - μ := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun q ↦ x q ^ 2) (Finset.mem_univ q₀)
    linarith
  have hy_erase : (∑ q ∈ Finset.univ.erase q₀, y q ^ 2) ≤ 1 - ν := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun q ↦ y q ^ 2) (Finset.mem_univ q₀)
    linarith
  have hx_erase_nn : 0 ≤ ∑ q ∈ Finset.univ.erase q₀, x q ^ 2 :=
    Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have hy_erase_nn : 0 ≤ ∑ q ∈ Finset.univ.erase q₀, y q ^ 2 :=
    Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have hdiag_lb : Real.sqrt (μ * ν) ≤ |x q₀ * y q₀| := by
    have hmul : μ * ν ≤ (x q₀ * y q₀) ^ 2 := by
      calc
        μ * ν ≤ x q₀ ^ 2 * y q₀ ^ 2 := mul_le_mul hxq₀ hyq₀ hν.1 (sq_nonneg _)
        _ = (x q₀ * y q₀) ^ 2 := by ring
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hmul
  have hoff_ub : |∑ q ∈ Finset.univ.erase q₀, x q * y q| ≤ Real.sqrt ((1 - μ) * (1 - ν)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase q₀) x y
    have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
    have hsq_le : (∑ q ∈ Finset.univ.erase q₀, x q * y q) ^ 2 ≤ (1 - μ) * (1 - ν) :=
      hcs.trans (mul_le_mul hx_erase hy_erase hy_erase_nn (sub_nonneg.mpr hμ.2))
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have hinner : weightedInner σ uhat vhat =
      x q₀ * y q₀ + ∑ q ∈ Finset.univ.erase q₀, x q * y q := by
    rw [weightedInner_eq_sum_weighted_coord hσ]
    exact (Finset.add_sum_erase Finset.univ (fun q ↦ x q * y q) (Finset.mem_univ q₀)).symm
  have hrev : |x q₀ * y q₀| - |∑ q ∈ Finset.univ.erase q₀, x q * y q| ≤
      |x q₀ * y q₀ + ∑ q ∈ Finset.univ.erase q₀, x q * y q| := by
    have hsub := abs_add_le
      (x q₀ * y q₀ + ∑ q ∈ Finset.univ.erase q₀, x q * y q)
      (-∑ q ∈ Finset.univ.erase q₀, x q * y q)
    rw [add_neg_cancel_right, abs_neg] at hsub
    linarith
  rw [denomDiagBound_def, hinner]
  linarith

private lemma abs_weightedInner_off_le_denomOffBound {r : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) {uhat vhat : Fin r → ℝ}
    (hu : weightedNorm σ uhat = 1) (hv : weightedNorm σ vhat = 1)
    {μ ν : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    {qa qb : Fin r} (hqab : qa ≠ qb)
    (hu_off : ∀ q, q ≠ qa → σ q * uhat q ^ 2 ≤ (1 - μ) / ((r : ℝ) - 1))
    (hv_off : ∀ q, q ≠ qb → σ q * vhat q ^ 2 ≤ (1 - ν) / ((r : ℝ) - 1)) :
    |weightedInner σ uhat vhat| ≤ denomOffBound μ ν r := by
  have hr_gt_one : 1 < r := by
    simpa using Fintype.one_lt_card_iff.mpr ⟨qa, qb, hqab⟩
  have hr2 : 2 ≤ r := hr_gt_one
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have h2r : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr2
    linarith
  let x : Fin r → ℝ := fun q ↦ Real.sqrt (σ q) * uhat q
  let y : Fin r → ℝ := fun q ↦ Real.sqrt (σ q) * vhat q
  have hx_sum : (∑ q : Fin r, x q ^ 2) = 1 := sum_sq_weighted_coord_eq_one hσ hu
  have hy_sum : (∑ q : Fin r, y q ^ 2) = 1 := sum_sq_weighted_coord_eq_one hσ hv
  have hx_le_one : ∀ q : Fin r, |x q| ≤ 1 := fun q ↦ by
    have hq_le : x q ^ 2 ≤ 1 := by
      rw [← hx_sum]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ q)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq_le
  have hy_le_one : ∀ q : Fin r, |y q| ≤ 1 := fun q ↦ by
    have hq_le : y q ^ 2 ≤ 1 := by
      rw [← hy_sum]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i)) (Finset.mem_univ q)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq_le
  have hx_off : ∀ q : Fin r, q ≠ qa → |x q| ≤ Real.sqrt ((1 - μ) / ((r : ℝ) - 1)) := by
    intro q hq
    have hsq : x q ^ 2 ≤ (1 - μ) / ((r : ℝ) - 1) := by
      dsimp [x]
      rw [mul_pow, Real.sq_sqrt (hσ q)]
      exact hu_off q hq
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hy_off : ∀ q : Fin r, q ≠ qb → |y q| ≤ Real.sqrt ((1 - ν) / ((r : ℝ) - 1)) := by
    intro q hq
    have hsq : y q ^ 2 ≤ (1 - ν) / ((r : ℝ) - 1) := by
      dsimp [y]
      rw [mul_pow, Real.sq_sqrt (hσ q)]
      exact hv_off q hq
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hterm_qa : |x qa| * |y qa| ≤ Real.sqrt ((1 - ν) / ((r : ℝ) - 1)) := by
    calc
      |x qa| * |y qa| ≤ 1 * Real.sqrt ((1 - ν) / ((r : ℝ) - 1)) :=
        mul_le_mul (hx_le_one qa) (hy_off qa hqab) (abs_nonneg _) zero_le_one
      _ = Real.sqrt ((1 - ν) / ((r : ℝ) - 1)) := one_mul _
  have hterm_qb : |x qb| * |y qb| ≤ Real.sqrt ((1 - μ) / ((r : ℝ) - 1)) := by
    calc
      |x qb| * |y qb| ≤ Real.sqrt ((1 - μ) / ((r : ℝ) - 1)) * 1 :=
        mul_le_mul (hx_off qb hqab.symm) (hy_le_one qb) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((1 - μ) / ((r : ℝ) - 1)) := mul_one _
  let S_rest : Finset (Fin r) := (Finset.univ.erase qa).erase qb
  have hqb_mem : qb ∈ Finset.univ.erase qa :=
    Finset.mem_erase.mpr ⟨hqab.symm, Finset.mem_univ qb⟩
  have hterm_rest : ∀ q ∈ S_rest,
      |x q| * |y q| ≤ ((r : ℝ) - 1)⁻¹ * Real.sqrt ((1 - μ) * (1 - ν)) := by
    intro q hq
    have hq_ne_b : q ≠ qb := Finset.ne_of_mem_erase hq
    have hq_ne_a : q ≠ qa := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
    have hxq_sq : x q ^ 2 ≤ (1 - μ) / ((r : ℝ) - 1) := by
      dsimp [x]
      rw [mul_pow, Real.sq_sqrt (hσ q)]
      exact hu_off q hq_ne_a
    have hyq_sq : y q ^ 2 ≤ (1 - ν) / ((r : ℝ) - 1) := by
      dsimp [y]
      rw [mul_pow, Real.sq_sqrt (hσ q)]
      exact hv_off q hq_ne_b
    have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
    have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
    have hrhs_nn : 0 ≤ ((r : ℝ) - 1)⁻¹ * Real.sqrt ((1 - μ) * (1 - ν)) :=
      mul_nonneg (inv_nonneg.mpr hr1_pos.le) (Real.sqrt_nonneg _)
    have hsq_le : (|x q| * |y q|) ^ 2 ≤
        (((r : ℝ) - 1)⁻¹ * Real.sqrt ((1 - μ) * (1 - ν))) ^ 2 := by
      calc
        (|x q| * |y q|) ^ 2 = x q ^ 2 * y q ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
        _ ≤ ((1 - μ) / ((r : ℝ) - 1)) * ((1 - ν) / ((r : ℝ) - 1)) :=
          mul_le_mul hxq_sq hyq_sq (sq_nonneg _) (div_nonneg h1μ hr1_pos.le)
        _ = ((r : ℝ) - 1)⁻¹ ^ 2 * ((1 - μ) * (1 - ν)) := by ring
        _ = ((r : ℝ) - 1)⁻¹ ^ 2 * Real.sqrt ((1 - μ) * (1 - ν)) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg h1μ h1ν)]
        _ = (((r : ℝ) - 1)⁻¹ * Real.sqrt ((1 - μ) * (1 - ν))) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le hrhs_nn
  have hsum_rest : (∑ q ∈ S_rest, |x q| * |y q|) ≤
      (((r : ℝ) - 2) / ((r : ℝ) - 1)) * Real.sqrt ((1 - μ) * (1 - ν)) := by
    have hcard : S_rest.card = r - 2 := by
      rw [Finset.card_erase_of_mem hqb_mem, Finset.card_erase_of_mem (Finset.mem_univ qa),
        Finset.card_fin]
      omega
    have hcard_cast : (S_rest.card : ℝ) = (r : ℝ) - 2 := by
      rw [hcard, Nat.cast_sub hr2, Nat.cast_ofNat]
    calc
      (∑ q ∈ S_rest, |x q| * |y q|)
          ≤ ∑ _q ∈ S_rest, ((r : ℝ) - 1)⁻¹ * Real.sqrt ((1 - μ) * (1 - ν)) :=
            Finset.sum_le_sum hterm_rest
      _ = (S_rest.card : ℝ) * (((r : ℝ) - 1)⁻¹ * Real.sqrt ((1 - μ) * (1 - ν))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((r : ℝ) - 2) / ((r : ℝ) - 1)) * Real.sqrt ((1 - μ) * (1 - ν)) := by
            rw [hcard_cast]
            ring
  have hsplit1 : (∑ q : Fin r, |x q| * |y q|) =
      |x qa| * |y qa| + ∑ q ∈ Finset.univ.erase qa, |x q| * |y q| :=
    (Finset.add_sum_erase Finset.univ (fun q ↦ |x q| * |y q|) (Finset.mem_univ qa)).symm
  have hsplit2 : (∑ q ∈ Finset.univ.erase qa, |x q| * |y q|) =
      |x qb| * |y qb| + ∑ q ∈ S_rest, |x q| * |y q| :=
    (Finset.add_sum_erase (Finset.univ.erase qa) (fun q ↦ |x q| * |y q|) hqb_mem).symm
  calc
    |weightedInner σ uhat vhat|
        = |∑ q : Fin r, x q * y q| := by rw [weightedInner_eq_sum_weighted_coord hσ]
    _ ≤ ∑ q : Fin r, |x q * y q| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q : Fin r, |x q| * |y q| := Finset.sum_congr rfl fun q _ ↦ abs_mul (x q) (y q)
    _ = |x qa| * |y qa| + (|x qb| * |y qb| + ∑ q ∈ S_rest, |x q| * |y q|) := by
          rw [hsplit1, hsplit2]
    _ ≤ Real.sqrt ((1 - ν) / ((r : ℝ) - 1)) +
          (Real.sqrt ((1 - μ) / ((r : ℝ) - 1)) +
            (((r : ℝ) - 2) / ((r : ℝ) - 1)) * Real.sqrt ((1 - μ) * (1 - ν))) := by
          linarith
    _ = denomOffBound μ ν r := by rw [denomOffBound_def]; ring

private lemma hasEigenvalue_of_mem_charpoly_roots {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] (A : Matrix n n K) {μ : K} (hμ : μ ∈ A.charpoly.roots) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  have hroot : Polynomial.IsRoot A.charpoly μ :=
    (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hμ
  have hdet : (Matrix.scalar n μ - A).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hroot
  obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAx : A *ᵥ x = μ • x := by
    have hsub : (Matrix.scalar n μ - A) *ᵥ x = μ • x - A *ᵥ x := by
      ext i
      simp [Matrix.sub_mulVec]
    rw [hsub, sub_eq_zero] at hx0
    exact hx0.symm
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hAx), hx_ne⟩

private lemma pow_card_le_norm_prod {s : Multiset ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmem : ∀ z ∈ s, δ ≤ ‖z‖) : δ ^ s.card ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons, norm_mul]
    exact mul_le_mul (hmem a (Multiset.mem_cons_self a t))
      (ih fun z hz ↦ hmem z (Multiset.mem_cons_of_mem hz))
      (pow_nonneg hδ _) (norm_nonneg a)

/-- Concentration lower bound on the normalized cross-Gram determinant:
if `‖û_a‖_σ = ‖v̂_a‖_σ = 1`, `û_a` and `v̂_a` concentrate with weights `≥ μ` and `≥ ν` on
injective coordinates `q_a` and have off-peak weights `≤ (1 - μ)/(r - 1)` and `≤ (1 - ν)/(r - 1)`,
and `δ = denomMargin μ ν r k > 0`, then `|det S̄| ≥ δ^k`. -/
theorem abs_det_crossGram_ge_of_concentration {r k : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) (uhat vhat : Fin k → Fin r → ℝ)
    (hu : ∀ a, weightedNorm σ (uhat a) = 1) (hv : ∀ a, weightedNorm σ (vhat a) = 1)
    (μ ν : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (q_idx : Fin k → Fin r) (hq : Function.Injective q_idx)
    (hu_diag : ∀ a, μ ≤ σ (q_idx a) * uhat a (q_idx a) ^ 2)
    (hv_diag : ∀ a, ν ≤ σ (q_idx a) * vhat a (q_idx a) ^ 2)
    (hu_off : ∀ a q, q ≠ q_idx a → σ q * uhat a q ^ 2 ≤ (1 - μ) / ((r : ℝ) - 1))
    (hv_off : ∀ a q, q ≠ q_idx a → σ q * vhat a q ^ 2 ≤ (1 - ν) / ((r : ℝ) - 1))
    (hδ : 0 < denomMargin μ ν r k) :
    denomMargin μ ν r k ^ k ≤ |(Matrix.of fun a b ↦ weightedInner σ (uhat a) (vhat b)).det| := by
  let Sbar : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun a b ↦ weightedInner σ (uhat a) (vhat b)
  change denomMargin μ ν r k ^ k ≤ |Sbar.det|
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · let d : Fin k → ℝ := fun a ↦ if 0 ≤ Sbar a a then 1 else -1
    let B : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal d * Sbar
    have hd_abs : ∀ a : Fin k, |d a| = 1 := fun a ↦ by
      dsimp [d]
      split_ifs <;> norm_num
    have hdet_eq : |B.det| = |Sbar.det| := by
      have hD_abs : |(Matrix.diagonal d).det| = 1 := by
        rw [Matrix.det_diagonal, Finset.abs_prod]
        simp [hd_abs]
      rw [Matrix.det_mul, abs_mul, hD_abs, one_mul]
    have hB_diag : ∀ a : Fin k, B a a = |Sbar a a| := fun a ↦ by
      dsimp [B]
      rw [Matrix.diagonal_mul]
      dsimp [d]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hB_abs : ∀ a b : Fin k, |B a b| = |Sbar a b| := fun a b ↦ by
      dsimp [B]
      rw [Matrix.diagonal_mul, abs_mul, hd_abs a, one_mul]
    have hdiag_ge : ∀ a : Fin k, denomDiagBound μ ν ≤ B a a := fun a ↦ by
      rw [hB_diag a]
      exact abs_weightedInner_self_ge_denomDiagBound hσ (hu a) (hv a) hμ hν
        (q_idx a) (hu_diag a) (hv_diag a)
    have hoff_row : ∀ a : Fin k,
        (∑ b ∈ Finset.univ.erase a, |B a b|) ≤ ((k : ℝ) - 1) * denomOffBound μ ν r := by
      intro a
      have hterm : ∀ b ∈ Finset.univ.erase a, |B a b| ≤ denomOffBound μ ν r := fun b hb ↦ by
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        rw [hB_abs a b]
        exact abs_weightedInner_off_le_denomOffBound hσ (hu a) (hv b) hμ hν
          (hq.ne hab) (hu_off a) (hv_off b)
      have hcard : (Finset.univ.erase a : Finset (Fin k)).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
      have hcard_cast : ((Finset.univ.erase a : Finset (Fin k)).card : ℝ) = (k : ℝ) - 1 := by
        rw [hcard, Nat.cast_sub hk_pos, Nat.cast_one]
      calc
        (∑ b ∈ Finset.univ.erase a, |B a b|)
            ≤ ∑ _b ∈ Finset.univ.erase a, denomOffBound μ ν r := Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase a : Finset (Fin k)).card : ℝ) * denomOffBound μ ν r := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((k : ℝ) - 1) * denomOffBound μ ν r := by rw [hcard_cast]
    let BC : Matrix (Fin k) (Fin k) ℂ := B.map Complex.ofRealHom
    have hBC_off : ∀ a : Fin k,
        BC.offDiagRowSum a ≤ ((k : ℝ) - 1) * denomOffBound μ ν r := by
      intro a
      rw [Matrix.offDiagRowSum_def]
      have hsum_eq : (∑ b ∈ Finset.univ.erase a, ‖BC a b‖) =
          ∑ b ∈ Finset.univ.erase a, |B a b| := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [BC, Complex.norm_real]
      rw [hsum_eq]
      exact hoff_row a
    have hB_diag_nonneg : ∀ a : Fin k, 0 ≤ B a a := fun a ↦ by
      have h1 : 0 ≤ BC.offDiagRowSum a := BC.offDiagRowSum_nonneg a
      have h2 := hBC_off a
      have h3 := hdiag_ge a
      rw [denomMargin_def] at hδ
      linarith
    have hroot_lb : ∀ z ∈ BC.charpoly.roots, denomMargin μ ν r k ≤ ‖z‖ := by
      intro z hz
      obtain ⟨a, ha⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue
        (hasEigenvalue_of_mem_charpoly_roots BC hz)
      rw [Matrix.mem_gershgorinRowDisk_iff] at ha
      have htri : ‖BC a a‖ - ‖z‖ ≤ ‖z - BC a a‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (BC a a) z
      have hBC_diag : ‖BC a a‖ = B a a := by
        simp [BC, Complex.norm_real, abs_of_nonneg (hB_diag_nonneg a)]
      have h1 := hdiag_ge a
      have h2 := hBC_off a
      rw [denomMargin_def]
      linarith
    have hroots_card : BC.charpoly.roots.card = k := by
      rw [← (IsAlgClosed.splits BC.charpoly).natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hdet_BC : |B.det| = ‖BC.det‖ := by
      have hmap : BC.det = (B.det : ℂ) := by
        simpa [BC] using (RingHom.map_det Complex.ofRealHom B).symm
      rw [hmap, Complex.norm_real, Real.norm_eq_abs]
    calc
      denomMargin μ ν r k ^ k
          = denomMargin μ ν r k ^ BC.charpoly.roots.card := by rw [hroots_card]
      _ ≤ ‖BC.charpoly.roots.prod‖ := pow_card_le_norm_prod hδ.le hroot_lb
      _ = |Sbar.det| := by
          rw [← Matrix.det_eq_prod_roots_charpoly BC, ← hdet_BC, hdet_eq]

/-- Concentration lower bound directly for the normalized pivot block `normalizedPivotBlock`:
under distinct-coordinate concentration of the normalized selected rows `û_{i_a}` and columns
`v̂_{j_a}` with positive Gershgorin margin `δ = denomMargin μ ν r k`,
`|det (normalizedPivotBlock σ u v I J)| ≥ δ^k`. -/
theorem abs_det_normalizedPivotBlock_ge_of_concentration {n m r k : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m)
    (huI : ∀ a, weightedNorm σ (u (I a)) ≠ 0)
    (hvJ : ∀ b, weightedNorm σ (v (J b)) ≠ 0)
    (μ ν : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (q_idx : Fin k → Fin r) (hq : Function.Injective q_idx)
    (hu_diag : ∀ a, μ ≤ σ (q_idx a) * normalizedVec σ (u (I a)) (q_idx a) ^ 2)
    (hv_diag : ∀ a, ν ≤ σ (q_idx a) * normalizedVec σ (v (J a)) (q_idx a) ^ 2)
    (hu_off : ∀ a q, q ≠ q_idx a →
      σ q * normalizedVec σ (u (I a)) q ^ 2 ≤ (1 - μ) / ((r : ℝ) - 1))
    (hv_off : ∀ a q, q ≠ q_idx a →
      σ q * normalizedVec σ (v (J a)) q ^ 2 ≤ (1 - ν) / ((r : ℝ) - 1))
    (hδ : 0 < denomMargin μ ν r k) :
    denomMargin μ ν r k ^ k ≤ |(normalizedPivotBlock σ u v I J).det| := by
  rw [normalizedPivotBlock_def]
  exact abs_det_crossGram_ge_of_concentration hσ
    (fun a ↦ normalizedVec σ (u (I a))) (fun b ↦ normalizedVec σ (v (J b)))
    (fun a ↦ weightedNorm_normalizedVec σ (huI a))
    (fun b ↦ weightedNorm_normalizedVec σ (hvJ b))
    μ ν hμ hν q_idx hq hu_diag hv_diag hu_off hv_off hδ

/-- Concrete non-vacuity witness showing that all hypotheses of
`abs_det_crossGram_ge_of_concentration` are jointly satisfiable on a non-degenerate `2 × 2`
pivot configuration in `ℝ^4` with `0 < denomMargin μ ν r k`. -/
theorem exists_denom_lower_bound_witness :
    ∃ (r k : ℕ) (σ : Fin r → ℝ) (uhat vhat : Fin k → Fin r → ℝ) (μ ν : ℝ)
      (q_idx : Fin k → Fin r),
      2 ≤ k ∧
      (∀ q, 0 ≤ σ q) ∧
      (∀ a, weightedNorm σ (uhat a) = 1) ∧
      (∀ a, weightedNorm σ (vhat a) = 1) ∧
      μ ∈ Set.Icc (0 : ℝ) 1 ∧
      ν ∈ Set.Icc (0 : ℝ) 1 ∧
      Function.Injective q_idx ∧
      (∀ a, μ ≤ σ (q_idx a) * uhat a (q_idx a) ^ 2) ∧
      (∀ a, ν ≤ σ (q_idx a) * vhat a (q_idx a) ^ 2) ∧
      (∀ a q, q ≠ q_idx a → σ q * uhat a q ^ 2 ≤ (1 - μ) / ((r : ℝ) - 1)) ∧
      (∀ a q, q ≠ q_idx a → σ q * vhat a q ^ 2 ≤ (1 - ν) / ((r : ℝ) - 1)) ∧
      0 < denomMargin μ ν r k := by
  let c : ℝ := Real.sqrt (22 / 25)
  have hc_sq : c ^ 2 = 22 / 25 := Real.sq_sqrt (by norm_num)
  let σ : Fin 4 → ℝ := fun _ ↦ 1
  let uhat : Fin 2 → Fin 4 → ℝ := ![
    ![c, 1 / 5, 1 / 5, 1 / 5],
    ![1 / 5, c, 1 / 5, 1 / 5]
  ]
  let q_idx : Fin 2 → Fin 4 := Fin.castLE (by decide)
  have hnorm : ∀ a : Fin 2, weightedNorm σ (uhat a) = 1 := by
    rw [Fin.forall_fin_two]
    constructor <;>
    · rw [weightedNorm_def, weightedNormSq_eq_sum, Fin.sum_univ_four]
      dsimp [σ, uhat]
      rw [hc_sq]
      norm_num
  have hdiag : ∀ a : Fin 2, (22 : ℝ) / 25 ≤ σ (q_idx a) * uhat a (q_idx a) ^ 2 := by
    rw [Fin.forall_fin_two]
    constructor <;>
    · dsimp [σ, uhat, q_idx]
      rw [hc_sq]
      norm_num
  have hoff : ∀ (a : Fin 2) (q : Fin 4), q ≠ q_idx a →
      σ q * uhat a q ^ 2 ≤ (1 - (22 : ℝ) / 25) / ((4 : ℕ) - 1) := by
    rw [Fin.forall_fin_two]
    constructor <;>
    · simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hq <;> simp [σ, uhat, q_idx] at hq ⊢ <;> norm_num
  have hmargin : 0 < denomMargin (22 / 25) (22 / 25) 4 2 := by
    rw [denomMargin_def, denomDiagBound_def, denomOffBound_def]
    have h1 : Real.sqrt (((22 : ℝ) / 25) * (22 / 25)) = 22 / 25 :=
      Real.sqrt_mul_self (by norm_num)
    have h2 : Real.sqrt ((1 - (22 : ℝ) / 25) * (1 - 22 / 25)) = 3 / 25 := by
      have heq : (1 - (22 : ℝ) / 25) * (1 - 22 / 25) = (3 / 25) * (3 / 25) := by norm_num
      rw [heq, Real.sqrt_mul_self (by norm_num)]
    have h3 : Real.sqrt ((1 - (22 : ℝ) / 25) / ((4 : ℕ) - 1)) = 1 / 5 := by
      have heq : (1 - (22 : ℝ) / 25) / ((4 : ℕ) - 1) = (1 / 5) * (1 / 5) := by norm_num
      rw [heq, Real.sqrt_mul_self (by norm_num)]
    rw [h1, h2, h3]
    norm_num
  exact ⟨4, 2, σ, uhat, uhat, 22 / 25, 22 / 25, q_idx, le_rfl, fun _ ↦ zero_le_one,
    hnorm, hnorm, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    Fin.castLE_injective _, hdiag, hdiag, hoff, hoff, hmargin⟩

/-- Concrete non-vacuity witness for `abs_det_normalizedPivotBlock_ge_of_concentration` on a
non-degenerate `2 × 2` pivot block in `ℝ^4`. -/
theorem exists_normalizedPivotBlock_lower_bound_witness :
    ∃ (n m r k : ℕ) (σ : Fin r → ℝ) (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
      (I : Fin k → Fin n) (J : Fin k → Fin m) (μ ν : ℝ) (q_idx : Fin k → Fin r),
      2 ≤ k ∧
      (∀ q, 0 ≤ σ q) ∧
      (∀ a, weightedNorm σ (u (I a)) ≠ 0) ∧
      (∀ b, weightedNorm σ (v (J b)) ≠ 0) ∧
      μ ∈ Set.Icc (0 : ℝ) 1 ∧
      ν ∈ Set.Icc (0 : ℝ) 1 ∧
      Function.Injective q_idx ∧
      (∀ a, μ ≤ σ (q_idx a) * normalizedVec σ (u (I a)) (q_idx a) ^ 2) ∧
      (∀ a, ν ≤ σ (q_idx a) * normalizedVec σ (v (J a)) (q_idx a) ^ 2) ∧
      (∀ a q, q ≠ q_idx a →
        σ q * normalizedVec σ (u (I a)) q ^ 2 ≤ (1 - μ) / ((r : ℝ) - 1)) ∧
      (∀ a q, q ≠ q_idx a →
        σ q * normalizedVec σ (v (J a)) q ^ 2 ≤ (1 - ν) / ((r : ℝ) - 1)) ∧
      0 < denomMargin μ ν r k := by
  obtain ⟨r, k, σ, uhat, vhat, μ, ν, q_idx, hk, hσ, hu, hv, hμ, hν, hq,
    hu_diag, hv_diag, hu_off, hv_off, hmargin⟩ := exists_denom_lower_bound_witness
  have hu_ne : ∀ a : Fin k, weightedNorm σ (uhat a) ≠ 0 := fun a ↦ by
    rw [hu a]
    exact one_ne_zero
  have hv_ne : ∀ b : Fin k, weightedNorm σ (vhat b) ≠ 0 := fun b ↦ by
    rw [hv b]
    exact one_ne_zero
  have hu_norm_eq : ∀ a : Fin k, normalizedVec σ (uhat a) = uhat a := fun a ↦ by
    rw [normalizedVec_def, hu a, inv_one, one_smul]
  have hv_norm_eq : ∀ b : Fin k, normalizedVec σ (vhat b) = vhat b := fun b ↦ by
    rw [normalizedVec_def, hv b, inv_one, one_smul]
  refine ⟨k, k, r, k, σ, uhat, vhat, id, id, μ, ν, q_idx, hk, hσ, hu_ne, hv_ne,
    hμ, hν, hq, ?_, ?_, ?_, ?_, hmargin⟩
  · intro a; simpa [hu_norm_eq a] using hu_diag a
  · intro a; simpa [hv_norm_eq a] using hv_diag a
  · intro a q hqa; simpa [hu_norm_eq a] using hu_off a q hqa
  · intro a q hqa; simpa [hv_norm_eq a] using hv_off a q hqa

end ConcentrationLowerBound

end

end Papers.arxiv_2609_17947
