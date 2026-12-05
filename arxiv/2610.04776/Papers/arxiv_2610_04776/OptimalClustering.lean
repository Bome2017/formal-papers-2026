module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Li, Raviraj Adve, Israfil Bahceci,
   Yahia Ahmed, "Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO
   Networks", arXiv:2610.04776 (v1), https://arxiv.org/abs/2610.04776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2610_04776.SystemModel

import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Optimal Deterministic-Equivalent Clustering and Section 5 Benchmarks

This module formalizes Section 4, Appendix B, and the Section 5 benchmark definitions and
structural optimality guarantees from Li, Adve, Bahceci, and Ahmed (`arXiv:2610.04776v1`):

* AWGN and spatially uncorrelated specialization of `siqnrDE` to the quadratic-over-linear
  clustering objective `deSiqnrObjective` with coefficients `clusterCoeffA` and `clusterCoeffB`
  (Section 4, Eqs. (532)–(541)).
* Box-constrained quadratic-over-linear ratio maximization `boxQuadRatio`, ratio sorting
  `ratioSortingPerm`, prefix sums `prefixA`/`prefixB`, greedy filling lower bound, window
  convexity, and global optimality of prefix threshold selection `optimalPrefixIndex` (Theorem 1,
  Appendix B, Eqs. (559)–(584), (776)–(824)).
* Convexity `convexOn_boxQuadRatio` on the nonnegative orthant, unit-cube extreme points
  `extremePoints_unitCube`, and global optimality for both the continuous relaxation `(P2)` and
  binary problem `(P1)` (`optimalClustering_global_P2`, `optimalClustering_global_P1`).
* Section 5 clustering benchmarks (`betaFixedCluster`, `localDECluster`, `localInstCluster`,
  `instOptimalCluster`, `optimalDECluster`), structural dominance theorems, rate guarantees, and
  a concrete 3-AP, 2-UE witness where Theorem 1 selects a strict nontrivial cluster.

## Main declarations

* `Papers.arxiv_2610_04776.clusterCoeffA`, `Papers.arxiv_2610_04776.clusterCoeffB`,
  `Papers.arxiv_2610_04776.deSiqnrObjective`,
  `Papers.arxiv_2610_04776.siqnrDE_awgn_uncorrelated_eq`: Section 4 DE reduction.
* `Papers.arxiv_2610_04776.boxQuadRatio`, `Papers.arxiv_2610_04776.ratioSortingPerm`,
  `Papers.arxiv_2610_04776.optimalPrefixIndex`,
  `Papers.arxiv_2610_04776.theorem1_boxQuadRatio_global_opt`: Theorem 1 and Appendix B.
* `Papers.arxiv_2610_04776.convexOn_boxQuadRatio`,
  `Papers.arxiv_2610_04776.extremePoints_unitCube`,
  `Papers.arxiv_2610_04776.optimalCluster`,
  `Papers.arxiv_2610_04776.optimalClustering_global_P2`,
  `Papers.arxiv_2610_04776.optimalClustering_global_P1`: `(P2)` and `(P1)` optimality.
* `Papers.arxiv_2610_04776.betaFixedCluster`, `Papers.arxiv_2610_04776.localDECluster`,
  `Papers.arxiv_2610_04776.localInstCluster`, `Papers.arxiv_2610_04776.instOptimalCluster`,
  `Papers.arxiv_2610_04776.optimalDECluster`,
  `Papers.arxiv_2610_04776.exists_strict_subset_optimal_witness`: benchmarks and witness.

## Source correspondence

* `GC2026_FINAL_Oct2.tex`:
  - Section 4 (`\label{section:optimal_de_based_clustering}`, L513–602): `clusterCoeffA`,
    `clusterCoeffB`, `deSiqnrObjective`, `siqnrDE_awgn_uncorrelated_eq`, `optimalCluster`,
    `optimalClustering_global_P2`, `optimalClustering_global_P1`.
  - Appendix B (`\label{appendix:lemma_3}`, L776–824): `greedy_linear_den_le`,
    `window_quadOverLin_le_max`, `theorem1_boxQuadRatio_global_opt`.
  - Section 5 (L624–631): `betaFixedCluster`, `localDECluster`, `localInstCluster`,
    `instOptimalCluster`, `optimalDECluster`.

## Formalization Notes

* L518 of `GC2026_FINAL_Oct2.tex` prints `\beta_{rt}` in `\Psi_{ru}` and `\tilde{\Psi}_{ru}`
  where Eqs. (535)–(539) use `\beta_{ru}`; `siqnrDE_awgn_uncorrelated_eq` uses `\beta_{ru}`.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2610_04776

section AWGNUncorrelatedSpecialization

variable {R U : Type*}

/-- Numerator coefficient `a_{ru} = β_{ru}` in the AWGN spatially uncorrelated deterministic
equivalent SIQNR objective. -/
def clusterCoeffA (β : R → U → ℝ) (r : R) (u : U) : ℝ :=
  β r u

/-- Definitional equality for `clusterCoeffA`. -/
lemma clusterCoeffA_def :
    (clusterCoeffA : (R → U → ℝ) → R → U → ℝ) = fun β r u ↦ β r u := by
  rfl

@[simp]
lemma clusterCoeffA_apply (β : R → U → ℝ) (r : R) (u : U) :
    clusterCoeffA β r u = β r u := by
  rfl

/-- Denominator coefficient `b_{ru}` in the AWGN spatially uncorrelated deterministic equivalent
SIQNR objective. -/
def clusterCoeffB [Fintype U] [DecidableEq U] (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ)
    (β : R → U → ℝ) (r : R) (u : U) : ℝ :=
  σSq * (1 + κ r) * β r u + p u * (τ ^ 2 + κ r * (2 - τ ^ 2)) * (β r u) ^ 2 +
    ∑ u' ∈ Finset.univ.erase u, p u' * (1 + κ r) * β r u * β r u'

/-- Definitional equality for `clusterCoeffB`. -/
lemma clusterCoeffB_def [Fintype U] [DecidableEq U] :
    (clusterCoeffB : (U → ℝ) → (R → ℝ) → ℝ → ℝ → (R → U → ℝ) → R → U → ℝ) =
      fun p κ σSq τ β r u ↦
        σSq * (1 + κ r) * β r u + p u * (τ ^ 2 + κ r * (2 - τ ^ 2)) * (β r u) ^ 2 +
          ∑ u' ∈ Finset.univ.erase u, p u' * (1 + κ r) * β r u * β r u' := by
  rfl

@[simp]
lemma clusterCoeffB_apply [Fintype U] [DecidableEq U] (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ)
    (β : R → U → ℝ) (r : R) (u : U) :
    clusterCoeffB p κ σSq τ β r u =
      σSq * (1 + κ r) * β r u + p u * (τ ^ 2 + κ r * (2 - τ ^ 2)) * (β r u) ^ 2 +
        ∑ u' ∈ Finset.univ.erase u, p u' * (1 + κ r) * β r u * β r u' := by
  rfl

lemma clusterCoeffB_pos [Fintype U] [DecidableEq U] {p : U → ℝ} {κ : R → ℝ} {σSq τ : ℝ}
    {β : R → U → ℝ} (hp : ∀ u', 0 ≤ p u') (hκ : ∀ r, 0 ≤ κ r) (hσ : 0 < σSq)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hβ : ∀ r u', 0 < β r u') (r : R) (u : U) :
    0 < clusterCoeffB p κ σSq τ β r u := by
  rw [clusterCoeffB_apply]
  have hτ2 : τ ^ 2 ≤ 1 := by nlinarith
  have ht1 : 0 < σSq * (1 + κ r) * β r u :=
    mul_pos (mul_pos hσ (by linarith [hκ r])) (hβ r u)
  have ht2 : 0 ≤ p u * (τ ^ 2 + κ r * (2 - τ ^ 2)) * (β r u) ^ 2 :=
    mul_nonneg (mul_nonneg (hp u) (add_nonneg (sq_nonneg τ)
      (mul_nonneg (hκ r) (by linarith)))) (sq_nonneg _)
  have ht3 : 0 ≤ ∑ u' ∈ Finset.univ.erase u, p u' * (1 + κ r) * β r u * β r u' :=
    Finset.sum_nonneg fun u' _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hp u') (by linarith [hκ r])) (hβ r u).le) (hβ r u').le
  linarith

/-- Deterministic-equivalent SIQNR objective `f_u(s)` under AWGN and spatially uncorrelated
channels, returning `0` when the denominator vanishes. -/
def deSiqnrObjective [Fintype R] (pu : ℝ) (M : ℕ) (τ : ℝ) (a b s : R → ℝ) : ℝ :=
  if ∑ r, b r * s r = 0 then 0
  else pu * (M : ℝ) * (1 - τ ^ 2) * (∑ r, a r * s r) ^ 2 / (∑ r, b r * s r)

/-- Definitional equality for `deSiqnrObjective`. -/
lemma deSiqnrObjective_def [Fintype R] :
    (deSiqnrObjective : ℝ → ℕ → ℝ → (R → ℝ) → (R → ℝ) → (R → ℝ) → ℝ) =
      fun pu (M : ℕ) τ a b s ↦
        if ∑ r, b r * s r = 0 then 0
        else pu * (M : ℝ) * (1 - τ ^ 2) * (∑ r, a r * s r) ^ 2 / (∑ r, b r * s r) := by
  rfl

lemma deSiqnrObjective_apply [Fintype R] (pu : ℝ) (M : ℕ) (τ : ℝ) (a b s : R → ℝ) :
    deSiqnrObjective pu M τ a b s =
      if ∑ r, b r * s r = 0 then 0
      else pu * (M : ℝ) * (1 - τ ^ 2) * (∑ r, a r * s r) ^ 2 / (∑ r, b r * s r) := by
  rfl

@[simp]
lemma deSiqnrObjective_zero [Fintype R] (pu : ℝ) (M : ℕ) (τ : ℝ) (a b : R → ℝ) :
    deSiqnrObjective pu M τ a b 0 = 0 := by
  simp [deSiqnrObjective_apply]

lemma deSiqnrObjective_nonneg [Fintype R] {pu : ℝ} {M : ℕ} {τ : ℝ} {a b s : R → ℝ}
    (hpu : 0 ≤ pu) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hb : ∀ r, 0 ≤ b r) (hs : ∀ r, 0 ≤ s r) :
    0 ≤ deSiqnrObjective pu M τ a b s := by
  rw [deSiqnrObjective_apply]
  split_ifs with h
  · exact le_rfl
  · have hτ2 : 0 ≤ 1 - τ ^ 2 := by nlinarith
    have hden : 0 ≤ ∑ r, b r * s r := Finset.sum_nonneg fun r _ ↦ mul_nonneg (hb r) (hs r)
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpu (Nat.cast_nonneg M)) hτ2)
      (sq_nonneg _)) hden

private lemma trace_re_scalar_one (M : ℕ) (c : ℝ) :
    (((c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).trace).re = c * (M : ℝ) := by
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma scalar_one_mul_scalar_one (M : ℕ) (c d : ℝ) :
    ((c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * ((d : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      ((c * d : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul]

private lemma diagonalGainMatrix_hadamard_scalar_one (κ d : ℝ) (M : ℕ) :
    diagonalGainMatrix κ M ⊙ ((d : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      ((κ * d : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  ext m₁ m₂
  rw [Matrix.hadamard_apply]
  by_cases h : m₁ = m₂
  · subst h; simp [Complex.ofReal_mul]
  · simp [h]

private lemma de_term_factor (C : Finset R) {M : ℕ} (hM : (M : ℝ) ≠ 0)
    (hC : (C.card : ℝ) ≠ 0) (τ q : ℝ) (a g : R → ℝ) :
    (q / ((M * C.card : ℕ) : ℝ) ^ 2) *
        ∑ r ∈ C, ((((((1 - τ ^ 2) * a r : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *
          ((g r : ℂ) • 1)).trace).re =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) * (q * ∑ r ∈ C, a r * g r) := by
  simp_rw [scalar_one_mul_scalar_one, trace_re_scalar_one, Nat.cast_mul]
  have hsum : ∑ r ∈ C, (1 - τ ^ 2) * a r * g r * (M : ℝ) =
      (1 - τ ^ 2) * (M : ℝ) * ∑ r ∈ C, a r * g r := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]; field_simp [hM, hC]

lemma siqnrDE_empty [Fintype U] [DecidableEq U] (M : ℕ)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    siqnrDE M (∅ : Finset R) Ψ Ψtilde κ noiseCov p u = 0 := by
  rw [siqnrDE_def, sgnlDE_def]
  simp

/-- Specialization of `siqnrDE` under AWGN `noiseCov r = σSq • 1` and spatially uncorrelated
channels `Ψ r u = ((1 - τ ^ 2) * β r u) • 1`, `Ψtilde r u = (τ ^ 2 * β r u) • 1`. -/
theorem siqnrDE_awgn_uncorrelated_eq [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U]
    (M : ℕ) (C : Finset R) (κ : R → ℝ) (p : U → ℝ) (β : R → U → ℝ) (σSq τ : ℝ) (u : U)
    (hM : 0 < M) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hC : C.Nonempty) :
    let noiseCov : R → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ (σSq : ℂ) • 1
    let Ψ : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ (((1 - τ ^ 2) * β r u' : ℝ) : ℂ) • 1
    let Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ ((τ ^ 2 * β r u' : ℝ) : ℂ) • 1
    siqnrDE M C Ψ Ψtilde κ noiseCov p u =
      deSiqnrObjective (p u) M τ (fun r ↦ β r u)
        (fun r ↦ clusterCoeffB p κ σSq τ β r u) (fun r ↦ if r ∈ C then 1 else 0) := by
  classical
  dsimp only
  set noiseCov : R → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ (σSq : ℂ) • 1
  set Ψ : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ (((1 - τ ^ 2) * β r u' : ℝ) : ℂ) • 1
  set Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ ((τ ^ 2 * β r u' : ℝ) : ℂ) • 1
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hc_pos : 0 < (1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2) := by positivity
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hCne : (C.card : ℝ) ≠ 0 := hCpos.ne'
  have hsum_a : ∑ r ∈ C, β r u = ∑ r, β r u * (if r ∈ C then (1 : ℝ) else 0) := by
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_b : ∑ r ∈ C, clusterCoeffB p κ σSq τ β r u =
      ∑ r, clusterCoeffB p κ σSq τ β r u * (if r ∈ C then (1 : ℝ) else 0) := by
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  have hsgnl : sgnlDE M C Ψ p u =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) *
        (p u * (M : ℝ) * (1 - τ ^ 2) * (∑ r ∈ C, β r u) ^ 2) := by
    rw [sgnlDE_def]
    have htr : ∑ r ∈ C, ((Ψ r u).trace).re = (1 - τ ^ 2) * (M : ℝ) * ∑ r ∈ C, β r u := by
      simp_rw [Ψ, trace_re_scalar_one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [htr, Nat.cast_mul]; field_simp [hMne, hCne]
  have hns : nsDE M C Ψ noiseCov u =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) * ∑ r ∈ C, σSq * β r u := by
    rw [nsDE_def, de_term_factor C hMne hCne τ 1 (fun r ↦ β r u) (fun _ ↦ σSq)]
    simp_rw [one_mul, mul_comm (β _ u) σSq]
  have himpf : impfDE M C Ψ Ψtilde p u =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) *
        (p u * τ ^ 2 * ∑ r ∈ C, (β r u) ^ 2 +
          ∑ u' ∈ Finset.univ.erase u, p u' * τ ^ 2 * ∑ r ∈ C, β r u * β r u') := by
    rw [impfDE_def]
    simp_rw [Ψ, Ψtilde, de_term_factor C hMne hCne τ _ (fun r ↦ β r u), ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun u' _ ↦ ?_)
    · simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    · simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hintf : intfDE M C Ψ p u =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) *
        ∑ u' ∈ Finset.univ.erase u, p u' * (1 - τ ^ 2) * ∑ r ∈ C, β r u * β r u' := by
    rw [intfDE_def]
    simp_rw [Ψ, de_term_factor C hMne hCne τ _ (fun r ↦ β r u), ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hqn1 : qn1DE M C Ψ κ noiseCov u =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) * ∑ r ∈ C, σSq * κ r * β r u := by
    rw [qn1DE_def]
    simp_rw [Ψ, noiseCov, diagonalGainMatrix_hadamard_scalar_one]
    rw [de_term_factor C hMne hCne τ 1 (fun r ↦ β r u) (fun r ↦ κ r * σSq), one_mul]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by ring)
  have hqn2 : qn2DE M C Ψ Ψtilde κ p u =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) *
        (p u * τ ^ 2 * ∑ r ∈ C, κ r * (β r u) ^ 2 +
          ∑ u' ∈ Finset.univ.erase u, p u' * τ ^ 2 * ∑ r ∈ C, κ r * β r u * β r u') := by
    rw [qn2DE_def]
    simp_rw [Ψ, Ψtilde, diagonalGainMatrix_hadamard_scalar_one,
      de_term_factor C hMne hCne τ _ (fun r ↦ β r u), ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun u' _ ↦ ?_)
    · simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    · simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hqn3 : qn3DE M C Ψ κ p u =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) *
        ∑ u' ∈ Finset.univ.erase u, p u' * (1 - τ ^ 2) * ∑ r ∈ C, κ r * β r u * β r u' := by
    rw [qn3DE_def]
    simp_rw [Ψ, diagonalGainMatrix_hadamard_scalar_one,
      de_term_factor C hMne hCne τ _ (fun r ↦ β r u), ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hqn4 : qn4DE M C Ψ κ p u =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) *
        (p u * (2 * (1 - τ ^ 2)) * ∑ r ∈ C, κ r * (β r u) ^ 2) := by
    rw [qn4DE_def]
    simp_rw [Ψ, diagonalGainMatrix_hadamard_scalar_one]
    rw [de_term_factor C hMne hCne τ (2 * p u) (fun r ↦ β r u)]
    congr 1
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hden_sum : nsDE M C Ψ noiseCov u + impfDE M C Ψ Ψtilde p u + intfDE M C Ψ p u +
      qn1DE M C Ψ κ noiseCov u + qn2DE M C Ψ Ψtilde κ p u +
      qn3DE M C Ψ κ p u + qn4DE M C Ψ κ p u =
      ((1 - τ ^ 2) / ((M : ℝ) * (C.card : ℝ) ^ 2)) *
        ∑ r ∈ C, clusterCoeffB p κ σSq τ β r u := by
    rw [hns, himpf, hintf, hqn1, hqn2, hqn3, hqn4]
    simp_rw [← mul_add]
    congr 1
    have hinter : (∑ u' ∈ Finset.univ.erase u, p u' * τ ^ 2 * ∑ r ∈ C, β r u * β r u') +
        (∑ u' ∈ Finset.univ.erase u, p u' * (1 - τ ^ 2) * ∑ r ∈ C, β r u * β r u') +
        (∑ u' ∈ Finset.univ.erase u, p u' * τ ^ 2 * ∑ r ∈ C, κ r * β r u * β r u') +
        (∑ u' ∈ Finset.univ.erase u, p u' * (1 - τ ^ 2) * ∑ r ∈ C, κ r * β r u * β r u') =
        ∑ r ∈ C, ∑ u' ∈ Finset.univ.erase u, p u' * (1 + κ r) * β r u * β r u' := by
      rw [Finset.sum_comm (s := C)]
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    have hns_q1 : (∑ r ∈ C, σSq * β r u) + (∑ r ∈ C, σSq * κ r * β r u) =
        ∑ r ∈ C, σSq * (1 + κ r) * β r u := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hself : p u * τ ^ 2 * ∑ r ∈ C, (β r u) ^ 2 + p u * τ ^ 2 * ∑ r ∈ C, κ r * (β r u) ^ 2 +
        p u * (2 * (1 - τ ^ 2)) * ∑ r ∈ C, κ r * (β r u) ^ 2 =
        ∑ r ∈ C, p u * (τ ^ 2 + κ r * (2 - τ ^ 2)) * (β r u) ^ 2 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [clusterCoeffB_apply, Finset.sum_add_distrib]
    rw [← hns_q1, ← hself, ← hinter]
    ring
  rw [siqnrDE_def, hsgnl, hden_sum, deSiqnrObjective_apply, ← hsum_a, ← hsum_b]
  split_ifs with hzero
  · rw [hzero, mul_zero, div_zero]
  · rw [mul_div_mul_left _ _ hc_pos.ne']

end AWGNUncorrelatedSpecialization

section BoxQuadRatioAndTheorem1

variable {R : Type*}

/-- Quadratic-over-linear box-constrained ratio `(∑ a_r s_r)^2 / (∑ b_r s_r)`, returning `0` when
the denominator vanishes. -/
def boxQuadRatio [Fintype R] (a b s : R → ℝ) : ℝ :=
  if ∑ r, b r * s r = 0 then 0 else (∑ r, a r * s r) ^ 2 / ∑ r, b r * s r

/-- Definitional equality for `boxQuadRatio`. -/
lemma boxQuadRatio_def [Fintype R] :
    (boxQuadRatio : (R → ℝ) → (R → ℝ) → (R → ℝ) → ℝ) =
      fun a b s ↦ if ∑ r, b r * s r = 0 then 0 else (∑ r, a r * s r) ^ 2 / ∑ r, b r * s r := by
  rfl

lemma boxQuadRatio_apply [Fintype R] (a b s : R → ℝ) :
    boxQuadRatio a b s =
      if ∑ r, b r * s r = 0 then 0 else (∑ r, a r * s r) ^ 2 / ∑ r, b r * s r := by
  rfl

@[simp]
lemma boxQuadRatio_zero [Fintype R] (a b : R → ℝ) :
    boxQuadRatio a b 0 = 0 := by
  simp [boxQuadRatio_apply]

lemma boxQuadRatio_nonneg [Fintype R] {a b s : R → ℝ} (hb : ∀ r, 0 ≤ b r) (hs : ∀ r, 0 ≤ s r) :
    0 ≤ boxQuadRatio a b s := by
  rw [boxQuadRatio_apply]
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hb r) (hs r))

lemma deSiqnrObjective_eq_mul_boxQuadRatio [Fintype R] (pu : ℝ) (M : ℕ) (τ : ℝ)
    (a b s : R → ℝ) :
    deSiqnrObjective pu M τ a b s = pu * (M : ℝ) * (1 - τ ^ 2) * boxQuadRatio a b s := by
  rw [deSiqnrObjective_apply, boxQuadRatio_apply]
  split_ifs <;> ring

/-- Permutation `π : Fin |R| ≃ R` sorting the ratio metric `ρ_r = b_r / a_r` in nondecreasing
order. -/
def ratioSortingPerm [Fintype R] (a b : R → ℝ) : Fin (Fintype.card R) ≃ R :=
  (Tuple.sort (fun i : Fin (Fintype.card R) ↦
    b ((Fintype.equivFin R).symm i) / a ((Fintype.equivFin R).symm i))).trans
    (Fintype.equivFin R).symm

/-- Definitional equality for `ratioSortingPerm`. -/
lemma ratioSortingPerm_def [Fintype R] (a b : R → ℝ) :
    ratioSortingPerm a b =
      (Tuple.sort (fun i : Fin (Fintype.card R) ↦
        b ((Fintype.equivFin R).symm i) / a ((Fintype.equivFin R).symm i))).trans
        (Fintype.equivFin R).symm := by
  rfl

/-- Monotonicity of `i ↦ b (π i) / a (π i)` under `π = ratioSortingPerm a b`. -/
theorem monotone_ratioSortingPerm [Fintype R] (a b : R → ℝ) :
    Monotone (fun i ↦ b (ratioSortingPerm a b i) / a (ratioSortingPerm a b i)) := by
  let ρ₀ : Fin (Fintype.card R) → ℝ := fun i ↦
    b ((Fintype.equivFin R).symm i) / a ((Fintype.equivFin R).symm i)
  change Monotone (ρ₀ ∘ Tuple.sort ρ₀)
  exact Tuple.monotone_sort ρ₀

/-- Ordered prefix sum `A_k = ∑_{i < k} a_{π(i)}`. -/
def prefixA [Fintype R] (a : R → ℝ) (π : Fin (Fintype.card R) ≃ R) (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card R), if i.1 < k then a (π i) else 0

/-- Definitional equality for `prefixA`. -/
lemma prefixA_def [Fintype R] :
    (prefixA : (R → ℝ) → (Fin (Fintype.card R) ≃ R) → ℕ → ℝ) =
      fun a π k ↦ ∑ i : Fin (Fintype.card R), if i.1 < k then a (π i) else 0 := by
  rfl

lemma prefixA_apply [Fintype R] (a : R → ℝ) (π : Fin (Fintype.card R) ≃ R) (k : ℕ) :
    prefixA a π k = ∑ i : Fin (Fintype.card R), if i.1 < k then a (π i) else 0 := by
  rfl

/-- Ordered prefix sum `B_k = ∑_{i < k} b_{π(i)}`. -/
def prefixB [Fintype R] (b : R → ℝ) (π : Fin (Fintype.card R) ≃ R) (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card R), if i.1 < k then b (π i) else 0

/-- Definitional equality for `prefixB`. -/
lemma prefixB_def [Fintype R] :
    (prefixB : (R → ℝ) → (Fin (Fintype.card R) ≃ R) → ℕ → ℝ) =
      fun b π k ↦ ∑ i : Fin (Fintype.card R), if i.1 < k then b (π i) else 0 := by
  rfl

lemma prefixB_apply [Fintype R] (b : R → ℝ) (π : Fin (Fintype.card R) ≃ R) (k : ℕ) :
    prefixB b π k = ∑ i : Fin (Fintype.card R), if i.1 < k then b (π i) else 0 := by
  rfl

@[simp]
lemma prefixA_zero [Fintype R] (a : R → ℝ) (π : Fin (Fintype.card R) ≃ R) :
    prefixA a π 0 = 0 := by
  simp [prefixA_apply]

@[simp]
lemma prefixB_zero [Fintype R] (b : R → ℝ) (π : Fin (Fintype.card R) ≃ R) :
    prefixB b π 0 = 0 := by
  simp [prefixB_apply]

private lemma prefixSum_succ [Fintype R] (f : R → ℝ) (π : Fin (Fintype.card R) ≃ R)
    {k : ℕ} (hk : k < Fintype.card R) :
    (∑ i : Fin (Fintype.card R), if i.1 < k + 1 then f (π i) else 0) =
      (∑ i : Fin (Fintype.card R), if i.1 < k then f (π i) else 0) + f (π ⟨k, hk⟩) := by
  have hterm : ∀ i : Fin (Fintype.card R),
      (if i.1 < k + 1 then f (π i) else 0) =
        (if i.1 < k then f (π i) else 0) + (if i = ⟨k, hk⟩ then f (π i) else 0) := by
    intro i
    by_cases hlt : i.1 < k
    · have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ by simp [heq] at hlt
      have hlt1 : i.1 < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq; simp
      · have hne_val : i.1 ≠ k := fun h ↦ heq (Fin.ext h)
        have hnot : ¬ (i.1 < k + 1) := by omega
        simp [hlt, heq, hnot]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma prefixA_succ [Fintype R] (a : R → ℝ) (π : Fin (Fintype.card R) ≃ R)
    {k : ℕ} (hk : k < Fintype.card R) :
    prefixA a π (k + 1) = prefixA a π k + a (π ⟨k, hk⟩) :=
  prefixSum_succ a π hk

lemma prefixB_succ [Fintype R] (b : R → ℝ) (π : Fin (Fintype.card R) ≃ R)
    {k : ℕ} (hk : k < Fintype.card R) :
    prefixB b π (k + 1) = prefixB b π k + b (π ⟨k, hk⟩) :=
  prefixSum_succ b π hk

lemma prefixA_card [Fintype R] (a : R → ℝ) (π : Fin (Fintype.card R) ≃ R) :
    prefixA a π (Fintype.card R) = ∑ r, a r := by
  rw [prefixA_apply, ← Equiv.sum_comp π a]
  exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.2 h

lemma prefixA_pos [Fintype R] {a : R → ℝ} (ha : ∀ r, 0 < a r)
    (π : Fin (Fintype.card R) ≃ R) {k : ℕ} (hk1 : 1 ≤ k) (hkR : k ≤ Fintype.card R) :
    0 < prefixA a π k := by
  rw [prefixA_apply]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  · split_ifs <;> [exact (ha (π i)).le; exact le_rfl]
  · have h0 : (⟨0, by omega⟩ : Fin (Fintype.card R)).1 < k := hk1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    exact ha _

lemma prefixB_pos [Fintype R] {b : R → ℝ} (hb : ∀ r, 0 < b r)
    (π : Fin (Fintype.card R) ≃ R) {k : ℕ} (hk1 : 1 ≤ k) (hkR : k ≤ Fintype.card R) :
    0 < prefixB b π k :=
  prefixA_pos hb π hk1 hkR

lemma prefixB_nonneg [Fintype R] {b : R → ℝ} (hb : ∀ r, 0 ≤ b r)
    (π : Fin (Fintype.card R) ≃ R) (k : ℕ) :
    0 ≤ prefixB b π k := by
  rw [prefixB_apply]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hb _; exact le_rfl]

/-- Binary prefix indicator vector `s_{π(i)} = 1_{i < k}`. -/
def prefixIndicator [Fintype R] (π : Fin (Fintype.card R) ≃ R) (k : ℕ) (r : R) : ℝ :=
  if (π.symm r).1 < k then 1 else 0

/-- Definitional equality for `prefixIndicator`. -/
lemma prefixIndicator_def [Fintype R] (π : Fin (Fintype.card R) ≃ R) (k : ℕ) :
    prefixIndicator π k = fun r ↦ if (π.symm r).1 < k then 1 else 0 := by
  rfl

@[simp]
lemma prefixIndicator_apply [Fintype R] (π : Fin (Fintype.card R) ≃ R) (k : ℕ) (r : R) :
    prefixIndicator π k r = if (π.symm r).1 < k then 1 else 0 := by
  rfl

lemma prefixIndicator_mem_zero_one [Fintype R] (π : Fin (Fintype.card R) ≃ R) (k : ℕ) (r : R) :
    prefixIndicator π k r ∈ ({0, 1} : Set ℝ) := by
  rw [prefixIndicator_apply]
  split_ifs <;> simp

lemma prefixIndicator_bounds [Fintype R] (π : Fin (Fintype.card R) ≃ R) (k : ℕ) (r : R) :
    0 ≤ prefixIndicator π k r ∧ prefixIndicator π k r ≤ 1 := by
  rw [prefixIndicator_apply]
  split_ifs <;> norm_num

lemma sum_mul_prefixIndicator [Fintype R] (f : R → ℝ)
    (π : Fin (Fintype.card R) ≃ R) (k : ℕ) :
    ∑ r, f r * prefixIndicator π k r = prefixA f π k := by
  rw [← Equiv.sum_comp π (fun r ↦ f r * prefixIndicator π k r), prefixA_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prefixIndicator_apply, π.symm_apply_apply]
  split_ifs <;> ring

lemma boxQuadRatio_prefixIndicator [Fintype R] {a b : R → ℝ} (hb : ∀ r, 0 < b r)
    (π : Fin (Fintype.card R) ≃ R) {k : ℕ} (hk1 : 1 ≤ k) (hkR : k ≤ Fintype.card R) :
    boxQuadRatio a b (prefixIndicator π k) = (prefixA a π k) ^ 2 / prefixB b π k := by
  rw [boxQuadRatio_apply, sum_mul_prefixIndicator a π k, sum_mul_prefixIndicator b π k]
  change (if prefixB b π k = 0 then 0 else (prefixA a π k) ^ 2 / prefixB b π k) = _
  have hB : prefixB b π k ≠ 0 := (prefixB_pos hb π hk1 hkR).ne'
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB]

lemma exists_max_prefixRatio [Fintype R] [Nonempty R]
    (a b : R → ℝ) (π : Fin (Fintype.card R) ≃ R) :
    ∃ k ∈ Finset.Icc 1 (Fintype.card R),
      ∀ j ∈ Finset.Icc 1 (Fintype.card R),
        (prefixA a π j) ^ 2 / prefixB b π j ≤ (prefixA a π k) ^ 2 / prefixB b π k := by
  refine Finset.exists_max_image (Finset.Icc 1 (Fintype.card R))
    (fun k ↦ (prefixA a π k) ^ 2 / prefixB b π k) ?_
  exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩⟩

/-- Optimal prefix threshold index `k^* ∈ {1, ..., |R|}` maximizing `A_k^2 / B_k`. -/
def optimalPrefixIndex [Fintype R] [Nonempty R]
    (a b : R → ℝ) (π : Fin (Fintype.card R) ≃ R) : ℕ :=
  Classical.choose (exists_max_prefixRatio a b π)

/-- Definitional equality for `optimalPrefixIndex`. -/
lemma optimalPrefixIndex_def [Fintype R] [Nonempty R]
    (a b : R → ℝ) (π : Fin (Fintype.card R) ≃ R) :
    optimalPrefixIndex a b π = Classical.choose (exists_max_prefixRatio a b π) := by
  rfl

lemma optimalPrefixIndex_mem [Fintype R] [Nonempty R]
    (a b : R → ℝ) (π : Fin (Fintype.card R) ≃ R) :
    optimalPrefixIndex a b π ∈ Finset.Icc 1 (Fintype.card R) :=
  (Classical.choose_spec (exists_max_prefixRatio a b π)).1

lemma optimalPrefixIndex_ge [Fintype R] [Nonempty R]
    (a b : R → ℝ) (π : Fin (Fintype.card R) ≃ R)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (Fintype.card R)) :
    (prefixA a π j) ^ 2 / prefixB b π j ≤
      (prefixA a π (optimalPrefixIndex a b π)) ^ 2 / prefixB b π (optimalPrefixIndex a b π) :=
  (Classical.choose_spec (exists_max_prefixRatio a b π)).2 j hj

/-- Greedy filling lower bound on `∑ r, (b_r / a_r) x_r` for `0 ≤ x_r ≤ a_r` when `π` sorts
`i ↦ b (π i) / a (π i)` monotonically and `∀ r, 0 < a r`. -/
theorem greedy_linear_den_le [Fintype R] (a b : R → ℝ) (π : Fin (Fintype.card R) ≃ R)
    (hmono : Monotone (fun i ↦ b (π i) / a (π i))) (ha : ∀ r, 0 < a r)
    {x : R → ℝ} (hx0 : ∀ r, 0 ≤ x r) (hxa : ∀ r, x r ≤ a r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkR : k ≤ Fintype.card R) :
    let idx : Fin (Fintype.card R) := ⟨k - 1, by omega⟩
    let ρk := b (π idx) / a (π idx)
    (prefixB b π (k - 1) - ρk * prefixA a π (k - 1)) + ρk * (∑ r, x r) ≤
      ∑ r, (b r / a r) * x r := by
  dsimp only
  set idx : Fin (Fintype.card R) := ⟨k - 1, by omega⟩
  set ρk := b (π idx) / a (π idx)
  have hsum_x : ∑ r, x r = ∑ i, x (π i) := (Equiv.sum_comp π x).symm
  have hsum_bx : ∑ r, (b r / a r) * x r = ∑ i, (b (π i) / a (π i)) * x (π i) :=
    (Equiv.sum_comp π (fun r ↦ (b r / a r) * x r)).symm
  rw [hsum_x, hsum_bx, prefixB_apply, prefixA_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : i.1 < k - 1
  · have hρ : b (π i) / a (π i) ≤ ρk := hmono (Fin.mk_le_mk.mpr (Nat.le_of_lt hi))
    have hb_eq : b (π i) = (b (π i) / a (π i)) * a (π i) :=
      (div_mul_cancel₀ _ (ha (π i)).ne').symm
    have hdiff : (b (π i) / a (π i)) * x (π i) -
        (b (π i) - ρk * a (π i) + ρk * x (π i)) =
        (b (π i) / a (π i) - ρk) * (x (π i) - a (π i)) := by nth_rw 2 [hb_eq]; ring
    simp only [hi, ite_true]
    rw [hdiff]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hρ) (sub_nonpos.mpr (hxa (π i)))
  · have hρ : ρk ≤ b (π i) / a (π i) := hmono (Fin.mk_le_mk.mpr (by omega))
    simp only [hi, ite_false]
    have hdiff : (b (π i) / a (π i)) * x (π i) - (0 - ρk * 0 + ρk * x (π i)) =
        (b (π i) / a (π i) - ρk) * x (π i) := by ring
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hρ) (hx0 (π i))

/-- Exact weighted convexity inequality for `(u, v) ↦ u^2 / v` on `v > 0` via the nonnegative
identity `t (1 - t) (u₀ v₁ - u₁ v₀)^2 ≥ 0`. -/
lemma quadOverLin_convex_two {u₀ v₀ u₁ v₁ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) :
    ((1 - t) * u₀ + t * u₁) ^ 2 / ((1 - t) * v₀ + t * v₁) ≤
      (1 - t) * (u₀ ^ 2 / v₀) + t * (u₁ ^ 2 / v₁) := by
  have hv : 0 < (1 - t) * v₀ + t * v₁ := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp [hv₀]
    · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      nlinarith
  have hdiff : (1 - t) * (u₀ ^ 2 / v₀) + t * (u₁ ^ 2 / v₁) -
      ((1 - t) * u₀ + t * u₁) ^ 2 / ((1 - t) * v₀ + t * v₁) =
      t * (1 - t) * (u₀ * v₁ - u₁ * v₀) ^ 2 /
        (v₀ * v₁ * ((1 - t) * v₀ + t * v₁)) := by
    field_simp [hv₀.ne', hv₁.ne', hv.ne']; ring
  have hnn : 0 ≤ t * (1 - t) * (u₀ * v₁ - u₁ * v₀) ^ 2 /
      (v₀ * v₁ * ((1 - t) * v₀ + t * v₁)) := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    positivity
  linarith

/-- Window convexity bound on `[A_{k-1}, A_k]` for `U^2 / ((B_{k-1} - ρ_k A_{k-1}) + ρ_k U)` when
`∀ r, 0 < a r` and `∀ r, 0 < b r`. -/
theorem window_quadOverLin_le_max [Fintype R] (a b : R → ℝ)
    (π : Fin (Fintype.card R) ≃ R) (ha : ∀ r, 0 < a r) (hb : ∀ r, 0 < b r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkR : k ≤ Fintype.card R) {U : ℝ}
    (hU_lo : prefixA a π (k - 1) ≤ U) (hU_hi : U ≤ prefixA a π k) :
    let idx : Fin (Fintype.card R) := ⟨k - 1, by omega⟩
    let ρk := b (π idx) / a (π idx)
    U ^ 2 / ((prefixB b π (k - 1) - ρk * prefixA a π (k - 1)) + ρk * U) ≤
      max ((prefixA a π (k - 1)) ^ 2 / prefixB b π (k - 1))
          ((prefixA a π k) ^ 2 / prefixB b π k) := by
  dsimp only
  set idx : Fin (Fintype.card R) := ⟨k - 1, by omega⟩
  set ρk := b (π idx) / a (π idx)
  have ha_k : 0 < a (π idx) := ha (π idx)
  have hb_k : 0 < b (π idx) := hb (π idx)
  have hρ_pos : 0 < ρk := div_pos hb_k ha_k
  have hA_step : prefixA a π k = prefixA a π (k - 1) + a (π idx) := by
    have h := prefixA_succ a π (k := k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk1] at h
  have hB_step : prefixB b π k = prefixB b π (k - 1) + b (π idx) := by
    have h := prefixB_succ b π (k := k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk1] at h
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [Nat.sub_self, prefixA_zero, prefixB_zero, mul_zero, sub_zero, zero_add] at hU_lo ⊢
    rcases eq_or_lt_of_le hU_lo with rfl | hU_pos
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
        le_max_iff, le_refl, true_or]
    · have hA1 : prefixA a π 1 = a (π idx) := by simpa using hA_step
      have hB1 : prefixB b π 1 = b (π idx) := by simpa using hB_step
      have hratio : U ^ 2 / (ρk * U) ≤ (prefixA a π 1) ^ 2 / prefixB b π 1 := by
        rw [hA1, hB1]
        have h1 : U ^ 2 / (ρk * U) = U / ρk := by field_simp [hU_pos.ne', hρ_pos.ne']
        have h2 : a (π idx) ^ 2 / b (π idx) = a (π idx) / ρk := by
          dsimp [ρk]; field_simp [ha_k.ne', hb_k.ne']
        rw [h1, h2]
        exact div_le_div_of_nonneg_right (hA1 ▸ hU_hi) hρ_pos.le
      exact le_max_of_le_right hratio
  · have hv₀ : 0 < prefixB b π (k - 1) := prefixB_pos hb π (by omega) (by omega)
    have hv₁ : 0 < prefixB b π k := prefixB_pos hb π hk1 hkR
    set t := (U - prefixA a π (k - 1)) / a (π idx)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hU_lo) ha_k.le
    have ht1 : t ≤ 1 := (div_le_one ha_k).mpr (by linarith [hU_hi, hA_step])
    have hu_comb : (1 - t) * prefixA a π (k - 1) + t * prefixA a π k = U := by
      dsimp [t]; rw [hA_step]; field_simp [ha_k.ne']; ring
    have hv_comb : (1 - t) * prefixB b π (k - 1) + t * prefixB b π k =
        (prefixB b π (k - 1) - ρk * prefixA a π (k - 1)) + ρk * U := by
      dsimp [t, ρk]; rw [hB_step]; field_simp [ha_k.ne']; ring
    have hconv := quadOverLin_convex_two (u₀ := prefixA a π (k - 1))
      (u₁ := prefixA a π k) ht0 ht1 hv₀ hv₁
    rw [hu_comb, hv_comb] at hconv
    set M := max ((prefixA a π (k - 1)) ^ 2 / prefixB b π (k - 1))
                 ((prefixA a π k) ^ 2 / prefixB b π k)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hle_max : (1 - t) * ((prefixA a π (k - 1)) ^ 2 / prefixB b π (k - 1)) +
        t * ((prefixA a π k) ^ 2 / prefixB b π k) ≤ M :=
      calc
        (1 - t) * ((prefixA a π (k - 1)) ^ 2 / prefixB b π (k - 1)) +
            t * ((prefixA a π k) ^ 2 / prefixB b π k)
            ≤ (1 - t) * M + t * M := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = M := by ring
    exact hconv.trans hle_max

/-- Global optimality of the sorted-prefix threshold `optimalPrefixIndex` for `boxQuadRatio`
over the unit hypercube `[0, 1]^R` when `∀ r, 0 < a r` and `∀ r, 0 < b r`. -/
theorem theorem1_boxQuadRatio_global_opt [Fintype R] [Nonempty R]
    (a b : R → ℝ) (ha : ∀ r, 0 < a r) (hb : ∀ r, 0 < b r)
    {s : R → ℝ} (hs0 : ∀ r, 0 ≤ s r) (hs1 : ∀ r, s r ≤ 1) :
    let π := ratioSortingPerm a b
    let kStar := optimalPrefixIndex a b π
    boxQuadRatio a b s ≤ boxQuadRatio a b (prefixIndicator π kStar) ∧
      ∀ r, prefixIndicator π kStar r ∈ ({0, 1} : Set ℝ) := by
  dsimp only
  set π := ratioSortingPerm a b
  set kStar := optimalPrefixIndex a b π
  have hkStar_mem := optimalPrefixIndex_mem a b π
  have hkStar_ge1 : 1 ≤ kStar := (Finset.mem_Icc.mp hkStar_mem).1
  have hkStar_leR : kStar ≤ Fintype.card R := (Finset.mem_Icc.mp hkStar_mem).2
  refine ⟨?_, fun r ↦ prefixIndicator_mem_zero_one π kStar r⟩
  rw [boxQuadRatio_prefixIndicator hb π hkStar_ge1 hkStar_leR]
  let x : R → ℝ := fun r ↦ a r * s r
  set U : ℝ := ∑ r, x r
  have hx0 : ∀ r, 0 ≤ x r := fun r ↦ mul_nonneg (ha r).le (hs0 r)
  have hxa : ∀ r, x r ≤ a r := fun r ↦ mul_le_of_le_one_right (ha r).le (hs1 r)
  have hU_nonneg : 0 ≤ U := Finset.sum_nonneg fun r _ ↦ hx0 r
  rcases eq_or_lt_of_le hU_nonneg with hU0 | hUpos
  · have hA_nn : 0 ≤ (prefixA a π kStar) ^ 2 / prefixB b π kStar :=
      div_nonneg (sq_nonneg _) (prefixB_pos hb π hkStar_ge1 hkStar_leR).le
    rw [boxQuadRatio_apply]
    split_ifs with hden
    · exact hA_nn
    · have hU0' : (∑ r, a r * s r) = 0 := hU0.symm
      rw [hU0', zero_pow (by norm_num), zero_div]
      exact hA_nn
  · have hU_le_all : U ≤ prefixA a π (Fintype.card R) := by
      rw [prefixA_card]; exact Finset.sum_le_sum fun r _ ↦ hxa r
    let S : Finset ℕ := (Finset.range (Fintype.card R)).filter (fun j ↦ prefixA a π j < U)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr Fintype.card_pos, by simpa using hUpos⟩⟩
    set j := S.max' hS_ne
    have hj_mem : j ∈ S := Finset.max'_mem S hS_ne
    have hj_lt_R : j < Fintype.card R := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_lt_U : prefixA a π j < U := (Finset.mem_filter.mp hj_mem).2
    set k := j + 1
    have hk1 : 1 ≤ k := Nat.succ_pos j
    have hkR : k ≤ Fintype.card R := hj_lt_R
    have hk_le_U : prefixA a π (k - 1) ≤ U := hj_lt_U.le
    have hU_le_k : U ≤ prefixA a π k := by
      rcases eq_or_lt_of_le hkR with h_eq | h_lt
      · simpa [k, h_eq] using hU_le_all
      · by_contra hnot
        push Not at hnot
        have hk_le_j : k ≤ j := Finset.le_max' S k
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h_lt, hnot⟩)
        omega
    set idx : Fin (Fintype.card R) := ⟨k - 1, by omega⟩
    set ρk := b (π idx) / a (π idx)
    have hgreedy := greedy_linear_den_le a b π (monotone_ratioSortingPerm a b) ha hx0 hxa hk1 hkR
    have hden_eq : ∑ r, b r * s r = ∑ r, (b r / a r) * x r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [x]; rw [← mul_assoc, div_mul_cancel₀ _ (ha r).ne']
    have hlin_pos : 0 < (prefixB b π (k - 1) - ρk * prefixA a π (k - 1)) + ρk * U := by
      have hρ_pos : 0 < ρk := div_pos (hb (π idx)) (ha (π idx))
      have hB_nn : 0 ≤ prefixB b π (k - 1) := prefixB_nonneg (fun r ↦ (hb r).le) π (k - 1)
      have hlin_eq : (prefixB b π (k - 1) - ρk * prefixA a π (k - 1)) + ρk * U =
          prefixB b π (k - 1) + ρk * (U - prefixA a π (k - 1)) := by ring
      rw [hlin_eq]
      have hsub_pos : 0 < U - prefixA a π (k - 1) := by simpa [k] using sub_pos.mpr hj_lt_U
      nlinarith
    have hden_pos : 0 < ∑ r, b r * s r := by
      rw [hden_eq]; exact lt_of_lt_of_le hlin_pos hgreedy
    have hstep1 : boxQuadRatio a b s ≤
        U ^ 2 / ((prefixB b π (k - 1) - ρk * prefixA a π (k - 1)) + ρk * U) := by
      rw [boxQuadRatio_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hden_pos.ne']
      change U ^ 2 / (∑ r, b r * s r) ≤ _
      rw [hden_eq]
      exact div_le_div_of_nonneg_left (sq_nonneg U) hlin_pos hgreedy
    have hstep2 := window_quadOverLin_le_max a b π ha hb hk1 hkR hk_le_U hU_le_k
    have hmax_le : max ((prefixA a π (k - 1)) ^ 2 / prefixB b π (k - 1))
        ((prefixA a π k) ^ 2 / prefixB b π k) ≤
        (prefixA a π kStar) ^ 2 / prefixB b π kStar := by
      refine max_le ?_ (optimalPrefixIndex_ge a b π (Finset.mem_Icc.mpr ⟨hk1, hkR⟩))
      rcases eq_or_lt_of_le hk1 with hk_eq | hk_gt
      · simp only [← hk_eq, Nat.sub_self, prefixA_zero, prefixB_zero, zero_div, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact div_nonneg (sq_nonneg _) (prefixB_pos hb π hkStar_ge1 hkStar_leR).le
      · exact optimalPrefixIndex_ge a b π (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact hstep1.trans (hstep2.trans hmax_le)

end BoxQuadRatioAndTheorem1

section ConvexityAndExtremePoints

variable {R U : Type*}

/-- Convexity of `boxQuadRatio a b` on the nonnegative orthant `{s : R → ℝ | ∀ r, 0 ≤ s r}`
when `∀ r, 0 < b r`. -/
theorem convexOn_boxQuadRatio [Fintype R] (a b : R → ℝ) (hb : ∀ r, 0 < b r) :
    ConvexOn ℝ {s : R → ℝ | ∀ r, 0 ≤ s r} (boxQuadRatio a b) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy c₀ c₁ hc₀ hc₁ _ r
    exact add_nonneg (mul_nonneg hc₀ (hx r)) (mul_nonneg hc₁ (hy r))
  · intro s₀ hs₀ s₁ hs₁ c₀ c₁ hc₀ hc₁ hsum
    set U₀ : ℝ := ∑ r, a r * s₀ r
    set V₀ : ℝ := ∑ r, b r * s₀ r
    set U₁ : ℝ := ∑ r, a r * s₁ r
    set V₁ : ℝ := ∑ r, b r * s₁ r
    have hV₀_nn : 0 ≤ V₀ := Finset.sum_nonneg fun r _ ↦ mul_nonneg (hb r).le (hs₀ r)
    have hV₁_nn : 0 ≤ V₁ := Finset.sum_nonneg fun r _ ↦ mul_nonneg (hb r).le (hs₁ r)
    have hU_comb : (∑ r, a r * (c₀ • s₀ + c₁ • s₁) r) = c₀ * U₀ + c₁ * U₁ := by
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        ← mul_assoc, mul_comm (a _) c₀, mul_comm (a _) c₁, mul_assoc, ← Finset.mul_sum]; rfl
    have hV_comb : (∑ r, b r * (c₀ • s₀ + c₁ • s₁) r) = c₀ * V₀ + c₁ * V₁ := by
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        ← mul_assoc, mul_comm (b _) c₀, mul_comm (b _) c₁, mul_assoc, ← Finset.mul_sum]; rfl
    have hzero_U : ∀ s : R → ℝ, (∀ r, 0 ≤ s r) → (∑ r, b r * s r) = 0 →
        (∑ r, a r * s r) = 0 := by
      intro s hs hVs
      have hterm : ∀ r ∈ (Finset.univ : Finset R), b r * s r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hb r).le (hs r)).mp hVs
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      simp [(mul_eq_zero.mp (hterm r hr)).resolve_left (hb r).ne']
    rcases eq_or_lt_of_le hV₀_nn with hV₀ | hV₀
    · have hU₀ : U₀ = 0 := hzero_U s₀ hs₀ hV₀.symm
      rw [boxQuadRatio_apply, hU_comb, hV_comb, ← hV₀, hU₀]
      simp only [mul_zero, zero_add]
      have hbox0 : boxQuadRatio a b s₀ = 0 := by
        rw [boxQuadRatio_apply, ite_eq_left_iff.mpr fun h ↦ absurd hV₀.symm h]
      rw [hbox0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul]
      split_ifs with hcV₁
      · exact mul_nonneg hc₁ (boxQuadRatio_nonneg (fun r ↦ (hb r).le) hs₁)
      · have hc₁_ne : c₁ ≠ 0 := fun h ↦ hcV₁ (by simp [h])
        have hV₁_ne : V₁ ≠ 0 := fun h ↦ hcV₁ (by simp [h])
        rw [boxQuadRatio_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hV₁_ne]
        rw [show (c₁ * U₁) ^ 2 / (c₁ * V₁) = c₁ * (U₁ ^ 2 / V₁) by field_simp [hc₁_ne, hV₁_ne]]
    · rcases eq_or_lt_of_le hV₁_nn with hV₁ | hV₁
      · have hU₁ : U₁ = 0 := hzero_U s₁ hs₁ hV₁.symm
        rw [boxQuadRatio_apply, hU_comb, hV_comb, ← hV₁, hU₁]
        simp only [mul_zero, add_zero]
        have hbox1 : boxQuadRatio a b s₁ = 0 := by
          rw [boxQuadRatio_apply, ite_eq_left_iff.mpr fun h ↦ absurd hV₁.symm h]
        rw [hbox1, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
        split_ifs with hcV₀
        · exact mul_nonneg hc₀ (boxQuadRatio_nonneg (fun r ↦ (hb r).le) hs₀)
        · have hc₀_ne : c₀ ≠ 0 := fun h ↦ hcV₀ (by simp [h])
          have hV₀_ne : V₀ ≠ 0 := fun h ↦ hcV₀ (by simp [h])
          rw [boxQuadRatio_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hV₀_ne]
          rw [show (c₀ * U₀) ^ 2 / (c₀ * V₀) = c₀ * (U₀ ^ 2 / V₀) by field_simp [hc₀_ne, hV₀_ne]]
      · have hc₀_eq : c₀ = 1 - c₁ := by linarith
        have hc₁_le : c₁ ≤ 1 := by linarith
        have hV_comb_pos : 0 < c₀ * V₀ + c₁ * V₁ := by
          rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
          · simp [hc₀_eq, hV₀]
          · nlinarith
        rw [boxQuadRatio_apply, hU_comb, hV_comb,
          ite_eq_right_iff.mpr fun h ↦ absurd h hV_comb_pos.ne']
        rw [boxQuadRatio_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hV₀.ne']
        rw [boxQuadRatio_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hV₁.ne']
        simp only [smul_eq_mul]; rw [hc₀_eq]
        exact quadOverLin_convex_two hc₁ hc₁_le hV₀ hV₁

/-- Extreme points of the unit hypercube `[0, 1]^R` are precisely the binary vectors
`{0, 1}^R`. -/
theorem extremePoints_unitCube (R : Type*) :
    (Set.univ.pi (fun _ : R ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ =
      Set.univ.pi (fun _ : R ↦ ({0, 1} : Set ℝ)) := by
  rw [extremePoints_pi]
  simp_rw [Set.extremePoints_Icc (show (0 : ℝ) ≤ 1 by norm_num)]

/-- Globally optimal DE-based serving cluster `C_u^*` for user `u`. -/
def optimalCluster [Fintype R] [Nonempty R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) : Finset R :=
  let π := ratioSortingPerm (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
  let kStar := optimalPrefixIndex (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u) π
  Finset.univ.filter fun r ↦ (π.symm r).1 < kStar

/-- Definitional equality for `optimalCluster`. -/
lemma optimalCluster_def [Fintype R] [Nonempty R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) :
    optimalCluster p κ σSq τ β u =
      let π := ratioSortingPerm (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
      let kStar := optimalPrefixIndex (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u) π
      Finset.univ.filter fun r ↦ (π.symm r).1 < kStar := by
  rfl

@[simp]
lemma mem_optimalCluster_iff [Fintype R] [Nonempty R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) (r : R) :
    r ∈ optimalCluster p κ σSq τ β u ↔
      ((ratioSortingPerm (fun r' ↦ β r' u)
        (fun r' ↦ clusterCoeffB p κ σSq τ β r' u)).symm r).1 <
        optimalPrefixIndex (fun r' ↦ β r' u) (fun r' ↦ clusterCoeffB p κ σSq τ β r' u)
          (ratioSortingPerm (fun r' ↦ β r' u) (fun r' ↦ clusterCoeffB p κ σSq τ β r' u)) := by
  simp [optimalCluster_def]

lemma optimalCluster_nonempty [Fintype R] [Nonempty R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) :
    (optimalCluster p κ σSq τ β u).Nonempty := by
  let π := ratioSortingPerm (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
  let kStar := optimalPrefixIndex (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u) π
  have hk1 : 1 ≤ kStar :=
    (Finset.mem_Icc.mp (optimalPrefixIndex_mem (fun r ↦ β r u)
      (fun r ↦ clusterCoeffB p κ σSq τ β r u) π)).1
  refine ⟨π ⟨0, Fintype.card_pos⟩, (mem_optimalCluster_iff p κ σSq τ β u _).mpr ?_⟩
  rw [π.symm_apply_apply]
  exact hk1

lemma indicator_optimalCluster_eq_prefixIndicator [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) :
    (fun r ↦ if r ∈ optimalCluster p κ σSq τ β u then (1 : ℝ) else 0) =
      prefixIndicator
        (ratioSortingPerm (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u))
        (optimalPrefixIndex (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
          (ratioSortingPerm (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u))) := by
  ext r
  simp_rw [prefixIndicator_apply, mem_optimalCluster_iff]

/-- Global optimality of `optimalCluster` for the continuous relaxation over `[0, 1]^R`,
attained at an extreme point of `[0, 1]^R`. -/
theorem optimalClustering_global_P2 [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] (p : U → ℝ) (M : ℕ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ)
    (u : U) (hp : ∀ u', 0 ≤ p u') (hκ : ∀ r, 0 ≤ κ r) (hσ : 0 < σSq)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hβ : ∀ r u', 0 < β r u')
    {s : R → ℝ} (hs0 : ∀ r, 0 ≤ s r) (hs1 : ∀ r, s r ≤ 1) :
    deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u) s ≤
      deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ optimalCluster p κ σSq τ β u then 1 else 0) ∧
      (fun r ↦ if r ∈ optimalCluster p κ σSq τ β u then (1 : ℝ) else 0) ∈
        (Set.univ.pi (fun _ : R ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ := by
  have hb_pos : ∀ r, 0 < clusterCoeffB p κ σSq τ β r u :=
    fun r ↦ clusterCoeffB_pos hp hκ hσ hτ0 hτ1 hβ r u
  have hthm1 := theorem1_boxQuadRatio_global_opt (fun r ↦ β r u)
    (fun r ↦ clusterCoeffB p κ σSq τ β r u) (fun r ↦ hβ r u) hb_pos hs0 hs1
  dsimp only at hthm1
  rw [← indicator_optimalCluster_eq_prefixIndicator p κ σSq τ β u] at hthm1
  have h1τ : 0 ≤ p u * (M : ℝ) * (1 - τ ^ 2) :=
    mul_nonneg (mul_nonneg (hp u) (Nat.cast_nonneg M)) (by nlinarith)
  refine ⟨?_, ?_⟩
  · rw [deSiqnrObjective_eq_mul_boxQuadRatio, deSiqnrObjective_eq_mul_boxQuadRatio]
    exact mul_le_mul_of_nonneg_left hthm1.1 h1τ
  · rw [extremePoints_unitCube]
    intro r _; exact hthm1.2 r

/-- Global optimality of `optimalCluster` for the binary clustering problem over `{0, 1}^R`. -/
theorem optimalClustering_global_P1 [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] (p : U → ℝ) (M : ℕ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ)
    (u : U) (hp : ∀ u', 0 ≤ p u') (hκ : ∀ r, 0 ≤ κ r) (hσ : 0 < σSq)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hβ : ∀ r u', 0 < β r u')
    {s : R → ℝ} (hs_bin : ∀ r, s r ∈ ({0, 1} : Set ℝ)) :
    deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u) s ≤
      deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ optimalCluster p κ σSq τ β u then 1 else 0) := by
  have hs0 : ∀ r, 0 ≤ s r := fun r ↦ by
    rcases Set.mem_insert_iff.mp (hs_bin r) with h0 | h1
    · rw [h0]
    · rw [Set.mem_singleton_iff.mp h1]; norm_num
  have hs1 : ∀ r, s r ≤ 1 := fun r ↦ by
    rcases Set.mem_insert_iff.mp (hs_bin r) with h0 | h1
    · rw [h0]; norm_num
    · rw [Set.mem_singleton_iff.mp h1]
  exact (optimalClustering_global_P2 p M κ σSq τ β u hp hκ hσ hτ0 hτ1 hβ hs0 hs1).1

/-- Global optimality of `optimalCluster` for `deSiqnrObjective` among all subsets
`C : Finset R`. -/
theorem optimalClustering_global_finset [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] (p : U → ℝ) (M : ℕ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ)
    (u : U) (hp : ∀ u', 0 ≤ p u') (hκ : ∀ r, 0 ≤ κ r) (hσ : 0 < σSq)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hβ : ∀ r u', 0 < β r u') (C : Finset R) :
    deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ C then 1 else 0) ≤
      deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ optimalCluster p κ σSq τ β u then 1 else 0) :=
  optimalClustering_global_P1 p M κ σSq τ β u hp hκ hσ hτ0 hτ1 hβ
    (fun r ↦ by split_ifs <;> simp)

end ConvexityAndExtremePoints

section BenchmarksAndWitness

variable {R U : Type*}

/-- `β`-Fixed benchmark: select the `k` APs with largest LSFCs `β_{ru}`. -/
def betaFixedCluster [Fintype R] (β : R → U → ℝ) (k : ℕ) (u : U) : Finset R :=
  let e := (Fintype.equivFin R).symm
  let π := (Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦ β (e i) u)).trans e
  Finset.univ.filter fun r ↦ (π.symm r).1 < k

/-- Definitional equality for `betaFixedCluster`. -/
lemma betaFixedCluster_def [Fintype R] (β : R → U → ℝ) (k : ℕ) (u : U) :
    betaFixedCluster β k u =
      let e := (Fintype.equivFin R).symm
      let π := (Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦ β (e i) u)).trans e
      Finset.univ.filter fun r ↦ (π.symm r).1 < k := by
  rfl

@[simp]
lemma mem_betaFixedCluster_iff [Fintype R] (β : R → U → ℝ) (k : ℕ) (u : U) (r : R) :
    r ∈ betaFixedCluster β k u ↔
      ((((Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦
        β ((Fintype.equivFin R).symm i) u)).trans (Fintype.equivFin R).symm).symm r).1 < k) := by
  simp only [betaFixedCluster_def, Finset.mem_filter, Finset.mem_univ, true_and]

lemma betaFixedCluster_nonempty [Fintype R] [Nonempty R] (β : R → U → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (u : U) :
    (betaFixedCluster β k u).Nonempty := by
  let e := (Fintype.equivFin R).symm
  let π := (Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦ β (e i) u)).trans e
  refine ⟨π ⟨0, Fintype.card_pos⟩, (mem_betaFixedCluster_iff β k u _).mpr ?_⟩
  change (π.symm (π ⟨0, Fintype.card_pos⟩)).1 < k
  rw [π.symm_apply_apply]
  exact hk

/-- `Localγ^o`-Fixed benchmark: select the `k` APs with largest single-AP local DE SIQNR
`γ_{u|r}^o`. -/
def localDECluster [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (M : ℕ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ)
    (k : ℕ) (u : U) : Finset R :=
  let localRatio : R → ℝ := fun r ↦
    deSiqnrObjective (p u) M τ (fun r' ↦ β r' u)
      (fun r' ↦ clusterCoeffB p κ σSq τ β r' u) (fun r' ↦ if r' = r then 1 else 0)
  let e := (Fintype.equivFin R).symm
  let π := (Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦ localRatio (e i))).trans e
  Finset.univ.filter fun r ↦ (π.symm r).1 < k

/-- Definitional equality for `localDECluster`. -/
lemma localDECluster_def [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (M : ℕ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (k : ℕ) (u : U) :
    localDECluster p M κ σSq τ β k u =
      let localRatio : R → ℝ := fun r ↦
        deSiqnrObjective (p u) M τ (fun r' ↦ β r' u)
          (fun r' ↦ clusterCoeffB p κ σSq τ β r' u) (fun r' ↦ if r' = r then 1 else 0)
      let e := (Fintype.equivFin R).symm
      let π := (Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦ localRatio (e i))).trans e
      Finset.univ.filter fun r ↦ (π.symm r).1 < k := by
  rfl

lemma mem_localDECluster_iff [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (M : ℕ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (k : ℕ) (u : U) (r : R) :
    r ∈ localDECluster p M κ σSq τ β k u ↔
      ((((Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦
        deSiqnrObjective (p u) M τ (fun r' ↦ β r' u)
          (fun r' ↦ clusterCoeffB p κ σSq τ β r' u)
          (fun r' ↦ if r' = (Fintype.equivFin R).symm i then 1 else 0))).trans
        (Fintype.equivFin R).symm).symm r).1 < k) := by
  simp only [localDECluster_def, Finset.mem_filter, Finset.mem_univ, true_and]

lemma localDECluster_nonempty [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] (p : U → ℝ) (M : ℕ) (κ : R → ℝ) (σSq τ : ℝ)
    (β : R → U → ℝ) {k : ℕ} (hk : 1 ≤ k) (u : U) :
    (localDECluster p M κ σSq τ β k u).Nonempty := by
  let localRatio : R → ℝ := fun r ↦
    deSiqnrObjective (p u) M τ (fun r' ↦ β r' u)
      (fun r' ↦ clusterCoeffB p κ σSq τ β r' u) (fun r' ↦ if r' = r then 1 else 0)
  let e := (Fintype.equivFin R).symm
  let π := (Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦ localRatio (e i))).trans e
  refine ⟨π ⟨0, Fintype.card_pos⟩, (mem_localDECluster_iff p M κ σSq τ β k u _).mpr ?_⟩
  change (π.symm (π ⟨0, Fintype.card_pos⟩)).1 < k
  rw [π.symm_apply_apply]
  exact hk

/-- `Localγ`-Fixed benchmark: select the `k` APs with largest instantaneous single-AP SIQNR
`γ_{u|r}`. -/
def localInstCluster [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] {M : ℕ}
    (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ)
    (k : ℕ) (u : U) : Finset R :=
  let localInst : R → ℝ := fun r ↦ siqnr {r} w hHat noiseCov quantCov Ψtilde p u
  let e := (Fintype.equivFin R).symm
  let π := (Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦ localInst (e i))).trans e
  Finset.univ.filter fun r ↦ (π.symm r).1 < k

/-- Definitional equality for `localInstCluster`. -/
lemma localInstCluster_def [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] {M : ℕ}
    (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (k : ℕ) (u : U) :
    localInstCluster w hHat noiseCov quantCov Ψtilde p k u =
      let localInst : R → ℝ := fun r ↦ siqnr {r} w hHat noiseCov quantCov Ψtilde p u
      let e := (Fintype.equivFin R).symm
      let π := (Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦ localInst (e i))).trans e
      Finset.univ.filter fun r ↦ (π.symm r).1 < k := by
  rfl

@[simp]
lemma mem_localInstCluster_iff [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] {M : ℕ}
    (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (k : ℕ) (u : U) (r : R) :
    r ∈ localInstCluster w hHat noiseCov quantCov Ψtilde p k u ↔
      ((((Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦
        siqnr {(Fintype.equivFin R).symm i} w hHat noiseCov quantCov Ψtilde p u)).trans
        (Fintype.equivFin R).symm).symm r).1 < k) := by
  simp only [localInstCluster_def, Finset.mem_filter, Finset.mem_univ, true_and]

lemma localInstCluster_nonempty [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] {M : ℕ} (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (u : U) :
    (localInstCluster w hHat noiseCov quantCov Ψtilde p k u).Nonempty := by
  let localInst : R → ℝ := fun r ↦ siqnr {r} w hHat noiseCov quantCov Ψtilde p u
  let e := (Fintype.equivFin R).symm
  let π := (Tuple.sortDesc (fun i : Fin (Fintype.card R) ↦ localInst (e i))).trans e
  refine ⟨π ⟨0, Fintype.card_pos⟩, (mem_localInstCluster_iff w hHat noiseCov quantCov Ψtilde p
    k u _).mpr ?_⟩
  change (π.symm (π ⟨0, Fintype.card_pos⟩)).1 < k
  rw [π.symm_apply_apply]
  exact hk

lemma exists_max_instSiqnr [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] {M : ℕ} (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    ∃ C ∈ (Finset.univ.filter fun S : Finset R ↦ S ≠ ∅),
      ∀ S ∈ (Finset.univ.filter fun S : Finset R ↦ S ≠ ∅),
        siqnr S w hHat noiseCov quantCov Ψtilde p u ≤
          siqnr C w hHat noiseCov quantCov Ψtilde p u := by
  refine Finset.exists_max_image _ (fun S ↦ siqnr S w hHat noiseCov quantCov Ψtilde p u) ?_
  exact ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty.ne_empty⟩⟩

/-- `γ`-Optimal benchmark: exhaustive-search maximizer of instantaneous `siqnr` over all
nonempty clusters `C ⊆ R`. -/
def instOptimalCluster [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] {M : ℕ} (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) : Finset R :=
  Classical.choose (exists_max_instSiqnr w hHat noiseCov quantCov Ψtilde p u)

/-- Definitional equality for `instOptimalCluster`. -/
lemma instOptimalCluster_def [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] {M : ℕ} (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    instOptimalCluster w hHat noiseCov quantCov Ψtilde p u =
      Classical.choose (exists_max_instSiqnr w hHat noiseCov quantCov Ψtilde p u) := by
  rfl

lemma instOptimalCluster_nonempty [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] {M : ℕ} (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    (instOptimalCluster w hHat noiseCov quantCov Ψtilde p u).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr
    (Finset.mem_filter.mp
      (Classical.choose_spec (exists_max_instSiqnr w hHat noiseCov quantCov Ψtilde p u)).1).2

/-- Proposed `γ^o`-Optimal clustering scheme. -/
def optimalDECluster [Fintype R] [Nonempty R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) : Finset R :=
  optimalCluster p κ σSq τ β u

/-- Definitional equality for `optimalDECluster`. -/
lemma optimalDECluster_def [Fintype R] [Nonempty R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) :
    optimalDECluster p κ σSq τ β u = optimalCluster p κ σSq τ β u := by
  rfl

lemma mem_optimalDECluster_iff [Fintype R] [Nonempty R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) (r : R) :
    r ∈ optimalDECluster p κ σSq τ β u ↔ r ∈ optimalCluster p κ σSq τ β u :=
  Iff.rfl

lemma optimalDECluster_nonempty [Fintype R] [Nonempty R] [Fintype U] [DecidableEq U]
    (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) :
    (optimalDECluster p κ σSq τ β u).Nonempty :=
  optimalCluster_nonempty p κ σSq τ β u

/-- `optimalDECluster` dominates `betaFixedCluster` on `deSiqnrObjective`. -/
theorem deSiqnrObjective_optimalDECluster_ge_betaFixed [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] (p : U → ℝ) (M : ℕ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ)
    (k : ℕ) (u : U) (hp : ∀ u', 0 ≤ p u') (hκ : ∀ r, 0 ≤ κ r) (hσ : 0 < σSq)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hβ : ∀ r u', 0 < β r u') :
    deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ betaFixedCluster β k u then 1 else 0) ≤
      deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ optimalDECluster p κ σSq τ β u then 1 else 0) :=
  optimalClustering_global_finset p M κ σSq τ β u hp hκ hσ hτ0 hτ1 hβ
    (betaFixedCluster β k u)

/-- `optimalDECluster` dominates `localDECluster` on `deSiqnrObjective`. -/
theorem deSiqnrObjective_optimalDECluster_ge_localDE [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] (p : U → ℝ) (M : ℕ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ)
    (k : ℕ) (u : U) (hp : ∀ u', 0 ≤ p u') (hκ : ∀ r, 0 ≤ κ r) (hσ : 0 < σSq)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hβ : ∀ r u', 0 < β r u') :
    deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ localDECluster p M κ σSq τ β k u then 1 else 0) ≤
      deSiqnrObjective (p u) M τ (fun r ↦ β r u) (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ optimalDECluster p κ σSq τ β u then 1 else 0) :=
  optimalClustering_global_finset p M κ σSq τ β u hp hκ hσ hτ0 hτ1 hβ
    (localDECluster p M κ σSq τ β k u)

/-- `instOptimalCluster` maximizes instantaneous `siqnr` over all nonempty subsets `C ⊆ R`. -/
theorem siqnr_instOptimalCluster_ge [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] {M : ℕ} (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U)
    {C : Finset R} (hC : C.Nonempty) :
    siqnr C w hHat noiseCov quantCov Ψtilde p u ≤
      siqnr (instOptimalCluster w hHat noiseCov quantCov Ψtilde p u)
        w hHat noiseCov quantCov Ψtilde p u :=
  (Classical.choose_spec (exists_max_instSiqnr w hHat noiseCov quantCov Ψtilde p u)).2 C
    (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC.ne_empty⟩)

/-- `instOptimalCluster` dominates `optimalDECluster` on instantaneous `siqnr`. -/
theorem siqnr_instOptimalCluster_ge_optimalDE [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] {M : ℕ} (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) (κ : R → ℝ) (σSq τ : ℝ) (β : R → U → ℝ) (u : U) :
    siqnr (optimalDECluster p κ σSq τ β u) w hHat noiseCov quantCov Ψtilde p u ≤
      siqnr (instOptimalCluster w hHat noiseCov quantCov Ψtilde p u)
        w hHat noiseCov quantCov Ψtilde p u :=
  siqnr_instOptimalCluster_ge w hHat noiseCov quantCov Ψtilde p u
    (optimalDECluster_nonempty p κ σSq τ β u)

/-- `instOptimalCluster` dominates `localInstCluster` on instantaneous `siqnr` for `1 ≤ k`. -/
theorem siqnr_instOptimalCluster_ge_localInst [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] {M : ℕ} (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) {k : ℕ} (hk : 1 ≤ k) (u : U) :
    siqnr (localInstCluster w hHat noiseCov quantCov Ψtilde p k u)
        w hHat noiseCov quantCov Ψtilde p u ≤
      siqnr (instOptimalCluster w hHat noiseCov quantCov Ψtilde p u)
        w hHat noiseCov quantCov Ψtilde p u :=
  siqnr_instOptimalCluster_ge w hHat noiseCov quantCov Ψtilde p u
    (localInstCluster_nonempty w hHat noiseCov quantCov Ψtilde p hk u)

/-- `instOptimalCluster` dominates `betaFixedCluster` on instantaneous `siqnr` for `1 ≤ k`. -/
theorem siqnr_instOptimalCluster_ge_betaFixed [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] {M : ℕ} (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) (β : R → U → ℝ) {k : ℕ} (hk : 1 ≤ k) (u : U) :
    siqnr (betaFixedCluster β k u) w hHat noiseCov quantCov Ψtilde p u ≤
      siqnr (instOptimalCluster w hHat noiseCov quantCov Ψtilde p u)
        w hHat noiseCov quantCov Ψtilde p u :=
  siqnr_instOptimalCluster_ge w hHat noiseCov quantCov Ψtilde p u
    (betaFixedCluster_nonempty β hk u)

/-- Rate optimality of `optimalDECluster` among all serving clusters `C ⊆ R` under AWGN and
spatially uncorrelated channels. -/
theorem rateDE_optimalDECluster_ge [Fintype R] [Nonempty R]
    [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R) (κ : R → ℝ) (p : U → ℝ)
    (β : R → U → ℝ) (σSq τ : ℝ) (u : U)
    (hM : 0 < M) (hp : ∀ u', 0 ≤ p u') (hκ : ∀ r, 0 ≤ κ r) (hσ : 0 < σSq)
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hβ : ∀ r u', 0 < β r u') :
    let noiseCov : R → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ (σSq : ℂ) • 1
    let Ψ : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ (((1 - τ ^ 2) * β r u' : ℝ) : ℂ) • 1
    let Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ ((τ ^ 2 * β r u' : ℝ) : ℂ) • 1
    rateDE M C Ψ Ψtilde κ noiseCov p u ≤
      rateDE M (optimalDECluster p κ σSq τ β u) Ψ Ψtilde κ noiseCov p u := by
  classical
  dsimp only
  set noiseCov : R → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ (σSq : ℂ) • 1
  set Ψ : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ (((1 - τ ^ 2) * β r u' : ℝ) : ℂ) • 1
  set Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ ((τ ^ 2 * β r u' : ℝ) : ℂ) • 1
  have hb_nn : ∀ r, 0 ≤ clusterCoeffB p κ σSq τ β r u :=
    fun r ↦ (clusterCoeffB_pos hp hκ hσ hτ0 hτ1.le hβ r u).le
  have hopt_eq : siqnrDE M (optimalDECluster p κ σSq τ β u) Ψ Ψtilde κ noiseCov p u =
      deSiqnrObjective (p u) M τ (fun r ↦ β r u)
        (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ optimalDECluster p κ σSq τ β u then 1 else 0) :=
    siqnrDE_awgn_uncorrelated_eq M (optimalDECluster p κ σSq τ β u) κ p β σSq τ u
      hM hτ0 hτ1 (optimalDECluster_nonempty p κ σSq τ β u)
  have hopt_nn : 0 ≤ siqnrDE M (optimalDECluster p κ σSq τ β u) Ψ Ψtilde κ noiseCov p u := by
    rw [hopt_eq]
    exact deSiqnrObjective_nonneg (hp u) hτ0 hτ1.le hb_nn (fun r ↦ by split_ifs <;> norm_num)
  rw [rateDE_def, rateDE_def, achievableRate_def, achievableRate_def]
  by_cases hC : C.Nonempty
  · have hC_eq : siqnrDE M C Ψ Ψtilde κ noiseCov p u =
        deSiqnrObjective (p u) M τ (fun r ↦ β r u)
          (fun r ↦ clusterCoeffB p κ σSq τ β r u) (fun r ↦ if r ∈ C then 1 else 0) :=
      siqnrDE_awgn_uncorrelated_eq M C κ p β σSq τ u hM hτ0 hτ1 hC
    have hC_nn : 0 ≤ siqnrDE M C Ψ Ψtilde κ noiseCov p u := by
      rw [hC_eq]
      exact deSiqnrObjective_nonneg (hp u) hτ0 hτ1.le hb_nn (fun r ↦ by split_ifs <;> norm_num)
    have hle : siqnrDE M C Ψ Ψtilde κ noiseCov p u ≤
        siqnrDE M (optimalDECluster p κ σSq τ β u) Ψ Ψtilde κ noiseCov p u := by
      rw [hC_eq, hopt_eq]
      exact optimalClustering_global_finset p M κ σSq τ β u hp hκ hσ hτ0 hτ1.le hβ C
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC, siqnrDE_empty, add_zero, Real.logb_one]
    exact Real.logb_nonneg (by norm_num) (by linarith)

/-- `optimalDECluster` achieves the globally optimal achievable DE rate `achievableRate`
under AWGN and spatially uncorrelated channels. -/
theorem optimalDECluster_achieve_rate [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype U] [DecidableEq U] (M : ℕ) (κ : R → ℝ) (p : U → ℝ)
    (β : R → U → ℝ) (σSq τ : ℝ) (u : U)
    (hM : 0 < M) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    let noiseCov : R → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ (σSq : ℂ) • 1
    let Ψ : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ (((1 - τ ^ 2) * β r u' : ℝ) : ℂ) • 1
    let Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦ ((τ ^ 2 * β r u' : ℝ) : ℂ) • 1
    rateDE M (optimalDECluster p κ σSq τ β u) Ψ Ψtilde κ noiseCov p u =
      achievableRate (deSiqnrObjective (p u) M τ (fun r ↦ β r u)
        (fun r ↦ clusterCoeffB p κ σSq τ β r u)
        (fun r ↦ if r ∈ optimalDECluster p κ σSq τ β u then 1 else 0)) := by
  dsimp only
  rw [rateDE_def]
  exact congrArg achievableRate
    (siqnrDE_awgn_uncorrelated_eq M (optimalDECluster p κ σSq τ β u) κ p β σSq τ u
      hM hτ0 hτ1 (optimalDECluster_nonempty p κ σSq τ β u))

private lemma witness_betaFixedCluster_val (β : Fin 3 → Fin 2 → ℝ) (p : Fin 2 → ℝ)
    (κ : Fin 3 → ℝ) (σSq τ : ℝ) (M : ℕ) (hβ00 : β 0 0 = 4) (hβ10 : β 1 0 = 2) (hβ20 : β 2 0 = 3)
    (hp : p = fun _ ↦ 1) (hτ : τ = 0) (hM : M = 4)
    (hb0 : clusterCoeffB p κ σSq τ β 0 0 = 48)
    (hb2 : clusterCoeffB p κ σSq τ β 2 0 = 96) :
    deSiqnrObjective (p 0) M τ (fun r ↦ β r 0) (fun r ↦ clusterCoeffB p κ σSq τ β r 0)
      (fun r ↦ if r ∈ betaFixedCluster β 2 0 then 1 else 0) = 49 / 36 := by
  let e := (Fintype.equivFin (Fin 3)).symm
  let πβ := (Tuple.sortDesc (fun i : Fin (Fintype.card (Fin 3)) ↦ β (e i) 0)).trans e
  have hβ_anti : Antitone (fun i ↦ β (πβ i) 0) :=
    Tuple.antitone_sortDesc (fun i : Fin (Fintype.card (Fin 3)) ↦ β (e i) 0)
  have h0v : ((0 : Fin (Fintype.card (Fin 3))) : ℕ) = 0 := by decide
  have h1v : ((1 : Fin (Fintype.card (Fin 3))) : ℕ) = 1 := by decide
  have hπβ0 : πβ 0 = 0 := by
    have hle : β 0 0 ≤ β (πβ 0) 0 := by simpa [πβ] using hβ_anti (Fin.zero_le (πβ.symm 0))
    rcases (show (πβ 0).1 = 0 ∨ (πβ 0).1 = 1 ∨ (πβ 0).1 = 2 by omega) with h | h | h
    · exact Fin.ext h
    · have h1 : πβ 0 = 1 := Fin.ext h; rw [h1, hβ00, hβ10] at hle; norm_num at hle
    · have h2 : πβ 0 = 2 := Fin.ext h; rw [h2, hβ00, hβ20] at hle; norm_num at hle
  have hπβ1 : πβ 1 = 2 := by
    have hne0 : πβ 1 ≠ 0 := fun h ↦ absurd (πβ.injective (h.trans hπβ0.symm)) (by decide)
    have hsym2_ne0 : (πβ.symm 2).1 ≠ 0 := fun h ↦ by
      have hs : πβ.symm 2 = 0 := Fin.ext (h.trans h0v.symm)
      have h20 : (2 : Fin 3) = 0 := by rw [← πβ.apply_symm_apply 2, hs, hπβ0]
      exact absurd h20 (by decide)
    have h1_le : (1 : Fin (Fintype.card (Fin 3))) ≤ πβ.symm 2 := by
      rw [Fin.le_def, h1v]; exact Nat.pos_of_ne_zero hsym2_ne0
    have hle : β 2 0 ≤ β (πβ 1) 0 := by simpa [πβ] using hβ_anti h1_le
    rcases (show (πβ 1).1 = 0 ∨ (πβ 1).1 = 1 ∨ (πβ 1).1 = 2 by omega) with h | h | h
    · exact absurd (Fin.ext h) hne0
    · have h1 : πβ 1 = 1 := Fin.ext h; rw [h1, hβ10, hβ20] at hle; norm_num at hle
    · exact Fin.ext h
  have hπβ2 : πβ 2 = 1 := by
    have hne0 : πβ 2 ≠ 0 := fun h ↦ absurd (πβ.injective (h.trans hπβ0.symm)) (by decide)
    have hne2 : πβ 2 ≠ 2 := fun h ↦ absurd (πβ.injective (h.trans hπβ1.symm)) (by decide)
    generalize hx : πβ 2 = x at hne0 hne2; fin_cases x <;> simp_all
  have hβ_fixed_eq : betaFixedCluster β 2 0 = ({0, 2} : Finset (Fin 3)) := by
    rw [betaFixedCluster_def]
    change Finset.univ.filter (fun r ↦ (πβ.symm r).1 < 2) = {0, 2}
    have hs0 : πβ.symm 0 = 0 := πβ.symm_apply_eq.mpr hπβ0.symm
    have hs1 : πβ.symm 1 = 2 := πβ.symm_apply_eq.mpr hπβ2.symm
    have hs2 : πβ.symm 2 = 1 := πβ.symm_apply_eq.mpr hπβ1.symm
    ext r; rw [Finset.mem_filter]; fin_cases r <;> simp [hs0, hs1, hs2]
  have hsa : ∑ r : Fin 3, β r 0 * (if r ∈ ({0, 2} : Finset (Fin 3)) then 1 else 0) = 7 := by
    simp [Fin.sum_univ_three, hβ00, hβ20]; norm_num
  have hsb : ∑ r : Fin 3, clusterCoeffB p κ σSq τ β r 0 *
      (if r ∈ ({0, 2} : Finset (Fin 3)) then 1 else 0) = 144 := by
    rw [Fin.sum_univ_three,
      ite_eq_left (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))),
      ite_eq_right (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3))),
      ite_eq_left (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))), hb0, hb2]
    norm_num
  rw [hβ_fixed_eq, deSiqnrObjective_apply, ite_eq_right (by rw [hsb]; norm_num), hsa, hsb]
  simp [hp, hM, hτ]; norm_num

/-- Concrete 3-AP, 2-UE numerical witness demonstrating that `optimalDECluster` selects a strict
nontrivial serving subset `{0, 1}` when AP `2` experiences strong multi-user interference and
distortion, strictly outperforming full cooperation and `β`-Fixed clustering. -/
theorem exists_strict_subset_optimal_witness :
    ∃ (β : Fin 3 → Fin 2 → ℝ) (p : Fin 2 → ℝ) (κ : Fin 3 → ℝ) (σSq τ : ℝ) (M : ℕ),
      0 < M ∧ 0 ≤ τ ∧ τ < 1 ∧ 0 < σSq ∧ (∀ u, 0 < p u) ∧ (∀ r, 0 ≤ κ r) ∧
      (∀ r u, 0 < β r u) ∧
      optimalDECluster p κ σSq τ β 0 ≠ ∅ ∧
      optimalDECluster p κ σSq τ β 0 ≠ Finset.univ ∧
      optimalDECluster p κ σSq τ β 0 = ({0, 1} : Finset (Fin 3)) ∧
      deSiqnrObjective (p 0) M τ (fun r ↦ β r 0)
          (fun r ↦ clusterCoeffB p κ σSq τ β r 0)
          (fun r ↦ if r ∈ (Finset.univ : Finset (Fin 3)) then 1 else 0) <
        deSiqnrObjective (p 0) M τ (fun r ↦ β r 0)
          (fun r ↦ clusterCoeffB p κ σSq τ β r 0)
          (fun r ↦ if r ∈ optimalDECluster p κ σSq τ β 0 then 1 else 0) ∧
      deSiqnrObjective (p 0) M τ (fun r ↦ β r 0)
          (fun r ↦ clusterCoeffB p κ σSq τ β r 0)
          (fun r ↦ if r ∈ betaFixedCluster β 2 0 then 1 else 0) <
        deSiqnrObjective (p 0) M τ (fun r ↦ β r 0)
          (fun r ↦ clusterCoeffB p κ σSq τ β r 0)
          (fun r ↦ if r ∈ optimalDECluster p κ σSq τ β 0 then 1 else 0) := by
  let β : Fin 3 → Fin 2 → ℝ := ![ ![4, 1], ![2, 4], ![3, 12] ]
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let κ : Fin 3 → ℝ := fun _ ↦ 1
  let σSq : ℝ := 1
  let τ : ℝ := 0
  let M : ℕ := 4
  have hβ_pos : ∀ r u, 0 < β r u := fun r u ↦ by
    fin_cases r <;> fin_cases u <;> norm_num [β]
  refine ⟨β, p, κ, σSq, τ, M, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, hβ_pos, ?_⟩
  let a : Fin 3 → ℝ := fun r ↦ β r 0
  let b : Fin 3 → ℝ := fun r ↦ clusterCoeffB p κ σSq τ β r 0
  have ha0 : a 0 = 4 := rfl
  have ha1 : a 1 = 2 := rfl
  have ha2 : a 2 = 3 := rfl
  have hb_eval : ∀ r : Fin 3, b r =
      2 * β r 0 + 2 * (β r 0) ^ 2 + 2 * β r 0 * β r 1 := fun r ↦ by
    simp only [b, clusterCoeffB_apply, Fin.sum_univ_two, Finset.erase_eq,
      Finset.sum_sdiff_eq_sub, Finset.subset_univ, Finset.sum_singleton, p, κ, σSq, τ]
    ring
  have hb0 : b 0 = 48 := by rw [hb_eval]; norm_num [β]
  have hb1 : b 1 = 28 := by rw [hb_eval]; norm_num [β]
  have hb2 : b 2 = 96 := by rw [hb_eval]; norm_num [β]
  have ha_fn : ∀ r : Fin 3, a r = if r.1 = 0 then 4 else if r.1 = 1 then 2 else 3 := fun r ↦ by
    fin_cases r <;> rfl
  have hb_fn : ∀ r : Fin 3,
      b r = if r.1 = 0 then 48 else if r.1 = 1 then 28 else 96 := fun r ↦ by
    fin_cases r <;> simp [hb0, hb1, hb2]
  let π := ratioSortingPerm a b
  have hρ_mono : Monotone (fun i ↦ b (π i) / a (π i)) := monotone_ratioSortingPerm a b
  have hρ_strict : ∀ x y : Fin 3, b x / a x ≤ b y / a y → x ≤ y := fun x y hxy ↦ by
    rw [hb_fn x, ha_fn x, hb_fn y, ha_fn y] at hxy
    fin_cases x <;> fin_cases y <;> first | decide | (exfalso; norm_num at hxy)
  have hπ_mono : ∀ i j : Fin 3, i < j → π i < π j := fun i j hij ↦
    lt_of_le_of_ne (hρ_strict (π i) (π j) (hρ_mono hij.le)) (π.injective.ne hij.ne)
  have h01 : (π 0).1 < (π 1).1 := hπ_mono 0 1 (by decide)
  have h12 : (π 1).1 < (π 2).1 := hπ_mono 1 2 (by decide)
  have hπ0 : π 0 = 0 := Fin.ext (by omega)
  have hπ1 : π 1 = 1 := Fin.ext (by omega)
  have hπ2 : π 2 = 2 := Fin.ext (by omega)
  have hπ_symm : ∀ r : Fin 3, (π.symm r).1 = r.1 := fun r ↦ by
    have ha_i : π r = r := by fin_cases r <;> assumption
    rw [π.symm_apply_eq.mpr ha_i.symm]
  have h0v : ((0 : Fin (Fintype.card (Fin 3))) : ℕ) = 0 := by decide
  have h1v : ((1 : Fin (Fintype.card (Fin 3))) : ℕ) = 1 := by decide
  have h2v : ((2 : Fin (Fintype.card (Fin 3))) : ℕ) = 2 := by decide
  have hsum3 : ∀ f : Fin (Fintype.card (Fin 3)) → ℝ, ∑ i, f i = f 0 + f 1 + f 2 := fun f ↦ by
    rw [show (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have hA_eq : ∀ k, prefixA a π k = (if 0 < k then a (π 0) else 0) +
      (if 1 < k then a (π 1) else 0) + (if 2 < k then a (π 2) else 0) := fun k ↦ by
    rw [prefixA_apply, hsum3]; simp only [h0v, h1v, h2v]
  have hB_eq : ∀ k, prefixB b π k = (if 0 < k then b (π 0) else 0) +
      (if 1 < k then b (π 1) else 0) + (if 2 < k then b (π 2) else 0) := fun k ↦ by
    rw [prefixB_apply, hsum3]; simp only [h0v, h1v, h2v]
  have hA1 : prefixA a π 1 = 4 := by rw [hA_eq, hπ0, ha0]; norm_num
  have hA2 : prefixA a π 2 = 6 := by rw [hA_eq, hπ0, hπ1, ha0, ha1]; norm_num
  have hA3 : prefixA a π 3 = 9 := by rw [hA_eq, hπ0, hπ1, hπ2, ha0, ha1, ha2]; norm_num
  have hB1 : prefixB b π 1 = 48 := by rw [hB_eq, hπ0, hb0]; norm_num
  have hB2 : prefixB b π 2 = 76 := by rw [hB_eq, hπ0, hπ1, hb0, hb1]; norm_num
  have hB3 : prefixB b π 3 = 172 := by rw [hB_eq, hπ0, hπ1, hπ2, hb0, hb1, hb2]; norm_num
  have hk_mem := optimalPrefixIndex_mem a b π
  rw [Fintype.card_fin, Finset.mem_Icc] at hk_mem
  have hk2 : optimalPrefixIndex a b π = 2 := by
    have hge2 := optimalPrefixIndex_ge a b π (j := 2) (by simp)
    rcases (show optimalPrefixIndex a b π = 1 ∨ optimalPrefixIndex a b π = 2 ∨
        optimalPrefixIndex a b π = 3 by omega) with hk | hk | hk
    · rw [hk, hA1, hB1, hA2, hB2] at hge2; norm_num at hge2
    · exact hk
    · rw [hk, hA3, hB3, hA2, hB2] at hge2; norm_num at hge2
  have hopt_eq : optimalDECluster p κ σSq τ β 0 = ({0, 1} : Finset (Fin 3)) := by
    rw [optimalDECluster_def, optimalCluster_def]; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    change (π.symm r).1 < optimalPrefixIndex a b π ↔ r = 0 ∨ r = 1
    rw [hπ_symm r, hk2]; fin_cases r <;> decide
  have eval_obj : ∀ C : Finset (Fin 3),
      (∑ r, b r * (if r ∈ C then 1 else 0)) ≠ 0 →
      deSiqnrObjective (p 0) M τ a b (fun r ↦ if r ∈ C then 1 else 0) =
        4 * (∑ r, a r * (if r ∈ C then 1 else 0)) ^ 2 /
          (∑ r, b r * (if r ∈ C then 1 else 0)) := fun C hne ↦ by
    rw [deSiqnrObjective_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp [p, M, τ]
  have h_opt_val : deSiqnrObjective (p 0) M τ a b
      (fun r ↦ if r ∈ optimalDECluster p κ σSq τ β 0 then 1 else 0) = 36 / 19 := by
    have hsa : ∑ r : Fin 3, a r * (if r ∈ ({0, 1} : Finset (Fin 3)) then 1 else 0) = 6 := by
      simp [Fin.sum_univ_three, ha0, ha1]; norm_num
    have hsb : ∑ r : Fin 3, b r * (if r ∈ ({0, 1} : Finset (Fin 3)) then 1 else 0) = 76 := by
      simp [Fin.sum_univ_three, hb0, hb1]; norm_num
    rw [hopt_eq, eval_obj _ (by rw [hsb]; norm_num), hsa, hsb]; norm_num
  have h_univ_val : deSiqnrObjective (p 0) M τ a b
      (fun r ↦ if r ∈ (Finset.univ : Finset (Fin 3)) then 1 else 0) = 81 / 43 := by
    have hsa : ∑ r : Fin 3, a r * (if r ∈ (Finset.univ : Finset (Fin 3)) then 1 else 0) = 9 := by
      simp [Fin.sum_univ_three, ha0, ha1, ha2]; norm_num
    have hsb : ∑ r : Fin 3, b r * (if r ∈ (Finset.univ : Finset (Fin 3)) then 1 else 0) = 172 := by
      simp [Fin.sum_univ_three, hb0, hb1, hb2]; norm_num
    rw [eval_obj _ (by rw [hsb]; norm_num), hsa, hsb]; norm_num
  have h_bf_val := witness_betaFixedCluster_val β p κ σSq τ M ha0 ha1 ha2 rfl rfl rfl
    hb0 hb2
  refine ⟨?_, ?_, hopt_eq, ?_, ?_⟩
  · rw [hopt_eq]; decide
  · rw [hopt_eq]; decide
  · change deSiqnrObjective (p 0) M τ a b _ < deSiqnrObjective (p 0) M τ a b _
    rw [h_univ_val, h_opt_val]; norm_num
  · change deSiqnrObjective (p 0) M τ a b _ < deSiqnrObjective (p 0) M τ a b _
    rw [h_bf_val, h_opt_val]; norm_num

end BenchmarksAndWitness

end Papers.arxiv_2610_04776
