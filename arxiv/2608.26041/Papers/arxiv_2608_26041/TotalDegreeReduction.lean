module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Fang, Feng Guo, Aman Mishra, P.
   Muthukumar, "Critical Norm Profiles for Finite-Prime Composition Operators on the Hardy Space
   of Dirichlet Series", arXiv:2608.26041 (v1), https://arxiv.org/abs/2608.26041. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2608_26041.WeightedHankel
public import Papers.arxiv_2608_26041.CoefficientRealization
public import Papers.arxiv_2608_26041.CriticalLimit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Total-Degree Hankel Reduction, Discrete Convolution Decay, and Compactness

This module formalizes the total-degree structure of the multivariate critical Hankel operator
$\mathcal{H}_{\boldsymbol{\rho}}$ on $\ell^2(\mathbb{N}_0^d)$ for $\boldsymbol{\rho} \in B_d$,
its unitary reduction to one-dimensional reduced Hankel operators on $\ell^2(\mathbb{N}_0)$,
the diagonal–Hankel factorization $B_{\boldsymbol{\rho}} =
D_{\boldsymbol{\rho}} H_{R_{\boldsymbol{\rho}}/2} D_{\boldsymbol{\rho}}$, the $\ell^2(\mathbb{Z}^d)$
iterated discrete convolution representation and asymptotic decay of $c_N(\boldsymbol{\rho})$, and
compactness of $D_{\boldsymbol{\rho}}$ and $\mathcal{H}_{\boldsymbol{\rho}}$ whenever at least two
prime weights are strictly positive, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.26041».boundaryLayerNorm`, `Papers.«arxiv-2608.26041».boundaryLayerNorm_le`,
  `Papers.«arxiv-2608.26041».boundaryLayerNorm_eq_iff`,
  `Papers.«arxiv-2608.26041».boundaryLayerNorm_eq_iff_card_le_one`: degree-$N$ boundary layer norm
  $h_N(\boldsymbol{\rho})$, multinomial bound, and equality characterization.
- `Papers.«arxiv-2608.26041».collisionRatio`, `Papers.«arxiv-2608.26041».collisionDiagOp`,
  `Papers.«arxiv-2608.26041».signedReducedHankelOp`, `Papers.«arxiv-2608.26041».reducedHankelOp`:
  collision ratios $c_N(\boldsymbol{\rho})$, positive contraction $D_{\boldsymbol{\rho}}$, and
  reduced Hankel operators $\widetilde{B}_{\boldsymbol{\rho}}$ and $B_{\boldsymbol{\rho}}$.
- `Papers.«arxiv-2608.26041».multivariateHankelOp_unitaryEquiv_signedReducedHankelOp`,
  `Papers.«arxiv-2608.26041».reducedHankelOp_eq_parityUnitary_conj`,
  `Papers.«arxiv-2608.26041».reducedHankelOp_eq_collisionDiagOp_conj`,
  `Papers.«arxiv-2608.26041».norm_multivariateHankelOp_eq_norm_reducedHankelOp`: unitary reduction,
  parity conjugation, diagonal–Hankel factorization, and operator-norm identity.
- `Papers.«arxiv-2608.26041».finsuppToLpZd`, `Papers.«arxiv-2608.26041».zdConv`,
  `Papers.«arxiv-2608.26041».zdIterConv`, `Papers.«arxiv-2608.26041».primeStepWeight`,
  `Papers.«arxiv-2608.26041».collisionRatio_eq_norm_zdIterConv`,
  `Papers.«arxiv-2608.26041».tendsto_collisionRatio_zero_of_two_pos`: discrete convolution on
  $\mathbb{Z}^d$, $c_N(\boldsymbol{\rho}) = \|\nu_{\boldsymbol{\rho}}^{*N}\|_{\ell^2}$, and decay.
- `Papers.«arxiv-2608.26041».isCompactOperator_collisionDiagOp`,
  `Papers.«arxiv-2608.26041».isCompactOperator_multivariateHankelOp`,
  `Papers.«arxiv-2608.26041».twoPrimeBenchmarkRho`: compactness for multi-prime symbols and
  two-prime benchmark witness.

## Source correspondence

In `arXiv:2608.26041v1` (`Affine26Aug2026.tex`, Section 3):
- Lemma 3.8 and Equation (3.6) (lines 1783–1877): `boundaryLayerNorm`, `sq_boundaryLayerNorm`,
  `boundaryLayerNorm_le`, `boundaryLayerNorm_eq_iff`, `boundaryLayerNorm_eq_iff_card_le_one`.
- Diagonal normalization (lines 1878–1898): `collisionRatio`, `collisionDiagOp`,
  `isSelfAdjoint_collisionDiagOp`, `isPositive_collisionDiagOp`, `norm_collisionDiagOp_le_one`.
- Theorem 3.9 (lines 1899–2082): `signedReducedHankelOp`, `reducedHankelOp`,
  `multivariateHankelOp_unitaryEquiv_signedReducedHankelOp`,
  `reducedHankelOp_eq_parityUnitary_conj`, `reducedHankelOp_eq_collisionDiagOp_conj`,
  `norm_multivariateHankelOp_eq_norm_reducedHankelOp`.
- Proposition 3.10 and Equation (3.7) (lines 2091–2263): `finsuppToLpZd`, `zdConv`, `zdIterConv`,
  `primeStepWeight`, `collisionRatio_eq_norm_zdIterConv`, `tendsto_collisionRatio_zero_of_two_pos`.
- Compactness consequences (lines 2268–2283): `isCompactOperator_collisionDiagOp`,
  `isCompactOperator_reducedHankelOp`, `isCompactOperator_signedReducedHankelOp`,
  `isCompactOperator_multivariateHankelOp`.

## Formalization notes

None.
-/

public section
noncomputable section
open Complex Filter Finset Metric Real Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2608_26041

/-! ### 1. Boundary Layer Norm `h_N(ρ)` and Multinomial Comparison -/

/-- Homogeneous total-degree-$N$ boundary layer norm
$h_N(\boldsymbol{\rho}) = (\sum_{|\alpha| = N} (\alpha!)^{-2}
\prod_{j=1}^d (\rho_j / 2)^{2\alpha_j})^{1/2}$. -/
def boundaryLayerNorm {d : ℕ} (ρ : Fin d → ℝ) (N : ℕ) : ℝ :=
  √(∑ α ∈ multiDegFinset d N, (1 / (multiFact α : ℝ) ^ 2) * multiPow ((1 / 2 : ℝ) • ρ) (α + α))

/-- Unfolding lemma for `boundaryLayerNorm`. -/
theorem boundaryLayerNorm_def {d : ℕ} (ρ : Fin d → ℝ) (N : ℕ) :
    boundaryLayerNorm ρ N = √(∑ α ∈ multiDegFinset d N,
      (1 / (multiFact α : ℝ) ^ 2) * multiPow ((1 / 2 : ℝ) • ρ) (α + α)) := by rfl

/-- `boundaryLayerNorm ρ N` is nonnegative for all `ρ` and `N`. -/
theorem boundaryLayerNorm_nonneg {d : ℕ} (ρ : Fin d → ℝ) (N : ℕ) : 0 ≤ boundaryLayerNorm ρ N :=
  Real.sqrt_nonneg _

/-- Exact square formula for `boundaryLayerNorm`. -/
theorem sq_boundaryLayerNorm {d : ℕ} (ρ : Fin d → ℝ) (N : ℕ) :
    boundaryLayerNorm ρ N ^ 2 = ∑ α ∈ multiDegFinset d N,
      (1 / (multiFact α : ℝ) ^ 2) * multiPow ((1 / 2 : ℝ) • ρ) (α + α) :=
  Real.sq_sqrt <| Finset.sum_nonneg fun α _ ↦ by rw [multiPow_add, ← sq]; positivity

private def boundaryLayerWeight {d : ℕ} (ρ : Fin d → ℝ) (α : Fin d → ℕ) : ℝ :=
  multiPow ((1 / 2 : ℝ) • ρ) α / (multiFact α : ℝ)
private lemma boundaryLayerWeight_nonneg {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (α : Fin d → ℕ) : 0 ≤ boundaryLayerWeight ρ α :=
  div_nonneg (multiPow_nonneg (fun j ↦ by
    have hj := ((mem_normSimplex_iff.mp hρ).1 j).1
    simp only [Pi.smul_apply, smul_eq_mul]; positivity) α) (Nat.cast_nonneg _)
private lemma sq_boundaryLayerWeight_eq_term {d : ℕ} (ρ : Fin d → ℝ) (α : Fin d → ℕ) :
    boundaryLayerWeight ρ α ^ 2 =
      (1 / (multiFact α : ℝ) ^ 2) * multiPow ((1 / 2 : ℝ) • ρ) (α + α) := by
  dsimp only [boundaryLayerWeight]; rw [multiPow_add]; ring
private lemma sq_boundaryLayerNorm_eq_sum_weight_sq {d : ℕ} (ρ : Fin d → ℝ) (N : ℕ) :
    boundaryLayerNorm ρ N ^ 2 = ∑ α ∈ multiDegFinset d N, boundaryLayerWeight ρ α ^ 2 := by
  rw [sq_boundaryLayerNorm]
  exact Finset.sum_congr rfl fun α _ ↦ (sq_boundaryLayerWeight_eq_term ρ α).symm
private lemma sum_boundaryLayerWeight_eq {d : ℕ} (ρ : Fin d → ℝ) (N : ℕ) :
    ∑ α ∈ multiDegFinset d N, boundaryLayerWeight ρ α =
      (totalMass ρ / 2) ^ N / (N.factorial : ℝ) := by
  have hset : Finset.filter (fun α : Fin d → ℕ ↦ multiDeg α = N)
      (Fintype.piFinset fun _ ↦ Finset.range (N + 1)) = multiDegFinset d N := by
    ext α; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      mem_multiDegFinset_iff]
    refine ⟨And.right, fun hN ↦ ⟨fun j ↦ ?_, hN⟩⟩
    have hj := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α i)) (Finset.mem_univ j)
    rw [← multiDeg_def, hN] at hj; omega
  have hpow := sum_multiDeg_eq_pow ((1 / 2 : ℝ) • ρ) N
  rw [hset, show ∑ j : Fin d, (((1 / 2 : ℝ) • ρ) j) = totalMass ρ / 2 by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← totalMass_def]; ring] at hpow
  have hfN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [eq_div_iff hfN, hpow, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [boundaryLayerWeight]
  have hfα : (multiFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos α).ne'
  field_simp [hfN, hfα]

/-- At degree `N = 0`, `boundaryLayerNorm ρ 0 = 1`. -/
@[simp] theorem boundaryLayerNorm_zero {d : ℕ} (ρ : Fin d → ℝ) : boundaryLayerNorm ρ 0 = 1 := by
  rw [boundaryLayerNorm_def, show multiDegFinset d 0 = {0} by
    ext α; simp only [mem_multiDegFinset_iff, Finset.mem_singleton, multiDeg_def,
      Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    exact ⟨funext, fun h j ↦ by rw [h]; rfl⟩, Finset.sum_singleton]
  simp [multiFact_zero, multiPow_zero]

private lemma boundaryLayerNorm_zero_vec {d : ℕ} (N : ℕ) :
    boundaryLayerNorm (0 : Fin d → ℝ) N = if N = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [ite_eq_right hN.ne', boundaryLayerNorm_def, smul_zero, Finset.sum_eq_zero fun α hα ↦ by
      rw [mem_multiDegFinset_iff, multiDeg_def] at hα
      obtain ⟨j, hj⟩ : ∃ j : Fin d, α j ≠ 0 := by
        by_contra! hall; have : ∑ i : Fin d, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i; omega
      rw [multiPow_def, Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow (by simp [hj])),
        mul_zero], Real.sqrt_zero]

/-- For every $\boldsymbol{\rho} \in B_d$ and $N \ge 0$,
$h_N(\boldsymbol{\rho}) \le \frac{(R_{\boldsymbol{\rho}} / 2)^N}{N!}$. -/
theorem boundaryLayerNorm_le {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d) (N : ℕ) :
    boundaryLayerNorm ρ N ≤ (totalMass ρ / 2) ^ N / (N.factorial : ℝ) := by
  have hsq : boundaryLayerNorm ρ N ^ 2 ≤ ((totalMass ρ / 2) ^ N / (N.factorial : ℝ)) ^ 2 := by
    rw [sq_boundaryLayerNorm_eq_sum_weight_sq, ← sum_boundaryLayerWeight_eq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ ↦ boundaryLayerWeight_nonneg hρ α
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (boundaryLayerNorm_nonneg ρ N), Real.sqrt_sq
    (div_nonneg (pow_nonneg (div_nonneg (totalMass_nonneg hρ) zero_le_two) N)
      (Nat.cast_nonneg _))] at hs

/-- For $\boldsymbol{\rho} \in B_d$ and $N \ge 1$, equality
$h_N(\boldsymbol{\rho}) = \frac{(R_{\boldsymbol{\rho}} / 2)^N}{N!}$ holds iff at most one
coordinate of $\boldsymbol{\rho}$ is nonzero. -/
theorem boundaryLayerNorm_eq_iff {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    {N : ℕ} (hN : 1 ≤ N) : boundaryLayerNorm ρ N = (totalMass ρ / 2) ^ N / (N.factorial : ℝ) ↔
      ∀ i j : Fin d, ρ i ≠ 0 → ρ j ≠ 0 → i = j := by
  have hrhs_nn : 0 ≤ (totalMass ρ / 2) ^ N / (N.factorial : ℝ) :=
    div_nonneg (pow_nonneg (div_nonneg (totalMass_nonneg hρ) zero_le_two) N) (Nat.cast_nonneg _)
  refine ⟨fun heq i j hi hj ↦ ?_, fun hsupp ↦ ?_⟩
  · by_contra hij
    have hsq_eq : ∑ α ∈ multiDegFinset d N, boundaryLayerWeight ρ α ^ 2 =
        (∑ α ∈ multiDegFinset d N, boundaryLayerWeight ρ α) ^ 2 := by
      rw [← sq_boundaryLayerNorm_eq_sum_weight_sq, sum_boundaryLayerWeight_eq, heq]
    have hri : 0 < ρ i := lt_of_le_of_ne ((mem_normSimplex_iff.mp hρ).1 i).1 (Ne.symm hi)
    have hrj : 0 < ρ j := lt_of_le_of_ne ((mem_normSimplex_iff.mp hρ).1 j).1 (Ne.symm hj)
    let α₁ : Fin d → ℕ := Pi.single i N; let α₂ : Fin d → ℕ := Pi.single j N
    have hα₁_mem : α₁ ∈ multiDegFinset d N := mem_multiDegFinset_iff.mpr (multiDeg_single i N)
    have hα₂_mem : α₂ ∈ multiDegFinset d N := mem_multiDegFinset_iff.mpr (multiDeg_single j N)
    have hα_ne : α₁ ≠ α₂ := fun h ↦ by
      have hi1 := congr_fun h i
      simp only [α₁, α₂, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi1; omega
    have hw_pos : ∀ k : Fin d, 0 < ρ k → 0 < boundaryLayerWeight ρ (Pi.single k N) := fun k hk ↦ by
      dsimp only [boundaryLayerWeight]; rw [multiFact_single, multiPow_def,
        Finset.prod_eq_single k (fun l _ hlk ↦ by simp [Pi.single_eq_of_ne hlk]) (by simp)]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      have : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N); positivity
    set S := ∑ α ∈ multiDegFinset d N, boundaryLayerWeight ρ α
    have hlt_S : boundaryLayerWeight ρ α₁ < S := by
      have hsplit := Finset.add_sum_erase (multiDegFinset d N) (boundaryLayerWeight ρ) hα₁_mem
      have hα₂_le := Finset.single_le_sum (fun α _ ↦ boundaryLayerWeight_nonneg hρ α)
        (Finset.mem_erase.mpr ⟨hα_ne.symm, hα₂_mem⟩)
      linarith [hw_pos j hrj]
    have hsum_lt : ∑ α ∈ multiDegFinset d N, boundaryLayerWeight ρ α ^ 2 < S ^ 2 := by
      rw [sq S, Finset.sum_mul]; refine Finset.sum_lt_sum (fun α hα ↦ ?_) ⟨α₁, hα₁_mem, ?_⟩
      · rw [sq]; exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun β _ ↦ boundaryLayerWeight_nonneg hρ β) hα)
          (boundaryLayerWeight_nonneg hρ α)
      · rw [sq]; exact mul_lt_mul_of_pos_left hlt_S (hw_pos i hri)
    linarith
  · rw [← sq_eq_sq₀ (boundaryLayerNorm_nonneg ρ N) hrhs_nn,
      sq_boundaryLayerNorm_eq_sum_weight_sq, ← sum_boundaryLayerWeight_eq]
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have hz : ∀ α ∈ multiDegFinset d N, boundaryLayerWeight (0 : Fin d → ℝ) α = 0 := fun α hα ↦ by
        rw [mem_multiDegFinset_iff, multiDeg_def] at hα
        obtain ⟨k, hk⟩ : ∃ k : Fin d, α k ≠ 0 := by
          by_contra! hall; have : ∑ l : Fin d, α l = 0 := Finset.sum_eq_zero fun l _ ↦ hall l; omega
        dsimp only [boundaryLayerWeight]; rw [smul_zero, multiPow_def,
          Finset.prod_eq_zero (Finset.mem_univ k) (zero_pow hk), zero_div]
      rw [Finset.sum_eq_zero fun α hα ↦ by rw [hz α hα]; ring, Finset.sum_eq_zero hz]; ring
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, ρ j₀ ≠ 0 := by by_contra! hall; exact hρ0 (funext hall)
      have hother : ∀ i : Fin d, i ≠ j₀ → ρ i = 0 := fun i hi ↦ by
        by_contra hne; exact hi (hsupp i j₀ hne hj₀)
      have hw_zero : ∀ α ∈ multiDegFinset d N, α ≠ Pi.single j₀ N →
          boundaryLayerWeight ρ α = 0 := fun α hα hne ↦ by
        rw [mem_multiDegFinset_iff, multiDeg_def] at hα
        obtain ⟨i, hi_ne, hαi⟩ : ∃ i : Fin d, i ≠ j₀ ∧ α i ≠ 0 := by
          by_contra! hall; apply hne; ext k; by_cases hk : k = j₀
          · rw [hk, Pi.single_eq_same, ← hα,
              Finset.sum_eq_single j₀ (fun l _ hl ↦ hall l hl) (by simp)]
          · rw [Pi.single_eq_of_ne hk, hall k hk]
        dsimp only [boundaryLayerWeight]; rw [multiPow_def, Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [hother i hi_ne, zero_pow hαi]), zero_div]
      have hmem : Pi.single j₀ N ∈ multiDegFinset d N :=
        mem_multiDegFinset_iff.mpr (multiDeg_single j₀ N)
      rw [Finset.sum_eq_single (Pi.single j₀ N)
          (fun α hα hne ↦ by rw [hw_zero α hα hne]; ring) (fun h ↦ absurd hmem h),
        Finset.sum_eq_single (Pi.single j₀ N) hw_zero (fun h ↦ absurd hmem h)]

/-- Cardinality reformulation of the boundary layer equality characterization. -/
theorem boundaryLayerNorm_eq_iff_card_le_one {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    {N : ℕ} (hN : 1 ≤ N) : boundaryLayerNorm ρ N = (totalMass ρ / 2) ^ N / (N.factorial : ℝ) ↔
      (Finset.univ.filter fun j : Fin d ↦ ρ j ≠ 0).card ≤ 1 := by
  rw [boundaryLayerNorm_eq_iff hρ hN, Finset.card_le_one_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### 2. Diagonal Operator `D_ρ` and Total-Degree Hankel Reduction -/

/-- For nonzero $\boldsymbol{\rho} \in B_d$, `boundaryLayerNorm ρ N` is strictly positive. -/
theorem boundaryLayerNorm_pos {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) (N : ℕ) : 0 < boundaryLayerNorm ρ N := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, 0 < ρ j₀ := by
    by_contra! hall; exact hρ_ne (funext fun j ↦
      le_antisymm (hall j) ((mem_normSimplex_iff.mp hρ).1 j).1)
  have hw_pos : 0 < boundaryLayerWeight ρ (Pi.single j₀ N) ^ 2 := by
    dsimp only [boundaryLayerWeight]; rw [multiFact_single, multiPow_def,
      Finset.prod_eq_single j₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    have : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N); positivity
  rw [boundaryLayerNorm_def]; refine Real.sqrt_pos.mpr ?_
  simp_rw [← sq_boundaryLayerWeight_eq_term]
  exact lt_of_lt_of_le hw_pos (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
    (mem_multiDegFinset_iff.mpr (multiDeg_single j₀ N)))

/-- Total-degree collision ratio
$c_N(\boldsymbol{\rho}) = \frac{h_N(\boldsymbol{\rho})}{(R_{\boldsymbol{\rho}} / 2)^N / N!}$. -/
def collisionRatio {d : ℕ} (ρ : Fin d → ℝ) (N : ℕ) : ℝ :=
  boundaryLayerNorm ρ N / ((totalMass ρ / 2) ^ N / (N.factorial : ℝ))

/-- Unfolding lemma for `collisionRatio`. -/
theorem collisionRatio_def {d : ℕ} (ρ : Fin d → ℝ) (N : ℕ) : collisionRatio ρ N =
    boundaryLayerNorm ρ N / ((totalMass ρ / 2) ^ N / (N.factorial : ℝ)) := by rfl

/-- At degree `N = 0`, `collisionRatio ρ 0 = 1`. -/
@[simp] theorem collisionRatio_zero {d : ℕ} (ρ : Fin d → ℝ) : collisionRatio ρ 0 = 1 := by
  simp [collisionRatio]

/-- For nonzero $\boldsymbol{\rho} \in B_d$, `0 < collisionRatio ρ N` for all $N \ge 0$. -/
theorem collisionRatio_pos {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0)
    (N : ℕ) : 0 < collisionRatio ρ N := by
  rw [collisionRatio_def]; have hR : 0 < totalMass ρ := (totalMass_pos_iff hρ).mpr hρ_ne
  have hfN : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  exact div_pos (boundaryLayerNorm_pos hρ hρ_ne N) (div_pos (pow_pos (by positivity) N) hfN)

/-- For nonzero $\boldsymbol{\rho} \in B_d$, `collisionRatio ρ N ≤ 1` for all $N \ge 0$. -/
theorem collisionRatio_le_one {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0)
    (N : ℕ) : collisionRatio ρ N ≤ 1 := by
  rw [collisionRatio_def]; have hR : 0 < totalMass ρ := (totalMass_pos_iff hρ).mpr hρ_ne
  have hfN : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  exact (div_le_one (div_pos (pow_pos (by positivity) N) hfN)).mpr (boundaryLayerNorm_le hρ N)

private lemma boundaryLayerNorm_eq_collisionRatio_mul {d : ℕ} {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0) (N : ℕ) : boundaryLayerNorm ρ N =
      collisionRatio ρ N * ((totalMass ρ / 2) ^ N / (N.factorial : ℝ)) := by
  rw [collisionRatio_def]; have hR : 0 < totalMass ρ := (totalMass_pos_iff hρ).mpr hρ_ne
  have hfN : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  exact (div_mul_cancel₀ _ (div_pos (pow_pos (by positivity) N) hfN).ne').symm
private lemma summable_norm_sq_nat (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun N : ℕ ↦ ‖x N‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
private lemma tsum_norm_sq_nat (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (∑' N : ℕ, ‖x N‖ ^ 2) = ‖x‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x).symm
private lemma collisionDiag_term_sq_le {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) :
    ‖(collisionRatio ρ N : ℂ) * x N‖ ^ 2 ≤ ‖x N‖ ^ 2 := by
  have hc0 := (collisionRatio_pos hρ hρ_ne N).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
  exact pow_le_pow_left₀ (mul_nonneg hc0 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (collisionRatio_le_one hρ hρ_ne N)) 2
private def collisionDiagFun {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun N ↦ (collisionRatio ρ N : ℂ) * x N, memℓp_gen <| by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (collisionDiag_term_sq_le hρ hρ_ne x) (summable_norm_sq_nat x)⟩

/-- Diagonal contraction $D_{\boldsymbol{\rho}} : \ell^2(\mathbb{N}_0) \to \ell^2(\mathbb{N}_0)$
acting by $(D_{\boldsymbol{\rho}} x)_N = c_N(\boldsymbol{\rho}) x_N$. -/
def collisionDiagOp {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := collisionDiagFun ρ hρ hρ_ne
      map_add' := fun x y ↦ by ext N; exact mul_add (collisionRatio ρ N : ℂ) (x N) (y N)
      map_smul' := fun c x ↦ by
        ext N; change (collisionRatio ρ N : ℂ) * (c * x N) =
          c * ((collisionRatio ρ N : ℂ) * x N); ring }
    1 (fun x ↦ by
      change ‖collisionDiagFun ρ hρ hρ_ne x‖ ≤ 1 * ‖x‖; rw [one_mul]
      have hsq : ‖collisionDiagFun ρ hρ hρ_ne x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← tsum_norm_sq_nat, ← tsum_norm_sq_nat]
        exact (summable_norm_sq_nat _).tsum_le_tsum
          (collisionDiag_term_sq_le hρ hρ_ne x) (summable_norm_sq_nat x)
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs)

/-- Sequence-level formula for `collisionDiagOp`. -/
theorem collisionDiagOp_def {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⇑(collisionDiagOp ρ hρ hρ_ne x) = fun N : ℕ ↦ (collisionRatio ρ N : ℂ) * x N := by rfl

/-- Coordinatewise action of `collisionDiagOp`. -/
@[simp, grind =] theorem collisionDiagOp_apply {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) :
    collisionDiagOp ρ hρ hρ_ne x N = (collisionRatio ρ N : ℂ) * x N := by rfl

/-- Action of `collisionDiagOp` on standard basis vectors. -/
theorem collisionDiagOp_single {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0)
    (N : ℕ) : collisionDiagOp ρ hρ hρ_ne (lp.single 2 N (1 : ℂ)) =
      (collisionRatio ρ N : ℂ) • lp.single 2 N (1 : ℂ) := by
  ext M; rw [collisionDiagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  rcases eq_or_ne M N with rfl | hMN <;> simp [*]

/-- `collisionDiagOp` is self-adjoint on $\ell^2(\mathbb{N}_0)$. -/
theorem isSelfAdjoint_collisionDiagOp {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) : IsSelfAdjoint (collisionDiagOp ρ hρ hρ_ne) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun N ↦ by
    simp only [collisionDiagOp_apply, RCLike.inner_apply, map_mul, conj_ofReal]; ring

/-- `collisionDiagOp` is positive on $\ell^2(\mathbb{N}_0)$. -/
theorem isPositive_collisionDiagOp {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) : (collisionDiagOp ρ hρ hρ_ne).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_collisionDiagOp ρ hρ hρ_ne, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_eq_complex_re]
  have hsum : ⟪collisionDiagOp ρ hρ hρ_ne x, x⟫_ℂ =
      ((∑' N : ℕ, collisionRatio ρ N * ‖x N‖ ^ 2 : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum, Complex.ofReal_tsum]; refine tsum_congr fun N ↦ ?_
    simp only [collisionDiagOp_apply, RCLike.inner_apply, map_mul, conj_ofReal]
    calc (x N : ℂ) * ((collisionRatio ρ N : ℂ) * starRingEnd ℂ (x N))
        = (collisionRatio ρ N : ℂ) * ((x N : ℂ) * starRingEnd ℂ (x N)) := by ring
      _ = ((collisionRatio ρ N * ‖x N‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hsum, Complex.ofReal_re]
  exact tsum_nonneg fun N ↦ mul_nonneg (collisionRatio_pos hρ hρ_ne N).le (sq_nonneg _)

/-- Operator-norm contraction bound $\|D_{\boldsymbol{\rho}}\| \le 1$. -/
theorem norm_collisionDiagOp_le_one {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) : ‖collisionDiagOp ρ hρ hρ_ne‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma reducedHankel_entry_eq_diag_hankel {d : ℕ} {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0) (N M : ℕ) :
    ((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M =
      collisionRatio ρ N * ((Nat.choose (N + M) N : ℝ) * (totalMass ρ / 2) ^ (N + M)) *
        collisionRatio ρ M := by
  rw [boundaryLayerNorm_eq_collisionRatio_mul hρ hρ_ne N,
    boundaryLayerNorm_eq_collisionRatio_mul hρ hρ_ne M]
  have hchoose : ((N + M).choose N : ℝ) * (N.factorial : ℝ) * (M.factorial : ℝ) =
      ((N + M).factorial : ℝ) := by
    exact_mod_cast (by rw [mul_right_comm]; simpa only [add_comm M N] using
      Nat.add_choose_mul_factorial_mul_factorial M N :
      (N + M).choose N * N.factorial * M.factorial = (N + M).factorial)
  have hfN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hfM : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  rw [← hchoose, pow_add (totalMass ρ / 2) N M]; field_simp [hfN, hfM]
private def natZeroProjOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (x 0)
      map_add' := fun x y ↦ by ext n; simp [lp.single_apply, Pi.single_apply]
      map_smul' := fun c x ↦ by ext n; simp [lp.single_apply, Pi.single_apply] }
    1 (fun x ↦ by
      change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (x 0)‖ ≤ 1 * ‖x‖
      rw [lp.norm_single two_pos, one_mul]; exact lp.norm_apply_le_norm (by norm_num) x 0)
@[simp] private lemma natZeroProjOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) :
    natZeroProjOp x N = if N = 0 then x 0 else 0 := by
  change lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (x 0) N = _; rw [lp.single_apply, Pi.single_apply]
private def reducedHankelModelOp {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  if hρ_ne : ρ ≠ 0 then
    (collisionDiagOp ρ hρ hρ_ne).comp ((weightedHankelOp (totalMass ρ / 2)
      (div_nonneg (totalMass_nonneg hρ) zero_le_two)
      (by linarith [totalMass_le_one hρ])).comp (collisionDiagOp ρ hρ hρ_ne))
  else natZeroProjOp

/-- Row-series summability for `reducedHankelOp`. -/
theorem summable_reducedHankelOp_row {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) : Summable fun M : ℕ ↦
      ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) *
        x M := by
  by_cases hρ_ne : ρ ≠ 0
  · refine ((summable_weightedHankel_row (div_nonneg (totalMass_nonneg hρ) zero_le_two)
      (by linarith [totalMass_le_one hρ]) (collisionDiagOp ρ hρ hρ_ne x) N).mul_left
      (collisionRatio ρ N : ℂ)).congr fun M ↦ ?_
    rw [collisionDiagOp_apply, reducedHankel_entry_eq_diag_hankel hρ hρ_ne N M]; push_cast; ring
  · push Not at hρ_ne; subst hρ_ne; refine summable_of_ne_finset_zero (s := {0}) fun M hM ↦ ?_
    rw [boundaryLayerNorm_zero_vec M]; simp [show M ≠ 0 by simpa using hM]

private lemma reducedHankel_row_eq_model {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) : (∑' M : ℕ, ((((N + M).factorial : ℝ) *
        boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) * x M) =
      reducedHankelModelOp ρ hρ x N := by
  by_cases hρ_ne : ρ ≠ 0
  · rw [reducedHankelModelOp, dite_eq_left hρ_ne]
    simp only [ContinuousLinearMap.comp_apply, collisionDiagOp_apply, weightedHankelOp_apply,
      ← tsum_mul_left]
    exact tsum_congr fun M ↦ by
      rw [reducedHankel_entry_eq_diag_hankel hρ hρ_ne N M]; push_cast; ring
  · rw [reducedHankelModelOp, dite_eq_right hρ_ne]; push Not at hρ_ne; subst hρ_ne
    rw [natZeroProjOp_apply, tsum_eq_single 0 fun M hM ↦ by
      rw [boundaryLayerNorm_zero_vec M]; simp [hM], boundaryLayerNorm_zero_vec N,
      boundaryLayerNorm_zero_vec 0]
    by_cases hN : N = 0
    · subst hN; simp
    · simp [hN]
private def reducedHankelFun {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun N ↦ ∑' M : ℕ, ((((N + M).factorial : ℝ) *
      boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) * x M,
    by rw [funext (reducedHankel_row_eq_model hρ x)]; exact lp.memℓp _⟩
private lemma reducedHankelFun_eq_model {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : reducedHankelFun ρ hρ x = reducedHankelModelOp ρ hρ x :=
  lp.ext (funext (reducedHankel_row_eq_model hρ x))

/-- Unsigned one-dimensional reduced Hankel operator $B_{\boldsymbol{\rho}}$ on
$\ell^2(\mathbb{N}_0)$. -/
def reducedHankelOp {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := reducedHankelFun ρ hρ
      map_add' := fun x y ↦ by simp [reducedHankelFun_eq_model]
      map_smul' := fun c x ↦ by simp [reducedHankelFun_eq_model] }
    ‖reducedHankelModelOp ρ hρ‖ (fun x ↦ by
      change ‖reducedHankelFun ρ hρ x‖ ≤ ‖reducedHankelModelOp ρ hρ‖ * ‖x‖
      rw [reducedHankelFun_eq_model]; exact (reducedHankelModelOp ρ hρ).le_opNorm x)

/-- Sequence-level formula for `reducedHankelOp`. -/
theorem reducedHankelOp_def {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : ⇑(reducedHankelOp ρ hρ x) = fun N : ℕ ↦ ∑' M : ℕ,
      ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) *
        x M := by rfl

/-- Coordinatewise action of `reducedHankelOp`. -/
@[simp, grind =] theorem reducedHankelOp_apply {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) : reducedHankelOp ρ hρ x N = ∑' M : ℕ,
      ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) *
        x M := by rfl

/-- Matrix entry formula for `reducedHankelOp`. -/
theorem reducedHankelOp_matrix_entry {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) (N M : ℕ) :
    reducedHankelOp ρ hρ (lp.single 2 M (1 : ℂ)) N =
      ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) := by
  rw [reducedHankelOp_apply, tsum_eq_single M fun K hK ↦ by
    rw [lp.single_apply, Pi.single_eq_of_ne hK, mul_zero], lp.single_apply, Pi.single_eq_same,
    mul_one]

/-- Row-series summability for `signedReducedHankelOp`. -/
theorem summable_signedReducedHankelOp_row {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) : Summable fun M : ℕ ↦ (-1 : ℂ) ^ (N + M) *
      ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) *
      x M :=
  ((summable_reducedHankelOp_row hρ (parityUnitary x) N).mul_left ((-1 : ℂ) ^ N)).congr fun M ↦ by
    rw [parityUnitary_apply, pow_add (-1 : ℂ) N M]; ring

private lemma signedReducedHankel_row_eq_conj {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) : (∑' M : ℕ, (-1 : ℂ) ^ (N + M) *
        ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) *
        x M) = parityUnitary (reducedHankelOp ρ hρ (parityUnitary x)) N := by
  rw [parityUnitary_apply, reducedHankelOp_apply, ← tsum_mul_left]
  exact tsum_congr fun M ↦ by rw [parityUnitary_apply, pow_add (-1 : ℂ) N M]; ring
private def signedReducedHankelFun {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun N ↦ ∑' M : ℕ, (-1 : ℂ) ^ (N + M) *
      ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) * x M,
    by rw [funext (signedReducedHankel_row_eq_conj hρ x)]; exact lp.memℓp _⟩
private lemma signedReducedHankelFun_eq_conj {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    signedReducedHankelFun ρ hρ x = parityUnitary (reducedHankelOp ρ hρ (parityUnitary x)) :=
  lp.ext (funext (signedReducedHankel_row_eq_conj hρ x))

/-- Signed one-dimensional reduced Hankel operator $\widetilde{B}_{\boldsymbol{\rho}}$ on
$\ell^2(\mathbb{N}_0)$. -/
def signedReducedHankelOp {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := signedReducedHankelFun ρ hρ
      map_add' := fun x y ↦ by simp [signedReducedHankelFun_eq_conj]
      map_smul' := fun c x ↦ by simp [signedReducedHankelFun_eq_conj] }
    ‖reducedHankelOp ρ hρ‖ (fun x ↦ by
      change ‖signedReducedHankelFun ρ hρ x‖ ≤ ‖reducedHankelOp ρ hρ‖ * ‖x‖
      rw [signedReducedHankelFun_eq_conj, parityUnitary.norm_map, ← parityUnitary.norm_map x]
      exact (reducedHankelOp ρ hρ).le_opNorm (parityUnitary x))

/-- Sequence-level formula for `signedReducedHankelOp`. -/
theorem signedReducedHankelOp_def {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : ⇑(signedReducedHankelOp ρ hρ x) = fun N : ℕ ↦
      ∑' M : ℕ, (-1 : ℂ) ^ (N + M) *
        ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) *
        x M := by rfl

/-- Coordinatewise action of `signedReducedHankelOp`. -/
@[simp, grind =] theorem signedReducedHankelOp_apply {d : ℕ} (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) :
    signedReducedHankelOp ρ hρ x N = ∑' M : ℕ, (-1 : ℂ) ^ (N + M) *
      ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) *
      x M := by rfl

/-- Matrix entry formula for `signedReducedHankelOp`. -/
theorem signedReducedHankelOp_matrix_entry {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (N M : ℕ) : signedReducedHankelOp ρ hρ (lp.single 2 M (1 : ℂ)) N = (-1 : ℂ) ^ (N + M) *
      ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) := by
  rw [signedReducedHankelOp_apply, tsum_eq_single M fun K hK ↦ by
    rw [lp.single_apply, Pi.single_eq_of_ne hK, mul_zero], lp.single_apply, Pi.single_eq_same,
    mul_one]

/-- Diagonal parity unitary conjugation $B_{\boldsymbol{\rho}} =
U_1 \widetilde{B}_{\boldsymbol{\rho}} U_1$ on $\ell^2(\mathbb{N}_0)$. -/
theorem reducedHankelOp_eq_parityUnitary_conj {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    reducedHankelOp ρ hρ =
      (parityUnitary : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).comp
        ((signedReducedHankelOp ρ hρ).comp
          (parityUnitary : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  ext x N
  change reducedHankelOp ρ hρ x N = parityUnitary (signedReducedHankelOp ρ hρ (parityUnitary x)) N
  rw [parityUnitary_apply, signedReducedHankelOp_apply, reducedHankelOp_apply, ← tsum_mul_left]
  refine tsum_congr fun M ↦ ?_
  have h1 : ∀ k : ℕ, (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := fun k ↦ by rw [← mul_pow]; norm_num
  rw [parityUnitary_apply, pow_add (-1 : ℂ) N M]; symm
  calc (-1 : ℂ) ^ N * ((-1 : ℂ) ^ N * (-1 : ℂ) ^ M *
          ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) *
          ((-1 : ℂ) ^ M * x M))
      = ((-1 : ℂ) ^ N * (-1 : ℂ) ^ N) * ((-1 : ℂ) ^ M * (-1 : ℂ) ^ M) *
          ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ N * boundaryLayerNorm ρ M : ℝ) : ℂ) *
          x M := by ring
    _ = _ := by rw [h1 N, h1 M, one_mul, one_mul]

/-- Inverse parity unitary conjugation $\widetilde{B}_{\boldsymbol{\rho}} =
U_1 B_{\boldsymbol{\rho}} U_1$ on $\ell^2(\mathbb{N}_0)$. -/
theorem signedReducedHankelOp_eq_parityUnitary_conj {d : ℕ} (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) : signedReducedHankelOp ρ hρ =
      (parityUnitary : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).comp
        ((reducedHankelOp ρ hρ).comp
          (parityUnitary : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  ext x N; exact signedReducedHankel_row_eq_conj hρ x N

/-- Diagonal–Hankel factorization $B_{\boldsymbol{\rho}} =
D_{\boldsymbol{\rho}} H_{R_{\boldsymbol{\rho}} / 2} D_{\boldsymbol{\rho}}$ for nonzero
$\boldsymbol{\rho} \in B_d$. -/
theorem reducedHankelOp_eq_collisionDiagOp_conj {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) : reducedHankelOp ρ hρ = (collisionDiagOp ρ hρ hρ_ne).comp
      ((weightedHankelOp (totalMass ρ / 2) (div_nonneg (totalMass_nonneg hρ) zero_le_two)
        (by linarith [totalMass_le_one hρ])).comp (collisionDiagOp ρ hρ hρ_ne)) := by
  ext x N; have h := reducedHankel_row_eq_model hρ x N
  rw [reducedHankelModelOp, dite_eq_left hρ_ne] at h; exact h

private def boundaryLayerUnitVec {d : ℕ} (hd : 1 ≤ d) (ρ : Fin d → ℝ) (N : ℕ) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  if ρ = 0 then lp.single 2 (Pi.single ⟨0, hd⟩ N) 1 else
    ⟨fun α ↦ if multiDeg α = N then ((boundaryLayerWeight ρ α / boundaryLayerNorm ρ N : ℝ) : ℂ)
      else 0, memℓp_gen <| summable_of_ne_finset_zero (s := multiDegFinset d N) fun α hα ↦ by
        simp [show multiDeg α ≠ N from fun h ↦ hα (mem_multiDegFinset_iff.mpr h)]⟩
private lemma boundaryLayerUnitVec_apply_of_ne {d : ℕ} (hd : 1 ≤ d) (ρ : Fin d → ℝ) {N : ℕ}
    {α : Fin d → ℕ} (hα : multiDeg α ≠ N) : boundaryLayerUnitVec hd ρ N α = 0 := by
  dsimp only [boundaryLayerUnitVec]; split_ifs with hρ0
  · rw [lp.single_apply, Pi.single_eq_of_ne (fun h ↦ hα (by rw [h, multiDeg_single]))]
  · simp [hα]
private lemma orthonormal_boundaryLayerUnitVec {d : ℕ} (hd : 1 ≤ d) {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) : Orthonormal ℂ (boundaryLayerUnitVec hd ρ) := by
  rw [orthonormal_iff_ite]; intro N M; by_cases hNM : N = M
  · subst hNM; simp only [↓reduceIte]; dsimp only [boundaryLayerUnitVec]; split_ifs with hρ0
    · rw [lp.inner_single_left]; simp
    · have hh_pos : 0 < boundaryLayerNorm ρ N := boundaryLayerNorm_pos hρ hρ0 N
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := multiDegFinset d N)]
      · have hsum : ∑ α ∈ multiDegFinset d N,
            ⟪if multiDeg α = N then ((boundaryLayerWeight ρ α / boundaryLayerNorm ρ N : ℝ) : ℂ)
              else 0, if multiDeg α = N then
              ((boundaryLayerWeight ρ α / boundaryLayerNorm ρ N : ℝ) : ℂ) else 0⟫_ℂ =
            ((∑ α ∈ multiDegFinset d N,
              boundaryLayerWeight ρ α ^ 2 / boundaryLayerNorm ρ N ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [mem_multiDegFinset_iff] at hα
          simp only [hα, ↓reduceIte, RCLike.inner_apply, conj_ofReal, ← Complex.ofReal_mul]
          congr 1; ring
        rw [hsum, ← Finset.sum_div, ← sq_boundaryLayerNorm_eq_sum_weight_sq,
          div_self (pow_ne_zero 2 hh_pos.ne'), Complex.ofReal_one]
      · intro α hα; rw [mem_multiDegFinset_iff] at hα; simp [hα]
  · simp only [hNM, ↓reduceIte]; rw [lp.inner_eq_tsum]
    refine (tsum_congr fun α ↦ ?_).trans tsum_zero; by_cases hα : multiDeg α = N
    · rw [boundaryLayerUnitVec_apply_of_ne hd ρ (fun h ↦ hNM (hα.symm.trans h)), inner_zero_right]
    · rw [boundaryLayerUnitVec_apply_of_ne hd ρ hα, inner_zero_left]
private lemma mul_boundaryLayerUnitVec_apply {d : ℕ} (hd : 1 ≤ d) {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (N : ℕ) (α : Fin d → ℕ) :
    (boundaryLayerNorm ρ N : ℂ) * boundaryLayerUnitVec hd ρ N α =
      if multiDeg α = N then (boundaryLayerWeight ρ α : ℂ) else 0 := by
  by_cases hα : multiDeg α = N
  · simp only [hα, ↓reduceIte]; by_cases hρ0 : ρ = 0
    · rw [show boundaryLayerUnitVec hd ρ N α =
        (lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 (Pi.single ⟨0, hd⟩ N) 1) α by
          simp [boundaryLayerUnitVec, hρ0]]; subst hρ0
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · have hα0 : α = 0 := funext fun j ↦
          (Finset.sum_eq_zero_iff.mp (multiDeg_def α ▸ hα)) j (Finset.mem_univ j)
        subst hα0; rw [boundaryLayerNorm_zero,
          show Pi.single (⟨0, hd⟩ : Fin d) 0 = (0 : Fin d → ℕ) by ext j; simp,
          lp.single_apply, Pi.single_eq_same]; simp [boundaryLayerWeight, multiFact_zero,
          multiPow_zero]
      · obtain ⟨j, hj⟩ : ∃ j : Fin d, α j ≠ 0 := by
          by_contra! hall; rw [multiDeg_def] at hα
          have : ∑ i : Fin d, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i; omega
        have hw0 : boundaryLayerWeight (0 : Fin d → ℝ) α = 0 := by
          dsimp only [boundaryLayerWeight]; rw [smul_zero, multiPow_def,
            Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj), zero_div]
        rw [boundaryLayerNorm_zero_vec N]; simp [hN_pos.ne', hw0]
    · rw [show boundaryLayerUnitVec hd ρ N α =
        ((boundaryLayerWeight ρ α / boundaryLayerNorm ρ N : ℝ) : ℂ) by
          simp [boundaryLayerUnitVec, hρ0, hα], ← Complex.ofReal_mul,
        mul_div_cancel₀ _ (boundaryLayerNorm_pos hρ hρ0 N).ne']
  · simp [hα, boundaryLayerUnitVec_apply_of_ne hd ρ hα]
private lemma inner_boundaryLayerUnitVec_left {d : ℕ} (hd : 1 ≤ d) {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (M : ℕ) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) :
    (boundaryLayerNorm ρ M : ℂ) * ⟪boundaryLayerUnitVec hd ρ M, x⟫_ℂ =
      ∑ β ∈ multiDegFinset d M, (boundaryLayerWeight ρ β : ℂ) * x β := by
  rw [lp.inner_eq_tsum, ← tsum_mul_left, tsum_eq_sum (s := multiDegFinset d M)]
  · refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hmul := mul_boundaryLayerUnitVec_apply hd hρ M β
    simp only [mem_multiDegFinset_iff.mp hβ, ↓reduceIte] at hmul
    have hconj : (boundaryLayerNorm ρ M : ℂ) * conj (boundaryLayerUnitVec hd ρ M β) =
        (boundaryLayerWeight ρ β : ℂ) := by simpa [map_mul, conj_ofReal] using congrArg conj hmul
    simp only [RCLike.inner_apply]; rw [← hconj]; ring
  · intro β hβ; rw [mem_multiDegFinset_iff] at hβ
    rw [boundaryLayerUnitVec_apply_of_ne hd ρ hβ, inner_zero_left, mul_zero]
private def lpEvalCLM {ι : Type*} (i : ι) : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by change ‖x i‖ ≤ 1 * ‖x‖; rw [one_mul]; exact lp.norm_apply_le_norm (by simp) x i
@[simp] private lemma lpEvalCLM_apply {ι : Type*} (i : ι) (x : lp (fun _ : ι ↦ ℂ) 2) :
    lpEvalCLM i x = x i := by rfl
private lemma multivariateHankelOp_apply_eq_tsum_layers {d : ℕ} (hd : 1 ≤ d) (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (α : Fin d → ℕ) :
    multivariateHankelOp ρ hρ x α = (boundaryLayerWeight ρ α : ℂ) *
      ∑' M : ℕ, (-1 : ℂ) ^ (multiDeg α + M) *
        ((((multiDeg α + M).factorial : ℝ) * boundaryLayerNorm ρ M : ℝ) : ℂ) *
        ⟪boundaryLayerUnitVec hd ρ M, x⟫_ℂ := by
  let g : (Fin d → ℕ) → ℂ := fun β ↦ multivariateHankelEntry ρ α β * x β
  have hg : HasSum g (multivariateHankelOp ρ hρ x α) :=
    multivariateHankelOp_apply ρ hρ x α ▸ (summable_multivariateHankel_row hρ x α).hasSum
  have hfib : HasSum (fun M : ℕ ↦ ∑ β ∈ multiDegFinset d M, g β)
      (multivariateHankelOp ρ hρ x α) :=
    (hg.tsum_fiberwise multiDeg).congr_fun fun M ↦ by
      rw [show multiDeg ⁻¹' {M} = (multiDegFinset d M : Set (Fin d → ℕ)) by
        ext β; simp [mem_multiDegFinset_iff], Finset.tsum_subtype' (f := g)]
  rw [← hfib.tsum_eq, ← tsum_mul_left]; refine tsum_congr fun M ↦ ?_
  have hterm : ∀ β ∈ multiDegFinset d M, g β = (boundaryLayerWeight ρ α : ℂ) *
      ((-1 : ℂ) ^ (multiDeg α + M) * (((multiDeg α + M).factorial : ℝ) : ℂ) *
        ((boundaryLayerWeight ρ β : ℂ) * x β)) := fun β hβ ↦ by
    dsimp only [g, boundaryLayerWeight]
    rw [multivariateHankelEntry_def, mem_multiDegFinset_iff.mp hβ, multiPow_add]
    have hreal : ((multiDeg α + M).factorial : ℝ) / ((multiFact α : ℝ) * (multiFact β : ℝ)) *
        (multiPow ((1 / 2 : ℝ) • ρ) α * multiPow ((1 / 2 : ℝ) • ρ) β) =
        (multiPow ((1 / 2 : ℝ) • ρ) α / (multiFact α : ℝ)) * ((multiDeg α + M).factorial : ℝ) *
          (multiPow ((1 / 2 : ℝ) • ρ) β / (multiFact β : ℝ)) := by ring
    rw [hreal]; push_cast; ring
  rw [Finset.sum_congr rfl hterm]; simp only [← Finset.mul_sum, mul_assoc]
  rw [← inner_boundaryLayerUnitVec_left hd hρ M x]; push_cast; ring
private lemma norm_withLp_inl {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E) : ‖WithLp.toLp 2 (x, (0 : F))‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp)
private lemma norm_fst_le_withLp {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p : WithLp 2 (E × F)) : ‖p.ofLp.1‖ ≤ ‖p‖ := by
  change ‖p.fst‖ ≤ ‖p‖; have hsq := WithLp.prod_norm_sq_eq_of_L2 p
  have hs := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p.snd‖] : ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
private def prodCongrFstL2 {E E' F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] E') : WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (E' × F) where
  toFun p := WithLp.toLp 2 (e p.ofLp.1, p.ofLp.2)
  invFun q := WithLp.toLp 2 (e.symm q.ofLp.1, q.ofLp.2)
  left_inv _ := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  right_inv _ := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  map_add' _ _ := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  map_smul' _ _ := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖e p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2; rw [e.norm_map]
private def boundaryLayerIsometry {d : ℕ} (hd : 1 ≤ d) {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  (orthonormal_boundaryLayerUnitVec hd hρ).orthogonalFamily.linearIsometry
private lemma boundaryLayerIsometry_apply_coord {d : ℕ} (hd : 1 ≤ d) {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (c : lp (fun _ : ℕ ↦ ℂ) 2) (α : Fin d → ℕ) :
    boundaryLayerIsometry hd hρ c α =
      c (multiDeg α) * boundaryLayerUnitVec hd ρ (multiDeg α) α := by
  change lpEvalCLM α ((orthonormal_boundaryLayerUnitVec hd hρ).orthogonalFamily.linearIsometry c) =
    _
  refine (((orthonormal_boundaryLayerUnitVec hd hρ).orthogonalFamily.hasSum_linearIsometry c).mapL
    (lpEvalCLM α)).unique ?_
  convert hasSum_ite_eq (multiDeg α)
    (c (multiDeg α) * boundaryLayerUnitVec hd ρ (multiDeg α) α) using 1
  ext N; change (c N • boundaryLayerUnitVec hd ρ N) α = _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs with h
  · subst h; rfl
  · rw [boundaryLayerUnitVec_apply_of_ne hd ρ (Ne.symm h), mul_zero]
private lemma boundaryLayerIsometry_single {d : ℕ} (hd : 1 ≤ d) {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (N : ℕ) :
    boundaryLayerIsometry hd hρ (lp.single 2 N 1) = boundaryLayerUnitVec hd ρ N := by
  dsimp only [boundaryLayerIsometry]; rw [OrthogonalFamily.linearIsometry_apply_single]; simp

/-- Unitary equivalence $\mathcal{H}_{\boldsymbol{\rho}} \simeq
\widetilde{B}_{\boldsymbol{\rho}} \oplus \mathbf{0}$: for $d \ge 1$ and
$\boldsymbol{\rho} \in B_d$, there exist a closed subspace
$\mathcal{M} \subseteq \ell^2(\mathbb{N}_0^d)$ and a linear isometric equivalence
$U : \ell^2(\mathbb{N}_0^d) \simeq_{\mathbb{C}} \ell^2(\mathbb{N}_0) \oplus_2 \mathcal{M}^\perp$
intertwining `multivariateHankelOp ρ hρ` with `(signedReducedHankelOp ρ hρ, 0)`. -/
theorem multivariateHankelOp_unitaryEquiv_signedReducedHankelOp {d : ℕ} (hd : 1 ≤ d)
    (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    ∃ (ℳ : Submodule ℂ (lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2))
      (U : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 ≃ₗᵢ[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ↥ℳᗮ)),
      IsClosed (ℳ : Set (lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)) ∧
      ∀ x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2, U (multivariateHankelOp ρ hρ x) =
        WithLp.toLp 2 (signedReducedHankelOp ρ hρ (U x).ofLp.1, 0) := by
  set Φ := boundaryLayerIsometry hd hρ
  let ℳ : Submodule ℂ (lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) := LinearMap.range Φ.toLinearMap
  have hℳ_closed : IsClosed (ℳ : Set (lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)) :=
    Φ.isometry.isUniformInducing.isComplete_range.isClosed
  let _ : CompleteSpace ℳ := hℳ_closed.completeSpace_coe
  let Φ_equiv : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] ℳ := Φ.equivRange
  let U : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 ≃ₗᵢ[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ↥ℳᗮ) :=
    ℳ.orthogonalDecomposition.trans (prodCongrFstL2 Φ_equiv.symm)
  have hU_fst_coord : ∀ (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (M : ℕ),
      ((U x).ofLp.1) M = ⟪boundaryLayerUnitVec hd ρ M, x⟫_ℂ := fun x M ↦ by
    have hω_mem : boundaryLayerUnitVec hd ρ M ∈ ℳ :=
      ⟨lp.single 2 M 1, boundaryLayerIsometry_single hd hρ M⟩
    rw [show ((U x).ofLp.1) M =
      ⟪lp.single 2 M (1 : ℂ), Φ_equiv.symm (ℳ.orthogonalProjectionOnto x)⟫_ℂ by
        rw [lp.inner_single_left]; simp [U, prodCongrFstL2, Submodule.orthogonalDecomposition_apply,
          RCLike.inner_apply],
      ← Φ_equiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    change ⟪(Φ_equiv (lp.single 2 M 1) : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2),
      (ℳ.orthogonalProjectionOnto x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)⟫_ℂ = _
    rw [show (Φ_equiv (lp.single 2 M 1) : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) =
      boundaryLayerUnitVec hd ρ M from boundaryLayerIsometry_single hd hρ M,
      Submodule.coe_orthogonalProjectionOnto_apply]
    have hsub : ⟪boundaryLayerUnitVec hd ρ M, x - ℳ.starProjection x⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero (K := ℳ) x _ hω_mem)
    rw [inner_sub_right, sub_eq_zero] at hsub; exact hsub.symm
  refine ⟨ℳ, U, hℳ_closed, fun x ↦ ?_⟩
  set c := (U x).ofLp.1; set y := signedReducedHankelOp ρ hρ c
  have hH_eq_Φy : multivariateHankelOp ρ hρ x = Φ y := by
    ext α; rw [multivariateHankelOp_apply_eq_tsum_layers hd ρ hρ x α,
      boundaryLayerIsometry_apply_coord hd hρ y α]; set N := multiDeg α
    have hyN : y N = (boundaryLayerNorm ρ N : ℂ) * ∑' M : ℕ, (-1 : ℂ) ^ (N + M) *
        ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ M : ℝ) : ℂ) * c M := by
      rw [show y = signedReducedHankelOp ρ hρ c from rfl, signedReducedHankelOp_apply,
        ← tsum_mul_left]; exact tsum_congr fun M ↦ by push_cast; ring
    have hmul_ω := mul_boundaryLayerUnitVec_apply hd hρ N α
    simp only [show multiDeg α = N from rfl, ↓reduceIte] at hmul_ω
    rw [← hmul_ω, hyN, show (∑' M : ℕ, (-1 : ℂ) ^ (N + M) *
        ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ M : ℝ) : ℂ) *
        ⟪boundaryLayerUnitVec hd ρ M, x⟫_ℂ) = ∑' M : ℕ, (-1 : ℂ) ^ (N + M) *
        ((((N + M).factorial : ℝ) * boundaryLayerNorm ρ M : ℝ) : ℂ) * c M by
      exact tsum_congr fun M ↦ by rw [hU_fst_coord x M]]; ring
  rw [hH_eq_Φy]
  have hproj_M : ℳ.orthogonalProjectionOnto (Φ y) = Φ_equiv y :=
    Subtype.ext <| (Submodule.coe_orthogonalProjectionOnto_apply _ _).trans <|
      Submodule.starProjection_eq_self_iff.mpr ⟨y, rfl⟩
  have hproj_perp : ℳᗮ.orthogonalProjectionOnto (Φ y) = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact ⟨y, rfl⟩
  change prodCongrFstL2 Φ_equiv.symm (ℳ.orthogonalDecomposition (Φ y)) = WithLp.toLp 2 (y, 0)
  rw [Submodule.orthogonalDecomposition_apply, hproj_M, hproj_perp]
  apply (WithLp.equiv 2 _).injective; ext <;> simp [prodCongrFstL2]

private lemma norm_signedReducedHankelOp_eq_norm_reducedHankelOp {d : ℕ} (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) : ‖signedReducedHankelOp ρ hρ‖ = ‖reducedHankelOp ρ hρ‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · rw [signedReducedHankelOp_eq_parityUnitary_conj ρ hρ]
    change ‖parityUnitary (reducedHankelOp ρ hρ (parityUnitary x))‖ ≤ ‖reducedHankelOp ρ hρ‖ * ‖x‖
    rw [parityUnitary.norm_map, ← parityUnitary.norm_map x]
    exact (reducedHankelOp ρ hρ).le_opNorm (parityUnitary x)
  · rw [reducedHankelOp_eq_parityUnitary_conj ρ hρ]
    change ‖parityUnitary (signedReducedHankelOp ρ hρ (parityUnitary x))‖ ≤
      ‖signedReducedHankelOp ρ hρ‖ * ‖x‖
    rw [parityUnitary.norm_map, ← parityUnitary.norm_map x]
    exact (signedReducedHankelOp ρ hρ).le_opNorm (parityUnitary x)

/-- Exact operator-norm reduction $\|\mathcal{H}_{\boldsymbol{\rho}}\| =
\|B_{\boldsymbol{\rho}}\|$ for all $d \ge 0$ and all $\boldsymbol{\rho} \in B_d$. -/
theorem norm_multivariateHankelOp_eq_norm_reducedHankelOp {d : ℕ} (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) : ‖multivariateHankelOp ρ hρ‖ = ‖reducedHankelOp ρ hρ‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : ρ = 0 := Subsingleton.elim ρ 0; rw [norm_multivariateHankelOp_zero]; symm
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_) ?_
    · have hy : reducedHankelOp (0 : Fin 0 → ℝ) hρ y = lp.single 2 0 (y 0) := by
        ext N; rw [reducedHankelOp_apply, lp.single_apply, Pi.single_apply,
          tsum_eq_single 0 fun M hM ↦ by rw [boundaryLayerNorm_zero_vec M]; simp [hM],
          boundaryLayerNorm_zero_vec N, boundaryLayerNorm_zero_vec 0]
        by_cases hN : N = 0
        · subst hN; simp
        · simp [hN]
      rw [hy, lp.norm_single two_pos, one_mul]; exact lp.norm_apply_le_norm (by norm_num) y 0
    · let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
      have hBe₀ : reducedHankelOp (0 : Fin 0 → ℝ) hρ e₀ = e₀ := by
        ext N; rw [reducedHankelOp_matrix_entry, boundaryLayerNorm_zero_vec N,
          boundaryLayerNorm_zero_vec 0]
        by_cases hN : N = 0
        · subst hN; simp [e₀, lp.single_apply]
        · simp [e₀, lp.single_apply, hN]
      have hle := (reducedHankelOp (0 : Fin 0 → ℝ) hρ).le_opNorm e₀
      rwa [hBe₀, show ‖e₀‖ = 1 by simp [e₀, lp.norm_single two_pos], mul_one] at hle
  · rw [← norm_signedReducedHankelOp_eq_norm_reducedHankelOp]
    obtain ⟨ℳ, U, _, hU⟩ := multivariateHankelOp_unitaryEquiv_signedReducedHankelOp hd ρ hρ
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
    · rw [← U.norm_map (multivariateHankelOp ρ hρ x), hU x, norm_withLp_inl]
      exact ((signedReducedHankelOp ρ hρ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_fst_le_withLp (U x)).trans_eq (U.norm_map x))
          (norm_nonneg _))
    · let x := U.symm (WithLp.toLp 2 (y, (0 : ↥ℳᗮ)))
      have hx_norm : ‖x‖ = ‖y‖ := by dsimp only [x]; rw [U.symm.norm_map, norm_withLp_inl]
      have hBy : ‖signedReducedHankelOp ρ hρ y‖ = ‖multivariateHankelOp ρ hρ x‖ := by
        rw [← U.norm_map (multivariateHankelOp ρ hρ x), hU x,
          show (U x).ofLp.1 = y by simp [x], norm_withLp_inl]
      rw [hBy, ← hx_norm]; exact (multivariateHankelOp ρ hρ).le_opNorm x

/-! ### 3. Discrete Convolution on `ℤ^d` and Collision Ratio Decay -/

/-- Linear embedding of finitely supported functions `(Fin d → ℤ) →₀ ℝ` into
`lp (fun _ : (Fin d → ℤ) ↦ ℝ) 2`. -/
def finsuppToLpZd {d : ℕ} : ((Fin d → ℤ) →₀ ℝ) →ₗ[ℝ] lp (fun _ : (Fin d → ℤ) ↦ ℝ) 2 where
  toFun f := ⟨⇑f, memℓp_gen <| summable_of_ne_finset_zero (s := f.support) fun α hα ↦ by
    simp [Finsupp.notMem_support_iff.mp hα]⟩
  map_add' f g := by ext α; exact Finsupp.add_apply f g α
  map_smul' c f := by ext α; exact Finsupp.smul_apply c f α

/-- Coordinate evaluation of `finsuppToLpZd`. -/
@[simp, grind =] theorem finsuppToLpZd_apply {d : ℕ} (f : (Fin d → ℤ) →₀ ℝ) (α : Fin d → ℤ) :
    finsuppToLpZd f α = f α := by rfl

/-- Squared $\ell^2(\mathbb{Z}^d)$ norm of a finitely supported function on $\mathbb{Z}^d$. -/
theorem norm_finsuppToLpZd_sq {d : ℕ} (f : (Fin d → ℤ) →₀ ℝ) :
    ‖finsuppToLpZd f‖ ^ 2 = ∑' α : Fin d → ℤ, (f α) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, finsuppToLpZd_apply, Real.norm_eq_abs,
    sq_abs] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (finsuppToLpZd f)

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (g : ι → α →₀ ℝ) (x : α) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Discrete convolution
$(f * g)(\alpha) = \sum_{\beta \in \mathbb{Z}^d} f(\beta) g(\alpha - \beta)$
of finitely supported real-valued functions on $\mathbb{Z}^d$. -/
def zdConv {d : ℕ} (f g : (Fin d → ℤ) →₀ ℝ) : (Fin d → ℤ) →₀ ℝ :=
  ∑ β ∈ f.support, ∑ γ ∈ g.support, Finsupp.single (β + γ) (f β * g γ)

/-- Unfolding lemma for `zdConv`. -/
theorem zdConv_def {d : ℕ} (f g : (Fin d → ℤ) →₀ ℝ) :
    zdConv f g = ∑ β ∈ f.support, ∑ γ ∈ g.support, Finsupp.single (β + γ) (f β * g γ) := by rfl

private lemma zdConv_eq_sum_support {d : ℕ} (f g : (Fin d → ℤ) →₀ ℝ) (α : Fin d → ℤ) :
    zdConv f g α = ∑ β ∈ f.support, f β * g (α - β) := by
  rw [zdConv_def, finsupp_sum_apply]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [finsupp_sum_apply]; by_cases hmem : α - β ∈ g.support
  · rw [Finset.sum_eq_single (α - β) (fun γ _ hγ ↦ by
      simp [show β + γ ≠ α from fun h ↦ hγ (eq_sub_of_add_eq' h)])
      (fun hnot ↦ absurd hmem hnot)]; simp
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    exact Finset.sum_eq_zero fun γ hγ ↦ by
      simp [show β + γ ≠ α from fun h ↦ hmem (eq_sub_of_add_eq' h ▸ hγ)]

/-- Pointwise series formula for discrete convolution on $\mathbb{Z}^d$. -/
@[simp, grind =] theorem zdConv_apply {d : ℕ} (f g : (Fin d → ℤ) →₀ ℝ) (α : Fin d → ℤ) :
    zdConv f g α = ∑' β : Fin d → ℤ, f β * g (α - β) := by
  rw [zdConv_eq_sum_support, tsum_eq_sum (s := f.support)]
  intro β hβ; rw [Finsupp.notMem_support_iff.mp hβ, zero_mul]

/-- Iterated discrete convolution $\nu^{*N}$ on $\mathbb{Z}^d$, with $\nu^{*0} = \delta_0$ and
$\nu^{*(N + 1)} = \nu^{*N} * \nu$. -/
def zdIterConv {d : ℕ} (ν : (Fin d → ℤ) →₀ ℝ) : ℕ → ((Fin d → ℤ) →₀ ℝ)
  | 0 => Finsupp.single 0 1
  | N + 1 => zdConv (zdIterConv ν N) ν

/-- Zeroth iterated convolution is the point mass $\delta_0$ at the origin. -/
@[simp, grind =] theorem zdIterConv_zero {d : ℕ} (ν : (Fin d → ℤ) →₀ ℝ) :
    zdIterConv ν 0 = Finsupp.single 0 1 := by rfl

/-- Successor step for iterated discrete convolution: $\nu^{*(N + 1)} = \nu^{*N} * \nu$. -/
@[simp, grind =] theorem zdIterConv_succ {d : ℕ} (ν : (Fin d → ℤ) →₀ ℝ) (N : ℕ) :
    zdIterConv ν (N + 1) = zdConv (zdIterConv ν N) ν := by rfl

/-- Normalized prime step measure $\nu_{\boldsymbol{\rho}} =
\sum_{j=1}^d \frac{\rho_j}{R_{\boldsymbol{\rho}}} \delta_{e_j}$ on $\mathbb{Z}^d$. -/
def primeStepWeight {d : ℕ} (ρ : Fin d → ℝ) : (Fin d → ℤ) →₀ ℝ :=
  ∑ j : Fin d, (ρ j / totalMass ρ) • Finsupp.single (Pi.single j (1 : ℤ)) (1 : ℝ)

/-- Unfolding lemma for `primeStepWeight`. -/
theorem primeStepWeight_def {d : ℕ} (ρ : Fin d → ℝ) : primeStepWeight ρ =
    ∑ j : Fin d, (ρ j / totalMass ρ) • Finsupp.single (Pi.single j (1 : ℤ)) (1 : ℝ) := by rfl

private def stdBasisZd {d : ℕ} (j : Fin d) : Fin d → ℤ := Pi.single j 1
private def natToIntMulti {d : ℕ} (α : Fin d → ℕ) : Fin d → ℤ := fun j ↦ (α j : ℤ)
private lemma natToIntMulti_injective {d : ℕ} : Function.Injective (natToIntMulti (d := d)) :=
  fun _ _ h ↦ funext fun j ↦ Int.ofNat.inj (congr_fun h j)
private def iterConvExpected {d : ℕ} (θ : Fin d → ℝ) (N : ℕ) (γ : Fin d → ℤ) : ℝ :=
  if _ : ∀ j, 0 ≤ γ j then
    let α : Fin d → ℕ := fun j ↦ (γ j).toNat
    if multiDeg α = N then ((N.factorial : ℝ) / (multiFact α : ℝ)) * multiPow θ α else 0
  else 0
private lemma zdConv_primeStepWeight_apply {d : ℕ} (f : (Fin d → ℤ) →₀ ℝ) (ρ : Fin d → ℝ)
    (γ : Fin d → ℤ) :
    zdConv f (primeStepWeight ρ) γ = ∑ j : Fin d, (ρ j / totalMass ρ) * f (γ - stdBasisZd j) := by
  rw [zdConv_eq_sum_support]
  have hterm : ∀ β ∈ f.support, f β * primeStepWeight ρ (γ - β) = ∑ j : Fin d,
      (ρ j / totalMass ρ) * (if β = γ - stdBasisZd j then f β else 0) := fun β _ ↦ by
    rw [primeStepWeight_def, finsupp_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    change f β * ((ρ j / totalMass ρ) * if stdBasisZd j = γ - β then 1 else 0) = _
    have hiff : stdBasisZd j = γ - β ↔ β = γ - stdBasisZd j :=
      ⟨fun h ↦ by ext i; have hi := congr_fun h i; dsimp at hi ⊢; omega,
        fun h ↦ by ext i; have hi := congr_fun h i; dsimp at hi ⊢; omega⟩
    by_cases h : β = γ - stdBasisZd j
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1; by_cases hmem : γ - stdBasisZd j ∈ f.support
  · rw [Finset.sum_eq_single (γ - stdBasisZd j) (fun β _ hβ ↦ by simp [hβ])
      (fun h ↦ absurd hmem h)]; simp
  · rw [Finsupp.notMem_support_iff.mp hmem]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hne : β ≠ γ - stdBasisZd j := fun h ↦ hmem (h ▸ hβ); simp [hne]
private lemma zdIterConv_primeStepWeight_eq {d : ℕ} (ρ : Fin d → ℝ) (N : ℕ) (γ : Fin d → ℤ) :
    zdIterConv (primeStepWeight ρ) N γ =
      iterConvExpected (fun j ↦ ρ j / totalMass ρ) N γ := by
  set θ : Fin d → ℝ := fun j ↦ ρ j / totalMass ρ
  induction N generalizing γ with
  | zero =>
    rw [zdIterConv_zero, Finsupp.single_apply]; dsimp only [iterConvExpected]
    by_cases hγ0 : γ = 0
    · subst hγ0; rw [ite_eq_left rfl]; split_ifs with hnn hdeg
      · change 1 = ((Nat.factorial 0 : ℝ) / (multiFact (0 : Fin d → ℕ) : ℝ)) *
          multiPow θ (0 : Fin d → ℕ); rw [multiFact_zero, multiPow_zero]; norm_num
      · exact absurd (multiDeg_zero (d := d)) hdeg
      · exact absurd (fun _ ↦ le_rfl) hnn
    · rw [ite_eq_right (Ne.symm hγ0)]; split_ifs with hnn hdeg
      · exfalso; apply hγ0; rw [multiDeg_def, Finset.sum_eq_zero_iff] at hdeg
        ext j; change γ j = 0; have hj0 := hdeg j (Finset.mem_univ j)
        have hcoe := Int.toNat_of_nonneg (hnn j); omega
      · rfl
      · rfl
  | succ N ih =>
    rw [zdIterConv_succ, zdConv_primeStepWeight_apply]; simp_rw [ih]
    by_cases hnn : ∀ i : Fin d, 0 ≤ γ i
    · let α : Fin d → ℕ := fun i ↦ (γ i).toNat
      have hγ_eq : ∀ i : Fin d, γ i = (α i : ℤ) := fun i ↦ (Int.toNat_of_nonneg (hnn i)).symm
      have hterm : ∀ j : Fin d, θ j * iterConvExpected θ N (γ - stdBasisZd j) =
          if multiDeg α = N + 1 then
            ((N.factorial : ℝ) * (α j : ℝ) / (multiFact α : ℝ)) * multiPow θ α else 0 := fun j ↦ by
        rcases Nat.eq_zero_or_pos (α j) with hαj0 | hαj_pos
        · have hneg : ¬ ∀ i : Fin d, 0 ≤ (γ - stdBasisZd j) i := fun hall ↦ by
            have hj := hall j
            simp only [Pi.sub_apply, stdBasisZd, Pi.single_eq_same, hγ_eq j, hαj0] at hj; omega
          dsimp only [iterConvExpected]; rw [dite_eq_right hneg, mul_zero]
          split_ifs with hdeg <;> simp [hαj0]
        · have hnn' : ∀ i : Fin d, 0 ≤ (γ - stdBasisZd j) i := fun i ↦ by
            rcases eq_or_ne i j with rfl | hij
            · simp only [Pi.sub_apply, stdBasisZd, hγ_eq i, Pi.single_eq_same]; omega
            · simp only [Pi.sub_apply, stdBasisZd, hγ_eq i, Pi.single_eq_of_ne hij, sub_zero]
              positivity
          let β : Fin d → ℕ := fun i ↦ ((γ - stdBasisZd j) i).toNat
          have hα_eq_β : α = β + Pi.single j 1 := by
            ext i; simp only [Pi.add_apply, β]; rcases eq_or_ne i j with rfl | hij
            · have hi : (γ - stdBasisZd i) i = (α i : ℤ) - 1 := by simp [stdBasisZd, hγ_eq i]
              rw [hi, Pi.single_eq_same]; omega
            · have hi : (γ - stdBasisZd j) i = (α i : ℤ) := by
                simp [stdBasisZd, hγ_eq i, Pi.single_eq_of_ne hij]
              rw [hi, Pi.single_eq_of_ne hij, add_zero]; omega
          have hdeg_iff : multiDeg β = N ↔ multiDeg α = N + 1 := by
            rw [hα_eq_β, multiDeg_add, multiDeg_single]; omega
          dsimp only [iterConvExpected]; rw [dite_eq_left hnn']
          change θ j * (if multiDeg β = N then
              ((N.factorial : ℝ) / (multiFact β : ℝ)) * multiPow θ β else 0) = _
          by_cases hdeg : multiDeg α = N + 1
          · rw [ite_eq_left (hdeg_iff.mpr hdeg), ite_eq_left hdeg]
            have hpow : θ j * multiPow θ β = multiPow θ α := by
              rw [hα_eq_β, multiPow_add, mul_comm]; congr 1
              rw [multiPow_def, Finset.prod_eq_single j
                (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij]) (by simp)]; simp
            have hfact : (multiFact α : ℝ) = (α j : ℝ) * (multiFact β : ℝ) := by
              exact_mod_cast (by
                rw [multiFact_def, multiFact_def, ← Finset.mul_prod_erase Finset.univ _
                  (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
                have hj_eq : α j = β j + 1 := by simpa using congr_fun hα_eq_β j
                rw [hj_eq, Nat.factorial_succ, mul_assoc]; congr 2
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hij : i ≠ j := Finset.ne_of_mem_erase hi; have hi_eq := congr_fun hα_eq_β i
                simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at hi_eq; rw [hi_eq] :
                multiFact α = α j * multiFact β)
            have hαj_ne : (α j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hαj_pos.ne'
            have hfβ : (multiFact β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos β).ne'
            rw [hfact, ← hpow]; field_simp [hαj_ne, hfβ]
          · rw [ite_eq_right (mt hdeg_iff.mp hdeg), ite_eq_right hdeg, mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      dsimp only [iterConvExpected]; rw [dite_eq_left hnn]
      change (∑ j : Fin d, if multiDeg α = N + 1 then
          ((N.factorial : ℝ) * (α j : ℝ) / (multiFact α : ℝ)) * multiPow θ α else 0) =
        if multiDeg α = N + 1 then
          (((N + 1).factorial : ℝ) / (multiFact α : ℝ)) * multiPow θ α else 0
      split_ifs with hdeg
      · have hsum_α : ∑ j : Fin d, (α j : ℝ) = ((N + 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, ← multiDeg_def, hdeg]
        calc ∑ j : Fin d, ((N.factorial : ℝ) * (α j : ℝ) / (multiFact α : ℝ)) * multiPow θ α
            = ((N.factorial : ℝ) * (∑ j : Fin d, (α j : ℝ)) / (multiFact α : ℝ)) *
                multiPow θ α := by
              simp only [div_eq_mul_inv, mul_right_comm _ (multiFact α : ℝ)⁻¹,
                ← Finset.sum_mul, ← Finset.mul_sum]
          _ = (((N + 1).factorial : ℝ) / (multiFact α : ℝ)) * multiPow θ α := by
              rw [hsum_α, Nat.factorial_succ]; push_cast; ring
      · simp
    · dsimp only [iterConvExpected]; rw [dite_eq_right hnn]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnn' : ¬ ∀ i : Fin d, 0 ≤ (γ - stdBasisZd j) i := fun hall ↦ hnn fun i ↦ by
        have hi := hall i; rcases eq_or_ne i j with rfl | hij
        · simp only [Pi.sub_apply, stdBasisZd, Pi.single_eq_same] at hi; omega
        · simp only [Pi.sub_apply, stdBasisZd, Pi.single_eq_of_ne hij, sub_zero] at hi; exact hi
      rw [dite_eq_right hnn', mul_zero]
private lemma collisionRatio_sq_eq_sum_multinomial_sq {d : ℕ} {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0) (N : ℕ) : collisionRatio ρ N ^ 2 =
      ∑ α ∈ multiDegFinset d N,
        (((N.factorial : ℝ) / (multiFact α : ℝ)) *
          multiPow (fun j ↦ ρ j / totalMass ρ) α) ^ 2 := by
  set R := totalMass ρ; have hR : 0 < R := (totalMass_pos_iff hρ).mpr hρ_ne
  let θ : Fin d → ℝ := fun j ↦ ρ j / R
  have hhalf_eq : ((1 / 2 : ℝ) • ρ) = (R / 2) • θ := by
    ext j; dsimp only [θ]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hR.ne']
  rw [collisionRatio_def, div_pow, sq_boundaryLayerNorm_eq_sum_weight_sq]
  have hden_ne : ((R / 2) ^ N / (N.factorial : ℝ)) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N); positivity
  rw [div_eq_iff hden_ne, Finset.sum_mul]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  dsimp only [boundaryLayerWeight]; rw [hhalf_eq, multiPow_smul, mem_multiDegFinset_iff.mp hα]
  have hfN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hfα : (multiFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos α).ne'
  dsimp only [θ, R]; field_simp [hfN, hfα]

/-- Iterated convolution representation of the collision ratio: for every nonzero
$\boldsymbol{\rho} \in B_d$ and $N \ge 0$,
$c_N(\boldsymbol{\rho}) = \|\nu_{\boldsymbol{\rho}}^{*N}\|_{\ell^2(\mathbb{Z}^d)}$. -/
theorem collisionRatio_eq_norm_zdIterConv {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) (N : ℕ) :
    collisionRatio ρ N = ‖finsuppToLpZd (zdIterConv (primeStepWeight ρ) N)‖ := by
  refine (sq_eq_sq₀ (collisionRatio_pos hρ hρ_ne N).le (norm_nonneg _)).mp ?_
  rw [collisionRatio_sq_eq_sum_multinomial_sq hρ hρ_ne N, norm_finsuppToLpZd_sq]
  simp_rw [zdIterConv_primeStepWeight_eq ρ N]; rw [← natToIntMulti_injective.tsum_eq]
  · rw [tsum_eq_sum (s := multiDegFinset d N)]
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hnn : ∀ j : Fin d, 0 ≤ natToIntMulti α j := fun j ↦ Int.natCast_nonneg (α j)
      have htoNat : (fun j ↦ (natToIntMulti α j).toNat) = α := by ext j; simp [natToIntMulti]
      dsimp only [iterConvExpected]; rw [dite_eq_left hnn]
      simp only [htoNat, mem_multiDegFinset_iff.mp hα, ↓reduceIte]
    · intro α hα; rw [mem_multiDegFinset_iff] at hα
      have hnn : ∀ j : Fin d, 0 ≤ natToIntMulti α j := fun j ↦ Int.natCast_nonneg (α j)
      have htoNat : (fun j ↦ (natToIntMulti α j).toNat) = α := by ext j; simp [natToIntMulti]
      dsimp only [iterConvExpected]; rw [dite_eq_left hnn]; simp [htoNat, hα]
  · intro γ hγ; rw [Set.mem_range]; by_contra hnot; apply hγ
    have hneg : ¬ ∀ j : Fin d, 0 ≤ γ j := fun hall ↦
      hnot ⟨fun j ↦ (γ j).toNat, funext fun j ↦ Int.toNat_of_nonneg (hall j)⟩
    dsimp only [iterConvExpected]; rw [dite_eq_right hneg, zero_pow two_ne_zero]

private lemma integral_cos_nat_sub_two_pi (a b : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (((a : ℝ) - (b : ℝ)) * t) =
      if a = b then 2 * Real.pi else 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right hab]; set k : ℝ := (a : ℝ) - (b : ℝ)
    have hk_ne : k ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hab)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun u : ℝ ↦ Real.sin (k * u) / k) (Real.cos (k * t)) t := fun t _ ↦ by
      simpa [mul_div_cancel_right₀ _ hk_ne] using ((hasDerivAt_id t).const_mul k).sin.div_const k
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (k * t)).intervalIntegrable 0 (2 * Real.pi))]
    have hsin : Real.sin (k * (2 * Real.pi)) = 0 := by
      rw [show k * (2 * Real.pi) = ((2 * ((a : ℤ) - (b : ℤ)) : ℤ) : ℝ) * Real.pi by
        dsimp [k]; push_cast; ring, Real.sin_int_mul_pi]
    simp [hsin]
private lemma normSq_sum_exp_I {ι : Type*} (S : Finset ι) (w : ι → ℝ) (m : ι → ℕ) (t : ℝ) :
    Complex.normSq (∑ α ∈ S, (w α : ℂ) * Complex.exp (Complex.I * (m α : ℂ) * (t : ℂ))) =
      ∑ α ∈ S, ∑ β ∈ S, w α * w β * Real.cos (((m α : ℝ) - (m β : ℝ)) * t) := by
  have hexp : ∀ α : ι, (w α : ℂ) * Complex.exp (Complex.I * (m α : ℂ) * (t : ℂ)) =
      ((w α * Real.cos ((m α : ℝ) * t) : ℝ) : ℂ) +
        ((w α * Real.sin ((m α : ℝ) * t) : ℝ) : ℂ) * Complex.I := fun α ↦ by
    rw [show Complex.I * (m α : ℂ) * (t : ℂ) = (((m α : ℝ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_mul, Complex.ofReal_mul]; ring
  simp_rw [hexp]; rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  have hre : ∀ α : ι, (((w α * Real.cos ((m α : ℝ) * t) : ℝ) : ℂ) +
      ((w α * Real.sin ((m α : ℝ) * t) : ℝ) : ℂ) * Complex.I).re =
      w α * Real.cos ((m α : ℝ) * t) := fun _ ↦ by
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  have him : ∀ α : ι, (((w α * Real.cos ((m α : ℝ) * t) : ℝ) : ℂ) +
      ((w α * Real.sin ((m α : ℝ) * t) : ℝ) : ℂ) * Complex.I).im =
      w α * Real.sin ((m α : ℝ) * t) := fun _ ↦ by
    simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
  simp_rw [hre, him, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  calc w α * Real.cos ((m α : ℝ) * t) * (w β * Real.cos ((m β : ℝ) * t)) +
          w α * Real.sin ((m α : ℝ) * t) * (w β * Real.sin ((m β : ℝ) * t))
      = w α * w β * (Real.cos ((m α : ℝ) * t) * Real.cos ((m β : ℝ) * t) +
          Real.sin ((m α : ℝ) * t) * Real.sin ((m β : ℝ) * t)) := by ring
    _ = w α * w β * Real.cos (((m α : ℝ) - (m β : ℝ)) * t) := by rw [← Real.cos_sub, sub_mul]
private lemma collisionRatio_sq_le_phase_integral {d : ℕ} {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (hρ_ne : ρ ≠ 0) (i : Fin d) (N : ℕ) :
    let q := ρ i / totalMass ρ
    collisionRatio ρ N ^ 2 ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (1 - 2 * q * (1 - q) * (1 - Real.cos t)) ^ N := by
  intro q; set R := totalMass ρ; have hR : 0 < R := (totalMass_pos_iff hρ).mpr hρ_ne
  let θ : Fin d → ℝ := fun l ↦ ρ l / R
  have hθ0 : ∀ l, 0 ≤ θ l := fun l ↦ div_nonneg ((mem_normSimplex_iff.mp hρ).1 l).1 hR.le
  have hθ1 : ∑ l : Fin d, θ l = 1 := by
    simp only [θ, ← Finset.sum_div, ← totalMass_def]; exact div_self hR.ne'
  let w : (Fin d → ℕ) → ℝ := fun α ↦ ((N.factorial : ℝ) / (multiFact α : ℝ)) * multiPow θ α
  have hw0 : ∀ α, 0 ≤ w α := fun α ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (multiPow_nonneg hθ0 α)
  have hpointwise : ∀ t : ℝ, (1 - 2 * q * (1 - q) * (1 - Real.cos t)) ^ N =
      ∑ α ∈ multiDegFinset d N, ∑ β ∈ multiDegFinset d N,
        w α * w β * Real.cos ((((α i : ℕ) : ℝ) - ((β i : ℕ) : ℝ)) * t) := fun t ↦ by
    let z : Fin d → ℂ := fun l ↦
      (θ l : ℂ) * if l = i then Complex.exp (Complex.I * (t : ℂ)) else 1
    have hz_sum : ∑ l : Fin d, z l =
        (q : ℂ) * Complex.exp (Complex.I * (t : ℂ)) + ((1 - q : ℝ) : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)]
      have h1 : ∑ l ∈ Finset.univ.erase i, z l = ∑ l ∈ Finset.univ.erase i, (θ l : ℂ) :=
        Finset.sum_congr rfl fun l hl ↦ by simp [z, Finset.ne_of_mem_erase hl]
      have h2 : θ i + ∑ l ∈ Finset.univ.erase i, θ l = 1 := by
        rw [Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i), hθ1]
      rw [show z i = (q : ℂ) * Complex.exp (Complex.I * (t : ℂ)) by simp [z, q, θ, R], h1,
        ← Complex.ofReal_sum]; congr 2; dsimp [q, θ, R] at h2 ⊢; linarith
    have hz_pow : (∑ l : Fin d, z l) ^ N = ∑ α ∈ multiDegFinset d N,
        (w α : ℂ) * Complex.exp (Complex.I * ((α i : ℕ) : ℂ) * (t : ℂ)) := by
      rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ z N, show Finset.piAntidiag Finset.univ N =
        multiDegFinset d N by ext α; simp [Finset.mem_piAntidiag, mem_multiDegFinset_iff,
          multiDeg_def]]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hmult : (Nat.multinomial Finset.univ α : ℂ) = (N.factorial : ℂ) / (multiFact α : ℂ) := by
        rw [eq_div_iff (Nat.cast_ne_zero.mpr (multiFact_pos α).ne'), mul_comm,
          ← mem_multiDegFinset_iff.mp hα]; exact_mod_cast Nat.multinomial_spec Finset.univ α
      have hprod : ∏ l : Fin d, z l ^ α l =
          (multiPow θ α : ℂ) * Complex.exp (Complex.I * ((α i : ℕ) : ℂ) * (t : ℂ)) := by
        simp only [z, mul_pow, Finset.prod_mul_distrib]; congr 1
        · simp [multiPow_def]
        · rw [Finset.prod_eq_single i (fun l _ hli ↦ by simp [hli]) (by simp)]
          simp only [↓reduceIte, ← Complex.exp_nat_mul]; congr 1; ring
      rw [hprod, hmult]; dsimp only [w]; push_cast; ring
    have hnorm_base : Complex.normSq
        ((q : ℂ) * Complex.exp (Complex.I * (t : ℂ)) + ((1 - q : ℝ) : ℂ)) =
        1 - 2 * q * (1 - q) * (1 - Real.cos t) := by
      have hexp : (q : ℂ) * Complex.exp (Complex.I * (t : ℂ)) + ((1 - q : ℝ) : ℂ) =
          ((q * Real.cos t + (1 - q) : ℝ) : ℂ) + ((q * Real.sin t : ℝ) : ℂ) * Complex.I := by
        rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
      rw [hexp, Complex.normSq_apply]
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
        zero_add]; linear_combination (q ^ 2) * Real.cos_sq_add_sin_sq t
    rw [← hnorm_base, ← map_pow, ← hz_sum, hz_pow, normSq_sum_exp_I]
  have hint_eq : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (1 - 2 * q * (1 - q) * (1 - Real.cos t)) ^ N =
      ∑ α ∈ multiDegFinset d N, ∑ β ∈ multiDegFinset d N,
        if α i = β i then w α * w β else 0 := by
    simp_rw [hpointwise]
    rw [intervalIntegral.integral_finsetSum fun α _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ ∑ β ∈ multiDegFinset d N,
        w α * w β * Real.cos ((((α i : ℕ) : ℝ) - ((β i : ℕ) : ℝ)) * t)).intervalIntegrable _ _,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun β _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        w α * w β * Real.cos ((((α i : ℕ) : ℝ) - ((β i : ℕ) : ℝ)) * t)).intervalIntegrable _ _,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_sub_two_pi]
    split_ifs with h
    · have h2pi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [h2pi]
    · ring
  rw [hint_eq, collisionRatio_sq_eq_sum_multinomial_sq hρ hρ_ne N]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hsingle : w α * w α ≤ ∑ β ∈ multiDegFinset d N, (if α i = β i then w α * w β else 0) := by
    simpa using Finset.single_le_sum (f := fun β ↦ if α i = β i then w α * w β else 0)
      (fun β _ ↦ by split_ifs <;> positivity [hw0 α, hw0 β]) hα
  simpa only [sq, θ, R] using hsingle
private lemma cos_le_cos_eps_on_middle {ε t : ℝ} (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2)
    (ht1 : ε ≤ t) (ht2 : t ≤ 2 * Real.pi - ε) : Real.cos t ≤ Real.cos ε := by
  rcases le_total t Real.pi with ht_pi | hpi_t
  · exact Real.strictAntiOn_cos.antitoneOn ⟨hε0.le, by linarith⟩ ⟨by linarith, ht_pi⟩ ht1
  · rw [← Real.cos_two_pi_sub t]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨hε0.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- If at least two components of $\boldsymbol{\rho} \in B_d$ are strictly positive, then
$c_N(\boldsymbol{\rho}) \to 0$ as $N \to \infty$. -/
theorem tendsto_collisionRatio_zero_of_two_pos {d : ℕ} {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (hpos : ∃ i j : Fin d, i ≠ j ∧ 0 < ρ i ∧ 0 < ρ j) :
    Filter.Tendsto (collisionRatio ρ) Filter.atTop (𝓝 0) := by
  rcases hpos with ⟨i, j, hij, hri, hrj⟩
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by rw [h0] at hri; exact lt_irrefl 0 hri
  have hR : 0 < totalMass ρ := (totalMass_pos_iff hρ).mpr hρ_ne
  set q : ℝ := ρ i / totalMass ρ; have hq0 : 0 < q := div_pos hri hR
  have hq1 : q < 1 := by
    rw [div_lt_one hR, totalMass_def]
    have hsplit := Finset.add_sum_erase Finset.univ ρ (Finset.mem_univ i)
    have hj_le := Finset.single_le_sum (fun l _ ↦ ((mem_normSimplex_iff.mp hρ).1 l).1)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    linarith
  let g : ℝ → ℝ := fun t ↦ 1 - 2 * q * (1 - q) * (1 - Real.cos t)
  have hqq_pos : 0 < 2 * q * (1 - q) := by nlinarith
  have hqq_le : 2 * q * (1 - q) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * q - 1)]
  have hg_bounds : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1 := fun t ↦ by
    dsimp only [g]; exact ⟨by nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t],
      by nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t]⟩
  have htend_sq : Tendsto (fun N : ℕ ↦ collisionRatio ρ N ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ; set ε : ℝ := min (Real.pi / 2) (Real.pi * δ / 4)
    have hε_pos : 0 < ε := lt_min (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])
    have hε_pi2 : ε ≤ Real.pi / 2 := min_le_left _ _
    have hε_δ : ε ≤ Real.pi * δ / 4 := min_le_right _ _
    have hcos_lt : Real.cos ε < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hε_pos.le, by linarith [Real.pi_pos]⟩ hε_pos
    set r : ℝ := 1 - 2 * q * (1 - q) * (1 - Real.cos ε)
    have hr_nn : 0 ≤ r := by dsimp [r]; nlinarith [Real.neg_one_le_cos ε]
    have hr_tend : Tendsto (fun N : ℕ ↦ r ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn (by dsimp [r]; nlinarith)
    rw [Metric.tendsto_atTop] at hr_tend; obtain ⟨N₀, hN₀⟩ := hr_tend (δ / 2) (half_pos hδ)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hrN : r ^ N < δ / 2 := by
      have h := hN₀ N hN; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nn N)] at h
    have hint_cont : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ g t ^ N) MeasureTheory.volume a b :=
      fun a b ↦ (by fun_prop : Continuous fun t ↦ g t ^ N).intervalIntegrable a b
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_cont 0 ε) (hint_cont ε (2 * Real.pi))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_cont ε (2 * Real.pi - ε)) (hint_cont (2 * Real.pi - ε) (2 * Real.pi))
    have hI1 : ∫ t in (0 : ℝ)..ε, g t ^ N ≤ ε :=
      (intervalIntegral.integral_mono_on hε_pos.le (hint_cont 0 ε) intervalIntegrable_const
        fun t _ ↦ pow_le_one₀ (hg_bounds t).1 (hg_bounds t).2).trans_eq (by simp)
    have hI3 : ∫ t in (2 * Real.pi - ε)..(2 * Real.pi), g t ^ N ≤ ε :=
      (intervalIntegral.integral_mono_on (by linarith)
        (hint_cont (2 * Real.pi - ε) (2 * Real.pi)) intervalIntegrable_const
        fun t _ ↦ pow_le_one₀ (hg_bounds t).1 (hg_bounds t).2).trans_eq (by simp)
    have hI2 : ∫ t in ε..(2 * Real.pi - ε), g t ^ N ≤ 2 * Real.pi * r ^ N := calc
      ∫ t in ε..(2 * Real.pi - ε), g t ^ N ≤ ∫ _ in ε..(2 * Real.pi - ε), r ^ N :=
        intervalIntegral.integral_mono_on (by linarith) (hint_cont ε (2 * Real.pi - ε))
          intervalIntegrable_const fun t ht ↦ pow_le_pow_left₀ (hg_bounds t).1
            (by dsimp [g, r]; nlinarith [cos_le_cos_eps_on_middle hε_pos hε_pi2 ht.1 ht.2]) N
      _ = (2 * Real.pi - 2 * ε) * r ^ N := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 2 * Real.pi * r ^ N := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_nn N)
    have htot : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g t ^ N ≤ ε / Real.pi + r ^ N :=
      calc (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g t ^ N
          ≤ (2 * Real.pi)⁻¹ * (2 * ε + 2 * Real.pi * r ^ N) :=
            mul_le_mul_of_nonneg_left (by linarith [hsplit1, hsplit2, hI1, hI2, hI3])
              (by positivity [Real.pi_pos])
        _ = ε / Real.pi + r ^ N := by have := Real.pi_pos.ne'; field_simp
    have hε_div : ε / Real.pi ≤ δ / 4 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have hc_sq := collisionRatio_sq_le_phase_integral hρ hρ_ne i N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ Real.sqrt_sq (collisionRatio_pos hρ hρ_ne N).le

/-! ### 4. Compactness Consequences for Multi-Prime Symbols -/

private def natCoordRankOneOp (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
    (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))).comp (lpEvalCLM n)
@[simp] private lemma natCoordRankOneOp_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    natCoordRankOneOp n x m = if m = n then x n else 0 := by
  simp [natCoordRankOneOp, lp.single_apply, Pi.single_apply]
private lemma isCompactOperator_natCoordRankOneOp (n : ℕ) :
    IsCompactOperator (natCoordRankOneOp n) :=
  (isCompactOperator_of_locallyCompactSpace_dom (lpEvalCLM n)).clm_comp
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)))

/-- When at least two components of $\boldsymbol{\rho} \in B_d$ are strictly positive, the diagonal
operator $D_{\boldsymbol{\rho}}$ is compact on $\ell^2(\mathbb{N}_0)$. -/
theorem isCompactOperator_collisionDiagOp {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) (hpos : ∃ i j : Fin d, i ≠ j ∧ 0 < ρ i ∧ 0 < ρ j) :
    IsCompactOperator (collisionDiagOp ρ hρ hρ_ne) := by
  let F : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := fun K ↦
    ∑ n ∈ Finset.range K, (collisionRatio ρ n : ℂ) • natCoordRankOneOp n
  have hF_compact : ∀ K : ℕ, IsCompactOperator (F K) := fun K ↦ by
    induction K with
    | zero => simp [F, isCompactOperator_zero]
    | succ K ih =>
      rw [show F (K + 1) = F K + (collisionRatio ρ K : ℂ) • natCoordRankOneOp K by
        simp [F, Finset.sum_range_succ]]
      exact ih.add ((isCompactOperator_natCoordRankOneOp K).smul _)
  have hF_apply : ∀ K (x : lp (fun _ : ℕ ↦ ℂ) 2) m,
      F K x m = if m < K then (collisionRatio ρ m : ℂ) * x m else 0 := fun K x m ↦ by
    induction K with
    | zero => simp [F]
    | succ K ih =>
      have hstep : F (K + 1) x m =
          F K x m + (collisionRatio ρ K : ℂ) * natCoordRankOneOp K x m := by
        change (∑ n ∈ Finset.range (K + 1), (collisionRatio ρ n : ℂ) • natCoordRankOneOp n) x m = _
        rw [Finset.sum_range_succ]; rfl
      rw [hstep, ih, natCoordRankOneOp_apply]; rcases lt_trichotomy m K with hmlt | rfl | hmgt
      · simp [hmlt, show m < K + 1 by omega, show m ≠ K by omega]
      · simp
      · simp [show ¬ m < K + 1 by omega, show ¬ m < K by omega, show m ≠ K by omega]
  refine isCompactOperator_of_tendsto (l := atTop) ?_ (Filter.Eventually.of_forall hF_compact)
  have hc_lim := tendsto_collisionRatio_zero_of_two_pos hρ hpos; rw [Metric.tendsto_atTop] at *
  intro ε hε; obtain ⟨K₀, hK₀⟩ := hc_lim (ε / 2) (half_pos hε)
  refine ⟨K₀, fun K hK ↦ ?_⟩; rw [dist_eq_norm]
  have hnorm_le : ‖F K - collisionDiagOp ρ hρ hρ_ne‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_
    have hsq : ‖(F K - collisionDiagOp ρ hρ hρ_ne) x‖ ^ 2 ≤ (ε / 2) ^ 2 * ‖x‖ ^ 2 := by
      rw [← tsum_norm_sq_nat, ← tsum_norm_sq_nat, ← tsum_mul_left]
      refine (summable_norm_sq_nat _).tsum_le_tsum (fun m ↦ ?_)
        ((summable_norm_sq_nat x).mul_left ((ε / 2) ^ 2))
      have hm_apply : (F K - collisionDiagOp ρ hρ hρ_ne) x m =
          if m < K then 0 else -(collisionRatio ρ m : ℂ) * x m := by
        change F K x m - collisionDiagOp ρ hρ hρ_ne x m = _
        rw [hF_apply, collisionDiagOp_apply]; split_ifs <;> ring
      rw [hm_apply]; split_ifs with hmK
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
      · have hcm : collisionRatio ρ m < ε / 2 := by
          simpa [Real.dist_eq, abs_of_nonneg (collisionRatio_pos hρ hρ_ne m).le] using
            hK₀ m (by omega)
        rw [norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (collisionRatio_pos hρ hρ_ne m).le, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (collisionRatio_pos hρ hρ_ne m).le hcm.le 2) (sq_nonneg _)
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (half_pos hε).le, Real.sqrt_sq (norm_nonneg _)] at hs
  linarith

/-- When at least two components of $\boldsymbol{\rho} \in B_d$ are strictly positive, the
unsigned reduced Hankel operator $B_{\boldsymbol{\rho}}$ is compact on $\ell^2(\mathbb{N}_0)$. -/
theorem isCompactOperator_reducedHankelOp {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (hpos : ∃ i j : Fin d, i ≠ j ∧ 0 < ρ i ∧ 0 < ρ j) :
    IsCompactOperator (reducedHankelOp ρ hρ) := by
  have hρ_ne : ρ ≠ 0 := by
    rcases hpos with ⟨i, _, _, hri, _⟩; exact fun h0 ↦ by rw [h0] at hri; exact lt_irrefl 0 hri
  rw [reducedHankelOp_eq_collisionDiagOp_conj ρ hρ hρ_ne]
  exact (isCompactOperator_collisionDiagOp hρ hρ_ne hpos).comp_clm _

/-- When at least two components of $\boldsymbol{\rho} \in B_d$ are strictly positive, the signed
reduced Hankel operator $\widetilde{B}_{\boldsymbol{\rho}}$ is compact on
$\ell^2(\mathbb{N}_0)$. -/
theorem isCompactOperator_signedReducedHankelOp {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (hpos : ∃ i j : Fin d, i ≠ j ∧ 0 < ρ i ∧ 0 < ρ j) :
    IsCompactOperator (signedReducedHankelOp ρ hρ) := by
  rw [signedReducedHankelOp_eq_parityUnitary_conj ρ hρ]
  exact ((isCompactOperator_reducedHankelOp hρ hpos).comp_clm _).clm_comp _

private def fstWithLpCLM (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : WithLp 2 (E × F) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ p.ofLp.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun p ↦ by change ‖p.ofLp.1‖ ≤ 1 * ‖p‖; rw [one_mul]; exact norm_fst_le_withLp p
private def inlWithLpCLM (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : E →L[ℂ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ ↦ by apply (WithLp.equiv 2 _).injective; ext <;> simp
      map_smul' := fun _ _ ↦ by apply (WithLp.equiv 2 _).injective; ext <;> simp }
    1 fun x ↦ by change ‖WithLp.toLp 2 (x, (0 : F))‖ ≤ 1 * ‖x‖; rw [one_mul, norm_withLp_inl]

/-- When at least two components of $\boldsymbol{\rho} \in B_d$ are strictly positive, the
multivariate critical Hankel operator $\mathcal{H}_{\boldsymbol{\rho}}$ is compact on
$\ell^2(\mathbb{N}_0^d)$. -/
theorem isCompactOperator_multivariateHankelOp {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (hpos : ∃ i j : Fin d, i ≠ j ∧ 0 < ρ i ∧ 0 < ρ j) :
    IsCompactOperator (multivariateHankelOp ρ hρ) := by
  have hd : 1 ≤ d := by
    rcases hpos with ⟨i, _, _, _, _⟩; exact Nat.one_le_iff_ne_zero.mpr fun hd0 ↦ Fin.elim0 (hd0 ▸ i)
  obtain ⟨ℳ, U, _, hU⟩ := multivariateHankelOp_unitaryEquiv_signedReducedHankelOp hd ρ hρ
  let post : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
    (U.symm : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ↥ℳᗮ) →L[ℂ]
      lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2).comp (inlWithLpCLM (lp (fun _ : ℕ ↦ ℂ) 2) ↥ℳᗮ)
  let pre : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (fstWithLpCLM (lp (fun _ : ℕ ↦ ℂ) 2) ↥ℳᗮ).comp
      (U : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ↥ℳᗮ))
  have hfac : multivariateHankelOp ρ hρ = post.comp ((signedReducedHankelOp ρ hρ).comp pre) := by
    ext x α
    have hx : multivariateHankelOp ρ hρ x = U.symm (U (multivariateHankelOp ρ hρ x)) := by simp
    rw [hx, hU x]; rfl
  rw [hfac]; exact ((isCompactOperator_signedReducedHankelOp hρ hpos).comp_clm pre).clm_comp post

/-! ### 5. Concrete Two-Prime Benchmark Witness -/

/-- Canonical two-prime benchmark parameter vector $\boldsymbol{\rho} = (1/3, 1/3) \in B_2$. -/
def twoPrimeBenchmarkRho : Fin 2 → ℝ := ![1 / 3, 1 / 3]
/-- Unfolding lemma for `twoPrimeBenchmarkRho`. -/
theorem twoPrimeBenchmarkRho_def : twoPrimeBenchmarkRho = ![1 / 3, 1 / 3] := by rfl
/-- Total mass of `twoPrimeBenchmarkRho` is `2 / 3`. -/
@[simp] theorem totalMass_twoPrimeBenchmarkRho : totalMass twoPrimeBenchmarkRho = 2 / 3 := by
  rw [totalMass_def, Fin.sum_univ_two, twoPrimeBenchmarkRho_def]; norm_num
/-- `twoPrimeBenchmarkRho` belongs to `normSimplex 2`. -/
theorem twoPrimeBenchmarkRho_mem_normSimplex : twoPrimeBenchmarkRho ∈ normSimplex 2 := by
  rw [mem_normSimplex_iff]; refine ⟨fun j ↦ by fin_cases j <;> norm_num [twoPrimeBenchmarkRho], ?_⟩
  rw [Fin.sum_univ_two, twoPrimeBenchmarkRho_def]; norm_num
/-- Both coordinates of `twoPrimeBenchmarkRho` are strictly positive. -/
theorem twoPrimeBenchmarkRho_two_pos :
    ∃ i j : Fin 2, i ≠ j ∧ 0 < twoPrimeBenchmarkRho i ∧ 0 < twoPrimeBenchmarkRho j :=
  ⟨0, 1, by decide, by norm_num [twoPrimeBenchmarkRho], by norm_num [twoPrimeBenchmarkRho]⟩
/-- Strict boundary layer inequality on `twoPrimeBenchmarkRho` for every $N \ge 1$. -/
theorem boundaryLayerNorm_twoPrimeBenchmarkRho_lt {N : ℕ} (hN : 1 ≤ N) :
    boundaryLayerNorm twoPrimeBenchmarkRho N <
      (totalMass twoPrimeBenchmarkRho / 2) ^ N / (N.factorial : ℝ) :=
  lt_of_le_of_ne (boundaryLayerNorm_le twoPrimeBenchmarkRho_mem_normSimplex N) fun heq ↦
    absurd (((boundaryLayerNorm_eq_iff twoPrimeBenchmarkRho_mem_normSimplex hN).mp heq) 0 1
      (by norm_num [twoPrimeBenchmarkRho]) (by norm_num [twoPrimeBenchmarkRho])) (by decide)
/-- Strict concentration deficit on `twoPrimeBenchmarkRho`. -/
theorem norm_multivariateHankelOp_twoPrimeBenchmarkRho_lt :
    ‖multivariateHankelOp twoPrimeBenchmarkRho twoPrimeBenchmarkRho_mem_normSimplex‖ <
      hankelNormProfile (totalMass twoPrimeBenchmarkRho) :=
  lt_of_le_of_ne (norm_multivariateHankelOp_le_hankelNormProfile twoPrimeBenchmarkRho
    twoPrimeBenchmarkRho_mem_normSimplex) fun heq ↦ absurd
      (((norm_multivariateHankelOp_eq_hankelNormProfile_iff
        twoPrimeBenchmarkRho_mem_normSimplex).mp heq) 0 1
        (by norm_num [twoPrimeBenchmarkRho]) (by norm_num [twoPrimeBenchmarkRho])) (by decide)
/-- The collision ratios `collisionRatio twoPrimeBenchmarkRho N` converge to `0` as `N → ∞`. -/
theorem tendsto_collisionRatio_twoPrimeBenchmarkRho :
    Filter.Tendsto (collisionRatio twoPrimeBenchmarkRho) Filter.atTop (𝓝 0) :=
  tendsto_collisionRatio_zero_of_two_pos twoPrimeBenchmarkRho_mem_normSimplex
    twoPrimeBenchmarkRho_two_pos
/-- The multivariate Hankel operator at `twoPrimeBenchmarkRho` is compact. -/
theorem isCompactOperator_multivariateHankelOp_twoPrimeBenchmarkRho :
    IsCompactOperator
      (multivariateHankelOp twoPrimeBenchmarkRho twoPrimeBenchmarkRho_mem_normSimplex) :=
  isCompactOperator_multivariateHankelOp twoPrimeBenchmarkRho_mem_normSimplex
    twoPrimeBenchmarkRho_two_pos

end Papers.arxiv_2608_26041
