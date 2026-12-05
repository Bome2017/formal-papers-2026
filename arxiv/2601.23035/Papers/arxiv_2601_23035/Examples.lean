module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23035.CriticalRate
public import Papers.arxiv_2601_23035.PolynomialRate

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Intended-Domain Non-Vacuity Examples for TRIGA

Formalization of concrete non-strongly-convex convex optimization problems satisfying all
hypotheses of the main TRIGA convergence theorems (`triga_polynomial_convergence_rate` and
`triga_critical_convergence_rate`), verifying joint intended-domain non-vacuity:

1. An arbitrary real Hilbert space problem `rankOneQuadObj u` along a unit direction `u : H`
   (`L = 1`, `minNormMinimizer = u`), demonstrating non-vacuity in infinite-dimensional Hilbert
   spaces without finite-dimensionality or strong convexity.
2. Problem 1 of Section 4 ( in
   `AHN_12-01-2026.tex`, `arXiv:2601.23035`): the separable
   rank-deficient quadratic `f(x) = (1 / 2) ∑_{i=1}^n (x_{2i-1} + x_{2i} - 1)^2` on
   `EuclideanSpace ℝ (Fin (2 * n))` (`L = 2`, `x* = (1 / 2, ..., 1 / 2)`).

## Main declarations

* `Papers.arxiv_2601_23035.rankOneQuadObj`, `Papers.arxiv_2601_23035.rankOneQuadGrad`,
  `Papers.arxiv_2601_23035.rankOneQuad_polynomial_rate`,
  `Papers.arxiv_2601_23035.rankOneQuad_critical_rate`: arbitrary Hilbert space instantiation.
* `Papers.arxiv_2601_23035.simpleQuadObj`, `Papers.arxiv_2601_23035.simpleQuadGrad`,
  `Papers.arxiv_2601_23035.simpleQuadMin`,
  `Papers.arxiv_2601_23035.simpleQuad_polynomial_rate`,
  `Papers.arxiv_2601_23035.simpleQuad_critical_rate`: Section 4 Problem 1 instantiation on
  `EuclideanSpace ℝ (Fin (2 * n))`.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`):
* Section 4.1 (, lines 1146–1155): `simpleQuadObj`,
  `simpleQuadGrad`, `simpleQuadMin`, `simpleQuad_polynomial_rate`, `simpleQuad_critical_rate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace

/-! ### Arbitrary real Hilbert space example -/

section RankOneHilbert

/-- Non-strongly-convex quadratic objective `f x = (⟪x, u⟫ - 1) ^ 2 / 2` along a direction
`u : H` in an arbitrary real Hilbert space `H`. -/
def rankOneQuadObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u x : H) : ℝ :=
  (⟪x, u⟫_ℝ - 1) ^ 2 / 2

/-- Definitional formula for `rankOneQuadObj`. -/
theorem rankOneQuadObj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u x : H) : rankOneQuadObj u x = (⟪x, u⟫_ℝ - 1) ^ 2 / 2 := by rfl

/-- Gradient map `x ↦ (⟪x, u⟫ - 1) • u` of `rankOneQuadObj u`. -/
def rankOneQuadGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u x : H) : H :=
  (⟪x, u⟫_ℝ - 1) • u

/-- Definitional formula for `rankOneQuadGrad`. -/
theorem rankOneQuadGrad_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u x : H) : rankOneQuadGrad u x = (⟪x, u⟫_ℝ - 1) • u := by rfl

/-- Convexity of `rankOneQuadObj u` on `Set.univ` in any real inner product space `H`. -/
theorem convexOn_rankOneQuadObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) : ConvexOn ℝ Set.univ (rankOneQuadObj u) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [rankOneQuadObj_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
  have ha : a = 1 - b := by linarith
  have hdiff :
      a * ((⟪x, u⟫_ℝ - 1) ^ 2 / 2) + b * ((⟪y, u⟫_ℝ - 1) ^ 2 / 2) -
          (a * ⟪x, u⟫_ℝ + b * ⟪y, u⟫_ℝ - 1) ^ 2 / 2 =
        a * b / 2 * (⟪x, u⟫_ℝ - ⟪y, u⟫_ℝ) ^ 2 := by
    rw [ha]
    ring
  have hnn : 0 ≤ a * b / 2 * (⟪x, u⟫_ℝ - ⟪y, u⟫_ℝ) ^ 2 := by positivity
  linarith

/-- For any unit vector `u : H` (`‖u‖ = 1`), `rankOneQuadObj u` has `1`-Lipschitz gradient
`rankOneQuadGrad u`. -/
theorem hasLipschitzGrad_rankOneQuadObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : H} (hu : ‖u‖ = 1) :
    TauCeti.HasLipschitzGrad 1 (rankOneQuadObj u) (rankOneQuadGrad u) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin :
        HasFDerivAt (fun z : H ↦ ⟪z, u⟫_ℝ - 1) (innerSL ℝ u : H →L[ℝ] ℝ) x := by
      have hid := (innerSL ℝ u).hasFDerivAt (x := x)
      simpa only [innerSL_apply_apply, real_inner_comm] using hid.sub_const (1 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (⟪x, u⟫_ℝ - 1) (⟪x, u⟫_ℝ - 1) := by
      have hmul := ((hasDerivAt_id (⟪x, u⟫_ℝ - 1)).mul
        (hasDerivAt_id (⟪x, u⟫_ℝ - 1))).div_const 2
      exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [sq])).congr_deriv (by simp only [id_eq]; ring)
    have hcomp := hsq.comp_hasFDerivAt x hlin
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [rankOneQuadGrad_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
  · have hdiff : rankOneQuadGrad u x - rankOneQuadGrad u y = ⟪x - y, u⟫_ℝ • u := by
      simp only [rankOneQuadGrad_apply, inner_sub_left]
      module
    rw [hdiff, norm_smul, hu, mul_one, one_mul, Real.norm_eq_abs]
    calc |⟪x - y, u⟫_ℝ| ≤ ‖x - y‖ * ‖u‖ := abs_real_inner_le_norm (x - y) u
      _ = ‖x - y‖ := by rw [hu, mul_one]

/-- When `‖u‖ = 1`, `u` belongs to `minimizerSet (rankOneQuadObj u)` and equals
`minNormMinimizer (rankOneQuadObj u)`. -/
theorem minNormMinimizer_rankOneQuadObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u : H} (hu : ‖u‖ = 1) :
    u ∈ minimizerSet (rankOneQuadObj u) ∧ minNormMinimizer (rankOneQuadObj u) = u := by
  have hmem : u ∈ minimizerSet (rankOneQuadObj u) := by
    rw [mem_minimizerSet_iff, isMinOn_iff]
    intro z _
    have hu_in : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [rankOneQuadObj_apply, hu_in, sub_self, zero_pow two_ne_zero, zero_div]
    positivity
  refine ⟨hmem, (eq_minNormMinimizer_of_mem_of_norm_le (convexOn_rankOneQuadObj u)
    (hasLipschitzGrad_rankOneQuadObj hu).continuous ⟨u, hmem⟩ hmem fun z hz ↦ ?_).symm⟩
  have hfz : rankOneQuadObj u z ≤ rankOneQuadObj u u :=
    (mem_minimizerSet_iff.mp hz) (Set.mem_univ u)
  have hu_in : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [rankOneQuadObj_apply, hu_in, sub_self, zero_pow two_ne_zero, zero_div] at hfz
  have hsq : (⟪z, u⟫_ℝ - 1) ^ 2 ≤ 0 := by linarith
  have hinner : ⟪z, u⟫_ℝ = 1 := by nlinarith
  have hcs := abs_real_inner_le_norm z u
  rw [hinner, abs_one, hu, mul_one] at hcs
  linarith [hu]

/-- Joint intended-domain non-vacuity of the polynomial convergence theorem on an arbitrary
real Hilbert space `H` for `rankOneQuadObj u`. -/
theorem rankOneQuad_polynomial_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : H} (hu : ‖u‖ = 1) {p s δ : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) (x₀ x₁ : H) :
    let f := rankOneQuadObj u
    let g := rankOneQuadGrad u
    let ε : ℕ → ℝ := fun k ↦ 1 / (k : ℝ) ^ p
    let x := trigaIter g ε δ s x₀ x₁
    ((fun k : ℕ ↦ f (x k) - f u) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ p) ∧
    ((fun k : ℕ ↦ ‖x k - viscosityPoint f (1 / (k : ℝ) ^ p)‖ ^ 2) =O[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 - p) / 2)) ∧
    Tendsto x atTop (𝓝 u) ∧
    ((fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 + p) / 4)) := by
  have ⟨hmem, hstar⟩ := minNormMinimizer_rankOneQuadObj hu
  simpa only [hstar] using triga_polynomial_convergence_rate (convexOn_rankOneQuadObj u)
    (hasLipschitzGrad_rankOneQuadObj hu) ⟨u, hmem⟩ hp0 hp2 hs hδ (by linarith)
    (isTrigaSeq_trigaIter (rankOneQuadGrad u) (fun k ↦ 1 / (k : ℝ) ^ p) δ s x₀ x₁)

/-- Joint intended-domain non-vacuity of the critical `O(1 / k ^ 2)` convergence theorem on an
arbitrary real Hilbert space `H` for `rankOneQuadObj u`. -/
theorem rankOneQuad_critical_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : H} (hu : ‖u‖ = 1) {s δ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ)
    (x₀ x₁ : H) :
    ∃ a b q lam c : ℝ, 0 < c ∧ TrigaK1 δ s 1 a b q lam ∧
      ((fun k : ℕ ↦ rankOneQuadObj u (trigaIter (rankOneQuadGrad u) (fun j ↦ c / (j : ℝ) ^ 2)
          δ s x₀ x₁ k) - rankOneQuadObj u u) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
      ((fun k : ℕ ↦ trigaIter (rankOneQuadGrad u) (fun j ↦ c / (j : ℝ) ^ 2) δ s x₀ x₁ k -
          trigaIter (rankOneQuadGrad u) (fun j ↦ c / (j : ℝ) ^ 2) δ s x₀ x₁ (k - 1)) =O[atTop]
        fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨hmem, hstar⟩ := minNormMinimizer_rankOneQuadObj hu
  obtain ⟨a, b, q, lam, c, hc, hK1, hc_bound⟩ :=
    exists_critical_rate_params_of_mul_lt_one hδ hs zero_le_one (by linarith)
  have hrate := triga_critical_convergence_rate (convexOn_rankOneQuadObj u)
    (hasLipschitzGrad_rankOneQuadObj hu) ⟨u, hmem⟩ hs hc hK1 hc_bound
    (isTrigaSeq_trigaIter (rankOneQuadGrad u) (fun j ↦ c / (j : ℝ) ^ 2) δ s x₀ x₁)
  rw [hstar] at hrate
  exact ⟨a, b, q, lam, c, hc, hK1, hrate.1, hrate.2⟩

end RankOneHilbert

/-! ### Section 4 Problem 1 on `EuclideanSpace ℝ (Fin (2 * n))` -/

section SimpleQuadraticProblem

private def pairEven {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.1, by omega⟩

private def pairOdd {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.1 + 1, by omega⟩

private def pairVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin (2 * n)) :=
  EuclideanSpace.single (pairEven i) 1 + EuclideanSpace.single (pairOdd i) 1

private def pairEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv p := by
    ext <;> simp <;> omega
  right_inv k := by
    ext
    simp
    omega

private lemma sum_fin_two_mul {n : ℕ} (g : Fin (2 * n) → ℝ) :
    ∑ j : Fin (2 * n), g j = ∑ i : Fin n, (g (pairEven i) + g (pairOdd i)) := by
  rw [← Fintype.sum_equiv (pairEquiv n) (fun p ↦ g (pairEquiv n p)) g fun _ ↦ rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

private lemma inner_pairVec {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) (i : Fin n) :
    ⟪x, pairVec n i⟫_ℝ = x (pairEven i) + x (pairOdd i) := by
  rw [pairVec, inner_add_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp

private lemma inner_pairVec_pairVec {n : ℕ} (i j : Fin n) :
    ⟪pairVec n i, pairVec n j⟫_ℝ = if i = j then 2 else 0 := by
  rw [inner_pairVec, pairVec, PiLp.add_apply, PiLp.add_apply, PiLp.single_apply,
    PiLp.single_apply, PiLp.single_apply, PiLp.single_apply]
  have h1 : pairEven j ≠ pairOdd i := fun h ↦ by
    have := congrArg Fin.val h
    simp [pairEven, pairOdd] at this
    omega
  have h2 : pairOdd j ≠ pairEven i := fun h ↦ by
    have := congrArg Fin.val h
    simp [pairEven, pairOdd] at this
    omega
  have h3 : (pairEven j = pairEven i) ↔ i = j := by
    simp [pairEven, Fin.ext_iff]
    omega
  have h4 : (pairOdd j = pairOdd i) ↔ i = j := by
    simp [pairOdd, Fin.ext_iff]
    omega
  by_cases hij : i = j
  · subst hij
    simp [h1, h2]
    norm_num
  · simp [hij, h1, h2, h3, h4]

/-- Separable pairwise-coupled quadratic objective on `EuclideanSpace ℝ (Fin (2 * n))`:
`f(x) = (1 / 2) ∑_{i=0}^{n-1} (x_{2i} + x_{2i+1} - 1)^2`. -/
def simpleQuadObj (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) : ℝ :=
  1 / 2 * ∑ i : Fin n, (x (pairEven i) + x (pairOdd i) - 1) ^ 2

/-- Definitional formula for `simpleQuadObj`. -/
theorem simpleQuadObj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    simpleQuadObj n x =
      1 / 2 * ∑ i : Fin n, (x (⟨2 * i.1, by omega⟩) + x (⟨2 * i.1 + 1, by omega⟩) - 1) ^ 2 := by
  rfl

/-- Gradient of `simpleQuadObj n` on `EuclideanSpace ℝ (Fin (2 * n))`. -/
def simpleQuadGrad (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℝ (Fin (2 * n)) :=
  ∑ i : Fin n, (x (pairEven i) + x (pairOdd i) - 1) • pairVec n i

/-- Minimum-norm solution `x* = (1 / 2, ..., 1 / 2)` for `simpleQuadObj n`. -/
def simpleQuadMin (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 (fun _ : Fin (2 * n) ↦ (1 / 2 : ℝ))

/-- Coordinate evaluation of `simpleQuadMin`. -/
@[simp]
theorem simpleQuadMin_apply (n : ℕ) (j : Fin (2 * n)) : simpleQuadMin n j = 1 / 2 := by rfl

/-- Convexity of `simpleQuadObj n` on `Set.univ`. -/
theorem convexOn_simpleQuadObj (n : ℕ) : ConvexOn ℝ Set.univ (simpleQuadObj n) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [simpleQuadObj, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ha : a = 1 - b := by linarith
  have hdiff :
      a * (1 / 2 * (x (pairEven i) + x (pairOdd i) - 1) ^ 2) +
          b * (1 / 2 * (y (pairEven i) + y (pairOdd i) - 1) ^ 2) -
          1 / 2 * (a * x (pairEven i) + b * y (pairEven i) +
            (a * x (pairOdd i) + b * y (pairOdd i)) - 1) ^ 2 =
        a * b / 2 * ((x (pairEven i) + x (pairOdd i)) - (y (pairEven i) + y (pairOdd i))) ^ 2 := by
    rw [ha]
    ring
  have hnn : 0 ≤
      a * b / 2 * ((x (pairEven i) + x (pairOdd i)) - (y (pairEven i) + y (pairOdd i))) ^ 2 := by
    positivity
  linarith

/-- `simpleQuadObj n` has `2`-Lipschitz gradient `simpleQuadGrad n` on
`EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem hasLipschitzGrad_simpleQuadObj (n : ℕ) :
    TauCeti.HasLipschitzGrad 2 (simpleQuadObj n) (simpleQuadGrad n) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hterm : ∀ i : Fin n,
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
            1 / 2 * (z (pairEven i) + z (pairOdd i) - 1) ^ 2)
          (innerSL ℝ ((x (pairEven i) + x (pairOdd i) - 1) • pairVec n i) :
            EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) x := fun i ↦ by
      have hlin : HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦ z (pairEven i) + z (pairOdd i) - 1)
          (innerSL ℝ (pairVec n i) : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) x := by
        have hid := (innerSL ℝ (pairVec n i)).hasFDerivAt (x := x)
        refine (hid.sub_const (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [innerSL_apply_apply, real_inner_comm, inner_pairVec]
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 / 2 * t ^ 2) (x (pairEven i) + x (pairOdd i) - 1)
          (x (pairEven i) + x (pairOdd i) - 1) := by
        have hmul := ((hasDerivAt_id (x (pairEven i) + x (pairOdd i) - 1)).mul
          (hasDerivAt_id (x (pairEven i) + x (pairOdd i) - 1))).const_mul (1 / 2 : ℝ)
        exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
          simp [sq])).congr_deriv (by simp only [id_eq]; ring)
      refine (hsq.comp_hasFDerivAt x hlin).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        innerSL_apply_apply, real_inner_smul_left]
    have hsum : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
          ∑ i : Fin n, 1 / 2 * (z (pairEven i) + z (pairOdd i) - 1) ^ 2)
        (∑ i : Fin n, (innerSL ℝ ((x (pairEven i) + x (pairOdd i) - 1) • pairVec n i) :
          EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ hterm i
    have heq :
        (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
          ∑ i : Fin n, 1 / 2 * (z (pairEven i) + z (pairOdd i) - 1) ^ 2) = simpleQuadObj n := by
      ext z
      simp [simpleQuadObj, Finset.mul_sum]
    rw [heq, ← map_sum (innerSL ℝ)] at hsum
    exact hsum
  · set c : Fin n → ℝ := fun i ↦ (x - y) (pairEven i) + (x - y) (pairOdd i)
    have hdiff : simpleQuadGrad n x - simpleQuadGrad n y = ∑ i : Fin n, c i • pairVec n i := by
      simp only [simpleQuadGrad, ← Finset.sum_sub_distrib, c, PiLp.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      congr 1
      ring
    have hnorm_grad : ‖∑ i : Fin n, c i • pairVec n i‖ ^ 2 = ∑ i : Fin n, 2 * (c i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, inner_sum]
      have hrow : ∑ j : Fin n, ⟪pairVec n i, c j • pairVec n j⟫_ℝ = 2 * c i := by
        have hid : ∀ j : Fin n,
            ⟪pairVec n i, c j • pairVec n j⟫_ℝ = if i = j then 2 * c i else 0 := fun j ↦ by
          rw [real_inner_smul_right, inner_pairVec_pairVec]
          by_cases hij : i = j <;> simp [hij, mul_comm]
        simp [hid]
      rw [hrow]
      ring
    have hnorm_xy : ‖x - y‖ ^ 2 =
        ∑ i : Fin n, ((x - y) (pairEven i) ^ 2 + (x - y) (pairOdd i) ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, sum_fin_two_mul]
    have hsq_le : ‖simpleQuadGrad n x - simpleQuadGrad n y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [hdiff, hnorm_grad, mul_pow, hnorm_xy, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [c]
      nlinarith [sq_nonneg ((x - y) (pairEven i) - (x - y) (pairOdd i))]
    nlinarith [norm_nonneg (simpleQuadGrad n x - simpleQuadGrad n y), norm_nonneg (x - y)]

/-- `simpleQuadMin n` belongs to `minimizerSet (simpleQuadObj n)` and equals
`minNormMinimizer (simpleQuadObj n)`. -/
theorem minNormMinimizer_simpleQuadObj (n : ℕ) :
    simpleQuadMin n ∈ minimizerSet (simpleQuadObj n) ∧
      minNormMinimizer (simpleQuadObj n) = simpleQuadMin n := by
  have hmem : simpleQuadMin n ∈ minimizerSet (simpleQuadObj n) := by
    rw [mem_minimizerSet_iff, isMinOn_iff]
    intro z _
    have h0 : simpleQuadObj n (simpleQuadMin n) = 0 := by
      simp [simpleQuadObj]
      norm_num
    rw [h0]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨hmem, (eq_minNormMinimizer_of_mem_of_norm_le (convexOn_simpleQuadObj n)
    (hasLipschitzGrad_simpleQuadObj n).continuous ⟨simpleQuadMin n, hmem⟩ hmem fun z hz ↦ ?_).symm⟩
  have hfz : simpleQuadObj n z ≤ simpleQuadObj n (simpleQuadMin n) :=
    (mem_minimizerSet_iff.mp hz) (Set.mem_univ _)
  have h0 : simpleQuadObj n (simpleQuadMin n) = 0 := by
    simp [simpleQuadObj]
    norm_num
  rw [h0, simpleQuadObj] at hfz
  have hsum_zero : ∑ i : Fin n, (z (pairEven i) + z (pairOdd i) - 1) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpair : ∀ i : Fin n, z (pairEven i) + z (pairOdd i) = 1 := fun i ↦ by
    have hsq := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _) |>.mp hsum_zero i
      (Finset.mem_univ i)
    have hzero := sq_eq_zero_iff.mp hsq
    linarith
  have hnorm_sq : ‖simpleQuadMin n‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      sum_fin_two_mul, sum_fin_two_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [simpleQuadMin_apply]
    nlinarith [hpair i, sq_nonneg (z (pairEven i) - z (pairOdd i))]
  nlinarith [norm_nonneg (simpleQuadMin n), norm_nonneg z]

/-- Joint intended-domain non-vacuity of the polynomial convergence theorem on `simpleQuadObj n`
(`EuclideanSpace ℝ (Fin (2 * n))`, `L = 2`, `x* = (1 / 2, ..., 1 / 2)`). -/
theorem simpleQuad_polynomial_rate (n : ℕ) {p s δ : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hs : 0 < s) (hs2 : 2 * s < 1) (hδ : 0 < δ) (x₀ x₁ : EuclideanSpace ℝ (Fin (2 * n))) :
    let f := simpleQuadObj n
    let g := simpleQuadGrad n
    let ε : ℕ → ℝ := fun k ↦ 1 / (k : ℝ) ^ p
    let x := trigaIter g ε δ s x₀ x₁
    ((fun k : ℕ ↦ f (x k) - f (simpleQuadMin n)) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ p) ∧
    ((fun k : ℕ ↦ ‖x k - viscosityPoint f (1 / (k : ℝ) ^ p)‖ ^ 2) =O[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 - p) / 2)) ∧
    Tendsto x atTop (𝓝 (simpleQuadMin n)) ∧
    ((fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ ((2 + p) / 4)) := by
  have ⟨hmem, hstar⟩ := minNormMinimizer_simpleQuadObj n
  simpa only [hstar] using triga_polynomial_convergence_rate (convexOn_simpleQuadObj n)
    (hasLipschitzGrad_simpleQuadObj n) ⟨simpleQuadMin n, hmem⟩ hp0 hp2 hs hδ hs2
    (isTrigaSeq_trigaIter (simpleQuadGrad n) (fun k ↦ 1 / (k : ℝ) ^ p) δ s x₀ x₁)

/-- Joint intended-domain non-vacuity of the critical `O(1 / k ^ 2)` convergence theorem on
`simpleQuadObj n` (`EuclideanSpace ℝ (Fin (2 * n))`, `L = 2`, `x* = (1 / 2, ..., 1 / 2)`). -/
theorem simpleQuad_critical_rate (n : ℕ) {s δ : ℝ} (hs : 0 < s) (hs2 : 2 * s < 1) (hδ : 0 < δ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin (2 * n))) :
    ∃ a b q lam c : ℝ, 0 < c ∧ TrigaK1 δ s 2 a b q lam ∧
      ((fun k : ℕ ↦ simpleQuadObj n (trigaIter (simpleQuadGrad n) (fun j ↦ c / (j : ℝ) ^ 2)
          δ s x₀ x₁ k) - simpleQuadObj n (simpleQuadMin n)) =O[atTop]
        fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
      ((fun k : ℕ ↦ trigaIter (simpleQuadGrad n) (fun j ↦ c / (j : ℝ) ^ 2) δ s x₀ x₁ k -
          trigaIter (simpleQuadGrad n) (fun j ↦ c / (j : ℝ) ^ 2) δ s x₀ x₁ (k - 1)) =O[atTop]
        fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨hmem, hstar⟩ := minNormMinimizer_simpleQuadObj n
  obtain ⟨a, b, q, lam, c, hc, hK1, hc_bound⟩ :=
    exists_critical_rate_params_of_mul_lt_one hδ hs (by norm_num) hs2
  have hrate := triga_critical_convergence_rate (convexOn_simpleQuadObj n)
    (hasLipschitzGrad_simpleQuadObj n) ⟨simpleQuadMin n, hmem⟩ hs hc hK1 hc_bound
    (isTrigaSeq_trigaIter (simpleQuadGrad n) (fun j ↦ c / (j : ℝ) ^ 2) δ s x₀ x₁)
  rw [hstar] at hrate
  exact ⟨a, b, q, lam, c, hc, hK1, hrate.1, hrate.2⟩

end SimpleQuadraticProblem

end

end Papers.arxiv_2601_23035
