module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Neha, "Geronimus transformation and
   Sobolev-type orthogonal polynomials", arXiv:2604.10276v1, https://arxiv.org/abs/2604.10276v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2604_10276.DoubleGeronimus
public import Papers.arxiv_2604_10276.DoubleGeronimusJacobi

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sobolev Orthogonal Polynomials, Christoffel–Darboux Kernels, and Determinantal Formulas

Formalizes the Sobolev inner product perturbed by point evaluation and first derivative at `a : ℝ`,
uniqueness and existence of the associated monic Sobolev orthogonal polynomial sequence `Q_n^{M,N}`
via the Christoffel–Darboux kernel and its mixed derivatives, scale invariance and scaling
equivariance under nonzero basis rescalings, the `2 × 2` and `3 × 3` determinantal formulas, and
the Jacobi instantiation under standard Lean axioms.

## Main declarations

* `sobolevInner`, `sobolevNormSq`, `IsSobolevOrthogonalSeq`,
  `IsSobolevOrthogonalSeq.eq_of_isSobolevOrthogonalSeq`.
* `cdKernelDeriv`, `cdKernelDerivPoly`, `cdKernelDeriv_cauchy_schwarz`,
  `measurePolyInner_cdKernelDerivPoly_zero`, `measurePolyInner_cdKernelDerivPoly_one`,
  `cdKernelDeriv_scale_invariant`, `cdKernelDerivPoly_scale_invariant`.
* `sobolevDet`, `sobolevEvalAt`, `sobolevDerivAt`, `sobolevPoly`, `sobolevDet_scale_invariant`,
  `sobolevEvalAt_scale`, `sobolevDerivAt_scale`, `sobolevPoly_scale`, `sobolevPoly_connection_eq`,
  `isSobolevOrthogonalSeq_sobolevPoly`, `eval_sobolevPoly_eq_det_three_div`,
  `sobolevPoly_jacobi_instantiation`.

## Source correspondence

* Section 1 (`Neha_DG_STP.tex`, lines 135–147): `sobolevInner`, `sobolevNormSq`,
  `IsSobolevOrthogonalSeq`.
* Section 3 (`Neha_DG_STP.tex`, lines 289–335): `cdKernelDeriv`, `cdKernelDerivPoly`, `sobolevDet`,
  `sobolevEvalAt`, `sobolevDerivAt`, `sobolevPoly`, `sobolevPoly_connection_eq`,
  `sobolevEvalAt_eq_det_div`, `sobolevDerivAt_eq_det_div`, `eval_sobolevPoly_eq_det_three_div`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Nat

namespace Papers.arxiv_2604_10276

private lemma degree_C_mul_le_self (c : ℝ) (p : ℝ[X]) : (C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [degree_C_mul hc]

private lemma degree_sub_C_mul_lt_of {Q : ℕ → ℝ[X]} (hmon : ∀ n, (Q n).Monic)
    (hdeg : ∀ n, (Q n).natDegree = n) {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    (p - C (p.coeff m) * Q m).degree < (m : WithBot ℕ) := by
  by_cases hr0 : p - C (p.coeff m) * Q m = 0
  · simp [hr0]
  · have hle : (p - C (p.coeff m) * Q m).natDegree ≤ m :=
      (natDegree_sub_le p _).trans (max_le hp ((natDegree_C_mul_le _ (Q m)).trans (hdeg m).le))
    have hQm : (Q m).coeff m = 1 := by
      simpa [leadingCoeff, hdeg m] using (hmon m).leadingCoeff
    have hlt : (p - C (p.coeff m) * Q m).natDegree < m := lt_of_le_of_ne hle fun heq ↦
      leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; simp [hQm])
    rw [degree_eq_natDegree hr0]; exact WithBot.coe_lt_coe.mpr hlt

/-! ### Sobolev inner product and orthogonal polynomial sequences -/

/-- Sobolev inner product `⟨p, q⟩_S = ∫ p q dμ + M p(a) q(a) + N p'(a) q'(a)` on `ℝ[X]`. -/
def sobolevInner (μ : Measure ℝ) (a M N : ℝ) (p q : ℝ[X]) : ℝ :=
  measurePolyInner μ p q + M * p.eval a * q.eval a +
    N * p.derivative.eval a * q.derivative.eval a

theorem sobolevInner_def (μ : Measure ℝ) (a M N : ℝ) (p q : ℝ[X]) :
    sobolevInner μ a M N p q = measurePolyInner μ p q + M * p.eval a * q.eval a +
      N * p.derivative.eval a * q.derivative.eval a := (rfl)

theorem sobolevInner_comm (μ : Measure ℝ) (a M N : ℝ) (p q : ℝ[X]) :
    sobolevInner μ a M N p q = sobolevInner μ a M N q p := by
  simp only [sobolevInner_def, measurePolyInner_comm]; ring

@[simp, grind =] theorem sobolevInner_zero_left (μ : Measure ℝ) (a M N : ℝ) (q : ℝ[X]) :
    sobolevInner μ a M N 0 q = 0 := by simp [sobolevInner_def]

@[simp, grind =] theorem sobolevInner_zero_right (μ : Measure ℝ) (a M N : ℝ) (p : ℝ[X]) :
    sobolevInner μ a M N p 0 = 0 := by simp [sobolevInner_def]

theorem sobolevInner_C_mul_left (μ : Measure ℝ) (a M N c : ℝ) (p q : ℝ[X]) :
    sobolevInner μ a M N (C c * p) q = c * sobolevInner μ a M N p q := by
  simp only [sobolevInner_def, measurePolyInner_C_mul_left, eval_mul, eval_C, derivative_C_mul]
  ring

theorem sobolevInner_C_mul_right (μ : Measure ℝ) (a M N c : ℝ) (p q : ℝ[X]) :
    sobolevInner μ a M N p (C c * q) = c * sobolevInner μ a M N p q := by
  rw [sobolevInner_comm, sobolevInner_C_mul_left, sobolevInner_comm]

theorem sobolevInner_neg_left (μ : Measure ℝ) (a M N : ℝ) (p q : ℝ[X]) :
    sobolevInner μ a M N (-p) q = -sobolevInner μ a M N p q := by
  simp only [sobolevInner_def, measurePolyInner_neg_left, eval_neg, derivative_neg]; ring

theorem sobolevInner_neg_right (μ : Measure ℝ) (a M N : ℝ) (p q : ℝ[X]) :
    sobolevInner μ a M N p (-q) = -sobolevInner μ a M N p q := by
  rw [sobolevInner_comm, sobolevInner_neg_left, sobolevInner_comm]

theorem sobolevInner_add_left {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (a M N : ℝ) (p₁ p₂ q : ℝ[X]) :
    sobolevInner μ a M N (p₁ + p₂) q = sobolevInner μ a M N p₁ q + sobolevInner μ a M N p₂ q := by
  simp only [sobolevInner_def, measurePolyInner_add_left hpow, eval_add, derivative_add]; ring

theorem sobolevInner_add_right {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (a M N : ℝ) (p q₁ q₂ : ℝ[X]) :
    sobolevInner μ a M N p (q₁ + q₂) = sobolevInner μ a M N p q₁ + sobolevInner μ a M N p q₂ := by
  rw [sobolevInner_comm, sobolevInner_add_left hpow, sobolevInner_comm μ a M N q₁,
    sobolevInner_comm μ a M N q₂]

theorem sobolevInner_sub_left {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (a M N : ℝ) (p₁ p₂ q : ℝ[X]) :
    sobolevInner μ a M N (p₁ - p₂) q = sobolevInner μ a M N p₁ q - sobolevInner μ a M N p₂ q := by
  rw [sub_eq_add_neg, sobolevInner_add_left hpow, sobolevInner_neg_left, ← sub_eq_add_neg]

theorem sobolevInner_sub_right {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (a M N : ℝ) (p q₁ q₂ : ℝ[X]) :
    sobolevInner μ a M N p (q₁ - q₂) = sobolevInner μ a M N p q₁ - sobolevInner μ a M N p q₂ := by
  rw [sub_eq_add_neg, sobolevInner_add_right hpow, sobolevInner_neg_right, ← sub_eq_add_neg]

theorem sobolevInner_sum_left {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {ι : Type*} (s : Finset ι)
    (a M N : ℝ) (f : ι → ℝ[X]) (q : ℝ[X]) :
    sobolevInner μ a M N (∑ i ∈ s, f i) q = ∑ i ∈ s, sobolevInner μ a M N (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, sobolevInner_add_left hpow, ih, Finset.sum_insert hi]

theorem sobolevInner_sum_right {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {ι : Type*} (s : Finset ι)
    (a M N : ℝ) (p : ℝ[X]) (f : ι → ℝ[X]) :
    sobolevInner μ a M N p (∑ i ∈ s, f i) = ∑ i ∈ s, sobolevInner μ a M N p (f i) := by
  rw [sobolevInner_comm, sobolevInner_sum_left hpow]
  exact Finset.sum_congr rfl fun i _ ↦ sobolevInner_comm μ a M N (f i) p

/-- Squared Sobolev norm `‖p‖_S^2 = ⟨p, p⟩_S`. -/
def sobolevNormSq (μ : Measure ℝ) (a M N : ℝ) (p : ℝ[X]) : ℝ := sobolevInner μ a M N p p

theorem sobolevNormSq_def (μ : Measure ℝ) (a M N : ℝ) (p : ℝ[X]) :
    sobolevNormSq μ a M N p = sobolevInner μ a M N p p := (rfl)

theorem sobolevNormSq_eq (μ : Measure ℝ) (a M N : ℝ) (p : ℝ[X]) :
    sobolevNormSq μ a M N p =
      measurePolyNormSq μ p + M * p.eval a ^ 2 + N * p.derivative.eval a ^ 2 := by
  rw [sobolevNormSq_def, sobolevInner_def, measurePolyNormSq_eq_inner]; ring

theorem sobolevNormSq_nonneg {μ : Measure ℝ} {a M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (p : ℝ[X]) : 0 ≤ sobolevNormSq μ a M N p := by
  rw [sobolevNormSq_eq]
  exact add_nonneg (add_nonneg (measurePolyNormSq_nonneg μ p) (mul_nonneg hM (sq_nonneg _)))
    (mul_nonneg hN (sq_nonneg _))

@[simp, grind =] theorem sobolevNormSq_zero (μ : Measure ℝ) (a M N : ℝ) :
    sobolevNormSq μ a M N 0 = 0 := by simp [sobolevNormSq_def]

theorem sobolevNormSq_C_mul (μ : Measure ℝ) (a M N c : ℝ) (p : ℝ[X]) :
    sobolevNormSq μ a M N (C c * p) = c ^ 2 * sobolevNormSq μ a M N p := by
  rw [sobolevNormSq_def, sobolevInner_C_mul_left, sobolevInner_C_mul_right, ← sobolevNormSq_def]
  ring

private lemma quad_mul_derivative_eval_zero (a : ℝ) (r : ℝ[X]) :
    ((X - C a) ^ 2 * r).derivative.eval a = 0 := by
  rw [derivative_mul, sq, derivative_mul, derivative_sub, derivative_X, derivative_C]; simp

/-- Multiplication by `(X - C a) ^ 2` eliminates the discrete Sobolev jet terms on the right. -/
theorem sobolevInner_quad_mul_right (μ : Measure ℝ) (a M N : ℝ) (p r : ℝ[X]) :
    sobolevInner μ a M N p ((X - C a) ^ 2 * r) = measurePolyInner μ p ((X - C a) ^ 2 * r) := by
  rw [sobolevInner_def, quad_mul_derivative_eval_zero]; simp

/-- Multiplication by `(X - C a) ^ 2` eliminates the discrete Sobolev jet terms on the left. -/
theorem sobolevInner_quad_mul_left (μ : Measure ℝ) (a M N : ℝ) (p q : ℝ[X]) :
    sobolevInner μ a M N ((X - C a) ^ 2 * p) q = measurePolyInner μ ((X - C a) ^ 2 * p) q := by
  rw [sobolevInner_comm, sobolevInner_quad_mul_right, measurePolyInner_comm]

/-- Predicate stating that `Q : ℕ → ℝ[X]` is a monic orthogonal polynomial sequence with respect
to `sobolevInner μ a M N`. -/
structure IsSobolevOrthogonalSeq (μ : Measure ℝ) (a M N : ℝ) (Q : ℕ → ℝ[X]) : Prop where
  monic : ∀ n : ℕ, (Q n).Monic
  natDegree : ∀ n : ℕ, (Q n).natDegree = n
  integrable_pow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ
  ortho : ∀ ⦃m n : ℕ⦄, m ≠ n → sobolevInner μ a M N (Q m) (Q n) = 0
  normSq_pos : ∀ n : ℕ, 0 < sobolevNormSq μ a M N (Q n)

namespace IsSobolevOrthogonalSeq

variable {μ : Measure ℝ} {a M N : ℝ} {Q : ℕ → ℝ[X]}

theorem ne_zero (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) : Q n ≠ 0 := (hQ.monic n).ne_zero

theorem degree_eq (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) :
    (Q n).degree = (n : WithBot ℕ) := by rw [degree_eq_natDegree (hQ.ne_zero n), hQ.natDegree n]

theorem coeff_self (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) : (Q n).coeff n = 1 := by
  simpa [leadingCoeff, hQ.natDegree n] using (hQ.monic n).leadingCoeff

theorem normSq_ne_zero (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) :
    sobolevNormSq μ a M N (Q n) ≠ 0 := (hQ.normSq_pos n).ne'

theorem zero_eq_one (hQ : IsSobolevOrthogonalSeq μ a M N Q) : Q 0 = 1 :=
  eq_one_of_monic_natDegree_zero (hQ.monic 0) (hQ.natDegree 0)

/-- Expansion of any polynomial `p : ℝ[X]` with `p.degree < K` in `{Q k}_{k < K}` via Sobolev
orthogonal projection coefficients. -/
theorem poly_eq_sum_lt (hQ : IsSobolevOrthogonalSeq μ a M N Q) :
    ∀ (K : ℕ) {p : ℝ[X]}, p.degree < (K : WithBot ℕ) →
      p = ∑ k ∈ range K, C (sobolevInner μ a M N p (Q k) / sobolevNormSq μ a M N (Q k)) * Q k
  | 0, p, hp => by
    have hp0 : p = 0 := by
      by_contra hne; rw [degree_eq_natDegree hne] at hp
      exact (Nat.not_lt_zero p.natDegree) (WithBot.coe_lt_coe.mp hp)
    simp [hp0]
  | m + 1, p, hp => by
    let c : ℝ := p.coeff m
    let r : ℝ[X] := p - C c * Q m
    have hp_le : p.natDegree ≤ m := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [degree_eq_natDegree hp0] at hp; exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp)
    have hr_exp : r = ∑ k ∈ range m,
        C (sobolevInner μ a M N r (Q k) / sobolevNormSq μ a M N (Q k)) * Q k :=
      hQ.poly_eq_sum_lt m (degree_sub_C_mul_lt_of hQ.monic hQ.natDegree hp_le)
    have hp_split : p = r + C c * Q m := by simp [r]
    have hinner_low : ∀ k ∈ range m,
        sobolevInner μ a M N p (Q k) = sobolevInner μ a M N r (Q k) := fun k hk ↦ by
      rw [hp_split, sobolevInner_add_left hQ.integrable_pow, sobolevInner_C_mul_left,
        hQ.ortho (mem_range.mp hk).ne', mul_zero, add_zero]
    have hinner_top : sobolevInner μ a M N p (Q m) = c * sobolevNormSq μ a M N (Q m) := by
      have hr_inner : sobolevInner μ a M N r (Q m) = 0 := by
        rw [hr_exp, sobolevInner_sum_left hQ.integrable_pow]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [sobolevInner_C_mul_left, hQ.ortho (mem_range.mp hk).ne, mul_zero]
      rw [hp_split, sobolevInner_add_left hQ.integrable_pow, hr_inner, zero_add,
        sobolevInner_C_mul_left, ← sobolevNormSq_def]
    rw [sum_range_succ, hinner_top, mul_div_cancel_right₀ c (hQ.normSq_ne_zero m)]
    conv_lhs => rw [hp_split, hr_exp]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hinner_low k hk]

/-- Sobolev orthogonality of `Q n` against every polynomial `q` with `q.degree < n`. -/
theorem ortho_of_degree_lt (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) : sobolevInner μ a M N q (Q n) = 0 := by
  rw [hQ.poly_eq_sum_lt n hq, sobolevInner_sum_left hQ.integrable_pow]
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [sobolevInner_C_mul_left, hQ.ortho (mem_range.mp hk).ne, mul_zero]

theorem ortho_of_degree_lt_right (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) : sobolevInner μ a M N (Q n) q = 0 := by
  rw [sobolevInner_comm, hQ.ortho_of_degree_lt hq]

/-- Sobolev orthogonality of `Q n` against every polynomial `q` with `q.natDegree < n`. -/
theorem ortho_of_natDegree_lt (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < n) : sobolevInner μ a M N q (Q n) = 0 := by
  refine hQ.ortho_of_degree_lt ?_
  by_cases hq0 : q = 0
  · subst hq0; exact WithBot.bot_lt_coe n
  · rw [degree_eq_natDegree hq0]; exact WithBot.coe_lt_coe.mpr hq

theorem ortho_of_natDegree_lt_right (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < n) : sobolevInner μ a M N (Q n) q = 0 := by
  rw [sobolevInner_comm, hQ.ortho_of_natDegree_lt hq]

/-- Expansion of any polynomial `p` with `p.natDegree ≤ K` in `{Q k}_{k ≤ K}`. -/
theorem poly_eq_sum (hQ : IsSobolevOrthogonalSeq μ a M N Q) (K : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ K) :
    p = ∑ k ∈ range (K + 1),
      C (sobolevInner μ a M N p (Q k) / sobolevNormSq μ a M N (Q k)) * Q k := by
  refine hQ.poly_eq_sum_lt (K + 1) ?_
  by_cases hp0 : p = 0
  · subst hp0; exact WithBot.bot_lt_coe (K + 1)
  · rw [degree_eq_natDegree hp0]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)

/-- Monic polynomial expansion `p = Q K + ∑ k < K, (⟨p, Q k⟩_S / ‖Q k‖_S^2) Q k`. -/
theorem monic_eq_add_sum (hQ : IsSobolevOrthogonalSeq μ a M N Q) {K : ℕ} {p : ℝ[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = K) :
    p = Q K + ∑ k ∈ range K,
      C (sobolevInner μ a M N p (Q k) / sobolevNormSq μ a M N (Q k)) * Q k := by
  have hpK : p.coeff K = 1 := by simpa [leadingCoeff, hdeg] using hmon.leadingCoeff
  have hdiff_deg : (p - Q K).degree < (K : WithBot ℕ) := by
    simpa [hpK] using degree_sub_C_mul_lt_of hQ.monic hQ.natDegree hdeg.le
  conv_lhs => rw [show p = Q K + (p - Q K) by ring, hQ.poly_eq_sum_lt K hdiff_deg]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [sobolevInner_sub_left hQ.integrable_pow, hQ.ortho (mem_range.mp hk).ne', sub_zero]

/-- Inner product of any polynomial `p` of degree `≤ n` with `Q n` equals
`p.coeff n * sobolevNormSq μ a M N (Q n)`. -/
theorem inner_of_natDegree_le (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    sobolevInner μ a M N p (Q n) = p.coeff n * sobolevNormSq μ a M N (Q n) := by
  have hr_deg := degree_sub_C_mul_lt_of hQ.monic hQ.natDegree hp
  conv_lhs => rw [show p = (p - C (p.coeff n) * Q n) + C (p.coeff n) * Q n by ring]
  rw [sobolevInner_add_left hQ.integrable_pow, hQ.ortho_of_degree_lt hr_deg, zero_add,
    sobolevInner_C_mul_left, ← sobolevNormSq_def]

/-- Uniqueness of the monic Sobolev orthogonal polynomial sequence for `(μ, a, M, N)`. -/
theorem eq_of_isSobolevOrthogonalSeq (hQ : IsSobolevOrthogonalSeq μ a M N Q)
    {R : ℕ → ℝ[X]} (hR : IsSobolevOrthogonalSeq μ a M N R) (n : ℕ) : Q n = R n := by
  rw [hQ.monic_eq_add_sum (hR.monic n) (hR.natDegree n)]
  have hz : ∑ k ∈ range n,
      C (sobolevInner μ a M N (R n) (Q k) / sobolevNormSq μ a M N (Q k)) * Q k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_deg : (Q k).natDegree < n := by rw [hQ.natDegree k]; exact mem_range.mp hk
      rw [sobolevInner_comm, hR.ortho_of_natDegree_lt hk_deg, zero_div, map_zero, zero_mul]
  rw [hz, add_zero]

end IsSobolevOrthogonalSeq

/-! ### Christoffel–Darboux kernel derivatives and reproducing identities -/

/-- Mixed partial derivative `K_{n - 1}^{(k, s)}(x, y)` summed over `0 ≤ j < n`. -/
def cdKernelDeriv (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n k s : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ range n, (Polynomial.derivative^[k] (P j)).eval x *
    (Polynomial.derivative^[s] (P j)).eval y / measurePolyNormSq μ (P j)

theorem cdKernelDeriv_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n k s : ℕ) (x y : ℝ) :
    cdKernelDeriv μ P n k s x y = ∑ j ∈ range n, (Polynomial.derivative^[k] (P j)).eval x *
      (Polynomial.derivative^[s] (P j)).eval y / measurePolyNormSq μ (P j) := (rfl)

@[simp, grind =] theorem cdKernelDeriv_zero (μ : Measure ℝ) (P : ℕ → ℝ[X]) (k s : ℕ) (x y : ℝ) :
    cdKernelDeriv μ P 0 k s x y = 0 := by simp [cdKernelDeriv_def]

/-- Symmetry `K_{n - 1}^{(k, s)}(x, y) = K_{n - 1}^{(s, k)}(y, x)`. -/
theorem cdKernelDeriv_comm (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n k s : ℕ) (x y : ℝ) :
    cdKernelDeriv μ P n k s x y = cdKernelDeriv μ P n s k y x := by
  simp only [cdKernelDeriv_def]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of diagonal kernel derivatives `K_{n - 1}^{(k, k)}(x, x)`. -/
theorem cdKernelDeriv_diag_nonneg (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n k : ℕ) (x : ℝ) :
    0 ≤ cdKernelDeriv μ P n k k x x := by
  rw [cdKernelDeriv_def]
  exact Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_self_nonneg _) (measurePolyNormSq_nonneg μ _)

/-- Cauchy–Schwarz inequality for kernel derivatives at `(a, a)`:
`(K_{n - 1}^{(1, 0)}(a, a))^2 ≤ K_{n - 1}^{(0, 0)}(a, a) * K_{n - 1}^{(1, 1)}(a, a)`. -/
theorem cdKernelDeriv_cauchy_schwarz (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) (a : ℝ) :
    cdKernelDeriv μ P n 1 0 a a ^ 2 ≤
      cdKernelDeriv μ P n 0 0 a a * cdKernelDeriv μ P n 1 1 a a := by
  let u : ℕ → ℝ := fun j ↦ (P j).eval a / Real.sqrt (measurePolyNormSq μ (P j))
  let v : ℕ → ℝ := fun j ↦ (P j).derivative.eval a / Real.sqrt (measurePolyNormSq μ (P j))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range n) v u
  have hvu : ∑ j ∈ range n, v j * u j = cdKernelDeriv μ P n 1 0 a a := Finset.sum_congr rfl
    fun j _ ↦ by
      simp [u, v, div_mul_div_comm, Real.mul_self_sqrt (measurePolyNormSq_nonneg μ _)]
  have hu2 : ∑ j ∈ range n, u j ^ 2 = cdKernelDeriv μ P n 0 0 a a := Finset.sum_congr rfl
    fun j _ ↦ by
      simp [u, sq, div_mul_div_comm, Real.mul_self_sqrt (measurePolyNormSq_nonneg μ _)]
  have hv2 : ∑ j ∈ range n, v j ^ 2 = cdKernelDeriv μ P n 1 1 a a := Finset.sum_congr rfl
    fun j _ ↦ by
      simp [v, sq, div_mul_div_comm, Real.mul_self_sqrt (measurePolyNormSq_nonneg μ _)]
  rw [hvu, hu2, hv2, mul_comm (cdKernelDeriv μ P n 1 1 a a)] at hcs; exact hcs

/-- Polynomial realization `x ↦ K_{n - 1}^{(0, s)}(x, y)` in `ℝ[X]`. -/
def cdKernelDerivPoly (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n s : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ j ∈ range n, C ((Polynomial.derivative^[s] (P j)).eval y / measurePolyNormSq μ (P j)) * P j

theorem cdKernelDerivPoly_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n s : ℕ) (y : ℝ) :
    cdKernelDerivPoly μ P n s y = ∑ j ∈ range n,
      C ((Polynomial.derivative^[s] (P j)).eval y / measurePolyNormSq μ (P j)) * P j := (rfl)

@[simp, grind =] theorem cdKernelDerivPoly_zero (μ : Measure ℝ) (P : ℕ → ℝ[X]) (s : ℕ) (y : ℝ) :
    cdKernelDerivPoly μ P 0 s y = 0 := by simp [cdKernelDerivPoly_def]

private lemma iterate_derivative_C_mul_local (c : ℝ) (p : ℝ[X]) :
    ∀ k : ℕ, Polynomial.derivative^[k] (C c * p) = C c * Polynomial.derivative^[k] p
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_derivative_C_mul_local c p k, derivative_C_mul]

/-- Iterated polynomial derivative of `cdKernelDerivPoly`. -/
theorem iterate_derivative_cdKernelDerivPoly (μ : Measure ℝ) (P : ℕ → ℝ[X])
    (n k s : ℕ) (y : ℝ) :
    Polynomial.derivative^[k] (cdKernelDerivPoly μ P n s y) = ∑ j ∈ range n,
      C ((Polynomial.derivative^[s] (P j)).eval y / measurePolyNormSq μ (P j)) *
        (Polynomial.derivative^[k] (P j)) := by
  induction k with
  | zero => simp [cdKernelDerivPoly_def]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [derivative_C_mul, Function.iterate_succ_apply']

/-- Evaluating the `k`-th derivative of `cdKernelDerivPoly` at `x` yields `cdKernelDeriv`. -/
theorem eval_iterate_derivative_cdKernelDerivPoly (μ : Measure ℝ) (P : ℕ → ℝ[X])
    (n k s : ℕ) (x y : ℝ) :
    (Polynomial.derivative^[k] (cdKernelDerivPoly μ P n s y)).eval x =
      cdKernelDeriv μ P n k s x y := by
  rw [iterate_derivative_cdKernelDerivPoly, eval_finsetSum, cdKernelDeriv_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C]; ring

theorem eval_cdKernelDerivPoly (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n s : ℕ) (x y : ℝ) :
    (cdKernelDerivPoly μ P n s y).eval x = cdKernelDeriv μ P n 0 s x y :=
  eval_iterate_derivative_cdKernelDerivPoly μ P n 0 s x y

theorem eval_derivative_cdKernelDerivPoly (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n s : ℕ) (x y : ℝ) :
    (cdKernelDerivPoly μ P n s y).derivative.eval x = cdKernelDeriv μ P n 1 s x y :=
  eval_iterate_derivative_cdKernelDerivPoly μ P n 1 s x y

/-- Degree bound `(cdKernelDerivPoly μ P n s y).degree < n` for all `n : ℕ`. -/
theorem degree_cdKernelDerivPoly_lt {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) (n s : ℕ) (y : ℝ) :
    (cdKernelDerivPoly μ P n s y).degree < (n : WithBot ℕ) := by
  rw [cdKernelDerivPoly_def]
  refine (degree_sum_le (range n) _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_)
  intro j hj
  exact (degree_C_mul_le_self _ (P j)).trans_lt
    (by rw [hP.degree_eq j]; exact WithBot.coe_lt_coe.mpr (mem_range.mp hj))

theorem natDegree_cdKernelDerivPoly_zero (μ : Measure ℝ) (P : ℕ → ℝ[X])
    (s : ℕ) (y : ℝ) : (cdKernelDerivPoly μ P 0 s y).natDegree = 0 := by simp

theorem natDegree_cdKernelDerivPoly_lt {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (y : ℝ) :
    (cdKernelDerivPoly μ P n s y).natDegree < n := by
  by_cases h0 : cdKernelDerivPoly μ P n s y = 0
  · rw [h0, natDegree_zero]; exact hn
  · have hdeg := degree_cdKernelDerivPoly_lt hP n s y
    rw [degree_eq_natDegree h0] at hdeg; exact WithBot.coe_lt_coe.mp hdeg

private lemma eval_iterate_derivative_sum (s : ℕ) {ι : Type*} (t : Finset ι)
    (f : ι → ℝ[X]) (y : ℝ) :
    (Polynomial.derivative^[s] (∑ j ∈ t, f j)).eval y =
      ∑ j ∈ t, (Polynomial.derivative^[s] (f j)).eval y := by
  induction s generalizing f with
  | zero => simp [eval_finsetSum]
  | succ s ih => simp only [Function.iterate_succ_apply]; rw [derivative_sum]; exact ih _

/-- General reproducing identity: for every `p` of degree `< n`,
`⟨p, cdKernelDerivPoly μ P n s y⟩_0 = p^{(s)}(y)`. -/
theorem measurePolyInner_cdKernelDerivPoly_iterate {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) {n : ℕ} {p : ℝ[X]}
    (hp : p.degree < (n : WithBot ℕ)) (s : ℕ) (y : ℝ) :
    measurePolyInner μ p (cdKernelDerivPoly μ P n s y) = (Polynomial.derivative^[s] p).eval y := by
  rw [cdKernelDerivPoly_def, measurePolyInner_sum_right hP.integrable_pow]
  have hsum_lhs : ∑ j ∈ range n, measurePolyInner μ p (C ((Polynomial.derivative^[s] (P j)).eval y /
        measurePolyNormSq μ (P j)) * P j) =
      ∑ j ∈ range n, (measurePolyInner μ p (P j) / measurePolyNormSq μ (P j)) *
        (Polynomial.derivative^[s] (P j)).eval y :=
    Finset.sum_congr rfl fun j _ ↦ by rw [measurePolyInner_C_mul_right]; ring
  rw [hsum_lhs]
  conv_rhs => rw [hP.poly_eq_sum_lt n hp]
  rw [eval_iterate_derivative_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [iterate_derivative_C_mul_local, eval_mul, eval_C]

/-- Reproducing identity for function evaluation at `y`: for `p.degree < n`,
`⟨p, K_{n - 1}(·, y)⟩_0 = p(y)`. -/
theorem measurePolyInner_cdKernelDerivPoly_zero {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) {n : ℕ} {p : ℝ[X]}
    (hp : p.degree < (n : WithBot ℕ)) (y : ℝ) :
    measurePolyInner μ p (cdKernelDerivPoly μ P n 0 y) = p.eval y :=
  measurePolyInner_cdKernelDerivPoly_iterate hP hp 0 y

/-- Reproducing identity for first derivative evaluation at `y`: for `p.degree < n`,
`⟨p, K_{n - 1}^{(0, 1)}(·, y)⟩_0 = p'(y)`. -/
theorem measurePolyInner_cdKernelDerivPoly_one {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) {n : ℕ} {p : ℝ[X]}
    (hp : p.degree < (n : WithBot ℕ)) (y : ℝ) :
    measurePolyInner μ p (cdKernelDerivPoly μ P n 1 y) = p.derivative.eval y :=
  measurePolyInner_cdKernelDerivPoly_iterate hP hp 1 y

/-- Scale invariance of `cdKernelDeriv` under nonzero rescaling `P j ↦ C (c j) * P j`. -/
theorem cdKernelDeriv_scale_invariant (μ : Measure ℝ) (P : ℕ → ℝ[X]) (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, c j ≠ 0) (n k s : ℕ) (x y : ℝ) :
    cdKernelDeriv μ (fun j ↦ C (c j) * P j) n k s x y = cdKernelDeriv μ P n k s x y := by
  rw [cdKernelDeriv_def, cdKernelDeriv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterate_derivative_C_mul_local, iterate_derivative_C_mul_local, eval_mul, eval_C, eval_mul,
    eval_C, measurePolyNormSq_C_mul]
  have hcj : c j ≠ 0 := hc j; field_simp [hcj]

/-- Scale invariance of `cdKernelDerivPoly` under nonzero rescaling `P j ↦ C (c j) * P j`. -/
theorem cdKernelDerivPoly_scale_invariant (μ : Measure ℝ) (P : ℕ → ℝ[X]) (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, c j ≠ 0) (n s : ℕ) (y : ℝ) :
    cdKernelDerivPoly μ (fun j ↦ C (c j) * P j) n s y = cdKernelDerivPoly μ P n s y := by
  rw [cdKernelDerivPoly_def, cdKernelDerivPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterate_derivative_C_mul_local, eval_mul, eval_C, measurePolyNormSq_C_mul, ← mul_assoc,
    ← map_mul]
  have hcj : c j ≠ 0 := hc j; congr 2; field_simp [hcj]

/-! ### Explicit Sobolev orthogonal polynomials and determinantal formulas -/

/-- The `2 × 2` system determinant
`Δ_n = (1 + M K_{n-1}(a, a))(1 + N K_{n-1}^{(1,1)}(a, a)) - M N (K_{n-1}^{(1,0)}(a, a))^2`. -/
def sobolevDet (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) : ℝ :=
  (1 + M * cdKernelDeriv μ P n 0 0 a a) * (1 + N * cdKernelDeriv μ P n 1 1 a a) -
    M * N * cdKernelDeriv μ P n 1 0 a a ^ 2

theorem sobolevDet_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) :
    sobolevDet μ P a M N n = (1 + M * cdKernelDeriv μ P n 0 0 a a) *
      (1 + N * cdKernelDeriv μ P n 1 1 a a) - M * N * cdKernelDeriv μ P n 1 0 a a ^ 2 := (rfl)

/-- Scale invariance of `sobolevDet` under nonzero basis rescaling `P j ↦ C (c j) * P j`. -/
theorem sobolevDet_scale_invariant (μ : Measure ℝ) (P : ℕ → ℝ[X]) (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, c j ≠ 0) (a M N : ℝ) (n : ℕ) :
    sobolevDet μ (fun j ↦ C (c j) * P j) a M N n = sobolevDet μ P a M N n := by
  simp only [sobolevDet_def, cdKernelDeriv_scale_invariant μ P c hc]

/-- Lower bound `1 ≤ sobolevDet μ P a M N n` whenever `0 ≤ M` and `0 ≤ N`. -/
theorem one_le_sobolevDet {μ : Measure ℝ} {P : ℕ → ℝ[X]} {a M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (n : ℕ) : 1 ≤ sobolevDet μ P a M N n := by
  rw [sobolevDet_def]
  have h00 := cdKernelDeriv_diag_nonneg μ P n 0 a
  have h11 := cdKernelDeriv_diag_nonneg μ P n 1 a
  have hcs : 0 ≤ cdKernelDeriv μ P n 0 0 a a * cdKernelDeriv μ P n 1 1 a a -
      cdKernelDeriv μ P n 1 0 a a ^ 2 := sub_nonneg.mpr (cdKernelDeriv_cauchy_schwarz μ P n a)
  nlinarith [mul_nonneg hM hN]

theorem sobolevDet_pos {μ : Measure ℝ} {P : ℕ → ℝ[X]} {a M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (n : ℕ) : 0 < sobolevDet μ P a M N n :=
  lt_of_lt_of_le zero_lt_one (one_le_sobolevDet hM hN n)

theorem sobolevDet_ne_zero {μ : Measure ℝ} {P : ℕ → ℝ[X]} {a M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (n : ℕ) : sobolevDet μ P a M N n ≠ 0 :=
  (sobolevDet_pos hM hN n).ne'

/-- Matrix `2 × 2` determinant representation of `sobolevDet`. -/
theorem sobolevDet_eq_det_fin_two (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) :
    sobolevDet μ P a M N n =
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + M * cdKernelDeriv μ P n 0 0 a a
        | 0, 1 => N * cdKernelDeriv μ P n 0 1 a a
        | 1, 0 => M * cdKernelDeriv μ P n 1 0 a a
        | 1, 1 => 1 + N * cdKernelDeriv μ P n 1 1 a a).det := by
  rw [Matrix.det_fin_two, sobolevDet_def]; simp only [Matrix.of_apply]
  rw [cdKernelDeriv_comm μ P n 0 1 a a]; ring

/-- Closed-form boundary evaluation `Q_n^{M,N}(a)` solving the `2 × 2` Sobolev system. -/
def sobolevEvalAt (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) : ℝ :=
  ((P n).eval a * (1 + N * cdKernelDeriv μ P n 1 1 a a) -
    N * cdKernelDeriv μ P n 0 1 a a * (P n).derivative.eval a) / sobolevDet μ P a M N n

theorem sobolevEvalAt_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) :
    sobolevEvalAt μ P a M N n = ((P n).eval a * (1 + N * cdKernelDeriv μ P n 1 1 a a) -
      N * cdKernelDeriv μ P n 0 1 a a * (P n).derivative.eval a) / sobolevDet μ P a M N n := (rfl)

/-- Scaling equivariance of `sobolevEvalAt` under nonzero basis rescaling. -/
theorem sobolevEvalAt_scale (μ : Measure ℝ) (P : ℕ → ℝ[X]) (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, c j ≠ 0) (a M N : ℝ) (n : ℕ) :
    sobolevEvalAt μ (fun j ↦ C (c j) * P j) a M N n = c n * sobolevEvalAt μ P a M N n := by
  simp only [sobolevEvalAt_def, cdKernelDeriv_scale_invariant μ P c hc,
    sobolevDet_scale_invariant μ P c hc, eval_mul, eval_C, derivative_C_mul]
  ring

/-- Ratio of `2 × 2` determinants formula for `sobolevEvalAt`. -/
theorem sobolevEvalAt_eq_det_div (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) :
    sobolevEvalAt μ P a M N n =
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (P n).eval a | 0, 1 => N * cdKernelDeriv μ P n 0 1 a a
        | 1, 0 => (P n).derivative.eval a | 1, 1 => 1 + N * cdKernelDeriv μ P n 1 1 a a).det /
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + M * cdKernelDeriv μ P n 0 0 a a
        | 0, 1 => N * cdKernelDeriv μ P n 0 1 a a
        | 1, 0 => M * cdKernelDeriv μ P n 1 0 a a
        | 1, 1 => 1 + N * cdKernelDeriv μ P n 1 1 a a).det := by
  rw [← sobolevDet_eq_det_fin_two, sobolevEvalAt_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply]

/-- Closed-form boundary derivative `(Q_n^{M,N})'(a)` solving the `2 × 2` Sobolev system. -/
def sobolevDerivAt (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) : ℝ :=
  ((1 + M * cdKernelDeriv μ P n 0 0 a a) * (P n).derivative.eval a -
    M * cdKernelDeriv μ P n 1 0 a a * (P n).eval a) / sobolevDet μ P a M N n

theorem sobolevDerivAt_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) :
    sobolevDerivAt μ P a M N n = ((1 + M * cdKernelDeriv μ P n 0 0 a a) * (P n).derivative.eval a -
      M * cdKernelDeriv μ P n 1 0 a a * (P n).eval a) / sobolevDet μ P a M N n := (rfl)

/-- Scaling equivariance of `sobolevDerivAt` under nonzero basis rescaling. -/
theorem sobolevDerivAt_scale (μ : Measure ℝ) (P : ℕ → ℝ[X]) (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, c j ≠ 0) (a M N : ℝ) (n : ℕ) :
    sobolevDerivAt μ (fun j ↦ C (c j) * P j) a M N n = c n * sobolevDerivAt μ P a M N n := by
  simp only [sobolevDerivAt_def, cdKernelDeriv_scale_invariant μ P c hc,
    sobolevDet_scale_invariant μ P c hc, eval_mul, eval_C, derivative_C_mul]
  ring

/-- Ratio of `2 × 2` determinants formula for `sobolevDerivAt`. -/
theorem sobolevDerivAt_eq_det_div (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) :
    sobolevDerivAt μ P a M N n =
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + M * cdKernelDeriv μ P n 0 0 a a | 0, 1 => (P n).eval a
        | 1, 0 => M * cdKernelDeriv μ P n 1 0 a a | 1, 1 => (P n).derivative.eval a).det /
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + M * cdKernelDeriv μ P n 0 0 a a
        | 0, 1 => N * cdKernelDeriv μ P n 0 1 a a
        | 1, 0 => M * cdKernelDeriv μ P n 1 0 a a
        | 1, 1 => 1 + N * cdKernelDeriv μ P n 1 1 a a).det := by
  rw [← sobolevDet_eq_det_fin_two, sobolevDerivAt_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply]; ring_nf

/-- Explicit construction of `Q_n^{M,N}(X)` via `P_n`, `K_{n-1}(·, a)`, and
`K_{n-1}^{(0,1)}(·, a)`. -/
def sobolevPoly (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) : ℝ[X] :=
  P n - C (M * sobolevEvalAt μ P a M N n) * cdKernelDerivPoly μ P n 0 a -
    C (N * sobolevDerivAt μ P a M N n) * cdKernelDerivPoly μ P n 1 a

theorem sobolevPoly_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (a M N : ℝ) (n : ℕ) :
    sobolevPoly μ P a M N n =
      P n - C (M * sobolevEvalAt μ P a M N n) * cdKernelDerivPoly μ P n 0 a -
        C (N * sobolevDerivAt μ P a M N n) * cdKernelDerivPoly μ P n 1 a := (rfl)

/-- Scaling equivariance of `sobolevPoly` under nonzero basis rescaling `P j ↦ C (c j) * P j`. -/
theorem sobolevPoly_scale (μ : Measure ℝ) (P : ℕ → ℝ[X]) (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, c j ≠ 0) (a M N : ℝ) (n : ℕ) :
    sobolevPoly μ (fun j ↦ C (c j) * P j) a M N n = C (c n) * sobolevPoly μ P a M N n := by
  simp only [sobolevPoly_def, sobolevEvalAt_scale μ P c hc, sobolevDerivAt_scale μ P c hc,
    cdKernelDerivPoly_scale_invariant μ P c hc, map_mul]
  ring

/-- Evaluating `sobolevPoly μ P a M N n` at `a` recovers `sobolevEvalAt` when `sobolevDet ≠ 0`. -/
theorem eval_sobolevPoly_at {μ : Measure ℝ} {P : ℕ → ℝ[X]} {a M N : ℝ} {n : ℕ}
    (hdet : sobolevDet μ P a M N n ≠ 0) :
    (sobolevPoly μ P a M N n).eval a = sobolevEvalAt μ P a M N n := by
  rw [sobolevPoly_def, eval_sub, eval_sub, eval_mul, eval_C, eval_mul, eval_C,
    eval_cdKernelDerivPoly, eval_cdKernelDerivPoly, sobolevEvalAt_def, sobolevDerivAt_def,
    cdKernelDeriv_comm μ P n 0 1 a a]
  field_simp [hdet]; rw [sobolevDet_def]; ring

/-- Evaluating `(sobolevPoly μ P a M N n).derivative` at `a` recovers `sobolevDerivAt`. -/
theorem eval_derivative_sobolevPoly_at {μ : Measure ℝ} {P : ℕ → ℝ[X]} {a M N : ℝ} {n : ℕ}
    (hdet : sobolevDet μ P a M N n ≠ 0) :
    (sobolevPoly μ P a M N n).derivative.eval a = sobolevDerivAt μ P a M N n := by
  rw [sobolevPoly_def, derivative_sub, derivative_sub, derivative_C_mul, derivative_C_mul,
    eval_sub, eval_sub, eval_mul, eval_C, eval_mul, eval_C,
    eval_derivative_cdKernelDerivPoly, eval_derivative_cdKernelDerivPoly,
    sobolevEvalAt_def, sobolevDerivAt_def, cdKernelDeriv_comm μ P n 0 1 a a]
  field_simp [hdet]; rw [sobolevDet_def]; ring

/-- Self-consistent connection equation for `sobolevPoly`:
`Q_n^{M,N} = P_n - M Q_n^{M,N}(a) K_{n-1}(·, a) - N (Q_n^{M,N})'(a) K_{n-1}^{(0,1)}(·, a)`. -/
theorem sobolevPoly_connection_eq {μ : Measure ℝ} {P : ℕ → ℝ[X]} {a M N : ℝ} {n : ℕ}
    (hdet : sobolevDet μ P a M N n ≠ 0) :
    sobolevPoly μ P a M N n =
      P n - C (M * (sobolevPoly μ P a M N n).eval a) * cdKernelDerivPoly μ P n 0 a -
        C (N * (sobolevPoly μ P a M N n).derivative.eval a) * cdKernelDerivPoly μ P n 1 a := by
  rw [eval_sobolevPoly_at hdet, eval_derivative_sobolevPoly_at hdet, sobolevPoly_def]

/-- The tail `sobolevPoly μ P a M N n - P n` has degree strictly less than `n`. -/
theorem degree_sobolevPoly_sub_lt {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) (a M N : ℝ) (n : ℕ) :
    (sobolevPoly μ P a M N n - P n).degree < (n : WithBot ℕ) := by
  rw [show sobolevPoly μ P a M N n - P n =
      -(C (M * sobolevEvalAt μ P a M N n) * cdKernelDerivPoly μ P n 0 a +
        C (N * sobolevDerivAt μ P a M N n) * cdKernelDerivPoly μ P n 1 a) by
      rw [sobolevPoly_def]; ring, degree_neg]
  exact (degree_add_le _ _).trans_lt (max_lt
    ((degree_C_mul_le_self _ _).trans_lt (degree_cdKernelDerivPoly_lt hP n 0 a))
    ((degree_C_mul_le_self _ _).trans_lt (degree_cdKernelDerivPoly_lt hP n 1 a)))

/-- Monicity of `sobolevPoly μ P a M N n`. -/
theorem monic_sobolevPoly {μ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOrthogonalSeq μ P)
    (a M N : ℝ) (n : ℕ) : (sobolevPoly μ P a M N n).Monic := by
  have hsub := degree_sobolevPoly_sub_lt hP a M N n
  rw [← hP.degree_eq n] at hsub
  rw [show sobolevPoly μ P a M N n = P n - (P n - sobolevPoly μ P a M N n) by ring]
  exact (hP.monic n).sub_of_left (by rwa [← neg_sub, degree_neg])

/-- Exact natural degree `(sobolevPoly μ P a M N n).natDegree = n`. -/
theorem natDegree_sobolevPoly {μ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOrthogonalSeq μ P)
    (a M N : ℝ) (n : ℕ) : (sobolevPoly μ P a M N n).natDegree = n := by
  have hsub := degree_sobolevPoly_sub_lt hP a M N n
  rw [← hP.degree_eq n] at hsub
  exact natDegree_eq_of_degree_eq_some (by
    rw [show sobolevPoly μ P a M N n = P n - (P n - sobolevPoly μ P a M N n) by ring,
      degree_sub_eq_left_of_degree_lt (by rwa [← neg_sub, degree_neg]), hP.degree_eq n])

namespace IsSobolevOrthogonalSeq

variable {μ : Measure ℝ} {a M N : ℝ} {Q : ℕ → ℝ[X]}

/-- Exact `L²(μ)` inner product of `Q n` with any polynomial `p` of degree `< n`:
`⟨Q n, p⟩_0 = - M Q_n(a) p(a) - N Q_n'(a) p'(a)`. -/
theorem measurePolyInner_std_of_degree_lt (hQ : IsSobolevOrthogonalSeq μ a M N Q)
    {n : ℕ} {p : ℝ[X]} (hp : p.degree < (n : WithBot ℕ)) :
    measurePolyInner μ (Q n) p =
      -M * (Q n).eval a * p.eval a - N * (Q n).derivative.eval a * p.derivative.eval a := by
  have h0 := hQ.ortho_of_degree_lt_right hp; rw [sobolevInner_def] at h0; linarith

/-- Exact `L²(μ)` inner product `⟨Q n, P k⟩_0 = -M Q_n(a) P_k(a) - N Q_n'(a) P_k'(a)` for
`k < n`. -/
theorem measurePolyInner_std_of_lt {P : ℕ → ℝ[X]} (hP : IsMonicOrthogonalSeq μ P)
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n k : ℕ} (hk : k < n) :
    measurePolyInner μ (Q n) (P k) =
      -M * (Q n).eval a * (P k).eval a - N * (Q n).derivative.eval a * (P k).derivative.eval a :=
  hQ.measurePolyInner_std_of_degree_lt (by rw [hP.degree_eq k]; exact WithBot.coe_lt_coe.mpr hk)

/-- Any monic Sobolev orthogonal sequence `Q` satisfies the Christoffel–Darboux kernel
connection equation against any monic `μ`-orthogonal sequence `P`. -/
theorem connection_eq {P : ℕ → ℝ[X]} (hP : IsMonicOrthogonalSeq μ P)
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) :
    Q n = P n - C (M * (Q n).eval a) * cdKernelDerivPoly μ P n 0 a -
      C (N * (Q n).derivative.eval a) * cdKernelDerivPoly μ P n 1 a := by
  conv_lhs => rw [hP.monic_eq_add_sum (hQ.monic n) (hQ.natDegree n)]
  have hsum : ∑ k ∈ range n, C (measurePolyInner μ (Q n) (P k) / measurePolyNormSq μ (P k)) * P k =
      -(C (M * (Q n).eval a) * cdKernelDerivPoly μ P n 0 a +
        C (N * (Q n).derivative.eval a) * cdKernelDerivPoly μ P n 1 a) := by
    rw [cdKernelDerivPoly_def, cdKernelDerivPoly_def, mul_sum, mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hQ.measurePolyInner_std_of_lt hP (mem_range.mp hk)]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq, ← mul_assoc, ← map_mul]
    rw [← add_mul, ← neg_mul, ← map_add, ← map_neg]; congr 2; ring
  rw [hsum]; ring

private lemma eval_system_of_connection_eq {P : ℕ → ℝ[X]} (hP : IsMonicOrthogonalSeq μ P)
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) (n : ℕ) :
    (Q n).eval a = (P n).eval a - M * (Q n).eval a * cdKernelDeriv μ P n 0 0 a a -
      N * (Q n).derivative.eval a * cdKernelDeriv μ P n 1 0 a a ∧
    (Q n).derivative.eval a = (P n).derivative.eval a -
      M * (Q n).eval a * cdKernelDeriv μ P n 1 0 a a -
      N * (Q n).derivative.eval a * cdKernelDeriv μ P n 1 1 a a := by
  have hconn := hQ.connection_eq hP n
  refine ⟨?_, ?_⟩
  · have h := congrArg (Polynomial.eval a) hconn
    rw [cdKernelDeriv_comm μ P n 1 0 a a]; simpa [eval_cdKernelDerivPoly] using h
  · simpa [eval_derivative_cdKernelDerivPoly] using
      congrArg (fun p : ℝ[X] ↦ p.derivative.eval a) hconn

/-- Boundary evaluation `(Q n).eval a = sobolevEvalAt μ P a M N n` whenever `sobolevDet ≠ 0`. -/
theorem eval_at_eq_sobolevEvalAt {P : ℕ → ℝ[X]} (hP : IsMonicOrthogonalSeq μ P)
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n : ℕ} (hdet : sobolevDet μ P a M N n ≠ 0) :
    (Q n).eval a = sobolevEvalAt μ P a M N n := by
  obtain ⟨he1, he2⟩ := hQ.eval_system_of_connection_eq hP n
  rw [sobolevEvalAt_def, cdKernelDeriv_comm μ P n 0 1 a a]; rw [sobolevDet_def] at hdet
  apply eq_div_of_mul_eq hdet
  linear_combination (1 + N * cdKernelDeriv μ P n 1 1 a a) * he1 -
    (N * cdKernelDeriv μ P n 1 0 a a) * he2

/-- Boundary derivative `(Q n).derivative.eval a = sobolevDerivAt μ P a M N n` when
`sobolevDet ≠ 0`. -/
theorem eval_derivative_at_eq_sobolevDerivAt {P : ℕ → ℝ[X]} (hP : IsMonicOrthogonalSeq μ P)
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n : ℕ} (hdet : sobolevDet μ P a M N n ≠ 0) :
    (Q n).derivative.eval a = sobolevDerivAt μ P a M N n := by
  obtain ⟨he1, he2⟩ := hQ.eval_system_of_connection_eq hP n
  rw [sobolevDerivAt_def]; rw [sobolevDet_def] at hdet
  apply eq_div_of_mul_eq hdet
  linear_combination -(M * cdKernelDeriv μ P n 1 0 a a) * he1 +
    (1 + M * cdKernelDeriv μ P n 0 0 a a) * he2

/-- Any monic Sobolev orthogonal sequence `Q` coincides with `sobolevPoly μ P a M N` whenever
`sobolevDet μ P a M N n ≠ 0`. -/
theorem eq_sobolevPoly {P : ℕ → ℝ[X]} (hP : IsMonicOrthogonalSeq μ P)
    (hQ : IsSobolevOrthogonalSeq μ a M N Q) {n : ℕ} (hdet : sobolevDet μ P a M N n ≠ 0) :
    Q n = sobolevPoly μ P a M N n := by
  rw [hQ.connection_eq hP n, hQ.eval_at_eq_sobolevEvalAt hP hdet,
    hQ.eval_derivative_at_eq_sobolevDerivAt hP hdet, sobolevPoly_def]

end IsSobolevOrthogonalSeq

/-- Existence of the monic Sobolev orthogonal polynomial sequence for all `M ≥ 0` and `N ≥ 0`. -/
theorem isSobolevOrthogonalSeq_sobolevPoly {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) (a : ℝ) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    IsSobolevOrthogonalSeq μ a M N (sobolevPoly μ P a M N) where
  monic := monic_sobolevPoly hP a M N
  natDegree := natDegree_sobolevPoly hP a M N
  integrable_pow := hP.integrable_pow
  ortho m n hmn := by
    have hortho_lt : ∀ {k : ℕ} {p : ℝ[X]}, p.degree < (k : WithBot ℕ) →
        sobolevInner μ a M N (sobolevPoly μ P a M N k) p = 0 := fun {k} {p} hp ↦ by
      have hdet := sobolevDet_ne_zero (μ := μ) (P := P) (a := a) hM hN k
      rw [sobolevInner_def]
      conv_lhs => arg 1; arg 1; rw [sobolevPoly_connection_eq (μ := μ) (P := P) hdet]
      rw [measurePolyInner_sub_left hP.integrable_pow,
        measurePolyInner_sub_left hP.integrable_pow, hP.ortho_of_degree_lt_right hp,
        measurePolyInner_C_mul_left, measurePolyInner_C_mul_left,
        measurePolyInner_comm μ (cdKernelDerivPoly μ P k 0 a) p,
        measurePolyInner_comm μ (cdKernelDerivPoly μ P k 1 a) p,
        measurePolyInner_cdKernelDerivPoly_zero hP hp a,
        measurePolyInner_cdKernelDerivPoly_one hP hp a]; ring
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · rw [sobolevInner_comm]; exact hortho_lt (by
        rw [degree_eq_natDegree (monic_sobolevPoly hP a M N m).ne_zero,
          natDegree_sobolevPoly hP a M N m]; exact WithBot.coe_lt_coe.mpr hlt)
    · exact hortho_lt (by
        rw [degree_eq_natDegree (monic_sobolevPoly hP a M N n).ne_zero,
          natDegree_sobolevPoly hP a M N n]; exact WithBot.coe_lt_coe.mpr hgt)
  normSq_pos n := by
    have horth := hP.ortho_of_degree_lt_right (degree_sobolevPoly_sub_lt hP a M N n)
    have hnorm_ge : measurePolyNormSq μ (P n) ≤
        measurePolyNormSq μ (sobolevPoly μ P a M N n) := by
      simp_rw [measurePolyNormSq_eq_inner]
      conv_rhs => rw [show sobolevPoly μ P a M N n = P n + (sobolevPoly μ P a M N n - P n) by ring]
      rw [measurePolyInner_add_left hP.integrable_pow, measurePolyInner_add_right hP.integrable_pow,
        measurePolyInner_add_right hP.integrable_pow, horth,
        measurePolyInner_comm μ (sobolevPoly μ P a M N n - P n) (P n), horth,
        ← measurePolyNormSq_eq_inner, ← measurePolyNormSq_eq_inner]
      linarith [measurePolyNormSq_nonneg μ (sobolevPoly μ P a M N n - P n)]
    rw [sobolevNormSq_eq]
    have h0 := lt_of_lt_of_le (hP.normSq_pos n) hnorm_ge
    nlinarith [mul_nonneg hM (sq_nonneg ((sobolevPoly μ P a M N n).eval a)),
      mul_nonneg hN (sq_nonneg ((sobolevPoly μ P a M N n).derivative.eval a))]

/-- `3 × 3` over `2 × 2` determinantal formula for `sobolevPoly μ P a M N n` evaluated at `x`. -/
theorem eval_sobolevPoly_eq_det_three_div (μ : Measure ℝ) (P : ℕ → ℝ[X])
    (a M N x : ℝ) (n : ℕ) (hdet : sobolevDet μ P a M N n ≠ 0) :
    (sobolevPoly μ P a M N n).eval x =
      (Matrix.of fun (i j : Fin 3) ↦ match i, j with
        | 0, 0 => (P n).eval x | 0, 1 => M * cdKernelDeriv μ P n 0 0 x a
        | 0, 2 => N * cdKernelDeriv μ P n 0 1 x a
        | 1, 0 => (P n).eval a | 1, 1 => 1 + M * cdKernelDeriv μ P n 0 0 a a
        | 1, 2 => N * cdKernelDeriv μ P n 0 1 a a
        | 2, 0 => (P n).derivative.eval a | 2, 1 => M * cdKernelDeriv μ P n 0 1 a a
        | 2, 2 => 1 + N * cdKernelDeriv μ P n 1 1 a a).det /
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + M * cdKernelDeriv μ P n 0 0 a a
        | 0, 1 => N * cdKernelDeriv μ P n 0 1 a a
        | 1, 0 => M * cdKernelDeriv μ P n 0 1 a a
        | 1, 1 => 1 + N * cdKernelDeriv μ P n 1 1 a a).det := by
  have hden : (Matrix.of fun (i j : Fin 2) ↦ match i, j with
      | 0, 0 => 1 + M * cdKernelDeriv μ P n 0 0 a a | 0, 1 => N * cdKernelDeriv μ P n 0 1 a a
      | 1, 0 => M * cdKernelDeriv μ P n 0 1 a a
      | 1, 1 => 1 + N * cdKernelDeriv μ P n 1 1 a a).det = sobolevDet μ P a M N n := by
    rw [Matrix.det_fin_two, sobolevDet_def, cdKernelDeriv_comm μ P n 0 1 a a]
    simp only [Matrix.of_apply]; ring
  rw [hden, sobolevPoly_def, eval_sub, eval_sub, eval_mul, eval_C, eval_mul, eval_C,
    eval_cdKernelDerivPoly, eval_cdKernelDerivPoly, sobolevEvalAt_def, sobolevDerivAt_def,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply]; rw [cdKernelDeriv_comm μ P n 1 0 a a]; field_simp [hdet]
  rw [sobolevDet_def, cdKernelDeriv_comm μ P n 1 0 a a]; ring

/-- Intended-domain instantiation of `IsSobolevOrthogonalSeq` on `jacobiMeasure α β` at `a = -1`. -/
theorem sobolevPoly_jacobi_instantiation {α β M N : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    IsSobolevOrthogonalSeq (jacobiMeasure α β) (-1) M N
      (sobolevPoly (jacobiMeasure α β) (monicJacobiPoly α β) (-1) M N) :=
  isSobolevOrthogonalSeq_sobolevPoly (isMonicOrthogonalSeq_jacobiMeasure hα hβ) (-1) hM hN

end Papers.arxiv_2604_10276
