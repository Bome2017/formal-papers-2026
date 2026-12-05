module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isonormal potentials in
   one degree of freedom", arXiv:2608.24624, https://arxiv.org/abs/2608.24624. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2608_24624.FormalSeries

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Evolution of the Potential and Sign Erratum Counterexample

This module formalizes the Section 4 sign erratum counterexample (`\eqref{implicit}` vs
`\eqref{pde}`) and the formal power-series part of Section 4 of Treschev (*Isonormal potentials in
one degree of freedom*, `arXiv:2608.24624v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_24624.explicitImplicitCounterexample`: the explicit real-analytic family
  `v(x, δ) = 2x / (1 + √(1 + 4δx))` solving `v(x, δ) = x - δ v(x, δ)²` (`\eqref{implicit}` for
  `v₀(x) = x` and `φ(u) = u²`), satisfying `∂_δ v = -φ(v) ∂_x v` and refuting `+φ(v) ∂_x v`.
* `Papers.arxiv_2608_24624.formalPdeInv`, `formalPdeSol`, `exists_unique_formalPde`: formal
  coordinate solution of the signed Burgers-type transport PDE `∂_δ v = s • (φ δ ∘ v) * ∂_x v`
  with `v(·, 0) = v₀`, together with existence, uniqueness, conservation of `oddInversePart`
  (Proposition 4.1 formal part and Corollary 4.1), and the involution differential identity
  `∂_δ (h ∘ h) = 0` (`\eqref{pde++}`).

## Source correspondence

* `isonormal_01.tex`, Section 4 (`\label{prop:pde}`, Corollary
  4.1, `\eqref{pde}`, `\eqref{pde+}`, `\eqref{pde++}`, `\eqref{implicit}`).

## Formalization Notes

* **Sign discrepancy between `\eqref{pde}` and `\eqref{implicit}` (`arXiv:2608.24624v1`)**:
  Differentiating the characteristic implicit equation `v(x, δ) = v₀(x - δ φ(v(x, δ)))`
  (`\eqref{implicit}`) gives `∂_δ v = -φ(v) ∂_x v` rather than the `+`-sign printed in
  `\eqref{pde}` (`∂_δ v = +φ(v) ∂_x v`). We prove the concrete counterexample
  `v(x, δ) = 2x / (1 + √(1 + 4δx))` for `v₀(x) = x`, `φ(u) = u²`, where at `(x, δ) = (1/4, 0)`
  one has `∂_δ v = -1/16 ≠ +1/16 = +φ(v) ∂_x v`, and formalize Section 4 with a sign parameter
  `s : ℂ` covering both `s = 1` and `s = -1`.
-/

public section

open Filter Function Interval Metric PowerSeries Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24624

section SignErratumCounterexample

/-- Explicit solution `v(x, δ) = 2x / (1 + √(1 + 4δx))` of the implicit equation
`v(x, δ) = x - δ v(x, δ)²` (`\eqref{implicit}` for `v₀(x) = x` and `φ(u) = u²`). -/
noncomputable def explicitImplicitCounterexample (x δ : ℝ) : ℝ :=
  2 * x / (1 + √(1 + 4 * δ * x))

theorem explicitImplicitCounterexample_def :
    explicitImplicitCounterexample = fun x δ : ℝ ↦ 2 * x / (1 + √(1 + 4 * δ * x)) := by rfl

@[simp]
theorem explicitImplicitCounterexample_apply (x δ : ℝ) :
    explicitImplicitCounterexample x δ = 2 * x / (1 + √(1 + 4 * δ * x)) := by rfl

theorem explicitImplicitCounterexample_zero_left (δ : ℝ) :
    explicitImplicitCounterexample 0 δ = 0 := by simp

theorem explicitImplicitCounterexample_zero_right (x : ℝ) :
    explicitImplicitCounterexample x 0 = x := by
  rw [explicitImplicitCounterexample_apply]; norm_num

private lemma analyticAt_real_sqrt {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ Real.sqrt u := by
  have hsqrt_pos : 0 < √u := Real.sqrt_pos.mpr hu
  let F : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 - p.1
  have hF_deriv : deriv (fun y : ℝ ↦ F (u, y)) (√u) ≠ 0 := by
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 - u) (2 * √u) (√u) := by
      simpa using ((hasDerivAt_id (√u)).pow 2).sub_const u
    rw [hd.deriv]; exact mul_ne_zero two_ne_zero hsqrt_pos.ne'
  have hF_an : AnalyticAt ℝ F (u, √u) := (analyticAt_snd.pow 2).sub analyticAt_fst
  obtain ⟨g, hg_an, _, _, hg_iff⟩ := hF_an.exists_analyticAt_eventually_eq_zero_iff
    (by simp [F, Real.sq_sqrt hu.le]) hF_deriv
  have hev_iff :=
    (continuousAt_id.prodMk Real.continuous_sqrt.continuousAt (x := u)).eventually hg_iff
  refine hg_an.congr ?_
  filter_upwards [hev_iff, lt_mem_nhds hu] with t ht hpos
  exact ht.mp (by simp [F, Real.sq_sqrt hpos.le])

/-- `explicitImplicitCounterexample` is jointly real-analytic on `{(x, δ) | 0 < 1 + 4δx}`. -/
theorem analyticAt_explicitImplicitCounterexample {x δ : ℝ} (hpos : 0 < 1 + 4 * δ * x) :
    AnalyticAt ℝ (uncurry explicitImplicitCounterexample) (x, δ) := by
  have hlin : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ 1 + 4 * p.2 * p.1) (x, δ) :=
    analyticAt_const.add ((analyticAt_const.mul analyticAt_snd).mul analyticAt_fst)
  have hfn : uncurry explicitImplicitCounterexample =
      fun p : ℝ × ℝ ↦ (2 * p.1) / (1 + √(1 + 4 * p.2 * p.1)) := by ext ⟨a, b⟩; simp
  rw [hfn]
  exact (analyticAt_const.mul analyticAt_fst).div
    (analyticAt_const.add ((analyticAt_real_sqrt hpos).comp_of_eq hlin rfl)) (by positivity)

/-- `explicitImplicitCounterexample` satisfies the exact implicit relation
`v(x, δ) = x - δ v(x, δ)²` (`\eqref{implicit}`) whenever `0 < 1 + 4δx`. -/
theorem explicitImplicitCounterexample_implicit_eq {x δ : ℝ} (hpos : 0 < 1 + 4 * δ * x) :
    explicitImplicitCounterexample x δ = x - δ * (explicitImplicitCounterexample x δ) ^ 2 := by
  set S : ℝ := √(1 + 4 * δ * x)
  have hden : 1 + S ≠ 0 := by linarith [Real.sqrt_nonneg (1 + 4 * δ * x)]
  rw [explicitImplicitCounterexample_apply]
  change 2 * x / (1 + S) = x - δ * (2 * x / (1 + S)) ^ 2
  field_simp [hden]; linear_combination -x * Real.sq_sqrt hpos.le

theorem hasDerivAt_x_explicitImplicitCounterexample {x δ : ℝ} (hpos : 0 < 1 + 4 * δ * x) :
    HasDerivAt (fun t ↦ explicitImplicitCounterexample t δ) (1 / √(1 + 4 * δ * x)) x := by
  set S : ℝ := √(1 + 4 * δ * x)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1S_ne : 1 + S ≠ 0 := by linarith [Real.sqrt_pos.mpr hpos]
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 4 * δ * t) (4 * δ) x := by
    simpa using ((hasDerivAt_id x).const_mul (4 * δ)).const_add 1
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + √(1 + 4 * δ * t)) ((4 * δ) / (2 * S)) x := by
    simpa using (hlin.sqrt hpos.ne').const_add 1
  have hdiv := hnum.fun_div hden h1S_ne
  rw [show (2 * (1 + S) - 2 * x * (4 * δ / (2 * S))) / (1 + S) ^ 2 = 1 / S by
    field_simp [hS_ne, h1S_ne]; linear_combination Real.sq_sqrt hpos.le] at hdiv
  simpa [explicitImplicitCounterexample_apply, S] using hdiv

theorem hasDerivAt_delta_explicitImplicitCounterexample {x δ : ℝ} (hpos : 0 < 1 + 4 * δ * x) :
    HasDerivAt (fun s ↦ explicitImplicitCounterexample x s)
      (-((explicitImplicitCounterexample x δ) ^ 2) / √(1 + 4 * δ * x)) δ := by
  set S : ℝ := √(1 + 4 * δ * x)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1S_ne : 1 + S ≠ 0 := by linarith [Real.sqrt_pos.mpr hpos]
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 4 * s * x) (4 * x) δ := by
    rw [show (fun s : ℝ ↦ 1 + 4 * s * x) = fun s : ℝ ↦ 1 + 4 * x * s by ext s; ring]
    simpa using ((hasDerivAt_id δ).const_mul (4 * x)).const_add 1
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + √(1 + 4 * s * x)) ((4 * x) / (2 * S)) δ := by
    simpa using (hlin.sqrt hpos.ne').const_add 1
  have hdiv := (hasDerivAt_const δ (2 * x)).fun_div hden h1S_ne
  rw [show (0 * (1 + S) - 2 * x * (4 * x / (2 * S))) / (1 + S) ^ 2 =
    -((2 * x / (1 + S)) ^ 2) / S by field_simp [hS_ne, h1S_ne]; ring] at hdiv
  simpa [explicitImplicitCounterexample_apply, S] using hdiv

theorem deriv_x_explicitImplicitCounterexample_zero (δ : ℝ) :
    deriv (fun t ↦ explicitImplicitCounterexample t δ) 0 = 1 := by
  rw [(hasDerivAt_x_explicitImplicitCounterexample (x := 0) (δ := δ) (by norm_num)).deriv]
  norm_num

/-- `explicitImplicitCounterexample` solves the negated transport PDE `∂_δ v = -v² ∂_x v`. -/
theorem deriv_delta_explicitImplicitCounterexample_eq_neg {x δ : ℝ} (hpos : 0 < 1 + 4 * δ * x) :
    deriv (fun s ↦ explicitImplicitCounterexample x s) δ =
      -((explicitImplicitCounterexample x δ) ^ 2) *
        deriv (fun t ↦ explicitImplicitCounterexample t δ) x := by
  rw [(hasDerivAt_delta_explicitImplicitCounterexample hpos).deriv,
    (hasDerivAt_x_explicitImplicitCounterexample hpos).deriv]; ring

/-- **Sign Erratum Counterexample (`\eqref{implicit}` vs `\eqref{pde}`)**:
at `(x, δ) = (1/4, 0)`, `explicitImplicitCounterexample` satisfies `1 + 4δx = 1 > 0` and solves
`\eqref{implicit}`, yet `∂_δ v(1/4, 0) = -1/16 ≠ +1/16 = +v(1/4, 0)² ∂_x v(1/4, 0)`. -/
theorem deriv_delta_explicitImplicitCounterexample_ne_pos :
    deriv (fun s ↦ explicitImplicitCounterexample (1 / 4) s) 0 = -1 / 16 ∧
      (explicitImplicitCounterexample (1 / 4) 0) ^ 2 *
          deriv (fun t ↦ explicitImplicitCounterexample t 0) (1 / 4) = 1 / 16 ∧
      deriv (fun s ↦ explicitImplicitCounterexample (1 / 4) s) 0 ≠
        (explicitImplicitCounterexample (1 / 4) 0) ^ 2 *
          deriv (fun t ↦ explicitImplicitCounterexample t 0) (1 / 4) := by
  have hx :=
    (hasDerivAt_x_explicitImplicitCounterexample (x := 1 / 4) (δ := 0) (by norm_num)).deriv
  have hd :=
    (hasDerivAt_delta_explicitImplicitCounterexample (x := 1 / 4) (δ := 0) (by norm_num)).deriv
  refine ⟨by rw [hd]; norm_num, by rw [hx]; norm_num, by rw [hd, hx]; norm_num⟩

end SignErratumCounterexample

section FormalPotentialEvolution

open TauCeti

private lemma hasDerivWithinAt_coeff_mul {A B : ℝ → ℂ⟦X⟧} {A' B' : ℂ⟦X⟧} {S : Set ℝ} {δ : ℝ}
    (hA : ∀ n, HasDerivWithinAt (fun t ↦ coeff n (A t)) (coeff n A') S δ)
    (hB : ∀ n, HasDerivWithinAt (fun t ↦ coeff n (B t)) (coeff n B') S δ) (n : ℕ) :
    HasDerivWithinAt (fun t ↦ coeff n (A t * B t)) (coeff n (A' * B δ + A δ * B')) S δ := by
  rw [show (fun t ↦ coeff n (A t * B t)) =
      fun t ↦ ∑ uv ∈ Finset.antidiagonal n, coeff uv.1 (A t) * coeff uv.2 (B t) by
      ext t; exact coeff_mul n (A t) (B t),
    map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun uv _ ↦ (hA uv.1).fun_mul (hB uv.2)

private lemma hasDerivWithinAt_coeff_pow {B : ℝ → ℂ⟦X⟧} {B' : ℂ⟦X⟧} {S : Set ℝ} {δ : ℝ}
    (hB : ∀ n, HasDerivWithinAt (fun t ↦ coeff n (B t)) (coeff n B') S δ) (k n : ℕ) :
    HasDerivWithinAt (fun t ↦ coeff n (B t ^ k)) (coeff n (k • (B δ ^ (k - 1) * B'))) S δ := by
  induction k generalizing n with
  | zero => simp only [pow_zero, zero_smul, map_zero]; exact hasDerivWithinAt_const δ S _
  | succ k ih =>
    have hmul := hasDerivWithinAt_coeff_mul ih hB n
    have hfn : (fun t ↦ coeff n (B t ^ (k + 1))) = fun t ↦ coeff n (B t ^ k * B t) :=
      funext fun t ↦ by rw [pow_succ]
    rw [hfn]
    have halg : k • (B δ ^ (k - 1) * B') * B δ + B δ ^ k * B' = (k + 1) • (B δ ^ k * B') := by
      rcases k with _ | m
      · simp
      · simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ]; ring
    rwa [halg] at hmul

private lemma coeff_eq_zero_of_constantCoeff_zero_pow {B : ℂ⟦X⟧} (hB0 : constantCoeff B = 0) :
    ∀ k m : ℕ, m < k → coeff m (B ^ k) = 0 := by
  intro k; induction k with
  | zero => intro m hm; exact (Nat.not_lt_zero m hm).elim
  | succ k ih =>
    intro m hm; rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have huv' := Finset.mem_antidiagonal.mp huv
    rcases eq_or_ne uv.2 0 with h2 | h2
    · rw [h2, coeff_zero_eq_constantCoeff_apply, hB0, mul_zero]
    · rw [ih uv.1 (by omega), zero_mul]

private lemma hasDerivWithinAt_coeff_subst {A B : ℝ → ℂ⟦X⟧} {A' B' : ℂ⟦X⟧} {S : Set ℝ} {δ : ℝ}
    (hB0 : ∀ t, constantCoeff (B t) = 0) (hB'0 : constantCoeff B' = 0)
    (hA : ∀ n, HasDerivWithinAt (fun t ↦ coeff n (A t)) (coeff n A') S δ)
    (hB : ∀ n, HasDerivWithinAt (fun t ↦ coeff n (B t)) (coeff n B') S δ) (n : ℕ) :
    HasDerivWithinAt (fun t ↦ coeff n ((A t).subst (B t)))
      (coeff n (A'.subst (B δ) + (d⁄dX (A δ)).subst (B δ) * B')) S δ := by
  have hfn : (fun t ↦ coeff n ((A t).subst (B t))) =
      fun t ↦ ∑ k ∈ Finset.range (n + 1), coeff k (A t) * coeff n (B t ^ k) := by
    ext t; simpa [smul_eq_mul] using coeff_subst_eq_sum_range (A t) (hB0 t) n
  have hd : HasDerivWithinAt
      (fun t ↦ ∑ k ∈ Finset.range (n + 1), coeff k (A t) * coeff n (B t ^ k))
      (∑ k ∈ Finset.range (n + 1), (coeff k A' * coeff n (B δ ^ k) +
        coeff k (A δ) * coeff n (k • (B δ ^ (k - 1) * B')))) S δ :=
    HasDerivWithinAt.fun_sum fun k _ ↦ (hA k).fun_mul (hasDerivWithinAt_coeff_pow hB k n)
  rw [← hfn] at hd
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), (coeff k A' * coeff n (B δ ^ k) +
        coeff k (A δ) * coeff n (k • (B δ ^ (k - 1) * B'))) =
      coeff n (A'.subst (B δ) + (d⁄dX (A δ)).subst (B δ) * B') := by
    rw [Finset.sum_add_distrib, map_add]; congr 1
    · simpa [smul_eq_mul] using (coeff_subst_eq_sum_range A' (hB0 δ) n).symm
    · rw [Finset.sum_range_succ']
      simp only [zero_smul, map_zero, mul_zero, add_zero, Nat.add_sub_cancel]
      have htrunc : coeff n ((d⁄dX (A δ)).subst (B δ) * B') =
          coeff n ((∑ j ∈ Finset.range n, coeff j (d⁄dX (A δ)) • B δ ^ j) * B') := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        have huv' := Finset.mem_antidiagonal.mp huv
        rcases eq_or_ne uv.2 0 with h2 | h2
        · rw [h2, coeff_zero_eq_constantCoeff_apply, hB'0, mul_zero, mul_zero]
        · congr 1
          rw [coeff_subst_eq_sum_range (d⁄dX (A δ)) (hB0 δ) uv.1, map_sum]
          simp only [map_smul, smul_eq_mul]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
          simp only [Finset.mem_range, not_lt] at hj
          rw [coeff_eq_zero_of_constantCoeff_zero_pow (hB0 δ) j uv.1 (by omega), mul_zero]
      rw [htrunc, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_derivative, smul_mul_assoc, LinearMap.map_smul, map_nsmul, smul_eq_mul,
        nsmul_eq_mul]
      push_cast; ring
  rwa [hsum_eq] at hd

private lemma coeff_pow_eq_of_lt {P Q : ℂ⟦X⟧} {n : ℕ} (h : ∀ m < n, coeff m P = coeff m Q) :
    ∀ k : ℕ, ∀ m < n, coeff m (P ^ k) = coeff m (Q ^ k) := by
  intro k; induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm; rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have huv' := Finset.mem_antidiagonal.mp huv
    rw [ih uv.1 (by omega), h uv.2 (by omega)]

private lemma coeff_pow_eq_trunc_of_two_le {P : ℂ⟦X⟧} (hP0 : constantCoeff P = 0)
    {n k : ℕ} (hk : 2 ≤ k) : coeff n (P ^ k) = coeff n ((trunc n P : ℂ⟦X⟧) ^ k) := by
  set Q : ℂ⟦X⟧ := (trunc n P : ℂ⟦X⟧)
  have hQ0 : constantCoeff Q = 0 := by
    rcases n with _ | n
    · simp [Q]
    · rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_trunc,
        ite_eq_left_iff.mpr (fun h ↦ (h (Nat.zero_lt_succ n)).elim),
        coeff_zero_eq_constantCoeff_apply, hP0]
  have hlt : ∀ m < n, coeff m P = coeff m Q := fun m hm ↦ by
    rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_left_iff.mpr (fun h ↦ (h hm).elim)]
  rcases k with _ | _ | j
  · omega
  · omega
  · rw [pow_succ' P (j + 1), pow_succ' Q (j + 1), coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have huv' := Finset.mem_antidiagonal.mp huv
    rcases eq_or_ne uv.1 0 with h1 | h1
    · rw [h1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        hP0, hQ0, zero_mul, zero_mul]
    · rcases eq_or_ne uv.2 0 with h2 | h2
      · rw [h2, coeff_eq_zero_of_constantCoeff_zero_pow hP0 (j + 1) 0 (Nat.zero_lt_succ j),
          coeff_eq_zero_of_constantCoeff_zero_pow hQ0 (j + 1) 0 (Nat.zero_lt_succ j),
          mul_zero, mul_zero]
      · rw [hlt uv.1 (by omega), coeff_pow_eq_of_lt hlt (j + 1) uv.2 (by omega)]

private lemma exists_hasDerivWithinAt_coeff_inv {w : ℝ → FormalCoordinate ℂ} {W' : ℂ⟦X⟧}
    {S : Set ℝ} {δ : ℝ}
    (hw : ∀ n, HasDerivWithinAt (fun t ↦ coeff n (w t).toPowerSeries) (coeff n W') S δ) :
    ∃ V' : ℂ⟦X⟧, constantCoeff V' = 0 ∧
      ∀ n, HasDerivWithinAt (fun t ↦ coeff n (w t)⁻¹.toPowerSeries) (coeff n V') S δ := by
  have hall : ∀ n : ℕ, ∃ c : ℂ, (n = 0 → c = 0) ∧
      HasDerivWithinAt (fun t ↦ coeff n (w t)⁻¹.toPowerSeries) c S δ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · refine ⟨0, fun _ ↦ rfl, ?_⟩
        have hz : (fun t ↦ coeff 0 (w t)⁻¹.toPowerSeries) = fun _ ↦ 0 := funext fun t ↦ by
          rw [coeff_zero_eq_constantCoeff_apply, (w t)⁻¹.constantCoeff_toPowerSeries]
        rw [hz]
        exact hasDerivWithinAt_const δ S 0
      · rw [show (fun t ↦ coeff 1 (w t)⁻¹.toPowerSeries) =
            fun t ↦ (coeff 1 (w t).toPowerSeries)⁻¹ from funext fun t ↦ by
          rw [FormalCoordinate.toPowerSeries_inv, coeff_one_substInvOfIsUnit]
          exact Units.val_inv_eq_inv_val _]
        exact ⟨_, fun h ↦ (Nat.succ_ne_zero 0 h).elim, (hw 1).inv (w δ).isUnit_coeff_one.ne_zero⟩
      · set N := m + 2
        let truncSeries : ℝ → ℂ⟦X⟧ := fun t ↦ (trunc N (w t)⁻¹.toPowerSeries : ℂ⟦X⟧)
        let truncDeriv : ℂ⟦X⟧ :=
          PowerSeries.mk fun r ↦ if hr : r < N then (ih r hr).choose else 0
        have htrunc_d : ∀ r, HasDerivWithinAt (fun t ↦ coeff r (truncSeries t))
            (coeff r truncDeriv) S δ := fun r ↦ by
          simp only [truncSeries, truncDeriv, Polynomial.coeff_coe, coeff_trunc, coeff_mk]
          split_ifs with hr
          · exact (ih r hr).choose_spec.2
          · exact hasDerivWithinAt_const δ S 0
        have hrel : ∀ t, coeff N (w t)⁻¹.toPowerSeries = -(coeff 1 (w t).toPowerSeries)⁻¹ *
              ∑ k ∈ Finset.Ico 2 (N + 1),
                coeff k (w t).toPowerSeries * coeff N (truncSeries t ^ k) := by
          intro t
          have hid : (w t).toPowerSeries.subst (w t)⁻¹.toPowerSeries = X := by
            rw [← FormalCoordinate.toPowerSeries_mul, mul_inv_cancel,
              FormalCoordinate.toPowerSeries_one]
          have hc := congrArg (coeff N) hid
          rw [coeff_subst_eq_sum_range _ (w t)⁻¹.constantCoeff_toPowerSeries, coeff_X,
            ite_eq_right_iff.mpr (fun h ↦ by omega)] at hc
          have hsplit : Finset.range (N + 1) = {0, 1} ∪ Finset.Ico 2 (N + 1) := by
            ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_Ico]; omega
          rw [hsplit, Finset.sum_union (by simp), Finset.sum_pair zero_ne_one] at hc
          simp only [coeff_zero_eq_constantCoeff_apply, (w t).constantCoeff_toPowerSeries,
            pow_one, smul_eq_mul, zero_mul, zero_add] at hc
          have hsum_tr : ∑ k ∈ Finset.Ico 2 (N + 1),
              coeff k (w t).toPowerSeries * coeff N ((w t)⁻¹.toPowerSeries ^ k) =
              ∑ k ∈ Finset.Ico 2 (N + 1),
                coeff k (w t).toPowerSeries * coeff N (truncSeries t ^ k) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [coeff_pow_eq_trunc_of_two_le (w t)⁻¹.constantCoeff_toPowerSeries
                (Finset.mem_Ico.mp hk).1]
          rw [hsum_tr] at hc
          field_simp [(w t).isUnit_coeff_one.ne_zero]; linear_combination hc
        have hsum_d : HasDerivWithinAt
            (fun t ↦ ∑ k ∈ Finset.Ico 2 (N + 1),
              coeff k (w t).toPowerSeries * coeff N (truncSeries t ^ k))
            (∑ k ∈ Finset.Ico 2 (N + 1),
              (coeff k W' * coeff N (truncSeries δ ^ k) +
                coeff k (w δ).toPowerSeries *
                  coeff N (k • (truncSeries δ ^ (k - 1) * truncDeriv))))
            S δ :=
          HasDerivWithinAt.fun_sum fun k _ ↦
            (hw k).fun_mul (hasDerivWithinAt_coeff_pow htrunc_d k N)
        have hd_sum := ((hw 1).inv (w δ).isUnit_coeff_one.ne_zero).fun_neg.fun_mul hsum_d
        exact ⟨_, fun h ↦ (by omega : N ≠ 0) h |>.elim,
          hd_sum.congr (fun t _ ↦ hrel t) (hrel δ)⟩
  refine ⟨PowerSeries.mk fun n ↦ (hall n).choose, ?_, fun n ↦ by
    rw [coeff_mk]; exact (hall n).choose_spec.2⟩
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; exact (hall 0).choose_spec.1 rfl

private lemma hasDerivWithinAt_intervalIntegral_Icc {δ₀ δ : ℝ} (h0 : 0 ≤ δ₀) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 δ₀)) (hδ : δ ∈ Icc 0 δ₀) :
    HasDerivWithinAt (fun t ↦ ∫ τ in 0..t, f τ) (f δ) (Icc 0 δ₀) δ := by
  let g : ℝ → ℂ := fun τ ↦ f (Set.projIcc 0 δ₀ h0 τ)
  have hg : Continuous g := hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun τ ↦ (Set.projIcc 0 δ₀ h0 τ).2
  have hd : HasDerivWithinAt (fun t ↦ ∫ τ in 0..t, g τ) (g δ) (Icc 0 δ₀) δ :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable 0 δ)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).hasDerivAt.hasDerivWithinAt
  have hgδ : g δ = f δ := by simp [g, Set.projIcc_of_mem h0 hδ]
  rw [hgδ] at hd
  refine hd.congr (fun t ht ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
  · rw [Set.uIcc_of_le ht.1] at hτ; simp [g, Set.projIcc_of_mem h0 ⟨hτ.1, hτ.2.trans ht.2⟩]
  · rw [Set.uIcc_of_le hδ.1] at hτ; simp [g, Set.projIcc_of_mem h0 ⟨hτ.1, hτ.2.trans hδ.2⟩]

/-- Inverse formal coordinate `w(δ) = v₀⁻¹ - s • ∫₀^δ φ(t) dt` solving `∂_δ w = -s • φ(δ)` with
`w(0) = v₀⁻¹`. Because `φ(t)` is even with zero constant term, `w(δ)` has constant term `0` and
linear coefficient `coeff 1 v₀⁻¹ ≠ 0` for all `δ ∈ ℝ`. -/
noncomputable def formalPdeInv (s : ℂ) (v₀ : FormalCoordinate ℂ) (φ : ℝ → ℂ⟦X⟧)
    (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t))
    (δ : ℝ) : FormalCoordinate ℂ where
  toPowerSeries :=
    v₀⁻¹.toPowerSeries - s • PowerSeries.mk fun n ↦ ∫ t in 0..δ, coeff n (φ t)
  constantCoeff_toPowerSeries := by
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, map_smul, coeff_mk,
      coeff_zero_eq_constantCoeff_apply, v₀⁻¹.constantCoeff_toPowerSeries]
    simp [coeff_zero_eq_constantCoeff_apply, hφ0]
  isUnit_coeff_one := by
    rw [map_sub, map_smul, coeff_mk]
    have h1 : (fun t ↦ coeff 1 (φ t)) = fun _ ↦ 0 := by
      ext t; simpa using (hφ_even t).coeff_odd_eq_zero 0
    simp only [h1, intervalIntegral.integral_zero, smul_zero, sub_zero]
    exact v₀⁻¹.isUnit_coeff_one

@[simp]
theorem toPowerSeries_formalPdeInv (s : ℂ) (v₀ : FormalCoordinate ℂ) (φ : ℝ → ℂ⟦X⟧)
    (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t)) (δ : ℝ) :
    (formalPdeInv s v₀ φ hφ0 hφ_even δ).toPowerSeries =
      v₀⁻¹.toPowerSeries - s • PowerSeries.mk fun n ↦ ∫ t in 0..δ, coeff n (φ t) := by rfl

@[simp]
theorem formalPdeInv_zero (s : ℂ) (v₀ : FormalCoordinate ℂ) (φ : ℝ → ℂ⟦X⟧)
    (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t)) :
    formalPdeInv s v₀ φ hφ0 hφ_even 0 = v₀⁻¹ := by ext n; simp

/-- Formal coordinate solution `v(δ) = (w(δ))⁻¹` of `∂_δ v = s • (φ δ ∘ v) * ∂_x v` with
`v(0) = v₀` (`\label{prop:pde}`, specializing to `s = 1` for `\eqref{pde}` and `s = -1` for
`\eqref{implicit}`). -/
noncomputable def formalPdeSol (s : ℂ) (v₀ : FormalCoordinate ℂ) (φ : ℝ → ℂ⟦X⟧)
    (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t))
    (δ : ℝ) : FormalCoordinate ℂ :=
  (formalPdeInv s v₀ φ hφ0 hφ_even δ)⁻¹

theorem formalPdeSol_def (s : ℂ) (v₀ : FormalCoordinate ℂ) (φ : ℝ → ℂ⟦X⟧)
    (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t)) (δ : ℝ) :
    formalPdeSol s v₀ φ hφ0 hφ_even δ = (formalPdeInv s v₀ φ hφ0 hφ_even δ)⁻¹ := by rfl

@[simp]
theorem inv_formalPdeSol (s : ℂ) (v₀ : FormalCoordinate ℂ) (φ : ℝ → ℂ⟦X⟧)
    (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t)) (δ : ℝ) :
    (formalPdeSol s v₀ φ hφ0 hφ_even δ)⁻¹ = formalPdeInv s v₀ φ hφ0 hφ_even δ := by
  rw [formalPdeSol_def, inv_inv]

@[simp]
theorem formalPdeSol_zero (s : ℂ) (v₀ : FormalCoordinate ℂ) (φ : ℝ → ℂ⟦X⟧)
    (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t)) :
    formalPdeSol s v₀ φ hφ0 hφ_even 0 = v₀ := by
  rw [formalPdeSol_def, formalPdeInv_zero, inv_inv]

private lemma hasDerivWithinAt_singleton_zero (f : ℝ → ℂ) (a : ℂ) :
    HasDerivWithinAt f a ({0} : Set ℝ) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c _; filter_upwards [self_mem_nhdsWithin] with x hx; rw [mem_singleton_iff.mp hx]; simp

private lemma hasDerivWithinAt_formalPdeInv (s : ℂ) (v₀ : FormalCoordinate ℂ) {δ₀ : ℝ}
    (hδ₀ : 0 ≤ δ₀) {φ : ℝ → ℂ⟦X⟧} (hφ0 : ∀ t, constantCoeff (φ t) = 0)
    (hφ_even : ∀ t, IsEvenSeries (φ t))
    (hφ_cont : ∀ n, ContinuousOn (fun t ↦ coeff n (φ t)) (Icc 0 δ₀))
    {δ : ℝ} (hδ : δ ∈ Icc 0 δ₀) (m : ℕ) :
    HasDerivWithinAt (fun t ↦ coeff m (formalPdeInv s v₀ φ hφ0 hφ_even t).toPowerSeries)
      (coeff m (-s • φ δ)) (Icc 0 δ₀) δ := by
  rw [show (fun t ↦ coeff m (formalPdeInv s v₀ φ hφ0 hφ_even t).toPowerSeries) =
      fun t ↦ coeff m v₀⁻¹.toPowerSeries - s * ∫ τ in 0..t, coeff m (φ τ) by ext t; simp]
  simpa using (hasDerivWithinAt_const δ (Icc 0 δ₀) (coeff m v₀⁻¹.toPowerSeries)).fun_sub
    ((hasDerivWithinAt_intervalIntegral_Icc hδ₀ (hφ_cont m) hδ).const_mul s)

/-- **Proposition 4.1, formal PDE satisfaction**:
`formalPdeSol` satisfies the coefficientwise PDE
`∂_δ v = s • ((φ δ).subst v) * d⁄dX v` on `Icc 0 δ₀`. -/
theorem formalPdeSol_hasDerivWithinAt (s : ℂ) (v₀ : FormalCoordinate ℂ) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    {φ : ℝ → ℂ⟦X⟧} (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t))
    (hφ_cont : ∀ n, ContinuousOn (fun t ↦ coeff n (φ t)) (Icc 0 δ₀))
    {δ : ℝ} (hδ : δ ∈ Icc 0 δ₀) (n : ℕ) :
    HasDerivWithinAt (fun t ↦ coeff n (formalPdeSol s v₀ φ hφ0 hφ_even t).toPowerSeries)
      (coeff n (s • (φ δ).subst (formalPdeSol s v₀ φ hφ0 hφ_even δ).toPowerSeries *
        d⁄dX (formalPdeSol s v₀ φ hφ0 hφ_even δ).toPowerSeries))
      (Icc 0 δ₀) δ := by
  rcases eq_or_lt_of_le hδ₀ with rfl | hpos
  · have hδ0 : δ = 0 := by simpa [Icc_self] using hδ
    subst hδ0; rw [Icc_self]; exact hasDerivWithinAt_singleton_zero _ _
  · set w := formalPdeInv s v₀ φ hφ0 hφ_even
    set v := formalPdeSol s v₀ φ hφ0 hφ_even
    have hw_d := hasDerivWithinAt_formalPdeInv s v₀ hδ₀ hφ0 hφ_even hφ_cont hδ
    obtain ⟨V', hV'0, hv_d⟩ := exists_hasDerivWithinAt_coeff_inv hw_d
    have hcomp_d := hasDerivWithinAt_coeff_subst (fun t ↦ (v t).constantCoeff_toPowerSeries)
      hV'0 hw_d hv_d
    have hcomp_X : ∀ t, (w t).toPowerSeries.subst (v t).toPowerSeries = X := fun t ↦ by
      change (w t * (w t)⁻¹).toPowerSeries = X
      rw [mul_inv_cancel, FormalCoordinate.toPowerSeries_one]
    have hzero : (-s • φ δ).subst (v δ).toPowerSeries +
        (d⁄dX (w δ).toPowerSeries).subst (v δ).toPowerSeries * V' = 0 := by
      ext m; rw [map_zero]
      have hd1 := hcomp_d m
      rw [show (fun t ↦ coeff m ((w t).toPowerSeries.subst (v t).toPowerSeries)) =
          fun _ ↦ coeff m (X : ℂ⟦X⟧) from funext fun t ↦ congrArg (coeff m) (hcomp_X t)] at hd1
      exact ((uniqueDiffOn_Icc hpos δ hδ).eq_deriv _ hd1 (hasDerivWithinAt_const δ (Icc 0 δ₀) _))
    have hchain_X :
        (d⁄dX (w δ).toPowerSeries).subst (v δ).toPowerSeries * d⁄dX (v δ).toPowerSeries = 1 := by
      have hdX := congrArg (d⁄dX) (hcomp_X δ)
      rwa [derivative_subst (v δ).hasSubst, derivative_X] at hdX
    have hV'_eq : V' = s • (φ δ).subst (v δ).toPowerSeries * d⁄dX (v δ).toPowerSeries := by
      have hmul := congrArg (· * d⁄dX (v δ).toPowerSeries) hzero
      rw [zero_mul, add_mul, mul_right_comm ((d⁄dX _).subst _), hchain_X, one_mul,
        subst_smul (v δ).hasSubst, neg_smul, neg_mul] at hmul
      linear_combination hmul
    rw [← hV'_eq]; exact hv_d n

/-- **Proposition 4.1, uniqueness of the formal PDE solution**:
any family `v : ℝ → FormalCoordinate ℂ` with `v 0 = v₀` satisfying the coefficientwise PDE on
`Icc 0 δ₀` coincides with `formalPdeSol` on `Icc 0 δ₀`. -/
theorem formalPdeSol_unique {s : ℂ} {v₀ : FormalCoordinate ℂ} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    {φ : ℝ → ℂ⟦X⟧} (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t))
    (hφ_cont : ∀ n, ContinuousOn (fun t ↦ coeff n (φ t)) (Icc 0 δ₀))
    {v : ℝ → FormalCoordinate ℂ} (hv0 : v 0 = v₀)
    (hv_pde : ∀ δ ∈ Icc 0 δ₀, ∀ n,
      HasDerivWithinAt (fun t ↦ coeff n (v t).toPowerSeries)
        (coeff n (s • (φ δ).subst (v δ).toPowerSeries * d⁄dX (v δ).toPowerSeries))
        (Icc 0 δ₀) δ) :
    ∀ δ ∈ Icc 0 δ₀, v δ = formalPdeSol s v₀ φ hφ0 hφ_even δ := by
  rcases eq_or_lt_of_le hδ₀ with rfl | hpos
  · intro δ hδ; have hδ0 : δ = 0 := by simpa [Icc_self] using hδ
    subst hδ0; rw [hv0, formalPdeSol_zero]
  · set u : ℝ → FormalCoordinate ℂ := fun t ↦ (v t)⁻¹
    set w := formalPdeInv s v₀ φ hφ0 hφ_even
    have hu_d : ∀ δ ∈ Icc 0 δ₀, ∀ n,
        HasDerivWithinAt (fun t ↦ coeff n (u t).toPowerSeries)
          (coeff n (-s • φ δ)) (Icc 0 δ₀) δ := by
      intro δ hδ
      obtain ⟨U', hU'0, hu_n⟩ := exists_hasDerivWithinAt_coeff_inv (hv_pde δ hδ)
      set V' : ℂ⟦X⟧ := s • (φ δ).subst (v δ).toPowerSeries * d⁄dX (v δ).toPowerSeries
      have hcomp_d := hasDerivWithinAt_coeff_subst
        (fun t ↦ (u t).constantCoeff_toPowerSeries) hU'0 (hv_pde δ hδ) hu_n
      have hcomp_X : ∀ t, (v t).toPowerSeries.subst (u t).toPowerSeries = X := fun t ↦ by
        change (v t * (v t)⁻¹).toPowerSeries = X
        rw [mul_inv_cancel, FormalCoordinate.toPowerSeries_one]
      have hzero : V'.subst (u δ).toPowerSeries +
          (d⁄dX (v δ).toPowerSeries).subst (u δ).toPowerSeries * U' = 0 := by
        ext m; rw [map_zero]
        have hd1 := hcomp_d m
        rw [show (fun t ↦ coeff m ((v t).toPowerSeries.subst (u t).toPowerSeries)) =
            fun _ ↦ coeff m (X : ℂ⟦X⟧) from funext fun t ↦ congrArg (coeff m) (hcomp_X t)] at hd1
        exact ((uniqueDiffOn_Icc hpos δ hδ).eq_deriv _ hd1 (hasDerivWithinAt_const δ (Icc 0 δ₀) _))
      have hV'_sub : V'.subst (u δ).toPowerSeries =
          s • φ δ * (d⁄dX (v δ).toPowerSeries).subst (u δ).toPowerSeries := by
        simp only [V']
        rw [subst_mul (u δ).hasSubst, subst_smul (u δ).hasSubst,
          subst_comp_subst_apply (v δ).hasSubst (u δ).hasSubst, hcomp_X δ, X_subst]
      have hchain_X :
          (d⁄dX (v δ).toPowerSeries).subst (u δ).toPowerSeries *
            d⁄dX (u δ).toPowerSeries = 1 := by
        have hdX := congrArg (d⁄dX) (hcomp_X δ)
        rwa [derivative_subst (u δ).hasSubst, derivative_X] at hdX
      have hU'_eq : U' = -s • φ δ := by
        rw [hV'_sub] at hzero
        have hmul := congrArg (· * d⁄dX (u δ).toPowerSeries) hzero
        rw [zero_mul, add_mul, mul_assoc (s • φ δ), hchain_X, mul_one,
          mul_right_comm ((d⁄dX _).subst _), hchain_X, one_mul] at hmul
        simpa [neg_smul] using eq_neg_of_add_eq_zero_right hmul
      intro n; rw [← hU'_eq]; exact hu_n n
    have hu_eq_w : ∀ δ ∈ Icc 0 δ₀, u δ = w δ := by
      intro δ hδ; ext n
      let diff : ℝ → ℂ := fun t ↦ coeff n (u t).toPowerSeries - coeff n (w t).toPowerSeries
      have hdiff_d : ∀ τ ∈ Icc 0 δ₀, HasDerivWithinAt diff 0 (Icc 0 δ₀) τ := fun τ hτ ↦ by
        rw [← sub_self (coeff n (-s • φ τ))]
        exact (hu_d τ hτ n).fun_sub
          (hasDerivWithinAt_formalPdeInv s v₀ hδ₀ hφ0 hφ_even hφ_cont hτ n)
      have hconst := (convex_Icc 0 δ₀).is_const_of_fderivWithin_eq_zero
        (fun τ hτ ↦ (hdiff_d τ hτ).differentiableWithinAt)
        (fun τ hτ ↦ by
          simpa using (hdiff_d τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hpos τ hτ))
        hδ ⟨le_rfl, hδ₀⟩
      have hu0 : u 0 = v₀⁻¹ := by simp [u, hv0]
      exact sub_eq_zero.mp (hconst.trans (by simp [diff, hu0, w]))
    intro δ hδ; simpa [u, formalPdeSol_def, w] using congrArg Inv.inv (hu_eq_w δ hδ)

/-- **Corollary 4.1**: `oddInversePart` (`ψ_v`) is a constant of motion for `formalPdeSol`. -/
@[simp]
theorem oddInversePart_formalPdeSol (s : ℂ) (v₀ : FormalCoordinate ℂ) (φ : ℝ → ℂ⟦X⟧)
    (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t)) (δ : ℝ) :
    oddInversePart (formalPdeSol s v₀ φ hφ0 hφ_even δ) = oddInversePart v₀ := by
  let E : ℂ⟦X⟧ := s • PowerSeries.mk fun n ↦ ∫ t in 0..δ, coeff n (φ t)
  have hE_even : IsEvenSeries E := isEvenSeries_iff_coeff_odd_eq_zero.mpr fun k ↦ by
    rw [map_smul, coeff_mk]
    simp [show (fun t ↦ coeff (2 * k + 1) (φ t)) = fun _ ↦ 0 from
      funext fun t ↦ (hφ_even t).coeff_odd_eq_zero k]
  rw [oddInversePart_def, inv_formalPdeSol, toPowerSeries_formalPdeInv,
    subst_sub (HasSubst.of_constantCoeff_zero' (by simp)),
    (isEvenSeries_def E).mp hE_even, oddInversePart_def]; ring

/-- **Corollary 4.1 (general solution form)**: for any formal solution `v` of the transport PDE on
`Icc 0 δ₀`, `oddInversePart (v δ) = oddInversePart (v 0)` for all `δ ∈ Icc 0 δ₀`. -/
theorem oddInversePart_eq_of_formalPde {s : ℂ} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    {φ : ℝ → ℂ⟦X⟧} (hφ0 : ∀ t, constantCoeff (φ t) = 0) (hφ_even : ∀ t, IsEvenSeries (φ t))
    (hφ_cont : ∀ n, ContinuousOn (fun t ↦ coeff n (φ t)) (Icc 0 δ₀))
    {v : ℝ → FormalCoordinate ℂ}
    (hv_pde : ∀ δ ∈ Icc 0 δ₀, ∀ n,
      HasDerivWithinAt (fun t ↦ coeff n (v t).toPowerSeries)
        (coeff n (s • (φ δ).subst (v δ).toPowerSeries * d⁄dX (v δ).toPowerSeries))
        (Icc 0 δ₀) δ)
    {δ : ℝ} (hδ : δ ∈ Icc 0 δ₀) :
    oddInversePart (v δ) = oddInversePart (v 0) := by
  rw [formalPdeSol_unique hδ₀ hφ0 hφ_even hφ_cont rfl hv_pde δ hδ, oddInversePart_formalPdeSol]

/-- **Section 4 involution differential step (`\eqref{pde++}`)**:
if `Φ(δ)` is an even formal power series with zero constant term, `h(δ)` is a formal involution,
and `h` satisfies `-\partial_δ h = Φ(id - h) (1 - ∂_x h)` coefficientwise at `δ`, then
`∂_δ (h ∘ h) = 0` coefficientwise at `δ`. -/
theorem hasDerivWithinAt_involution_comp_eq_zero {Φ : ℝ → ℂ⟦X⟧} {h : ℝ → FormalCoordinate ℂ}
    {S : Set ℝ} {δ : ℝ} (hΦ0 : constantCoeff (Φ δ) = 0) (hΦ_even : IsEvenSeries (Φ δ))
    (hh_inv : IsInvolution (h δ))
    (hh_pde : ∀ n, HasDerivWithinAt (fun t ↦ coeff n (h t).toPowerSeries)
      (coeff n (-(Φ δ).subst (X - (h δ).toPowerSeries) *
        (1 - d⁄dX (h δ).toPowerSeries))) S δ)
    (n : ℕ) :
    HasDerivWithinAt (fun t ↦ coeff n (h t * h t).toPowerSeries) 0 S δ := by
  set H' : ℂ⟦X⟧ := -(Φ δ).subst (X - (h δ).toPowerSeries) * (1 - d⁄dX (h δ).toPowerSeries)
  have hsub0 : constantCoeff (X - (h δ).toPowerSeries) = 0 := by
    simp [(h δ).constantCoeff_toPowerSeries]
  have hsub_subst : HasSubst (X - (h δ).toPowerSeries) := HasSubst.of_constantCoeff_zero' hsub0
  have hH'0 : constantCoeff H' = 0 := by
    have hc0 : constantCoeff ((Φ δ).subst (X - (h δ).toPowerSeries)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum_range (Φ δ) hsub0 0]
      simp [coeff_zero_eq_constantCoeff_apply, hΦ0]
    simp [H', hc0]
  have hd := hasDerivWithinAt_coeff_subst
    (fun t ↦ (h t).constantCoeff_toPowerSeries) hH'0 hh_pde hh_pde n
  have hh_sq : (h δ).toPowerSeries.subst (h δ).toPowerSeries = X := by
    rw [← FormalCoordinate.toPowerSeries_mul, ((isInvolution_def (h δ)).mp hh_inv).2,
      FormalCoordinate.toPowerSeries_one]
  have hchain_h :
      (d⁄dX (h δ).toPowerSeries).subst (h δ).toPowerSeries * d⁄dX (h δ).toPowerSeries = 1 := by
    have hdX := congrArg (d⁄dX) hh_sq; rwa [derivative_subst (h δ).hasSubst, derivative_X] at hdX
  have hΦ_comp : PowerSeries.subst (h δ).toPowerSeries ((Φ δ).subst (X - (h δ).toPowerSeries)) =
      (Φ δ).subst (X - (h δ).toPowerSeries) := by
    rw [subst_comp_subst_apply hsub_subst (h δ).hasSubst, subst_sub (h δ).hasSubst,
      subst_X (h δ).hasSubst, hh_sq]
    have hneg_eq : (h δ).toPowerSeries - X = (-X : ℂ⟦X⟧).subst (X - (h δ).toPowerSeries) := by
      rw [← neg_one_smul ℂ (X : ℂ⟦X⟧), subst_smul hsub_subst, subst_X hsub_subst, neg_one_smul]
      ring
    rw [hneg_eq, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (by simp)) hsub_subst,
      (isEvenSeries_def (Φ δ)).mp hΦ_even]
  have hD_zero : H'.subst (h δ).toPowerSeries +
      (d⁄dX (h δ).toPowerSeries).subst (h δ).toPowerSeries * H' = 0 := by
    have hneg_sub :
        PowerSeries.subst (h δ).toPowerSeries (-(Φ δ).subst (X - (h δ).toPowerSeries)) =
          -(PowerSeries.subst (h δ).toPowerSeries ((Φ δ).subst (X - (h δ).toPowerSeries))) := by
      rw [← neg_one_smul ℂ ((Φ δ).subst _), subst_smul (h δ).hasSubst, neg_one_smul]
    simp only [H']
    rw [subst_mul (h δ).hasSubst, hneg_sub, hΦ_comp,
      subst_sub (h δ).hasSubst, PowerSeries.subst_one]
    set A := (Φ δ).subst (X - (h δ).toPowerSeries)
    set B := (d⁄dX (h δ).toPowerSeries).subst (h δ).toPowerSeries
    set C := d⁄dX (h δ).toPowerSeries
    calc -A * (1 - B) + B * (-A * (1 - C)) = A * (-1 + B * C) := by ring
      _ = A * (-1 + 1) := by rw [hchain_h]
      _ = 0 := by ring
  rwa [hD_zero, map_zero] at hd

/-- **Proposition 4.1, existence and uniqueness with `[0, δ₀]`-restricted
hypotheses**: if `φ(δ)` has zero constant term, is even for `δ ∈ Icc 0 δ₀`, and is coefficientwise
continuous on `Icc 0 δ₀`, there is a formal coordinate solution on `Icc 0 δ₀`, unique on
`Icc 0 δ₀`, preserving `oddInversePart`. -/
theorem exists_unique_formalPde (s : ℂ) (v₀ : FormalCoordinate ℂ) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    {φ : ℝ → ℂ⟦X⟧} (hφ0 : ∀ δ ∈ Icc 0 δ₀, constantCoeff (φ δ) = 0)
    (hφ_even : ∀ δ ∈ Icc 0 δ₀, IsEvenSeries (φ δ))
    (hφ_cont : ∀ n, ContinuousOn (fun t ↦ coeff n (φ t)) (Icc 0 δ₀)) :
    ∃ v : ℝ → FormalCoordinate ℂ,
      v 0 = v₀ ∧
      (∀ δ ∈ Icc 0 δ₀, ∀ n,
        HasDerivWithinAt (fun t ↦ coeff n (v t).toPowerSeries)
          (coeff n (s • (φ δ).subst (v δ).toPowerSeries * d⁄dX (v δ).toPowerSeries))
          (Icc 0 δ₀) δ) ∧
      (∀ δ ∈ Icc 0 δ₀, oddInversePart (v δ) = oddInversePart v₀) ∧
      ∀ u : ℝ → FormalCoordinate ℂ, u 0 = v₀ →
        (∀ δ ∈ Icc 0 δ₀, ∀ n,
          HasDerivWithinAt (fun t ↦ coeff n (u t).toPowerSeries)
            (coeff n (s • (φ δ).subst (u δ).toPowerSeries * d⁄dX (u δ).toPowerSeries))
            (Icc 0 δ₀) δ) →
        ∀ δ ∈ Icc 0 δ₀, u δ = v δ := by
  let φExt : ℝ → ℂ⟦X⟧ := fun t ↦ φ (Set.projIcc 0 δ₀ hδ₀ t)
  have hφExt_eq : ∀ δ ∈ Icc 0 δ₀, φExt δ = φ δ := fun δ hδ ↦ by
    simp [φExt, Set.projIcc_of_mem hδ₀ hδ]
  have hφExt0 : ∀ t, constantCoeff (φExt t) = 0 := fun t ↦ hφ0 _ (Set.projIcc 0 δ₀ hδ₀ t).2
  have hφExt_even : ∀ t, IsEvenSeries (φExt t) := fun t ↦ hφ_even _ (Set.projIcc 0 δ₀ hδ₀ t).2
  have hφExt_cont : ∀ n, ContinuousOn (fun t ↦ coeff n (φExt t)) (Icc 0 δ₀) :=
    fun n ↦ (hφ_cont n).congr fun δ hδ ↦ by rw [hφExt_eq δ hδ]
  refine ⟨formalPdeSol s v₀ φExt hφExt0 hφExt_even, formalPdeSol_zero _ _ _ _ _,
    fun δ hδ n ↦ by simpa [hφExt_eq δ hδ] using
      formalPdeSol_hasDerivWithinAt s v₀ hδ₀ hφExt0 hφExt_even hφExt_cont hδ n,
    fun δ _ ↦ oddInversePart_formalPdeSol s v₀ φExt hφExt0 hφExt_even δ,
    fun u hu0 hu_pde δ hδ ↦ formalPdeSol_unique hδ₀ hφExt0 hφExt_even hφExt_cont hu0
      (fun τ hτ n ↦ by simpa [hφExt_eq τ hτ] using hu_pde τ hτ n) δ hδ⟩

end FormalPotentialEvolution

end Papers.arxiv_2608_24624
