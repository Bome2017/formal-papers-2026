module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2608_21579.ArbitraryLower

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Lower Bound for Geometric Ranking Classes

This module formalizes the `Ω(d log n + d k)` query-complexity lower bound for `d`-dimensional
geometric ranking classes (witnessed by the polynomial ranking class `𝒫_{n,d}`) in Noga Alon,
Shay Moran, and Shlomo Moran, *Sorting from Counterexamples* (`arXiv:2608.21579v1`, Section 5.2),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21579.momentCurve`: moment-curve item vectors
  `v_i = ((i + 1), (i + 1)^2, ..., (i + 1)^d) ∈ ℝ^d`.
* `Papers.arxiv_2608_21579.isGeometricRankingClass_polynomialRankingClass`: proof that `𝒫_{n,d}`
  is a `d`-dimensional geometric ranking class.
* `Papers.arxiv_2608_21579.extendPolyPerm`: Lagrange-interpolated lifting of any ranking on
  `Fin d` into `𝒫_{n,d}` for `1 ≤ d ≤ n`.
* `Papers.arxiv_2608_21579.geometric_poly_prefix_lower_bound`: `Ω(d log d + d k)` lower bound
  for `𝒫_{n,d}` (`\eqref{eq:geometric-lower-first}`).
* `Papers.arxiv_2608_21579.geometric_poly_turning_point_lower_bound`: `Ω(d log(n / d))`
  turning-point binary-search lower bound for `𝒫_{n,d}` (`\eqref{eq:geometric-lower-second}`).
* `Papers.arxiv_2608_21579.geometric_rankings_lower_bound`: combined `Ω(d log n + d k)` lower
  bound (`Theorem 5.4` / ).

## Source correspondence

* Section 5.2 (, equations (23)–(24)):
  `main.tex` (lines 2173–2347).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21579

open MeasureTheory Polynomial
open scoped ENNReal RealInnerProductSpace

universe u

/-! ### Moment curve and geometric realizability of `𝒫_{n,d}` -/

/-- Moment-curve representation `v_i = ((i+1)^1, ..., (i+1)^d) ∈ ℝ^d` for `i : Fin n`. -/
noncomputable def momentCurve (n d : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun r : Fin d ↦ ((i : ℝ) + 1) ^ (r.1 + 1))

theorem momentCurve_apply {n d : ℕ} (i : Fin n) (r : Fin d) :
    momentCurve n d i r = ((i : ℝ) + 1) ^ (r.1 + 1) := by rfl

/-- The polynomial ranking class `𝒫_{n,d}` is a `d`-dimensional geometric ranking class. -/
theorem isGeometricRankingClass_polynomialRankingClass (n d : ℕ) :
    IsGeometricRankingClass d (polynomialRankingClass n d) := by
  refine (isGeometricRankingClass_def d _).mpr ⟨momentCurve n d, fun π hπ ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_ind⟩ := mem_polynomialRankingClass_iff.mp hπ
  let w : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun r : Fin d ↦ p.coeff (r.1 + 1))
  refine ⟨w, (isDirectionInduced_def (momentCurve n d) w π).mpr fun i j ↦ ?_⟩
  have heval : ∀ m : Fin n,
      p.eval ((m : ℝ) + 1) = p.coeff 0 + ⟪momentCurve n d m, w⟫ := fun m ↦ by
    have hlt : p.natDegree < d + 1 := Nat.lt_succ_of_le hp_deg
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    congr 1
    rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change p.coeff (r.1 + 1) * ((m : ℝ) + 1) ^ (r.1 + 1) =
      @inner ℝ ℝ _ (momentCurve n d m r) (w r)
    simp only [RCLike.inner_apply, momentCurve_apply]
    change p.coeff (r.1 + 1) * ((m : ℝ) + 1) ^ (r.1 + 1) =
      p.coeff (r.1 + 1) * ((m : ℝ) + 1) ^ (r.1 + 1)
    rfl
  rw [(isPolynomialInduced_def p π).mp hp_ind i j, heval i, heval j, add_lt_add_iff_left]

/-! ### Part 1: Lifting arbitrary `d`-item rankings into `𝒫_{n,d}` (`Ω(d log d + d k)`) -/

/-- Embed `Fin d` into `Fin n` as the first `d` items when `d ≤ n`. -/
def embedPrefix {d n : ℕ} (hdn : d ≤ n) : Fin d ↪ Fin n :=
  ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hdn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

@[simp]
theorem val_embedPrefix {d n : ℕ} (hdn : d ≤ n) (i : Fin d) :
    (embedPrefix hdn i).1 = i.1 := by rfl

/-- Extend a ranking `τ` on `Fin d` to a ranking on `Fin n` placing `{0, ..., d - 1}` in the
order `τ` followed by `d, d + 1, ..., n - 1` in increasing order. -/
def extendPolyPerm {d n : ℕ} (hdn : d ≤ n) (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin n) where
  toFun i := if h : i.1 < d then embedPrefix hdn (τ ⟨i.1, h⟩) else i
  invFun i := if h : i.1 < d then embedPrefix hdn (τ.symm ⟨i.1, h⟩) else i
  left_inv i := by
    dsimp
    by_cases h : i.1 < d
    · have h1 : (embedPrefix hdn (τ ⟨i.1, h⟩)).1 < d := (τ ⟨i.1, h⟩).2
      simp only [h, h1, ↓reduceDIte]
      apply Fin.ext
      change (τ.symm (τ ⟨i.1, h⟩)).1 = i.1
      rw [Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    dsimp
    by_cases h : i.1 < d
    · have h1 : (embedPrefix hdn (τ.symm ⟨i.1, h⟩)).1 < d := (τ.symm ⟨i.1, h⟩).2
      simp only [h, h1, ↓reduceDIte]
      apply Fin.ext
      change (τ (τ.symm ⟨i.1, h⟩)).1 = i.1
      rw [Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

theorem precedes_extendPolyPerm_embedPrefix {d n : ℕ} (hdn : d ≤ n)
    (τ : Equiv.Perm (Fin d)) (i j : Fin d) :
    Precedes (extendPolyPerm hdn τ) (embedPrefix hdn i) (embedPrefix hdn j) ↔ Precedes τ i j := by
  have hsymm : ∀ r : Fin d, (extendPolyPerm hdn τ).symm (embedPrefix hdn r) =
      embedPrefix hdn (τ.symm r) := fun r ↦ by
    change (if h : (embedPrefix hdn r).1 < d then
      embedPrefix hdn (τ.symm ⟨(embedPrefix hdn r).1, h⟩)
      else embedPrefix hdn r) = embedPrefix hdn (τ.symm r)
    have hr : (embedPrefix hdn r).1 < d := r.2
    simp only [hr, ↓reduceDIte]
    exact congrArg (fun x ↦ embedPrefix hdn (τ.symm x)) (Fin.ext rfl)
  simp only [precedes_iff, hsymm]
  exact Fin.lt_def

private lemma prod_add_one_le_prod {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 1 ≤ a i) (hab : ∀ i ∈ s, a i + 1 ≤ b i) :
    (∏ i ∈ s, a i) + 1 ≤ ∏ i ∈ s, b i := by
  classical
  obtain ⟨r₀, hr₀⟩ := hne
  have ha0 : ∀ i ∈ s.erase r₀, 0 ≤ a i := fun i hi ↦
    le_trans zero_le_one (ha i (Finset.mem_of_mem_erase hi))
  have hb0 : ∀ i ∈ s.erase r₀, a i ≤ b i := fun i hi ↦
    le_trans (le_add_of_nonneg_right zero_le_one) (hab i (Finset.mem_of_mem_erase hi))
  have hprod_ge : (∏ i ∈ s.erase r₀, a i) ≤ ∏ i ∈ s.erase r₀, b i :=
    Finset.prod_le_prod₀ ha0 hb0
  have hprod_one : 1 ≤ ∏ i ∈ s.erase r₀, a i :=
    Finset.one_le_prod₀ fun i hi ↦ ha i (Finset.mem_of_mem_erase hi)
  have hb_r₀ : a r₀ + 1 ≤ b r₀ := hab r₀ hr₀
  have hleft : ∏ i ∈ s, a i = a r₀ * ∏ i ∈ s.erase r₀, a i :=
    (Finset.mul_prod_erase s a hr₀).symm
  have hright : ∏ i ∈ s, b i = b r₀ * ∏ i ∈ s.erase r₀, b i :=
    (Finset.mul_prod_erase s b hr₀).symm
  rw [hleft, hright]
  have h1 : (a r₀ + 1) * ∏ i ∈ s.erase r₀, a i ≤ b r₀ * ∏ i ∈ s.erase r₀, b i :=
    mul_le_mul hb_r₀ hprod_ge (Finset.prod_nonneg ha0) (by linarith [ha r₀ hr₀])
  linarith

/-- For `1 ≤ d ≤ n`, every extended permutation `extendPolyPerm hdn τ` belongs to `𝒫_{n,d}`. -/
theorem extendPolyPerm_mem_polynomialRankingClass {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : Equiv.Perm (Fin d)) : extendPolyPerm hdn τ ∈ polynomialRankingClass n d := by
  classical
  let nodes : Fin d → ℝ := fun i ↦ (i : ℝ) + 1
  let vals : Fin d → ℝ := fun i ↦ ((τ.symm i : Fin d) : ℝ)
  have hinj : Set.InjOn nodes (Finset.univ : Finset (Fin d)) := fun i _ j _ hij ↦ by
    apply Fin.ext
    have hij' : (i : ℝ) = (j : ℝ) := by linarith
    exact Nat.cast_injective hij'
  let p₀ : ℝ[X] := Lagrange.interpolate Finset.univ nodes vals
  let q : ℝ[X] := ∏ r : Fin d, (X - C ((r : ℝ) + 1))
  let B : ℝ := (d : ℝ) + 1 + ∑ j : Fin n, |p₀.eval ((j : ℝ) + 1)|
  let ε : ℝ := 2 * B + 1
  let p : ℝ[X] := p₀ + C ε * q
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ j : Fin n, |p₀.eval ((j : ℝ) + 1)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have hp₀_deg : p₀.natDegree ≤ d := by
    have hlt := Lagrange.degree_interpolate_lt vals hinj
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    exact Polynomial.natDegree_le_iff_degree_le.mpr hlt.le
  have hq_deg : q.natDegree ≤ d := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hp_deg : p.natDegree ≤ d :=
    (Polynomial.natDegree_add_le p₀ (C ε * q)).trans
      (max_le hp₀_deg ((Polynomial.natDegree_C_mul_le ε q).trans hq_deg))
  have hq_zero : ∀ i : Fin d, q.eval ((i : ℝ) + 1) = 0 := fun i ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hq_ge_one : ∀ j : Fin n, d ≤ j.1 → 1 ≤ q.eval ((j : ℝ) + 1) := fun j hj ↦ by
    rw [Polynomial.eval_prod]
    refine Finset.one_le_prod₀ fun r _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : (r.1 + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast r.2
    have h2 : (d : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hq_step : ∀ j₁ j₂ : Fin n, d ≤ j₁.1 → j₁.1 < j₂.1 →
      q.eval ((j₁ : ℝ) + 1) + 1 ≤ q.eval ((j₂ : ℝ) + 1) := fun j₁ j₂ hj₁ hj12 ↦ by
    dsimp only [q]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine prod_add_one_le_prod Finset.univ hne (fun r _ ↦ ?_) (fun r _ ↦ ?_)
    · have h1 : (r.1 + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast r.2
      have h2 : (d : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj₁
      linarith
    · have h12 : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hj12
      linarith
  have hp₀_bd : ∀ j : Fin n, |p₀.eval ((j : ℝ) + 1)| < B := fun j ↦ by
    have hle : |p₀.eval ((j : ℝ) + 1)| ≤ ∑ m : Fin n, |p₀.eval ((m : ℝ) + 1)| :=
      Finset.single_le_sum (f := fun m : Fin n ↦ |p₀.eval ((m : ℝ) + 1)|)
        (fun m _ ↦ abs_nonneg _) (Finset.mem_univ j)
    dsimp [B]
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    linarith
  have heval_lt : ∀ i : Fin d, p.eval ((embedPrefix hdn i : ℝ) + 1) = (τ.symm i : ℝ) :=
    fun i ↦ by
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, val_embedPrefix,
        hq_zero i, mul_zero, add_zero]
      exact Lagrange.eval_interpolate_at_node vals hinj (Finset.mem_univ i)
  have heval_tail : ∀ j : Fin n, d ≤ j.1 → B + 1 ≤ p.eval ((j : ℝ) + 1) := fun j hj ↦ by
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have h1 : -B < p₀.eval ((j : ℝ) + 1) := (abs_lt.mp (hp₀_bd j)).1
    have h2 : (1 : ℝ) ≤ q.eval ((j : ℝ) + 1) := hq_ge_one j hj
    have h3 : ε ≤ ε * q.eval ((j : ℝ) + 1) := le_mul_of_one_le_right (by dsimp [ε]; linarith) h2
    dsimp [ε] at h3
    linarith
  have heval_tail_lt : ∀ j₁ j₂ : Fin n, d ≤ j₁.1 → j₁.1 < j₂.1 →
      p.eval ((j₁ : ℝ) + 1) < p.eval ((j₂ : ℝ) + 1) := fun j₁ j₂ hj₁ hj12 ↦ by
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have h1 : p₀.eval ((j₁ : ℝ) + 1) < B := (abs_lt.mp (hp₀_bd j₁)).2
    have h2 : -B < p₀.eval ((j₂ : ℝ) + 1) := (abs_lt.mp (hp₀_bd j₂)).1
    have hq := hq_step j₁ j₂ hj₁ hj12
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    nlinarith
  refine mem_polynomialRankingClass_iff.mpr
    ⟨p, hp_deg, (isPolynomialInduced_def p _).mpr fun i j ↦ ?_⟩
  have hsymm_lt : ∀ m : Fin n, (hm : m.1 < d) →
      ((extendPolyPerm hdn τ).symm m).1 = (τ.symm ⟨m.1, hm⟩).1 := fun m hm ↦ by
    change (if h : m.1 < d then embedPrefix hdn (τ.symm ⟨m.1, h⟩) else m).1 = _
    simp [hm]
  have hsymm_ge : ∀ m : Fin n, ¬ m.1 < d → (extendPolyPerm hdn τ).symm m = m := fun m hm ↦ by
    change (if h : m.1 < d then embedPrefix hdn (τ.symm ⟨m.1, h⟩) else m) = m
    simp [hm]
  have heval_lt' : ∀ m : Fin n, (hm : m.1 < d) →
      p.eval ((m : ℝ) + 1) = ((τ.symm ⟨m.1, hm⟩ : Fin d) : ℝ) := fun m hm ↦ by
    have hm_eq : embedPrefix hdn ⟨m.1, hm⟩ = m := Fin.ext rfl
    simpa [hm_eq] using heval_lt ⟨m.1, hm⟩
  by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
  · simp only [precedes_iff, Fin.lt_def, hsymm_lt i hi, hsymm_lt j hj,
      heval_lt' i hi, heval_lt' j hj]
    exact Nat.cast_lt.symm
  · have hj_ge : d ≤ j.1 := Nat.le_of_not_lt hj
    have hprec : Precedes (extendPolyPerm hdn τ) i j := by
      rw [precedes_iff, Fin.lt_def, hsymm_lt i hi, hsymm_ge j hj]
      exact lt_of_lt_of_le (τ.symm ⟨i.1, hi⟩).2 hj_ge
    have hp_lt : p.eval ((i : ℝ) + 1) < p.eval ((j : ℝ) + 1) := by
      rw [heval_lt' i hi]
      have hid : ((τ.symm ⟨i.1, hi⟩ : Fin d) : ℝ) < (d : ℝ) := by
        exact_mod_cast (τ.symm ⟨i.1, hi⟩).2
      have hB_ge : (d : ℝ) < B := by
        have : 0 ≤ ∑ m : Fin n, |p₀.eval ((m : ℝ) + 1)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp [B]; linarith
      linarith [heval_tail j hj_ge]
    exact iff_of_true hprec hp_lt
  · have hi_ge : d ≤ i.1 := Nat.le_of_not_lt hi
    have hnot_prec : ¬ Precedes (extendPolyPerm hdn τ) i j := by
      rw [precedes_iff, Fin.lt_def, hsymm_ge i hi, hsymm_lt j hj, not_lt]
      exact le_trans (τ.symm ⟨j.1, hj⟩).2.le hi_ge
    have hnot_lt : ¬ p.eval ((i : ℝ) + 1) < p.eval ((j : ℝ) + 1) := by
      rw [heval_lt' j hj, not_lt]
      have hjd : ((τ.symm ⟨j.1, hj⟩ : Fin d) : ℝ) < (d : ℝ) := by
        exact_mod_cast (τ.symm ⟨j.1, hj⟩).2
      have hB_ge : (d : ℝ) < B := by
        have : 0 ≤ ∑ m : Fin n, |p₀.eval ((m : ℝ) + 1)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp [B]; linarith
      linarith [heval_tail i hi_ge]
    exact iff_of_false hnot_prec hnot_lt
  · have hi_ge : d ≤ i.1 := Nat.le_of_not_lt hi
    have hj_ge : d ≤ j.1 := Nat.le_of_not_lt hj
    rw [precedes_iff, Fin.lt_def, hsymm_ge i hi, hsymm_ge j hj]
    constructor
    · intro hij
      exact heval_tail_lt i j hi_ge hij
    · intro hp_lt
      rcases lt_trichotomy i.1 j.1 with hij | hij | hji
      · exact hij
      · have hij' : i = j := Fin.ext hij
        subst hij'
        exact (lt_irrefl _ hp_lt).elim
      · exfalso
        exact lt_asymm hp_lt (heval_tail_lt j i hj_ge hji)

/-- `Ω(d log d + d k)` lower bound for `𝒫_{n,d}` (`\eqref{eq:geometric-lower-first}`) when
`2 ≤ d ≤ n`. -/
theorem geometric_poly_prefix_lower_bound {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → DetLearner n} (hL : IsMeasurableLearner L) :
    ENNReal.ofReal ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ)) ≤
      worstCaseExpectedQueries (polynomialRankingClass n d) k μ L ∧
    ENNReal.ofReal (((d : ℝ) + 1) * ((k : ℝ) + 1) / 2) ≤
      worstCaseExpectedQueries (polynomialRankingClass n d) k μ L := by
  constructor
  · obtain ⟨a, ha_le, hbound⟩ := arbitrary_sorting_lower_bound_pow_bound hd
    let m := 2 ^ a
    let ι₀ : Fin m ↪ Fin d :=
      ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 ha_le⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    let extD : Equiv.Perm (Fin m) → Equiv.Perm (Fin d) := fun τ ↦
      { toFun := fun i ↦ if h : i.1 < m then ι₀ (τ ⟨i.1, h⟩) else i
        invFun := fun i ↦ if h : i.1 < m then ι₀ (τ.symm ⟨i.1, h⟩) else i
        left_inv := fun i ↦ by
          dsimp
          by_cases h : i.1 < m
          · have h1 : (ι₀ (τ ⟨i.1, h⟩)).1 < m := (τ ⟨i.1, h⟩).2
            simp only [h, h1, ↓reduceDIte]
            apply Fin.ext
            change (ι₀ (τ.symm (τ ⟨i.1, h⟩))).1 = i.1
            rw [Equiv.symm_apply_apply]
            rfl
          · simp only [h, ↓reduceDIte]
        right_inv := fun i ↦ by
          dsimp
          by_cases h : i.1 < m
          · have h1 : (ι₀ (τ.symm ⟨i.1, h⟩)).1 < m := (τ.symm ⟨i.1, h⟩).2
            simp only [h, h1, ↓reduceDIte]
            apply Fin.ext
            change (ι₀ (τ (τ.symm ⟨i.1, h⟩))).1 = i.1
            rw [Equiv.apply_symm_apply]
            rfl
          · simp only [h, ↓reduceDIte] }
    have hextD : ∀ (τ : Equiv.Perm (Fin m)) (i j : Fin m),
        Precedes (extD τ) (ι₀ i) (ι₀ j) ↔ Precedes τ i j := fun τ i j ↦ by
      have hsymm : ∀ r : Fin m, (extD τ).symm (ι₀ r) = ι₀ (τ.symm r) := fun r ↦ by
        change (if h : (ι₀ r).1 < m then ι₀ (τ.symm ⟨(ι₀ r).1, h⟩) else ι₀ r) = ι₀ (τ.symm r)
        have hr : (ι₀ r).1 < m := r.2
        simp only [hr, ↓reduceDIte]
        exact congrArg (fun x ↦ ι₀ (τ.symm x)) (Fin.ext rfl)
      simp only [precedes_iff, hsymm]
      exact Fin.lt_def
    let ι : Fin m ↪ Fin n := ι₀.trans (embedPrefix hdn)
    let f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n) := fun τ ↦ extendPolyPerm hdn (extD τ)
    have hf : ∀ (τ : Equiv.Perm (Fin m)) (i j : Fin m),
        Precedes (f τ) (ι i) (ι j) ↔ Precedes τ i j := fun τ i j ↦ by
      dsimp only [f, ι, Function.Embedding.trans_apply]
      exact (precedes_extendPolyPerm_embedPrefix hdn (extD τ) (ι₀ i) (ι₀ j)).trans
        (hextD τ i j)
    let T : CompTree n := (mergeSortCompTree a).map ι f
    have hT_cons : T.IsConsistent :=
      CompTree.isConsistent_map hf (isConsistent_mergeSortCompTree a)
    have hT_all : T.AllLeaves (· ∈ polynomialRankingClass n d) :=
      CompTree.allLeaves_map_of (by
        have htrue : ∀ S : CompTree m, S.AllLeaves (fun _ ↦ True) := fun S ↦ by
          induction S with
          | leaf _ => rw [CompTree.allLeaves_leaf]; trivial
          | node _ _ _ _ _ ihl ihr => rw [CompTree.allLeaves_node]; exact ⟨ihl, ihr⟩
        exact (htrue (mergeSortCompTree a)).mono fun τ _ ↦
          extendPolyPerm_mem_polynomialRankingClass (by omega) hdn _)
    obtain ⟨target, ht, O, hO, hq⟩ :=
      CompTree.exists_target_expectedQueryCount_ge hT_cons hT_all k μ hL
    refine (ENNReal.ofReal_le_ofReal ?_).trans (hq.trans (le_worstCaseExpectedQueries ht hO))
    have hmin : (((a * 2 ^ a) / 2 : ℕ) : ℝ) ≤ (T.minDepth : ℝ) := by
      exact_mod_cast (CompTree.minDepth_map ι f (mergeSortCompTree a)).symm ▸
        minDepth_mergeSortCompTree a
    linarith
  · obtain ⟨target, ht, O, hO, hq⟩ := condorcet_subset_lower_bound hd (embedPrefix hdn)
      (fun r ↦ extendPolyPerm hdn (cyclePerm d hd r))
      (fun r ↦ extendPolyPerm_mem_polynomialRankingClass (by omega) hdn _)
      (fun r s hrs ↦ (precedes_extendPolyPerm_embedPrefix hdn (cyclePerm d hd r) s
        (nextMod d hd s)).mpr (precedes_cyclePerm hd hrs))
      k μ hL
    exact hq.trans (le_worstCaseExpectedQueries ht hO)

/-! ### Part 2: Turning-point binary search (`Ω(d log(n / d))`) -/

/-- Formal antiderivative `∑ k ≤ deg q, (q.coeff k / (k + 1)) X^{k+1}` of `q : ℝ[X]`. -/
noncomputable def polyAntideriv (q : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)

theorem derivative_polyAntideriv (q : ℝ[X]) : derivative (polyAntideriv q) = q := by
  rw [polyAntideriv, map_sum]
  have hterm : ∀ k : ℕ,
      derivative (C (q.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)) = C (q.coeff k) * X ^ k :=
    fun k ↦ by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow_succ, ← mul_assoc, ← map_mul]
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hk]
  simp_rw [hterm]
  exact q.as_sum_range_C_mul_X_pow.symm

theorem natDegree_polyAntideriv_le (q : ℝ[X]) : (polyAntideriv q).natDegree ≤ q.natDegree + 1 := by
  rw [polyAntideriv]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk_lt : k < q.natDegree + 1 := Finset.mem_range.mp hk
  have h1 := Polynomial.natDegree_C_mul_le (q.coeff k / ((k : ℝ) + 1)) (X ^ (k + 1))
  have h2 : (X ^ (k + 1) : ℝ[X]).natDegree ≤ k + 1 := Polynomial.natDegree_X_pow_le (k + 1)
  dsimp only [Function.comp_def]
  omega

private lemma polyAntideriv_lt_of_pos_on_Icc {q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < q.eval x) :
    (polyAntideriv q).eval a < (polyAntideriv q).eval b := by
  let p := polyAntideriv q
  have hder : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t ↦ p.eval t) (q.eval x) x := fun x _ ↦ by
    simpa [p, derivative_polyAntideriv] using p.hasDerivAt x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ p.eval t) (fun t ↦ q.eval t) hab
    p.continuous.continuousOn hder
  have hqc : 0 < q.eval c := hpos c ⟨hc.1.le, hc.2.le⟩
  rw [hslope, lt_div_iff₀ (sub_pos.mpr hab), zero_mul, sub_pos] at hqc
  exact hqc

private lemma polyAntideriv_gt_of_neg_on_Icc {q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hneg : ∀ x ∈ Set.Icc a b, q.eval x < 0) :
    (polyAntideriv q).eval b < (polyAntideriv q).eval a := by
  let p := polyAntideriv q
  have hder : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t ↦ p.eval t) (q.eval x) x := fun x _ ↦ by
    simpa [p, derivative_polyAntideriv] using p.hasDerivAt x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ p.eval t) (fun t ↦ q.eval t) hab
    p.continuous.continuousOn hder
  have hqc : q.eval c < 0 := hneg c ⟨hc.1.le, hc.2.le⟩
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hab), zero_mul, sub_neg] at hqc
  exact hqc

private lemma exists_tieBroken_polyPerm {n d : ℕ} (hd : 2 ≤ d) (p₀ : ℝ[X])
    (hp₀ : p₀.natDegree ≤ d) :
    ∃ π ∈ polynomialRankingClass n d,
      ∀ i j : Fin n, p₀.eval ((i : ℝ) + 1) < p₀.eval ((j : ℝ) + 1) → Precedes π i j := by
  classical
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun uv ↦ p₀.eval ((uv.1 : ℝ) + 1) < p₀.eval ((uv.2 : ℝ) + 1)
  let δ : ℝ := if hE : E.Nonempty then
      ((E.image fun uv ↦ p₀.eval ((uv.2 : ℝ) + 1) - p₀.eval ((uv.1 : ℝ) + 1)).min'
        (Finset.image_nonempty.mpr hE)) / ((n : ℝ) + 1)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hE
    · refine div_pos ?_ (by positivity)
      have hmem := Finset.min'_mem
        (E.image fun uv ↦ p₀.eval ((uv.2 : ℝ) + 1) - p₀.eval ((uv.1 : ℝ) + 1))
        (Finset.image_nonempty.mpr hE)
      obtain ⟨uv, huv, heq⟩ := Finset.mem_image.mp hmem
      rw [← heq]
      exact sub_pos.mpr (Finset.mem_filter.mp huv).2
    · exact zero_lt_one
  let badSlopes : Set ℝ :=
    ⋃ uv ∈ (Finset.univ.filter fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2),
      {(p₀.eval ((uv.2 : ℝ) + 1) - p₀.eval ((uv.1 : ℝ) + 1)) /
        (((uv.1 : ℝ) + 1) - ((uv.2 : ℝ) + 1))}
  have hbad_fin : badSlopes.Finite :=
    Finset.finite_toSet _ |>.biUnion fun _ _ ↦ Set.finite_singleton _
  have hinf : (Set.Ioo (0 : ℝ) δ \ badSlopes).Infinite :=
    (Set.Ioo_infinite hδ_pos).sdiff hbad_fin
  obtain ⟨ε, hε_Ioo, hε_nbad⟩ := hinf.nonempty
  let p : ℝ[X] := p₀ + C ε * X
  have hp_deg : p.natDegree ≤ d := by
    refine (Polynomial.natDegree_add_le p₀ (C ε * X)).trans (max_le hp₀ ?_)
    exact (Polynomial.natDegree_C_mul_le ε X).trans (Polynomial.natDegree_X_le.trans (by omega))
  have hinj : Function.Injective (fun i : Fin n ↦ p.eval ((i : ℝ) + 1)) := by
    intro i j hij
    by_contra hne
    apply hε_nbad
    simp only [badSlopes, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_singleton_iff, Prod.exists]
    refine ⟨i, j, hne, ?_⟩
    have hij' : p₀.eval ((i : ℝ) + 1) + ε * ((i : ℝ) + 1) =
        p₀.eval ((j : ℝ) + 1) + ε * ((j : ℝ) + 1) := by
      simpa [p] using hij
    have hdiff_ne : ((i : ℝ) + 1) - ((j : ℝ) + 1) ≠ 0 := by
      intro h0
      apply hne
      apply Fin.ext
      exact Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ))
    have heq : ε * (((i : ℝ) + 1) - ((j : ℝ) + 1)) =
        p₀.eval ((j : ℝ) + 1) - p₀.eval ((i : ℝ) + 1) := by linarith
    exact eq_div_of_mul_eq hdiff_ne heq
  let π : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n ↦ p.eval ((i : ℝ) + 1))
  have hp_ind : IsPolynomialInduced p π := by
    rw [isPolynomialInduced_def]
    intro i j
    have hmono := Tuple.monotone_sort (fun r : Fin n ↦ p.eval ((r : ℝ) + 1))
    constructor
    · intro hij
      have hle : p.eval ((i : ℝ) + 1) ≤ p.eval ((j : ℝ) + 1) := by
        simpa [π] using hmono (le_of_lt (precedes_iff.mp hij))
      exact lt_of_le_of_ne hle (hinj.ne (ne_of_precedes hij))
    · intro hlt
      by_contra hnot
      have hle_perm : π.symm j ≤ π.symm i := not_lt.mp (precedes_iff.not.mp hnot)
      have hle_val : p.eval ((j : ℝ) + 1) ≤ p.eval ((i : ℝ) + 1) := by
        simpa [π] using hmono hle_perm
      linarith
  refine ⟨π, mem_polynomialRankingClass_iff.mpr ⟨p, hp_deg, hp_ind⟩, fun i j hij ↦ ?_⟩
  rw [(isPolynomialInduced_def p π).mp hp_ind i j]
  have hE : (i, j) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hδ_eq : δ = ((E.image fun uv ↦ p₀.eval ((uv.2 : ℝ) + 1) - p₀.eval ((uv.1 : ℝ) + 1)).min'
      (Finset.image_nonempty.mpr ⟨(i, j), hE⟩)) / ((n : ℝ) + 1) := by
    have hE_ne : E.Nonempty := ⟨(i, j), hE⟩
    dsimp only [δ]
    simp only [hE_ne, ↓reduceDIte]
  have hgap_ge : δ * ((n : ℝ) + 1) ≤ p₀.eval ((j : ℝ) + 1) - p₀.eval ((i : ℝ) + 1) := by
    rw [hδ_eq, div_mul_cancel₀ _ (by positivity)]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hE)
  have hi_lt : (i : ℝ) < (n : ℝ) := by exact_mod_cast i.2
  have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast j.2
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hlin_bd : |ε * (((i : ℝ) + 1) - ((j : ℝ) + 1))| < δ * ((n : ℝ) + 1) := by
    rw [abs_mul, abs_of_pos hε_Ioo.1]
    have hdiff_bd : |((i : ℝ) + 1) - ((j : ℝ) + 1)| ≤ (n : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hn_lt : (n : ℝ) < (n : ℝ) + 1 := lt_add_one (n : ℝ)
    calc ε * |((i : ℝ) + 1) - ((j : ℝ) + 1)|
      _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hdiff_bd hε_Ioo.1.le
      _ < δ * ((n : ℝ) + 1) :=
          mul_lt_mul' hε_Ioo.2.le hn_lt (Nat.cast_nonneg n) hδ_pos
  have hpos_lt := (abs_lt.mp hlin_bd).2
  have hdist : ε * (((i : ℝ) + 1) - ((j : ℝ) + 1)) = ε * ((i : ℝ) + 1) - ε * ((j : ℝ) + 1) := by
    ring
  rw [hdist] at hpos_lt
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  linarith

private noncomputable def tpRoot (M : ℕ) (r s : ℕ) : ℝ :=
  ((2 * M * r + 2 * s + 1 : ℕ) : ℝ) + (1 / 2 : ℝ)

private def tpLeftItem (M n : ℕ) (hm : 1 ≤ n) (r q : ℕ) : Fin n :=
  if h : 2 * M * r + 2 * q + 1 < n then ⟨2 * M * r + 2 * q + 1, h⟩ else ⟨0, hm⟩

private def tpRightItem (M n : ℕ) (hm : 1 ≤ n) (r q : ℕ) : Fin n :=
  if h : 2 * M * r + 2 * q + 2 < n then ⟨2 * M * r + 2 * q + 2, h⟩ else ⟨0, hm⟩

private lemma tpItem_ne {M n : ℕ} (hm : 1 ≤ n) (r q : ℕ)
    (hbound : 2 * M * r + 2 * q + 2 < n) :
    tpLeftItem M n hm r q ≠ tpRightItem M n hm r q := by
  intro h
  have h1 : 2 * M * r + 2 * q + 1 < n := by omega
  have hv := congrArg Fin.val h
  simp only [tpLeftItem, tpRightItem, h1, hbound, ↓reduceDIte] at hv
  omega

private noncomputable def tpDerivPoly {m M : ℕ} (sVec : Fin m → Fin M) : ℝ[X] :=
  ∏ ℓ : Fin m, (X - C (tpRoot M ℓ.1 (sVec ℓ).1))

private lemma natDegree_tpDerivPoly {m M : ℕ} (sVec : Fin m → Fin M) :
    (tpDerivPoly sVec).natDegree ≤ m := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simp

private def tpRealizedAt (n m M : ℕ) (hn : 1 ≤ n) (r : Fin m) (s : Fin M)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ q : ℕ, q + 1 < M → 2 * M * r.1 + 2 * q + 2 < n →
    if Even (m - 1 - r.1) then
      (s.1 ≤ q → Precedes π (tpLeftItem M n hn r.1 q) (tpRightItem M n hn r.1 q)) ∧
      (q + 1 ≤ s.1 → Precedes π (tpRightItem M n hn r.1 q) (tpLeftItem M n hn r.1 q))
    else
      (s.1 ≤ q → Precedes π (tpRightItem M n hn r.1 q) (tpLeftItem M n hn r.1 q)) ∧
      (q + 1 ≤ s.1 → Precedes π (tpLeftItem M n hn r.1 q) (tpRightItem M n hn r.1 q))

private lemma prod_sign_of_filter_neg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hne0 : ∀ i ∈ s, f i ≠ 0) :
    let k := (s.filter fun i ↦ f i < 0).card
    (Even k → 0 < ∏ i ∈ s, f i) ∧ (Odd k → ∏ i ∈ s, f i < 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ih' := ih fun i hi ↦ hne0 i (Finset.mem_insert_of_mem hi)
    have hfa_ne := hne0 a (Finset.mem_insert_self a s)
    dsimp only at ih' ⊢
    rw [Finset.prod_insert ha]
    by_cases hfa : f a < 0
    · have hk : ((insert a s).filter fun i ↦ f i < 0).card =
          (s.filter fun i ↦ f i < 0).card + 1 := by
        rw [Finset.filter_insert]
        simp only [hfa, ↓reduceIte]
        rw [Finset.card_insert_of_notMem]
        simp [ha]
      rw [hk]
      constructor
      · intro hev
        have hodd : Odd (s.filter fun i ↦ f i < 0).card :=
          Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
        exact mul_pos_of_neg_of_neg hfa (ih'.2 hodd)
      · intro hodd
        have hev : Even (s.filter fun i ↦ f i < 0).card :=
          Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        exact mul_neg_of_neg_of_pos hfa (ih'.1 hev)
    · have hk : ((insert a s).filter fun i ↦ f i < 0).card =
          (s.filter fun i ↦ f i < 0).card := by
        rw [Finset.filter_insert]
        simp only [hfa, ↓reduceIte]
      have hfa_pos : 0 < f a := lt_of_le_of_ne (not_lt.mp hfa) hfa_ne.symm
      rw [hk]
      constructor
      · intro hev; exact mul_pos hfa_pos (ih'.1 hev)
      · intro hodd; exact mul_neg_of_pos_of_neg hfa_pos (ih'.2 hodd)

private lemma exists_tpLeafPerm {n d m M : ℕ} (hd : 2 ≤ d) (hm_eq : m = d - 1)
    (hn : 1 ≤ n) (sVec : Fin m → Fin M) :
    ∃ π ∈ polynomialRankingClass n d, ∀ r : Fin m, tpRealizedAt n m M hn r (sVec r) π := by
  let q := tpDerivPoly sVec
  let p₀ := polyAntideriv q
  have hp₀_deg : p₀.natDegree ≤ d := by
    have h1 := natDegree_polyAntideriv_le q
    have h2 := natDegree_tpDerivPoly sVec
    dsimp only [p₀, q] at h1 h2 ⊢
    omega
  obtain ⟨π, hπ_mem, hπ_pres⟩ := exists_tieBroken_polyPerm hd p₀ hp₀_deg
  refine ⟨π, hπ_mem, fun r qIdx hq hb ↦ ?_⟩
  have h1L : 2 * M * r.1 + 2 * qIdx + 1 < n := by omega
  let xL : ℝ := ((tpLeftItem M n hn r.1 qIdx : Fin n) : ℝ) + 1
  let xR : ℝ := ((tpRightItem M n hn r.1 qIdx : Fin n) : ℝ) + 1
  have hxL_eq : xL = (2 * M * r.1 + 2 * qIdx + 2 : ℕ) := by
    simp only [xL, tpLeftItem, h1L, ↓reduceDIte]
    push_cast; ring
  have hxR_eq : xR = (2 * M * r.1 + 2 * qIdx + 3 : ℕ) := by
    simp only [xR, tpRightItem, hb, ↓reduceDIte]
    push_cast; ring
  have hxLR : xL < xR := by rw [hxL_eq, hxR_eq]; norm_cast; omega
  have hfac_pos_left : ∀ ℓ : Fin m, ℓ.1 < r.1 → ∀ x ∈ Set.Icc xL xR,
      0 < x - tpRoot M ℓ.1 (sVec ℓ).1 := fun ℓ hℓ x hx ↦ by
    have hs : (sVec ℓ).1 + 1 ≤ M := (sVec ℓ).2
    have hℓr : ℓ.1 + 1 ≤ r.1 := hℓ
    have hrt : tpRoot M ℓ.1 (sVec ℓ).1 < xL := by
      rw [tpRoot, hxL_eq]
      have : 2 * M * ℓ.1 + 2 * (sVec ℓ).1 + 1 < 2 * M * r.1 + 2 * qIdx + 2 := by
        nlinarith [show M * (ℓ.1 + 1) ≤ M * r.1 from Nat.mul_le_mul_left M hℓr]
      have hcast : ((2 * M * ℓ.1 + 2 * (sVec ℓ).1 + 1 : ℕ) : ℝ) + 1 ≤
          ((2 * M * r.1 + 2 * qIdx + 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    linarith [hx.1]
  have hfac_neg_right : ∀ ℓ : Fin m, r.1 < ℓ.1 → ∀ x ∈ Set.Icc xL xR,
      x - tpRoot M ℓ.1 (sVec ℓ).1 < 0 := fun ℓ hℓ x hx ↦ by
    have hqM : qIdx + 2 ≤ M := by omega
    have hrℓ : r.1 + 1 ≤ ℓ.1 := hℓ
    have hrt : xR < tpRoot M ℓ.1 (sVec ℓ).1 := by
      rw [tpRoot, hxR_eq]
      have hle : 2 * M * r.1 + 2 * qIdx + 3 ≤ 2 * M * ℓ.1 + 2 * (sVec ℓ).1 + 1 := by
        have hM1 : 2 * M * r.1 + 2 * M ≤ 2 * M * ℓ.1 := by
          nlinarith [show M * (r.1 + 1) ≤ M * ℓ.1 from Nat.mul_le_mul_left M hrℓ]
        omega
      have hcast : ((2 * M * r.1 + 2 * qIdx + 3 : ℕ) : ℝ) ≤
          ((2 * M * ℓ.1 + 2 * (sVec ℓ).1 + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    linarith [hx.2]
  have hne0_of : ∀ x ∈ Set.Icc xL xR, ∀ (hr_ne : x - tpRoot M r.1 (sVec r).1 ≠ 0),
      ∀ ℓ ∈ (Finset.univ : Finset (Fin m)), x - tpRoot M ℓ.1 (sVec ℓ).1 ≠ 0 :=
    fun x hx hr_ne ℓ _ ↦ by
      rcases lt_trichotomy ℓ.1 r.1 with hlt | heq | hgt
      · exact (hfac_pos_left ℓ hlt x hx).ne'
      · rw [show ℓ = r from Fin.ext heq]; exact hr_ne
      · exact (hfac_neg_right ℓ hgt x hx).ne
  have hcard_right : ((Finset.univ : Finset (Fin m)).filter fun ℓ ↦ r.1 < ℓ.1).card =
      m - 1 - r.1 := by
    let g : Fin m ↪ ℕ := Fin.valEmbedding
    have heq : ((Finset.univ : Finset (Fin m)).filter fun ℓ ↦ r.1 < ℓ.1).map g =
        Finset.Ioo r.1 m := by
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ioo, g]
      exact ⟨fun ⟨ℓ, hℓ, heq⟩ ↦ heq ▸ ⟨hℓ, ℓ.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨k, h2⟩, h1, rfl⟩⟩
    rw [← Finset.card_map g, heq, Nat.card_Ioo]
    omega
  have hsplit_le : (sVec r).1 ≤ qIdx →
      (∀ x ∈ Set.Icc xL xR, 0 < x - tpRoot M r.1 (sVec r).1) ∧
      (Even (m - 1 - r.1) → p₀.eval xL < p₀.eval xR) ∧
      (Odd (m - 1 - r.1) → p₀.eval xR < p₀.eval xL) := fun hs_le ↦ by
    have hpos_r : ∀ x ∈ Set.Icc xL xR, 0 < x - tpRoot M r.1 (sVec r).1 := fun x hx ↦ by
      have hrt : tpRoot M r.1 (sVec r).1 < xL := by
        rw [tpRoot, hxL_eq]
        have hle : 2 * M * r.1 + 2 * (sVec r).1 + 1 + 1 ≤ 2 * M * r.1 + 2 * qIdx + 2 := by omega
        have hcast : ((2 * M * r.1 + 2 * (sVec r).1 + 1 : ℕ) : ℝ) + 1 ≤
            ((2 * M * r.1 + 2 * qIdx + 2 : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      linarith [hx.1]
    have hcard_eq : ∀ x ∈ Set.Icc xL xR,
        ((Finset.univ : Finset (Fin m)).filter fun ℓ ↦ x - tpRoot M ℓ.1 (sVec ℓ).1 < 0).card =
        m - 1 - r.1 := fun x hx ↦ by
      rw [← hcard_right]; congr 1; ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy ℓ.1 r.1 with hlt | heq | hgt
      · exact iff_of_false (not_lt.mpr (hfac_pos_left ℓ hlt x hx).le) (not_lt.mpr hlt.le)
      · rw [show ℓ = r from Fin.ext heq]
        exact iff_of_false (not_lt.mpr (hpos_r x hx).le) (lt_irrefl _)
      · exact iff_of_true (hfac_neg_right ℓ hgt x hx) hgt
    have hev : Even (m - 1 - r.1) → ∀ x ∈ Set.Icc xL xR, 0 < q.eval x := fun he x hx ↦ by
      have hsign := prod_sign_of_filter_neg Finset.univ
        (fun ℓ : Fin m ↦ x - tpRoot M ℓ.1 (sVec ℓ).1) (hne0_of x hx (hpos_r x hx).ne')
      have he' : Even ((Finset.univ.filter fun ℓ : Fin m ↦ x - tpRoot M ℓ.1 (sVec ℓ).1 < 0).card) :=
        by rwa [hcard_eq x hx]
      simpa [q, tpDerivPoly, Polynomial.eval_prod] using hsign.1 he'
    have hod : Odd (m - 1 - r.1) → ∀ x ∈ Set.Icc xL xR, q.eval x < 0 := fun ho x hx ↦ by
      have hsign := prod_sign_of_filter_neg Finset.univ
        (fun ℓ : Fin m ↦ x - tpRoot M ℓ.1 (sVec ℓ).1) (hne0_of x hx (hpos_r x hx).ne')
      have ho' : Odd ((Finset.univ.filter fun ℓ : Fin m ↦ x - tpRoot M ℓ.1 (sVec ℓ).1 < 0).card) :=
        by rwa [hcard_eq x hx]
      simpa [q, tpDerivPoly, Polynomial.eval_prod] using hsign.2 ho'
    exact ⟨hpos_r, fun he ↦ polyAntideriv_lt_of_pos_on_Icc hxLR (hev he),
      fun ho ↦ polyAntideriv_gt_of_neg_on_Icc hxLR (hod ho)⟩
  have hsplit_ge : qIdx + 1 ≤ (sVec r).1 →
      (∀ x ∈ Set.Icc xL xR, x - tpRoot M r.1 (sVec r).1 < 0) ∧
      (Even (m - 1 - r.1) → p₀.eval xR < p₀.eval xL) ∧
      (Odd (m - 1 - r.1) → p₀.eval xL < p₀.eval xR) := fun hs_ge ↦ by
    have hneg_r : ∀ x ∈ Set.Icc xL xR, x - tpRoot M r.1 (sVec r).1 < 0 := fun x hx ↦ by
      have hrt : xR < tpRoot M r.1 (sVec r).1 := by
        rw [tpRoot, hxR_eq]
        have hle : 2 * M * r.1 + 2 * qIdx + 3 ≤ 2 * M * r.1 + 2 * (sVec r).1 + 1 := by omega
        have hcast : ((2 * M * r.1 + 2 * qIdx + 3 : ℕ) : ℝ) ≤
            ((2 * M * r.1 + 2 * (sVec r).1 + 1 : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      linarith [hx.2]
    have hcard_eq : ∀ x ∈ Set.Icc xL xR,
        ((Finset.univ : Finset (Fin m)).filter fun ℓ ↦ x - tpRoot M ℓ.1 (sVec ℓ).1 < 0).card =
        m - 1 - r.1 + 1 := fun x hx ↦ by
      have hsub : (Finset.univ : Finset (Fin m)).filter
            (fun ℓ ↦ x - tpRoot M ℓ.1 (sVec ℓ).1 < 0) =
          insert r ((Finset.univ : Finset (Fin m)).filter fun ℓ ↦ r.1 < ℓ.1) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rcases lt_trichotomy ℓ.1 r.1 with hlt | heq | hgt
        · exact ⟨fun h ↦ absurd h (not_lt.mpr (hfac_pos_left ℓ hlt x hx).le),
            fun h ↦ h.elim (fun h' ↦ absurd (congrArg Fin.val h') hlt.ne)
              (fun h' ↦ absurd h' hlt.asymm)⟩
        · have hℓr : ℓ = r := Fin.ext heq
          subst hℓr
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hneg_r x hx⟩
        · exact ⟨fun _ ↦ Or.inr hgt, fun _ ↦ hfac_neg_right ℓ hgt x hx⟩
      rw [hsub, Finset.card_insert_of_notMem, hcard_right]
      simp
    have hev : Even (m - 1 - r.1) → ∀ x ∈ Set.Icc xL xR, q.eval x < 0 := fun he x hx ↦ by
      have hsign := prod_sign_of_filter_neg Finset.univ
        (fun ℓ : Fin m ↦ x - tpRoot M ℓ.1 (sVec ℓ).1) (hne0_of x hx (hneg_r x hx).ne)
      have hod' : Odd ((Finset.univ.filter fun ℓ : Fin m ↦ x - tpRoot M ℓ.1 (sVec ℓ).1 < 0).card) :=
        by rw [hcard_eq x hx]; exact Even.add_one he
      simpa [q, tpDerivPoly, Polynomial.eval_prod] using hsign.2 hod'
    have hod : Odd (m - 1 - r.1) → ∀ x ∈ Set.Icc xL xR, 0 < q.eval x := fun ho x hx ↦ by
      have hsign := prod_sign_of_filter_neg Finset.univ
        (fun ℓ : Fin m ↦ x - tpRoot M ℓ.1 (sVec ℓ).1) (hne0_of x hx (hneg_r x hx).ne)
      have he' : Even ((Finset.univ.filter fun ℓ : Fin m ↦ x - tpRoot M ℓ.1 (sVec ℓ).1 < 0).card) :=
        by rw [hcard_eq x hx]; exact Odd.add_one ho
      simpa [q, tpDerivPoly, Polynomial.eval_prod] using hsign.1 he'
    exact ⟨hneg_r, fun he ↦ polyAntideriv_gt_of_neg_on_Icc hxLR (hev he),
      fun ho ↦ polyAntideriv_lt_of_pos_on_Icc hxLR (hod ho)⟩
  split_ifs with hev
  · exact ⟨fun h1 ↦ hπ_pres _ _ ((hsplit_le h1).2.1 hev),
      fun h2 ↦ hπ_pres _ _ ((hsplit_ge h2).2.1 hev)⟩
  · have hod : Odd (m - 1 - r.1) := Nat.not_even_iff_odd.mp hev
    exact ⟨fun h1 ↦ hπ_pres _ _ ((hsplit_le h1).2.2 hod),
      fun h2 ↦ hπ_pres _ _ ((hsplit_ge h2).2.2 hod)⟩

private noncomputable def tpLeafPerm {n d m M : ℕ} (hd : 2 ≤ d) (hm_eq : m = d - 1)
    (hn : 1 ≤ n) (sVec : Fin m → Fin M) : Equiv.Perm (Fin n) :=
  (exists_tpLeafPerm hd hm_eq hn sVec).choose

private lemma tpLeafPerm_mem {n d m M : ℕ} (hd : 2 ≤ d) (hm_eq : m = d - 1)
    (hn : 1 ≤ n) (sVec : Fin m → Fin M) :
    tpLeafPerm hd hm_eq hn sVec ∈ polynomialRankingClass n d :=
  (exists_tpLeafPerm hd hm_eq hn sVec).choose_spec.1

private lemma tpLeafPerm_realizedAt {n d m M : ℕ} (hd : 2 ≤ d) (hm_eq : m = d - 1)
    (hn : 1 ≤ n) (sVec : Fin m → Fin M) (r : Fin m) :
    tpRealizedAt n m M hn r (sVec r) (tpLeafPerm hd hm_eq hn sVec) :=
  (exists_tpLeafPerm hd hm_eq hn sVec).choose_spec.2 r

private lemma blockSearch_left_bound {lo t M : ℕ} (hbd : lo + 2 ^ (t + 1) ≤ M) :
    lo + 2 ^ t ≤ M :=
  le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t)) lo) hbd

private lemma blockSearch_right_bound {lo t M : ℕ} (hbd : lo + 2 ^ (t + 1) ≤ M) :
    (lo + 2 ^ t) + 2 ^ t ≤ M := by
  have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
  rwa [Nat.add_assoc, ← hpow]

private noncomputable def blockSearchTree {n m M : ℕ} (hn : 1 ≤ n) (hMn : 2 * M * m ≤ n)
    (r : Fin m) : (lo t : ℕ) → lo + 2 ^ t ≤ M → (Fin M → CompTree n) → CompTree n
  | lo, 0, hbd, cont => cont ⟨lo, by simpa using hbd⟩
  | lo, t + 1, hbd, cont =>
      let mid := lo + 2 ^ t
      let q := mid - 1
      have hq1 : q + 1 = mid := by
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
        omega
      have hbd_item : 2 * M * r.1 + 2 * q + 2 < n := by
        have hr1 : r.1 + 1 ≤ m := r.2
        have hqM : q + 2 ≤ M := by
          have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
          have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
          omega
        have hMr : 2 * M * r.1 + 2 * M ≤ 2 * M * m := by
          nlinarith [show M * (r.1 + 1) ≤ M * m from Nat.mul_le_mul_left M hr1]
        omega
      have hne := tpItem_ne hn r.1 q hbd_item
      let treeLo := blockSearchTree hn hMn r lo t (blockSearch_left_bound hbd) cont
      let treeHi := blockSearchTree hn hMn r mid t (blockSearch_right_bound hbd) cont
      if Even (m - 1 - r.1) then
        .node (tpLeftItem M n hn r.1 q) (tpRightItem M n hn r.1 q) hne treeLo treeHi
      else
        .node (tpLeftItem M n hn r.1 q) (tpRightItem M n hn r.1 q) hne treeHi treeLo

private lemma allLeaves_blockSearchTree {n m M : ℕ} (hn : 1 ≤ n) (hMn : 2 * M * m ≤ n)
    (r : Fin m) {P : Equiv.Perm (Fin n) → Prop} :
    ∀ (lo t : ℕ) (hbd : lo + 2 ^ t ≤ M) (cont : Fin M → CompTree n),
      (∀ s : Fin M, lo ≤ s.1 → s.1 < lo + 2 ^ t → (cont s).AllLeaves P) →
      (blockSearchTree hn hMn r lo t hbd cont).AllLeaves P
  | lo, 0, hbd, cont, hcont => hcont ⟨lo, by simpa using hbd⟩ le_rfl (by simp)
  | lo, t + 1, hbd, cont, hcont => by
      dsimp only [blockSearchTree]
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
      have hL := allLeaves_blockSearchTree hn hMn r lo t (blockSearch_left_bound hbd) cont
        fun s hs1 hs2 ↦ hcont s hs1 (by omega)
      have hR := allLeaves_blockSearchTree hn hMn r (lo + 2 ^ t) t
        (blockSearch_right_bound hbd) cont fun s hs1 hs2 ↦ hcont s (by omega) (by omega)
      split_ifs <;> simp only [CompTree.allLeaves_node] <;> [exact ⟨hL, hR⟩; exact ⟨hR, hL⟩]

private lemma minDepth_blockSearchTree {n m M : ℕ} (hn : 1 ≤ n) (hMn : 2 * M * m ≤ n)
    (r : Fin m) (D : ℕ) :
    ∀ (lo t : ℕ) (hbd : lo + 2 ^ t ≤ M) (cont : Fin M → CompTree n),
      (∀ s : Fin M, lo ≤ s.1 → s.1 < lo + 2 ^ t → D ≤ (cont s).minDepth) →
      t + D ≤ (blockSearchTree hn hMn r lo t hbd cont).minDepth
  | lo, 0, hbd, cont, hcont => by
      simpa [blockSearchTree] using hcont ⟨lo, by simpa using hbd⟩ le_rfl (by simp)
  | lo, t + 1, hbd, cont, hcont => by
      dsimp only [blockSearchTree]
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
      have hL := minDepth_blockSearchTree hn hMn r D lo t (blockSearch_left_bound hbd) cont
        fun s hs1 hs2 ↦ hcont s hs1 (by omega)
      have hR := minDepth_blockSearchTree hn hMn r D (lo + 2 ^ t) t
        (blockSearch_right_bound hbd) cont fun s hs1 hs2 ↦ hcont s (by omega) (by omega)
      split_ifs <;> simp only [CompTree.minDepth_node] <;> omega

private lemma isConsistent_blockSearchTree {n m M : ℕ} (hn : 1 ≤ n) (hMn : 2 * M * m ≤ n)
    (r : Fin m) :
    ∀ (lo t : ℕ) (hbd : lo + 2 ^ t ≤ M) (cont : Fin M → CompTree n),
      (∀ s : Fin M, lo ≤ s.1 → s.1 < lo + 2 ^ t →
        (cont s).IsConsistent ∧ (cont s).AllLeaves (tpRealizedAt n m M hn r s)) →
      (blockSearchTree hn hMn r lo t hbd cont).IsConsistent
  | lo, 0, hbd, cont, hcont => (hcont ⟨lo, by simpa using hbd⟩ le_rfl (by simp)).1
  | lo, t + 1, hbd, cont, hcont => by
      dsimp only [blockSearchTree]
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
      have hbdL := blockSearch_left_bound hbd
      have hbdR := blockSearch_right_bound hbd
      let q := lo + 2 ^ t - 1
      have hq1 : q + 1 = lo + 2 ^ t := by omega
      have hqM : q + 1 < M := by omega
      have hbd_item : 2 * M * r.1 + 2 * q + 2 < n := by
        have hr1 : r.1 + 1 ≤ m := r.2
        have hMr : 2 * M * r.1 + 2 * M ≤ 2 * M * m := by
          nlinarith [show M * (r.1 + 1) ≤ M * m from Nat.mul_le_mul_left M hr1]
        omega
      have hconsL := isConsistent_blockSearchTree hn hMn r lo t hbdL cont fun s hs1 hs2 ↦
        hcont s hs1 (by omega)
      have hconsR := isConsistent_blockSearchTree hn hMn r (lo + 2 ^ t) t hbdR cont fun s hs1 hs2 ↦
        hcont s (by omega) (by omega)
      split_ifs with hev
      · simp only [CompTree.isConsistent_node]
        refine ⟨?_, ?_, hconsL, hconsR⟩
        · apply allLeaves_blockSearchTree hn hMn r lo t hbdL cont fun s hs1 hs2 ↦
            (hcont s hs1 (by omega)).2.mono fun π hreal ↦ ?_
          have h := hreal q hqM hbd_item; simp only [hev, ↓reduceIte] at h
          exact h.1 (by omega)
        · apply allLeaves_blockSearchTree hn hMn r (lo + 2 ^ t) t hbdR cont fun s hs1 hs2 ↦
            (hcont s (by omega) (by omega)).2.mono fun π hreal ↦ ?_
          have h := hreal q hqM hbd_item; simp only [hev, ↓reduceIte] at h
          exact h.2 (by omega)
      · simp only [CompTree.isConsistent_node]
        refine ⟨?_, ?_, hconsR, hconsL⟩
        · apply allLeaves_blockSearchTree hn hMn r (lo + 2 ^ t) t hbdR cont fun s hs1 hs2 ↦
            (hcont s (by omega) (by omega)).2.mono fun π hreal ↦ ?_
          have h := hreal q hqM hbd_item; simp only [hev, ↓reduceIte] at h
          exact h.2 (by omega)
        · apply allLeaves_blockSearchTree hn hMn r lo t hbdL cont fun s hs1 hs2 ↦
            (hcont s hs1 (by omega)).2.mono fun π hreal ↦ ?_
          have h := hreal q hqM hbd_item; simp only [hev, ↓reduceIte] at h
          exact h.1 (by omega)

private noncomputable def tpSearchBlocks {n d m M : ℕ} (hd : 2 ≤ d) (hm_eq : m = d - 1)
    (hn : 1 ≤ n) (hMn : 2 * M * m ≤ n) (a : ℕ) (ha : 2 ^ a ≤ M) :
    (k : ℕ) → k ≤ m → (Fin m → Fin M) → CompTree n
  | 0, _, sVec => .leaf (tpLeafPerm hd hm_eq hn sVec)
  | k + 1, hk, sVec =>
      let r : Fin m := ⟨k, hk⟩
      blockSearchTree hn hMn r 0 a (by simpa using ha) fun s ↦
        tpSearchBlocks hd hm_eq hn hMn a ha k (by omega) (Function.update sVec r s)

private lemma allLeaves_tpSearchBlocks_mem {n d m M : ℕ} (hd : 2 ≤ d) (hm_eq : m = d - 1)
    (hn : 1 ≤ n) (hMn : 2 * M * m ≤ n) (a : ℕ) (ha : 2 ^ a ≤ M) :
    ∀ (k : ℕ) (hk : k ≤ m) (sVec : Fin m → Fin M),
      (tpSearchBlocks hd hm_eq hn hMn a ha k hk sVec).AllLeaves (· ∈ polynomialRankingClass n d)
  | 0, _, sVec => by
      dsimp only [tpSearchBlocks]
      rw [CompTree.allLeaves_leaf]
      exact tpLeafPerm_mem hd hm_eq hn sVec
  | k + 1, hk, sVec =>
      allLeaves_blockSearchTree hn hMn ⟨k, hk⟩ 0 a _ _ fun s _ _ ↦
        allLeaves_tpSearchBlocks_mem hd hm_eq hn hMn a ha k (by omega) _

private lemma allLeaves_tpSearchBlocks_realized {n d m M : ℕ} (hd : 2 ≤ d) (hm_eq : m = d - 1)
    (hn : 1 ≤ n) (hMn : 2 * M * m ≤ n) (a : ℕ) (ha : 2 ^ a ≤ M) :
    ∀ (k : ℕ) (hk : k ≤ m) (sVec : Fin m → Fin M),
      (tpSearchBlocks hd hm_eq hn hMn a ha k hk sVec).AllLeaves
        (fun π ↦ ∀ r : Fin m, k ≤ r.1 → tpRealizedAt n m M hn r (sVec r) π)
  | 0, _, sVec => by
      dsimp only [tpSearchBlocks]
      rw [CompTree.allLeaves_leaf]
      exact fun r _ ↦ tpLeafPerm_realizedAt hd hm_eq hn sVec r
  | k + 1, hk, sVec =>
      allLeaves_blockSearchTree hn hMn ⟨k, hk⟩ 0 a _ _ fun s _ _ ↦
        (allLeaves_tpSearchBlocks_realized hd hm_eq hn hMn a ha k (by omega)
          (Function.update sVec ⟨k, hk⟩ s)).mono fun π hπ r hr ↦ by
            have hne : r ≠ ⟨k, hk⟩ := fun heq ↦ by
              have hv : r.1 = k := congrArg Fin.val heq
              omega
            have h := hπ r (by omega)
            rwa [Function.update_of_ne hne] at h

private lemma minDepth_tpSearchBlocks {n d m M : ℕ} (hd : 2 ≤ d) (hm_eq : m = d - 1)
    (hn : 1 ≤ n) (hMn : 2 * M * m ≤ n) (a : ℕ) (ha : 2 ^ a ≤ M) :
    ∀ (k : ℕ) (hk : k ≤ m) (sVec : Fin m → Fin M),
      k * a ≤ (tpSearchBlocks hd hm_eq hn hMn a ha k hk sVec).minDepth
  | 0, _, _ => by
      rw [Nat.zero_mul]
      exact Nat.zero_le _
  | k + 1, hk, sVec => by
      dsimp only [tpSearchBlocks]
      rw [Nat.succ_mul, add_comm]
      exact minDepth_blockSearchTree hn hMn ⟨k, hk⟩ (k * a) 0 a _ _ fun s _ _ ↦
        minDepth_tpSearchBlocks hd hm_eq hn hMn a ha k (by omega) _

private lemma isConsistent_tpSearchBlocks {n d m M : ℕ} (hd : 2 ≤ d) (hm_eq : m = d - 1)
    (hn : 1 ≤ n) (hMn : 2 * M * m ≤ n) (a : ℕ) (ha : 2 ^ a ≤ M) :
    ∀ (k : ℕ) (hk : k ≤ m) (sVec : Fin m → Fin M),
      (tpSearchBlocks hd hm_eq hn hMn a ha k hk sVec).IsConsistent
  | 0, _, _ => by
      dsimp only [tpSearchBlocks]
      exact CompTree.isConsistent_leaf _
  | k + 1, hk, sVec => by
      apply isConsistent_blockSearchTree hn hMn ⟨k, hk⟩ 0 a _ _ fun s _ _ ↦ ⟨?_, ?_⟩
      · exact isConsistent_tpSearchBlocks hd hm_eq hn hMn a ha k (by omega) _
      · exact (allLeaves_tpSearchBlocks_realized hd hm_eq hn hMn a ha k (by omega)
          (Function.update sVec ⟨k, hk⟩ s)).mono fun π hπ ↦ by
            simpa using hπ ⟨k, hk⟩ le_rfl

/-- `Ω(d log(n / d))` truthful lower bound for `𝒫_{n,d}` (`\eqref{eq:geometric-lower-second}`)
when `2 ≤ d` and `4 * d ≤ n`. -/
theorem geometric_poly_turning_point_lower_bound {n d : ℕ} (hd : 2 ≤ d) (hn : 4 * d ≤ n) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → DetLearner n} (hL : IsMeasurableLearner L) :
    ENNReal.ofReal ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ))) ≤
      worstCaseExpectedQueries (polynomialRankingClass n d) k μ L := by
  have hdiv2 : 2 ≤ n / (2 * d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ha_pow_aux : ∀ t : ℕ, 1 ≤ t → ∃ a : ℕ, 2 ^ a ≤ t ∧ t < 2 ^ (a + 1) := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht2 : t < 2
      · exact ⟨0, by omega, by omega⟩
      · obtain ⟨b, hb1, hb2⟩ := ih (t / 2) (by omega) (by omega)
        refine ⟨b + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega
  obtain ⟨a, ha_le, ha_lt⟩ := ha_pow_aux (n / (2 * d)) (by omega)
  have ha1 : 1 ≤ a := by
    by_contra h0
    obtain rfl : a = 0 := by omega
    norm_num at ha_lt
    omega
  let m := d - 1
  let M := 2 ^ a
  have hM_pos : 1 ≤ M := Nat.one_le_pow a 2 (by norm_num)
  have hMn : 2 * M * m ≤ n := by
    have h1 : 2 * M * m ≤ 2 * (n / (2 * d)) * d := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha_le) (Nat.sub_le d 1)
    have h2 : 2 * (n / (2 * d)) * d = 2 * d * (n / (2 * d)) := by ring
    have h3 : 2 * d * (n / (2 * d)) ≤ n := Nat.mul_div_le n (2 * d)
    omega
  let sVec0 : Fin m → Fin M := fun _ ↦ ⟨0, hM_pos⟩
  let T : CompTree n := tpSearchBlocks hd rfl (by omega) hMn a le_rfl m le_rfl sVec0
  have hT_cons : T.IsConsistent :=
    isConsistent_tpSearchBlocks hd rfl (by omega) hMn a le_rfl m le_rfl sVec0
  have hT_all : T.AllLeaves (· ∈ polynomialRankingClass n d) :=
    allLeaves_tpSearchBlocks_mem hd rfl (by omega) hMn a le_rfl m le_rfl sVec0
  obtain ⟨target, ht, O, hO, hq⟩ :=
    CompTree.exists_target_expectedQueryCount_ge hT_cons hT_all k μ hL
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hq.trans (le_worstCaseExpectedQueries ht hO))
  have hmin : ((m * a : ℕ) : ℝ) ≤ (T.minDepth : ℝ) := by
    exact_mod_cast minDepth_tpSearchBlocks hd rfl (by omega) hMn a le_rfl m le_rfl sVec0
  have hnd_lt : n < 2 ^ (a + 2) * d := by
    have hdiv_lt : n < (n / (2 * d) + 1) * (2 * d) := by
      have hm := Nat.div_add_mod n (2 * d)
      have hmod := Nat.mod_lt n (by omega : 0 < 2 * d)
      nlinarith
    have hle1 : n / (2 * d) + 1 ≤ 2 ^ (a + 1) := ha_lt
    calc n
      _ < (n / (2 * d) + 1) * (2 * d) := hdiv_lt
      _ ≤ 2 ^ (a + 1) * (2 * d) := Nat.mul_le_mul_right (2 * d) hle1
      _ = 2 ^ (a + 2) * d := by rw [pow_succ]; ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnd_real : (n : ℝ) / (d : ℝ) < (2 : ℝ) ^ (a + 2) := by
    rw [div_lt_iff₀ hd_pos]
    exact_mod_cast hnd_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log ((n : ℝ) / (d : ℝ)) < ((a : ℝ) + 2) * Real.log 2 := by
    have h0 : 0 < (n : ℝ) / (d : ℝ) := div_pos hn_pos hd_pos
    have hl := Real.log_lt_log h0 hnd_real
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have ha_le3 : (a : ℝ) + 2 ≤ 3 * (a : ℝ) := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hd_le2m : (d : ℝ) ≤ 2 * (m : ℝ) := by
    have : d ≤ 2 * (d - 1) := by omega
    exact_mod_cast this
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have ha_nn : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have hdn_ge1 : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
    (one_le_div hd_pos).mpr (by exact_mod_cast (by omega : d ≤ n))
  have hmul : (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)) ≤
      6 * Real.log 2 * ((m : ℝ) * (a : ℝ)) := by
    calc (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ))
      _ ≤ (2 * (m : ℝ)) * (3 * (a : ℝ) * Real.log 2) :=
          mul_le_mul hd_le2m (hlog_lt.le.trans (mul_le_mul_of_nonneg_right ha_le3 hlog2_pos.le))
            (Real.log_nonneg hdn_ge1) (by positivity)
      _ = 6 * Real.log 2 * ((m : ℝ) * (a : ℝ)) := by ring
  have hdiv12 : (1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)) ≤
      ((m : ℝ) * (a : ℝ)) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / (12 * Real.log 2))
    have h2 : (1 / (12 * Real.log 2)) * (6 * Real.log 2 * ((m : ℝ) * (a : ℝ))) =
        ((m : ℝ) * (a : ℝ)) / 2 := by field_simp; ring
    linarith
  have hma_cast : ((m * a : ℕ) : ℝ) = (m : ℝ) * (a : ℝ) := by push_cast; rfl
  rw [hma_cast] at hmin
  linarith

/-! ### Main Theorem 5.4: `Ω(d log n + d k)` lower bound for geometric rankings -/

/-- **Lower bound for geometric ranking classes (`Theorem 5.4`)**: there is a universal constant
`c > 0` such that for every `2 ≤ d ≤ n`, there exists a `d`-dimensional geometric ranking class
`H` over `Fin n` (namely `𝒫_{n,d}`) for which every measurable randomized proper learner `L`
requires at least `c * (d log n + d k)` expected queries against an admissible `k`-lie oracle. -/
theorem geometric_rankings_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n d k : ℕ), 2 ≤ d → d ≤ n →
      ∃ H : Set (Equiv.Perm (Fin n)), IsGeometricRankingClass d H ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          {L : Ω → DetLearner n}, IsMeasurableLearner L →
          ENNReal.ofReal (c * ((d : ℝ) * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ))) ≤
            worstCaseExpectedQueries H k μ L := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_lt : 1 / (72 * Real.log 2) ≤ 1 / 4 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : 1 < Real.log 4 := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp
    have h2log2 : 1 < 2 * Real.log 2 := by
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog4
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  refine ⟨1 / (72 * Real.log 2), by positivity, fun n d k hd hdn ↦
    ⟨polynomialRankingClass n d, isGeometricRankingClass_polynomialRankingClass n d,
      fun {Ω} _ μ _ {L} hL ↦ ?_⟩⟩
  obtain ⟨hpref, hcyc⟩ := geometric_poly_prefix_lower_bound hd hdn k μ hL
  have hlog_term : ENNReal.ofReal ((1 / (36 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ)) ≤
      worstCaseExpectedQueries (polynomialRankingClass n d) k μ L := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_split : Real.log (n : ℝ) = Real.log (d : ℝ) + Real.log ((n : ℝ) / (d : ℝ)) := by
      rw [Real.log_div hn_pos.ne' hd_pos.ne']; ring
    by_cases h4d : 4 * d ≤ n
    · have htp := geometric_poly_turning_point_lower_bound hd h4d k μ hL
      have hmax : (1 / (36 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ) ≤
          max ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ))
            ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ))) := by
        have hsum : (1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ) +
            (1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)) ≤
            2 * max ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ))
              ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ))) := by
          linarith [le_max_left ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ))
            ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ))),
            le_max_right ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ))
            ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)))]
        have hrw : (1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ) =
            (1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ) +
            (1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)) := by
          rw [hlog_split]; ring
        have hthree : (1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ) =
            3 * ((1 / (36 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ)) := by ring
        have hpos_rhs : 0 ≤ max ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ))
            ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ))) := by
          have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
          exact le_max_of_le_left (by positivity)
        linarith
      refine (ENNReal.ofReal_le_ofReal hmax).trans ?_
      rcases le_total ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ))
          ((1 / (12 * Real.log 2)) * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ))) with hle | hle
      · rw [max_eq_right hle]; exact htp
      · rw [max_eq_left hle]; exact hpref
    · refine (ENNReal.ofReal_le_ofReal ?_).trans hpref
      have hn4d : (n : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * d)
      have hlog4d : Real.log (n : ℝ) ≤ 2 * Real.log 2 + Real.log (d : ℝ) := by
        have hle := Real.log_le_log hn_pos hn4d
        rw [Real.log_mul (by norm_num) hd_pos.ne',
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hle
        exact hle
      have hlog2d : Real.log 2 ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hd)
      have h3 : Real.log (n : ℝ) ≤ 3 * Real.log (d : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h3
        (by positivity : 0 ≤ (1 / (36 * Real.log 2)) * (d : ℝ))
      linarith [show (1 / (36 * Real.log 2)) * (d : ℝ) * (3 * Real.log (d : ℝ)) =
        (1 / (12 * Real.log 2)) * (d : ℝ) * Real.log (d : ℝ) by ring]
  have hdk_term : ENNReal.ofReal ((1 / 2 : ℝ) * (d : ℝ) * (k : ℝ)) ≤
      worstCaseExpectedQueries (polynomialRankingClass n d) k μ L := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hcyc
    have : (d : ℝ) * (k : ℝ) ≤ ((d : ℝ) + 1) * ((k : ℝ) + 1) := by
      have : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  have havg : ENNReal.ofReal ((1 / (72 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ) +
      (1 / 4 : ℝ) * (d : ℝ) * (k : ℝ)) ≤
      worstCaseExpectedQueries (polynomialRankingClass n d) k μ L := by
    have hle : (1 / (72 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ) +
        (1 / 4 : ℝ) * (d : ℝ) * (k : ℝ) ≤
        max ((1 / (36 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ))
          ((1 / 2 : ℝ) * (d : ℝ) * (k : ℝ)) := by
      have h1 := le_max_left ((1 / (36 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ))
        ((1 / 2 : ℝ) * (d : ℝ) * (k : ℝ))
      have h2 := le_max_right ((1 / (36 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ))
        ((1 / 2 : ℝ) * (d : ℝ) * (k : ℝ))
      have hhalf : (1 / (36 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ) =
          2 * ((1 / (72 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ)) := by ring
      linarith
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rcases le_total ((1 / (36 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ))
        ((1 / 2 : ℝ) * (d : ℝ) * (k : ℝ)) with hle' | hle'
    · rw [max_eq_right hle']; exact hdk_term
    · rw [max_eq_left hle']; exact hlog_term
  refine (ENNReal.ofReal_le_ofReal ?_).trans havg
  have hdk_nonneg : 0 ≤ (d : ℝ) * (k : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hc_lt hdk_nonneg
  have hdist : (1 / (72 * Real.log 2)) * ((d : ℝ) * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)) =
      (1 / (72 * Real.log 2)) * (d : ℝ) * Real.log (n : ℝ) +
      (1 / (72 * Real.log 2)) * ((d : ℝ) * (k : ℝ)) := by ring
  rw [hdist]
  linarith

end Papers.arxiv_2608_21579
