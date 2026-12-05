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

public import Papers.arxiv_2606_29615.Defs
public import PaperLib.Probability.Moments.TruncatedHamburger
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Probability.Independence.Integration

/-!
# Section 4: The Hurwitz Product and Independent Sum Moments

This module formalizes Section 4 of Sofia de la Cerda's paper *A Characterization of the
Cumulants as Continuous Moment-Based Statistics* (`arXiv:2606.29615`, lines 189–207) under
standard Lean axioms:

1. **Algebraic and topological properties of `hurwitzMul`**: commutativity, associativity, left
   and right identity laws at `0`, continuity on `(Fin n → ℝ) × (Fin n → ℝ)`, and the explicit
   three-coordinate evaluation.
2. **Truncated exponential generating function identity (`\eqref{prod}`)**: definition of the
   truncated exponential generating polynomial `truncEGF` and agreement of its product
   coefficients up to degree `n` (both in `ℝ[X]` up to `X ^ (n + 1)` divisibility and in `ℝ⟦X⟧`)
   with `hurwitzMul`.
3. **Moments of independent sums and sub-semigroup closure of `momentSet`**: binomial moment
   convolution for independent `L^n` random variables, independent realization of moment tuples on
   atomless standard Borel probability spaces, closure of `momentSet P n` under `hurwitzMul`, and
   equivalence between independent-sum additivity and `hurwitzMul`-additivity on `momentSet P n`.

## Main declarations

- `Papers.arxiv_2606_29615.hurwitzMul_apply_eq_sum`, `hurwitzMul_comm`, `hurwitzMul_assoc`,
  `hurwitzMul_zero_left`, `hurwitzMul_zero_right`, `continuous_hurwitzMul`, `hurwitzMul_fin3`.
- `Papers.arxiv_2606_29615.truncEGF`, `coeff_truncEGF`, `truncEGF_eq_one_add`,
  `coeff_one_add_expGenSeries_mul_extendSeq`, `coeff_truncEGF_mul`,
  `X_pow_dvd_truncEGF_mul_sub`.
- `Papers.arxiv_2606_29615.moment_add_of_indepFun`, `momentTuple_add_of_indepFun`,
  `exists_indepFun_memLp_of_mem_momentSet`, `hurwitzMul_mem_momentSet`,
  `indepFun_additive_iff_hurwitzMul_additive`.

## Source correspondence

- `main.tex` (`arXiv:2606.29615`, Section 4, lines 189–207).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_29615

section HurwitzAlgebra

private lemma hurwitzProd_congr {R : Type*} [CommSemiring R] {a₁ a₂ b₁ b₂ : ℕ → R} {k : ℕ}
    (ha : ∀ m, 1 ≤ m → m ≤ k → a₁ m = a₂ m)
    (hb : ∀ m, 1 ≤ m → m ≤ k → b₁ m = b₂ m) :
    Combinatorics.hurwitzProd a₁ b₁ k = Combinatorics.hurwitzProd a₂ b₂ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Combinatorics.hurwitzProd_succ, Combinatorics.hurwitzProd_succ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (if j = 0 then (1 : R) else a₁ j) = if j = 0 then 1 else a₂ j := by
      by_cases hj0 : j = 0
      · simp [hj0]
      · simp [hj0, ha j (Nat.pos_of_ne_zero hj0) hjk]
    have h2 : (if k + 1 - j = 0 then (1 : R) else b₁ (k + 1 - j)) =
        if k + 1 - j = 0 then 1 else b₂ (k + 1 - j) := by
      by_cases hkj : k + 1 - j = 0
      · simp [hkj]
      · simp [hkj, hb (k + 1 - j) (Nat.pos_of_ne_zero hkj) (Nat.sub_le _ _)]
    rw [h1, h2]

/-- Explicit binomial-sum formula for each coordinate of `hurwitzMul u v`. -/
theorem hurwitzMul_apply_eq_sum {n : ℕ} (u v : Fin n → ℝ) (i : Fin n) :
    hurwitzMul u v i =
      ∑ k ∈ Finset.range (i.1 + 2),
        ((i.1 + 1).choose k : ℝ) * (if k = 0 then 1 else extendSeq u k) *
          (if i.1 + 1 - k = 0 then 1 else extendSeq v (i.1 + 1 - k)) := by
  rw [hurwitzMul_apply, Combinatorics.hurwitzProd_succ]

/-- Commutativity of the Hurwitz product `hurwitzMul` on `Fin n → ℝ`. -/
theorem hurwitzMul_comm {n : ℕ} (u v : Fin n → ℝ) :
    hurwitzMul u v = hurwitzMul v u := by
  ext i
  rw [hurwitzMul_apply, hurwitzMul_apply, Combinatorics.hurwitzProd_comm]

/-- Associativity of the Hurwitz product `hurwitzMul` on `Fin n → ℝ`. -/
theorem hurwitzMul_assoc {n : ℕ} (u v w : Fin n → ℝ) :
    hurwitzMul (hurwitzMul u v) w = hurwitzMul u (hurwitzMul v w) := by
  ext i
  rw [hurwitzMul_apply, hurwitzMul_apply]
  have hL :
      Combinatorics.hurwitzProd (extendSeq (hurwitzMul u v)) (extendSeq w) (i.1 + 1) =
        Combinatorics.hurwitzProd
          (Combinatorics.hurwitzProd (extendSeq u) (extendSeq v))
          (extendSeq w) (i.1 + 1) :=
    hurwitzProd_congr
      (fun m hm1 hm ↦ extendSeq_hurwitzMul u v hm1 (hm.trans i.isLt))
      (fun _ _ _ ↦ rfl)
  have hR :
      Combinatorics.hurwitzProd (extendSeq u) (extendSeq (hurwitzMul v w)) (i.1 + 1) =
        Combinatorics.hurwitzProd
          (extendSeq u)
          (Combinatorics.hurwitzProd (extendSeq v) (extendSeq w)) (i.1 + 1) :=
    hurwitzProd_congr
      (fun _ _ _ ↦ rfl)
      (fun m hm1 hm ↦ extendSeq_hurwitzMul v w hm1 (hm.trans i.isLt))
  rw [hL, hR, Combinatorics.hurwitzProd_assoc]

/-- Left identity law: `0` is a left identity for `hurwitzMul` on `Fin n → ℝ`. -/
@[simp]
theorem hurwitzMul_zero_left {n : ℕ} (u : Fin n → ℝ) :
    hurwitzMul 0 u = u := by
  ext i
  have h0 : extendSeq (0 : Fin n → ℝ) = (0 : ℕ → ℝ) := funext extendSeq_zero_vec
  rw [hurwitzMul_apply, h0, Combinatorics.hurwitzProd_zero_left,
    ite_eq_right (Nat.succ_ne_zero i.1), extendSeq_apply]

/-- Right identity law: `0` is a right identity for `hurwitzMul` on `Fin n → ℝ`. -/
@[simp]
theorem hurwitzMul_zero_right {n : ℕ} (u : Fin n → ℝ) :
    hurwitzMul u 0 = u := by
  rw [hurwitzMul_comm, hurwitzMul_zero_left]

/-- Continuity of `hurwitzMul` on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem continuous_hurwitzMul (n : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ hurwitzMul p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  simp_rw [hurwitzMul_apply_eq_sum]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
  · by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact continuous_const
    · simp only [hk, ↓reduceIte]
      exact (continuous_extendSeq_eval n k).comp continuous_fst
  · by_cases hnk : i.1 + 1 - k = 0
    · simp only [hnk, ↓reduceIte]
      exact continuous_const
    · simp only [hnk, ↓reduceIte]
      exact (continuous_extendSeq_eval n (i.1 + 1 - k)).comp continuous_snd

/-- First coordinate of the 3-dimensional Hurwitz product. -/
theorem hurwitzMul_fin3_zero (x y : Fin 3 → ℝ) :
    hurwitzMul x y 0 = x 0 + y 0 := by
  rw [hurwitzMul_apply]
  change Combinatorics.hurwitzProd (extendSeq x) (extendSeq y) 1 = x 0 + y 0
  rw [Combinatorics.hurwitzProd_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hx1 : extendSeq x 1 = x 0 := extendSeq_eq_of_le x (by decide) (by decide)
  have hy1 : extendSeq y 1 = y 0 := extendSeq_eq_of_le y (by decide) (by decide)
  norm_num [Nat.choose, hx1, hy1]
  ring

/-- Second coordinate of the 3-dimensional Hurwitz product. -/
theorem hurwitzMul_fin3_one (x y : Fin 3 → ℝ) :
    hurwitzMul x y 1 = x 1 + 2 * x 0 * y 0 + y 1 := by
  rw [hurwitzMul_apply]
  change Combinatorics.hurwitzProd (extendSeq x) (extendSeq y) 2 = x 1 + 2 * x 0 * y 0 + y 1
  rw [Combinatorics.hurwitzProd_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hx1 : extendSeq x 1 = x 0 := extendSeq_eq_of_le x (by decide) (by decide)
  have hx2 : extendSeq x 2 = x 1 := extendSeq_eq_of_le x (by decide) (by decide)
  have hy1 : extendSeq y 1 = y 0 := extendSeq_eq_of_le y (by decide) (by decide)
  have hy2 : extendSeq y 2 = y 1 := extendSeq_eq_of_le y (by decide) (by decide)
  norm_num [Nat.choose, hx1, hx2, hy1, hy2]
  ring

/-- Third coordinate of the 3-dimensional Hurwitz product. -/
theorem hurwitzMul_fin3_two (x y : Fin 3 → ℝ) :
    hurwitzMul x y 2 = x 2 + 3 * x 1 * y 0 + 3 * x 0 * y 1 + y 2 := by
  rw [hurwitzMul_apply]
  change Combinatorics.hurwitzProd (extendSeq x) (extendSeq y) 3 =
    x 2 + 3 * x 1 * y 0 + 3 * x 0 * y 1 + y 2
  rw [Combinatorics.hurwitzProd_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hx1 : extendSeq x 1 = x 0 := extendSeq_eq_of_le x (by decide) (by decide)
  have hx2 : extendSeq x 2 = x 1 := extendSeq_eq_of_le x (by decide) (by decide)
  have hx3 : extendSeq x 3 = x 2 := extendSeq_eq_of_le x (by decide) (by decide)
  have hy1 : extendSeq y 1 = y 0 := extendSeq_eq_of_le y (by decide) (by decide)
  have hy2 : extendSeq y 2 = y 1 := extendSeq_eq_of_le y (by decide) (by decide)
  have hy3 : extendSeq y 3 = y 2 := extendSeq_eq_of_le y (by decide) (by decide)
  norm_num [Nat.choose, hx1, hx2, hx3, hy1, hy2, hy3]
  ring

/-- Concrete three-coordinate evaluation of `hurwitzMul` matching Section 4 of the paper. -/
theorem hurwitzMul_fin3 (x y : Fin 3 → ℝ) :
    hurwitzMul x y =
      ![x 0 + y 0, x 1 + 2 * x 0 * y 0 + y 1,
        x 2 + 3 * x 1 * y 0 + 3 * x 0 * y 1 + y 2] := by
  ext i
  fin_cases i
  · exact hurwitzMul_fin3_zero x y
  · exact hurwitzMul_fin3_one x y
  · exact hurwitzMul_fin3_two x y

end HurwitzAlgebra

section TruncatedEGF

open Polynomial

/-- The truncated exponential generating polynomial
$\sum_{\ell=0}^n \frac{x_\ell}{\ell!} z^\ell$ of `u : Fin n → ℝ`, with `x₀ = 1`. -/
noncomputable def truncEGF (n : ℕ) (u : Fin n → ℝ) : ℝ[X] :=
  ∑ ℓ ∈ Finset.range (n + 1),
    Polynomial.C ((if ℓ = 0 then 1 else extendSeq u ℓ) / (ℓ.factorial : ℝ)) * Polynomial.X ^ ℓ

/-- Definitional unfolding of `truncEGF`. -/
theorem truncEGF_def (n : ℕ) (u : Fin n → ℝ) :
    truncEGF n u =
      ∑ ℓ ∈ Finset.range (n + 1),
        Polynomial.C ((if ℓ = 0 then 1 else extendSeq u ℓ) / (ℓ.factorial : ℝ)) *
          Polynomial.X ^ ℓ := by
  rfl

/-- Coefficient evaluation of `truncEGF`. -/
@[simp, grind =]
theorem coeff_truncEGF (n : ℕ) (u : Fin n → ℝ) (k : ℕ) :
    (truncEGF n u).coeff k =
      if k ≤ n then (if k = 0 then 1 else extendSeq u k) / (k.factorial : ℝ) else 0 := by
  rw [truncEGF_def]
  change (Polynomial.lcoeff ℝ k)
    (∑ ℓ ∈ Finset.range (n + 1),
      Polynomial.C ((if ℓ = 0 then 1 else extendSeq u ℓ) / (ℓ.factorial : ℝ)) *
        Polynomial.X ^ ℓ) = _
  rw [map_sum]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro ℓ _ hℓ
      simp [hℓ.symm]
    · intro hk_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_not
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hℓ_lt : ℓ < n + 1 := Finset.mem_range.mp hℓ
    have hne : k ≠ ℓ := by omega
    simp [hne]

/-- At truncation order `0`, `truncEGF 0 u` equals `1`. -/
@[simp]
theorem truncEGF_zero (u : Fin 0 → ℝ) : truncEGF 0 u = 1 := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_one]

/-- The truncated exponential generating polynomial of the zero vector equals `1`. -/
@[simp]
theorem truncEGF_zero_vec (n : ℕ) : truncEGF n 0 = 1 := by
  ext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · by_cases hkn : k ≤ n
    · simp [hkn, hk.ne', Polynomial.coeff_one]
    · simp [hkn, Polynomial.coeff_one, hk.ne']

/-- Decomposition `truncEGF n u = 1 + ∑ ℓ ∈ Finset.Icc 1 n, ...` separating the constant term `1`.
-/
theorem truncEGF_eq_one_add (n : ℕ) (u : Fin n → ℝ) :
    truncEGF n u =
      1 + ∑ ℓ ∈ Finset.Icc 1 n,
        Polynomial.C (extendSeq u ℓ / (ℓ.factorial : ℝ)) * Polynomial.X ^ ℓ := by
  rw [truncEGF_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext ℓ
    simp [Finset.mem_Ico, Finset.mem_Icc]
  simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, map_one, pow_zero, mul_one,
    hIco]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ0 : ℓ ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hℓ).1
  rw [ite_eq_right hℓ0]

/-- Agreement of `truncEGF n u` with `1 + PowerSeries.expGenSeries (extendSeq u)` up to degree
`n`. -/
theorem coeff_truncEGF_eq_powerSeries {n k : ℕ} (hk : k ≤ n) (u : Fin n → ℝ) :
    (truncEGF n u).coeff k =
      PowerSeries.coeff k (1 + PowerSeries.expGenSeries (extendSeq u)) := by
  rw [coeff_truncEGF, ite_eq_left hk]
  cases k with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero k), zero_add, PowerSeries.coeff_expGenSeries_succ,
      div_eq_inv_mul]
    simp

/-- Truncated formal power series multiplication identity: up to degree `n`, the coefficients of
`(1 + expGenSeries (extendSeq u)) * (1 + expGenSeries (extendSeq v))` agree with those of
`1 + expGenSeries (extendSeq (hurwitzMul u v))`. -/
theorem coeff_one_add_expGenSeries_mul_extendSeq {n k : ℕ} (hk : k ≤ n) (u v : Fin n → ℝ) :
    PowerSeries.coeff k
        ((1 + PowerSeries.expGenSeries (extendSeq u)) *
          (1 + PowerSeries.expGenSeries (extendSeq v))) =
      PowerSeries.coeff k (1 + PowerSeries.expGenSeries (extendSeq (hurwitzMul u v))) := by
  rw [PowerSeries.one_add_expGenSeries_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k),
      zero_add, zero_add, PowerSeries.coeff_expGenSeries_succ,
      PowerSeries.coeff_expGenSeries_succ,
      extendSeq_hurwitzMul u v (Nat.succ_pos k) hk]

/-- Truncated exponential generating polynomial multiplication identity (`\eqref{prod}`):
`(truncEGF n u * truncEGF n v).coeff k = (truncEGF n (hurwitzMul u v)).coeff k` for `k ≤ n`. -/
theorem coeff_truncEGF_mul {n k : ℕ} (hk : k ≤ n) (u v : Fin n → ℝ) :
    (truncEGF n u * truncEGF n v).coeff k = (truncEGF n (hurwitzMul u v)).coeff k := by
  have hps := coeff_one_add_expGenSeries_mul_extendSeq hk u v
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hps
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum :
      ∑ j ∈ Finset.range (k + 1), (truncEGF n u).coeff j * (truncEGF n v).coeff (k - j) =
        ∑ j ∈ Finset.range (k + 1),
          PowerSeries.coeff j (1 + PowerSeries.expGenSeries (extendSeq u)) *
            PowerSeries.coeff (k - j) (1 + PowerSeries.expGenSeries (extendSeq v)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_truncEGF_eq_powerSeries (hjk.trans hk),
      coeff_truncEGF_eq_powerSeries ((Nat.sub_le k j).trans hk)]
  rw [hsum, hps, ← coeff_truncEGF_eq_powerSeries hk (hurwitzMul u v)]

/-- Polynomial congruence modulo $z^{n+1}$ expressing `\eqref{prod}`:
`X ^ (n + 1)` divides `truncEGF n u * truncEGF n v - truncEGF n (hurwitzMul u v)`. -/
theorem X_pow_dvd_truncEGF_mul_sub (n : ℕ) (u v : Fin n → ℝ) :
    Polynomial.X ^ (n + 1) ∣ truncEGF n u * truncEGF n v - truncEGF n (hurwitzMul u v) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, coeff_truncEGF_mul (Nat.lt_succ_iff.mp hk) u v, sub_self]

end TruncatedEGF

section IndependentMoments

private lemma moment_eq_ite_extendSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : Ω → ℝ) {n m : ℕ} (hm : m ≤ n) :
    moment Z m P = if m = 0 then 1 else extendSeq (momentTuple P n Z) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [moment_def]
  · rw [ite_eq_right hm_pos.ne', extendSeq_momentTuple Z hm_pos hm]

/-- **Moments of independent sums**: for independent `L^n(P)` random variables `X` and `Y` and
`k ≤ n`, `moment (X + Y) k P = ∑ j ∈ Finset.range (k + 1), C(k, j) * E[X^j] * E[Y^{k-j}]`. -/
theorem moment_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {n k : ℕ}
    (hX : MemLp X n P) (hY : MemLp Y n P) (hXY : IndepFun X Y P) (hk : k ≤ n) :
    moment (X + Y) k P =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * moment X j P * moment Y (k - j) P := by
  rw [moment_def]
  have hpow :
      (fun ω ↦ ((X + Y) ^ k) ω) =
        fun ω ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (X ω ^ j * Y ω ^ (k - j)) := by
    ext ω
    change (X ω + Y ω) ^ k = _
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hindep : ∀ j ∈ Finset.range (k + 1),
      IndepFun (fun ω ↦ X ω ^ j) (fun ω ↦ Y ω ^ (k - j)) P := fun j _ ↦
    hXY.comp (continuous_pow j).measurable (continuous_pow (k - j)).measurable
  have hint : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun ω ↦ (k.choose j : ℝ) * (X ω ^ j * Y ω ^ (k - j))) P := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hXj : Integrable (fun ω ↦ X ω ^ j) P := integrable_pow_of_memLp hX (hjk.trans hk)
    have hYkj : Integrable (fun ω ↦ Y ω ^ (k - j)) P :=
      integrable_pow_of_memLp hY ((Nat.sub_le k j).trans hk)
    exact ((hindep j hj).integrable_mul hXj hYkj).const_mul (k.choose j : ℝ)
  change ∫ ω, ((X + Y) ^ k) ω ∂P = _
  rw [hpow, integral_finsetSum (Finset.range (k + 1)) fun j hj ↦ hint j hj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hXj_meas : AEStronglyMeasurable (fun ω ↦ X ω ^ j) P :=
    (integrable_pow_of_memLp hX (hjk.trans hk)).aestronglyMeasurable
  have hYkj_meas : AEStronglyMeasurable (fun ω ↦ Y ω ^ (k - j)) P :=
    (integrable_pow_of_memLp hY ((Nat.sub_le k j).trans hk)).aestronglyMeasurable
  rw [integral_const_mul, (hindep j hj).integral_fun_mul_eq_mul_integral hXj_meas hYkj_meas,
    moment_def, moment_def, mul_assoc]
  rfl

/-- **Moment tuple of independent sums**: for independent `X, Y ∈ L^n(P)`,
`momentTuple P n (X + Y) = hurwitzMul (momentTuple P n X) (momentTuple P n Y)`. -/
theorem momentTuple_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {n : ℕ}
    (hX : MemLp X n P) (hY : MemLp Y n P) (hXY : IndepFun X Y P) :
    momentTuple P n (X + Y) = hurwitzMul (momentTuple P n X) (momentTuple P n Y) := by
  ext i
  rw [momentTuple_apply, hurwitzMul_apply, Combinatorics.hurwitzProd_succ,
    moment_add_of_indepFun hX hY hXY i.isLt]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i.1 + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [moment_eq_ite_extendSeq X (hji.trans i.isLt),
    moment_eq_ite_extendSeq Y ((Nat.sub_le (i.1 + 1) j).trans i.isLt)]

private lemma isTruncatedHamburgerMoment_extendSeq_of_mem_momentSet_aux {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ momentSet P n) :
    IsTruncatedHamburgerMoment n (extendSeq u) := by
  obtain ⟨X₀, hX₀, hXu⟩ := mem_momentSet_iff.mp hu
  have hprob_map : IsProbabilityMeasure (P.map X₀) :=
    (Measure.isProbabilityMeasure_map_iff hX₀.aemeasurable).mpr inferInstance
  have hmem_map : MemLp (id : ℝ → ℝ) n (P.map X₀) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX₀.aemeasurable).mpr hX₀
  refine ⟨P.map X₀, hprob_map, hmem_map, fun ℓ h1 hℓn ↦ ?_⟩
  change moment id ℓ (P.map X₀) = extendSeq u ℓ
  rw [moment_id_map hX₀.aemeasurable ℓ, ← extendSeq_momentTuple X₀ h1 hℓn, hXu]

/-- **Independent realization of moment tuples**: on an atomless standard Borel probability space
`(Ω, P)`, any two tuples `u, v ∈ momentSet P n` are realized by independent `L^n(P)` random
variables. -/
theorem exists_indepFun_memLp_of_mem_momentSet {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {n : ℕ} {u v : Fin n → ℝ} (hu : u ∈ momentSet P n) (hv : v ∈ momentSet P n) :
    ∃ X Y : Ω → ℝ, MemLp X n P ∧ MemLp Y n P ∧ IndepFun X Y P ∧
      momentTuple P n X = u ∧ momentTuple P n Y = v := by
  obtain ⟨X, Y, hX, hY, hXY, hXmom, hYmom⟩ :=
    exists_indepFun_memLp_of_isTruncatedHamburgerMoment P
      (isTruncatedHamburgerMoment_extendSeq_of_mem_momentSet_aux hu)
      (isTruncatedHamburgerMoment_extendSeq_of_mem_momentSet_aux hv)
  refine ⟨X, Y, hX, hY, hXY, ?_, ?_⟩
  · ext i
    rw [momentTuple_apply, moment_def]
    exact (hXmom (i.1 + 1) (Nat.succ_pos _) i.isLt).trans (extendSeq_apply u i)
  · ext i
    rw [momentTuple_apply, moment_def]
    exact (hYmom (i.1 + 1) (Nat.succ_pos _) i.isLt).trans (extendSeq_apply v i)

/-- **Sub-semigroup closure of `momentSet`**: on an atomless standard Borel probability space
`(Ω, P)`, `momentSet P n` is closed under `hurwitzMul`. -/
theorem hurwitzMul_mem_momentSet {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {n : ℕ} {u v : Fin n → ℝ} (hu : u ∈ momentSet P n) (hv : v ∈ momentSet P n) :
    hurwitzMul u v ∈ momentSet P n := by
  obtain ⟨X, Y, hX, hY, hXY, hXu, hYv⟩ := exists_indepFun_memLp_of_mem_momentSet P hu hv
  refine mem_momentSet_iff.mpr ⟨X + Y, hX.add hY, ?_⟩
  rw [momentTuple_add_of_indepFun hX hY hXY, hXu, hYv]

/-- **Equivalence of additivity conditions**: a moment-based statistic `f ∘ momentTuple P n` is
additive on independent `L^n(P)` sums if and only if `f` converts `hurwitzMul` to addition on
`momentSet P n`. -/
theorem indepFun_additive_iff_hurwitzMul_additive {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    (∀ X Y : Ω → ℝ, MemLp X n P → MemLp Y n P → IndepFun X Y P →
      f (momentTuple P n (X + Y)) = f (momentTuple P n X) + f (momentTuple P n Y)) ↔
    (∀ u ∈ momentSet P n, ∀ v ∈ momentSet P n, f (hurwitzMul u v) = f u + f v) := by
  constructor
  · intro hf u hu v hv
    obtain ⟨X, Y, hX, hY, hXY, hXu, hYv⟩ := exists_indepFun_memLp_of_mem_momentSet P hu hv
    have hadd := hf X Y hX hY hXY
    rwa [momentTuple_add_of_indepFun hX hY hXY, hXu, hYv] at hadd
  · intro hf X Y hX hY hXY
    rw [momentTuple_add_of_indepFun hX hY hXY]
    exact hf _ (mem_momentSet_momentTuple hX) _ (mem_momentSet_momentTuple hY)

end IndependentMoments

end Papers.arxiv_2606_29615
