module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2603_28853.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real

/-!
# Generalized Free Field (GFF) Correlators, Trinomial Expansion, and Torus Phases

Formalizes Sections 3.1.2 (`eq. 582`) and 4.1 (`\label{GFF example}`) finite-$L$ structure of
Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms: the toy GFF correlator,
the exact finite-$L$ GFF four-point correlator, its trinomial expansion and $s$-$t$ crossing
symmetry, its genuine `CrossingCorrelator ((L : ℝ) * Δφ)` realization, two-sided trinomial
bounds, and exact characteristic function on the self-dual torus fiber $T^2_{\boldsymbol{\rho}_*}$.

## Source correspondence
- Section 3.1.2 (`eq. 582`, `main.tex:580-590`): `toyGFFCorrelator`,
  `toyGFFCorrelator_crossing`, `toyGFFCorrelator_rate_tendsto`.
- `\label{GFF example}` (Sec. 4.1, `main.tex:1327-1356`): `gffCorrelator`,
  `gffCorrelator_eq_trinomial`, `gffCorrelator_crossing`, `gffCrossingCorrelator`,
  `gffCrossingCorrelator_evalRho`, `gffCrossingCorrelator_evalX`,
  `gffCrossingCorrelator_evalX_bounds`, `gffCrossingCorrelator_charFunRescaled`.

## Formalization notes
None in this module; see `GFFLimits.lean` for the exact fixed-$\Delta_\phi$ rate limit and
truncation counterexample.
-/

public section

namespace Papers.arxiv_2603_28853

open BoundedContinuousFunction Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal NNReal

/-! ### 1. Toy GFF correlator (Section 3.1.2, eq. 582) -/

/-- Toy GFF correlator $\mathcal{G}_\Delta(\boldsymbol{\chi}) = 1 + (z_0 z_1)^\Delta +
e^{\Delta(x_0 + x_1)}$ from Section 3.1.2 (`eq. 582`). -/
noncomputable def toyGFFCorrelator (Δ : ℝ) (x : R2) : ℝ :=
  1 + (zOfX (x 0) * zOfX (x 1)) ^ Δ + Real.exp (Δ * (x 0 + x 1))

theorem toyGFFCorrelator_def (Δ : ℝ) (x : R2) : toyGFFCorrelator Δ x =
    1 + (zOfX (x 0) * zOfX (x 1)) ^ Δ + Real.exp (Δ * (x 0 + x 1)) := by rfl

theorem toyGFFCorrelator_pos (Δ : ℝ) (x : R2) : 0 < toyGFFCorrelator Δ x := by
  rw [toyGFFCorrelator_def]
  linarith [Real.rpow_nonneg (mul_pos (zOfX_pos (x 0)) (zOfX_pos (x 1))).le Δ,
    Real.exp_pos (Δ * (x 0 + x 1))]

theorem gffExpMaxBounds {t : ℝ} (ht : 0 ≤ t) (x : R2) :
    Real.exp (t * max 0 (x 0 + x 1)) ≤ 1 + (zOfX (x 0) * zOfX (x 1)) ^ t +
      Real.exp (t * (x 0 + x 1)) ∧ 1 + (zOfX (x 0) * zOfX (x 1)) ^ t +
        Real.exp (t * (x 0 + x 1)) ≤ 3 * Real.exp (t * max 0 (x 0 + x 1)) := by
  have hz0 := Real.rpow_nonneg (mul_pos (zOfX_pos (x 0)) (zOfX_pos (x 1))).le t
  have hz1 := Real.rpow_le_one (mul_pos (zOfX_pos (x 0)) (zOfX_pos (x 1))).le (by
    nlinarith [zOfX_pos (x 0), zOfX_lt_one (x 0), zOfX_pos (x 1), zOfX_lt_one (x 1)]) ht
  refine ⟨?_, by linarith [Real.one_le_exp (mul_nonneg ht (le_max_left 0 (x 0 + x 1))),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right 0 (x 0 + x 1)) ht)]⟩
  rcases le_total 0 (x 0 + x 1) with hx | hx <;> [rw [max_eq_right hx];
    rw [max_eq_left hx, mul_zero, Real.exp_zero]] <;> linarith [Real.exp_pos (t * (x 0 + x 1))]

/-- Exact $s$-$t$ crossing symmetry of `toyGFFCorrelator`. -/
theorem toyGFFCorrelator_crossing (Δ : ℝ) (x : R2) :
    toyGFFCorrelator Δ x = Real.exp (Δ * (x 0 + x 1)) * toyGFFCorrelator Δ (-x) := by
  have hz t : zOfX t = Real.exp t * zOfX (-t) := by rw [zOfX_neg, one_sub_zOfX, zOfX_apply]; ring
  have hprod : (zOfX (x 0) * zOfX (x 1)) ^ Δ =
      Real.exp (Δ * (x 0 + x 1)) * (zOfX ((-x) 0) * zOfX ((-x) 1)) ^ Δ := by
    simp only [PiLp.neg_apply]; rw [hz (x 0), hz (x 1), show Real.exp (x 0) * zOfX (-x 0) *
      (Real.exp (x 1) * zOfX (-x 1)) = Real.exp (x 0 + x 1) * (zOfX (-x 0) * zOfX (-x 1)) by
      (rw [Real.exp_add]; ring), Real.mul_rpow (Real.exp_pos _).le (mul_pos (zOfX_pos _)
      (zOfX_pos _)).le, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm _ Δ]
  have h1 : Real.exp (Δ * (x 0 + x 1)) * Real.exp (Δ * ((-x) 0 + (-x) 1)) = 1 := by
    simp only [PiLp.neg_apply, ← Real.exp_add]
    rw [show Δ * (x 0 + x 1) + Δ * (-x 0 + -x 1) = 0 by ring, Real.exp_zero]
  rw [toyGFFCorrelator_def, toyGFFCorrelator_def, mul_add (Real.exp _), mul_add (Real.exp _),
    ← hprod, h1]; ring

/-- Sharp rate function limit $\lim_{\Delta \to \infty} \Delta^{-1} \log \mathcal{G}_\Delta
(\boldsymbol{x}) = \max(0, x_0 + x_1)$ for `toyGFFCorrelator`. -/
theorem toyGFFCorrelator_rate_tendsto (x : R2) : Tendsto
    (fun Δ : ℝ ↦ Δ⁻¹ * Real.log (toyGFFCorrelator Δ x)) atTop (𝓝 (max 0 (x 0 + x 1))) := by
  have hhi : Tendsto (fun Δ : ℝ ↦ max 0 (x 0 + x 1) + Δ⁻¹ * Real.log 3)
      atTop (𝓝 (max 0 (x 0 + x 1))) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const (Real.log 3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δ hΔ
  · have hl := (Real.log_le_log (Real.exp_pos _) (gffExpMaxBounds hΔ.le x).1).trans_eq'
      (Real.log_exp _)
    exact (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hΔ.le)).trans_eq' (by field_simp [hΔ.ne'])
  · have hl := Real.log_le_log (toyGFFCorrelator_pos Δ x) (gffExpMaxBounds hΔ.le x).2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
    exact (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hΔ.le)).trans_eq
      (by field_simp [hΔ.ne']; ring)

/-! ### 2. Finite-L GFF correlator, trinomial identity, and crossing symmetry -/

/-- Exact finite-$L$ GFF four-point correlator (`main.tex:1344-1349`). -/
noncomputable def gffCorrelator (L : ℕ) (Δφ u v : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℝ) ^ 2) * (u / v) ^ (Δφ * k) *
    ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) ^ 2) * v ^ (Δφ * j)

theorem gffCorrelator_def (L : ℕ) (Δφ u v : ℝ) : gffCorrelator L Δφ u v =
    ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℝ) ^ 2) * (u / v) ^ (Δφ * k) *
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) ^ 2) * v ^ (Δφ * j) := by rfl

theorem gffCorrelator_nonneg (L : ℕ) (Δφ : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ gffCorrelator L Δφ u v := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
  (Real.rpow_nonneg (div_nonneg hu hv) _)) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma mul_eq_multinomial {L a b x : ℕ} (hab : a + b ≤ L)
    (hx : x * (a.factorial * b.factorial * (L - a - b).factorial) = L.factorial) :
    x = Nat.multinomial Finset.univ ![a, b, L - a - b] := by
  have h := Nat.multinomial_spec Finset.univ ![a, b, L - a - b]
  rw [Fin.sum_univ_three, Fin.prod_univ_three] at h; dsimp at h
  rw [show a + b + (L - a - b) = L by omega, mul_comm _ (Nat.multinomial _ _), ← hx] at h
  exact (Nat.mul_right_cancel (by positivity) h).symm

private lemma sum_triangle_multinomial {M : Type*} [AddCommMonoid M] (L : ℕ)
    (F : ℕ → ℕ → ℕ → M) : ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (k + 1),
      F (L.choose k * k.choose j) j (k - j) = ∑ a ∈ Finset.range (L + 1),
      ∑ b ∈ Finset.range (L + 1 - a), F (Nat.multinomial Finset.univ ![a, b, L - a - b]) a b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.1⟩)
    (fun _ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
    (fun _ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
    (fun ⟨_, _⟩ h ↦ Sigma.ext (by simp at h; dsimp; omega) (heq_of_eq rfl))
    (fun ⟨_, _⟩ h ↦ Sigma.ext rfl (heq_of_eq (by simp at h; dsimp; omega))) fun ⟨k, j⟩ h ↦ ?_
  simp only [Finset.mem_sigma, Finset.mem_range] at h; dsimp only
  rw [mul_eq_multinomial (L := L) (a := j) (b := k - j) (x := L.choose k * k.choose j) (by omega)
    (by have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ k by omega)
        rw [show L - j - (k - j) = L - k by omega]
        linear_combination h2 * L.choose k * (L - k).factorial +
          Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp h.1))]

/-- Symmetric trinomial expansion of `gffCorrelator L Δφ u v` for `u > 0, v > 0`. -/
theorem gffCorrelator_eq_trinomial (L : ℕ) (Δφ : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    gffCorrelator L Δφ u v = ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1 - a),
      ((Nat.multinomial Finset.univ ![a, b, L - a - b] : ℝ) ^ 2) *
        u ^ (Δφ * a) * (u / v) ^ (Δφ * b) := by
  rw [gffCorrelator_def]; simp_rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_).trans
    (sum_triangle_multinomial L fun c a b ↦ (c : ℝ) ^ 2 * u ^ (Δφ * a) * (u / v) ^ (Δφ * b))
  have hpow : (u / v) ^ (Δφ * (k : ℝ)) * v ^ (Δφ * (j : ℝ)) =
      u ^ (Δφ * (j : ℝ)) * (u / v) ^ (Δφ * ((k - j : ℕ) : ℝ)) := by
    rw [show (k : ℝ) = (j : ℝ) + ((k - j : ℕ) : ℝ) by (rw [← Nat.cast_add, Nat.add_sub_of_le
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]), mul_add, Real.rpow_add (div_pos hu hv),
      mul_right_comm ((u / v) ^ _), ← Real.mul_rpow (div_pos hu hv).le hv.le,
      div_mul_cancel₀ _ hv.ne', mul_comm]
  push_cast; rw [show (L.choose k : ℝ) ^ 2 * (u / v) ^ (Δφ * k) * ((k.choose j : ℝ) ^ 2 *
    v ^ (Δφ * j)) = ((L.choose k : ℝ) * k.choose j) ^ 2 * ((u / v) ^ (Δφ * k) * v ^ (Δφ * j)) by
    ring, hpow]; ring

/-- Exact $s$-$t$ crossing symmetry of `gffCorrelator`. -/
theorem gffCorrelator_crossing (L : ℕ) (Δφ : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    gffCorrelator L Δφ u v = (u / v) ^ (Δφ * L) * gffCorrelator L Δφ v u := by
  rw [gffCorrelator_eq_trinomial L Δφ hu hv, gffCorrelator_eq_trinomial L Δφ hv hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haL := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha); rw [Finset.mul_sum,
    ← Finset.sum_range_reflect (fun b ↦ (u / v) ^ (Δφ * (L : ℝ)) * (((Nat.multinomial Finset.univ
      ![a, b, L - a - b] : ℝ) ^ 2) * v ^ (Δφ * (a : ℝ)) * (v / u) ^ (Δφ * (b : ℝ)))) (L + 1 - a)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_lt := Finset.mem_range.mp hb; have huv : 0 < u / v := div_pos hu hv
  have hpow : (u / v) ^ (Δφ * (L : ℝ)) * (v ^ (Δφ * (a : ℝ)) * (v / u) ^
      (Δφ * ((L - a - b : ℕ) : ℝ))) = u ^ (Δφ * (a : ℝ)) * (u / v) ^ (Δφ * (b : ℝ)) := by
    rw [← inv_div u v, Real.inv_rpow huv.le, ← Real.rpow_neg huv.le, mul_comm (v ^ _), ← mul_assoc,
      ← Real.rpow_add huv, Nat.cast_sub (by omega), Nat.cast_sub haL, show Δφ * (L : ℝ) +
        -(Δφ * ((L : ℝ) - a - b)) = Δφ * a + Δφ * b by ring, Real.rpow_add huv,
      mul_right_comm _ _ (v ^ _), ← Real.mul_rpow huv.le hv.le, div_mul_cancel₀ _ hv.ne']
  rw [show L + 1 - a - 1 - b = L - a - b by omega, show L - a - (L - a - b) = b by omega,
    show Nat.multinomial Finset.univ ![a, L - a - b, b] = Nat.multinomial Finset.univ
      ![a, b, L - a - b] by (rw [Nat.multinomial_univ_three, Nat.multinomial_univ_three,
        show a + (L - a - b) + b = a + b + (L - a - b) by omega]; ring_nf),
    mul_assoc _ (u ^ _), ← hpow]; ring

theorem gffCorrelator_selfDual_ge_one (L : ℕ) (Δφ : ℝ) :
    1 ≤ gffCorrelator L Δφ (1 / 4) (1 / 4) := by
  rw [gffCorrelator_def]; exact le_trans (by simp) (Finset.single_le_sum (f := fun k : ℕ ↦
    ((L.choose k : ℝ) ^ 2) * ((1 / 4 : ℝ) / (1 / 4)) ^ (Δφ * k) * ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) ^ 2) * (1 / 4 : ℝ) ^ (Δφ * j)) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.succ_pos L)))

theorem gffCorrelator_selfDual_pos (L : ℕ) (Δφ : ℝ) : 0 < gffCorrelator L Δφ (1 / 4) (1 / 4) :=
  lt_of_lt_of_le zero_lt_one (gffCorrelator_selfDual_ge_one L Δφ)

/-- Exact trinomial expansion `(x + y + z)^L = ∑_{a+b+c=L} \binom{L}{a,b,c} x^a y^b z^c`. -/
theorem trinomial_sum_eq_pow (L : ℕ) (x y z : ℝ) :
    ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1 - a),
      (Nat.multinomial Finset.univ ![a, b, L - a - b] : ℝ) * x ^ a * y ^ b * z ^ (L - a - b) =
      (x + y + z) ^ L := by
  rw [add_assoc, (Commute.all x (y + z)).add_pow L]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haL := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hr : L - a + 1 = L + 1 - a := by omega
  rw [(Commute.all y z).add_pow (L - a), hr, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbL : b ≤ L - a := by rw [← hr] at hb; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hm : (L.choose a : ℝ) * ((L - a).choose b : ℝ) =
      (Nat.multinomial Finset.univ ![a, b, L - a - b] : ℝ) := by
    exact_mod_cast mul_eq_multinomial (by omega : a + b ≤ L) (by
      rw [show L.choose a * (L - a).choose b * (a.factorial * b.factorial * (L - a - b).factorial) =
        L.choose a * a.factorial * ((L - a).choose b * b.factorial * (L - a - b).factorial) by ring,
        Nat.choose_mul_factorial_mul_factorial hbL, Nat.choose_mul_factorial_mul_factorial haL])
  rw [← hm]; ring

/-- Cauchy-Schwarz and $L^2$-vs-$L^1$ bounds on any nonnegative trinomial array `q a b`. -/
theorem trinomial_sum_sq_bounds {L : ℕ} {q : ℕ → ℕ → ℝ} (hq : ∀ a ≤ L, ∀ b ≤ L - a, 0 ≤ q a b) :
    (∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1 - a), q a b) ^ 2 / ((L + 1 : ℝ) ^ 2) ≤
        ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1 - a), q a b ^ 2 ∧
      ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1 - a), q a b ^ 2 ≤
        (∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1 - a), q a b) ^ 2 := by
  let s := (Finset.range (L + 1)).sigma (fun a ↦ Finset.range (L + 1 - a))
  rw [Finset.sum_sigma' _ _ q, Finset.sum_sigma' _ _ (fun a b ↦ q a b ^ 2)]
  have hcard : (s.card : ℝ) ≤ (L + 1 : ℝ) ^ 2 := by
    norm_cast
    rw [Finset.card_sigma]
    simp_rw [Finset.card_range]
    exact (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _).trans_eq (by simp [sq])
  have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun p ↦ q p.1 p.2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs0
  have hcs : (∑ p ∈ s, q p.1 p.2) ^ 2 ≤ (L + 1 : ℝ) ^ 2 * ∑ p ∈ s, q p.1 p.2 ^ 2 :=
    hcs0.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine ⟨(div_le_iff₀ (by positivity : (0 : ℝ) < (L + 1 : ℝ) ^ 2)).mpr
    (hcs.trans_eq (mul_comm _ _)), Finset.sum_sq_le_sq_sum_of_nonneg fun p hp ↦ ?_⟩
  simp only [Finset.mem_sigma, Finset.mem_range] at hp; exact hq p.1 (by omega) p.2 (by omega)

theorem gffCorrelator_trinomial_bounds (L : ℕ) (Δφ : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (1 + u ^ (Δφ / 2) + (u / v) ^ (Δφ / 2)) ^ (2 * L) / ((L + 1 : ℝ) ^ 2) ≤ gffCorrelator L Δφ u v ∧
      gffCorrelator L Δφ u v ≤ (1 + u ^ (Δφ / 2) + (u / v) ^ (Δφ / 2)) ^ (2 * L) := by
  let q : ℕ → ℕ → ℝ := fun a b ↦ (Nat.multinomial Finset.univ ![a, b, L - a - b] : ℝ) *
    (u ^ (Δφ / 2)) ^ a * ((u / v) ^ (Δφ / 2)) ^ b * (1 : ℝ) ^ (L - a - b)
  have hsum : ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1 - a), q a b =
      (1 + u ^ (Δφ / 2) + (u / v) ^ (Δφ / 2)) ^ L := by simpa only [q] using
    (trinomial_sum_eq_pow L (u ^ (Δφ / 2)) ((u / v) ^ (Δφ / 2)) 1).trans (by ring)
  have hrp {w : ℝ} (hw : 0 < w) (n : ℕ) : ((w ^ (Δφ / 2)) ^ n) ^ 2 = w ^ (Δφ * (n : ℝ)) := by
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hw.le, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hw.le]; congr 1; push_cast; ring
  have hsum_sq : ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1 - a), q a b ^ 2 =
      gffCorrelator L Δφ u v := by
    rw [gffCorrelator_eq_trinomial L Δφ hu hv]; refine Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [q]; rw [one_pow, mul_one, mul_pow, mul_pow, hrp hu a, hrp (div_pos hu hv) b]
  have hb := trinomial_sum_sq_bounds (L := L) (q := q) fun _ _ _ _ ↦ by dsimp [q]; positivity
  rwa [hsum, hsum_sq, ← pow_mul, mul_comm L 2] at hb

theorem gffCorrelator_selfDual_bounds (L : ℕ) (Δφ : ℝ) :
    (2 + (2 : ℝ) ^ (-Δφ)) ^ (2 * L) / ((L + 1 : ℝ) ^ 2) ≤ gffCorrelator L Δφ (1 / 4) (1 / 4) ∧
      gffCorrelator L Δφ (1 / 4) (1 / 4) ≤ (2 + (2 : ℝ) ^ (-Δφ)) ^ (2 * L) := by
  have hb := gffCorrelator_trinomial_bounds L Δφ (u := 1 / 4) (v := 1 / 4) (by norm_num)
    (by norm_num)
  have h14 : (1 / 4 : ℝ) ^ (Δφ / 2) = (2 : ℝ) ^ (-Δφ) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  rwa [div_self (by norm_num), Real.one_rpow, h14,
    show 1 + (2 : ℝ) ^ (-Δφ) + 1 = 2 + (2 : ℝ) ^ (-Δφ) by ring] at hb

/-! ### 3. Genuine `CrossingCorrelator ((L : ℝ) * Δφ)` and torus characteristic function -/

/-- Radial cross-ratio coordinate $z(r) = 4 r / (1 + r)^2$ on $(0, 1)$. -/
noncomputable def zRadial (r : ℝ) : ℝ := 4 * r / (1 + r) ^ 2

theorem zRadial_apply (r : ℝ) : zRadial r = 4 * r / (1 + r) ^ 2 := by rfl

theorem zRadial_pos {r : ℝ} (hr : r ∈ Ioo 0 1) : 0 < zRadial r :=
  div_pos (by linarith [hr.1]) (sq_pos_of_pos (by linarith [hr.1]))

private lemma one_sub_zRadial {r : ℝ} (hr : r ≠ -1) :
    1 - zRadial r = (1 - r) ^ 2 / (1 + r) ^ 2 := by
  rw [zRadial_apply, one_sub_div (pow_ne_zero 2 (fun h0 ↦ hr (by linarith)))]; congr 1; ring

theorem zRadial_lt_one {r : ℝ} (hr : r ∈ Ioo 0 1) : zRadial r < 1 := by
  rw [← sub_pos, one_sub_zRadial (by linarith [hr.1])]
  exact div_pos (by nlinarith [hr.2]) (by nlinarith [hr.1])

theorem zRadial_div_one_sub {r : ℝ} (hr : r ∈ Ioo 0 1) :
    zRadial r / (1 - zRadial r) = chiOfRho r := by
  rw [one_sub_zRadial (by linarith [hr.1]), zRadial_apply, chiOfRho_apply]
  field_simp [(by linarith [hr.1] : 1 + r ≠ 0), (by linarith [hr.2] : 1 - r ≠ 0)]

private lemma zRadial_eq_chi_div {r : ℝ} (hr : r ∈ Ioo 0 1) :
    zRadial r = chiOfRho r / (1 + chiOfRho r) := by
  rw [eq_div_iff (by linarith [chiOfRho_pos hr]), zRadial_apply, chiOfRho_apply]
  field_simp [(by linarith [hr.1] : 1 + r ≠ 0), (by linarith [hr.2] : 1 - r ≠ 0)]; ring

@[simp] theorem zRadial_rhoStar : zRadial rhoStar = 1 / 2 := by
  rw [zRadial_eq_chi_div rhoStar_mem_Ioo, chiOfRho_rhoStar]; norm_num

theorem zRadial_rhoHat {r : ℝ} (hr : r ∈ Ioo 0 1) : zRadial (rhoHat r) = 1 - zRadial r := by
  rw [zRadial_eq_chi_div (rhoHat_mem_Ioo hr), zRadial_eq_chi_div hr, chiOfRho_rhoHat hr]
  have hp := chiOfRho_pos hr; have h1 : 1 + (chiOfRho r)⁻¹ ≠ 0 := by positivity
  have h2 : 1 + chiOfRho r ≠ 0 := by positivity
  field_simp [hp.ne', h1, h2]; ring

@[simp] theorem zRadial_rhoOfX (x : ℝ) : zRadial (rhoOfX x) = zOfX x := by
  rw [zRadial_eq_chi_div (rhoOfX_mem_Ioo x), chiOfRho_rhoOfX, zOfX_apply]

private noncomputable def oneSubNegPowCoeff (a : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval a / (n.factorial : ℝ)

private lemma oneSubNegPowCoeff_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ oneSubNegPowCoeff a n := by
  refine div_nonneg (Nat.rec (by simp [ascPochhammer_zero]) (fun k ih ↦ ?_) n) (by positivity)
  rw [ascPochhammer_succ_eval]
  exact mul_nonneg ih (by positivity)

private lemma one_sub_mem_slitPlane_gff {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ∈ slitPlane :=
  mem_slitPlane_iff.mpr <| Or.inl <| by
    have := (le_abs_self z.re).trans (abs_re_le_norm z); simp only [sub_re, one_re]; linarith

private lemma hasSum_oneSubNegPowCoeff_complex (a : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (oneSubNegPowCoeff a n : ℂ) * z ^ n) ((1 - z) ^ (-(a : ℂ))) := by
  have hd {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (c : ℂ) :
      HasDerivAt (fun u : ℂ ↦ (1 - u) ^ c) (-c * (1 - w) ^ (c - 1)) w :=
    (((hasDerivAt_id' w).const_sub 1).cpow_const
      (one_sub_mem_slitPlane_gff (by simpa using hw))).congr_deriv (by ring)
  have hiter : ∀ k w, w ∈ Metric.ball (0 : ℂ) 1 → iteratedDeriv k (fun u : ℂ ↦ (1 - u) ^
      (-(a : ℂ))) w = (ascPochhammer ℂ k).eval (a : ℂ) * (1 - w) ^ (-((a : ℂ) + k)) := by
    intro k; induction k with
    | zero => intros; simp [ascPochhammer_zero]
    | succ k ih => intro w hw; rw [iteratedDeriv_succ, (Filter.eventuallyEq_of_mem
        (Metric.isOpen_ball.mem_nhds hw) ih).deriv_eq, ((hd hw _).const_mul _).deriv,
        ascPochhammer_succ_eval, Nat.cast_succ,
        show -((a : ℂ) + k) - 1 = -((a : ℂ) + (k + 1)) by ring]; ring
  have hofR (k : ℕ) :
      (ascPochhammer ℂ k).eval (a : ℂ) = (((ascPochhammer ℝ k).eval a : ℝ) : ℂ) := by
    induction k with
    | zero => simp [ascPochhammer_zero]
    | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; rfl
  refine (hasSum_taylorSeries_on_ball (fun w hw ↦
    (hd hw _).differentiableAt.differentiableWithinAt)
    (by simpa [Metric.mem_ball, dist_zero_right] using hz)).congr_fun fun n ↦ by
    rw [hiter n 0 (Metric.mem_ball_self one_pos), sub_zero, sub_zero, one_cpow, mul_one, hofR,
      oneSubNegPowCoeff, smul_eq_mul, smul_eq_mul]; push_cast; ring

private noncomputable def torusComplex (s c r φ : ℝ) : ℂ := (((4 * r) ^ c : ℝ) : ℂ) *
  exp (I * ((c * φ : ℝ) : ℂ)) * (1 + (s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ)))) ^ (-(2 * c : ℂ))

/-- Complex torus cross-ratio phase $\chi_{\mathrm{T}}(c, \varphi)$. -/
noncomputable def gffChiPhase (c φ : ℝ) : ℂ := torusComplex (-1) c rhoStar φ

/-- Complex torus cross-ratio phase $z_{\mathrm{T}}(c, \varphi)$. -/
noncomputable def gffZPhase (c φ : ℝ) : ℂ := torusComplex 1 c rhoStar φ

theorem gffChiPhase_def (c φ : ℝ) : gffChiPhase c φ = (((4 * rhoStar) ^ c : ℝ) : ℂ) *
    exp (I * ((c * φ : ℝ) : ℂ)) * (1 - (rhoStar : ℂ) * exp (I * (φ : ℂ))) ^ (-(2 * c : ℂ)) := by
  simp [gffChiPhase, torusComplex, sub_eq_add_neg, mul_assoc]

theorem gffZPhase_def (c φ : ℝ) : gffZPhase c φ = (((4 * rhoStar) ^ c : ℝ) : ℂ) *
    exp (I * ((c * φ : ℝ) : ℂ)) * (1 + (rhoStar : ℂ) * exp (I * (φ : ℂ))) ^ (-(2 * c : ℂ)) := by
  simp [gffZPhase, torusComplex]

@[simp] theorem gffChiPhase_zero_left (φ : ℝ) : gffChiPhase 0 φ = 1 := by simp [gffChiPhase_def]
@[simp] theorem gffZPhase_zero_left (φ : ℝ) : gffZPhase 0 φ = 1 := by simp [gffZPhase_def]

private lemma norm_circle_mul_exp {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖(r : ℂ) * exp (I * (φ : ℂ))‖ = r := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hr, mul_comm I, norm_exp_ofReal_mul_I, mul_one]

private lemma circle_one_add_re_pos {s r : ℝ} (hs : |s| ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    0 < (1 + (s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ)))).re := by
  have hw : ‖(s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ)))‖ ≤ r := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_circle_mul_exp hr0]
    exact mul_le_of_le_one_left hr0 hs
  have := (neg_le_abs ((s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ)))).re).trans (abs_re_le_norm _)
  simp only [add_re, one_re]; linarith

private lemma circle_one_add_ne_zero {s r : ℝ} (hs : |s| ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    1 + (s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ))) ≠ 0 := fun h0 ↦
  (circle_one_add_re_pos hs hr0 hr1 φ).ne' (by rw [h0, zero_re])

private lemma rpow_neg_two_eq {r s c : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (4 * r) ^ c * s ^ (-2 * c) = (4 * r / s ^ 2) ^ c := by
  rw [show s ^ (-2 * c) = (s ^ 2) ^ (-c) by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs.le]; congr 1; push_cast; ring,
    Real.rpow_neg (sq_nonneg _), ← Real.inv_rpow (sq_nonneg _),
    ← Real.mul_rpow (by positivity) (inv_nonneg.mpr (sq_nonneg _)), div_eq_mul_inv]

private lemma torusComplex_mul_add {s : ℝ} (hs : |s| ≤ 1) (c₁ c₂ : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (φ : ℝ) :
    torusComplex s c₁ r φ * torusComplex s c₂ r φ = torusComplex s (c₁ + c₂) r φ := by
  rw [torusComplex, torusComplex, torusComplex, mul_mul_mul_comm _ ((1 + _) ^ _),
    mul_mul_mul_comm (((4 * r) ^ c₁ : ℝ) : ℂ), ← ofReal_mul, ← Real.rpow_add (by positivity),
    ← exp_add, ← cpow_add _ _ (circle_one_add_ne_zero hs hr0.le hr1 φ)]
  congr 2 <;> [congr 1; skip] <;> push_cast <;> ring

theorem gffChiPhase_mul_add (c₁ c₂ φ : ℝ) :
    gffChiPhase c₁ φ * gffChiPhase c₂ φ = gffChiPhase (c₁ + c₂) φ :=
  torusComplex_mul_add (s := -1) (by norm_num) c₁ c₂ rhoStar_pos rhoStar_lt_one φ

theorem gffZPhase_mul_add (c₁ c₂ φ : ℝ) :
    gffZPhase c₁ φ * gffZPhase c₂ φ = gffZPhase (c₁ + c₂) φ :=
  torusComplex_mul_add (s := 1) (by norm_num) c₁ c₂ rhoStar_pos rhoStar_lt_one φ

private lemma norm_torusComplex_eq {s : ℝ} (hs : |s| ≤ 1) (c φ : ℝ) :
    ‖torusComplex s c rhoStar φ‖ =
      (4 * rhoStar / ‖1 + (s : ℂ) * ((rhoStar : ℂ) * exp (I * (φ : ℂ)))‖ ^ 2) ^ c := by
  have hw := circle_one_add_ne_zero hs rhoStar_pos.le rhoStar_lt_one φ
  have h4r : 0 ≤ 4 * rhoStar := mul_nonneg (by norm_num) rhoStar_pos.le
  rw [torusComplex, norm_mul, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h4r _), show -(2 * (c : ℂ)) = ((-2 * c : ℝ) : ℂ) by
      push_cast; ring, cpow_def_of_ne_zero hw, norm_exp, mul_re, log_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw),
    rpow_neg_two_eq rhoStar_pos (norm_pos_iff.mpr hw)]

private lemma norm_torusComplex_le_one {s : ℝ} (hs : |s| ≤ 1) {c : ℝ} (hc : 0 ≤ c) (φ : ℝ) :
    ‖torusComplex s c rhoStar φ‖ ≤ 1 := by
  set z : ℂ := (s : ℂ) * ((rhoStar : ℂ) * exp (I * (φ : ℂ)))
  have hw : 1 - rhoStar ≤ ‖1 + z‖ := by
    have hns : ‖z‖ ≤ rhoStar := by rw [norm_mul, norm_real, Real.norm_eq_abs,
      norm_circle_mul_exp rhoStar_pos.le]; exact mul_le_of_le_one_left rhoStar_pos.le hs
    have := norm_sub_norm_le (1 : ℂ) (-z); rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have h4r : 0 ≤ 4 * rhoStar := mul_nonneg (by norm_num) rhoStar_pos.le
  rw [norm_torusComplex_eq hs, ← Real.one_rpow c, ← chiOfRho_rhoStar, chiOfRho_apply]
  exact Real.rpow_le_rpow (div_nonneg h4r (sq_nonneg _)) (div_le_div_of_nonneg_left h4r
    (sq_pos_of_pos (sub_pos.mpr rhoStar_lt_one)) (sq_le_sq' (by linarith [rhoStar_lt_one]) hw)) hc

theorem norm_gffChiPhase_le_one {c : ℝ} (hc : 0 ≤ c) (φ : ℝ) : ‖gffChiPhase c φ‖ ≤ 1 :=
  norm_torusComplex_le_one (s := -1) (by norm_num) hc φ

theorem norm_gffZPhase_le_one {c : ℝ} (hc : 0 ≤ c) (φ : ℝ) : ‖gffZPhase c φ‖ ≤ 1 :=
  norm_torusComplex_le_one (s := 1) (by norm_num) hc φ

theorem norm_gffZPhase_le_two_thirds {c : ℝ} (hc : 0 ≤ c) {φ : ℝ} (hφ : |φ| ≤ 1) :
    ‖gffZPhase c φ‖ ≤ (2 / 3 : ℝ) ^ c := by
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc <| by
    have := Real.pi_gt_three; rcases abs_le.mp hφ with ⟨_, _⟩; exact ⟨by linarith, by linarith⟩
  have h6 : 1 + rhoStar ^ 2 = 6 * rhoStar := by
    rw [rhoStar_def]; nlinarith [Real.sq_sqrt zero_le_two]
  have hsq : 6 * rhoStar ≤ ‖1 + (1 : ℂ) * ((rhoStar : ℂ) * exp (I * (φ : ℂ)))‖ ^ 2 := by
    rw [one_mul, ← normSq_eq_norm_sq, normSq_apply]; simp only [mul_comm I, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
      I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    nlinarith [Real.cos_sq_add_sin_sq φ, mul_nonneg rhoStar_pos.le hcos]
  have h4r : 0 ≤ 4 * rhoStar := mul_nonneg (by norm_num) rhoStar_pos.le
  rw [gffZPhase, norm_torusComplex_eq (by norm_num)]
  exact Real.rpow_le_rpow (div_nonneg h4r (sq_nonneg _)) ((div_le_div_of_nonneg_left h4r
    (mul_pos (by norm_num) rhoStar_pos) hsq).trans_eq
    (by field_simp [rhoStar_ne_zero]; norm_num)) hc

/-- Asymptotic phase limit $\chi_{\mathrm{T}}(c s_n, a / s_n) \to e^{i \sqrt{2} c a}$
for any $s_n \to +\infty$. -/
theorem tendsto_gffChiPhase_mul_div (c a : ℝ) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) : Tendsto
    (fun n ↦ gffChiPhase (c * s n) (a / s n)) atTop (𝓝 (exp (I * ((√2 * c * a : ℝ) : ℂ)))) := by
  let ψ : ℝ → ℂ := fun φ ↦ ((Real.log (4 * rhoStar) : ℝ) : ℂ) + I * (φ : ℂ) -
    2 * log (1 - (rhoStar : ℂ) * exp (I * (φ : ℂ)))
  have hre (φ : ℝ) : 0 < (1 - (rhoStar : ℂ) * exp (I * (φ : ℂ))).re := by
    simpa [sub_eq_add_neg] using
      circle_one_add_re_pos (s := -1) (by norm_num) rhoStar_pos.le rhoStar_lt_one φ
  have hexp (u φ : ℝ) : gffChiPhase u φ = exp ((u : ℂ) * ψ φ) := by
    rw [gffChiPhase_def, cpow_def_of_ne_zero (fun h ↦ by have := hre φ; simp [h] at this),
      Real.rpow_def_of_pos (mul_pos (by norm_num) rhoStar_pos), ofReal_exp, ← exp_add, ← exp_add]
    congr 1; dsimp [ψ]; push_cast; ring
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]
    simp only [mul_zero, exp_zero, mul_one, add_zero]
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_log (sub_pos.mpr rhoStar_lt_one).le]
    norm_cast
    rw [← Real.log_rpow (sub_pos.mpr rhoStar_lt_one), Real.rpow_two,
      ← Real.log_div (mul_pos (by norm_num) rhoStar_pos).ne'
        (pow_ne_zero 2 (sub_pos.mpr rhoStar_lt_one).ne'),
      ← chiOfRho_apply, chiOfRho_rhoStar, Real.log_one]
  by_cases ha : a = 0
  · subst ha; simp [hexp, hψ0]
  · have hne : (1 : ℂ) - rhoStar ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast rhoStar_lt_one.ne')
    have hsrC : (1 : ℂ) + rhoStar = (√2 : ℂ) * (1 - rhoStar) := by
      exact_mod_cast (show (1 : ℝ) + rhoStar = √2 * (1 - rhoStar) by
        rw [rhoStar_def]; nlinarith [Real.sq_sqrt zero_le_two])
    have hd : HasDerivAt ψ (I * (√2 : ℂ)) 0 := by
      have hdw : HasDerivAt (fun φ : ℝ ↦ 1 - (rhoStar : ℂ) * exp (I * (φ : ℂ)))
          (-(I * (rhoStar : ℂ))) 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul I).cexp.const_mul (rhoStar : ℂ)
        refine (h1.const_sub (1 : ℂ)).congr_deriv ?_
        simp only [ofReal_zero, mul_zero, exp_zero, one_mul, ofReal_one, mul_one]; ring
      have hd1 : HasDerivAt (fun φ : ℝ ↦ ((Real.log (4 * rhoStar) : ℝ) : ℂ) + I * (φ : ℂ)) I 0 :=
        (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul I).const_add _).congr_deriv
          (by simp)
      refine (hd1.sub ((hdw.clog_real (mem_slitPlane_iff.mpr (Or.inl (hre 0)))).const_mul
        (2 : ℂ))).congr_deriv ?_
      simp only [ofReal_zero, mul_zero, exp_zero, mul_one]
      rw [show I - 2 * (-(I * (rhoStar : ℂ)) / (1 - (rhoStar : ℂ))) =
          I * ((1 : ℂ) + rhoStar) / (1 - rhoStar) by field_simp [hne]; ring,
        hsrC, ← mul_assoc, mul_div_cancel_right₀ _ hne]
    have ht0 : Tendsto (fun n ↦ a / s n) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul a,
      (hs.eventually_gt_atTop 0).mono fun n hn ↦ div_ne_zero ha hn.ne'⟩
    have hslope : Tendsto (fun n ↦ (((c * s n : ℝ) : ℂ) * ψ (a / s n))) atTop
        (𝓝 (((c * a : ℝ) : ℂ) * (I * (√2 : ℂ)))) := by
      refine ((hd.tendsto_slope_zero.comp ht0).const_mul ((c * a : ℝ) : ℂ)).congr' ?_
      filter_upwards [hs.eventually_gt_atTop 0] with n hn
      simp only [Function.comp_apply, sub_zero, zero_add, hψ0, real_smul,
        ofReal_inv, ofReal_div, ofReal_mul]
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      have hsC : (s n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [haC, hsC]
    have hexp_lim : Tendsto (fun n ↦ gffChiPhase (c * s n) (a / s n)) atTop
        (𝓝 (exp (((c * a : ℝ) : ℂ) * (I * (√2 : ℂ))))) := by
      refine (continuous_exp.continuousAt.tendsto.comp hslope).congr' ?_
      filter_upwards [hs.eventually_gt_atTop 0] with n _
      simp only [Function.comp_apply, hexp]
    exact hexp_lim.trans_eq (by congr 2; push_cast; ring)

private lemma torusComplex_mul_symm (b : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    (((16 * r ^ 2) ^ b : ℝ) : ℂ) * exp (I * ((2 * b * φ : ℝ) : ℂ)) *
        (1 - ((r ^ 2 : ℝ) : ℂ) * exp (I * ((2 * φ : ℝ) : ℂ))) ^ (-(2 * b : ℂ)) =
      torusComplex (-1) b r φ * torusComplex 1 b r φ := by
  dsimp [torusComplex]; set ζ : ℂ := (r : ℂ) * exp (I * (φ : ℂ))
  have h1 : 0 < (1 - ζ).re := by
    simpa [ζ, sub_eq_add_neg] using circle_one_add_re_pos (s := -1) (by norm_num) hr0 hr1 φ
  have h2 : 0 < (1 + ζ).re := by
    simpa [ζ] using circle_one_add_re_pos (s := 1) (by norm_num) hr0 hr1 φ
  have hn1 : 1 - ζ ≠ 0 := fun h ↦ by simp [h] at h1
  have hn2 : 1 + ζ ≠ 0 := fun h ↦ by simp [h] at h2
  have ha1 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1))
  have ha2 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2))
  have hcp : (1 - ζ ^ 2) ^ (-(2 * b : ℂ)) =
      (1 - ζ) ^ (-(2 * b : ℂ)) * (1 + ζ) ^ (-(2 * b : ℂ)) := by
    rw [cpow_def_of_ne_zero hn1, cpow_def_of_ne_zero hn2, cpow_def_of_ne_zero
      ((show 1 - ζ ^ 2 = (1 - ζ) * (1 + ζ) by ring) ▸ mul_ne_zero hn1 hn2), ← exp_add, ← add_mul,
      ← (log_mul_eq_add_log_iff hn1 hn2).mpr ⟨by linarith, by linarith⟩,
      show (1 - ζ) * (1 + ζ) = 1 - ζ ^ 2 by ring]
  rw [← (show ζ ^ 2 = ((r ^ 2 : ℝ) : ℂ) * exp (I * ((2 * φ : ℝ) : ℂ)) by
    dsimp [ζ]; rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf), hcp, sub_eq_add_neg 1 ζ]
  simp only [ofReal_one, ofReal_neg, neg_mul, one_mul]
  rw [mul_mul_mul_comm _ ((1 + -ζ) ^ _), mul_mul_mul_comm (((4 * r) ^ b : ℝ) : ℂ), ← ofReal_mul,
    ← Real.mul_rpow (by positivity) (by positivity), show 4 * r * (4 * r) = 16 * r ^ 2 by ring,
    ← exp_add]; congr 2; push_cast; ring_nf

private lemma torusComplex_zero_right (s c : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) (hs : 0 < 1 + s * r) :
    torusComplex s c r 0 = (((4 * r / (1 + s * r) ^ 2) ^ c : ℝ) : ℂ) := by
  dsimp [torusComplex]; simp only [mul_zero, ofReal_zero, exp_zero, mul_one]
  rw [← ofReal_one, ← ofReal_mul, ← ofReal_add, show -(2 * (c : ℂ)) = ((-2 * c : ℝ) : ℂ) by
    push_cast; ring, ← ofReal_cpow hs.le, ← ofReal_mul, rpow_neg_two_eq hr.1 hs]

private noncomputable def radWt (A a c : ℝ) (n : ℕ) : ℝ :=
  (A * a) ^ c * oneSubNegPowCoeff (2 * c) n * a ^ n

private lemma radWt_nonneg {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ radWt A a c n := mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hA ha) _)
  (oneSubNegPowCoeff_nonneg (by linarith) n)) (pow_nonneg ha _)

private noncomputable def gffLayerWeight (b c : ℝ) (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  (radWt 16 (rhoStar ^ 2) b q.1.1 * radWt 16 (rhoStar ^ 2) b q.1.2) *
    (((1 + (-1 : ℝ) ^ (q.2.1 + q.2.2)) / 2) * (radWt 4 rhoStar c q.2.1 * radWt 4 rhoStar c q.2.2))

private noncomputable def gffLayerPoint (b c : ℝ) (q : (ℕ × ℕ) × (ℕ × ℕ)) : R2 :=
  vec2 (2 * b + c + 2 * (q.1.1 : ℝ) + (q.2.1 : ℝ)) (2 * b + c + 2 * (q.1.2 : ℝ) + (q.2.2 : ℝ))

private lemma gffLayerWeight_nonneg {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (q : (ℕ × ℕ) × (ℕ × ℕ)) :
    0 ≤ gffLayerWeight b c q := by
  have hB n := radWt_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg rhoStar) hb n
  have hC n := radWt_nonneg (by norm_num : (0 : ℝ) ≤ 4) rhoStar_pos.le hc n
  refine mul_nonneg (mul_nonneg (hB _) (hB _)) (mul_nonneg ?_ (mul_nonneg (hC _) (hC _)))
  rcases neg_one_pow_eq_or (R := ℝ) (q.2.1 + q.2.2) with h | h <;> rw [h] <;> norm_num

private noncomputable def radialTerm (A a s c r φ : ℝ) (n : ℕ) : ℂ := ((-s : ℂ) ^ n) *
  (((radWt A a c n * (r / a) ^ (c + (n : ℝ)) : ℝ) : ℂ) * exp (I * (((c + (n : ℝ)) * φ : ℝ) : ℂ)))

private lemma hasSum_radialTerm (A a s c : ℝ) (hA : 0 ≤ A) (ha : 0 < a) (hs : s = -1 ∨ s = 1)
    {r : ℝ} (hr : r ∈ Ioo 0 1) (φ : ℝ) : HasSum (radialTerm A a s c r φ)
      ((((A * r) ^ c : ℝ) : ℂ) * exp (I * ((c * φ : ℝ) : ℂ)) *
        (1 + (s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ)))) ^ (-(2 * c : ℂ))) := by
  have hns : ‖-(s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ)))‖ < 1 := by
    rw [norm_mul, norm_neg, norm_real, norm_circle_mul_exp hr.1.le φ]
    rcases hs with rfl | rfl <;> simpa using hr.2
  refine (((hasSum_oneSubNegPowCoeff_complex (2 * c) hns).mul_left
    ((((A * r) ^ c : ℝ) : ℂ) * exp (I * ((c * φ : ℝ) : ℂ)))).congr_fun fun n ↦ ?_).trans_eq
    (by rw [neg_mul, sub_neg_eq_add]; congr 2; push_cast; ring)
  have hscale : radWt A a c n * (r / a) ^ (c + (n : ℝ)) =
      (A * r) ^ c * oneSubNegPowCoeff (2 * c) n * r ^ n := by
    dsimp [radWt]; rw [Real.rpow_add (div_pos hr.1 ha), Real.rpow_natCast, div_pow,
      show (A * a) ^ c * oneSubNegPowCoeff (2 * c) n * a ^ n * ((r / a) ^ c * (r ^ n / a ^ n)) =
        ((A * a) ^ c * (r / a) ^ c) * oneSubNegPowCoeff (2 * c) n * (a ^ n * (r ^ n / a ^ n)) by
        ring, ← Real.mul_rpow (mul_nonneg hA ha.le) (div_pos hr.1 ha).le, mul_assoc A a (r / a),
      mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ (pow_ne_zero _ ha.ne')]
  have hexp : exp (I * (((c + (n : ℝ)) * φ : ℝ) : ℂ)) =
      exp (I * ((c * φ : ℝ) : ℂ)) * exp ((n : ℂ) * (I * (φ : ℂ))) := by
    rw [← exp_add]; congr 1; push_cast; ring
  dsimp [radialTerm]; rw [hscale, mul_pow, mul_pow, ← exp_nat_mul, hexp]; push_cast; ring

private lemma summable_norm_radialTerm (A a s : ℝ) {c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hc : 0 ≤ c)
    (hs : s = -1 ∨ s = 1) {r : ℝ} (hr : r ∈ Ioo 0 1) (φ : ℝ) :
    Summable (fun n ↦ ‖radialTerm A a s c r φ n‖) := by
  refine (reCLM.hasSum (hasSum_radialTerm A a (-1) c hA ha (Or.inl rfl) hr 0)).summable.congr
    fun n ↦ ?_
  have hs1 : ‖(-s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hrw : 0 ≤ radWt A a c n * (r / a) ^ (c + (n : ℝ)) :=
    mul_nonneg (radWt_nonneg hA ha.le hc n) (Real.rpow_nonneg (div_pos hr.1 ha).le _)
  dsimp only [radialTerm]
  rw [norm_mul, norm_mul, norm_pow, hs1, one_pow, one_mul, norm_real, Real.norm_of_nonneg hrw,
    show ‖exp (I * (((c + (n : ℝ)) * φ : ℝ) : ℂ))‖ = 1 by rw [mul_comm, norm_exp_ofReal_mul_I]]
  simp

private lemma rpow_div_rhoStar_split {r b c : ℝ} (hr : 0 < r) (m n : ℕ) :
    (r / rhoStar) ^ (2 * b + c + 2 * (m : ℝ) + (n : ℝ)) =
      (r / rhoStar) ^ (2 * b + 2 * (m : ℝ)) * (r / rhoStar) ^ (c + (n : ℝ)) := by
  rw [← Real.rpow_add (div_pos hr rhoStar_pos)]; congr 1; ring

private noncomputable def gffIntegrand (r₀ r₁ φ₀ φ₁ : ℝ) (h : R2) : ℂ :=
  (((r₀ / rhoStar) ^ (h 0) * (r₁ / rhoStar) ^ (h 1) : ℝ) : ℂ) *
    exp (I * ((φ₀ * h 0 + φ₁ * h 1 : ℝ) : ℂ))

private lemma hasSum_gffLayer_complex {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) {r₀ r₁ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 1) (hr₁ : r₁ ∈ Ioo 0 1) (φ₀ φ₁ : ℝ) :
    HasSum (fun q ↦ ((gffLayerWeight b c q : ℝ) : ℂ) *
        gffIntegrand r₀ r₁ φ₀ φ₁ (gffLayerPoint b c q))
      ((torusComplex (-1) b r₀ φ₀ * torusComplex 1 b r₀ φ₀ *
          (torusComplex (-1) b r₁ φ₁ * torusComplex 1 b r₁ φ₁)) *
        ((torusComplex (-1) c r₀ φ₀ * torusComplex (-1) c r₁ φ₁ +
          torusComplex 1 c r₀ φ₀ * torusComplex 1 c r₁ φ₁) / 2)) := by
  have hr2 {r : ℝ} (hr : r ∈ Ioo 0 1) : r ^ 2 ∈ Ioo 0 1 :=
    ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hBsum {r : ℝ} (hr : r ∈ Ioo 0 1) (φ : ℝ) :
      HasSum (radialTerm 16 (rhoStar ^ 2) (-1) b (r ^ 2) (2 * φ))
        (torusComplex (-1) b r φ * torusComplex 1 b r φ) :=
    (hasSum_radialTerm 16 (rhoStar ^ 2) (-1) b (by norm_num) (sq_pos_of_pos rhoStar_pos)
      (Or.inl rfl) (hr2 hr) (2 * φ)).trans_eq <| by
        rw [← torusComplex_mul_symm b hr.1.le hr.2 φ, sub_eq_add_neg,
          show b * (2 * φ) = 2 * b * φ by ring]; simp
  have hBnorm {r : ℝ} (hr : r ∈ Ioo 0 1) (φ : ℝ) := summable_norm_radialTerm 16 (rhoStar ^ 2) (-1)
    (by norm_num) (sq_pos_of_pos rhoStar_pos) hb (Or.inl rfl) (hr2 hr) (2 * φ)
  have hCn s (hs : s = -1 ∨ s = 1) := summable_mul_of_summable_norm
    (summable_norm_radialTerm 4 rhoStar s (by norm_num) rhoStar_pos hc hs hr₀ φ₀)
    (summable_norm_radialTerm 4 rhoStar s (by norm_num) rhoStar_pos hc hs hr₁ φ₁)
  have hChas s (hs : s = -1 ∨ s = 1) :=
    (hasSum_radialTerm 4 rhoStar s c (by norm_num) rhoStar_pos hs hr₀ φ₀).mul
      (hasSum_radialTerm 4 rhoStar s c (by norm_num) rhoStar_pos hs hr₁ φ₁) (hCn s hs)
  have hCpair := ((hChas (-1) (Or.inl rfl)).add (hChas 1 (Or.inr rfl))).div_const (2 : ℂ)
  have hCpair_norm : Summable (fun m : ℕ × ℕ ↦ ‖(radialTerm 4 rhoStar (-1) c r₀ φ₀ m.1 *
      radialTerm 4 rhoStar (-1) c r₁ φ₁ m.2 + radialTerm 4 rhoStar 1 c r₀ φ₀ m.1 *
      radialTerm 4 rhoStar 1 c r₁ φ₁ m.2) / 2‖) :=
    (((hCn (-1) (Or.inl rfl)).norm.add (hCn 1 (Or.inr rfl)).norm).div_const 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ by
        rw [norm_div, norm_ofNat]; exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
  refine (((hBsum hr₀ φ₀).mul (hBsum hr₁ φ₁) (summable_mul_of_summable_norm (hBnorm hr₀ φ₀)
    (hBnorm hr₁ φ₁))).mul hCpair (summable_mul_of_summable_norm
    (summable_mul_of_summable_norm (hBnorm hr₀ φ₀) (hBnorm hr₁ φ₁)).norm hCpair_norm)).congr_fun
    fun q ↦ ?_
  have hB {r : ℝ} (hr : 0 < r) (φ : ℝ) (n : ℕ) :
      radialTerm 16 (rhoStar ^ 2) (-1) b (r ^ 2) (2 * φ) n = ((radWt 16 (rhoStar ^ 2) b n *
        (r / rhoStar) ^ (2 * b + 2 * (n : ℝ)) : ℝ) : ℂ) *
          exp (I * (((b + (n : ℝ)) * (2 * φ) : ℝ) : ℂ)) := by
    dsimp [radialTerm]; rw [ofReal_neg, ofReal_one, neg_neg, one_pow, one_mul, ← div_pow,
      ← Real.rpow_natCast (r / rhoStar) 2, ← Real.rpow_mul (div_pos hr rhoStar_pos).le]
    congr 2; push_cast; ring_nf
  rw [hB hr₀.1 φ₀, hB hr₁.1 φ₁]; dsimp [radialTerm, gffIntegrand, gffLayerWeight, gffLayerPoint]
  simp only [vec2_zero, vec2_one]; rw [rpow_div_rhoStar_split hr₀.1, rpow_div_rhoStar_split hr₁.1]
  have hexp : exp (I * ((φ₀ * (2 * b + c + 2 * (q.1.1 : ℝ) + (q.2.1 : ℝ)) +
      φ₁ * (2 * b + c + 2 * (q.1.2 : ℝ) + (q.2.2 : ℝ)) : ℝ) : ℂ)) =
      exp (I * (((b + (q.1.1 : ℝ)) * (2 * φ₀) : ℝ) : ℂ)) *
        exp (I * (((b + (q.1.2 : ℝ)) * (2 * φ₁) : ℝ) : ℂ)) *
      (exp (I * (((c + (q.2.1 : ℝ)) * φ₀ : ℝ) : ℂ)) *
        exp (I * (((c + (q.2.2 : ℝ)) * φ₁ : ℝ) : ℂ))) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
  rw [hexp]; push_cast; rw [pow_add]; ring

private lemma summable_gffLayer_real_radial {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) {r₀ r₁ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 1) (hr₁ : r₁ ∈ Ioo 0 1) : Summable fun q ↦ gffLayerWeight b c q *
      ((r₀ / rhoStar) ^ (gffLayerPoint b c q 0) * (r₁ / rhoStar) ^ (gffLayerPoint b c q 1)) :=
  (reCLM.hasSum (hasSum_gffLayer_complex hb hc hr₀ hr₁ 0 0)).summable.congr
    fun _ ↦ by simp [gffIntegrand]

private abbrev GFFIdx (L : ℕ) := Σ k : Fin (L + 1), Fin (k.1 + 1)

private noncomputable def gffIdxWeight (L : ℕ) (i : GFFIdx L) : ℝ :=
  (L.choose i.1 : ℝ) ^ 2 * (i.1.1.choose i.2 : ℝ) ^ 2

private noncomputable def gffBExp (k j : ℕ) (Δφ : ℝ) : ℝ := ((min j (k - j) : ℕ) : ℝ) * Δφ
private noncomputable def gffCExp (k j : ℕ) (Δφ : ℝ) : ℝ := ((k - 2 * min j (k - j) : ℕ) : ℝ) * Δφ

private lemma gffBExp_nn (k j : ℕ) {Δφ : ℝ} (h : 0 ≤ Δφ) : 0 ≤ gffBExp k j Δφ :=
  mul_nonneg (Nat.cast_nonneg _) h

private lemma gffCExp_nn (k j : ℕ) {Δφ : ℝ} (h : 0 ≤ Δφ) : 0 ≤ gffCExp k j Δφ :=
  mul_nonneg (Nat.cast_nonneg _) h

private noncomputable def gffLayerMeasure (b c : ℝ) : Measure R2 := Measure.sum fun q ↦
  ENNReal.ofReal (gffLayerWeight b c q) • Measure.dirac (gffLayerPoint b c q)

private noncomputable def gffBaseMeasure (L : ℕ) (Δφ : ℝ) : Measure R2 :=
  ENNReal.ofReal (gffCorrelator L Δφ (1 / 4) (1 / 4))⁻¹ • Measure.sum fun i : GFFIdx L ↦
    ENNReal.ofReal (gffIdxWeight L i) • gffLayerMeasure (gffBExp i.1 i.2 Δφ) (gffCExp i.1 i.2 Δφ)

private lemma sum_gffIdx {M : Type*} [AddCommMonoid M] (L : ℕ) (f : ℕ → ℕ → M) :
    (∑ i : GFFIdx L, f i.1 i.2) =
      ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (k + 1), f k j := by
  rw [Fintype.sum_sigma]; dsimp only
  simp_rw [fun k : Fin (L + 1) ↦ Fin.sum_univ_eq_sum_range (fun j ↦ f k.1 j) (k.1 + 1)]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ ∑ j ∈ Finset.range (k + 1), f k j) (L + 1)

private lemma sum_choose_sq_pair_symm {R : Type*} [Field R] [CharZero R] (k : ℕ) (A B : ℕ → R)
    (hA : ∀ x y, A (x + y) = A x * A y) (hB : ∀ x y, B (x + y) = B x * B y) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : R) ^ 2 * ((A (min j (k - j)) * B (min j (k - j))) *
        ((A (k - 2 * min j (k - j)) + B (k - 2 * min j (k - j))) / 2)) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : R) ^ 2 * (A (k - j) * B j) := by
  have h1 : ∀ j ∈ Finset.range (k + 1), (k.choose j : R) ^ 2 * ((A (min j (k - j)) *
      B (min j (k - j))) * ((A (k - 2 * min j (k - j)) + B (k - 2 * min j (k - j))) / 2)) =
      ((k.choose j : R) ^ 2 * (A (k - j) * B j) +
        (k.choose j : R) ^ 2 * (A j * B (k - j))) / 2 := by
    intro j hj; have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases le_or_gt j (k - j) with h | h
    · rw [min_eq_left h, mul_div_assoc', mul_div_assoc', mul_add, mul_add, mul_right_comm (A j)
        (B j), ← hA, mul_assoc (A j), ← hB, show j + (k - 2 * j) = k - j by omega]
    · rw [min_eq_right h.le, mul_div_assoc', mul_div_assoc', mul_add, mul_add, mul_right_comm
        (A (k - j)) (B (k - j)), ← hA, mul_assoc (A (k - j)), ← hB,
        show (k - j) + (k - 2 * (k - j)) = j by omega]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_add_distrib, show ∑ j ∈ Finset.range
    (k + 1), (k.choose j : R) ^ 2 * (A j * B (k - j)) = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : R) ^ 2 * (A (k - j) * B j) by
    rw [← Finset.sum_range_reflect (fun j ↦ (k.choose j : R) ^ 2 * (A j * B (k - j))) (k + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - 1 - j = k - j by omega, Nat.sub_sub_self hjk, Nat.choose_symm hjk],
    ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

private lemma gffBaseMeasure_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ) (Δφ : ℝ) {f : R2 → E} (hf : ∀ i : GFFIdx L,
      Integrable f (gffLayerMeasure (gffBExp i.1 i.2 Δφ) (gffCExp i.1 i.2 Δφ))) :
    (∫ h : R2, f h ∂(gffBaseMeasure L Δφ)) = (gffCorrelator L Δφ (1 / 4) (1 / 4))⁻¹ •
      ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (k + 1), ((L.choose k : ℝ) ^ 2 *
        (k.choose j : ℝ) ^ 2) •
          ∫ h : R2, f h ∂(gffLayerMeasure (gffBExp k j Δφ) (gffCExp k j Δφ)) := by
  rw [gffBaseMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr
    (gffCorrelator_selfDual_pos L Δφ).le)]
  congr 1; rw [integral_sum_measure (MeasureTheory.integrable_sum_measure
    (fun i ↦ (hf i).smul_measure ENNReal.ofReal_ne_top) (hasSum_fintype _).summable), tsum_fintype]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (by dsimp [gffIdxWeight]; positivity :
    0 ≤ gffIdxWeight L _)]
  exact sum_gffIdx L fun k j ↦ ((L.choose k : ℝ) ^ 2 * (k.choose j : ℝ) ^ 2) •
    ∫ h : R2, f h ∂(gffLayerMeasure (gffBExp k j Δφ) (gffCExp k j Δφ))

private lemma gffLayerMeasure_integrable_complex {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) {r₀ r₁ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 1) (hr₁ : r₁ ∈ Ioo 0 1) (φ₀ φ₁ : ℝ) :
    Integrable (gffIntegrand r₀ r₁ φ₀ φ₁) (gffLayerMeasure b c) :=
  integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ((summable_gffLayer_real_radial hb hc hr₀
    hr₁).congr fun q ↦ by
      rw [ENNReal.toReal_ofReal (gffLayerWeight_nonneg hb hc q), gffIntegrand, norm_mul, norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos hr₀.1 rhoStar_pos).le _)
          (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)), mul_comm I, norm_exp_ofReal_mul_I,
        mul_one])

private lemma gffBaseMeasure_integrable_complex (L : ℕ) {Δφ : ℝ} (hΔφ : 0 < Δφ) {r₀ r₁ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 1) (hr₁ : r₁ ∈ Ioo 0 1) (φ₀ φ₁ : ℝ) :
    Integrable (gffIntegrand r₀ r₁ φ₀ φ₁) (gffBaseMeasure L Δφ) :=
  (MeasureTheory.integrable_sum_measure (fun _ ↦ (gffLayerMeasure_integrable_complex
    (gffBExp_nn _ _ hΔφ.le) (gffCExp_nn _ _ hΔφ.le) hr₀ hr₁ φ₀ φ₁).smul_measure
    ENNReal.ofReal_ne_top) (hasSum_fintype _).summable).smul_measure ENNReal.ofReal_ne_top

private lemma gffBaseMeasure_integral_complex (L : ℕ) {Δφ : ℝ} (hΔφ : 0 < Δφ) {r₀ r₁ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 1) (hr₁ : r₁ ∈ Ioo 0 1) (φ₀ φ₁ : ℝ) :
    (∫ h : R2, gffIntegrand r₀ r₁ φ₀ φ₁ h ∂(gffBaseMeasure L Δφ)) =
      ((gffCorrelator L Δφ (1 / 4) (1 / 4) : ℂ)⁻¹) * ∑ k ∈ Finset.range (L + 1),
        ((L.choose k : ℂ) ^ 2) * ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) ^ 2) *
          ((torusComplex (-1) ((k - j : ℕ) * Δφ) r₀ φ₀ *
            torusComplex (-1) ((k - j : ℕ) * Δφ) r₁ φ₁) * (torusComplex 1 ((j : ℕ) * Δφ) r₀ φ₀ *
            torusComplex 1 ((j : ℕ) * Δφ) r₁ φ₁)) := by
  rw [gffBaseMeasure_integral_eq L Δφ fun _ ↦ gffLayerMeasure_integrable_complex
    (gffBExp_nn _ _ hΔφ.le) (gffCExp_nn _ _ hΔφ.le) hr₀ hr₁ φ₀ φ₁, real_smul, ofReal_inv]; congr 1
  have hlayer (k j : ℕ) : (∫ h : R2, gffIntegrand r₀ r₁ φ₀ φ₁ h
        ∂(gffLayerMeasure (gffBExp k j Δφ) (gffCExp k j Δφ))) =
      (torusComplex (-1) (gffBExp k j Δφ) r₀ φ₀ * torusComplex 1 (gffBExp k j Δφ) r₀ φ₀ *
        (torusComplex (-1) (gffBExp k j Δφ) r₁ φ₁ * torusComplex 1 (gffBExp k j Δφ) r₁ φ₁)) *
      ((torusComplex (-1) (gffCExp k j Δφ) r₀ φ₀ * torusComplex (-1) (gffCExp k j Δφ) r₁ φ₁ +
        torusComplex 1 (gffCExp k j Δφ) r₀ φ₀ * torusComplex 1 (gffCExp k j Δφ) r₁ φ₁) / 2) := by
    have hb := gffBExp_nn k j hΔφ.le; have hc := gffCExp_nn k j hΔφ.le
    rw [gffLayerMeasure, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact ((hasSum_gffLayer_complex hb hc hr₀ hr₁ φ₀ φ₁).congr_fun fun q ↦ by
      rw [ENNReal.toReal_ofReal (gffLayerWeight_nonneg hb hc q), Algebra.smul_def,
        coe_algebraMap]).tsum_eq
  simp_rw [hlayer, real_smul, ofReal_mul, ofReal_pow, ofReal_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let A : ℕ → ℂ := fun n ↦ torusComplex (-1) (n * Δφ) r₀ φ₀ * torusComplex (-1) (n * Δφ) r₁ φ₁
  let B : ℕ → ℂ := fun n ↦ torusComplex 1 (n * Δφ) r₀ φ₀ * torusComplex 1 (n * Δφ) r₁ φ₁
  have hAB s (hs : |s| ≤ 1) (x y : ℕ) : (torusComplex s ((x + y : ℕ) * Δφ) r₀ φ₀ *
      torusComplex s ((x + y : ℕ) * Δφ) r₁ φ₁) = (torusComplex s (x * Δφ) r₀ φ₀ *
        torusComplex s (x * Δφ) r₁ φ₁) * (torusComplex s (y * Δφ) r₀ φ₀ *
          torusComplex s (y * Δφ) r₁ φ₁) := by
    rw [Nat.cast_add, add_mul, ← torusComplex_mul_add hs _ _ hr₀.1 hr₀.2,
      ← torusComplex_mul_add hs _ _ hr₁.1 hr₁.2]; ring
  simp_rw [mul_assoc ((L.choose k : ℂ) ^ 2)]
  rw [← Finset.mul_sum,
    ← sum_choose_sq_pair_symm k A B (hAB (-1) (by norm_num)) (hAB 1 (by norm_num))]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by dsimp [A, B, gffBExp, gffCExp]; ring)

private lemma gffBaseMeasure_integral_radial (L : ℕ) {Δφ : ℝ} (hΔφ : 0 < Δφ) {r₀ r₁ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 1) (hr₁ : r₁ ∈ Ioo 0 1) : (∫ h : R2, (r₀ / rhoStar) ^ (h 0) *
      (r₁ / rhoStar) ^ (h 1) ∂(gffBaseMeasure L Δφ)) = (gffCorrelator L Δφ (1 / 4) (1 / 4))⁻¹ *
      gffCorrelator L Δφ (zRadial r₀ * zRadial r₁) ((1 - zRadial r₀) * (1 - zRadial r₁)) := by
  have hre := congrArg reCLM (gffBaseMeasure_integral_complex L hΔφ hr₀ hr₁ 0 0)
  rw [← reCLM.integral_comp_comm (gffBaseMeasure_integrable_complex L hΔφ hr₀ hr₁ 0 0)] at hre
  have hchi t {r} (hr : r ∈ Ioo 0 1) : torusComplex (-1) t r 0 = ((chiOfRho r ^ t : ℝ) : ℂ) := by
    rw [torusComplex_zero_right (-1) t hr (by linarith [hr.2]), neg_one_mul, ← sub_eq_add_neg,
      ← chiOfRho_apply]
  have hz t {r} (hr : r ∈ Ioo 0 1) : torusComplex 1 t r 0 = ((zRadial r ^ t : ℝ) : ℂ) := by
    rw [torusComplex_zero_right 1 t hr (by linarith [hr.1]), one_mul, ← zRadial_apply]
  simp only [gffIntegrand, zero_mul, add_zero, ofReal_zero, mul_zero, exp_zero, mul_one,
    reCLM_apply, hchi _ hr₀, hchi _ hr₁, hz _ hr₀, hz _ hr₁, ← ofReal_natCast, ← ofReal_pow,
    ← ofReal_mul, ← ofReal_sum, ← ofReal_inv, ofReal_re] at hre
  rw [hre, gffCorrelator_def]; congr 1
  set u := zRadial r₀ * zRadial r₁; set v := (1 - zRadial r₀) * (1 - zRadial r₁)
  have hu : 0 < u := mul_pos (zRadial_pos hr₀) (zRadial_pos hr₁)
  have hv : 0 < v := mul_pos (sub_pos.mpr (zRadial_lt_one hr₀)) (sub_pos.mpr (zRadial_lt_one hr₁))
  have huv : u / v = chiOfRho r₀ * chiOfRho r₁ := by
    dsimp [u, v]; rw [← div_mul_div_comm, zRadial_div_one_sub hr₀, zRadial_div_one_sub hr₁]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Real.mul_rpow (chiOfRho_pos hr₀).le (chiOfRho_pos hr₁).le, ← Real.mul_rpow
    (zRadial_pos hr₀).le (zRadial_pos hr₁).le, ← huv, show ((k - j : ℕ) : ℝ) * Δφ =
    Δφ * k + -(Δφ * j) by rw [Nat.cast_sub hjk]; ring, Real.rpow_add (div_pos hu hv),
    Real.rpow_neg (div_pos hu hv).le, ← Real.inv_rpow (div_pos hu hv).le, inv_div, mul_assoc,
    mul_comm (j : ℝ) Δφ, ← Real.mul_rpow (div_pos hv hu).le hu.le, div_mul_cancel₀ _ hu.ne']; ring

private lemma isProbabilityMeasure_gffBaseMeasure (L : ℕ) {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    IsProbabilityMeasure (gffBaseMeasure L Δφ) := by
  have hint1 : Integrable (fun _ : R2 ↦ (1 : ℝ)) (gffBaseMeasure L Δφ) :=
    (gffBaseMeasure_integrable_complex L hΔφ rhoStar_mem_Ioo rhoStar_mem_Ioo 0 0).re.congr
      (Eventually.of_forall fun _ ↦ by simp [gffIntegrand, div_self rhoStar_ne_zero])
  have : IsFiniteMeasure (gffBaseMeasure L Δφ) :=
    (integrable_const_iff.mp hint1).resolve_left one_ne_zero
  have hrad := gffBaseMeasure_integral_radial L hΔφ rhoStar_mem_Ioo rhoStar_mem_Ioo
  simp only [div_self rhoStar_ne_zero, Real.one_rpow, mul_one, integral_const, smul_eq_mul,
    Measure.real_def, zRadial_rhoStar, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    show (1 - 1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num,
    inv_mul_cancel₀ (gffCorrelator_selfDual_pos L Δφ).ne'] at hrad
  exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hrad, ENNReal.ofReal_one]⟩

private lemma gffLayerMeasure_chiral (b c : ℝ) :
    (gffLayerMeasure b c).map chiralSwap = gffLayerMeasure b c := by
  classical
  ext s hs; let e := Equiv.prodCongr (Equiv.prodComm ℕ ℕ) (Equiv.prodComm ℕ ℕ)
  rw [Measure.map_apply measurable_chiralSwap hs, gffLayerMeasure,
    Measure.sum_apply _ (hs.preimage measurable_chiralSwap), Measure.sum_apply _ hs, ← e.tsum_eq]
  refine tsum_congr fun ⟨⟨a, b'⟩, ⟨c', d⟩⟩ ↦ ?_
  have hw : gffLayerWeight b c (e ((a, b'), (c', d))) = gffLayerWeight b c ((a, b'), (c', d)) := by
    dsimp [e, gffLayerWeight]; simp [add_comm d c']; ring
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (hs.preimage measurable_chiralSwap), Measure.dirac_apply' _ hs, hw]
  simp [Set.indicator_apply, e, gffLayerPoint]

/-- Genuine `CrossingCorrelator ((L : ℝ) * Δφ)` realization of the exact finite-$L$ GFF
correlator for all $L \ge 1$ and $\Delta_\phi > 0$. -/
noncomputable def gffCrossingCorrelator (L : ℕ) (hL : 1 ≤ L) (Δφ : ℝ) (hΔφ : 0 < Δφ) :
    CrossingCorrelator ((L : ℝ) * Δφ) where
  dim_pos := mul_pos (Nat.cast_pos.mpr hL) hΔφ
  baseMeasure := ⟨gffBaseMeasure L Δφ, isProbabilityMeasure_gffBaseMeasure L hΔφ⟩
  support_nonneg := by
    change gffBaseMeasure L Δφ NonnegQuadrantᶜ = 0
    simp only [gffBaseMeasure, gffLayerMeasure, smul_apply, smul_eq_mul,
      Measure.sum_apply _ measurableSet_nonnegQuadrant.compl,
      Measure.dirac_apply' _ measurableSet_nonnegQuadrant.compl]
    have hq (i : GFFIdx L) (q : (ℕ × ℕ) × (ℕ × ℕ)) :
        gffLayerPoint (gffBExp i.1 i.2 Δφ) (gffCExp i.1 i.2 Δφ) q ∈ NonnegQuadrant := by
      rw [mem_nonnegQuadrant_iff]; dsimp [gffLayerPoint, gffBExp, gffCExp]
      simp only [vec2_zero, vec2_one]; exact ⟨by positivity, by positivity⟩
    simp [hq]
  unnormSelfDual := gffCorrelator L Δφ (1 / 4) (1 / 4)
  unnormSelfDual_pos := gffCorrelator_selfDual_pos L Δφ
  identity_lower := by
    have := isProbabilityMeasure_gffBaseMeasure L hΔφ
    change 1 ≤ gffCorrelator L Δφ (1 / 4) (1 / 4) * (gffBaseMeasure L Δφ).real {0}
    rw [measureReal_def]; let i0 : GFFIdx L := ⟨⟨0, Nat.succ_pos L⟩, ⟨0, Nat.succ_pos 0⟩⟩
    have hge : ENNReal.ofReal (gffCorrelator L Δφ (1 / 4) (1 / 4))⁻¹ ≤ gffBaseMeasure L Δφ {0} := by
      rw [gffBaseMeasure, smul_apply, smul_eq_mul, Measure.sum_apply _ (measurableSet_singleton 0)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_tsum _ i0) bot_le)
      rw [smul_apply, smul_eq_mul, show gffIdxWeight L i0 = 1 by simp [gffIdxWeight, i0],
        ENNReal.ofReal_one, one_mul, show (i0.1 : ℕ) = 0 from rfl, gffLayerMeasure,
        Measure.sum_apply _ (measurableSet_singleton 0)]
      exact (mul_le_mul_of_nonneg_left (le_tsum _ (((0, 0), (0, 0)) : (ℕ × ℕ) × (ℕ × ℕ)))
        bot_le).trans_eq' (by simp [gffLayerPoint, gffLayerWeight, radWt, oneSubNegPowCoeff,
          gffBExp, gffCExp])
    have htr : (gffCorrelator L Δφ (1 / 4) (1 / 4))⁻¹ ≤ (gffBaseMeasure L Δφ {0}).toReal :=
      (ENNReal.toReal_ofReal (inv_nonneg.mpr (gffCorrelator_selfDual_pos L Δφ).le)).symm ▸
        ENNReal.toReal_mono (measure_ne_top _ _) hge
    exact ((mul_inv_cancel₀ (gffCorrelator_selfDual_pos L Δφ).ne').symm).trans_le
      (mul_le_mul_of_nonneg_left htr (gffCorrelator_selfDual_pos L Δφ).le)
  chiral_symm := by
    change (gffBaseMeasure L Δφ).map chiralSwap = gffBaseMeasure L Δφ; ext s hs
    rw [Measure.map_apply measurable_chiralSwap hs, gffBaseMeasure, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.sum_apply _ (hs.preimage measurable_chiralSwap),
      Measure.sum_apply _ hs]
    exact congrArg _ (tsum_congr fun i ↦ by simp only [smul_apply, smul_eq_mul]; rw [←
      Measure.map_apply measurable_chiralSwap hs, gffLayerMeasure_chiral])
  integrable_radial := fun r₀ hr₀ r₁ hr₁ ↦ (gffBaseMeasure_integrable_complex L hΔφ hr₀ hr₁ 0
    0).re.congr (Eventually.of_forall fun _ ↦ by simp [gffIntegrand])
  crossing := fun r₀ hr₀ r₁ hr₁ ↦ by
    change (∫ h : R2, (r₀ / rhoStar) ^ (h 0) * (r₁ / rhoStar) ^ (h 1) ∂(gffBaseMeasure L Δφ)) =
      (chiOfRho r₀ * chiOfRho r₁) ^ ((L : ℝ) * Δφ) * (∫ h : R2, (rhoHat r₀ / rhoStar) ^ (h 0) *
        (rhoHat r₁ / rhoStar) ^ (h 1) ∂(gffBaseMeasure L Δφ))
    rw [gffBaseMeasure_integral_radial L hΔφ hr₀ hr₁, gffBaseMeasure_integral_radial L hΔφ
      (rhoHat_mem_Ioo hr₀) (rhoHat_mem_Ioo hr₁), zRadial_rhoHat hr₀, zRadial_rhoHat hr₁,
      sub_sub_cancel, sub_sub_cancel, gffCorrelator_crossing L Δφ (mul_pos (zRadial_pos hr₀)
        (zRadial_pos hr₁)) (mul_pos (sub_pos.mpr (zRadial_lt_one hr₀)) (sub_pos.mpr
        (zRadial_lt_one hr₁))), ← div_mul_div_comm, zRadial_div_one_sub hr₀,
      zRadial_div_one_sub hr₁, mul_comm Δφ (L : ℝ)]; ring

@[simp] theorem gffCrossingCorrelator_unnormSelfDual (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ}
    (hΔφ : 0 < Δφ) : (gffCrossingCorrelator L hL Δφ hΔφ).unnormSelfDual =
      gffCorrelator L Δφ (1 / 4) (1 / 4) := by rfl

theorem gffCrossingCorrelator_evalRho (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) {r₀ r₁ : ℝ}
    (hr₀ : r₀ ∈ Set.Ioo 0 1) (hr₁ : r₁ ∈ Set.Ioo 0 1) :
    (gffCrossingCorrelator L hL Δφ hΔφ).evalRho r₀ r₁ = gffCorrelator L Δφ
      (zRadial r₀ * zRadial r₁) ((1 - zRadial r₀) * (1 - zRadial r₁)) /
      gffCorrelator L Δφ (1 / 4) (1 / 4) := by
  rw [CrossingCorrelator.evalRho_def]
  exact (gffBaseMeasure_integral_radial L hΔφ hr₀ hr₁).trans (div_eq_inv_mul _ _).symm

theorem gffCrossingCorrelator_evalX (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) (x : R2) :
    (gffCrossingCorrelator L hL Δφ hΔφ).evalX x = gffCorrelator L Δφ (zOfX (x 0) * zOfX (x 1))
      ((1 - zOfX (x 0)) * (1 - zOfX (x 1))) / gffCorrelator L Δφ (1 / 4) (1 / 4) := by
  rw [CrossingCorrelator.evalX_def, gffCrossingCorrelator_evalRho L hL hΔφ (rhoOfX_mem_Ioo _)
    (rhoOfX_mem_Ioo _), zRadial_rhoOfX, zRadial_rhoOfX]

theorem gffCrossingCorrelator_evalX_bounds (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) (x : R2) :
    ((1 + (zOfX (x 0) * zOfX (x 1)) ^ (Δφ / 2) + Real.exp (Δφ * (x 0 + x 1) / 2)) /
        (2 + (2 : ℝ) ^ (-Δφ))) ^ (2 * L) / ((L + 1 : ℝ) ^ 2) ≤
        (gffCrossingCorrelator L hL Δφ hΔφ).evalX x ∧
      (gffCrossingCorrelator L hL Δφ hΔφ).evalX x ≤ (L + 1 : ℝ) ^ 2 *
        ((1 + (zOfX (x 0) * zOfX (x 1)) ^ (Δφ / 2) + Real.exp (Δφ * (x 0 + x 1) / 2)) /
          (2 + (2 : ℝ) ^ (-Δφ))) ^ (2 * L) := by
  set u := zOfX (x 0) * zOfX (x 1); set v := (1 - zOfX (x 0)) * (1 - zOfX (x 1))
  have hu : 0 < u := mul_pos (zOfX_pos _) (zOfX_pos _)
  have hv : 0 < v := mul_pos (sub_pos.mpr (zOfX_lt_one _)) (sub_pos.mpr (zOfX_lt_one _))
  obtain ⟨hnl, hnh⟩ := gffCorrelator_trinomial_bounds L Δφ hu hv
  obtain ⟨hdl, hdh⟩ := gffCorrelator_selfDual_bounds L Δφ
  have huv : (u / v) ^ (Δφ / 2) = Real.exp (Δφ * (x 0 + x 1) / 2) := by
    dsimp [u, v]; rw [← div_mul_div_comm, ← zRadial_rhoOfX, ← zRadial_rhoOfX,
      zRadial_div_one_sub (rhoOfX_mem_Ioo _), zRadial_div_one_sub (rhoOfX_mem_Ioo _),
      chiOfRho_rhoOfX, chiOfRho_rhoOfX, ← Real.exp_add, ← Real.exp_mul]; congr 1; ring
  rw [huv] at hnl hnh; rw [gffCrossingCorrelator_evalX L hL hΔφ x]
  have hden : 0 < (2 + (2 : ℝ) ^ (-Δφ)) ^ (2 * L) := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_pow, div_right_comm]
    exact div_le_div₀ (gffCorrelator_nonneg L Δφ hu.le hv.le) hnl
      (gffCorrelator_selfDual_pos L Δφ) hdh
  · rw [div_pow, ← mul_div_assoc, mul_comm ((L + 1 : ℝ) ^ 2), mul_div_assoc]
    exact (div_le_div₀ (by positivity) hnh (div_pos hden (by positivity)) hdl).trans_eq
      (by rw [div_div_eq_mul_div, mul_div_assoc])

theorem gffCrossingCorrelator_charFunRescaled (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ)
    (t : R2) : let Δ : ℝ := (L : ℝ) * Δφ; let φ₀ : ℝ := 2 * π * t 0 / Δ
    let φ₁ : ℝ := 2 * π * t 1 / Δ
    (gffCrossingCorrelator L hL Δφ hΔφ).charFunRescaled t = ((gffCorrelator L Δφ (1 / 4) (1 / 4) :
      ℂ)⁻¹) * ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℂ) ^ 2) * ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) ^ 2) * ((gffChiPhase ((k - j : ℕ) * Δφ) φ₀ * gffChiPhase ((k - j : ℕ) *
          Δφ) φ₁) * (gffZPhase ((j : ℕ) * Δφ) φ₀ * gffZPhase ((j : ℕ) * Δφ) φ₁)) := by
  intro Δ φ₀ φ₁; rw [CrossingCorrelator.charFunRescaled_eq_integral_baseMeasure]
  have h := gffBaseMeasure_integral_complex L hΔφ rhoStar_mem_Ioo rhoStar_mem_Ioo φ₀ φ₁
  simp only [gffIntegrand, div_self rhoStar_ne_zero, Real.one_rpow, mul_one, ofReal_one,
    one_mul] at h
  change ∫ h : R2, exp (I * (2 * π * ⟪t, h⟫_ℝ / Δ)) ∂(gffBaseMeasure L Δφ) = _
  rw [show (fun h : R2 ↦ exp (I * (2 * π * ⟪t, h⟫_ℝ / Δ))) = fun h : R2 ↦ exp (I *
    ((φ₀ * h 0 + φ₁ * h 1 : ℝ) : ℂ)) by ext h; dsimp [φ₀, φ₁]; rw [r2_inner_eq]; push_cast; ring_nf]
  exact h

theorem gffCrossingCorrelator_charFunRescaled_eq_trinomial (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ}
    (hΔφ : 0 < Δφ) (t : R2) : let Δ : ℝ := (L : ℝ) * Δφ; let φ₀ : ℝ := 2 * π * t 0 / Δ
    let φ₁ : ℝ := 2 * π * t 1 / Δ
    (gffCrossingCorrelator L hL Δφ hΔφ).charFunRescaled t = ((gffCorrelator L Δφ (1 / 4) (1 / 4) :
      ℂ)⁻¹) * ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1 - a),
        ((Nat.multinomial Finset.univ ![a, b, L - a - b] : ℂ) ^ 2) * ((gffZPhase ((a : ℕ) * Δφ) φ₀ *
          gffZPhase ((a : ℕ) * Δφ) φ₁) * (gffChiPhase ((b : ℕ) * Δφ) φ₀ * gffChiPhase ((b : ℕ) *
            Δφ) φ₁)) := by
  intro Δ φ₀ φ₁; rw [gffCrossingCorrelator_charFunRescaled L hL hΔφ t]; congr 1
  simp_rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    ?_).trans (sum_triangle_multinomial L fun c a b ↦ (c : ℂ) ^ 2 * ((gffZPhase ((a : ℕ) * Δφ) φ₀ *
      gffZPhase ((a : ℕ) * Δφ) φ₁) * (gffChiPhase ((b : ℕ) * Δφ) φ₀ * gffChiPhase ((b : ℕ) * Δφ)
        φ₁)))
  push_cast; ring

end Papers.arxiv_2603_28853
