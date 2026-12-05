module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Gismatullin, Patrick Tardivel, "Beta
   distribution and associated Stirling numbers of the second kind", arXiv:2601.08453,
   https://arxiv.org/abs/2601.08453, DOI: https://doi.org/10.37190/0208-4147.00156. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2601_08453.BetaMoments

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Jensen-Type Lower and Quadratic Upper Bounds for Large $m$

This module formalizes Section 3.1 and Section 5.2 of Gismatullin and Tardivel, establishing
tangent lower bounds and quadratic upper bounds on $[0, 1]$ for $x \mapsto x^k$, applying them
to the sample mean
$\overline{X}_m = \frac{1}{m}(X_1 + \dots + X_m)$ of i.i.d. $\mathrm{Beta}(1, r)$ variables to
derive Proposition `\label{prop:bounds_Jansen}`, and deducing the resulting upper and lower bounds
for $r$-associated Stirling numbers of the second kind `Nat.stirlingSecondAssoc r p m` that are
asymptotically equivalent as $m \to +\infty$.

## Main declarations

- `Papers.arxiv_2601_08453.pow_ge_tangent`: tangential lower bound
  $x^k \ge a^k + k a^{k - 1}(x - a)$ for $x, a \ge 0$.
- `Papers.arxiv_2601_08453.jansenQuadraticCoeff`,
  `Papers.arxiv_2601_08453.quadratic_upper_bound_pow`, and
  `Papers.arxiv_2601_08453.quadratic_upper_bound_pow_of_eq_one`: the quadratic envelope
  coefficient $c = \frac{a^{k - 1}(a k - a - k) + 1}{(1 - a)^2} \ge 0$ characterized by $f(1) = 1$
  and inequality $x^k \le a^k + k a^{k - 1}(x - a) + c(x - a)^2$ for $x \in [0, 1]$.
- `Papers.arxiv_2601_08453.betaSumMoment_ge_jensen`,
  `Papers.arxiv_2601_08453.betaSumMoment_le_jensen`,
  `Papers.arxiv_2601_08453.betaSumMoment_le_jensen_nat`,
  `Papers.arxiv_2601_08453.moment_sum_betaMeasure_ge_jensen`,
  `Papers.arxiv_2601_08453.moment_sum_betaMeasure_le_jensen`, and
  `Papers.arxiv_2601_08453.tendsto_betaSumMoment_jensen_ratio`: lower and upper bounds on
  $\mathcal{M}_r(k, m)$ and $\mathbb{E}[(X_1 + \dots + X_m)^k]$ and
  their $m \to +\infty$ asymptotic equivalence.
- `Papers.arxiv_2601_08453.associatedStirlingSecond_ge_jensen`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_le_jensen`, and
  `Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_jensen_ratio`: large-$m$ lower and
  upper bounds and $m \to +\infty$ asymptotic equivalence for `Nat.stirlingSecondAssoc r p m`.

## Source correspondence

Source file: `HAL_article.tex` (`arXiv:2601.08453v1`):

- Section 3.1, `\label{lower}` & `\label{eq:Jansen_LB}` (lines 111–119):
  `Papers.arxiv_2601_08453.pow_ge_tangent`,
  `Papers.arxiv_2601_08453.betaSumMoment_ge_jensen`.
- Section 3.1 & Section 5.2, `\label{eq:Jansen_UB}` & `\label{lem:c}` (lines 120–124, 341–380):
  `Papers.arxiv_2601_08453.jansenQuadraticCoeff`,
  `Papers.arxiv_2601_08453.quadratic_upper_bound_pow`,
  `Papers.arxiv_2601_08453.quadratic_upper_bound_pow_of_eq_one`.
- Section 3.1 & Section 5.2, `\label{prop:bounds_Jansen}` (lines 129–136, 382–394):
  `Papers.arxiv_2601_08453.betaSumMoment_ge_jensen`,
  `Papers.arxiv_2601_08453.betaSumMoment_le_jensen`,
  `Papers.arxiv_2601_08453.betaSumMoment_le_jensen_nat`,
  `Papers.arxiv_2601_08453.moment_sum_betaMeasure_ge_jensen`,
  `Papers.arxiv_2601_08453.moment_sum_betaMeasure_le_jensen`.
- Section 3.1, large-$m$ asymptotic equivalence (lines 138–139):
  `Papers.arxiv_2601_08453.tendsto_betaSumMoment_jensen_ratio`.
- Section 3.3 recap (lines 186–193):
  `Papers.arxiv_2601_08453.associatedStirlingSecond_ge_jensen`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_le_jensen`,
  `Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_jensen_ratio`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_08453

open Filter MeasureTheory ProbabilityTheory Finset Set Topology
open scoped ENNReal NNReal Nat

private lemma sub_pow_eq_sub_mul_geom_sum (x a : ℝ) (k : ℕ) :
    x ^ (k + 1) - a ^ (k + 1) = (x - a) * ∑ j ∈ range (k + 1), x ^ j * a ^ (k - j) := by
  have h := (geom_sum₂_mul x a (k + 1)).symm
  simp only [Nat.add_sub_cancel] at h
  rw [h, mul_comm]

/-- Tangential lower bound for $x \mapsto x^k$ at $a \ge 0$:
for all $k \in \mathbb{N}$ and $x, a \ge 0$,
$$x^k \ge a^k + k a^{k - 1}(x - a).$$ -/
theorem pow_ge_tangent (k : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a ^ k + (k : ℝ) * a ^ (k - 1) * (x - a) ≤ x ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hgeom := sub_pow_eq_sub_mul_geom_sum x a k
    have hdiff : x ^ (k + 1) - (a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * a ^ k * (x - a)) =
        (x - a) * (∑ j ∈ range (k + 1), x ^ j * a ^ (k - j) - ((k + 1 : ℕ) : ℝ) * a ^ k) := by
      calc
        x ^ (k + 1) - (a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * a ^ k * (x - a))
          = (x ^ (k + 1) - a ^ (k + 1)) - (x - a) * (((k + 1 : ℕ) : ℝ) * a ^ k) := by ring
        _ = (x - a) * (∑ j ∈ range (k + 1), x ^ j * a ^ (k - j) - ((k + 1 : ℕ) : ℝ) * a ^ k) := by
          rw [hgeom, mul_sub]
    suffices hnonneg :
        0 ≤ (x - a) * (∑ j ∈ range (k + 1), x ^ j * a ^ (k - j) - ((k + 1 : ℕ) : ℝ) * a ^ k) by
      linarith
    have hconst : ((k + 1 : ℕ) : ℝ) * a ^ k = ∑ _j ∈ range (k + 1), a ^ k := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    rcases le_or_gt a x with hax | hxa
    · refine mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr ?_)
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpow_le : a ^ j ≤ x ^ j := pow_le_pow_left₀ ha hax j
      have ha_pow : a ^ k = a ^ j * a ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
      rw [ha_pow]
      exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg ha _)
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxa.le) (sub_nonpos.mpr ?_)
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpow_le : x ^ j ≤ a ^ j := pow_le_pow_left₀ hx hxa.le j
      have ha_pow : a ^ k = a ^ j * a ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
      rw [ha_pow]
      exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg ha _)

/-- The quadratic envelope coefficient $c = \frac{a^{k - 1}(a k - a - k) + 1}{(1 - a)^2}$
matching $f(1) = 1$ in Lemma `\label{lem:c}`. -/
noncomputable def jansenQuadraticCoeff (k : ℕ) (a : ℝ) : ℝ :=
  (a ^ (k - 1) * (a * (k : ℝ) - a - (k : ℝ)) + 1) / (1 - a) ^ 2

/-- Definitional unfolding of `jansenQuadraticCoeff`. -/
theorem jansenQuadraticCoeff_def (k : ℕ) (a : ℝ) :
    jansenQuadraticCoeff k a = (a ^ (k - 1) * (a * (k : ℝ) - a - (k : ℝ)) + 1) / (1 - a) ^ 2 :=
  rfl

/-- For $a \in [0, 1)$, `jansenQuadraticCoeff k a` is nonnegative. -/
theorem jansenQuadraticCoeff_nonneg (k : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 ≤ jansenQuadraticCoeff k a := by
  rw [jansenQuadraticCoeff_def]
  refine div_nonneg ?_ (sq_nonneg _)
  cases k with
  | zero => simp [ha1.le]
  | succ k =>
    have htan := pow_ge_tangent (k + 1) ha0 zero_le_one
    rw [Nat.add_sub_cancel k 1] at htan ⊢
    simp only [one_pow, Nat.cast_add, Nat.cast_one] at htan ⊢
    rw [pow_succ a k] at htan
    linarith

private lemma convexOn_geom_poly {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun y : ℝ ↦ ∑ j ∈ range n, y ^ j * a ^ (n - 1 - j)) := by
  induction n with
  | zero =>
    simpa using (convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ)))
  | succ n ih =>
    have hrewrite :
        (fun y : ℝ ↦ ∑ j ∈ range (n + 1), y ^ j * a ^ (n + 1 - 1 - j)) =
          fun y : ℝ ↦
            a • (∑ j ∈ range n, y ^ j * a ^ (n - 1 - j)) + (1 : ℝ) • y ^ n := by
      ext y
      rw [Finset.sum_range_succ, smul_eq_mul, smul_eq_mul, one_mul, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      calc
        y ^ j * a ^ (n - j) = y ^ j * (a * a ^ (n - 1 - j)) := by
          rw [← pow_succ', show n - 1 - j + 1 = n - j by omega]
        _ = a * (y ^ j * a ^ (n - 1 - j)) := by ring
    rw [hrewrite]
    exact (ih.smul ha).add ((convexOn_pow n).smul zero_le_one)

/-- **Quadratic Upper Bound**: for $k \ge 2$,
$a \in (0, 1)$, and $c = \mathrm{jansenQuadraticCoeff}(k, a) \ge 0$,
$$x^k \le a^k + k a^{k - 1}(x - a) + c(x - a)^2 \quad \text{for all } x \in [0, 1].$$ -/
theorem quadratic_upper_bound_pow {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ k ≤
      a ^ k + (k : ℝ) * a ^ (k - 1) * (x - a) + jansenQuadraticCoeff k a * (x - a) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel m 1]
  set c := jansenQuadraticCoeff (m + 1) a
  let d : ℝ → ℝ := fun y ↦ ((m + 1 : ℕ) : ℝ) * a ^ m + c * (y - a)
  let p : ℝ → ℝ := fun y ↦ ∑ j ∈ range (m + 1), y ^ j * a ^ (m - j)
  have h1a_ne : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have hd_at_a : d a = p a := by
    dsimp [d, p]
    simp only [sub_self, mul_zero, add_zero]
    have hterm : ∀ j ∈ range (m + 1), a ^ j * a ^ (m - j) = a ^ m := fun j hj ↦ by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hd_at_one : d 1 = p 1 := by
    have hp1 : (1 - a) * p 1 = 1 - a ^ (m + 1) := by
      dsimp [p]
      simpa only [one_pow] using (sub_pow_eq_sub_mul_geom_sum 1 a m).symm
    have hd1_mul : (1 - a) * d 1 = 1 - a ^ (m + 1) := by
      dsimp [d, c]
      rw [jansenQuadraticCoeff_def, Nat.add_sub_cancel m 1]
      field_simp [h1a_ne]
      ring
    exact mul_left_cancel₀ h1a_ne (hd1_mul.trans hp1.symm)
  have hp_conv : ConvexOn ℝ (Ici (0 : ℝ)) p := convexOn_geom_poly ha0.le (m + 1)
  have hfactor :
      a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * a ^ m * (x - a) + c * (x - a) ^ 2 - x ^ (m + 1) =
        (x - a) * (d x - p x) := by
    have hgeom : x ^ (m + 1) - a ^ (m + 1) = (x - a) * p x := sub_pow_eq_sub_mul_geom_sum x a m
    dsimp [d] at *
    calc
      a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * a ^ m * (x - a) + c * (x - a) ^ 2 - x ^ (m + 1)
        = (x - a) * (((m + 1 : ℕ) : ℝ) * a ^ m + c * (x - a)) - (x ^ (m + 1) - a ^ (m + 1)) := by
          ring
      _ = (x - a) * (((m + 1 : ℕ) : ℝ) * a ^ m + c * (x - a) - p x) := by rw [hgeom]; ring
  suffices hprod : 0 ≤ (x - a) * (d x - p x) by linarith
  rcases le_or_gt a x with hax | hxa
  · -- Case $x \in [a, 1]$: write $x = (1 - t) a + t \cdot 1$ with $t = (x - a)/(1 - a) \in [0, 1]$
    let t := (x - a) / (1 - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr ha1).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr ha1)).mpr (by linarith)
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : (1 - t) • a + t • (1 : ℝ) = x := by
      rw [smul_eq_mul, smul_eq_mul]
      dsimp [t]
      field_simp [h1a_ne]
      ring
    have hp_le := hp_conv.2 (show a ∈ Ici (0 : ℝ) from ha0.le)
      (show (1 : ℝ) ∈ Ici (0 : ℝ) from zero_le_one) h1t0 ht0 (by ring : (1 - t) + t = 1)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hp_le
    have hd_eq : d x = (1 - t) * d a + t * d 1 := by
      dsimp [d, t]
      field_simp [h1a_ne]
      ring
    rw [hd_at_a, hd_at_one] at hd_eq
    have hd_ge_px : p x ≤ d x := by linarith
    exact mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hd_ge_px)
  · -- Case $x \in [0, a]$: write $a = (1 - s) x + s \cdot 1$ with $s = (a - x)/(1 - x) \in [0, 1]$
    have h1x_pos : 0 < 1 - x := by linarith
    let s := (a - x) / (1 - x)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxa.le) h1x_pos.le
    have hs1 : s ≤ 1 := (div_le_one h1x_pos).mpr (by linarith)
    have h1s0 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have h1s_pos : 0 < 1 - s := by
      have : 1 - s = (1 - a) / (1 - x) := by
        dsimp [s]
        field_simp [h1x_pos.ne']
        ring
      rw [this]
      exact div_pos (sub_pos.mpr ha1) h1x_pos
    have hcomb : (1 - s) • x + s • (1 : ℝ) = a := by
      rw [smul_eq_mul, smul_eq_mul]
      dsimp [s]
      field_simp [h1x_pos.ne']
      ring
    have hp_le := hp_conv.2 (show x ∈ Ici (0 : ℝ) from hx0)
      (show (1 : ℝ) ∈ Ici (0 : ℝ) from zero_le_one) h1s0 hs0 (by ring : (1 - s) + s = 1)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hp_le
    have hd_eq : d a = (1 - s) * d x + s * d 1 := by
      dsimp [d, s]
      field_simp [h1x_pos.ne']
      ring
    rw [hd_at_a, hd_at_one] at hd_eq
    have hdx_le_px : d x ≤ p x := by
      have hmul : (1 - s) * d x ≤ (1 - s) * p x := by linarith
      exact le_of_mul_le_mul_left hmul h1s_pos
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxa.le) (sub_nonpos.mpr hdx_le_px)

/-- **Quadratic Upper Bound** (`\label{lem:c}`, lines 341–344 of `HAL_article.tex`):
for $k \ge 2$, $a \in (0, 1)$, and $c \in \mathbb{R}$ such that the quadratic function
$f(x) = a^k + k a^{k - 1}(x - a) + c(x - a)^2$ satisfies $f(1) = 1$, we have $c \ge 0$ and
$x^k \le f(x)$ for all $x \in [0, 1]$. -/
theorem quadratic_upper_bound_pow_of_eq_one {k : ℕ} (hk : 2 ≤ k) {a c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hc1 : a ^ k + (k : ℝ) * a ^ (k - 1) * (1 - a) + c * (1 - a) ^ 2 = 1) :
    0 ≤ c ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      x ^ k ≤ a ^ k + (k : ℝ) * a ^ (k - 1) * (x - a) + c * (x - a) ^ 2 := by
  have h1a_ne : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have hsq_ne : (1 - a) ^ 2 ≠ 0 := pow_ne_zero 2 h1a_ne
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel m 1] at hc1 ⊢
  have hc_eq : c = jansenQuadraticCoeff (m + 1) a := by
    rw [jansenQuadraticCoeff_def, Nat.add_sub_cancel m 1]
    apply eq_div_of_mul_eq hsq_ne
    have hpow : a ^ (m + 1) = a ^ m * a := pow_succ a m
    linarith
  rw [hc_eq]
  exact ⟨jansenQuadraticCoeff_nonneg (m + 1) ha0.le ha1,
    fun x hx ↦ quadratic_upper_bound_pow hk ha0 ha1 hx.1 hx.2⟩

section SampleMeanBounds

private lemma ae_mem_Icc_pi_betaMeasure {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    ∀ᵐ x : Fin m → ℝ ∂(Measure.pi fun _ : Fin m ↦ betaMeasure 1 r),
      ∀ i : Fin m, x i ∈ Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  have : ∀ i : Fin m, IsProbabilityMeasure ((fun _ : Fin m ↦ betaMeasure 1 r) i) := fun _ ↦ ‹_›
  rw [ae_all_iff]
  intro i
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ betaMeasure 1 r) i
  exact hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_mem_Icc_betaMeasure 1 r)

private lemma ae_sampleMean_mem_Icc {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ∀ᵐ x : Fin m → ℝ ∂(Measure.pi fun _ : Fin m ↦ betaMeasure 1 r),
      (∑ i, x i) / (m : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  filter_upwards [ae_mem_Icc_pi_betaMeasure hr m] with x hx
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ ↦ (hx i).1) hm_pos.le
  · rw [div_le_one hm_pos]
    calc
      ∑ i : Fin m, x i ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hx i).2
      _ = (m : ℝ) := by simp

private lemma integrable_coord_pi_betaMeasure {r : ℕ} (hr : 1 ≤ r) (m : ℕ) (i : Fin m) :
    Integrable (fun x : Fin m → ℝ ↦ x i) (Measure.pi fun _ : Fin m ↦ betaMeasure 1 r) := by
  have : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  have : ∀ j : Fin m, IsProbabilityMeasure ((fun _ : Fin m ↦ betaMeasure 1 r) j) := fun _ ↦ ‹_›
  have h1 : Integrable (fun x : ℝ ↦ x) (betaMeasure 1 r) := by
    simpa only [pow_one] using
      TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one (Nat.cast_pos.mpr hr) 1
  exact integrable_eval (i := i) (μ := fun _ : Fin m ↦ betaMeasure 1 r) h1

private lemma integrable_sampleMean {r m : ℕ} (hr : 1 ≤ r) :
    Integrable (fun x : Fin m → ℝ ↦ (∑ i, x i) / (m : ℝ))
      (Measure.pi fun _ : Fin m ↦ betaMeasure 1 r) :=
  (integrable_finsetSum _ fun i _ ↦ integrable_coord_pi_betaMeasure hr m i).div_const _

private lemma integral_sampleMean {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ∫ x : Fin m → ℝ, (∑ i, x i) / (m : ℝ) ∂(Measure.pi fun _ : Fin m ↦ betaMeasure 1 r) =
      1 / ((r : ℝ) + 1) := by
  have : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  have : ∀ j : Fin m, IsProbabilityMeasure ((fun _ : Fin m ↦ betaMeasure 1 r) j) := fun _ ↦ ‹_›
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [integral_div, integral_finsetSum _ fun i _ ↦ integrable_coord_pi_betaMeasure hr m i]
  simp_rw [integral_comp_eval (μ := fun _ : Fin m ↦ betaMeasure 1 r) (f := fun t : ℝ ↦ t)
    measurable_id.aestronglyMeasurable,
    TauCeti.Probability.integral_id_betaMeasure zero_lt_one (Nat.cast_pos.mpr hr)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]
  ring

private lemma integral_sq_sampleMean_sub_mean {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ∫ x : Fin m → ℝ, ((∑ i, x i) / (m : ℝ) - 1 / ((r : ℝ) + 1)) ^ 2
        ∂(Measure.pi fun _ : Fin m ↦ betaMeasure 1 r) =
      (r : ℝ) / ((m : ℝ) * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2)) := by
  have : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  have : ∀ j : Fin m, IsProbabilityMeasure ((fun _ : Fin m ↦ betaMeasure 1 r) j) := fun _ ↦ ‹_›
  let P := Measure.pi (fun _ : Fin m ↦ betaMeasure 1 r)
  let μ := betaMeasure 1 r
  let a : ℝ := 1 / ((r : ℝ) + 1)
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have ha_mean : ∫ t : ℝ, (t - a) ∂μ = 0 := by
    have h1 : Integrable (fun t : ℝ ↦ t) μ := by
      simpa only [pow_one] using
        TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one (Nat.cast_pos.mpr hr) 1
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]
    change ∫ t : ℝ, t ∂μ - a = 0
    rw [TauCeti.Probability.integral_id_betaMeasure zero_lt_one (Nat.cast_pos.mpr hr)]
    simp [a, add_comm]
  have ha_sq : ∫ t : ℝ, (t - a) ^ 2 ∂μ =
      (r : ℝ) / (((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2)) := by
    have hmean : μ[id] = a := by
      change ∫ t : ℝ, t ∂μ = a
      rw [TauCeti.Probability.integral_id_betaMeasure zero_lt_one (Nat.cast_pos.mpr hr)]
      simp [a, add_comm]
    have hv := variance_eq_integral (X := id) (μ := μ) measurable_id.aemeasurable
    rw [hmean, TauCeti.Probability.variance_id_betaMeasure zero_lt_one (Nat.cast_pos.mpr hr)] at hv
    refine hv.symm.trans ?_
    ring
  have h1_int : Integrable (fun t : ℝ ↦ t - a) μ := by
    have h1 : Integrable (fun t : ℝ ↦ t) μ := by
      simpa only [pow_one] using
        TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one (Nat.cast_pos.mpr hr) 1
    exact h1.sub (integrable_const _)
  have h2_int : Integrable (fun t : ℝ ↦ (t - a) ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 r] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
      linarith [show (1 : ℝ) ≤ (r : ℝ) from Nat.one_le_cast.mpr hr]
    constructor <;> linarith [ht.1, ht.2]
  have hrewrite :
      (fun x : Fin m → ℝ ↦ ((∑ i, x i) / (m : ℝ) - a) ^ 2) =
        fun x : Fin m → ℝ ↦
          (1 / (m : ℝ) ^ 2) *
            ∑ i : Fin m, ∑ j : Fin m, (x i - a) * (x j - a) := by
    ext x
    have hsum_sub : (∑ i : Fin m, x i) / (m : ℝ) - a = (∑ i : Fin m, (x i - a)) / (m : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hm_ne]
    rw [hsum_sub, div_pow, sq (∑ i : Fin m, (x i - a)), Finset.sum_mul_sum]
    ring
  have hpair_int : ∀ i j : Fin m,
      Integrable (fun x : Fin m → ℝ ↦ (x i - a) * (x j - a)) P := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa only [sq] using
        (integrable_comp_eval (μ := fun _ : Fin m ↦ μ) h2_int (i := i))
    · let g : Fin m → ℝ → ℝ := fun k t ↦ if k = i ∨ k = j then t - a else 1
      have hg_int : Integrable (fun x : Fin m → ℝ ↦ ∏ k : Fin m, g k (x k)) P := by
        refine Integrable.fintype_prod fun k ↦ ?_
        dsimp [g]
        split_ifs
        · exact h1_int
        · exact integrable_const 1
      refine hg_int.congr (ae_of_all _ fun x ↦ ?_)
      have hprod : ∏ k : Fin m, g k (x k) = (x i - a) * (x j - a) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        simp only [g, true_or, or_true, ↓reduceIte]
        have hrest :
            ∏ k ∈ (Finset.univ.erase i).erase j, (if k = i ∨ k = j then x k - a else 1) = 1 := by
          refine Finset.prod_eq_one fun k hk ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          simp [hk.1, hk.2.1]
        rw [hrest]
        ring
      exact hprod
  have hpair_eval : ∀ i j : Fin m,
      ∫ x : Fin m → ℝ, (x i - a) * (x j - a) ∂P =
        if i = j then (r : ℝ) / (((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2)) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq]
      rw [integral_comp_eval (μ := fun _ : Fin m ↦ μ) (f := fun t : ℝ ↦ (t - a) ^ 2)
        (by fun_prop), ha_sq]
    · simp only [hij, ↓reduceIte]
      let g : Fin m → ℝ → ℝ := fun k t ↦ if k = i ∨ k = j then t - a else 1
      have hfun : (fun x : Fin m → ℝ ↦ (x i - a) * (x j - a)) =
          fun x : Fin m → ℝ ↦ ∏ k : Fin m, g k (x k) := by
        ext x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        simp only [g, true_or, or_true, ↓reduceIte]
        have hrest :
            ∏ k ∈ (Finset.univ.erase i).erase j, (if k = i ∨ k = j then x k - a else 1) = 1 := by
          refine Finset.prod_eq_one fun k hk ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          simp [hk.1, hk.2.1]
        rw [hrest]
        ring
      rw [hfun, MeasureTheory.integral_fintype_prod_eq_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hgi : ∫ t : ℝ, g i t ∂μ = 0 := by
        simpa [g] using ha_mean
      rw [hgi, zero_mul]
  change ∫ x : Fin m → ℝ, ((∑ i, x i) / (m : ℝ) - a) ^ 2 ∂P = _
  rw [hrewrite, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hpair_int i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hpair_int _ j), hpair_eval]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]

private lemma integrable_sampleMean_pow {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (k : ℕ) :
    Integrable (fun x : Fin m → ℝ ↦ ((∑ i, x i) / (m : ℝ)) ^ k)
      (Measure.pi fun _ : Fin m ↦ betaMeasure 1 r) := by
  have : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  have : ∀ j : Fin m, IsProbabilityMeasure ((fun _ : Fin m ↦ betaMeasure 1 r) j) := fun _ ↦ ‹_›
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_sampleMean_mem_Icc hr hm] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 k)]
  exact pow_le_one₀ hx.1 hx.2

private lemma betaSumMoment_eq_mul_integral_sampleMean_pow {r k m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    betaSumMoment r k m =
      (m : ℝ) ^ k * ∫ x : Fin m → ℝ, ((∑ i, x i) / (m : ℝ)) ^ k
        ∂(Measure.pi fun _ : Fin m ↦ betaMeasure 1 r) := by
  have : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hlaw := (betaMeasure 1 r).hasLaw_sum_pi_convolutionPower m
  rw [betaSumMoment_def, ← hlaw.integral_comp (f := fun y : ℝ ↦ y ^ k) (by fun_prop),
    ← integral_const_mul]
  congr 1
  ext x
  simp only [Function.comp_apply, div_pow]
  field_simp [pow_ne_zero k hm_ne]

/-- **Jensen Lower Bound**:
for $r, m \in \mathbb{N}_{>0}$ and $k \in \mathbb{N}$,
$$\frac{m^k}{(r + 1)^k} \le \mathcal{M}_r(k, m).$$ -/
theorem betaSumMoment_ge_jensen {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (k : ℕ) :
    ((m : ℝ) / ((r : ℝ) + 1)) ^ k ≤ betaSumMoment r k m := by
  have : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  have : ∀ j : Fin m, IsProbabilityMeasure ((fun _ : Fin m ↦ betaMeasure 1 r) j) := fun _ ↦ ‹_›
  let P := Measure.pi (fun _ : Fin m ↦ betaMeasure 1 r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  let a : ℝ := 1 / ((r : ℝ) + 1)
  have ha0 : 0 ≤ a := by positivity
  let Xbar : (Fin m → ℝ) → ℝ := fun x ↦ (∑ i, x i) / (m : ℝ)
  have hint_Xbar : Integrable Xbar P := integrable_sampleMean hr
  have hint_lhs : Integrable (fun x ↦ a ^ k + (k : ℝ) * a ^ (k - 1) * (Xbar x - a)) P :=
    (integrable_const _).add ((hint_Xbar.sub (integrable_const _)).const_mul _)
  have hmono :
      ∫ x, (a ^ k + (k : ℝ) * a ^ (k - 1) * (Xbar x - a)) ∂P ≤ ∫ x, Xbar x ^ k ∂P := by
    refine integral_mono_ae hint_lhs (integrable_sampleMean_pow hr hm k) ?_
    filter_upwards [ae_sampleMean_mem_Icc hr hm] with x hx
    exact pow_ge_tangent k ha0 hx.1
  have hlhs_eval : ∫ x, (a ^ k + (k : ℝ) * a ^ (k - 1) * (Xbar x - a)) ∂P = a ^ k := by
    rw [integral_add (f := fun _ ↦ a ^ k) (g := fun x ↦ (k : ℝ) * a ^ (k - 1) * (Xbar x - a))
        (integrable_const _) ((hint_Xbar.sub (integrable_const _)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub hint_Xbar (integrable_const _), integral_const, probReal_univ, one_smul]
    change a ^ k + (k : ℝ) * a ^ (k - 1) * (∫ x, Xbar x ∂P - a) = a ^ k
    rw [integral_sampleMean hr hm]
    simp [a]
  rw [betaSumMoment_eq_mul_integral_sampleMean_pow hr hm, div_pow]
  calc
    (m : ℝ) ^ k / ((r : ℝ) + 1) ^ k = (m : ℝ) ^ k * a ^ k := by
      simp [a, div_eq_mul_inv]
    _ ≤ (m : ℝ) ^ k * ∫ x, Xbar x ^ k ∂P :=
      mul_le_mul_of_nonneg_left (hlhs_eval ▸ hmono) (by positivity)

/-- **Quadratic Upper Bound**: for $r, m \in \mathbb{N}_{>0}$
and $k \in \mathbb{N}$,
$$\mathcal{M}_r(k, m) \le \frac{m^k}{(r + 1)^k} +
m^{k - 1} \frac{(r + 1)^k - 1 - k r}{(r + 1)^k r (r + 2)}.$$ -/
theorem betaSumMoment_le_jensen {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (k : ℕ) :
    betaSumMoment r k m ≤
      ((m : ℝ) / ((r : ℝ) + 1)) ^ k +
        (m : ℝ) ^ ((k : ℤ) - 1) *
          (((r : ℝ) + 1) ^ k - 1 - (k : ℝ) * (r : ℝ)) /
            (((r : ℝ) + 1) ^ k * (r : ℝ) * ((r : ℝ) + 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  cases k with
  | zero =>
    rw [betaSumMoment_zero_order hr m]
    simp
  | succ k =>
    cases k with
    | zero =>
      -- $k = 1$: exact equality $\mathcal{M}_r(1, m) = m / (r + 1)$
      rw [betaSumMoment_eq_mul_integral_sampleMean_pow hr hm]
      simp only [Nat.zero_add, pow_one, Nat.cast_one, sub_self, zpow_zero, one_mul]
      rw [integral_sampleMean hr hm]
      have hnum : ((r : ℝ) + 1) - 1 - (r : ℝ) = 0 := by ring
      rw [hnum, zero_div, add_zero]
      field_simp [hr1_pos.ne']
      exact le_rfl
    | succ k =>
      -- $k + 2 \ge 2$: apply Lemma `\label{lem:c}` at $a = 1 / (r + 1)$
      have : IsProbabilityMeasure (betaMeasure 1 r) :=
        isProbabilityMeasureBeta zero_lt_one hr_pos
      have : ∀ j : Fin m, IsProbabilityMeasure ((fun _ : Fin m ↦ betaMeasure 1 r) j) := fun _ ↦ ‹_›
      let P := Measure.pi (fun _ : Fin m ↦ betaMeasure 1 r)
      let a : ℝ := 1 / ((r : ℝ) + 1)
      have ha0 : 0 < a := by positivity
      have ha1 : a < 1 := by
        rw [div_lt_one hr1_pos]
        linarith
      let c := jansenQuadraticCoeff (k + 2) a
      let Xbar : (Fin m → ℝ) → ℝ := fun x ↦ (∑ i, x i) / (m : ℝ)
      have hXbar_sq : Integrable (fun x ↦ (Xbar x - a) ^ 2) P := by
        refine Integrable.of_bound (by fun_prop) 1 ?_
        filter_upwards [ae_sampleMean_mem_Icc hr hm] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
        constructor <;> linarith [hx.1, hx.2, ha0, ha1]
      have hint_Xbar : Integrable Xbar P := integrable_sampleMean hr
      have hint_lin : Integrable (fun x ↦ ((k + 2 : ℕ) : ℝ) * a ^ (k + 2 - 1) * (Xbar x - a)) P :=
        (hint_Xbar.sub (integrable_const _)).const_mul _
      have hint_rhs : Integrable
          (fun x ↦ a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 2 - 1) * (Xbar x - a) +
            c * (Xbar x - a) ^ 2) P :=
        ((integrable_const _).add hint_lin).add (hXbar_sq.const_mul _)
      have hmono : ∫ x, Xbar x ^ (k + 2) ∂P ≤
          ∫ x, (a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 2 - 1) * (Xbar x - a) +
            c * (Xbar x - a) ^ 2) ∂P := by
        refine integral_mono_ae (integrable_sampleMean_pow hr hm (k + 2)) hint_rhs ?_
        filter_upwards [ae_sampleMean_mem_Icc hr hm] with x hx
        exact quadratic_upper_bound_pow (by omega : 2 ≤ k + 2) ha0 ha1 hx.1 hx.2
      have hrhs_eval :
          ∫ x, (a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 2 - 1) * (Xbar x - a) +
            c * (Xbar x - a) ^ 2) ∂P =
            a ^ (k + 2) + c * ((r : ℝ) / ((m : ℝ) * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2))) := by
        rw [integral_add
              (f := fun x ↦ a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 2 - 1) * (Xbar x - a))
              (g := fun x ↦ c * (Xbar x - a) ^ 2)
              ((integrable_const _).add hint_lin) (hXbar_sq.const_mul _),
          integral_add (f := fun _ ↦ a ^ (k + 2))
              (g := fun x ↦ ((k + 2 : ℕ) : ℝ) * a ^ (k + 2 - 1) * (Xbar x - a))
              (integrable_const _) hint_lin,
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_sub hint_Xbar (integrable_const _), integral_const, probReal_univ, one_smul,
          integral_const_mul]
        change a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 2 - 1) * (∫ x, Xbar x ∂P - a) +
            c * ∫ x, (Xbar x - a) ^ 2 ∂P = _
        rw [integral_sampleMean hr hm, integral_sq_sampleMean_sub_mean hr hm]
        simp [a]
      rw [betaSumMoment_eq_mul_integral_sampleMean_pow hr hm]
      have hmul_le : (m : ℝ) ^ (k + 2) * ∫ x, Xbar x ^ (k + 2) ∂P ≤
          (m : ℝ) ^ (k + 2) *
            (a ^ (k + 2) + c * ((r : ℝ) / ((m : ℝ) * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2)))) :=
        mul_le_mul_of_nonneg_left (hrhs_eval ▸ hmono) (by positivity)
      refine hmul_le.trans_eq ?_
      have hzpow : (m : ℝ) ^ (((k : ℤ) + 1 + 1) - 1) = (m : ℝ) ^ (k + 1) := by
        have hsub : (((k : ℤ) + 1 + 1) - 1) = ((k + 1 : ℕ) : ℤ) := by omega
        rw [hsub, zpow_natCast]
      have hc_id :
          c * ((r : ℝ) / ((m : ℝ) * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2))) =
            (((r : ℝ) + 1) ^ (k + 2) - 1 - ((k + 2 : ℕ) : ℝ) * (r : ℝ)) /
              ((m : ℝ) * ((r : ℝ) + 1) ^ (k + 2) * (r : ℝ) * ((r : ℝ) + 2)) := by
        dsimp [c, a]
        rw [jansenQuadraticCoeff_def, Nat.add_sub_cancel (k + 1) 1]
        have ha_pow : (1 / ((r : ℝ) + 1)) ^ (k + 1) * ((r : ℝ) + 1) ^ (k + 1) = 1 := by
          rw [← mul_pow, one_div_mul_cancel hr1_pos.ne', one_pow]
        have h1a : (1 - 1 / ((r : ℝ) + 1)) ^ 2 = (r : ℝ) ^ 2 / ((r : ℝ) + 1) ^ 2 := by
          field_simp [hr1_pos.ne']
          ring
        have hnum :
            ((1 / ((r : ℝ) + 1)) ^ (k + 1) *
              (1 / ((r : ℝ) + 1) * ↑(k + 2) - 1 / ((r : ℝ) + 1) - ↑(k + 2)) + 1) *
              ((r : ℝ) + 1) ^ (k + 2) =
            ((r : ℝ) + 1) ^ (k + 2) - 1 - ((k + 2 : ℕ) : ℝ) * (r : ℝ) := by
          rw [pow_succ ((r : ℝ) + 1) (k + 1)]
          calc
            ((1 / ((r : ℝ) + 1)) ^ (k + 1) *
                (1 / ((r : ℝ) + 1) * ↑(k + 2) - 1 / ((r : ℝ) + 1) - ↑(k + 2)) + 1) *
                (((r : ℝ) + 1) ^ (k + 1) * ((r : ℝ) + 1))
              = ((1 / ((r : ℝ) + 1)) ^ (k + 1) * ((r : ℝ) + 1) ^ (k + 1)) *
                  ((1 / ((r : ℝ) + 1) * ↑(k + 2) - 1 / ((r : ℝ) + 1) - ↑(k + 2)) *
                    ((r : ℝ) + 1)) +
                ((r : ℝ) + 1) ^ (k + 1) * ((r : ℝ) + 1) := by ring
            _ = 1 * ((1 / ((r : ℝ) + 1) * ↑(k + 2) - 1 / ((r : ℝ) + 1) - ↑(k + 2)) *
                  ((r : ℝ) + 1)) +
                ((r : ℝ) + 1) ^ (k + 2) := by rw [ha_pow, ← pow_succ]
            _ = _ := by
              field_simp [hr1_pos.ne']
              push_cast
              ring
        rw [h1a, ← hnum]
        field_simp [hm_pos.ne', hr_pos.ne', hr1_pos.ne', (by positivity : (r : ℝ) + 2 ≠ 0)]
      dsimp [a]
      rw [hzpow, hc_id, div_pow, div_pow, one_pow, pow_succ (m : ℝ) (k + 1)]
      field_simp [hm_pos.ne', hr_pos.ne', hr1_pos.ne', (by positivity : (r : ℝ) + 2 ≠ 0)]

/-- Natural-power form of `betaSumMoment_le_jensen` for $k \ge 1$. -/
theorem betaSumMoment_le_jensen_nat {r m k : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    betaSumMoment r k m ≤
      ((m : ℝ) / ((r : ℝ) + 1)) ^ k +
        (m : ℝ) ^ (k - 1) *
          (((r : ℝ) + 1) ^ k - 1 - (k : ℝ) * (r : ℝ)) /
            (((r : ℝ) + 1) ^ k * (r : ℝ) * ((r : ℝ) + 2)) := by
  have h := betaSumMoment_le_jensen hr hm k
  have hzpow : (m : ℝ) ^ ((k : ℤ) - 1) = (m : ℝ) ^ (k - 1) := by
    have hsub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_natCast]
  rwa [hzpow] at h

/-- **Jensen Lower Bound** stated directly for
any family $X_1, \dots, X_m$ of i.i.d. $\mathrm{Beta}(1, r)$ random variables on $(\Omega, P)$. -/
theorem moment_sum_betaMeasure_ge_jensen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {X : Fin m → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (betaMeasure 1 r) P) (k : ℕ) :
    ((m : ℝ) / ((r : ℝ) + 1)) ^ k ≤ moment (∑ i, X i) k P := by
  rw [betaSumMoment_eq_moment_sum hindep hX]
  exact betaSumMoment_ge_jensen hr hm k

/-- **Quadratic Upper Bound** stated directly for any family
$X_1, \dots, X_m$ of i.i.d. $\mathrm{Beta}(1, r)$ random variables on $(\Omega, P)$. -/
theorem moment_sum_betaMeasure_le_jensen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {X : Fin m → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (betaMeasure 1 r) P) (k : ℕ) :
    moment (∑ i, X i) k P ≤
      ((m : ℝ) / ((r : ℝ) + 1)) ^ k +
        (m : ℝ) ^ ((k : ℤ) - 1) *
          (((r : ℝ) + 1) ^ k - 1 - (k : ℝ) * (r : ℝ)) /
            (((r : ℝ) + 1) ^ k * (r : ℝ) * ((r : ℝ) + 2)) := by
  rw [betaSumMoment_eq_moment_sum hindep hX]
  exact betaSumMoment_le_jensen hr hm k

/-- **Large-$m$ Moment Asymptotic Equivalence** (`HAL_article.tex`, lines 138–139):
for fixed $r \in \mathbb{N}_{>0}$ and $k \in \mathbb{N}$,
$$\lim_{m \to +\infty} \frac{\mathcal{M}_r(k, m)}{(m / (r + 1))^k} = 1.$$ -/
theorem tendsto_betaSumMoment_jensen_ratio (r k : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun m : ℕ ↦
      betaSumMoment r k m / ((m : ℝ) / ((r : ℝ) + 1)) ^ k) atTop (𝓝 1) := by
  let c : ℝ := ((r : ℝ) + 1) ^ k - 1 - (k : ℝ) * (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 2) := by positivity
  have hlim_upper :
      Tendsto (fun m : ℕ ↦ (1 : ℝ) + c / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2))) atTop (𝓝 1) := by
    have hmul : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((r : ℝ) * ((r : ℝ) + 2))) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hden_pos
    have hzero : Tendsto (fun m : ℕ ↦ c / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2))) atTop (𝓝 0) := by
      simpa only [mul_assoc] using tendsto_const_nhds.div_atTop hmul
    simpa using tendsto_const_nhds.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hB_pos : (0 : ℝ) < ((m : ℝ) / ((r : ℝ) + 1)) ^ k := by positivity
    exact (one_le_div hB_pos).mpr (betaSumMoment_ge_jensen hr hm k)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hB_pos : (0 : ℝ) < ((m : ℝ) / ((r : ℝ) + 1)) ^ k := by positivity
    refine (div_le_iff₀' hB_pos).mpr ?_
    refine (betaSumMoment_le_jensen hr hm k).trans_eq ?_
    have hzpow : (m : ℝ) ^ ((k : ℤ) - 1) = (m : ℝ) ^ k / (m : ℝ) := by
      rw [zpow_sub₀ hm_pos.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
    rw [hzpow, div_pow]
    dsimp [c]
    field_simp [hm_pos.ne', hr_pos.ne', hr1_pos.ne', (by positivity : (r : ℝ) + 2 ≠ 0)]

/-- Large-$m$ lower bound for $r$-associated Stirling numbers (eq. (10), lines 187–189):
$$S_r(p, m) \ge \frac{p! m^{p - r m}}{m! (r!)^m (p - r m)! (r + 1)^{p - r m}}.$$ -/
theorem associatedStirlingSecond_ge_jensen
    {m r p : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : r * m ≤ p) :
    ((p ! : ℝ) * (m : ℝ) ^ (p - r * m)) /
      ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ) * ((r : ℝ) + 1) ^ (p - r * m)) ≤
      (Nat.stirlingSecondAssoc r p m : ℝ) := by
  rw [associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment hm hr hp]
  have hpref_nonneg : 0 ≤ (p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ)) := by
    positivity
  calc
    ((p ! : ℝ) * (m : ℝ) ^ (p - r * m)) /
        ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ) * ((r : ℝ) + 1) ^ (p - r * m))
      = ((p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ))) *
          ((m : ℝ) / ((r : ℝ) + 1)) ^ (p - r * m) := by
        rw [div_pow]
        ring
    _ ≤ ((p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ))) *
          betaSumMoment r (p - r * m) m :=
        mul_le_mul_of_nonneg_left (betaSumMoment_ge_jensen hr hm (p - r * m)) hpref_nonneg

/-- Large-$m$ upper bound for $r$-associated Stirling numbers (eq. (10), lines 187–191):
$$S_r(p, m) \le \frac{p! m^{p - r m}}{m! (r!)^m (p - r m)! (r + 1)^{p - r m}}
\left(1 + \frac{(r + 1)^{p - r m} - 1 - r(p - r m)}{m r (r + 2)}\right).$$ -/
theorem associatedStirlingSecond_le_jensen
    {m r p : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : r * m ≤ p) :
    (Nat.stirlingSecondAssoc r p m : ℝ) ≤
      (((p ! : ℝ) * (m : ℝ) ^ (p - r * m)) /
        ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ) * ((r : ℝ) + 1) ^ (p - r * m))) *
        (1 + (((r : ℝ) + 1) ^ (p - r * m) - 1 - (r : ℝ) * ((p - r * m : ℕ) : ℝ)) /
          ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment hm hr hp]
  have hpref_nonneg : 0 ≤ (p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ)) := by
    positivity
  refine (mul_le_mul_of_nonneg_left (betaSumMoment_le_jensen hr hm (p - r * m))
    hpref_nonneg).trans_eq ?_
  set k := p - r * m
  have hzpow : (m : ℝ) ^ ((k : ℤ) - 1) = (m : ℝ) ^ k / (m : ℝ) := by
    rw [zpow_sub₀ hm_pos.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
  rw [hzpow, div_pow]
  field_simp [hm_pos.ne', hr_pos.ne', hr1_pos.ne', (by positivity : (r : ℝ) + 2 ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m ! : ℝ) ≠ 0),
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r) : (r ! : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k ! : ℝ) ≠ 0)]

/-- **Large-$m$ Asymptotic Equivalence** (`HAL_article.tex`, lines 138–139, 193):
for fixed $r \in \mathbb{N}_{>0}$ and $d = p - r m \in \mathbb{N}$,
$$\lim_{m \to +\infty} \frac{S_r(r m + d, m)}
{\frac{(r m + d)!\, m^d}{m!\, (r!)^m\, d!\, (r + 1)^d}} = 1.$$ -/
theorem tendsto_associatedStirlingSecond_jensen_ratio (r d : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun m : ℕ ↦
      (Nat.stirlingSecondAssoc r (r * m + d) m : ℝ) /
        ((((r * m + d)! : ℝ) * (m : ℝ) ^ d) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) * ((r : ℝ) + 1) ^ d))) atTop (𝓝 1) := by
  let c : ℝ := ((r : ℝ) + 1) ^ d - 1 - (r : ℝ) * (d : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hden_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 2) := by positivity
  have hlim_upper :
      Tendsto (fun m : ℕ ↦ (1 : ℝ) + c / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2))) atTop (𝓝 1) := by
    have hmul : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((r : ℝ) * ((r : ℝ) + 2))) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hden_pos
    have hzero : Tendsto (fun m : ℕ ↦ c / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2))) atTop (𝓝 0) := by
      simpa only [mul_assoc] using tendsto_const_nhds.div_atTop hmul
    simpa using tendsto_const_nhds.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hge := associatedStirlingSecond_ge_jensen hm hr (Nat.le_add_right (r * m) d)
    rw [Nat.add_sub_cancel_left] at hge
    have hB_pos : (0 : ℝ) <
        (((r * m + d)! : ℝ) * (m : ℝ) ^ d) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) * ((r : ℝ) + 1) ^ d) := by
      positivity
    exact (one_le_div hB_pos).mpr hge
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hle := associatedStirlingSecond_le_jensen hm hr (Nat.le_add_right (r * m) d)
    rw [Nat.add_sub_cancel_left] at hle
    have hB_pos : (0 : ℝ) <
        (((r * m + d)! : ℝ) * (m : ℝ) ^ d) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) * ((r : ℝ) + 1) ^ d) := by
      positivity
    exact (div_le_iff₀' hB_pos).mpr hle

end SampleMeanBounds

end Papers.arxiv_2601_08453
