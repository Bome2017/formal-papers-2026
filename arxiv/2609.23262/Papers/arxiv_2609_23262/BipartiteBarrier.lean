module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Gutin, Y. Hao, Y. Zhou, "An
   $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity", arXiv:2609.23262,
   https://arxiv.org/abs/2609.23262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Bipartite Potential Barrier, Component Size, and Quantitative Thresholds

This module formalizes under standard Lean axioms the graph-theoretic potential barrier,
bipartite separator component-order bound, singleton-pruning inequality, two-point dyadic
moment inequality, and quantitative logarithmic threshold estimates from Gutin, Hao, and Zhou,
*An $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity* (`arXiv:2609.23262`).

## Main declarations

* `Papers.arxiv_2609_23262.singletonWeight`: the singleton weight $\omega(k, d)$ balancing
  low-degree singleton pruning against the bipartite potential barrier on $[k + 1, d - 1]$.
* `Papers.arxiv_2609_23262.bipartite_degree_potential_ge_one`: every bipartite graph $Q$ on
  $z \in [k + 1, d - 1]$ vertices satisfies
  $\omega \sum_{v \in V(Q)} 2^{-d_Q(v)/(k - 1)} \ge 1$.
* `Papers.arxiv_2609_23262.bipartite_component_card_ge` and
  `Papers.arxiv_2609_23262.bipartite_component_ncard_ge_add_one`: for a bipartite graph $Q$
  with $\delta(Q) \ge k$ and a vertex set $S$ with $|S| \le k - 1$, every connected component of
  $Q - S$ has at least $2k - |S| \ge k + 1$ vertices.
* `Papers.arxiv_2609_23262.singleton_low_degree_term_ge` and
  `Papers.arxiv_2609_23262.singleton_prune_potential_lt`: removing a singleton of degree at
  most $k - 1$ strictly decreases any potential below $1$.
* `Papers.arxiv_2609_23262.dyadic_pair_moment_le` and
  `Papers.arxiv_2609_23262.dyadic_pair_nat_moment_le`: the two-point moment inequality
  $\frac{1}{2}(2^{-x} + 2^{-y}) \le (3/4)^{x + y}$ on $[0, 1]^2$.
* `Papers.arxiv_2609_23262.quantitativeThreshold` and
  `Papers.arxiv_2609_23262.explicitPartThreshold`: the connectivity threshold $s(k, n, d)$ and
  explicit admissibility threshold $d(k, n) = \lfloor (k - 1)\log_{4/3}(n/(k - 1)) \rfloor + 1$.
* `Papers.arxiv_2609_23262.two_mul_lt_explicitPartThreshold`,
  `Papers.arxiv_2609_23262.explicitPartThreshold_cond`,
  `Papers.arxiv_2609_23262.quantitativeThreshold_singleton_decay`,
  `Papers.arxiv_2609_23262.mul_singletonWeight_le`, and
  `Papers.arxiv_2609_23262.quantitativeThreshold_le_floor_six_mul_logb`: the analytic
  estimates deriving $s \le \lfloor 6(k - 1)\log_2(n/(k - 1)) \rfloor$ for $2 \le k \le n / 2$.

## Source correspondence

* Section 3, eq. (4): `singletonWeight` and its positivity/branch bounds.
* Section 3, Lemma 3.4: `bipartite_degree_potential_ge_one`.
* Section 3, Lemma 3.5: `bipartite_component_card_ge`,
  `bipartite_component_ncard_ge_add_one`, and `bipartite_component_filter_card_ge`.
* Section 3, Claim 3.7 pruning step (lines 240--249): `singleton_low_degree_term_ge`,
  `singleton_degree_le_term_ge`, and `singleton_prune_potential_lt`.
* Section 4, Claim 4.2 moment bound (eq. (10), line 327): `dyadic_pair_moment_le` and
  `dyadic_pair_nat_moment_le`.
* Section 4, eqs. (8)--(9) and (11)--(12), and Proof of Theorem 1.1 (lines 293--396):
  `quantitativeThreshold`, `explicitPartThreshold`, `two_mul_lt_explicitPartThreshold`,
  `explicitPartThreshold_cond`, `quantitativeThreshold_singleton_decay`,
  `mul_singletonWeight_le`, and `quantitativeThreshold_le_floor_six_mul_logb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23262

open Finset

/-! ### Private analytic helpers -/

/-- The function $x \mapsto \ln x - c x$ is concave on $(0, \infty)$ for any $c \in \mathbb{R}$. -/
private lemma concaveOn_log_sub_mul (c : ℝ) :
    ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ Real.log x - c * x) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hlog ⊢
  linarith

/-- The function $x \mapsto c x - \ln x$ is convex on $(0, \infty)$ for any $c \in \mathbb{R}$. -/
private lemma convexOn_mul_sub_log (c : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ c * x - Real.log x) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hlog ⊢
  linarith

/-- Weighted AM-GM linear upper bound $b^t \le (1 - t) + b t$ for $b \ge 0$ and $t \in [0, 1]$. -/
private lemma rpow_le_one_sub_add_mul {b t : ℝ} (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b ^ t ≤ (1 - t) + b * t := by
  have hw := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - t) (w₂ := t) (p₁ := 1) (p₂ := b)
    (by linarith) ht0 zero_le_one hb (by ring)
  simpa [mul_comm t b] using hw

/-- Rational upper bound $\ln 2 < 7 / 10$ deduced from $e > 2.7182818283$. -/
private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have hexp : (2 : ℝ) ^ (10 : ℕ) < Real.exp 7 := by
    have h1 : (2 : ℝ) ^ (10 : ℕ) < (2.7182818283 : ℝ) ^ (7 : ℕ) := by norm_num
    have h2 : (2.7182818283 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) := by
      gcongr
      exact Real.exp_one_gt_d9
    have h3 : (Real.exp 1) ^ (7 : ℕ) = Real.exp 7 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hlog := Real.log_lt_log (by positivity) hexp
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith

/-- Rational lower bound $2 / 7 < \ln(4 / 3)$ deduced from $e < 2.7182818286$. -/
private lemma two_sevenths_lt_log_four_thirds : 2 / 7 < Real.log (4 / 3) := by
  have hexp : Real.exp 2 < (4 / 3 : ℝ) ^ (7 : ℕ) := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h2 : (Real.exp 1) ^ (2 : ℕ) < (2.7182818286 : ℝ) ^ (2 : ℕ) := by
      gcongr
      exact Real.exp_one_lt_d9
    have h3 : (2.7182818286 : ℝ) ^ (2 : ℕ) < (4 / 3 : ℝ) ^ (7 : ℕ) := by norm_num
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- Base-change upper bound $\log_{4/3} 2 < 49 / 20$. -/
private lemma logb_four_thirds_two_lt : Real.logb (4 / 3) 2 < 49 / 20 := by
  rw [Real.logb]
  have h1 : Real.log 2 < 7 / 10 := log_two_lt_seven_tenths
  have h2 : 2 / 7 < Real.log (4 / 3) := two_sevenths_lt_log_four_thirds
  have hpos : 0 < Real.log (4 / 3) := by linarith
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- Positivity of $(k : \mathbb{R}) - 1$ for $k \ge 2$. -/
private lemma sub_one_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) - 1 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-! ### Singleton weight -/

/-- The singleton potential weight
$$\omega(k, d) = \max\left\{2(1 - 2^{-1/(k-1)}),\, \frac{2^{(k+1)/(2(k-1))}}{k+1},\,
\frac{2^{(d-1)/(2(k-1))}}{d-1}\right\}.$$ -/
noncomputable def singletonWeight (k d : ℕ) : ℝ :=
  max (2 * (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1))))
    (max ((2 : ℝ) ^ (((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) / ((k : ℝ) + 1))
      ((2 : ℝ) ^ (((d : ℝ) - 1) / (2 * ((k : ℝ) - 1))) / ((d : ℝ) - 1)))

/-- Definitional unfolding of `singletonWeight`. -/
theorem singletonWeight_def (k d : ℕ) :
    singletonWeight k d =
      max (2 * (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1))))
        (max ((2 : ℝ) ^ (((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) / ((k : ℝ) + 1))
          ((2 : ℝ) ^ (((d : ℝ) - 1) / (2 * ((k : ℝ) - 1))) / ((d : ℝ) - 1))) := by
  rfl

/-- `singletonWeight k d` is at least its first branch $2(1 - 2^{-1/(k - 1)})$. -/
theorem le_singletonWeight_first (k d : ℕ) :
    2 * (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1))) ≤ singletonWeight k d := by
  exact le_max_left _ _

/-- `singletonWeight k d` is at least its second branch $2^{(k + 1)/(2(k - 1))} / (k + 1)$. -/
theorem le_singletonWeight_second (k d : ℕ) :
    (2 : ℝ) ^ (((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) / ((k : ℝ) + 1) ≤ singletonWeight k d := by
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- `singletonWeight k d` is at least its third branch $2^{(d - 1)/(2(k - 1))} / (d - 1)$. -/
theorem le_singletonWeight_third (k d : ℕ) :
    (2 : ℝ) ^ (((d : ℝ) - 1) / (2 * ((k : ℝ) - 1))) / ((d : ℝ) - 1) ≤ singletonWeight k d := by
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- The singleton weight $\omega(k, d)$ is strictly positive whenever $k \ge 2$. -/
theorem singletonWeight_pos {k d : ℕ} (hk : 2 ≤ k) : 0 < singletonWeight k d := by
  have hexp_neg : -(1 : ℝ) / ((k : ℝ) - 1) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (sub_one_pos_of_two_le hk)
  have hrpow_lt : (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_neg
  linarith [le_singletonWeight_first k d]

/-! ### Bipartite degree-potential barrier -/

/-- Every finite bipartite graph $Q$ whose order $z = |V(Q)|$ satisfies $k + 1 \le z \le d - 1$
with $k \ge 2$ obeys the potential barrier
$$1 \le \omega(k, d) \sum_{v \in V(Q)} 2^{-d_Q(v)/(k - 1)}.$$ -/
theorem bipartite_degree_potential_ge_one {VQ : Type*} [Fintype VQ]
    (Q : SimpleGraph VQ) [DecidableRel Q.Adj] {k d : ℕ}
    (hk : 2 ≤ k) (hbip : Q.IsBipartite)
    (hkz : k + 1 ≤ Fintype.card VQ) (hzd : Fintype.card VQ ≤ d - 1) :
    1 ≤ singletonWeight k d *
      ∑ v : VQ, (2 : ℝ) ^ (-(Q.degree v : ℝ) / ((k : ℝ) - 1)) := by
  classical
  let z : ℕ := Fintype.card VQ
  have hd_ge : 1 ≤ d := by omega
  have hz_pos : (0 : ℝ) < (z : ℝ) := by
    have : 0 < z := by omega
    positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_one_pos_of_two_le hk
  -- Step 1: Mantel's bound for bipartite graphs gives ∑ v, deg(v) ≤ z^2 / 2.
  have hedge_enat : 4 * Q.edgeSet.encard ≤ ENat.card VQ ^ 2 := hbip.four_mul_encard_edgeSet_le
  have hedge_nat : 4 * #Q.edgeFinset ≤ z ^ 2 := by
    rw [← Q.coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard,
      ENat.card_eq_coe_fintype_card] at hedge_enat
    exact_mod_cast hedge_enat
  have hdeg_nat : 2 * ∑ v : VQ, Q.degree v ≤ z ^ 2 := by
    rw [Q.sum_degrees_eq_twice_card_edges]; omega
  have hdeg_real : ∑ v : VQ, (Q.degree v : ℝ) ≤ (z : ℝ) ^ 2 / 2 := by
    have hcast : (2 : ℝ) * ∑ v : VQ, (Q.degree v : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hdeg_nat
    linarith
  -- Step 2: Jensen's inequality on x ↦ 2^x bounds the degree-potential sum from below.
  have hjensen :=
    (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).map_sum_le (t := Finset.univ)
      (w := fun _ : VQ ↦ (z : ℝ)⁻¹) (p := fun v : VQ ↦ -(Q.degree v : ℝ) / ((k : ℝ) - 1))
      (fun _ _ ↦ by positivity) (by simp [z, hz_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hexp_le :
      -(z : ℝ) / (2 * ((k : ℝ) - 1)) ≤
        (z : ℝ)⁻¹ * ∑ v : VQ, -(Q.degree v : ℝ) / ((k : ℝ) - 1) := by
    have hsum_eq :
        (z : ℝ)⁻¹ * ∑ v : VQ, -(Q.degree v : ℝ) / ((k : ℝ) - 1) =
          -(∑ v : VQ, (Q.degree v : ℝ)) / ((z : ℝ) * ((k : ℝ) - 1)) := by
      simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      field_simp [hz_pos.ne', hk1_pos.ne']
    rw [hsum_eq, le_div_iff₀ (mul_pos hz_pos hk1_pos)]
    have haux : -(z : ℝ) / (2 * ((k : ℝ) - 1)) * ((z : ℝ) * ((k : ℝ) - 1)) =
        -((z : ℝ) ^ 2 / 2) := by field_simp [hk1_pos.ne']
    linarith
  have hsum_ge :
      (z : ℝ) * (2 : ℝ) ^ (-(z : ℝ) / (2 * ((k : ℝ) - 1))) ≤
        ∑ v : VQ, (2 : ℝ) ^ (-(Q.degree v : ℝ) / ((k : ℝ) - 1)) := by
    have hrpow_le :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le).trans hjensen
    have hmul := mul_le_mul_of_nonneg_left hrpow_le hz_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul] at hmul
  -- Step 3: Concavity of x ↦ ln x - (ln 2 / (2(k - 1))) * x on [k + 1, d - 1].
  let c : ℝ := Real.log 2 / (2 * ((k : ℝ) - 1))
  let φ : ℝ → ℝ := fun x ↦ Real.log x - c * x
  have hk1_mem : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hd1_real_ge : (k : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hkz
  have hzd_real : (z : ℝ) ≤ (d : ℝ) - 1 := by
    have hcast : (z : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hzd
    rwa [Nat.cast_sub hd_ge, Nat.cast_one] at hcast
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := lt_of_lt_of_le hk1_mem (hd1_real_ge.trans hzd_real)
  have hmin_le : min (φ ((k : ℝ) + 1)) (φ ((d : ℝ) - 1)) ≤ φ (z : ℝ) :=
    (concaveOn_log_sub_mul c).min_le_of_mem_Icc hk1_mem hd1_pos ⟨hd1_real_ge, hzd_real⟩
  have hexp_φ : ∀ {x : ℝ}, 0 < x →
      Real.exp (φ x) = x * (2 : ℝ) ^ (-x / (2 * ((k : ℝ) - 1))) := by
    intro x hx
    change Real.exp (Real.log x - c * x) = x * (2 : ℝ) ^ (-x / (2 * ((k : ℝ) - 1)))
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 2; dsimp [c]; ring
  have hend_cancel : ∀ {x : ℝ}, 0 < x →
      ((2 : ℝ) ^ (x / (2 * ((k : ℝ) - 1))) / x) *
        (x * (2 : ℝ) ^ (-x / (2 * ((k : ℝ) - 1)))) = 1 := by
    intro x hx
    calc
      ((2 : ℝ) ^ (x / (2 * ((k : ℝ) - 1))) / x) * (x * (2 : ℝ) ^ (-x / (2 * ((k : ℝ) - 1))))
        = (2 : ℝ) ^ (x / (2 * ((k : ℝ) - 1))) * (2 : ℝ) ^ (-x / (2 * ((k : ℝ) - 1))) := by
            field_simp [hx.ne']
      _ = (2 : ℝ) ^ (x / (2 * ((k : ℝ) - 1)) + (-x / (2 * ((k : ℝ) - 1)))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = 1 := by
            have : x / (2 * ((k : ℝ) - 1)) + (-x / (2 * ((k : ℝ) - 1))) = 0 := by ring
            rw [this, Real.rpow_zero]
  have hω_nonneg : 0 ≤ singletonWeight k d := (singletonWeight_pos hk).le
  suffices hbar : 1 ≤ singletonWeight k d *
      ((z : ℝ) * (2 : ℝ) ^ (-(z : ℝ) / (2 * ((k : ℝ) - 1)))) from
    hbar.trans (mul_le_mul_of_nonneg_left hsum_ge hω_nonneg)
  rcases le_total (φ ((k : ℝ) + 1)) (φ ((d : ℝ) - 1)) with hle | hle
  · rw [min_eq_left hle] at hmin_le
    have hexp_mono := Real.exp_le_exp.mpr hmin_le
    rw [hexp_φ hk1_mem, hexp_φ hz_pos] at hexp_mono
    have hsec := le_singletonWeight_second k d
    calc
      (1 : ℝ) = ((2 : ℝ) ^ (((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) / ((k : ℝ) + 1)) *
            (((k : ℝ) + 1) * (2 : ℝ) ^ (-((k : ℝ) + 1) / (2 * ((k : ℝ) - 1)))) :=
            (hend_cancel hk1_mem).symm
      _ ≤ singletonWeight k d * ((z : ℝ) * (2 : ℝ) ^ (-(z : ℝ) / (2 * ((k : ℝ) - 1)))) := by
            gcongr
  · rw [min_eq_right hle] at hmin_le
    have hexp_mono := Real.exp_le_exp.mpr hmin_le
    rw [hexp_φ hd1_pos, hexp_φ hz_pos] at hexp_mono
    have hthird := le_singletonWeight_third k d
    calc
      (1 : ℝ) = ((2 : ℝ) ^ (((d : ℝ) - 1) / (2 * ((k : ℝ) - 1))) / ((d : ℝ) - 1)) *
            (((d : ℝ) - 1) * (2 : ℝ) ^ (-((d : ℝ) - 1) / (2 * ((k : ℝ) - 1)))) :=
            (hend_cancel hd1_pos).symm
      _ ≤ singletonWeight k d * ((z : ℝ) * (2 : ℝ) ^ (-(z : ℝ) / (2 * ((k : ℝ) - 1)))) := by
            gcongr

/-! ### Component size in bipartite graphs of minimum degree at least $k$ -/

/-- If $Q$ is a finite bipartite graph with minimum degree $\delta(Q) \ge k \ge 1$ and $S$ is a
vertex subset with $|S| \le k - 1$, then every connected component $C$ of $Q - S$ has order at
least $2k - |S| \ge k + 1$. -/
theorem bipartite_component_card_ge {VQ : Type*} [Fintype VQ]
    (Q : SimpleGraph VQ) [DecidableRel Q.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hbip : Q.IsBipartite) (hmin : k ≤ Q.minDegree)
    (S : Finset VQ) (hS : S.card ≤ k - 1)
    (C : (Q.induce (S : Set VQ)ᶜ).ConnectedComponent) :
    2 * k - S.card ≤ C.supp.ncard ∧ k + 1 ≤ 2 * k - S.card := by
  classical
  refine ⟨?_, by omega⟩
  obtain ⟨c⟩ := hbip
  let Csub : Finset ↑(S : Set VQ)ᶜ := C.supp.toFinset
  let Cfin : Finset VQ := Csub.map (Function.Embedding.subtype _)
  have hCcard : C.supp.ncard = Cfin.card := by
    rw [Set.ncard_eq_toFinset_card' C.supp]
    exact (Finset.card_map _).symm
  have hmem_Cfin : ∀ x : VQ, x ∈ Cfin ↔ ∃ hx : x ∉ S, (⟨x, hx⟩ : ↑(S : Set VQ)ᶜ) ∈ C.supp := by
    intro x
    simp [Cfin, Csub]
  have hdisj_CS : Disjoint Cfin S := by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨hxS, -⟩ := (hmem_Cfin x).mp hx
    exact hxS
  have hclosed : ∀ {u w : VQ}, u ∈ Cfin → w ∉ S → Q.Adj u w → w ∈ Cfin := by
    intro u w hu hw hadj
    obtain ⟨huS, huC⟩ := (hmem_Cfin u).mp hu
    have hadj' : (Q.induce (S : Set VQ)ᶜ).Adj ⟨u, huS⟩ ⟨w, hw⟩ := hadj
    exact (hmem_Cfin w).mpr ⟨hw, C.mem_supp_of_adj_mem_supp huC hadj'⟩
  obtain ⟨u0_sub, hu0_sub⟩ := C.nonempty_supp
  let u0 : VQ := u0_sub.1
  have hu0 : u0 ∈ Cfin := (hmem_Cfin u0).mpr ⟨u0_sub.2, hu0_sub⟩
  have hdeg_u0 : k ≤ Q.degree u0 := hmin.trans (Q.minDegree_le_degree u0)
  have hsdiff_ne : (Q.neighborFinset u0 \ S).Nonempty := by
    apply Finset.card_pos.mp
    have hle_u : Q.degree u0 ≤ (Q.neighborFinset u0 ∪ S).card := by
      rw [← Q.card_neighborFinset_eq_degree u0]
      exact Finset.card_le_card Finset.subset_union_left
    have hcard_eq := Finset.card_sdiff_add_card (Q.neighborFinset u0) S
    omega
  obtain ⟨w0, hw0_mem⟩ := hsdiff_ne
  rw [Finset.mem_sdiff, Q.mem_neighborFinset] at hw0_mem
  have hw0 : w0 ∈ Cfin := hclosed hu0 hw0_mem.2 hw0_mem.1
  have hdeg_w0 : k ≤ Q.degree w0 := hmin.trans (Q.minDegree_le_degree w0)
  have hcol_ne : c u0 ≠ c w0 := c.valid hw0_mem.1
  let P1 : Finset VQ := (Cfin ∪ S).filter (fun x ↦ c x = c w0)
  let P2 : Finset VQ := (Cfin ∪ S).filter (fun x ↦ c x = c u0)
  have hPdisj : Disjoint P1 P2 := by
    refine Finset.disjoint_filter.mpr ?_
    intro x _ hx1 hx2
    exact hcol_ne (hx2.symm.trans hx1)
  have hfin2_eq : ∀ a b x : Fin 2, a ≠ b → a ≠ x → x = b := by
    intro a b x hab hax
    omega
  have hsub1 : Q.neighborFinset u0 ⊆ P1 := by
    intro x hx
    rw [Q.mem_neighborFinset] at hx
    refine Finset.mem_filter.mpr ⟨?_, hfin2_eq (c u0) (c w0) (c x) hcol_ne (c.valid hx)⟩
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_right _ hxS
    · exact Finset.mem_union_left _ (hclosed hu0 hxS hx)
  have hsub2 : Q.neighborFinset w0 ⊆ P2 := by
    intro x hx
    rw [Q.mem_neighborFinset] at hx
    refine Finset.mem_filter.mpr ⟨?_, hfin2_eq (c w0) (c u0) (c x) hcol_ne.symm (c.valid hx)⟩
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_right _ hxS
    · exact Finset.mem_union_left _ (hclosed hw0 hxS hx)
  have hPunion : P1 ∪ P2 ⊆ Cfin ∪ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_deg : 2 * k ≤ Cfin.card + S.card := by
    calc
      2 * k ≤ Q.degree u0 + Q.degree w0 := by omega
      _ = (Q.neighborFinset u0).card + (Q.neighborFinset w0).card := by
            simp [Q.card_neighborFinset_eq_degree]
      _ ≤ P1.card + P2.card := add_le_add (Finset.card_le_card hsub1) (Finset.card_le_card hsub2)
      _ = (P1 ∪ P2).card := (Finset.card_union_of_disjoint hPdisj).symm
      _ ≤ (Cfin ∪ S).card := Finset.card_le_card hPunion
      _ = Cfin.card + S.card := Finset.card_union_of_disjoint hdisj_CS
  rw [hCcard]
  omega

/-- Direct lower bound $k + 1 \le |V(C)|$ on the support cardinality of any component $C$ of
$Q - S$ when $Q$ is bipartite with $\delta(Q) \ge k \ge 1$ and $|S| \le k - 1$. -/
theorem bipartite_component_ncard_ge_add_one {VQ : Type*} [Fintype VQ]
    (Q : SimpleGraph VQ) [DecidableRel Q.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hbip : Q.IsBipartite) (hmin : k ≤ Q.minDegree)
    (S : Finset VQ) (hS : S.card ≤ k - 1)
    (C : (Q.induce (S : Set VQ)ᶜ).ConnectedComponent) :
    k + 1 ≤ C.supp.ncard := by
  have h := bipartite_component_card_ge Q hk hbip hmin S hS C
  exact h.2.trans h.1

/-- `Finset`-filter cardinality formulation of the bipartite component-order bound on $Q - S$. -/
theorem bipartite_component_filter_card_ge {VQ : Type*} [Fintype VQ]
    (Q : SimpleGraph VQ) [DecidableRel Q.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hbip : Q.IsBipartite) (hmin : k ≤ Q.minDegree)
    (S : Finset VQ) (hS : S.card ≤ k - 1)
    (C : (Q.induce (S : Set VQ)ᶜ).ConnectedComponent)
    [Fintype ↑(S : Set VQ)ᶜ]
    [DecidablePred fun u : ↑(S : Set VQ)ᶜ ↦ (Q.induce (S : Set VQ)ᶜ).connectedComponentMk u = C] :
    2 * k - S.card ≤
      (Finset.univ.filter
        (fun u : ↑(S : Set VQ)ᶜ ↦ (Q.induce (S : Set VQ)ᶜ).connectedComponentMk u = C)).card ∧
      k + 1 ≤
      (Finset.univ.filter
        (fun u : ↑(S : Set VQ)ᶜ ↦ (Q.induce (S : Set VQ)ᶜ).connectedComponentMk u = C)).card := by
  have hbase := bipartite_component_card_ge Q hk hbip hmin S hS C
  let F : Finset ↑(S : Set VQ)ᶜ :=
    Finset.univ.filter
      (fun u : ↑(S : Set VQ)ᶜ ↦ (Q.induce (S : Set VQ)ᶜ).connectedComponentMk u = C)
  have hsupp_eq : C.supp = (F : Set ↑(S : Set VQ)ᶜ) := by
    ext u
    simp [F, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hcard_eq : C.supp.ncard = F.card := by
    rw [hsupp_eq, Set.ncard_coe_finset]
  rw [← hcard_eq]
  exact ⟨hbase.1, hbase.2.trans hbase.1⟩

/-! ### Singleton-pruning inequalities -/

/-- At degree $k - 1$, a singleton contributes at least $1 - 2^{-1/(k - 1)}$ to the potential. -/
theorem singleton_low_degree_term_ge {k d : ℕ} (hk : 2 ≤ k) :
    1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)) ≤
      singletonWeight k d * (2 : ℝ) ^ (-((k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_one_pos_of_two_le hk
  have hexp_eq : -((k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp [hk1_pos.ne']
  rw [hexp_eq, show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num]
  linarith [le_singletonWeight_first k d]

/-- Any singleton of degree $m \le k - 1$ contributes at least $1 - 2^{-1/(k - 1)}$ to the
potential. -/
theorem singleton_degree_le_term_ge {k d m : ℕ} (hk : 2 ≤ k) (hm : m ≤ k - 1) :
    1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)) ≤
      singletonWeight k d * (2 : ℝ) ^ (-(m : ℝ) / ((k : ℝ) - 1)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_one_pos_of_two_le hk
  have hexp_le : -((k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1) ≤ -(m : ℝ) / ((k : ℝ) - 1) := by
    apply div_le_div_of_nonneg_right _ hk1_pos.le
    have : (m : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    linarith
  have hrpow_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
  exact (singleton_low_degree_term_ge hk).trans
    (mul_le_mul_of_nonneg_left hrpow_le (singletonWeight_pos hk).le)

/-- Pruning a low-degree singleton from a part set of potential $\phi < 1$ strictly decreases the
potential whenever $\phi' \le 2^{1/(k - 1)}(\phi - (1 - 2^{-1/(k - 1)}))$. -/
theorem singleton_prune_potential_lt {k : ℕ} {phi phi' : ℝ}
    (hk : 2 ≤ k) (hphi : phi < 1)
    (hle : phi' ≤ (2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) *
      (phi - (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1))))) :
    phi' < phi := by
  let u : ℝ := (1 : ℝ) / ((k : ℝ) - 1)
  have hu_pos : 0 < u := div_pos zero_lt_one (sub_one_pos_of_two_le hk)
  have hneg_u : -(1 : ℝ) / ((k : ℝ) - 1) = -u := by dsimp [u]; ring
  have hcancel : (2 : ℝ) ^ u * (2 : ℝ) ^ (-u) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  have hid : (2 : ℝ) ^ u * (phi - (1 - (2 : ℝ) ^ (-u))) =
      phi + ((2 : ℝ) ^ u - 1) * (phi - 1) := by
    calc
      (2 : ℝ) ^ u * (phi - (1 - (2 : ℝ) ^ (-u)))
        = (2 : ℝ) ^ u * phi - (2 : ℝ) ^ u + (2 : ℝ) ^ u * (2 : ℝ) ^ (-u) := by ring
      _ = (2 : ℝ) ^ u * phi - (2 : ℝ) ^ u + 1 := by rw [hcancel]
      _ = phi + ((2 : ℝ) ^ u - 1) * (phi - 1) := by ring
  have htwo_gt : 1 < (2 : ℝ) ^ u := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hu_pos
  have hprod_neg : ((2 : ℝ) ^ u - 1) * (phi - 1) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [hneg_u] at hle
  linarith

/-! ### Two-point dyadic moment inequality -/

/-- For all $(x, y) \in [0, 1]^2$,
$$\frac{2^{-x} + 2^{-y}}{2} \le \left(\frac{3}{4}\right)^{x + y}.$$ -/
theorem dyadic_pair_moment_le {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((2 : ℝ) ^ (-x) + (2 : ℝ) ^ (-y)) / 2 ≤ (3 / 4 : ℝ) ^ (x + y) := by
  have h43_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ (x + y) := by positivity
  have h2t : ∀ t : ℝ, (2 : ℝ) ^ (-t) * (4 / 3 : ℝ) ^ t = (2 / 3 : ℝ) ^ t := by
    intro t
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    norm_num
  have hexpand :
      ((2 : ℝ) ^ (-x) + (2 : ℝ) ^ (-y)) * (4 / 3 : ℝ) ^ (x + y) =
        (2 / 3 : ℝ) ^ x * (4 / 3 : ℝ) ^ y + (4 / 3 : ℝ) ^ x * (2 / 3 : ℝ) ^ y := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4 / 3) x y]
    calc
      ((2 : ℝ) ^ (-x) + (2 : ℝ) ^ (-y)) * ((4 / 3 : ℝ) ^ x * (4 / 3 : ℝ) ^ y)
        = ((2 : ℝ) ^ (-x) * (4 / 3 : ℝ) ^ x) * (4 / 3 : ℝ) ^ y +
            (4 / 3 : ℝ) ^ x * ((2 : ℝ) ^ (-y) * (4 / 3 : ℝ) ^ y) := by ring
      _ = (2 / 3 : ℝ) ^ x * (4 / 3 : ℝ) ^ y + (4 / 3 : ℝ) ^ x * (2 / 3 : ℝ) ^ y := by
            rw [h2t x, h2t y]
  have hb1 : (2 / 3 : ℝ) ^ x ≤ 1 - x / 3 := by
    linarith [rpow_le_one_sub_add_mul (by norm_num : (0 : ℝ) ≤ 2 / 3) hx0 hx1]
  have hb2 : (4 / 3 : ℝ) ^ y ≤ 1 + y / 3 := by
    linarith [rpow_le_one_sub_add_mul (by norm_num : (0 : ℝ) ≤ 4 / 3) hy0 hy1]
  have hb3 : (4 / 3 : ℝ) ^ x ≤ 1 + x / 3 := by
    linarith [rpow_le_one_sub_add_mul (by norm_num : (0 : ℝ) ≤ 4 / 3) hx0 hx1]
  have hb4 : (2 / 3 : ℝ) ^ y ≤ 1 - y / 3 := by
    linarith [rpow_le_one_sub_add_mul (by norm_num : (0 : ℝ) ≤ 2 / 3) hy0 hy1]
  have hprod_le : ((2 : ℝ) ^ (-x) + (2 : ℝ) ^ (-y)) * (4 / 3 : ℝ) ^ (x + y) ≤ 2 := by
    rw [hexpand]
    have hm1 := mul_le_mul hb1 hb2 (by positivity) (by linarith)
    have hm2 := mul_le_mul hb3 hb4 (by positivity) (by linarith)
    nlinarith [mul_nonneg hx0 hy0]
  have hinv : ((4 / 3 : ℝ) ^ (x + y))⁻¹ = (3 / 4 : ℝ) ^ (x + y) := by
    rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4 / 3)]; norm_num
  calc
    ((2 : ℝ) ^ (-x) + (2 : ℝ) ^ (-y)) / 2
      = (((2 : ℝ) ^ (-x) + (2 : ℝ) ^ (-y)) * (4 / 3 : ℝ) ^ (x + y)) *
          (((4 / 3 : ℝ) ^ (x + y))⁻¹ / 2) := by field_simp [h43_pos.ne']
    _ ≤ 2 * (((4 / 3 : ℝ) ^ (x + y))⁻¹ / 2) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
    _ = (3 / 4 : ℝ) ^ (x + y) := by rw [hinv]; ring

/-- Integer-argument form of the two-point dyadic moment inequality for $p, q \le k - 1$ with
$k \ge 2$. -/
theorem dyadic_pair_nat_moment_le {k p q : ℕ}
    (hk : 2 ≤ k) (hp : p ≤ k - 1) (hq : q ≤ k - 1) :
    ((2 : ℝ) ^ (-(p : ℝ) / ((k : ℝ) - 1)) +
      (2 : ℝ) ^ (-(q : ℝ) / ((k : ℝ) - 1))) / 2 ≤
      (3 / 4 : ℝ) ^ (((p : ℝ) + (q : ℝ)) / ((k : ℝ) - 1)) := by
  have hk1_ge : 1 ≤ k := by omega
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_one_pos_of_two_le hk
  have hp_le : (p : ℝ) ≤ (k : ℝ) - 1 := by
    have hcast : (p : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hp
    rwa [Nat.cast_sub hk1_ge, Nat.cast_one] at hcast
  have hq_le : (q : ℝ) ≤ (k : ℝ) - 1 := by
    have hcast : (q : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hq
    rwa [Nat.cast_sub hk1_ge, Nat.cast_one] at hcast
  have hbase := dyadic_pair_moment_le (by positivity) ((div_le_one hk1_pos).mpr hp_le)
    (by positivity) ((div_le_one hk1_pos).mpr hq_le)
  simpa only [neg_div, add_div] using hbase

/-! ### Quantitative connectivity and part-size thresholds -/

/-- The quantitative connectivity threshold
$$s(k, n, d) = \max\left\{d + 2k - 3,\,
\lfloor (k - 1)\log_{4/3}(n \omega(k, d)) \rfloor + 1\right\}.$$ -/
noncomputable def quantitativeThreshold (k n d : ℕ) : ℕ :=
  max (d + 2 * k - 3)
    (⌊((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) * singletonWeight k d)⌋₊ + 1)

/-- Definitional unfolding of `quantitativeThreshold`. -/
theorem quantitativeThreshold_def (k n d : ℕ) :
    quantitativeThreshold k n d =
      max (d + 2 * k - 3)
        (⌊((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) * singletonWeight k d)⌋₊ + 1) := by
  rfl

/-- `quantitativeThreshold k n d` is at least $d + 2k - 3$. -/
theorem le_quantitativeThreshold_left (k n d : ℕ) :
    d + 2 * k - 3 ≤ quantitativeThreshold k n d := by
  exact le_max_left _ _

/-- `quantitativeThreshold k n d` is at least
$\lfloor (k - 1)\log_{4/3}(n\omega(k, d)) \rfloor + 1$. -/
theorem le_quantitativeThreshold_right (k n d : ℕ) :
    ⌊((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) * singletonWeight k d)⌋₊ + 1 ≤
      quantitativeThreshold k n d := by
  exact le_max_right _ _

/-- The explicit admissibility part-size threshold
$$d(k, n) = \left\lfloor (k - 1)\log_{4/3}\frac{n}{k - 1} \right\rfloor + 1.$$ -/
noncomputable def explicitPartThreshold (k n : ℕ) : ℕ :=
  ⌊((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1))⌋₊ + 1

/-- Definitional unfolding of `explicitPartThreshold`. -/
theorem explicitPartThreshold_def (k n : ℕ) :
    explicitPartThreshold k n =
      ⌊((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1))⌋₊ + 1 := by
  rfl

/-- For $2 \le k$ and $2k \le n$, the explicit part-size threshold strictly exceeds $2k$. -/
theorem two_mul_lt_explicitPartThreshold {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    2 * k < explicitPartThreshold k n := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_one_pos_of_two_le hk
  let y : ℝ := (2 * (k : ℝ)) / ((k : ℝ) - 1)
  have hy_ge_two : 2 ≤ y := by dsimp [y]; rw [le_div_iff₀ hk1_pos]; linarith
  have hy_le_four : y ≤ 4 := by
    dsimp [y]; rw [div_le_iff₀ hk1_pos]; linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hy_pos : 0 < y := by linarith
  have hy_le_nk : y ≤ (n : ℝ) / ((k : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) hk1_pos.le
  -- Concavity of t ↦ ln t - ln(4/3) * t on [2, 4].
  let ψ : ℝ → ℝ := fun t ↦ Real.log t - Real.log (4 / 3) * t
  have hlog43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
  have hψ2 : 0 < ψ 2 := by
    have h89 : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h89; norm_num at h89
    dsimp [ψ]; rw [hlog43]; linarith
  have hψ4 : 0 < ψ 4 := by
    have h64_81 : Real.log ((2 : ℝ) ^ (6 : ℕ)) < Real.log ((3 : ℝ) ^ (4 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h64_81; norm_num at h64_81
    dsimp [ψ]; rw [Real.log_four_eq, hlog43]; linarith
  have hψy_pos : 0 < ψ y :=
    (lt_min hψ2 hψ4).trans_le
      ((concaveOn_log_sub_mul (Real.log (4 / 3))).min_le_of_mem_Icc
        (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (4 : ℝ) ∈ Set.Ioi 0)
        ⟨hy_ge_two, hy_le_four⟩)
  have hy_lt_logb : y < Real.logb (4 / 3) y := by
    rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
    dsimp [ψ] at hψy_pos; linarith
  have hy_le_logb_nk : y ≤ Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1)) :=
    hy_lt_logb.le.trans (Real.logb_le_logb_of_le (by norm_num) hy_pos hy_le_nk)
  have h2k_le :
      ((2 * k : ℕ) : ℝ) ≤ ((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hy_le_logb_nk hk1_pos.le
    have hy_cancel : ((k : ℝ) - 1) * y = ((2 * k : ℕ) : ℝ) := by
      dsimp [y]; push_cast; field_simp [hk1_pos.ne']
    rwa [hy_cancel] at hmul
  have hfloor := Nat.le_floor h2k_le
  rw [explicitPartThreshold_def]; omega

/-- Non-strict admissibility bound $2k \le d(k, n)$ for $2 \le k$ and $2k \le n$. -/
theorem two_mul_le_explicitPartThreshold {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    2 * k ≤ explicitPartThreshold k n :=
  (two_mul_lt_explicitPartThreshold hk hn).le

/-- For $2 \le k$ and $2k \le n$, the explicit part-size threshold $d = d(k, n)$ satisfies
$n < d (4 / 3)^{d / (k - 1)}$. -/
theorem explicitPartThreshold_cond {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (n : ℝ) < (explicitPartThreshold k n : ℝ) *
      (4 / 3 : ℝ) ^ ((explicitPartThreshold k n : ℝ) / ((k : ℝ) - 1)) := by
  let d : ℕ := explicitPartThreshold k n
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_one_pos_of_two_le hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_d : ((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1)) < (d : ℝ) := by
    dsimp [d, explicitPartThreshold]
    exact_mod_cast Nat.lt_floor_add_one
      (((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1)))
  have hlogb_lt : Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1)) < (d : ℝ) / ((k : ℝ) - 1) := by
    rwa [lt_div_iff₀ hk1_pos, mul_comm]
  have hrpow_gt : (n : ℝ) / ((k : ℝ) - 1) < (4 / 3 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 4 / 3) (by positivity)).mp hlogb_lt
  have hn_lt : (n : ℝ) < ((k : ℝ) - 1) * (4 / 3 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) := by
    have hmul := mul_lt_mul_of_pos_left hrpow_gt hk1_pos
    have hcancel : ((k : ℝ) - 1) * ((n : ℝ) / ((k : ℝ) - 1)) = (n : ℝ) := by
      field_simp [hk1_pos.ne']
    rwa [hcancel] at hmul
  have hd_gt : 2 * k < d := two_mul_lt_explicitPartThreshold hk hn
  have hk1_le_d : (k : ℝ) - 1 ≤ (d : ℝ) := by
    have : (2 * k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt.le
    linarith
  exact hn_lt.trans_le (by gcongr)

/-- For any $k \ge 2$, $n \ge 1$, and $d \in \mathbb{N}$, the quantitative threshold
$s = s(k, n, d)$ satisfies $\omega(k, d) (3 / 4)^{s / (k - 1)} < 1 / n$. -/
theorem quantitativeThreshold_singleton_decay {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    singletonWeight k d *
      (3 / 4 : ℝ) ^ ((quantitativeThreshold k n d : ℝ) / ((k : ℝ) - 1)) <
      1 / (n : ℝ) := by
  let s : ℕ := quantitativeThreshold k n d
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_one_pos_of_two_le hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hω_pos : 0 < singletonWeight k d := singletonWeight_pos hk
  have hlt_s :
      ((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) * singletonWeight k d) < (s : ℝ) := by
    have hfloor := Nat.lt_floor_add_one
      (((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) * singletonWeight k d))
    have hmax :
        ((⌊((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) * singletonWeight k d)⌋₊ + 1 : ℕ) : ℝ) ≤
          (s : ℝ) := by exact_mod_cast le_quantitativeThreshold_right k n d
    rw [Nat.cast_add, Nat.cast_one] at hmax
    exact hfloor.trans_le hmax
  have hlogb_lt :
      Real.logb (4 / 3) ((n : ℝ) * singletonWeight k d) < (s : ℝ) / ((k : ℝ) - 1) := by
    rwa [lt_div_iff₀ hk1_pos, mul_comm]
  have hrpow_gt :
      (n : ℝ) * singletonWeight k d < (4 / 3 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 4 / 3) (by positivity)).mp hlogb_lt
  have hinv_rpow :
      (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) =
        ((4 / 3 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)))⁻¹ := by
    rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4 / 3)]; norm_num
  have h43_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) := by positivity
  rw [hinv_rpow, ← div_eq_mul_inv, div_lt_div_iff₀ h43_pos hn_pos]
  linarith

/-- For $2 \le k$ and $2k \le n$, the singleton weight at $d = d(k, n)$ satisfies
$$(k - 1)\omega(k, d(k, n)) \le 2^{\frac{1}{2}\log_{4/3}(n / (k - 1))}.$$ -/
theorem mul_singletonWeight_le {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    ((k : ℝ) - 1) * singletonWeight k (explicitPartThreshold k n) ≤
      (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1))) := by
  let d : ℕ := explicitPartThreshold k n
  let L : ℝ := Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1))
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hnk_gt_two : 2 < (n : ℝ) / ((k : ℝ) - 1) := by
    rw [lt_div_iff₀ hk1_pos]
    have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hL_gt_one : 1 < L := by
    dsimp [L]
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 4 / 3) (by linarith), Real.rpow_one]
    linarith
  have hsqrt_le_R : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * L) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  -- Unfold singletonWeight and bound all three scaled branches.
  rw [singletonWeight_def, mul_max_of_nonneg _ _ hk1_pos.le, mul_max_of_nonneg _ _ hk1_pos.le]
  refine max_le ?_ (max_le ?_ ?_)
  · -- Branch 1: (k - 1) * 2 * (1 - 2^(-1/(k - 1))) ≤ 2 * ln 2 < 7/5 < 2^(1/2) ≤ R.
    have hexp_ge :
        1 - Real.log 2 / ((k : ℝ) - 1) ≤ (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h := Real.add_one_le_exp (Real.log 2 * (-(1 : ℝ) / ((k : ℝ) - 1)))
      have hsum :
          Real.log 2 * (-(1 : ℝ) / ((k : ℝ) - 1)) + Real.log 2 / ((k : ℝ) - 1) = 0 := by ring
      linarith
    have hterm1_le :
        ((k : ℝ) - 1) * (2 * (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)))) ≤ 2 * Real.log 2 := by
      have hdiff_le :
          1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)) ≤ Real.log 2 / ((k : ℝ) - 1) := by
        linarith
      calc
        ((k : ℝ) - 1) * (2 * (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1))))
          = 2 * ((k : ℝ) - 1) * (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1))) := by ring
        _ ≤ 2 * ((k : ℝ) - 1) * (Real.log 2 / ((k : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = 2 * Real.log 2 := by field_simp [hk1_pos.ne']
    have h75_le_sqrt2 : (7 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((7 / 5 : ℝ)) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    have hlog2 := log_two_lt_seven_tenths
    linarith
  · -- Branch 2: convexity of v ↦ (ln 2 / 2) * v - ln v on [1, 3].
    let v : ℝ := ((k : ℝ) + 1) / ((k : ℝ) - 1)
    have hv_ge : 1 ≤ v := by
      dsimp [v]
      rw [one_le_div hk1_pos]
      linarith
    have hv_le : v ≤ 3 := by
      dsimp [v]
      rw [div_le_iff₀ hk1_pos]
      linarith
    have hv_pos : 0 < v := by linarith
    let g : ℝ → ℝ := fun t ↦ (Real.log 2 / 2) * t - Real.log t
    have hconv : ConvexOn ℝ (Set.Ioi 0) g := convexOn_mul_sub_log (Real.log 2 / 2)
    have hg_le : g v ≤ max (g 1) (g 3) :=
      hconv.le_max_of_mem_Icc (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
        (by norm_num : (3 : ℝ) ∈ Set.Ioi 0) ⟨hv_ge, hv_le⟩
    have hg3_le_g1 : g 3 ≤ g 1 := by
      have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
      dsimp [g]
      rw [Real.log_one]
      linarith
    have hgv_le : g v ≤ Real.log 2 * (1 / 2 : ℝ) := by
      rw [max_eq_left hg3_le_g1] at hg_le
      dsimp [g] at hg_le ⊢
      rw [Real.log_one] at hg_le
      linarith
    have hexp_gv :
        Real.exp (g v) =
          ((k : ℝ) - 1) * ((2 : ℝ) ^ (((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) / ((k : ℝ) + 1)) := by
      have hv_div : ((k : ℝ) + 1) / (2 * ((k : ℝ) - 1)) = v / 2 := by
        dsimp [v]
        field_simp [hk1_pos.ne']
      have hmul_v :
          ((k : ℝ) - 1) * ((2 : ℝ) ^ (v / 2) / ((k : ℝ) + 1)) = (2 : ℝ) ^ (v / 2) / v := by
        dsimp [v]
        have hk_add_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1_pos.ne', hk_add_ne]
      calc
        Real.exp (g v)
          = Real.exp (Real.log 2 * (v / 2)) * Real.exp (-Real.log v) := by
              rw [← Real.exp_add]
              congr 1
              dsimp [g]
              ring
        _ = (2 : ℝ) ^ (v / 2) * v⁻¹ := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
                Real.exp_neg, Real.exp_log hv_pos]
        _ = (2 : ℝ) ^ (v / 2) / v := by ring
        _ = ((k : ℝ) - 1) *
              ((2 : ℝ) ^ (((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) / ((k : ℝ) + 1)) := by
              rw [hv_div, hmul_v]
    have hexp_rhs : Real.exp (Real.log 2 * (1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) :=
      (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)).symm
    have hle_sqrt :
        ((k : ℝ) - 1) * ((2 : ℝ) ^ (((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) / ((k : ℝ) + 1)) ≤
          (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← hexp_gv, ← hexp_rhs]
      exact Real.exp_le_exp.mpr hgv_le
    exact hle_sqrt.trans hsqrt_le_R
  · -- Branch 3: k - 1 ≤ d - 1 ≤ (k - 1) * L.
    have hd_gt : 2 * k < d := two_mul_lt_explicitPartThreshold hk hn
    have hd1_eq : (d : ℝ) - 1 = (⌊((k : ℝ) - 1) * L⌋₊ : ℝ) := by
      dsimp [d, explicitPartThreshold, L]
      push_cast
      ring
    have hk1_le_d1 : (k : ℝ) - 1 ≤ (d : ℝ) - 1 := by
      have : (2 * k + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt
      linarith
    have hd1_pos : 0 < (d : ℝ) - 1 := lt_of_lt_of_le hk1_pos hk1_le_d1
    have hd1_le : (d : ℝ) - 1 ≤ ((k : ℝ) - 1) * L := by
      rw [hd1_eq]
      exact Nat.floor_le (mul_nonneg hk1_pos.le (by linarith))
    have hexp_le : ((d : ℝ) - 1) / (2 * ((k : ℝ) - 1)) ≤ (1 / 2 : ℝ) * L := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrpow_le :
        (2 : ℝ) ^ (((d : ℝ) - 1) / (2 * ((k : ℝ) - 1))) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * L) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hfrac_le : ((k : ℝ) - 1) / ((d : ℝ) - 1) ≤ 1 := (div_le_one hd1_pos).mpr hk1_le_d1
    calc
      ((k : ℝ) - 1) * ((2 : ℝ) ^ (((d : ℝ) - 1) / (2 * ((k : ℝ) - 1))) / ((d : ℝ) - 1))
        = (((k : ℝ) - 1) / ((d : ℝ) - 1)) *
            (2 : ℝ) ^ (((d : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by ring
      _ ≤ 1 * (2 : ℝ) ^ ((1 / 2 : ℝ) * L) :=
            mul_le_mul hfrac_le hrpow_le (by positivity) zero_le_one
      _ = (2 : ℝ) ^ ((1 / 2 : ℝ) * L) := one_mul _

/-- For all integers $2 \le k$ and $2k \le n$, the quantitative threshold evaluated at
$d = d(k, n)$ satisfies
$$s(k, n, d(k, n)) \le \left\lfloor 6(k - 1)\log_2\frac{n}{k - 1} \right\rfloor.$$ -/
theorem quantitativeThreshold_le_floor_six_mul_logb {k n : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    quantitativeThreshold k n (explicitPartThreshold k n) ≤
      ⌊6 * ((k : ℝ) - 1) * Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1))⌋₊ := by
  let d : ℕ := explicitPartThreshold k n
  let R2 : ℝ := Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1))
  let M : ℝ := ((k : ℝ) - 1) * R2
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hnk_gt_two : 2 < (n : ℝ) / ((k : ℝ) - 1) := by
    rw [lt_div_iff₀ hk1_pos]
    have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnk_pos : 0 < (n : ℝ) / ((k : ℝ) - 1) := by linarith
  have hR2_gt_one : 1 < R2 := by
    dsimp [R2]
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hnk_pos, Real.rpow_one]
    exact hnk_gt_two
  have hM_ge_two : 2 ≤ M := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hlog4 : 2 ≤ Real.logb 2 ((n : ℝ) / ((2 : ℝ) - 1)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
        norm_num
        omega
      dsimp [M, R2]
      linarith
    · have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      dsimp [M]
      nlinarith
  have hbase_conv :
      Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1)) = Real.logb (4 / 3) 2 * R2 := by
    dsimp [R2]
    exact (Real.mul_logb (by norm_num) (by norm_num) (by norm_num)).symm
  have hc_pos : 0 < Real.logb (4 / 3) 2 := Real.logb_pos (by norm_num) (by norm_num)
  have hc_lt : Real.logb (4 / 3) 2 < 49 / 20 := logb_four_thirds_two_lt
  have hgoal_eq :
      6 * ((k : ℝ) - 1) * Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1)) = 6 * M := by
    dsimp [M, R2]
    ring
  rw [hgoal_eq, quantitativeThreshold_def]
  refine max_le ?_ ?_
  · -- First branch: d + 2 * k - 3 ≤ ⌊6 * M⌋₊.
    apply Nat.le_floor
    have hd_ge : 2 * k < d := two_mul_lt_explicitPartThreshold hk hn
    have hsub_ge : 3 ≤ d + 2 * k := by omega
    rw [Nat.cast_sub hsub_ge, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    have hd_le :
        (d : ℝ) ≤ ((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1)) + 1 := by
      dsimp [d, explicitPartThreshold]
      rw [Nat.cast_add, Nat.cast_one]
      gcongr
      exact Nat.floor_le (by
        rw [hbase_conv]
        positivity)
    have hlin1 :
        ((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1)) =
          Real.logb (4 / 3) 2 * M := by
      rw [hbase_conv]
      dsimp [M]
      ring
    have hk1_lt_M : (k : ℝ) - 1 < M := by
      dsimp [M]
      nlinarith
    nlinarith
  · -- Second branch: ⌊(k - 1) * logb (4/3) (n * ω)⌋₊ + 1 ≤ ⌊6 * M⌋₊.
    let Y : ℝ := ((k : ℝ) - 1) * Real.logb (4 / 3) ((n : ℝ) * singletonWeight k d)
    by_cases hY : Y < 0
    · have hfloor_zero : ⌊Y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hfloor_zero, zero_add]
      apply Nat.le_floor
      norm_num
      linarith
    · push Not at hY
      apply Nat.le_floor
      rw [Nat.cast_add, Nat.cast_one]
      have hfloor_le : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        positivity
      have hω_pos : 0 < singletonWeight k d := singletonWeight_pos hk
      have hω_bound := mul_singletonWeight_le hk hn
      have hnω_le :
          (n : ℝ) * singletonWeight k d ≤
            ((n : ℝ) / ((k : ℝ) - 1)) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb (4 / 3) ((n : ℝ) / ((k : ℝ) - 1))) := by
        have hmul := mul_le_mul_of_nonneg_left hω_bound (div_nonneg hn_pos.le hk1_pos.le)
        have hcancel :
            ((n : ℝ) / ((k : ℝ) - 1)) * (((k : ℝ) - 1) * singletonWeight k d) =
              (n : ℝ) * singletonWeight k d := by
          field_simp [hk1_pos.ne']
        rwa [hcancel] at hmul
      have hlogb_nω :
          Real.logb (4 / 3) ((n : ℝ) * singletonWeight k d) ≤
            (1 + (1 / 2 : ℝ) * Real.logb (4 / 3) 2) * Real.logb (4 / 3) 2 * R2 := by
        have hmono :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 4 / 3) (by positivity) hnω_le
        rw [Real.logb_mul hnk_pos.ne' (by positivity),
          Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 2),
          hbase_conv] at hmono
        linarith
      have hY_le :
          Y ≤ ((Real.logb (4 / 3) 2) * (1 + (1 / 2 : ℝ) * Real.logb (4 / 3) 2)) * M := by
        have hmul := mul_le_mul_of_nonneg_left hlogb_nω hk1_pos.le
        dsimp [Y, M] at hmul ⊢
        linarith
      have hcoeff_lt :
          (Real.logb (4 / 3) 2) * (1 + (1 / 2 : ℝ) * Real.logb (4 / 3) 2) < 11 / 2 := by
        nlinarith
      have hM_pos : 0 < M := by linarith
      nlinarith

end Papers.arxiv_2609_23262
