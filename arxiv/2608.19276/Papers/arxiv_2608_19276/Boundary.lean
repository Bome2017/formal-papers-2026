module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "${}_5F_4$
   evaluations and a family of $\pi^2+\log^2$ identities", arXiv:2608.19276v1,
   https://arxiv.org/abs/2608.19276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19276.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Maximal Order, Real-Root Count, and Boundary Dichotomy

This module formalizes the real- and complex-root count of the general fiber polynomial
$x^p (1 - x)^q - z^{-1}$ for $z < 0$, the exact characterization of when a single forced conjugate
pair exhausts all nonreal roots, the convergent pure cubic witness at $\theta = \pi/5$, and the
quintic leftover-pair count and $\theta = \pi/2$ parameter remark in `arXiv:2608.19276v1` (the
cubic-cofactor irrational-angle result `quintic_cubic_cofactor_irrational_angle` lives in
`Papers/arxiv_2608_19276/QuinticCofactor.lean`).

## Main declarations

* `generalFiberPoly_natDegree`, `generalFiberPoly_ne_zero`, `generalFiberPolyC_natDegree`,
  `generalFiberPolyC_ne_zero`, `generalFiberPoly_comp_one_sub`, `derivative_generalFiberPoly`
* `generalFiberPoly_not_isRoot_of_mem_Icc`, `generalFiberPoly_not_isRoot_of_neg_of_even`,
  `generalFiberPoly_existsUnique_isRoot_Iio_of_odd`,
  `generalFiberPoly_not_isRoot_of_one_lt_of_even`,
  `generalFiberPoly_existsUnique_isRoot_Ioi_of_odd`, `real_root_count_generalFiberPoly`,
  `complex_root_count_generalFiberPoly`
* `leftoverPairs_eq_zero_iff_sub`, `leftoverPairs_eq_zero_iff_cases`,
  `leftoverPairs_eq_zero_iff_sum`, `maximality_of_automatic_purity`
* `cubicWitness_neg`, `cubicWitness_lt_criticalThreshold`, `cubicWitness_factorization`
* `quintic_leftoverPairs`, `isRoot_I_generalFiberPolyC_three_two_iff`,
  `not_isRoot_I_generalFiberPolyC_three_two_neg_two`, `generalFiberPoly_three_two_neg_half`
* `Papers/arxiv_2608_19276/QuinticCofactor.lean`: `quintic_cubic_cofactor_irrational_angle`

## Source correspondence

* Section 5 (`sec:boundary`): Lemma `lem:realcount`, Theorem `thm:boundary`,
  cubic (`s = 3`) and quintic (`s = 5`) remarks (`main.tex:589-738`)

## Formalization notes

* In the computational evidence remark for $s = 5$ (`main.tex:708-709`), the parameter value
  forcing the factor $x^2 + 1$ in $x^3(1 - x)^2 - z^{-1}$ is stated as $z = -2$, whereas the
  displayed fiber $(x^2 + 1)(x^3 - 2x^2 + 2) = x^3(1 - x)^2 + 2$ satisfies $z^{-1} = -2$, so the
  unique parameter is $z = -1/2$.
-/

public section

namespace Papers.arxiv_2608_19276

open Polynomial

section DegreeAndDerivative

private lemma prod_one_sub_X_eq {R : Type*} [CommRing R] (p q : ℕ) :
    (X ^ p * (1 - X) ^ q : R[X]) = C ((-1 : R) ^ q) * (X ^ p * (X - 1) ^ q) := by
  have h1 : (1 - X : R[X]) = C (-1 : R) * (X - 1) := by
    simp only [map_neg, map_one]
    ring
  rw [h1, mul_pow, ← C_pow]
  ring

private lemma natDegree_fiberBase {R : Type*} [CommRing R] [IsDomain R]
    (p q : ℕ) : (X ^ p * (1 - X) ^ q : R[X]).natDegree = p + q := by
  rw [prod_one_sub_X_eq]
  have hc : (-1 : R) ^ q ≠ 0 := pow_ne_zero q (neg_ne_zero.mpr one_ne_zero)
  have hq0 : ((X - 1 : R[X]) ^ q) ≠ 0 := ((monic_X_sub_C 1).pow q).ne_zero
  rw [natDegree_C_mul hc, natDegree_mul (pow_ne_zero p X_ne_zero) hq0,
    natDegree_X_pow, natDegree_pow, show (X - 1 : R[X]) = X - C 1 by simp,
    natDegree_X_sub_C, mul_one]

/-- The degree of `generalFiberPoly p q z` is `p + q`. -/
theorem generalFiberPoly_natDegree (p q : ℕ) (z : ℝ) :
    (generalFiberPoly p q z).natDegree = p + q := by
  rw [generalFiberPoly_def, natDegree_sub_C, natDegree_fiberBase]

/-- For positive `p` and `q`, `generalFiberPoly p q z` is nonzero. -/
theorem generalFiberPoly_ne_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (z : ℝ) :
    generalFiberPoly p q z ≠ 0 := by
  intro h
  have hdeg := generalFiberPoly_natDegree p q z
  rw [h, natDegree_zero] at hdeg
  omega

/-- The degree of `generalFiberPolyC p q z` is `p + q`. -/
theorem generalFiberPolyC_natDegree (p q : ℕ) (z : ℂ) :
    (generalFiberPolyC p q z).natDegree = p + q := by
  rw [generalFiberPolyC_def, natDegree_sub_C, natDegree_fiberBase]

/-- For positive `p` and `q`, `generalFiberPolyC p q z` is nonzero. -/
theorem generalFiberPolyC_ne_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (z : ℂ) :
    generalFiberPolyC p q z ≠ 0 := by
  intro h
  have hdeg := generalFiberPolyC_natDegree p q z
  rw [h, natDegree_zero] at hdeg
  omega

/-- Reflection symmetry $x \mapsto 1 - x$ swaps the exponents `(p, q)` of `generalFiberPoly`. -/
theorem generalFiberPoly_comp_one_sub (p q : ℕ) (z : ℝ) :
    (generalFiberPoly p q z).comp (1 - X) = generalFiberPoly q p z := by
  rw [generalFiberPoly_def, generalFiberPoly_def]
  simp only [sub_comp, mul_comp, pow_comp, X_comp, one_comp, C_comp, sub_sub_cancel]
  ring

private lemma derivative_fiber_aux {R : Type*} [CommRing R] {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (c : R) :
    Polynomial.derivative (X ^ p * (1 - X) ^ q - C c) =
      X ^ (p - 1) * (1 - X) ^ (q - 1) * (C (p : R) - C ((p + q : ℕ) : R) * X) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [Nat.succ_sub_one, derivative_sub, derivative_C, sub_zero, derivative_mul,
    derivative_pow, derivative_one, zero_sub, derivative_X, mul_neg, mul_one]
  simp only [pow_succ, Nat.cast_add, map_add]
  ring

/-- Formula for the formal derivative of `generalFiberPoly p q z` when `0 < p` and `0 < q`. -/
theorem derivative_generalFiberPoly {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (z : ℝ) :
    Polynomial.derivative (generalFiberPoly p q z) =
      X ^ (p - 1) * (1 - X) ^ (q - 1) * (C (p : ℝ) - C ((p + q : ℕ) : ℝ) * X) := by
  rw [generalFiberPoly_def]
  exact derivative_fiber_aux hp hq z⁻¹

end DegreeAndDerivative

section RealRootCount

/-- When `z < 0`, `generalFiberPoly p q z` is strictly positive on `[0, 1]`. -/
theorem generalFiberPoly_eval_pos_of_mem_Icc (p q : ℕ) {z : ℝ} (hz : z < 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < (generalFiberPoly p q z).eval x := by
  rw [generalFiberPoly_eval]
  have h1 : 0 ≤ x ^ p * (1 - x) ^ q :=
    mul_nonneg (pow_nonneg hx.1 p) (pow_nonneg (sub_nonneg.mpr hx.2) q)
  have h2 : z⁻¹ < 0 := inv_lt_zero.mpr hz
  linarith

/-- When `z < 0`, `generalFiberPoly p q z` has no roots in `[0, 1]`. -/
theorem generalFiberPoly_not_isRoot_of_mem_Icc (p q : ℕ) {z : ℝ} (hz : z < 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ¬ (generalFiberPoly p q z).IsRoot x := by
  intro h
  have hpos := generalFiberPoly_eval_pos_of_mem_Icc p q hz hx
  rw [IsRoot.def] at h
  rw [h] at hpos
  exact lt_irrefl 0 hpos

/-- When `z < 0` and `Even p`, `generalFiberPoly p q z` has no roots in `(-∞, 0)`. -/
theorem generalFiberPoly_not_isRoot_of_neg_of_even {p q : ℕ} (hp : Even p)
    {z : ℝ} (hz : z < 0) {x : ℝ} (hx : x < 0) : ¬ (generalFiberPoly p q z).IsRoot x := by
  intro h
  rw [IsRoot.def, generalFiberPoly_eval] at h
  have hxp : 0 < x ^ p := hp.pow_pos hx.ne
  have h1x : 0 < (1 - x) ^ q := pow_pos (by linarith) q
  have hprod : 0 < x ^ p * (1 - x) ^ q := mul_pos hxp h1x
  have hzinv : z⁻¹ < 0 := inv_lt_zero.mpr hz
  linarith

/-- For `Odd p` and `0 < p`, `0 < q`, the derivative of `generalFiberPoly p q z` is positive
on `(-∞, 0)`. -/
theorem derivative_generalFiberPoly_pos_of_neg_of_odd {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpodd : Odd p) (z : ℝ) {x : ℝ} (hx : x < 0) :
    0 < (Polynomial.derivative (generalFiberPoly p q z)).eval x := by
  rw [derivative_generalFiberPoly hp hq z]
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C]
  have heven : Even (p - 1) := by
    obtain ⟨k, rfl⟩ := hpodd
    exact ⟨k, by omega⟩
  have h1 : 0 < x ^ (p - 1) := heven.pow_pos hx.ne
  have h2 : 0 < (1 - x) ^ (q - 1) := pow_pos (by linarith) (q - 1)
  have h3 : 0 < (p : ℝ) - ((p + q : ℕ) : ℝ) * x := by
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hpq0 : (0 : ℝ) ≤ ((p + q : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((p + q : ℕ) : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpq0 hx.le
    linarith
  exact mul_pos (mul_pos h1 h2) h3

private lemma strictMonoOn_fiberFn_Iic {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpodd : Odd p) :
    StrictMonoOn (fun x : ℝ ↦ x ^ p * (1 - x) ^ q) (Set.Iic 0) := by
  intro x hx y hy hxy
  dsimp only
  have hux : 0 ≤ -y := neg_nonneg.mpr hy
  have huv : -y < -x := neg_lt_neg hxy
  have h1y : 0 < 1 - y := by linarith [hy]
  have h1yx : 1 - y < 1 - x := by linarith
  have hpow1 : (-y) ^ p < (-x) ^ p := pow_lt_pow_left₀ huv hux hp.ne'
  have hpow2 : (1 - y) ^ q < (1 - x) ^ q := pow_lt_pow_left₀ h1yx h1y.le hq.ne'
  have hmul : (-y) ^ p * (1 - y) ^ q < (-x) ^ p * (1 - x) ^ q := by
    nlinarith [pow_nonneg hux p, hpow1, hpow2, pow_pos h1y q]
  have hnx : x ^ p = -((-x) ^ p) := by
    rw [hpodd.neg_pow, neg_neg]
  have hny : y ^ p = -((-y) ^ p) := by
    rw [hpodd.neg_pow, neg_neg]
  rw [hnx, hny]
  linarith

private lemma tendsto_fiberFn_atBot {p q : ℕ} (hp : 0 < p) (hpodd : Odd p) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ p * (1 - x) ^ q) Filter.atBot Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro b
  rw [Filter.eventually_atBot]
  refine ⟨min b (-1), fun x hx ↦ ?_⟩
  have h1 : 1 ≤ -x := by linarith [le_trans hx (min_le_right b (-1))]
  have hxb : x ≤ b := le_trans hx (min_le_left b (-1))
  have hxp : -x ≤ (-x) ^ p := le_self_pow₀ h1 hp.ne'
  have h1x : 1 ≤ 1 - x := by linarith
  have hxq : 1 ≤ (1 - x) ^ q := one_le_pow₀ h1x
  have hmul : -x ≤ (-x) ^ p * (1 - x) ^ q := by
    nlinarith [le_trans h1 hxp]
  have hnx : x ^ p = -((-x) ^ p) := by
    rw [hpodd.neg_pow, neg_neg]
  rw [hnx]
  linarith

/-- When `z < 0` and `Odd p`, `generalFiberPoly p q z` has a unique real root in `(-∞, 0)`. -/
theorem generalFiberPoly_existsUnique_isRoot_Iio_of_odd {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpodd : Odd p) {z : ℝ} (hz : z < 0) :
    ∃! x : ℝ, x < 0 ∧ (generalFiberPoly p q z).IsRoot x := by
  let f : ℝ → ℝ := fun x ↦ x ^ p * (1 - x) ^ q
  have hcont : ContinuousOn f (Set.Iic 0) :=
    ((continuous_pow p).mul ((continuous_const.sub continuous_id).pow q)).continuousOn
  have hivt := intermediate_value_Iic (a := (0 : ℝ)) hcont (tendsto_fiberFn_atBot hp hpodd)
  have hf0 : f 0 = 0 := by simp [f, hp.ne']
  have hzmem : z⁻¹ ∈ Set.Iic (f 0) := by
    rw [hf0, Set.mem_Iic]
    exact (inv_lt_zero.mpr hz).le
  obtain ⟨x, hxIic, hfx⟩ := hivt hzmem
  have hxne : x ≠ 0 := by
    intro h0
    rw [h0, hf0] at hfx
    exact (inv_lt_zero.mpr hz).ne hfx.symm
  have hxlt : x < 0 := lt_of_le_of_ne hxIic hxne
  have hroot : (generalFiberPoly p q z).IsRoot x := by
    rw [IsRoot.def, generalFiberPoly_eval]
    exact sub_eq_zero.mpr hfx
  refine ⟨x, ⟨hxlt, hroot⟩, ?_⟩
  intro y ⟨hylt, hyroot⟩
  rw [IsRoot.def, generalFiberPoly_eval, sub_eq_zero] at hyroot
  have hmono := strictMonoOn_fiberFn_Iic hp hq hpodd
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hm := hmono hylt.le hxlt.le hyx
    dsimp only at hm
    dsimp only [f] at hfx
    rw [hyroot, hfx] at hm
    exact absurd hm (lt_irrefl _)
  · rfl
  · have hm := hmono hxlt.le hylt.le hxy
    dsimp only at hm
    dsimp only [f] at hfx
    rw [hyroot, hfx] at hm
    exact absurd hm (lt_irrefl _)

/-- When `z < 0` and `Even q`, `generalFiberPoly p q z` has no roots in `(1, ∞)`. -/
theorem generalFiberPoly_not_isRoot_of_one_lt_of_even {p q : ℕ} (hq : Even q)
    {z : ℝ} (hz : z < 0) {x : ℝ} (hx : 1 < x) : ¬ (generalFiberPoly p q z).IsRoot x := by
  intro h
  have hcomp : (generalFiberPoly q p z).IsRoot (1 - x) := by
    rw [IsRoot.def, ← generalFiberPoly_comp_one_sub p q z, eval_comp, eval_sub, eval_one, eval_X,
      sub_sub_cancel]
    exact h
  exact generalFiberPoly_not_isRoot_of_neg_of_even hq hz (by linarith) hcomp

/-- When `z < 0` and `Odd q`, `generalFiberPoly p q z` has a unique real root in `(1, ∞)`. -/
theorem generalFiberPoly_existsUnique_isRoot_Ioi_of_odd {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hqodd : Odd q) {z : ℝ} (hz : z < 0) :
    ∃! x : ℝ, 1 < x ∧ (generalFiberPoly p q z).IsRoot x := by
  obtain ⟨y, ⟨hylt, hyroot⟩, hyuniq⟩ :=
    generalFiberPoly_existsUnique_isRoot_Iio_of_odd hq hp hqodd hz
  have hxroot : (generalFiberPoly p q z).IsRoot (1 - y) := by
    rw [IsRoot.def]
    have hcomp := congrArg (fun P : ℝ[X] ↦ P.eval y) (generalFiberPoly_comp_one_sub p q z)
    rw [eval_comp, eval_sub, eval_one, eval_X] at hcomp
    rw [hcomp]
    exact hyroot
  refine ⟨1 - y, ⟨by linarith, hxroot⟩, ?_⟩
  intro x ⟨hxgt, hxroot'⟩
  have hcomp : (generalFiberPoly q p z).IsRoot (1 - x) := by
    rw [IsRoot.def, ← generalFiberPoly_comp_one_sub p q z, eval_comp, eval_sub, eval_one, eval_X,
      sub_sub_cancel]
    exact hxroot'
  have h1x : 1 - x = y := hyuniq (1 - x) ⟨by linarith, hcomp⟩
  linarith

/-- For `Odd q` and `0 < p`, `0 < q`, the derivative of `generalFiberPoly p q z` is negative
on `(1, ∞)`. -/
theorem derivative_generalFiberPoly_neg_of_one_lt_of_odd {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hqodd : Odd q) (z : ℝ) {x : ℝ} (hx : 1 < x) :
    (Polynomial.derivative (generalFiberPoly p q z)).eval x < 0 := by
  rw [derivative_generalFiberPoly hp hq z]
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C]
  have h1 : 0 < x ^ (p - 1) := pow_pos (by linarith) (p - 1)
  have heven : Even (q - 1) := by
    obtain ⟨k, rfl⟩ := hqodd
    exact ⟨k, by omega⟩
  have h2 : 0 < (1 - x) ^ (q - 1) := heven.pow_pos (by linarith)
  have h3 : (p : ℝ) - ((p + q : ℕ) : ℝ) * x < 0 := by
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hpq0 : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : ((p + q : ℕ) : ℝ) * 1 < ((p + q : ℕ) : ℝ) * x :=
      mul_lt_mul_of_pos_left hx hpq0
    push_cast at hmul ⊢
    linarith
  exact mul_neg_of_pos_of_neg (mul_pos h1 h2) h3

/-- For positive `p, q` and `z < 0`, every real root of `generalFiberPoly p q z` has nonzero
derivative, hence `roots` is duplicate-free. -/
theorem generalFiberPoly_roots_nodup {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {z : ℝ} (hz : z < 0) : (generalFiberPoly p q z).roots.Nodup := by
  refine Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero fun x hx ↦ ?_
  have hne := generalFiberPoly_ne_zero hp hq z
  have hroot : (generalFiberPoly p q z).IsRoot x := (Polynomial.mem_roots hne).mp hx
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hpodd : Odd p := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      exact generalFiberPoly_not_isRoot_of_neg_of_even hnot hz hx0 hroot
    exact (derivative_generalFiberPoly_pos_of_neg_of_odd hp hq hpodd z hx0).ne'
  · have hx1 : 1 < x := by
      by_contra hle
      exact generalFiberPoly_not_isRoot_of_mem_Icc p q hz ⟨hx0, not_lt.mp hle⟩ hroot
    have hqodd : Odd q := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      exact generalFiberPoly_not_isRoot_of_one_lt_of_even hnot hz hx1 hroot
    exact (derivative_generalFiberPoly_neg_of_one_lt_of_odd hp hq hqodd z hx1).ne

/-- Every real root of `generalFiberPoly p q z` for `z < 0` has multiplicity `1`. -/
theorem generalFiberPoly_rootMultiplicity_eq_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {z : ℝ} (hz : z < 0) {x : ℝ} (hx : (generalFiberPoly p q z).IsRoot x) :
    (generalFiberPoly p q z).rootMultiplicity x = 1 := by
  have hne := generalFiberPoly_ne_zero hp hq z
  have hmem : x ∈ (generalFiberPoly p q z).roots := (Polynomial.mem_roots hne).mpr hx
  rw [← Polynomial.count_roots]
  exact Multiset.count_eq_one_of_mem (generalFiberPoly_roots_nodup hp hq hz) hmem

private lemma filter_lt_zero_card {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {z : ℝ} (hz : z < 0) :
    ((generalFiberPoly p q z).roots.filter (· < (0 : ℝ))).card = if Odd p then 1 else 0 := by
  classical
  have hne := generalFiberPoly_ne_zero hp hq z
  have hnodup := generalFiberPoly_roots_nodup hp hq hz
  by_cases hpodd : Odd p
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpodd h)]
    obtain ⟨x₀, ⟨hx₀lt, hx₀root⟩, hx₀uniq⟩ :=
      generalFiberPoly_existsUnique_isRoot_Iio_of_odd hp hq hpodd hz
    have heq : (generalFiberPoly p q z).roots.filter (· < (0 : ℝ)) = {x₀} := by
      refine (Multiset.Nodup.ext (hnodup.filter _) (Multiset.nodup_singleton x₀)).mpr fun y ↦ ?_
      rw [Multiset.mem_filter, Polynomial.mem_roots hne, Multiset.mem_singleton]
      constructor
      · rintro ⟨hyroot, hylt⟩
        exact hx₀uniq y ⟨hylt, hyroot⟩
      · rintro rfl
        exact ⟨hx₀root, hx₀lt⟩
    rw [heq, Multiset.card_singleton]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpodd), Nat.not_odd_iff_even] at *
    have heq : (generalFiberPoly p q z).roots.filter (· < (0 : ℝ)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro y hy
      rw [Polynomial.mem_roots hne] at hy
      intro hylt
      exact generalFiberPoly_not_isRoot_of_neg_of_even hpodd hz hylt hy
    rw [heq, Multiset.card_zero]

private lemma filter_one_lt_card {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {z : ℝ} (hz : z < 0) :
    ((generalFiberPoly p q z).roots.filter ((1 : ℝ) < ·)).card = if Odd q then 1 else 0 := by
  classical
  have hne := generalFiberPoly_ne_zero hp hq z
  have hnodup := generalFiberPoly_roots_nodup hp hq hz
  by_cases hqodd : Odd q
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqodd h)]
    obtain ⟨x₀, ⟨hx₀gt, hx₀root⟩, hx₀uniq⟩ :=
      generalFiberPoly_existsUnique_isRoot_Ioi_of_odd hp hq hqodd hz
    have heq : (generalFiberPoly p q z).roots.filter ((1 : ℝ) < ·) = {x₀} := by
      refine (Multiset.Nodup.ext (hnodup.filter _) (Multiset.nodup_singleton x₀)).mpr fun y ↦ ?_
      rw [Multiset.mem_filter, Polynomial.mem_roots hne, Multiset.mem_singleton]
      constructor
      · rintro ⟨hyroot, hygt⟩
        exact hx₀uniq y ⟨hygt, hyroot⟩
      · rintro rfl
        exact ⟨hx₀root, hx₀gt⟩
    rw [heq, Multiset.card_singleton]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqodd), Nat.not_odd_iff_even] at *
    have heq : (generalFiberPoly p q z).roots.filter ((1 : ℝ) < ·) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro y hy
      rw [Polynomial.mem_roots hne] at hy
      intro hygt
      exact generalFiberPoly_not_isRoot_of_one_lt_of_even hqodd hz hygt hy
    rw [heq, Multiset.card_zero]

/-- Real root count for `generalFiberPoly p q z` when `0 < p`, `0 < q`, and `z < 0`:
the number of real roots (both counted with multiplicity and as a set) equals `oddParityCount p q`,
and all real roots are simple. -/
theorem real_root_count_generalFiberPoly {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {z : ℝ} (hz : z < 0) :
    (generalFiberPoly p q z).roots.card = oddParityCount p q ∧
      (generalFiberPoly p q z).roots.Nodup ∧
        Set.ncard {x : ℝ | (generalFiberPoly p q z).IsRoot x} = oddParityCount p q := by
  classical
  have hne := generalFiberPoly_ne_zero hp hq z
  have hnodup := generalFiberPoly_roots_nodup hp hq hz
  have hsplit : (generalFiberPoly p q z).roots.card =
      ((generalFiberPoly p q z).roots.filter (· < (0 : ℝ))).card +
        ((generalFiberPoly p q z).roots.filter (fun x : ℝ ↦ ¬ x < 0)).card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have hnotlt : (generalFiberPoly p q z).roots.filter (fun x : ℝ ↦ ¬ x < 0) =
      (generalFiberPoly p q z).roots.filter ((1 : ℝ) < ·) := by
    refine Multiset.filter_congr fun x hx ↦ ?_
    rw [Polynomial.mem_roots hne] at hx
    constructor
    · intro hle
      by_contra h1
      exact generalFiberPoly_not_isRoot_of_mem_Icc p q hz ⟨not_lt.mp hle, not_lt.mp h1⟩ hx
    · intro h1
      linarith
  have hcard : (generalFiberPoly p q z).roots.card = oddParityCount p q := by
    rw [hsplit, hnotlt, filter_lt_zero_card hp hq hz, filter_one_lt_card hp hq hz,
      oddParityCount_def]
  have hset : {x : ℝ | (generalFiberPoly p q z).IsRoot x} =
      ((generalFiberPoly p q z).roots.toFinset : Set ℝ) := by
    ext x
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Set.mem_ofPred_eq]
  have hncard : Set.ncard {x : ℝ | (generalFiberPoly p q z).IsRoot x} = oddParityCount p q := by
    rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnodup, hcard]
  exact ⟨hcard, hnodup, hncard⟩

end RealRootCount

section ComplexRootCount

/-- For positive `p, q` and `z < 0`, the complex polynomial `generalFiberPolyC p q (z : ℂ)` has
duplicate-free roots. -/
theorem generalFiberPolyC_roots_nodup {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {z : ℝ} (hz : z < 0) : (generalFiberPolyC p q (z : ℂ)).roots.Nodup := by
  refine Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero fun ρ hρ ↦ ?_
  have hne := generalFiberPolyC_ne_zero hp hq (z : ℂ)
  have hroot : (generalFiberPolyC p q (z : ℂ)).IsRoot ρ := (Polynomial.mem_roots hne).mp hρ
  rw [IsRoot.def, generalFiberPolyC_eval] at hroot
  have hpow : ρ ^ p * (1 - ρ) ^ q = ((z : ℂ)⁻¹) := sub_eq_zero.mp hroot
  have hzinv : (z : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne)
  have hρ0 : ρ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne', zero_mul] at hpow
    exact hzinv hpow.symm
  have h1ρ0 : 1 - ρ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne', mul_zero] at hpow
    exact hzinv hpow.symm
  have hderiv : Polynomial.derivative (generalFiberPolyC p q (z : ℂ)) =
      X ^ (p - 1) * (1 - X) ^ (q - 1) * (C (p : ℂ) - C ((p + q : ℕ) : ℂ) * X) := by
    rw [generalFiberPolyC_def]
    exact derivative_fiber_aux hp hq (z : ℂ)⁻¹
  intro hd
  rw [hderiv] at hd
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C] at hd
  rcases mul_eq_zero.mp hd with hfront | hlin
  · rcases mul_eq_zero.mp hfront with hp1 | hq1
    · exact pow_ne_zero (p - 1) hρ0 hp1
    · exact pow_ne_zero (q - 1) h1ρ0 hq1
  · have hpqne : ((p + q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hρeq : ρ = (((p : ℝ) / ((p + q : ℕ) : ℝ)) : ℂ) := by
      have h1 : ρ * ((p + q : ℕ) : ℂ) = (p : ℂ) := by linear_combination -hlin
      calc
        ρ = ((p : ℂ) / ((p + q : ℕ) : ℂ)) := eq_div_of_mul_eq hpqne h1
        _ = (((p : ℝ) / ((p + q : ℕ) : ℝ)) : ℂ) := by push_cast; rfl
    let x₀ : ℝ := (p : ℝ) / ((p + q : ℕ) : ℝ)
    have hx₀eq : (x₀ : ℂ) = ρ := by
      dsimp [x₀]
      rw [Complex.ofReal_div, hρeq]
    have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      exact_mod_cast (by omega : p ≤ p + q)
    have hRroot : (generalFiberPoly p q z).IsRoot x₀ := by
      rw [IsRoot.def, generalFiberPoly_eval]
      have hpow' : ((x₀ ^ p * (1 - x₀) ^ q - z⁻¹ : ℝ) : ℂ) = 0 := by
        push_cast
        rw [hx₀eq]
        exact hroot
      exact Complex.ofReal_eq_zero.mp hpow'
    exact generalFiberPoly_not_isRoot_of_mem_Icc p q hz hx₀_mem hRroot

private lemma isRoot_conj_iff {p q : ℕ} (z : ℝ) (ρ : ℂ) :
    (generalFiberPolyC p q (z : ℂ)).IsRoot (starRingEnd ℂ ρ) ↔
      (generalFiberPolyC p q (z : ℂ)).IsRoot ρ := by
  rw [IsRoot.def, IsRoot.def, generalFiberPolyC_eval, generalFiberPolyC_eval]
  have hconj : (starRingEnd ℂ ρ) ^ p * (1 - starRingEnd ℂ ρ) ^ q - (z : ℂ)⁻¹ =
      starRingEnd ℂ (ρ ^ p * (1 - ρ) ^ q - (z : ℂ)⁻¹) := by
    simp only [map_sub, map_mul, map_pow, map_one, map_inv₀, Complex.conj_ofReal]
  rw [hconj, map_eq_zero]

/-- Complex root count and conjugate pairing for `generalFiberPolyC p q (z : ℂ)` when `0 < p`,
`0 < q`, and `z < 0`. -/
theorem complex_root_count_generalFiberPoly {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {z : ℝ} (hz : z < 0) :
    let P := generalFiberPolyC p q (z : ℂ)
    P.roots.card = p + q ∧
      P.roots.Nodup ∧
      P.roots.filter (fun ρ : ℂ ↦ ρ.im = 0) =
        (generalFiberPoly p q z).roots.map Complex.ofRealHom ∧
      (P.roots.filter (fun ρ : ℂ ↦ ρ.im = 0)).card = oddParityCount p q ∧
      (P.roots.filter (fun ρ : ℂ ↦ ρ.im ≠ 0)).card = p + q - oddParityCount p q ∧
      (P.roots.filter (fun ρ : ℂ ↦ 0 < ρ.im)).card = (p + q - oddParityCount p q) / 2 ∧
      (P.roots.filter (fun ρ : ℂ ↦ ρ.im < 0)).card = (p + q - oddParityCount p q) / 2 ∧
      (P.roots.filter (fun ρ : ℂ ↦ 0 < ρ.im)).map (starRingEnd ℂ) =
        P.roots.filter (fun ρ : ℂ ↦ ρ.im < 0) ∧
      (P.roots.filter (fun ρ : ℂ ↦ ρ.im < 0)).map (starRingEnd ℂ) =
        P.roots.filter (fun ρ : ℂ ↦ 0 < ρ.im) := by
  classical
  dsimp only
  set P := generalFiberPolyC p q (z : ℂ)
  have hneC : P ≠ 0 := generalFiberPolyC_ne_zero hp hq (z : ℂ)
  have hneR : generalFiberPoly p q z ≠ 0 := generalFiberPoly_ne_zero hp hq z
  have hnodupC : P.roots.Nodup := generalFiberPolyC_roots_nodup hp hq hz
  obtain ⟨hRcard, hRnodup, _⟩ := real_root_count_generalFiberPoly hp hq hz
  have hcardC : P.roots.card = p + q := by
    have hsp : P.Splits := IsAlgClosed.splits P
    rw [← hsp.natDegree_eq_card_roots, generalFiberPolyC_natDegree p q (z : ℂ)]
  have him0 : P.roots.filter (fun ρ : ℂ ↦ ρ.im = 0) =
      (generalFiberPoly p q z).roots.map Complex.ofRealHom := by
    refine (Multiset.Nodup.ext (hnodupC.filter _)
      (hRnodup.map Complex.ofRealHom.injective)).mpr fun ρ ↦ ?_
    rw [Multiset.mem_filter, Multiset.mem_map, Polynomial.mem_roots hneC]
    constructor
    · rintro ⟨hρ, him⟩
      refine ⟨ρ.re, ?_, Complex.ext rfl (by simpa using him.symm)⟩
      rw [Polynomial.mem_roots hneR, IsRoot.def]
      have heq : (ρ.re : ℂ) = ρ := Complex.ext rfl (by simpa using him.symm)
      rw [IsRoot.def, ← heq, generalFiberPolyC_eval] at hρ
      have hcast : (((generalFiberPoly p q z).eval ρ.re : ℝ) : ℂ) = 0 := by
        simpa [generalFiberPoly_eval] using hρ
      exact Complex.ofReal_eq_zero.mp hcast
    · rintro ⟨x, hx, rfl⟩
      rw [Polynomial.mem_roots hneR, IsRoot.def] at hx
      refine ⟨?_, Complex.ofReal_im x⟩
      rw [IsRoot.def, Complex.ofRealHom_eq_coe, generalFiberPolyC_eval]
      have hcast : (((generalFiberPoly p q z).eval x : ℝ) : ℂ) = 0 := by
        rw [hx, Complex.ofReal_zero]
      simpa [generalFiberPoly_eval] using hcast
  have him0_card : (P.roots.filter (fun ρ : ℂ ↦ ρ.im = 0)).card = oddParityCount p q := by
    rw [him0, Multiset.card_map, hRcard]
  have himne_card : (P.roots.filter (fun ρ : ℂ ↦ ρ.im ≠ 0)).card =
      p + q - oddParityCount p q := by
    have hadd : (P.roots.filter (fun ρ : ℂ ↦ ρ.im = 0)).card +
        (P.roots.filter (fun ρ : ℂ ↦ ρ.im ≠ 0)).card = P.roots.card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    omega
  have hmap_pos : (P.roots.filter (fun ρ : ℂ ↦ 0 < ρ.im)).map (starRingEnd ℂ) =
      P.roots.filter (fun ρ : ℂ ↦ ρ.im < 0) := by
    refine (Multiset.Nodup.ext ((hnodupC.filter _).map (starRingEnd ℂ).injective)
      (hnodupC.filter _)).mpr fun ζ ↦ ?_
    rw [Multiset.mem_map, Multiset.mem_filter, Polynomial.mem_roots hneC]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      rw [Multiset.mem_filter, Polynomial.mem_roots hneC] at hρ
      exact ⟨(isRoot_conj_iff z ρ).mpr hρ.1, by simp [hρ.2]⟩
    · rintro ⟨hζ, hζim⟩
      refine ⟨starRingEnd ℂ ζ, ?_, starRingEnd_self_apply ζ⟩
      rw [Multiset.mem_filter, Polynomial.mem_roots hneC]
      exact ⟨(isRoot_conj_iff z ζ).mpr hζ, by simp [hζim]⟩
  have hmap_neg : (P.roots.filter (fun ρ : ℂ ↦ ρ.im < 0)).map (starRingEnd ℂ) =
      P.roots.filter (fun ρ : ℂ ↦ 0 < ρ.im) := by
    rw [← hmap_pos, Multiset.map_map]
    have hcomp : (starRingEnd ℂ : ℂ → ℂ) ∘ starRingEnd ℂ = id :=
      funext starRingEnd_self_apply
    rw [hcomp, Multiset.map_id]
  have hpos_eq_neg : (P.roots.filter (fun ρ : ℂ ↦ 0 < ρ.im)).card =
      (P.roots.filter (fun ρ : ℂ ↦ ρ.im < 0)).card := by
    rw [← hmap_pos, Multiset.card_map]
  have hsplit_nonreal : (P.roots.filter (fun ρ : ℂ ↦ 0 < ρ.im)).card +
      (P.roots.filter (fun ρ : ℂ ↦ ρ.im < 0)).card =
      (P.roots.filter (fun ρ : ℂ ↦ ρ.im ≠ 0)).card := by
    have hadd : ((P.roots.filter (fun ρ : ℂ ↦ ρ.im ≠ 0)).filter (fun ρ : ℂ ↦ 0 < ρ.im)).card +
        ((P.roots.filter (fun ρ : ℂ ↦ ρ.im ≠ 0)).filter
          (fun ρ : ℂ ↦ ¬ 0 < ρ.im)).card =
        (P.roots.filter (fun ρ : ℂ ↦ ρ.im ≠ 0)).card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hf1 : (P.roots.filter (fun ρ : ℂ ↦ ρ.im ≠ 0)).filter (fun ρ : ℂ ↦ 0 < ρ.im) =
        P.roots.filter (fun ρ : ℂ ↦ 0 < ρ.im) := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun ρ _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne'⟩⟩
    have hf2 : (P.roots.filter (fun ρ : ℂ ↦ ρ.im ≠ 0)).filter (fun ρ : ℂ ↦ ¬ 0 < ρ.im) =
        P.roots.filter (fun ρ : ℂ ↦ ρ.im < 0) := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun ρ _ ↦ ?_
      constructor
      · intro ⟨hle, hne0⟩
        exact lt_of_le_of_ne (not_lt.mp hle) hne0
      · intro hlt
        exact ⟨not_lt.mpr hlt.le, hlt.ne⟩
    rw [hf1, hf2] at hadd
    exact hadd
  have hpos_card : (P.roots.filter (fun ρ : ℂ ↦ 0 < ρ.im)).card =
      (p + q - oddParityCount p q) / 2 := by
    omega
  have hneg_card : (P.roots.filter (fun ρ : ℂ ↦ ρ.im < 0)).card =
      (p + q - oddParityCount p q) / 2 := by
    omega
  exact ⟨hcardC, hnodupC, him0, him0_card, himne_card, hpos_card, hneg_card, hmap_pos, hmap_neg⟩

end ComplexRootCount

section MaximalityOfAutomaticPurity

/-- Equivalence `leftoverPairs p q = 0 ↔ p + q - oddParityCount p q = 2`. -/
theorem leftoverPairs_eq_zero_iff_sub (p q : ℕ) :
    leftoverPairs p q = 0 ↔ p + q - oddParityCount p q = 2 := by
  rw [leftoverPairs_def]
  obtain ⟨k, hk⟩ := even_add_sub_oddParityCount p q
  rw [hk]
  omega

/-- Exhaustive classification of positive `(p, q)` with `leftoverPairs p q = 0`. -/
theorem leftoverPairs_eq_zero_iff_cases {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    leftoverPairs p q = 0 ↔
      (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) := by
  rw [leftoverPairs_eq_zero_iff_sub]
  constructor
  · intro h
    have hle := oddParityCount_le_two p q
    have hsum : p + q ≤ 4 := by omega
    have hp_le : p ≤ 3 := by omega
    have hq_le : q ≤ 3 := by omega
    rw [oddParityCount_def] at h
    interval_cases p <;> interval_cases q <;> revert h <;> decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rw [oddParityCount_def] <;> decide

/-- For coprime positive integers `p` and `q`, `leftoverPairs p q = 0` holds if and only if
`p + q = 3` or `p + q = 4`. -/
theorem leftoverPairs_eq_zero_iff_sum {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    leftoverPairs p q = 0 ↔ p + q = 3 ∨ p + q = 4 := by
  rw [leftoverPairs_eq_zero_iff_cases hp hq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
  · intro hsum
    rcases hsum with h3 | h4
    · have hp_le : p ≤ 2 := by omega
      interval_cases p
      · left; exact ⟨rfl, by omega⟩
      · right; left; exact ⟨rfl, by omega⟩
    · have hp_le : p ≤ 3 := by omega
      interval_cases p
      · right; right; left; exact ⟨rfl, by omega⟩
      · exfalso
        have hq2 : q = 2 := by omega
        subst hq2
        norm_num at hcop
      · right; right; right; exact ⟨rfl, by omega⟩

/-- Maximality of automatic purity for the one-pair construction: characterizes `leftoverPairs = 0`
for coprime positive `p, q` and proves that for `z < 0`, `s ≤ 4` with `leftoverPairs = 0` yields
a unique complex-conjugate pair, while `s ≥ 5` leaves at least `2` complex-conjugate pairs. -/
theorem maximality_of_automatic_purity {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    (leftoverPairs p q = 0 ↔ p + q - oddParityCount p q = 2) ∧
      (leftoverPairs p q = 0 ↔ p + q = 3 ∨ p + q = 4) ∧
      (leftoverPairs p q = 0 ↔
        (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1)) ∧
      (p + q ≤ 4 ∧ leftoverPairs p q = 0 → ∀ {z : ℝ}, z < 0 →
        (p + q - oddParityCount p q) / 2 = 1 ∧
        ((generalFiberPolyC p q (z : ℂ)).roots.filter (fun ρ : ℂ ↦ 0 < ρ.im)).card = 1 ∧
        ((generalFiberPolyC p q (z : ℂ)).roots.filter (fun ρ : ℂ ↦ ρ.im < 0)).card = 1 ∧
        ((generalFiberPolyC p q (z : ℂ)).roots.filter (fun ρ : ℂ ↦ 0 < ρ.im)).map
          (starRingEnd ℂ) =
          (generalFiberPolyC p q (z : ℂ)).roots.filter (fun ρ : ℂ ↦ ρ.im < 0)) ∧
      (5 ≤ p + q → 1 ≤ leftoverPairs p q ∧ ∀ {z : ℝ}, z < 0 →
        2 ≤ (p + q - oddParityCount p q) / 2 ∧
        2 ≤ ((generalFiberPolyC p q (z : ℂ)).roots.filter (fun ρ : ℂ ↦ 0 < ρ.im)).card) := by
  refine ⟨leftoverPairs_eq_zero_iff_sub p q, leftoverPairs_eq_zero_iff_sum hp hq hcop,
    leftoverPairs_eq_zero_iff_cases hp hq, ?_, ?_⟩
  · rintro ⟨_, hzero⟩ z hz
    have hsub := (leftoverPairs_eq_zero_iff_sub p q).mp hzero
    obtain ⟨_, _, _, _, _, hpos, hneg, hmap, _⟩ := complex_root_count_generalFiberPoly hp hq hz
    refine ⟨by omega, ?_, ?_, hmap⟩ <;> omega
  · intro hge
    have hle := oddParityCount_le_two p q
    obtain ⟨k, hk⟩ := even_add_sub_oddParityCount p q
    have hk2 : 2 ≤ k := by omega
    have hleft : 1 ≤ leftoverPairs p q := by
      rw [leftoverPairs_def, hk]
      omega
    refine ⟨hleft, fun {z} hz ↦ ?_⟩
    obtain ⟨_, _, _, _, _, hpos, _, _, _⟩ := complex_root_count_generalFiberPoly hp hq hz
    omega

end MaximalityOfAutomaticPurity

section CubicWitnessAndQuinticRemark

/-- Critical convergence threshold for the cubic base `(p, q) = (1, 2)` is `27 / 4`. -/
@[simp, grind =]
theorem criticalThreshold_one_two : criticalThreshold 1 2 = 27 / 4 := by
  rw [criticalThreshold_def]
  norm_num

/-- The cubic witness parameter `z = (1 - √5) / 2` is strictly negative. -/
theorem cubicWitness_neg : (1 - Real.sqrt 5) / 2 < 0 := by
  have h2 : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- The cubic witness parameter `z = (1 - √5) / 2` lies inside the convergent regime
`|z| < criticalThreshold 1 2`. -/
theorem cubicWitness_lt_criticalThreshold :
    |(1 - Real.sqrt 5) / 2| < criticalThreshold 1 2 := by
  rw [criticalThreshold_one_two, abs_of_neg cubicWitness_neg]
  have h3 : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  linarith

/-- Convergent pure cubic (`s = 3`, `(p, q) = (1, 2)`) witness at `z = (1 - √5) / 2`:
`generalFiberPolyC 1 2 (z : ℂ)` factors into one real root `-(√5 - 1) / 2` and one
complex-conjugate pair at angle `π / 5` with modulus `(1 + √5) / 2`. -/
theorem cubicWitness_factorization :
    let z : ℝ := (1 - Real.sqrt 5) / 2
    let a : ℝ := -(Real.sqrt 5 - 1) / 2
    let r : ℝ := (1 + Real.sqrt 5) / 2
    let ρ : ℂ := (r : ℂ) * Complex.exp ((Real.pi / 5 : ℂ) * Complex.I)
    generalFiberPolyC 1 2 (z : ℂ) =
        (X - C (a : ℂ)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ)) ∧
      (generalFiberPolyC 1 2 (z : ℂ)).roots =
        (a : ℂ) ::ₘ ρ ::ₘ starRingEnd ℂ ρ ::ₘ 0 ∧
      ‖ρ‖ = r ∧
      Complex.arg ρ = Real.pi / 5 ∧
      0 < ρ.im ∧
      (starRingEnd ℂ ρ).im < 0 := by
  dsimp only
  set z : ℝ := (1 - Real.sqrt 5) / 2
  set a : ℝ := -(Real.sqrt 5 - 1) / 2
  set r : ℝ := (1 + Real.sqrt 5) / 2
  set ρ : ℂ := (r : ℂ) * Complex.exp ((Real.pi / 5 : ℂ) * Complex.I)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrpos : 0 < r := by positivity
  have hzinv : z⁻¹ = -((1 + Real.sqrt 5) / 2) := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [z]
    linear_combination (1 / 4 : ℝ) * hsq5
  have hangle : (Real.pi / 5 : ℂ) * Complex.I = ((Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    rfl
  have hexp : Complex.exp ((Real.pi / 5 : ℂ) * Complex.I) =
      ((Real.cos (Real.pi / 5) : ℝ) : ℂ) + ((Real.sin (Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
    rw [hangle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm : ‖ρ‖ = r := by
    dsimp [ρ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      hangle, Complex.norm_exp_ofReal_mul_I, mul_one]
  have harg : Complex.arg ρ = Real.pi / 5 := by
    dsimp [ρ]
    rw [hangle, Complex.exp_mul_I]
    refine Complex.arg_mul_cos_add_sin_mul_I hrpos ⟨?_, ?_⟩
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have him_pos : 0 < ρ.im := by
    have hsin : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have him_val : ρ.im = r * Real.sin (Real.pi / 5) := by
      dsimp [ρ]
      rw [hexp, Complex.mul_im, Complex.add_im, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, add_zero, zero_add]
    rw [him_val]
    exact mul_pos hrpos hsin
  have him_neg : (starRingEnd ℂ ρ).im < 0 := by
    simp [him_pos]
  have hsum : ρ + starRingEnd ℂ ρ = (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    dsimp [ρ]
    rw [hexp]
    have hconj : starRingEnd ℂ ((r : ℂ) *
        ((Real.cos (Real.pi / 5) : ℂ) + (Real.sin (Real.pi / 5) : ℂ) * Complex.I)) =
        (r : ℂ) * ((Real.cos (Real.pi / 5) : ℂ) -
          (Real.sin (Real.pi / 5) : ℂ) * Complex.I) := by
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hcos : 2 * r * Real.cos (Real.pi / 5) = (3 + Real.sqrt 5) / 2 := by
      rw [Real.cos_pi_div_five]
      dsimp [r]
      linear_combination (1 / 4 : ℝ) * hsq5
    calc
      (r : ℂ) * ((Real.cos (Real.pi / 5) : ℂ) + (Real.sin (Real.pi / 5) : ℂ) * Complex.I) +
          (r : ℂ) * ((Real.cos (Real.pi / 5) : ℂ) - (Real.sin (Real.pi / 5) : ℂ) * Complex.I)
        = ((2 * r * Real.cos (Real.pi / 5) : ℝ) : ℂ) := by push_cast; ring
      _ = (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by rw [hcos]
  have hprod : ρ * starRingEnd ℂ ρ = (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    have hr2 : r ^ 2 = (3 + Real.sqrt 5) / 2 := by
      dsimp [r]
      linear_combination (1 / 4 : ℝ) * hsq5
    rw [hr2]
  have hquad : (X - C ρ) * (X - C (starRingEnd ℂ ρ)) =
      X ^ 2 - C (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) * X +
        C (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    have h1 : (X - C ρ) * (X - C (starRingEnd ℂ ρ)) =
        X ^ 2 - C (ρ + starRingEnd ℂ ρ) * X + C (ρ * starRingEnd ℂ ρ) := by
      simp only [map_add, map_mul]
      ring
    rw [h1, hsum, hprod]
  have hfacR : generalFiberPoly 1 2 z =
      (X - C a) * (X ^ 2 - C ((3 + Real.sqrt 5) / 2) * X + C ((3 + Real.sqrt 5) / 2)) := by
    rw [generalFiberPoly_def, hzinv]
    have ha_sum : a + (3 + Real.sqrt 5) / 2 = 2 := by dsimp [a]; ring
    have ha_lin : a * ((3 + Real.sqrt 5) / 2) + (3 + Real.sqrt 5) / 2 = 1 := by
      dsimp [a]
      linear_combination -(1 / 4 : ℝ) * hsq5
    have ha_const : -(a * ((3 + Real.sqrt 5) / 2)) = (1 + Real.sqrt 5) / 2 := by
      dsimp [a]
      linear_combination (1 / 4 : ℝ) * hsq5
    calc
      X ^ 1 * (1 - X) ^ 2 - C (-((1 + Real.sqrt 5) / 2))
        = X ^ 3 - C (a + (3 + Real.sqrt 5) / 2) * X ^ 2 +
            C (a * ((3 + Real.sqrt 5) / 2) + (3 + Real.sqrt 5) / 2) * X -
            C (a * ((3 + Real.sqrt 5) / 2)) := by
          rw [ha_sum, ha_lin, ← ha_const, map_neg, map_neg, sub_neg_eq_add]
          simp only [map_ofNat, map_one, one_mul]
          ring
      _ = (X - C a) *
            (X ^ 2 - C ((3 + Real.sqrt 5) / 2) * X + C ((3 + Real.sqrt 5) / 2)) := by
          simp only [map_add, map_mul]
          ring
  have hfac : generalFiberPolyC 1 2 (z : ℂ) =
      (X - C (a : ℂ)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ)) := by
    rw [mul_assoc, hquad, ← generalFiberPoly_map_ofReal, hfacR]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
  have hne1 : (X - C (a : ℂ)) * (X - C ρ) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero (a : ℂ)) (X_sub_C_ne_zero ρ)
  have hne2 : (X - C (a : ℂ)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ)) ≠ 0 :=
    mul_ne_zero hne1 (X_sub_C_ne_zero (starRingEnd ℂ ρ))
  have hroots : (generalFiberPolyC 1 2 (z : ℂ)).roots =
      (a : ℂ) ::ₘ ρ ::ₘ starRingEnd ℂ ρ ::ₘ 0 := by
    rw [hfac, roots_mul hne2, roots_mul hne1, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    simp
  exact ⟨hfac, hroots, hnorm, harg, him_pos, him_neg⟩

/-- Critical convergence threshold for the quintic base `(p, q) = (3, 2)` is `3125 / 108`. -/
@[simp, grind =]
theorem criticalThreshold_three_two : criticalThreshold 3 2 = 3125 / 108 := by
  rw [criticalThreshold_def]
  norm_num

/-- The parameter `z = -1 / 2` lies inside the convergent regime for `(p, q) = (3, 2)`. -/
theorem abs_neg_half_lt_criticalThreshold_three_two :
    |(-1 / 2 : ℝ)| < criticalThreshold 3 2 := by
  rw [criticalThreshold_three_two]
  norm_num

/-- For the quintic base $x^3(1 - x)^2$, `Complex.I` is a root of `generalFiberPolyC 3 2 z` if
and only if `z = -(1 / 2 : ℂ)` (fixing the remark's `z = -2` typo, where `1/z = -2`). -/
theorem isRoot_I_generalFiberPolyC_three_two_iff (z : ℂ) :
    (generalFiberPolyC 3 2 z).IsRoot Complex.I ↔ z = -(1 / 2 : ℂ) := by
  rw [IsRoot.def, generalFiberPolyC_eval]
  have hval : Complex.I ^ 3 * (1 - Complex.I) ^ 2 = -2 := by
    calc
      Complex.I ^ 3 * (1 - Complex.I) ^ 2
        = Complex.I ^ 2 * Complex.I * (1 - 2 * Complex.I + Complex.I ^ 2) := by ring
      _ = (-1) * Complex.I * (1 - 2 * Complex.I + (-1)) := by rw [Complex.I_sq]
      _ = 2 * Complex.I ^ 2 := by ring
      _ = -2 := by rw [Complex.I_sq]; ring
  rw [hval]
  constructor
  · intro h
    have hzinv : z⁻¹ = (-2 : ℂ) := by linear_combination -h
    have hz := congrArg Inv.inv hzinv
    rw [inv_inv] at hz
    norm_num at hz
    exact hz
  · rintro rfl
    norm_num

/-- Real-parameter version of `isRoot_I_generalFiberPolyC_three_two_iff`. -/
theorem isRoot_I_generalFiberPolyC_three_two_real_iff (z : ℝ) :
    (generalFiberPolyC 3 2 (z : ℂ)).IsRoot Complex.I ↔ z = -(1 / 2 : ℝ) := by
  rw [isRoot_I_generalFiberPolyC_three_two_iff]
  have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_inj]

/-- Counterexample to the remark (`main.tex:708-709`): `Complex.I` is not a root of
`generalFiberPolyC 3 2 (-2 : ℂ)`. -/
theorem not_isRoot_I_generalFiberPolyC_three_two_neg_two :
    ¬ (generalFiberPolyC 3 2 (-2 : ℂ)).IsRoot Complex.I := by
  rw [isRoot_I_generalFiberPolyC_three_two_iff]
  norm_num

/-- Exact quintic factorization `(X ^ 2 + 1) * (X ^ 3 - 2 * X ^ 2 + 2) =
generalFiberPoly 3 2 (-1 / 2)` at the corrected parameter `z = -1 / 2`. -/
theorem generalFiberPoly_three_two_neg_half :
    (X ^ 2 + 1) * (X ^ 3 - 2 * X ^ 2 + 2) = generalFiberPoly 3 2 (-1 / 2) := by
  rw [generalFiberPoly_def]
  have hinv : (-1 / 2 : ℝ)⁻¹ = -2 := by norm_num
  rw [hinv]
  simp only [map_neg, map_ofNat]
  ring

/-- For all three quintic shapes $(1, 4)$, $(2, 3)$, and $(3, 2)$, the number of unforced
complex-conjugate pairs is `leftoverPairs p q = 1` (`main.tex:691-692`). -/
theorem quintic_leftoverPairs :
    leftoverPairs 1 4 = 1 ∧ leftoverPairs 2 3 = 1 ∧ leftoverPairs 3 2 = 1 := by
  simp only [leftoverPairs_def, oddParityCount_def]
  decide

end CubicWitnessAndQuinticRemark

end Papers.arxiv_2608_19276
