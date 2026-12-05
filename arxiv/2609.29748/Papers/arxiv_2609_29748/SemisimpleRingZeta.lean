module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29748.SemisimpleRingClass
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Euler Products, $\zeta(1/2)$, and Hyperbola Estimate for Finite Semisimple Rings

This module provides the analytic and zeta-function infrastructure for Section 5, Example 2
(`sec:app`) of Giovanna De Lauri, Dan Fretwell, and Jack Ye, *"On smooth elements in arithmetic
semigroups"* (`arXiv:2609.29748`), under standard Lean axioms.

## Main declarations

- `semisimpleRingAlpha1`, `semisimpleRingAlpha1_pos`, `semisimpleRingAlpha2`,
  `multipliable_semisimpleRingAlpha1`, `multipliable_semisimpleRingAlpha2`: Knopfmacher's
  Euler-product constants $\alpha_1 > 0$ and $\alpha_2$
- `SubRingClass`, `summable_subRingClass`, `tsum_subRingClass_ge3_one`,
  `tsum_subRingClass_ge3_half`: restricted Euler-product Dirichlet series evaluations
- `hyperbolaCount`, `hyperbolaCount_asymptotic`: Dirichlet hyperbola count
  $\#\{(a, b) \in \mathbb{N}_+^2 : a b^2 \le y\} = \zeta(2) y + \zeta(1/2) y^{1/2} + O(y^{1/3})$

## Source correspondence

Corresponds to `arXiv:2609.29748` (Section 5, Example 2):
- Knopfmacher constants $\alpha_1, \alpha_2$ and hyperbola estimate: `semisimpleRingAlpha1`,
  `semisimpleRingAlpha1_pos`, `semisimpleRingAlpha2`, `hyperbolaCount_asymptotic`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29748

open Filter
open scoped Topology

/-! ### Euler Product Constants and Sub-Class Dirichlet Series -/

section KnopfmacherZetaAndHyperbola

/-- Leading constant $\alpha_1 = \prod_{(r, m) \neq (1, 1)} \zeta(r m^2)$ in Knopfmacher's
asymptotic for the number of isomorphism classes of finite semisimple associative rings of
cardinality at most `x`. -/
noncomputable def semisimpleRingAlpha1 : ℝ :=
  ∏' rm : {rm : ℕ+ × ℕ+ // rm ≠ (1, 1)}, (riemannZeta ((rm.1.1.val * rm.1.2.val ^ 2 : ℕ) : ℂ)).re

/-- Secondary constant $\alpha_2 = \zeta(1/2) \prod_{r m^2 > 2} \zeta(r m^2 / 2)$ in
Knopfmacher's asymptotic for finite semisimple associative rings. -/
noncomputable def semisimpleRingAlpha2 : ℝ :=
  (riemannZeta (1 / 2)).re * ∏' rm : {rm : ℕ+ × ℕ+ // 2 < rm.1.val * rm.2.val ^ 2},
      (riemannZeta (((rm.1.1.val * rm.1.2.val ^ 2 : ℕ) : ℂ) / 2)).re

/-- Real part of the Riemann zeta function evaluated on real arguments. -/
noncomputable def realZeta (x : ℝ) : ℝ := (riemannZeta (x : ℂ)).re

/-- Unfolding characterization of `realZeta`. -/
theorem realZeta_def : realZeta = fun x : ℝ ↦ (riemannZeta (x : ℂ)).re := by
  unfold realZeta; rfl

/-- Evaluation lemma for `realZeta`. -/
@[simp] theorem realZeta_apply (x : ℝ) : realZeta x = (riemannZeta (x : ℂ)).re := by
  unfold realZeta; rfl

/-- Exponent weight `r * m ^ 2` for `(r, m) : ℕ+ × ℕ+` as a real number. -/
abbrev rmSq (rm : ℕ+ × ℕ+) : ℝ := (rm.1.val * rm.2.val ^ 2 : ℝ)

/-- Evaluation lemma for `rmSq`. -/
lemma rmSq_apply (rm : ℕ+ × ℕ+) : rmSq rm = (rm.1.val * rm.2.val ^ 2 : ℝ) := rfl

/-- Lower bound `3 ≤ rmSq rm` whenever `2 < r * m ^ 2`. -/
lemma three_le_rmSq {rm : ℕ+ × ℕ+} (h : 2 < rm.1.val * rm.2.val ^ 2) :
    (3 : ℝ) ≤ rmSq rm := by
  dsimp only [rmSq]; exact_mod_cast (by omega : 3 ≤ rm.1.val * rm.2.val ^ 2)

/-- Lower bound `4 ≤ rmSq rm` whenever `4 ≤ r * m ^ 2`. -/
lemma four_le_rmSq {rm : ℕ+ × ℕ+} (h : 4 ≤ rm.1.val * rm.2.val ^ 2) :
    (4 : ℝ) ≤ rmSq rm := by dsimp only [rmSq]; exact_mod_cast h

private lemma rpow_neg_one_div {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : x ^ (-s) = 1 / x ^ s := by
  rw [Real.rpow_neg hx, one_div]

private lemma cube_rpow_third {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

/-- Dirichlet series representation `realZeta α = ∑' n, 1 / n ^ α` for `1 < α`. -/
lemma realZeta_eq_tsum {α : ℝ} (hα : 1 < α) :
    realZeta α = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ α := by
  have hterm (n : ℕ) : (1 : ℂ) / (n : ℂ) ^ (α : ℂ) = (((1 : ℝ) / (n : ℝ) ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_one, ← Complex.ofReal_div]
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ (α : ℂ)) := by
    simp_rw [hterm]; exact Complex.summable_ofReal.mpr (Real.summable_one_div_nat_rpow.mpr hα)
  dsimp only [realZeta]
  rw [zeta_eq_tsum_one_div_nat_cpow (s := (α : ℂ)) (by simpa using hα), Complex.re_tsum hsum]
  exact tsum_congr fun n ↦ by rw [hterm, Complex.ofReal_re]

/-- Strict lower bound `1 < realZeta α` for `1 < α`. -/
lemma one_lt_realZeta {α : ℝ} (hα : 1 < α) : 1 < realZeta α := by
  rw [realZeta_eq_tsum hα, ← (Real.summable_one_div_nat_rpow.mpr hα).sum_add_tsum_nat_add 3]
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ α = 0 := by simp [Real.zero_rpow (by linarith : α ≠ 0)]
  have h2 : 0 < (1 : ℝ) / ((2 : ℕ) : ℝ) ^ α := by positivity
  have htail : 0 ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ^ α := tsum_nonneg fun _ ↦ by positivity
  simp only [Finset.sum_range_succ, h0, Nat.cast_one, Real.one_rpow, div_one] at *; linarith

private lemma realZeta_sub_one_le {α₀ α : ℝ} (hα₀ : 1 < α₀) (hα : α₀ ≤ α) :
    realZeta α - 1 ≤ (2 : ℝ) ^ α₀ * (realZeta α₀ - 1) * (2 : ℝ) ^ (-α) := by
  have hshift (s : ℝ) (hs : 1 < s) :
      realZeta s - 1 = ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ s := by
    rw [realZeta_eq_tsum hs, ← (Real.summable_one_div_nat_rpow.mpr hs).sum_add_tsum_nat_add 2]
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ s = 0 := by simp [Real.zero_rpow (by linarith : s ≠ 0)]
    simp only [Finset.sum_range_succ, h0, Nat.cast_one, Real.one_rpow, div_one]; ring
  rw [hshift α (hα₀.trans_le hα), hshift α₀ hα₀, ← tsum_mul_left, ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((Real.summable_one_div_nat_rpow.mpr (hα₀.trans_le hα)).comp_injective (add_left_injective 2))
    (((Real.summable_one_div_nat_rpow.mpr hα₀).comp_injective
      (add_left_injective 2)).mul_left _ |>.mul_right _)
  have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ ((n + 2 : ℕ) : ℝ) / 2) hα
  rw [Real.div_rpow (by positivity) zero_le_two, Real.div_rpow (by positivity) zero_le_two,
    div_le_div_iff₀ (by positivity) (by positivity)] at hpow
  have ha0 : (0 : ℝ) < (2 : ℝ) ^ α₀ := by positivity
  have ha : (0 : ℝ) < (2 : ℝ) ^ α := by positivity
  have hn0 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ α₀ := by positivity
  have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ α := by positivity
  rw [rpow_neg_one_div zero_le_two, one_div, one_div, div_eq_mul_inv, one_mul,
    show (((n + 2 : ℕ) : ℝ) ^ α)⁻¹ = (((n + 2 : ℕ) : ℝ) ^ α₀ * (2 : ℝ) ^ α) /
      (((n + 2 : ℕ) : ℝ) ^ α * ((n + 2 : ℕ) : ℝ) ^ α₀ * (2 : ℝ) ^ α) by
      field_simp [ha0.ne', ha.ne', hn0.ne', hn.ne'],
    show (2 : ℝ) ^ α₀ * (((n + 2 : ℕ) : ℝ) ^ α₀)⁻¹ * ((2 : ℝ) ^ α)⁻¹ =
      ((2 : ℝ) ^ α₀ * ((n + 2 : ℕ) : ℝ) ^ α) /
      (((n + 2 : ℕ) : ℝ) ^ α * ((n + 2 : ℕ) : ℝ) ^ α₀ * (2 : ℝ) ^ α) by
      field_simp [ha0.ne', ha.ne', hn0.ne', hn.ne']]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma realZeta_eq_euler_tprod {α : ℝ} (hα : 1 < α) :
    realZeta α = ∏' p : Nat.Primes, (1 - 1 / (p.val : ℝ) ^ α)⁻¹ := by
  dsimp only [realZeta]
  have heuler := riemannZeta_eulerProduct_hasProd (s := (α : ℂ)) (by simpa using hα)
  have hterm (p : Nat.Primes) :
      (1 - (p.val : ℂ) ^ (-(α : ℂ)))⁻¹ = (((1 - 1 / (p.val : ℝ) ^ α)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
      one_div]; simp
  have hre : HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p.val : ℝ) ^ α)⁻¹)
      (riemannZeta (α : ℂ)).re := by
    change Tendsto _ _ _
    simpa only [Function.comp_def, hterm, ← Complex.ofReal_prod, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp heuler
  exact hre.tprod_eq.symm

private lemma summable_two_pow_neg_rmSq {s : ℝ} (hs : 0 < s) :
    Summable (fun rm : ℕ+ × ℕ+ ↦ (2 : ℝ) ^ (-s * rmSq rm)) := by
  let q : ℝ := (2 : ℝ) ^ (-s); have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom : Summable (fun k : ℕ+ ↦ q ^ (k.val - 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).comp_injective
      fun a b (hab : a.val - 1 = b.val - 1) ↦ by
        have ha1 : 1 ≤ a.val := a.2; have hb1 : 1 ≤ b.val := b.2; exact PNat.eq (by omega)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun rm ↦ ?_)
    (hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg hq0 _) (fun _ ↦ pow_nonneg hq0 _))
  have hrm_ge : rm.1.val - 1 + (rm.2.val - 1) ≤ rm.1.val * rm.2.val ^ 2 := by
    have h1 : 1 ≤ rm.1.val := rm.1.2
    rcases eq_or_lt_of_le (show 1 ≤ rm.2.val from rm.2.2) with hm1 | hm2
    · rw [← hm1]; omega
    · have h2m2 : 4 ≤ rm.2.val ^ 2 := by nlinarith
      have : rm.1.val + 2 * rm.2.val ≤ rm.1.val * rm.2.val ^ 2 + 2 := by nlinarith
      omega
  have hrm_cast : ((rm.1.val - 1 : ℕ) : ℝ) + ((rm.2.val - 1 : ℕ) : ℝ) ≤ rmSq rm := by
    dsimp only [rmSq]; exact_mod_cast hrm_ge
  have hneg : -s * rmSq rm ≤ -s * (((rm.1.val - 1 : ℕ) : ℝ) + ((rm.2.val - 1 : ℕ) : ℝ)) := by
    nlinarith [hs, hrm_cast]
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two hneg).trans_eq ?_
  rw [mul_add, Real.rpow_add zero_lt_two, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]

private lemma one_lt_floor_inv_succ_mul {s : ℝ} (hs : 0 < s) :
    1 < ((⌊1 / s⌋₊ + 1 : ℕ) : ℝ) * s := by
  have hlt := Nat.lt_floor_add_one (1 / s); rw [div_lt_iff₀ hs] at hlt; push_cast; linarith

private lemma rmSq_mul_ge_floor_inv_succ {rm : ℕ+ × ℕ+} {s : ℝ} (hs : 0 < s)
    (hgt1 : 1 < rmSq rm * s) : ((⌊1 / s⌋₊ + 1 : ℕ) : ℝ) * s ≤ rmSq rm * s := by
  have h1s : 1 / s < ((rm.1.val * rm.2.val ^ 2 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hs]; push_cast at hgt1 ⊢; exact hgt1
  refine mul_le_mul_of_nonneg_right ?_ hs.le
  dsimp only [rmSq]; exact_mod_cast Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr h1s)

private lemma summable_log_realZeta_subtype {P : ℕ+ × ℕ+ → Prop} {s : ℝ} (hs : 0 < s)
    (hP : ∀ rm, P rm → 1 < rmSq rm * s) :
    Summable (fun rm : {rm : ℕ+ × ℕ+ // P rm} ↦ Real.log (realZeta (rmSq rm.1 * s))) := by
  let α₀ : ℝ := ((⌊1 / s⌋₊ + 1 : ℕ) : ℝ) * s
  refine (((summable_two_pow_neg_rmSq hs).subtype P).mul_left
    ((2 : ℝ) ^ α₀ * (realZeta α₀ - 1))).of_nonneg_of_le
    (fun rm ↦ Real.log_nonneg (one_lt_realZeta (hP rm.1 rm.2)).le) fun rm ↦ ?_
  have h1 := (Real.log_le_sub_one_of_pos (zero_lt_one.trans (one_lt_realZeta (hP rm.1 rm.2)))).trans
    (realZeta_sub_one_le (one_lt_floor_inv_succ_mul hs)
      (rmSq_mul_ge_floor_inv_succ hs (hP rm.1 rm.2)))
  rwa [show -(rmSq rm.1 * s) = -s * rmSq rm.1 by ring] at h1

private lemma multipliable_realZeta_subtype {P : ℕ+ × ℕ+ → Prop} {s : ℝ} (hs : 0 < s)
    (hP : ∀ rm, P rm → 1 < rmSq rm * s) :
    Multipliable (fun rm : {rm : ℕ+ × ℕ+ // P rm} ↦ realZeta (rmSq rm.1 * s)) ∧
      0 < ∏' rm : {rm : ℕ+ × ℕ+ // P rm}, realZeta (rmSq rm.1 * s) := by
  have hlog := summable_log_realZeta_subtype hs hP
  have hpos (rm : {rm // P rm}) : 0 < realZeta (rmSq rm.1 * s) :=
    zero_lt_one.trans (one_lt_realZeta (hP rm.1 rm.2))
  exact ⟨Real.multipliable_of_summable_log hpos hlog,
    by rw [← Real.rexp_tsum_eq_tprod hpos hlog]; exact Real.exp_pos _⟩

/-- Extracts a single factor `rm₀` from the convergent infinite product of `realZeta (rmSq rm * s)`
indexed by `{rm // P rm}`. -/
lemma tprod_realZeta_extract {P Q : ℕ+ × ℕ+ → Prop} {s : ℝ} (hs : 0 < s)
    (rm₀ : ℕ+ × ℕ+) (hrm₀ : P rm₀) (hQ : ∀ rm, Q rm ↔ P rm ∧ rm ≠ rm₀)
    (hP : ∀ rm, P rm → 1 < rmSq rm * s) :
    (∏' rm : {rm : ℕ+ × ℕ+ // P rm}, realZeta (rmSq rm.1 * s)) =
      realZeta (rmSq rm₀ * s) * ∏' rm : {rm : ℕ+ × ℕ+ // Q rm}, realZeta (rmSq rm.1 * s) := by
  classical
  let x₀ : {rm // P rm} := ⟨rm₀, hrm₀⟩; have hg := summable_log_realZeta_subtype hs hP
  have hposP (rm : {rm // P rm}) : 0 < realZeta (rmSq rm.1 * s) :=
    zero_lt_one.trans (one_lt_realZeta (hP rm.1 rm.2))
  have hposQ (rm : {rm // Q rm}) : 0 < realZeta (rmSq rm.1 * s) :=
    zero_lt_one.trans (one_lt_realZeta (hP rm.1 ((hQ rm.1).mp rm.2).1))
  let e : {x : {rm // P rm} // x ≠ x₀} ≃ {rm // Q rm} :=
    ⟨fun x ↦ ⟨x.1.1, (hQ x.1.1).mpr ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩⟩,
      fun rm ↦ ⟨⟨rm.1, ((hQ rm.1).mp rm.2).1⟩,
        fun h ↦ ((hQ rm.1).mp rm.2).2 (congrArg Subtype.val h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hite : (∑' x : {rm // P rm}, if x = x₀ then 0 else Real.log (realZeta (rmSq x.1 * s))) =
      ∑' rm : {rm // Q rm}, Real.log (realZeta (rmSq rm.1 * s)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {x : {rm // P rm} | x ≠ x₀})
      (fun x hx h ↦ (Function.mem_support.mp hx) (ite_eq_left_iff.mpr fun hne ↦ absurd h hne))]
    exact e.tsum_eq (fun rm ↦ Real.log (realZeta (rmSq rm.1 * s)))
      |>.symm ▸ tsum_congr fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h x.2
  rw [← Real.rexp_tsum_eq_tprod hposP hg, hg.tsum_eq_add_tsum_ite x₀, hite, Real.exp_add,
    Real.exp_log (hposP x₀), Real.rexp_tsum_eq_tprod hposQ (e.summable_iff.mp (hg.subtype _))]

/-- For `(r, m) ≠ (1, 1)` in `ℕ+ × ℕ+`, `1 < r * m ^ 2`. -/
lemma one_lt_rmSq_of_ne_one {rm : ℕ+ × ℕ+} (hne : rm ≠ (1, 1)) :
    1 < rm.1.val * rm.2.val ^ 2 := by
  rcases rm with ⟨r, m⟩; have hr1 : 1 ≤ r.val := r.2; have hm1 : 1 ≤ m.val := m.2
  by_contra hle; dsimp only at hle; have hm_eq : m = 1 := PNat.eq (by change m.val = 1; nlinarith)
  have hr_eq : r = 1 := PNat.eq (by change r.val = 1; nlinarith); subst hr_eq hm_eq; exact hne rfl

/-- The infinite product defining `semisimpleRingAlpha1` converges and is strictly positive. -/
theorem multipliable_semisimpleRingAlpha1 :
    Multipliable (fun rm : {rm : ℕ+ × ℕ+ // rm ≠ (1, 1)} ↦
      (riemannZeta ((rm.1.1.val * rm.1.2.val ^ 2 : ℕ) : ℂ)).re) := by
  simpa [realZeta, mul_one] using (multipliable_realZeta_subtype zero_lt_one
    (P := fun rm ↦ rm ≠ (1, 1)) fun rm hne ↦ by
      rw [mul_one]; dsimp only [rmSq]; exact_mod_cast one_lt_rmSq_of_ne_one hne).1

/-- `0 < semisimpleRingAlpha1`, required for Knopfmacher's Axiom A. -/
theorem semisimpleRingAlpha1_pos : 0 < semisimpleRingAlpha1 := by
  unfold semisimpleRingAlpha1
  simpa [realZeta, mul_one] using (multipliable_realZeta_subtype zero_lt_one
    (P := fun rm ↦ rm ≠ (1, 1)) fun rm hne ↦ by
      rw [mul_one]; dsimp only [rmSq]; exact_mod_cast one_lt_rmSq_of_ne_one hne).2

/-- The infinite product factor in `semisimpleRingAlpha2` converges. -/
theorem multipliable_semisimpleRingAlpha2 :
    Multipliable (fun rm : {rm : ℕ+ × ℕ+ // 2 < rm.1.val * rm.2.val ^ 2} ↦
      (riemannZeta (((rm.1.1.val * rm.1.2.val ^ 2 : ℕ) : ℂ) / 2)).re) := by
  simpa [realZeta, div_eq_mul_inv] using
    (multipliable_realZeta_subtype (by norm_num : (0 : ℝ) < 1 / 2)
      (P := fun rm ↦ 2 < rm.1.val * rm.2.val ^ 2) fun rm hgt2 ↦ by
        have := three_le_rmSq hgt2; linarith).1

/-- Subtype of `FiniteSemisimpleRingClass` supported only on `(r, m)` satisfying `P`. -/
abbrev SubRingClass (P : ℕ+ × ℕ+ → Prop) : Type :=
  {R : FiniteSemisimpleRingClass // ∀ idx ∈ R.toFinsupp.support, P (idx.2.2, idx.1)}

private def toRingIdx {P : ℕ+ × ℕ+ → Prop}
    (x : {rm : ℕ+ × ℕ+ // P rm} × Nat.Primes) : SimpleFiniteRingIndex := ⟨x.1.1.2, x.2, x.1.1.1⟩

private lemma toRingIdx_injective {P : ℕ+ × ℕ+ → Prop} :
    Function.Injective (toRingIdx (P := P)) := fun ⟨⟨⟨r₁, m₁⟩, _⟩, p₁⟩ ⟨⟨⟨r₂, m₂⟩, _⟩, p₂⟩ h ↦ by
  obtain ⟨hm, h2⟩ := Sigma.mk.inj_iff.mp h; obtain ⟨hp, hr⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
  have hr' : r₁ = r₂ := eq_of_heq hr; subst hm hp hr'; rfl

private noncomputable def subRingClassEquiv (P : ℕ+ × ℕ+ → Prop) :
    ({rm : ℕ+ × ℕ+ // P rm} × Nat.Primes →₀ ℕ) ≃ SubRingClass P where
  toFun f := ⟨FiniteSemisimpleRingClass.ofFinsupp (f.mapDomain toRingIdx), fun idx hidx ↦ by
    rw [FiniteSemisimpleRingClass.toFinsupp_ofFinsupp] at hidx
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hidx); exact x.1.2⟩
  invFun R := Finsupp.comapDomain toRingIdx R.1.toFinsupp (fun _ _ _ _ h ↦ toRingIdx_injective h)
  left_inv f := Finsupp.comapDomain_mapDomain toRingIdx toRingIdx_injective f
  right_inv R := Subtype.ext <| FiniteSemisimpleRingClass.ext fun idx ↦ by
    dsimp only
    by_cases hmem : idx ∈ R.1.toFinsupp.support
    · have hx : toRingIdx ⟨⟨(idx.2.2, idx.1), R.2 idx hmem⟩, idx.2.1⟩ = idx := by
        rcases idx with ⟨m, p, r⟩; rfl
      rw [FiniteSemisimpleRingClass.ofFinsupp_apply, ← hx,
        Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
          toRingIdx_injective.injOn (Set.mem_univ _),
        Finsupp.comapDomain_apply (hf := toRingIdx_injective.injOn),
        hx, FiniteSemisimpleRingClass.toFinsupp_apply]
    · have h0 : R.1 idx = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [FiniteSemisimpleRingClass.ofFinsupp_apply, h0]; by_contra hne0
      obtain ⟨x, hx_supp, hx_eq⟩ := Finset.mem_image.mp
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne0))
      exact (Finsupp.mem_support_iff.mp hx_supp)
        (by rw [Finsupp.comapDomain_apply (hf := toRingIdx_injective.injOn),
          FiniteSemisimpleRingClass.toFinsupp_apply, hx_eq, h0])

private lemma real_finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Real.mul_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.prod_insert ha]

private noncomputable def ringWeight (P : ℕ+ × ℕ+ → Prop) (s : ℝ)
    (x : {rm : ℕ+ × ℕ+ // P rm} × Nat.Primes) : ℝ := 1 / (x.2.val : ℝ) ^ (rmSq x.1.1 * s)

private lemma subRingClassEquiv_apply_val {P : ℕ+ × ℕ+ → Prop}
    (f : {rm : ℕ+ × ℕ+ // P rm} × Nat.Primes →₀ ℕ) :
    (subRingClassEquiv P f).1 = FiniteSemisimpleRingClass.ofFinsupp (f.mapDomain toRingIdx) :=
  rfl

private lemma card_subRingClassEquiv {P : ℕ+ × ℕ+ → Prop}
    (f : {rm : ℕ+ × ℕ+ // P rm} × Nat.Primes →₀ ℕ) (s : ℝ) :
    ((subRingClassEquiv P f).1.card : ℝ) ^ (-s) = f.prod fun x k ↦ ringWeight P s x ^ k := by
  rw [subRingClassEquiv_apply_val, FiniteSemisimpleRingClass.card_ofFinsupp,
    Finsupp.prod_mapDomain_index_inj toRingIdx_injective,
    Finsupp.prod, Nat.cast_prod, real_finset_prod_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_; dsimp only [toRingIdx, ringWeight]
  have hp0 : (0 : ℝ) ≤ (x.2.val : ℝ) := Nat.cast_nonneg _
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0,
    ← Real.rpow_mul hp0, mul_neg, rpow_neg_one_div hp0, one_div_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hp0]; congr 2; dsimp only [rmSq]; push_cast; ring

private lemma finsupp_geom_hasSum_of_finset {ι : Type*} (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i < 1) (s : Finset ι) :
    HasSum (fun f : {f : ι →₀ ℕ // f.support ⊆ s} ↦ f.1.prod fun i k ↦ w i ^ k)
      (∏ i ∈ s, (1 - w i)⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let _ : Unique {f : ι →₀ ℕ // f.support ⊆ ∅} := ⟨⟨0, by simp⟩,
      fun ⟨f, hf⟩ ↦ Subtype.ext (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hf))⟩
    convert hasSum_fintype (fun f : {f : ι →₀ ℕ // f.support ⊆ ∅} ↦ f.1.prod fun i k ↦ w i ^ k)
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact (Finsupp.prod_zero_index (h := fun i k ↦ w i ^ k)).symm
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    let e : (ℕ × {f : ι →₀ ℕ // f.support ⊆ s}) ≃ {f : ι →₀ ℕ // f.support ⊆ insert a s} :=
      { toFun := fun ⟨k, f⟩ ↦ ⟨Finsupp.single a k + f.1, fun i hi ↦ by
          rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
          · rw [Finset.eq_of_mem_singleton (Finsupp.support_single_subset h1)]
            exact Finset.mem_insert_self a s
          · exact Finset.mem_insert_of_mem (f.2 h2)⟩
        invFun := fun f ↦ (f.1 a, ⟨f.1.erase a, fun i hi ↦ by
          rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at hi; split_ifs at hi with hia
          · exact absurd rfl hi
          · exact Finset.mem_of_mem_insert_of_ne (f.2 (Finsupp.mem_support_iff.mpr hi)) hia⟩)
        left_inv := fun ⟨k, f⟩ ↦ Prod.ext
          (by simp [Finsupp.notMem_support_iff.mp fun h ↦ ha (f.2 h)])
          (Subtype.ext <| Finsupp.ext fun i ↦ by
            by_cases hia : i = a
            · subst hia; simp [Finsupp.notMem_support_iff.mp fun h ↦ ha (f.2 h)]
            · simp [hia])
        right_inv := fun f ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
          by_cases hia : i = a; · subst hia; simp
          · simp [hia] }
    rw [← e.hasSum_iff]; have hgeom := hasSum_geometric_of_lt_one (hw0 a) (hw1 a)
    simp_rw [Function.comp_def, show ∀ p : ℕ × {f : ι →₀ ℕ // f.support ⊆ s},
        (e p).1.prod (fun i k ↦ w i ^ k) = (w a ^ p.1) * (p.2.1.prod fun i k ↦ w i ^ k) by
      intro p; change (Finsupp.single a p.1 + p.2.1).prod (fun i m ↦ w i ^ m) = _
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]; simp]
    exact hgeom.mul ih (Summable.mul_of_nonneg hgeom.summable ih.summable
      (fun _ ↦ pow_nonneg (hw0 a) _) (fun _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _))

private lemma summable_and_tsum_finsupp_prod {ι : Type*} (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) {q : ℝ} (hq : q < 1) (hwq : ∀ i, w i ≤ q) (hw_sum : Summable w) :
    Summable (fun f : ι →₀ ℕ ↦ f.prod fun i k ↦ w i ^ k) ∧
      (∑' f : ι →₀ ℕ, f.prod fun i k ↦ w i ^ k) = ∏' i : ι, (1 - w i)⁻¹ := by
  classical
  have hw1 (i : ι) : w i < 1 := (hwq i).trans_lt hq; have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hinv_ge1 (i : ι) : 1 ≤ (1 - w i)⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr (hw1 i))).mpr (sub_le_self 1 (hw0 i))
  have hsub_le (i : ι) : (1 - w i)⁻¹ - 1 ≤ w i / (1 - q) := by
    have hwi1 : 0 < 1 - w i := sub_pos.mpr (hw1 i)
    rw [show (1 - w i)⁻¹ - 1 = w i / (1 - w i) by field_simp [hwi1.ne']; ring]
    exact div_le_div_of_nonneg_left (hw0 i) h1q (sub_le_sub_left (hwq i) 1)
  have hfin_bound (s : Finset ι) : ∏ i ∈ s, (1 - w i)⁻¹ ≤ Real.exp ((∑' i, w i) / (1 - q)) := by
    have hprod_exp : ∏ i ∈ s, (1 - w i)⁻¹ ≤ ∏ i ∈ s, Real.exp (w i / (1 - q)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (by linarith [hsub_le a, Real.add_one_le_exp (w a / (1 - q))]) ih
          (Finset.prod_nonneg fun i _ ↦ (zero_lt_one.trans_le (hinv_ge1 i)).le) (Real.exp_pos _).le
    refine hprod_exp.trans ((Real.exp_sum s _).symm.trans_le (Real.exp_le_exp.mpr ?_))
    rw [← Finset.sum_div, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hw_sum.sum_le_tsum s fun i _ ↦ hw0 i) (inv_nonneg.mpr h1q.le)
  have hfin_set_bound (T : Finset (ι →₀ ℕ)) :
      (∑ f ∈ T, f.prod (fun i k ↦ w i ^ k)) ≤ ∏ i ∈ T.biUnion Finsupp.support, (1 - w i)⁻¹ := by
    let s : Finset ι := T.biUnion Finsupp.support
    let embT : {f : ι →₀ ℕ // f ∈ T} ↪ {f : ι →₀ ℕ // f.support ⊆ s} :=
      ⟨fun f ↦ ⟨f.1, Finset.subset_biUnion_of_mem Finsupp.support f.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    rw [← Finset.sum_attach T (fun f ↦ f.prod (fun i k ↦ w i ^ k)),
      show (∑ x ∈ T.attach, (x : ι →₀ ℕ).prod fun i k ↦ w i ^ k) =
        ∑ f ∈ T.attach.map embT, f.1.prod fun i k ↦ w i ^ k by rw [Finset.sum_map]; rfl]
    have hhs := finsupp_geom_hasSum_of_finset w hw0 hw1 s
    exact hhs.tsum_eq ▸ hhs.summable.sum_le_tsum _ fun f _ ↦
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _
  have hsum_f : Summable (fun f : ι →₀ ℕ ↦ f.prod fun i k ↦ w i ^ k) :=
    summable_of_sum_le (c := Real.exp ((∑' i, w i) / (1 - q)))
      (fun f ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _)
      fun T ↦ (hfin_set_bound T).trans (hfin_bound _)
  have hlog_sum : Summable (fun i : ι ↦ Real.log (1 - w i)⁻¹) :=
    (hw_sum.div_const (1 - q)).of_nonneg_of_le (fun i ↦ Real.log_nonneg (hinv_ge1 i)) fun i ↦
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hinv_ge1 i))).trans (hsub_le i)
  have hmult : Multipliable (fun i : ι ↦ (1 - w i)⁻¹) :=
    Real.multipliable_of_summable_log (fun i ↦ zero_lt_one.trans_le (hinv_ge1 i)) hlog_sum
  refine ⟨hsum_f, le_antisymm ?_ ?_⟩
  · refine Real.tsum_le_of_sum_le (fun f ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _)
      fun T ↦ (hfin_set_bound T).trans ?_
    let s : Finset ι := T.biUnion Finsupp.support
    rw [← Real.rexp_tsum_eq_tprod (fun i ↦ zero_lt_one.trans_le (hinv_ge1 i)) hlog_sum,
      ← Real.exp_log (Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (hinv_ge1 i)),
      Real.log_prod (fun i _ ↦ (zero_lt_one.trans_le (hinv_ge1 i)).ne')]
    exact Real.exp_le_exp.mpr (hlog_sum.sum_le_tsum s fun i _ ↦ Real.log_nonneg (hinv_ge1 i))
  · refine le_of_tendsto' hmult.hasProd fun s ↦ ?_
    have hhs := finsupp_geom_hasSum_of_finset w hw0 hw1 s; rw [← hhs.tsum_eq]
    exact hhs.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _) (fun _ ↦ le_rfl) hsum_f

private lemma summable_ringWeight {P : ℕ+ × ℕ+ → Prop} {s : ℝ} (hs : 0 < s)
    (hP : ∀ rm, P rm → 1 < rmSq rm * s) : Summable (ringWeight P s) := by
  let α₀ : ℝ := ((⌊1 / s⌋₊ + 1 : ℕ) : ℝ) * s
  have hsum_p : Summable (fun p : Nat.Primes ↦ 1 / (p.val : ℝ) ^ α₀) :=
    (Real.summable_one_div_nat_rpow.mpr (one_lt_floor_inv_succ_mul hs)).comp_injective
      Subtype.val_injective
  have hsum_rm : Summable (fun rm : {rm : ℕ+ × ℕ+ // P rm} ↦ (2 : ℝ) ^ (-(rmSq rm.1 * s - α₀))) :=
    (((summable_two_pow_neg_rmSq hs).subtype P).mul_left ((2 : ℝ) ^ α₀)).congr fun _ ↦ by
      dsimp only [Function.comp_def]; rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  refine (hsum_rm.mul_of_nonneg hsum_p (fun _ ↦ by positivity) (fun _ ↦ by
    positivity)).of_nonneg_of_le (fun _ ↦ by dsimp only [ringWeight]; positivity) fun ⟨rm, p⟩ ↦ ?_
  dsimp only [ringWeight]; have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.2.two_le
  have hp0 : (0 : ℝ) < (p.val : ℝ) := by linarith
  set β : ℝ := rmSq rm.1 * s
  have hpow : (2 : ℝ) ^ (β - α₀) * (p.val : ℝ) ^ α₀ ≤ (p.val : ℝ) ^ β :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow zero_le_two hp2
      (sub_nonneg.mpr (rmSq_mul_ge_floor_inv_succ hs (hP rm.1 rm.2))))
      (Real.rpow_nonneg hp0.le _)).trans_eq (by rw [← Real.rpow_add hp0, sub_add_cancel])
  refine (one_div_le_one_div_of_le (by positivity) hpow).trans_eq ?_
  rw [rpow_neg_one_div zero_le_two, one_div_mul_one_div]

private lemma ringWeight_bounds {P : ℕ+ × ℕ+ → Prop} {s : ℝ}
    (hP : ∀ rm, P rm → 1 < rmSq rm * s) (x : {rm : ℕ+ × ℕ+ // P rm} × Nat.Primes) :
    0 ≤ ringWeight P s x ∧ ringWeight P s x ≤ 1 / 2 := by
  dsimp only [ringWeight]; have hp2 : (2 : ℝ) ≤ (x.2.val : ℝ) := by exact_mod_cast x.2.2.two_le
  have hpow : (2 : ℝ) ≤ (x.2.val : ℝ) ^ (rmSq x.1.1 * s) :=
    ((Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow zero_le_two hp2 zero_le_one)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (hP x.1.1 x.1.2).le)
  exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_two hpow⟩

/-- Summability and Euler product formula for the Dirichlet series over `SubRingClass P`. -/
lemma summable_subRingClass {P : ℕ+ × ℕ+ → Prop} {s : ℝ} (hs : 0 < s)
    (hP : ∀ rm, P rm → 1 < rmSq rm * s) :
    Summable (fun R : SubRingClass P ↦ (R.1.card : ℝ) ^ (-s)) ∧
      ∑' R : SubRingClass P, (R.1.card : ℝ) ^ (-s) =
        ∏' rm : {rm : ℕ+ × ℕ+ // P rm}, realZeta (rmSq rm.1 * s) := by
  have hw0 (x) : 0 ≤ ringWeight P s x := (ringWeight_bounds hP x).1
  have hwq (x) : ringWeight P s x ≤ 1 / 2 := (ringWeight_bounds hP x).2
  have hsw := summable_ringWeight hs hP
  obtain ⟨hsum_f, htsum_f⟩ := summable_and_tsum_finsupp_prod (ringWeight P s) hw0
    (by norm_num : (1 / 2 : ℝ) < 1) hwq hsw
  refine ⟨(subRingClassEquiv P).summable_iff.mp
    (hsum_f.congr fun f ↦ (card_subRingClassEquiv f s).symm), ?_⟩
  rw [← (subRingClassEquiv P).tsum_eq (fun R : SubRingClass P ↦ (R.1.card : ℝ) ^ (-s)),
    tsum_congr fun f ↦ card_subRingClassEquiv f s, htsum_f]
  have hlog : Summable fun x ↦ Real.log (1 - ringWeight P s x)⁻¹ :=
    (hsw.mul_left 2).of_nonneg_of_le
      (fun x ↦ Real.log_nonneg ((one_le_inv₀ (by linarith [hwq x])).mpr (sub_le_self 1 (hw0 x))))
      fun x ↦ by
        have hwx : 0 < 1 - ringWeight P s x := by linarith [hwq x]
        have hsub : (1 - ringWeight P s x)⁻¹ - 1 ≤ 2 * ringWeight P s x := by
          rw [show (1 - ringWeight P s x)⁻¹ - 1 = ringWeight P s x / (1 - ringWeight P s x) by
            field_simp [hwx.ne']; ring, div_le_iff₀ hwx]; nlinarith [hwq x, hw0 x]
        linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hwx)]
  have hpos (x) : 0 < (1 - ringWeight P s x)⁻¹ := inv_pos.mpr (by linarith [hwq x])
  have hrm_eq (rm : {rm : ℕ+ × ℕ+ // P rm}) : realZeta (rmSq rm.1 * s) =
      Real.exp (∑' p : Nat.Primes, Real.log (1 - ringWeight P s (rm, p))⁻¹) :=
    (realZeta_eq_euler_tprod (hP rm.1 rm.2)).trans
      (Real.rexp_tsum_eq_tprod (fun p ↦ hpos (rm, p)) (hlog.prod_factor rm)).symm
  rw [show (∏' rm : {rm : ℕ+ × ℕ+ // P rm}, realZeta (rmSq rm.1 * s)) =
      ∏' rm : {rm : ℕ+ × ℕ+ // P rm},
        Real.exp (∑' p : Nat.Primes, Real.log (1 - ringWeight P s (rm, p))⁻¹) from
    tprod_congr hrm_eq, ← Real.rexp_tsum_eq_tprod hpos hlog,
    hlog.tsum_prod (β := {rm : ℕ+ × ℕ+ // P rm}) (γ := Nat.Primes),
    ← Real.rexp_tsum_eq_tprod (fun _ ↦ Real.exp_pos _) (by simpa [Real.log_exp] using hlog.prod)]
  simp only [Real.log_exp]

/-- Predicate `2 < r * m ^ 2` isolating the tail beyond `(1, 1)` and `(2, 1)`. -/
abbrev PairGe3 : ℕ+ × ℕ+ → Prop := fun rm ↦ 2 < rm.1.val * rm.2.val ^ 2

/-- Equivalence characterization of `PairGe3`. -/
lemma pairGe3_iff (rm : ℕ+ × ℕ+) : PairGe3 rm ↔ 2 < rm.1.val * rm.2.val ^ 2 := Iff.rfl

/-- Predicate `4 ≤ r * m ^ 2` isolating the tail beyond `(3, 1)`. -/
abbrev PairGe4 : ℕ+ × ℕ+ → Prop := fun rm ↦ 4 ≤ rm.1.val * rm.2.val ^ 2

/-- Equivalence characterization of `PairGe4`. -/
lemma pairGe4_iff (rm : ℕ+ × ℕ+) : PairGe4 rm ↔ 4 ≤ rm.1.val * rm.2.val ^ 2 := Iff.rfl

/-- Relates the `s = 1` Dirichlet series over `SubRingClass PairGe3` to `semisimpleRingAlpha1`. -/
lemma tsum_subRingClass_ge3_one :
    (riemannZeta 2).re * ∑' R : SubRingClass PairGe3, (R.1.card : ℝ)⁻¹ = semisimpleRingAlpha1 := by
  have hsum3 := summable_subRingClass zero_lt_one (P := PairGe3) fun rm hgt2 ↦ by
    have := three_le_rmSq hgt2; linarith
  simp_rw [← Real.rpow_neg_one]; rw [hsum3.2]; simp only [mul_one]
  have hext := tprod_realZeta_extract (P := fun rm ↦ rm ≠ (1, 1)) (Q := PairGe3)
    zero_lt_one (2, 1) (by decide)
    (fun rm ↦ ⟨fun h ↦ ⟨fun h1 ↦ by simp [h1, PairGe3] at h,
        fun h2 ↦ by subst h2; simp [PairGe3] at h⟩,
      fun ⟨hne, hne2⟩ ↦ by
        have hgt1 := one_lt_rmSq_of_ne_one hne
        have h1r : 1 ≤ rm.1.val := rm.1.2; have h1m : 1 ≤ rm.2.val := rm.2.2
        by_contra hle2; dsimp only [PairGe3] at hle2
        have hprod : rm.1.val * rm.2.val ^ 2 = 2 := by omega
        have hm1 : rm.2.val = 1 := by
          by_contra hm_ne; have hm2 : 2 ≤ rm.2.val := by omega
          have : 4 ≤ rm.2.val ^ 2 := by nlinarith
          nlinarith
        exact hne2 (Prod.ext (PNat.eq (by change rm.1.val = 2; rw [hm1] at hprod; omega))
          (PNat.eq hm1))⟩)
    (fun rm hne ↦ by
      have : (2 : ℝ) ≤ rmSq rm := by
        dsimp only [rmSq]
        exact_mod_cast (by have := one_lt_rmSq_of_ne_one hne; omega : 2 ≤ rm.1.val * rm.2.val ^ 2)
      linarith)
  simp only [mul_one, show realZeta (rmSq (2, 1)) = (riemannZeta 2).re by
    dsimp only [realZeta, rmSq]; norm_num] at hext
  rw [show semisimpleRingAlpha1 = ∏' rm : {rm : ℕ+ × ℕ+ // rm ≠ (1, 1)}, realZeta (rmSq rm.1) from
    tprod_congr fun rm ↦ by dsimp only [realZeta, rmSq]; congr 2; push_cast; rfl, hext]

/-- Relates the `s = 1/2` Dirichlet series over `SubRingClass PairGe3` to
`semisimpleRingAlpha2`. -/
lemma tsum_subRingClass_ge3_half :
    (riemannZeta (1 / 2)).re * ∑' R : SubRingClass PairGe3, (R.1.card : ℝ) ^ (-(1 / 2 : ℝ)) =
      semisimpleRingAlpha2 := by
  have hsum3 := summable_subRingClass (by norm_num : (0 : ℝ) < 1 / 2)
      (P := PairGe3) fun rm hgt2 ↦ by have := three_le_rmSq hgt2; linarith
  rw [hsum3.2, semisimpleRingAlpha2]; congr 1
  exact tprod_congr fun rm ↦ by dsimp only [realZeta, rmSq]; congr 2; push_cast; ring

/-! #### Formula for `ζ(1/2)` and Dirichlet Hyperbola Estimate -/

private noncomputable def zetaTermComplex (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), ((x - (n + 1 : ℝ)) : ℂ) * (x : ℂ) ^ (-(s + 1))

private noncomputable def zetaAnalyticAux (s : ℂ) : ℂ := 1 - s * ∑' n : ℕ, zetaTermComplex n s

private lemma differentiableOn_zetaAnalyticAux :
    DifferentiableOn ℂ zetaAnalyticAux {s : ℂ | 1 / 4 < s.re} := by
  let U : Set ℂ := {s : ℂ | 1 / 4 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let u (n : ℕ) : ℝ := (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)
  have hu : Summable u := (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : (1 : ℝ) < 5 / 4)).comp_injective (add_left_injective 1)
  have hF_diff (n : ℕ) : DifferentiableOn ℂ (zetaTermComplex n) U := by
    intro s _; let f : ℂ → ℝ → ℂ := fun w x ↦ ((x - (n + 1 : ℝ)) : ℂ) * (x : ℂ) ^ (-(w + 1))
    let box := (Set.univ : Set ℂ) ×ˢ Set.uIcc (n + 1 : ℝ) (n + 2 : ℝ)
    have hx_pos : ∀ p ∈ box, 0 < p.2 := fun p hp ↦ by
      rw [Set.mem_prod, Set.uIcc_of_le (by linarith)] at hp
      exact lt_of_lt_of_le (by positivity) hp.2.1
    have hcont1 : ContinuousOn f.uncurry box := ContinuousOn.mul (by fun_prop)
      (ContinuousOn.cpow (by fun_prop) (by fun_prop)
        fun p hp ↦ Complex.ofReal_mem_slitPlane.mpr (hx_pos p hp))
    have hdiff2 : ∀ x ∈ Set.uIcc (n + 1 : ℝ) (n + 2 : ℝ),
        DifferentiableOn ℂ (fun w ↦ f w x) Set.univ := fun x hx w _ ↦
      ((differentiableAt_const _).mul (DifferentiableAt.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr
          (hx_pos (w, x) ⟨trivial, hx⟩).ne')))).differentiableWithinAt
    have hcont3 : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun y ↦ f y p.2) p.1) box := by
      refine ContinuousOn.congr ?_ fun p hp ↦
        (HasDerivAt.const_mul _ (((hasDerivAt_id p.1).add_const (1 : ℂ)).neg.const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (hx_pos p hp).ne')))).hasFDerivAt.fderiv
      exact (ContinuousLinearMap.smulRightL ℂ ℂ ℂ
        (ContinuousLinearMap.id ℂ ℂ)).continuous.comp_continuousOn
        (ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (ContinuousOn.mul
          (ContinuousOn.cpow (by fun_prop) (by fun_prop) fun p hp ↦
            Complex.ofReal_mem_slitPlane.mpr (hx_pos p hp))
          (ContinuousOn.clog (by fun_prop) fun p hp ↦
            Complex.ofReal_mem_slitPlane.mpr (hx_pos p hp))) continuousOn_const))
    exact (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      Filter.univ_mem hcont1 hdiff2 hcont3).differentiableAt.differentiableWithinAt
  have hF_le (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖zetaTermComplex n w‖ ≤ u n := by
    dsimp only [zetaTermComplex, u]; rw [intervalIntegral.integral_of_le (by linarith)]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.setIntegral_mono_on ?_
        (MeasureTheory.integrableOn_const (C := ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) (hs := by simp))
        measurableSet_Ioc fun x hx ↦ ?_).trans_eq ?_)
    · exact (ContinuousOn.norm (ContinuousOn.mul (by fun_prop) (ContinuousOn.cpow
        (by fun_prop) (by fun_prop) fun (y : ℝ) (hy : y ∈ Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) ↦
          Complex.ofReal_mem_slitPlane.mpr
            (lt_of_lt_of_le (by positivity) hy.1)))).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    · have hx_ge : (1 : ℝ) ≤ x := le_trans (by linarith : (1 : ℝ) ≤ n + 1) hx.1.le
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge
      rw [norm_mul, show ((x - (n + 1 : ℝ)) : ℂ) = ((x - ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1]),
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hexp : (-(w + 1)).re ≤ -(5 / 4 : ℝ) := by
        have : 1 / 4 < w.re := hw
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hpow2 : x ^ (-(5 / 4 : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hn_pos.le]; exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow hn_pos.le (by push_cast; linarith [hx.1]) (by norm_num))
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hx_pos.le _) (by linarith [hx.2])).trans
        ((Real.rpow_le_rpow_of_exponent_le hx_ge hexp).trans hpow2)
    · simp only [Nat.cast_add, Nat.cast_one, MeasureTheory.integral_const, MeasurableSet.univ,
        MeasureTheory.measureReal_restrict_apply, Set.subset_univ, inf_of_le_right,
        Real.volume_real_Ioc, add_sub_add_left_eq_sub, sub_nonneg, Nat.one_le_ofNat,
        sup_of_le_left, smul_eq_mul, one_div]; rw [Real.rpow_neg (by positivity)]; norm_num
  exact (differentiableOn_const 1).sub (differentiableOn_id.mul
    (Complex.differentiableOn_tsum_of_summable_norm hu hF_diff hU hF_le))

private lemma zetaTermComplex_ofReal (n : ℕ) (t : ℝ) :
    zetaTermComplex n (t : ℂ) = ((ZetaAsymptotics.term (n + 1) t : ℝ) : ℂ) := by
  dsimp only [zetaTermComplex, ZetaAsymptotics.term]; push_cast
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
    ← intervalIntegral.integral_ofReal (a := (n : ℝ) + 1) (b := (n : ℝ) + 2)
      (f := fun x : ℝ ↦ (x - ((n : ℝ) + 1)) / x ^ (t + 1))]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hx; have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_natCast, Complex.ofReal_cpow hx0.le, div_eq_mul_inv, ← Complex.cpow_neg]
  congr 2; push_cast; ring

private lemma summable_term_half : Summable (fun n : ℕ ↦ ZetaAsymptotics.term (n + 1) (1 / 2)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) (1 / 2))
    (fun n ↦ ?_) ((Real.summable_one_div_nat_rpow.mpr
      (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective (add_left_injective 1))
  dsimp only [ZetaAsymptotics.term]; push_cast; rw [intervalIntegral.integral_of_le (by linarith)]
  refine (MeasureTheory.setIntegral_mono_on ?_
    (MeasureTheory.integrableOn_const (C := ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) (hs := by simp))
    measurableSet_Ioc fun x hx ↦ ?_).trans_eq ?_
  · have h := (ZetaAsymptotics.term_welldef n.succ_pos (by norm_num : (0 : ℝ) < 1 / 2)).1
    push_cast at h; exact h
  · have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1.le
    have hden : ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ x ^ ((1 / 2 : ℝ) + 1) := by
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
      exact Real.rpow_le_rpow hn0.le (by push_cast; linarith [hx.1]) (by norm_num)
    rw [div_eq_mul_inv]
    exact ((mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg hx0.le _))
      (by linarith [hx.2])).trans (inv_anti₀ (by positivity) hden)).trans_eq
      (Real.rpow_neg hn0.le _).symm
  · simp only [Nat.cast_add, Nat.cast_one, MeasureTheory.integral_const, MeasurableSet.univ,
      MeasureTheory.measureReal_restrict_apply, Set.subset_univ, inf_of_le_right,
      Real.volume_real_Ioc, add_sub_cancel_left, zero_le_one, sup_of_le_left, smul_eq_mul,
      one_mul, one_div, Function.comp_apply]; rw [Real.rpow_neg (by positivity)]

private lemma isPreconnected_halfPlane_sub_one : IsPreconnected ({s : ℂ | 1 / 4 < s.re} \ {1}) := by
  let U : Set ℂ := {s : ℂ | 1 / 4 < s.re} \ {1}
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; norm_num, by norm_num⟩
  refine (IsPathConnected.isConnected ⟨(2 : ℂ), h2U, fun z hz ↦ ?_⟩).isPreconnected
  have hjoin (a b : ℂ) (ha : a ∈ U) (hb : b ∈ U)
      (hne : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 → u • a + v • b ≠ 1) : JoinedIn U a b :=
    JoinedIn.of_segment_subset fun w ⟨u, v, hu, hv, huv, hw⟩ ↦ by
      subst hw; refine ⟨?_, fun h1 ↦ hne u v hu hv huv (Set.mem_singleton_iff.mp h1)⟩
      change 1 / 4 < (u • a + v • b).re; simp only [Complex.real_smul, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hu with rfl | hu0
      · have hv1 : v = 1 := by linarith
        subst hv1; simpa using hb.1
      · have := mul_lt_mul_of_pos_left ha.1 hu0
        have := mul_le_mul_of_nonneg_left hb.1.le hv; linarith
  by_cases him : z.im = 0
  · let w₀ : ℂ := z + Complex.I
    have hw₀ : w₀ ∈ U := ⟨by simpa [w₀] using hz.1, fun h ↦ by
      have := congrArg Complex.im h; simp [w₀, him] at this⟩
    refine (hjoin 2 w₀ h2U hw₀ fun u v _ _ huv h1 ↦ ?_).trans
      (hjoin w₀ z hw₀ hz fun u v _ _ huv h1 ↦ hz.2 ?_)
    · have him1 := congrArg Complex.im h1
      simp only [w₀, Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.I_im, him, Complex.one_im,
        Complex.im_ofNat] at him1
      have hv0 : v = 0 := by linarith
      have hu1 : u = 1 := by linarith
      subst hv0 hu1; simp at h1
    · have hre1 := congrArg Complex.re h1
      simp only [w₀, Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.I_re, add_zero, Complex.one_re] at hre1
      have : (u + v) * z.re = 1 := by linarith
      rw [huv, one_mul] at this; exact Complex.ext (by simp [this]) (by simp [him])
  · exact hjoin 2 z h2U hz fun u v _ _ huv h1 ↦ by
      have him1 := congrArg Complex.im h1
      simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.one_im, Complex.im_ofNat] at him1
      have hv0 : v = 0 := (mul_eq_zero.mp (by simpa using him1)).resolve_right him
      have hu1 : u = 1 := by linarith
      subst hv0 hu1; simp at h1

private lemma riemannZeta_half_re_eq :
    (riemannZeta (1 / 2)).re = -1 - (1 / 2) * ∑' n : ℕ, ZetaAsymptotics.term (n + 1) (1 / 2) := by
  let U : Set ℂ := {s : ℂ | 1 / 4 < s.re} \ {1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).sdiff
    isClosed_singleton
  have h1 : AnalyticOnNhd ℂ zetaAnalyticAux U :=
    (differentiableOn_zetaAnalyticAux.mono Set.sdiff_subset).analyticOnNhd hU_open
  have h2 : AnalyticOnNhd ℂ (fun s : ℂ ↦ riemannZeta s - (s - 1)⁻¹) U :=
    (DifferentiableOn.sub (fun (s : ℂ) (hs : s ∈ U) ↦
        (differentiableAt_riemannZeta hs.2).differentiableWithinAt)
      ((differentiableOn_id.sub (differentiableOn_const (1 : ℂ))).inv
        fun (s : ℂ) (hs : s ∈ U) ↦ sub_ne_zero.mpr hs.2)).analyticOnNhd hU_open
  have hfreq : ∃ᶠ s in 𝓝[≠] (2 : ℂ), zetaAnalyticAux s = riemannZeta s - (s - 1)⁻¹ := by
    rw [frequently_iff]; intro V hV; obtain ⟨W, hW_open, h2W, hWV⟩ := mem_nhdsWithin.mp hV
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hW_open 2 h2W
    let t : ℝ := 2 + min (δ / 2) (1 / 2)
    have hmin := lt_min (half_pos hδ0) (by norm_num : (0 : ℝ) < 1 / 2)
    have ht_gt : 1 < t := by dsimp only [t]; linarith
    refine ⟨(t : ℂ), hWV ⟨hball ?_, fun h ↦ by
      have := Complex.ofReal_inj.mp h; dsimp only [t] at this; linarith⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq,
        show ((t : ℂ) - 2) = ((min (δ / 2) (1 / 2) : ℝ) : ℂ) by dsimp only [t]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hmin.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ0)
    · have hcast := congrArg Complex.ofReal (ZetaAsymptotics.zeta_limit_aux1 ht_gt)
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
        Complex.ofReal_mul] at hcast
      rw [show ((ZetaAsymptotics.termTSum t : ℝ) : ℂ) = ∑' n : ℕ, zetaTermComplex n t by
            dsimp only [ZetaAsymptotics.termTSum]; rw [Complex.ofReal_tsum]
            exact tsum_congr fun n ↦ (zetaTermComplex_ofReal n t).symm,
          show ((∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ t : ℝ) : ℂ) = riemannZeta (t : ℂ) by
            rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using ht_gt), Complex.ofReal_tsum]
            exact tsum_congr fun n ↦ by
              rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
              push_cast; rfl, one_div] at hcast; exact hcast.symm
  have hre := congrArg Complex.re (h1.eqOn_of_preconnected_of_frequently_eq h2
    isPreconnected_halfPlane_sub_one (z₀ := 2) ⟨by simp; norm_num, by norm_num⟩ hfreq
    (x := 1 / 2) ⟨by simp; norm_num, by norm_num⟩)
  dsimp only [zetaAnalyticAux] at hre
  rw [show ((1 / 2 : ℂ) - 1)⁻¹ = (-2 : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at hre
  have hsum_half : Summable (fun n : ℕ ↦ zetaTermComplex n ((1 / 2 : ℝ) : ℂ)) := by
    simp_rw [zetaTermComplex_ofReal]; exact Complex.summable_ofReal.mpr summable_term_half
  have h12 : (((1 / 2 : ℝ) : ℂ) * ∑' n : ℕ, zetaTermComplex n ((1 / 2 : ℝ) : ℂ)).re =
      (1 / 2 : ℝ) * ∑' n : ℕ, ZetaAsymptotics.term (n + 1) (1 / 2) := by
    rw [Complex.re_ofReal_mul, Complex.re_tsum hsum_half]
    exact congrArg _ (tsum_congr fun n ↦ by rw [zetaTermComplex_ofReal, Complex.ofReal_re])
  have hre' : (1 : ℝ) - (((1 / 2 : ℝ) : ℂ) * ∑' n : ℕ, zetaTermComplex n ((1 / 2 : ℝ) : ℂ)).re =
      (riemannZeta ((1 / 2 : ℝ) : ℂ)).re - (-2 : ℝ) := by
    simpa only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.re_ofNat] using hre
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]; linarith

private lemma term_half_le_two_sub_inv_sqrt {m : ℕ} (hm : 0 < m) :
    ZetaAsymptotics.term m (1 / 2) ≤ 2 * ((Real.sqrt m)⁻¹ - (Real.sqrt (m + 1))⁻¹) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h0 : (0 : ℝ) ∉ Set.uIcc (m : ℝ) (m + 1) := by
    rw [Set.uIcc_of_le (by linarith)]; exact fun h ↦ absurd h.1 (not_le.mpr hm0)
  dsimp only [ZetaAsymptotics.term]; refine (intervalIntegral.integral_mono_on (by linarith) ?_
    (intervalIntegral.intervalIntegrable_rpow (r := -(3 / 2 : ℝ)) (Or.inr h0))
    fun x hx ↦ ?_).trans_eq ?_
  · exact (ContinuousOn.div (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦
      Or.inl (by rw [Set.uIcc_of_le (by linarith)] at hx; exact (hm0.trans_le hx.1).ne'))
      fun x hx ↦ by rw [Set.uIcc_of_le (by linarith)] at hx
                    exact (Real.rpow_pos_of_pos (hm0.trans_le hx.1) _).ne').intervalIntegrable
  · have hx0 : 0 < x := hm0.trans_le hx.1
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.rpow_neg hx0.le, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg hx0.le _)) (by linarith [hx.2])
  · rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩), show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hm0.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow]; ring

private lemma sum_inv_sqrt_asymptotic (U : ℕ) (hU : 1 ≤ U) :
    |(∑ a ∈ Finset.Icc 1 U, (a : ℝ) ^ (-(1 / 2 : ℝ))) -
        (2 * Real.sqrt (U + 1) + (riemannZeta (1 / 2)).re)| ≤ 2 / Real.sqrt (U + 1) := by
  have hterm_id (n : ℕ) (hn : 0 < n) : ZetaAsymptotics.term n (1 / 2) =
      4 * (Real.sqrt (n + 1) - Real.sqrt n) - 2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hv : ∀ x ∈ Set.uIcc (n : ℝ) (n + 1), 0 < x := fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx; exact hn0.trans_le hx.1
    have h0 : (0 : ℝ) ∉ Set.uIcc (n : ℝ) (n + 1) := (lt_irrefl _ <| hv _ ·)
    have hid (y : ℝ) (hy : 0 < y) : 2 * y * (Real.sqrt y)⁻¹ = 2 * Real.sqrt y := by
      calc 2 * y * (Real.sqrt y)⁻¹
          = 2 * (Real.sqrt y * Real.sqrt y) * (Real.sqrt y)⁻¹ := by rw [Real.mul_self_sqrt hy.le]
        _ = 2 * Real.sqrt y := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hy).ne', mul_one]
    calc ZetaAsymptotics.term n (1 / 2)
        = ∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), (x ^ (-(1 / 2 : ℝ)) - n * x ^ (-(3 / 2 : ℝ))) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_; have hx0 := hv x hx
          have h1 : x ^ ((1 / 2 : ℝ) + 1) = x * x ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_add_one hx0.ne', mul_comm]
          rw [sub_div, h1, div_mul_cancel_left₀ hx0.ne',
            show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, div_eq_mul_inv, div_eq_mul_inv,
            one_mul, Real.rpow_neg hx0.le, Real.rpow_neg hx0.le, ← one_div, ← one_div, ← h1]
      _ = (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), x ^ (-(1 / 2 : ℝ))) -
            n * (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), x ^ (-(3 / 2 : ℝ))) := by
          rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul] <;>
          [skip; apply IntervalIntegrable.const_mul] <;>
          exact intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
      _ = 4 * (Real.sqrt (n + 1) - Real.sqrt n) - 2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩), integral_rpow (Or.inr ⟨by norm_num, h0⟩),
            show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
            show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
            ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.rpow_neg hn0.le,
            Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            show (Real.sqrt (n + 1 : ℝ) - Real.sqrt (n : ℝ)) / (1 / 2 : ℝ) -
              (n : ℝ) * (((Real.sqrt (n + 1 : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) / -(1 / 2 : ℝ)) =
              2 * Real.sqrt (n + 1 : ℝ) - 2 * Real.sqrt (n : ℝ) +
              2 * ((n : ℝ) + 1) * (Real.sqrt (n + 1 : ℝ))⁻¹ -
              2 * (Real.sqrt (n + 1 : ℝ))⁻¹ - 2 * (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ by ring,
            hid (n + 1) (by positivity), hid n hn0]; ring
  have hsum_N (N : ℕ) (hN : 1 ≤ N) : ZetaAsymptotics.termSum (1 / 2) N =
      4 * Real.sqrt (N + 1) - 2 - 2 * (∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-(1 / 2 : ℝ))) -
        2 * ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    induction N, hN using Nat.le_induction with
    | base =>
      dsimp only [ZetaAsymptotics.termSum]; rw [Finset.range_one, Finset.sum_singleton,
        hterm_id 1 Nat.one_pos, Finset.Icc_self, Finset.sum_singleton]
      push_cast; simp only [Real.sqrt_one, Real.one_rpow]; ring
    | succ k hk ih =>
      dsimp only [ZetaAsymptotics.termSum] at ih ⊢
      rw [Finset.sum_range_succ, ih, hterm_id (k + 1) (by omega),
        Finset.sum_Icc_succ_top (by omega)]; push_cast; ring
  have hzeta := riemannZeta_half_re_eq; rw [← summable_term_half.sum_add_tsum_nat_add U] at hzeta
  have hU_ident : (∑ a ∈ Finset.Icc 1 U, (a : ℝ) ^ (-(1 / 2 : ℝ))) -
        (2 * Real.sqrt (U + 1) + (riemannZeta (1 / 2)).re) =
      (1 / 2) * (∑' n : ℕ, ZetaAsymptotics.term (n + U + 1) (1 / 2)) -
        ((U + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have h1 := hsum_N U hU; dsimp only [ZetaAsymptotics.termSum] at h1; linarith
  have hsum_shift : Summable (fun n : ℕ ↦ ZetaAsymptotics.term (n + U + 1) (1 / 2)) :=
    (summable_term_half.comp_injective (add_left_injective U)).congr fun _ ↦ by simp [Nat.add_assoc]
  have htail_nonneg : 0 ≤ ∑' n : ℕ, ZetaAsymptotics.term (n + U + 1) (1 / 2) :=
    tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg (n + U + 1) (1 / 2)
  have htail_le : ∑' n : ℕ, ZetaAsymptotics.term (n + U + 1) (1 / 2) ≤ 2 / Real.sqrt (U + 1) := by
    refine le_of_tendsto' hsum_shift.hasSum.tendsto_sum_nat fun K ↦ ?_
    calc ∑ n ∈ Finset.range K, ZetaAsymptotics.term (n + U + 1) (1 / 2)
        ≤ ∑ n ∈ Finset.range K, (2 * (Real.sqrt ((n : ℝ) + (U : ℝ) + 1))⁻¹ -
            2 * (Real.sqrt (((n + 1 : ℕ) : ℝ) + (U : ℝ) + 1))⁻¹) :=
          Finset.sum_le_sum fun n _ ↦ by
            have hle := term_half_le_two_sub_inv_sqrt (by omega : 0 < n + U + 1)
            rw [show Real.sqrt ((n + U + 1 : ℕ) : ℝ) = Real.sqrt ((n : ℝ) + (U : ℝ) + 1) by
                  congr 1; push_cast; ring, show Real.sqrt (((n + U + 1 : ℕ) : ℝ) + 1) =
                  Real.sqrt (((n + 1 : ℕ) : ℝ) + (U : ℝ) + 1) by
                  congr 1; push_cast; ring] at hle; linarith
      _ = 2 * (Real.sqrt ((0 : ℕ) + (U : ℝ) + 1))⁻¹ - 2 * (Real.sqrt ((K : ℝ) + (U : ℝ) + 1))⁻¹ :=
          Finset.sum_range_sub' (fun k : ℕ ↦ 2 * (Real.sqrt ((k : ℝ) + (U : ℝ) + 1))⁻¹) K
      _ ≤ 2 / Real.sqrt (U + 1) := by
          have : 0 ≤ 2 * (Real.sqrt ((K : ℝ) + (U : ℝ) + 1))⁻¹ := by positivity
          rw [Nat.cast_zero, zero_add, div_eq_mul_inv]; linarith
  have hsqrt_inv : ((U + 1 : ℝ) ^ (-(1 / 2 : ℝ))) = 1 / Real.sqrt (U + 1) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  have hpos_sq : 0 < Real.sqrt (U + 1) := Real.sqrt_pos.mpr (by positivity)
  have h1_le : 1 / Real.sqrt (U + 1) ≤ 2 / Real.sqrt (U + 1) :=
    div_le_div_of_nonneg_right (by norm_num) hpos_sq.le
  have h0_le : 0 ≤ 1 / Real.sqrt (U + 1) := by positivity
  rw [hU_ident, hsqrt_inv, abs_le]; constructor <;> linarith

/-- Count of positive integer pairs `(a, b)` satisfying `a * b ^ 2 ≤ y`. -/
noncomputable def hyperbolaCount (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc 1 ⌊y⌋₊).filter fun ab ↦ ((ab.1 * ab.2 ^ 2 : ℕ) : ℝ) ≤ y).card

/-- Unfolding characterization of `hyperbolaCount`. -/
theorem hyperbolaCount_def (y : ℝ) :
    hyperbolaCount y =
      ((Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc 1 ⌊y⌋₊).filter
        fun ab ↦ ((ab.1 * ab.2 ^ 2 : ℕ) : ℝ) ≤ y).card := by
  unfold hyperbolaCount; rfl

private lemma abs_sum_floor_sub_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    |(∑ i ∈ s, (⌊f i⌋₊ : ℝ)) - ∑ i ∈ s, f i| ≤ s.card := by
  rw [← Finset.sum_sub_distrib, abs_of_nonpos
    (Finset.sum_nonpos fun i hi ↦ sub_nonpos.mpr (Nat.floor_le (hf i hi))),
    ← Finset.sum_neg_distrib]
  exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
    linarith [Nat.lt_floor_add_one (f i)]).trans (by simp)

/-- Rewrites `∑ n ∈ range (K + 1), f n` as `∑ k ∈ Icc 1 K, f k` when `f 0 = 0`. -/
lemma sum_range_succ_eq_sum_Icc (K : ℕ) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    (∑ n ∈ Finset.range (K + 1), f n) = ∑ k ∈ Finset.Icc 1 K, f k := by
  induction K with
  | zero => simp [hf0]
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

private lemma floor_cbrt_le_floor_div_sq {y : ℝ} (hy0 : 0 ≤ y) {b : ℕ}
    (hb : b ∈ Finset.Icc 1 ⌊y ^ (1 / 3 : ℝ)⌋₊) : ⌊y ^ (1 / 3 : ℝ)⌋₊ ≤ ⌊y / (b : ℝ) ^ 2⌋₊ := by
  rw [Finset.mem_Icc] at hb; have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb.1
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
  set U := ⌊y ^ (1 / 3 : ℝ)⌋₊; have hbU : (b : ℝ) ≤ (U : ℝ) := by exact_mod_cast hb.2
  have hb_sq : (b : ℝ) ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ hb_pos.le hbU 2
  exact (by nlinarith [show (0 : ℝ) ≤ U from Nat.cast_nonneg U] :
    (U : ℝ) * (b : ℝ) ^ 2 ≤ (U : ℝ) ^ 3).trans
    ((pow_le_pow_left₀ (Nat.cast_nonneg U) (Nat.floor_le (by positivity)) 3).trans_eq
      (cube_rpow_third hy0))

private lemma hyperbolaCount_eq {y : ℝ} (hy : 1 ≤ y) :
    hyperbolaCount y = (∑ a ∈ Finset.Icc 1 ⌊y ^ (1 / 3 : ℝ)⌋₊, ⌊Real.sqrt (y / (a : ℝ))⌋₊) +
      (∑ b ∈ Finset.Icc 1 ⌊y ^ (1 / 3 : ℝ)⌋₊, ⌊y / (b : ℝ) ^ 2⌋₊) - ⌊y ^ (1 / 3 : ℝ)⌋₊ ^ 2 := by
  classical
  set B := ⌊y⌋₊; set U := ⌊y ^ (1 / 3 : ℝ)⌋₊; have hy0 : 0 ≤ y := zero_le_one.trans hy
  set S := (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun ab ↦ ((ab.1 * ab.2 ^ 2 : ℕ) : ℝ) ≤ y
  have hS_split : S.card = (S.filter fun ab ↦ ab.1 ≤ U).card +
      (S.filter fun ab ↦ ¬ ab.1 ≤ U).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : x.1 ≤ U <;> simp [h]
  rw [hyperbolaCount, hS_split]
  have hS1 : (S.filter fun ab ↦ ab.1 ≤ U).card =
      ∑ a ∈ Finset.Icc 1 U, ⌊Real.sqrt (y / (a : ℝ))⌋₊ := by
    have hbij : (S.filter fun ab ↦ ab.1 ≤ U).card =
        ((Finset.Icc 1 U).sigma fun a ↦ Finset.Icc 1 ⌊Real.sqrt (y / (a : ℝ))⌋₊).card := by
      refine Finset.card_bij (fun ab _ ↦ (⟨ab.1, ab.2⟩ : Σ _ : ℕ, ℕ)) ?_
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)) ?_
      · intro ab hab; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
        simp only [Finset.mem_sigma, Finset.mem_Icc]; refine ⟨⟨hab.1.1.1.1, hab.2⟩, hab.1.1.2.1, ?_⟩
        rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (Nat.cast_nonneg _) (by positivity),
          le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by simpa [mul_comm] using hab.1.2 : ((ab.2 ^ 2 * ab.1 : ℕ) : ℝ) ≤ y)
      · rintro ⟨a, b⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        have hba : ((a * b ^ 2 : ℕ) : ℝ) ≤ y := by
          have hb_le := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hp.2.2
          rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity),
            le_div_iff₀ (Nat.cast_pos.mpr (by omega))] at hb_le; push_cast at hb_le ⊢; linarith
        refine ⟨(a, b), ?_, rfl⟩; simp only [S, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc]
        exact ⟨⟨⟨⟨hp.1.1, (by nlinarith [Nat.one_le_pow 2 b hp.2.1] : a ≤ a * b ^ 2).trans
            (Nat.le_floor hba)⟩,
          ⟨hp.2.1, (by nlinarith [hp.1.1, hp.2.1] : b ≤ a * b ^ 2).trans (Nat.le_floor hba)⟩⟩,
          hba⟩, hp.1.2⟩
    rw [hbij, Finset.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Nat.card_Icc]
  have hS2 : (S.filter fun ab ↦ ¬ ab.1 ≤ U).card =
      (∑ b ∈ Finset.Icc 1 U, ⌊y / (b : ℝ) ^ 2⌋₊) - U ^ 2 := by
    have hbij : (S.filter fun ab ↦ ¬ ab.1 ≤ U).card =
        ((Finset.Icc 1 U).sigma fun b ↦ Finset.Ioc U ⌊y / (b : ℝ) ^ 2⌋₊).card := by
      refine Finset.card_bij (fun ab _ ↦ (⟨ab.2, ab.1⟩ : Σ _ : ℕ, ℕ)) ?_
        (fun _ _ _ _ h ↦ Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2) (congrArg Sigma.fst h)) ?_
      · intro ab hab; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          not_le] at hab; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        have hbU : ab.2 ≤ U := by
          by_contra hgtU
          have ha_ge : (U : ℝ) + 1 ≤ (ab.1 : ℝ) := by exact_mod_cast (by omega : U + 1 ≤ ab.1)
          have hb_ge : (U : ℝ) + 1 ≤ (ab.2 : ℝ) := by exact_mod_cast (by omega : U + 1 ≤ ab.2)
          have hb_sq : ((U : ℝ) + 1) ^ 2 ≤ (ab.2 : ℝ) ^ 2 := by nlinarith
          have hy_lt3 : y < ((U : ℝ) + 1) ^ 3 := (cube_rpow_third hy0) ▸
            pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by norm_num)
          have hprod_ge : ((U : ℝ) + 1) ^ 3 ≤ ((ab.1 * ab.2 ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
          linarith [hab.1.2]
        have hb_pos : (0 : ℝ) < (ab.2 : ℝ) := Nat.cast_pos.mpr hab.1.1.2.1
        refine ⟨⟨hab.1.1.2.1, hbU⟩, hab.2, ?_⟩
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]; exact_mod_cast hab.1.2
      · rintro ⟨b, a⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hp
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hp.1.1
        have hab_le : ((a * b ^ 2 : ℕ) : ℝ) ≤ y := by
          have ha_le := (Nat.le_floor_iff (by positivity)).mp hp.2.2
          rw [le_div_iff₀ (by positivity)] at ha_le; push_cast at ha_le ⊢; exact ha_le
        refine ⟨(a, b), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_le]
        exact ⟨⟨⟨⟨by omega, (by nlinarith [Nat.one_le_pow 2 b hp.1.1] : a ≤ a * b ^ 2).trans
            (Nat.le_floor hab_le)⟩,
          ⟨hp.1.1, (by nlinarith [hp.2.1] : b ≤ a * b ^ 2).trans (Nat.le_floor hab_le)⟩⟩,
          hab_le⟩, hp.2.1⟩
    rw [hbij, Finset.card_sigma,
      show (∑ b ∈ Finset.Icc 1 U, (Finset.Ioc U ⌊y / (b : ℝ) ^ 2⌋₊).card) =
        ∑ b ∈ Finset.Icc 1 U, (⌊y / (b : ℝ) ^ 2⌋₊ - U) from
        Finset.sum_congr rfl fun _ _ ↦ Nat.card_Ioc U _,
      Finset.sum_tsub_distrib (Finset.Icc 1 U) fun _ hb ↦ floor_cbrt_le_floor_div_sq hy0 hb]
    simp [Finset.sum_const, Nat.card_Icc, sq]; congr 1; simp [U]
  have hsum_ge : U ^ 2 ≤ ∑ b ∈ Finset.Icc 1 U, ⌊y / (b : ℝ) ^ 2⌋₊ :=
    (by simp [Nat.card_Icc, sq] : U ^ 2 = ∑ _ ∈ Finset.Icc 1 U, U).trans_le
      (Finset.sum_le_sum fun _ hb ↦ floor_cbrt_le_floor_div_sq hy0 hb)
  rw [hS1, hS2]; omega

private lemma sum_range_inv_prod_sub (c : ℝ) (hc : 0 < c) (K : ℕ) :
    (∑ n ∈ Finset.range K, 1 / (((n : ℝ) + c) * ((n : ℝ) + c + 1))) = 1 / c - 1 / ((K : ℝ) + c)
      := by
  have hterm : ∀ n ∈ Finset.range K, 1 / (((n : ℝ) + c) * ((n : ℝ) + c + 1)) =
      1 / ((n : ℝ) + c) - 1 / (((n + 1 : ℕ) : ℝ) + c) := fun n _ ↦ by
    push_cast; field_simp [(by positivity : 0 < (n : ℝ) + c).ne',
      (by positivity : 0 < (n : ℝ) + c + 1).ne']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + c)) K]; simp

private lemma sum_inv_sq_asymptotic (U : ℕ) (hU : 1 ≤ U) :
    |((riemannZeta 2).re - 1 / ((U : ℝ) + 1)) -
        ∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / (b : ℝ) ^ 2| ≤ 1 / ((U : ℝ) * ((U : ℝ) + 1)) := by
  have hsum2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)
  rw [show (riemannZeta 2).re = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℝ) by
    simpa [realZeta] using realZeta_eq_tsum (by norm_num : (1 : ℝ) < 2),
    ← hsum2.sum_add_tsum_nat_add (U + 1),
    show ∑ n ∈ Finset.range (U + 1), (1 : ℝ) / (n : ℝ) ^ (2 : ℝ) =
      ∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / (b : ℝ) ^ 2 by
      rw [sum_range_succ_eq_sum_Icc U _ (by simp)]
      exact Finset.sum_congr rfl fun _ _ ↦ by norm_num,
    show (∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / (b : ℝ) ^ 2) +
      (∑' i : ℕ, (1 : ℝ) / ((i + (U + 1) : ℕ) : ℝ) ^ (2 : ℝ)) - 1 / ((U : ℝ) + 1) -
      ∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / (b : ℝ) ^ 2 =
      (∑' i : ℕ, (1 : ℝ) / ((i + (U + 1) : ℕ) : ℝ) ^ (2 : ℝ)) - 1 / ((U : ℝ) + 1) by ring,
    show (∑' i : ℕ, (1 : ℝ) / ((i + (U + 1) : ℕ) : ℝ) ^ (2 : ℝ)) =
      ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + (U : ℝ) + 1) ^ 2 from
      tsum_congr fun n ↦ by push_cast; norm_num; ring_nf]
  set T := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + (U : ℝ) + 1) ^ 2
  have hsumT : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (U : ℝ) + 1) ^ 2) :=
    (hsum2.comp_injective (add_left_injective (U + 1))).congr fun _ ↦ by norm_num; ring_nf
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have hT_le : T ≤ 1 / (U : ℝ) := le_of_tendsto' hsumT.hasSum.tendsto_sum_nat fun K ↦
    (Finset.sum_le_sum fun n _ ↦ one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans
      ((sum_range_inv_prod_sub (U : ℝ) hU_pos K).trans_le (sub_le_self _ (by positivity)))
  have hT_ge : 1 / ((U : ℝ) + 1) ≤ T := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hK_pos : 0 < (K : ℝ) := lt_trans (by positivity) hK
    have hK_mul : 1 < ε * (K : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hK
    have hK_inv : 1 / ((K : ℝ) + (U : ℝ) + 1) < ε := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hpart : 1 / ((U : ℝ) + 1) - 1 / ((K : ℝ) + (U : ℝ) + 1) ≤ T := by
      rw [add_assoc (K : ℝ) (U : ℝ) 1]
      exact (sum_range_inv_prod_sub ((U : ℝ) + 1) (by positivity) K).symm.trans_le
        ((Finset.sum_le_sum fun n _ ↦ one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans
          (hsumT.sum_le_tsum _ fun _ _ ↦ by positivity))
    linarith
  have hdiffU : 1 / (U : ℝ) - 1 / ((U : ℝ) + 1) = 1 / ((U : ℝ) * ((U : ℝ) + 1)) := by
    field_simp [hU_pos.ne', (by positivity : (0 : ℝ) < (U : ℝ) + 1).ne']; ring
  rw [abs_le]; constructor <;> linarith

private lemma cube_hyperbola_balance {t v : ℝ} (ht : 1 ≤ t) (htv : t < v) (hvt : v ≤ t + 1) :
    |2 * t ^ (3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) - t ^ 3 / v - (v - 1) ^ 2| ≤ 4 * t := by
  have ht0 : 0 < t := by linarith
  have hv0 : 0 < v := by linarith
  set st := Real.sqrt t; set sv := Real.sqrt v; have hst1 : 1 ≤ st := Real.one_le_sqrt.mpr ht
  have hst_sq : st ^ 2 = t := Real.sq_sqrt ht0.le; have hsv_sq : sv ^ 2 = v := Real.sq_sqrt hv0.le
  have hst_le_sv : st ≤ sv := Real.sqrt_le_sqrt htv.le; have ht32 : t ^ (3 / 2 : ℝ) = t * st := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hv12 : v ^ (1 / 2 : ℝ) = sv := (Real.sqrt_eq_rpow v).symm
  have hsv_sub : sv - st ≤ 1 / (2 * st) := by
    have hdiff : sv ^ 2 - st ^ 2 = (sv - st) * (sv + st) := by ring
    rw [hsv_sq, hst_sq] at hdiff; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hterm1_lo : 2 * t ^ 2 ≤ 2 * t ^ (3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) := by
    rw [ht32, hv12]; nlinarith [mul_le_mul_of_nonneg_left hst_le_sv (show 0 ≤ st by positivity)]
  have hterm1_hi : 2 * t ^ (3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) ≤ 2 * t ^ 2 + t := by
    rw [ht32, hv12]; have hst_pos : 0 < st := Real.sqrt_pos.mpr ht0
    have hmul : st * (sv - st) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hsv_sub hst_pos.le).trans_eq (by field_simp [hst_pos.ne'])
    nlinarith
  have hterm2_hi : t ^ 3 / v ≤ t ^ 2 := (div_le_iff₀ hv0).mpr (by nlinarith)
  have hterm2_lo : t ^ 2 - t ≤ t ^ 3 / v := (le_div_iff₀ hv0).mpr (by nlinarith)
  rw [abs_le]; constructor <;> nlinarith

/-- Dirichlet hyperbola asymptotic for `#{(a, b) ∈ ℕ+ × ℕ+ : a * b ^ 2 ≤ y}`. -/
lemma hyperbolaCount_asymptotic {y : ℝ} (hy : 1 ≤ y) :
    |(hyperbolaCount y : ℝ) - (riemannZeta 2).re * y - (riemannZeta (1 / 2)).re * y ^ (1 / 2 : ℝ)| ≤
      12 * y ^ (1 / 3 : ℝ) := by
  set U := ⌊y ^ (1 / 3 : ℝ)⌋₊; set t := y ^ (1 / 3 : ℝ); set v := (U : ℝ) + 1
  have hy0 : 0 ≤ y := zero_le_one.trans hy; have ht1 : 1 ≤ t := Real.one_le_rpow hy (by norm_num)
  have hU1 : 1 ≤ U := (Nat.le_floor_iff (Real.rpow_nonneg hy0 _)).mpr (by simpa [t] using ht1)
  have hU_le : (U : ℝ) ≤ t := Nat.floor_le (Real.rpow_nonneg hy0 _)
  have htv : t < v := Nat.lt_floor_add_one _; have hvt : v ≤ t + 1 := by dsimp only [v]; linarith
  have ht_cube : t ^ 3 = y := cube_rpow_third hy0
  have ht32 : t ^ (3 / 2 : ℝ) = y ^ (1 / 2 : ℝ) := by
    dsimp only [t]; rw [← Real.rpow_mul hy0]; norm_num
  rw [hyperbolaCount_eq hy]
  have hU2_le : U ^ 2 ≤ (∑ a ∈ Finset.Icc 1 U, ⌊Real.sqrt (y / (a : ℝ))⌋₊) +
      ∑ b ∈ Finset.Icc 1 U, ⌊y / (b : ℝ) ^ 2⌋₊ :=
    ((by simp [Nat.card_Icc, sq] : U ^ 2 = ∑ _ ∈ Finset.Icc 1 U, U).trans_le
      (Finset.sum_le_sum fun _ hb ↦ floor_cbrt_le_floor_div_sq hy0 hb)).trans (Nat.le_add_left _ _)
  rw [Nat.cast_sub hU2_le, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_pow]
  set Sa := ∑ a ∈ Finset.Icc 1 U, (⌊Real.sqrt (y / (a : ℝ))⌋₊ : ℝ)
  set Sb := ∑ b ∈ Finset.Icc 1 U, (⌊y / (b : ℝ) ^ 2⌋₊ : ℝ)
  set Ia := ∑ a ∈ Finset.Icc 1 U, (a : ℝ) ^ (-(1 / 2 : ℝ))
  set Ib := ∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / (b : ℝ) ^ 2
  have hSa_diff : |Sa - y ^ (1 / 2 : ℝ) * Ia| ≤ t := by
    rw [show y ^ (1 / 2 : ℝ) * Ia = ∑ a ∈ Finset.Icc 1 U, Real.sqrt (y / (a : ℝ)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Real.sqrt_div hy0, div_eq_mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        Real.rpow_neg (Nat.cast_nonneg _)]; norm_num; ring]
    exact (abs_sum_floor_sub_le _ _ fun _ _ ↦ Real.sqrt_nonneg _).trans
      (by simpa [Nat.card_Icc] using hU_le)
  have hSb_diff : |Sb - y * Ib| ≤ t := by
    rw [show y * Ib = ∑ b ∈ Finset.Icc 1 U, y / (b : ℝ) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (abs_sum_floor_sub_le _ _ fun _ _ ↦ by positivity).trans
      (by simpa [Nat.card_Icc] using hU_le)
  have hIa_diff : |y ^ (1 / 2 : ℝ) * Ia - (2 * t ^ (3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) +
      (riemannZeta (1 / 2)).re * y ^ (1 / 2 : ℝ))| ≤ 2 * t := by
    rw [show y ^ (1 / 2 : ℝ) * Ia - (2 * t ^ (3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) +
        (riemannZeta (1 / 2)).re * y ^ (1 / 2 : ℝ)) =
        y ^ (1 / 2 : ℝ) * (Ia - (2 * Real.sqrt v + (riemannZeta (1 / 2)).re)) by
        rw [ht32, Real.sqrt_eq_rpow]; ring, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy0 _)]
    have hsq_ge : Real.sqrt t ≤ Real.sqrt v := Real.sqrt_le_sqrt htv.le
    calc y ^ (1 / 2 : ℝ) * |Ia - (2 * Real.sqrt v + (riemannZeta (1 / 2)).re)|
        ≤ t ^ (3 / 2 : ℝ) * (2 / Real.sqrt v) := by
          rw [ht32]; exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_asymptotic U hU1) (by positivity)
      _ ≤ t ^ (3 / 2 : ℝ) * (2 / Real.sqrt t) := by gcongr
      _ = 2 * t := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
            Real.rpow_one, ← Real.sqrt_eq_rpow]; field_simp [(Real.sqrt_pos.mpr (by
              positivity)).ne']
  have hIb_diff : |y * Ib - ((riemannZeta 2).re * y - t ^ 3 / v)| ≤ 2 * t := by
    rw [show y * Ib - ((riemannZeta 2).re * y - t ^ 3 / v) =
      -(y * (((riemannZeta 2).re - 1 / v) - Ib)) by rw [ht_cube]; ring,
      abs_neg, abs_mul, abs_of_nonneg hy0]
    have hU_ge : t / 2 ≤ (U : ℝ) := by
      have : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU1; dsimp only [v] at htv; linarith
    calc y * |((riemannZeta 2).re - 1 / v) - Ib| ≤ t ^ 3 * (1 / ((U : ℝ) * v)) := by
          rw [ht_cube]; exact mul_le_mul_of_nonneg_left (sum_inv_sq_asymptotic U hU1) (by
            positivity)
      _ ≤ t ^ 3 * (1 / ((t / 2) * t)) := by gcongr
      _ = 2 * t := by field_simp [(by positivity : 0 < t).ne']
  have hbal := cube_hyperbola_balance ht1 htv hvt; set d1 := Sa - y ^ (1 / 2 : ℝ) * Ia
  set d2 := y ^ (1 / 2 : ℝ) * Ia - (2 * t ^ (3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) +
    (riemannZeta (1 / 2)).re * y ^ (1 / 2 : ℝ))
  set d3 := Sb - y * Ib; set d4 := y * Ib - ((riemannZeta 2).re * y - t ^ 3 / v)
  set d5 := 2 * t ^ (3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) - t ^ 3 / v - (v - 1) ^ 2
  rw [show Sa + Sb - (U : ℝ) ^ 2 - (riemannZeta 2).re * y -
    (riemannZeta (1 / 2)).re * y ^ (1 / 2 : ℝ) = d1 + d2 + d3 + d4 + d5 by
    dsimp only [d1, d2, d3, d4, d5, v]; ring]
  linarith [abs_add_le (d1 + d2 + d3 + d4) d5, abs_add_le (d1 + d2 + d3) d4,
    abs_add_le (d1 + d2) d3, abs_add_le d1 d2]

end KnopfmacherZetaAndHyperbola

end Papers.arxiv_2609_29748
